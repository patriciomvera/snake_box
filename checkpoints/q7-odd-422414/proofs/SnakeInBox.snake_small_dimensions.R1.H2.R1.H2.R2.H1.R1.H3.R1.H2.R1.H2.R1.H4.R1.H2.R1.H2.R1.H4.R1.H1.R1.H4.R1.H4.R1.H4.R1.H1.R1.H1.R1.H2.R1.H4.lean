import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s2457769 : Store4 := (node (node (node (node (node (node (lf 1161964990027087878) (lf 15033213024) (lf 1161964990027087878) (lf 1161964990027087878)) (lf 12684992653) (lf 1761367) (lf 3309863)) (node (lf 1237015) (lf 101717107957927) (lf 68725987057749) (lf 3211625)) (node (lf 121508719763613) (lf 139101174472861) (lf 132506789404841) (lf 133051108442136)) (node (lf 352291) (lf 5436448781) (lf 16712114393) (lf 117659958689846))) (node (node (node (lf 2885902347) (lf 16643981413) (lf 2885902347) (lf 2885902347)) (lf 97318524493969) (lf 53332287348809) (lf 3391803)) (node (lf 12282224791) (lf 66524816023577) (lf 139103322218653) (lf 3375481)) (node (lf 88521357615255) (lf 614467) (lf 132507057873069) (lf 136349911810076)) (node (lf 100617059377319) (lf 614471) (lf 139104664395965) (lf 12483076154))) (node (node (node (lf 10604380303) (lf 136355683172466) (lf 10604380303) (lf 10604380303)) (lf 12282405043) (lf 136904298930391) (lf 3260741)) (node (lf 6789122479188201341064) (lf 1531963) (lf 12986944727638820388896) (lf 85771570872336)) (node (lf 53330676293663) (lf 14362935495) (lf 1666395641519816754) (lf 138549069316126)) (node (lf 11342766217) (lf 63227757764691) (lf 3293443) (lf 16107700288))) (node (node (lf 1466517) (lf 7852236853) (lf 1558296054712647754) (lf 3391835)) (node (lf 10671595675) (lf 68723570860061) (lf 1876195) (lf 136349106503696)) (node (lf 106113677910169) (lf 15638077641) (lf 136905641320661) (lf 12886327360)) (node (lf 3288703019) (lf 5973385299) (lf 3391773) (lf 15369683030)))) (node (node (node (node (lf 1543626759) (lf 16107962464) (lf 1543626759) (lf 1543626759)) (lf 792729753094504590) (lf 1540279456911376406) (lf 3211569)) (node (lf 30238247673863) (lf 101167352037526) (lf 68725987057693) (lf 3244397)) (node (lf 8117288054694580748428) (lf 1581121) (lf 130307900334283) (lf 11678220316)) (node (lf 368681) (lf 14027432139) (lf 2072701) (lf 15369420854))) (node (node (node (lf 42333143965709) (lf 1917158) (lf 42333143965709) (lf 42333143965709)) (lf 132503030849681) (lf 66526426882073) (lf 3522875)) (node (lf 1253401) (lf 106115288719529) (lf 9298167940976811344028) (lf 3506553)) (node (lf 87971601793166) (lf 696397) (lf 9298226494919463764140) (lf 102265185058846)) (node (lf 100067236446375) (lf 1712209) (lf 2072801) (lf 16107651130))) (node (node (lf 82209907429036952849072140) (lf 16308936883) (lf 136903762043033) (lf 3457359)) (node (lf 7969822190145161576584) (lf 1414162721943142426) (lf 15101304993) (lf 100065222246416)) (node (lf 35736342732817) (lf 7047028807) (lf 134156727894194) (lf 12885426211)) (node (lf 12416524425) (lf 12470512453668838203458) (lf 3514795) (lf 14362001475))) (node (node (lf 1728663) (lf 12685090997) (lf 120960977617098) (lf 3244381)) (node (lf 14698127515) (lf 68723839311901) (lf 128108608643271) (lf 11678187544)) (node (lf 123708011454623) (lf 1663051) (lf 134706483601589) (lf 15033811040)) (node (lf 3288702989) (lf 5973385237) (lf 3408159) (lf 133055269191766)))) (node (node (node (node (lf 92919001391241) (lf 1884261) (lf 92919001391241) (lf 92919001391241)) (lf 96218677297294) (lf 118211661586583) (lf 3309875)) (node (lf 47832447049751) (lf 35737953558569) (lf 123709890977949) (lf 3482023)) (node (lf 8117414157133615890572) (lf 1441187618913386528) (lf 129758144512202) (lf 10469531676)) (node (lf 1482921) (lf 14832771277) (lf 1711436585662906428) (lf 133053121708086))) (node (node (node (lf 94568470151309) (lf 16913318012) (lf 94568470151309) (lf 94568470151309)) (lf 132503030800529) (lf 66526963769417) (lf 3440961)) (node (lf 84628054252200188107210760) (lf 136901614297241) (lf 1843297) (lf 3375485)) (node (lf 18144022470681) (lf 1876169) (lf 16175177905) (lf 119857371365406)) (node (lf 3288670247) (lf 123709085556881) (lf 2040001) (lf 12885450816))) (node (node (lf 114908697059465) (lf 16308986035) (lf 136904298930377) (lf 3293523)) (node (lf 50029859676187) (lf 103366643826842) (lf 1594329250314862626) (lf 117657408552976)) (node (lf 53328528744465) (lf 7047159881) (lf 68727597867123) (lf 1884195)) (node (lf 1400875) (lf 133605361361107) (lf 3457297) (lf 1916995))) (node (node (lf 945853788618670228) (lf 16443220149) (lf 1810525) (lf 3440993)) (node (lf 120409073901723) (lf 139101174472891) (lf 127558852821190) (lf 10201096216)) (node (lf 106113677893777) (lf 14631403723) (lf 9298276040562678857908) (lf 1917102)) (node (lf 7315234829) (lf 14832804051) (lf 3522847) (lf 14630559834)))) (node (node (node (node (lf 1006739467) (lf 1966181) (lf 1006739467) (lf 1006739467)) (lf 1369121227708629008) (lf 118211594469526) (lf 3424567)) (node (lf 14429659287) (lf 35737953542169) (lf 121510733389981) (lf 3506547)) (node (lf 1288047087694594070) (lf 12953526433) (lf 1941613) (lf 15436316700)) (node (lf 1876149) (lf 8707854109071898132620) (lf 16980549821) (lf 12482797626))) (node (node (node (lf 2080514063) (lf 16913350780) (lf 2080514063) (lf 2080514063)) (lf 11289668611578937106466) (lf 123709622509781) (lf 3547567)) (node (lf 101715094446217) (lf 9150449853405433594024) (lf 12986944727638820388896) (lf 3506557)) (node (lf 35736342749209) (lf 1630279) (lf 1085497268139327664) (lf 15704768542)) (node (lf 3825541129) (lf 132506252353681) (lf 1135043461647171776) (lf 12885729344))) (node (node (lf 7674638256168252850316) (lf 7852171315) (lf 9150593986187843240136) (lf 3424599)) (node (lf 32437673615371) (lf 35738222026805) (lf 827491) (lf 15436218384)) (node (lf 88521357631633) (lf 14564270279) (lf 68727597867061) (lf 16643981347)) (node (lf 129205167038635) (lf 14698602707) (lf 3490073) (lf 16912449603))) (node (node (lf 14295441557) (lf 1396146674501828646) (lf 53332555816989) (lf 3162467)) (node (lf 85837127663781805736280076) (lf 139100906021037) (lf 127008761233574) (lf 15369175064)) (node (lf 123705863905425) (lf 5436448843) (lf 1693419988130267192) (lf 16912859260)) (node (lf 15906218155) (lf 14564368533) (lf 3260709) (lf 16107913306))))) (node (node (node (node (node (lf 1006706695) (lf 15369764960) (lf 1006706695) (lf 1006706695)) (lf 15906349229) (lf 48934106587159) (lf 3244331)) (node (lf 17044108140551) (lf 100617327796375) (lf 53332555767837) (lf 3228009)) (node (lf 121506572181645) (lf 9298023808194401697964) (lf 136904835915977) (lf 136349643374616)) (node (lf 417827) (lf 7315628109) (lf 16711884985) (lf 119858981978166))) (node (node (node (lf 5033385995) (lf 16644874360) (lf 5033385995) (lf 5033385995)) (lf 132503030849705) (lf 66526963769431) (lf 3440955)) (node (lf 14429708439) (lf 106115288719541) (lf 139103053717661) (lf 3408249)) (node (lf 720663361889681550) (lf 680003) (lf 139104127639757) (lf 138548935098396)) (node (lf 127005338443943) (lf 614415) (lf 1139544861982818492) (lf 15369453626))) (node (node (node (lf 11678122127) (lf 138554706460786) (lf 11678122127) (lf 11678122127)) (lf 133602945179827) (lf 123709622509721) (lf 3293509)) (node (lf 7969714099905612644488) (lf 1414163272303001642) (lf 15101305049) (lf 86871082516496)) (node (lf 18143888220177) (lf 15436677319) (lf 1666395641519685682) (lf 1425443)) (node (lf 15637749927) (lf 63228026216531) (lf 3326211) (lf 133053792796736))) (node (node (lf 1728661) (lf 12416622771) (lf 1558296054712647706) (lf 3440987)) (node (lf 102815008792731) (lf 68723839311925) (lf 1908965) (lf 138548129792016)) (node (lf 123705863954585) (lf 15638143177) (lf 136905641320629) (lf 1425475)) (node (lf 3020251149) (lf 6241820755) (lf 3490077) (lf 15436791894)))) (node (node (node (node (lf 2617368583) (lf 133055940280416) (lf 2617368583) (lf 2617368583)) (lf 96768768688294) (lf 1540278906820018198) (lf 3244337)) (node (lf 47832447000599) (lf 100617260679318) (lf 105180088500219139439820828) (lf 3309933)) (node (lf 8117414157133615939732) (lf 35738222010417) (lf 130307900334251) (lf 100066027552796)) (node (lf 434221) (lf 14832738507) (lf 68727329235005) (lf 15436529718))) (node (node (node (lf 9887797121271134789642) (lf 1966310) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 106114751766673) (lf 66526963769429) (lf 3350935)) (node (lf 48929945346057) (lf 106115288719513) (lf 9298167940976811278492) (lf 3539321)) (node (lf 87971601760398) (lf 11953940565911115726914) (lf 9298240007367613317292) (lf 105563719991326)) (node (lf 126455515512999) (lf 6510223437) (lf 2072769) (lf 133053390143546))) (node (node (lf 82209907429036952849072136) (lf 12550856883) (lf 136904298930389) (lf 3539279)) (node (lf 7969822190145161560200) (lf 103916399648939) (lf 15101272225) (lf 102264245534736)) (node (lf 53328528777233) (lf 5973352521) (lf 134156727763122) (lf 14362001443)) (node (lf 15637881001) (lf 120410953392339) (lf 3547567) (lf 14630469699))) (node (node (lf 1466523) (lf 12416622741) (lf 120960977617050) (lf 3318163)) (node (lf 120409073885339) (lf 106115557187765) (lf 128108608643239) (lf 100065759117336)) (node (lf 88521223381137) (lf 6107537483) (lf 9298276040563618513076) (lf 1425509)) (node (lf 7315267629) (lf 6241820693) (lf 3440927) (lf 136353804124246)))) (node (node (node (node (lf 110511187435657) (lf 1884389) (lf 110511187435657) (lf 110511187435657)) (lf 1450033) (lf 118761685926086) (lf 3326259)) (node (lf 47832446984199) (lf 35737953558553) (lf 139103053766869) (lf 3359091)) (node (lf 1302559) (lf 1441187618644951072) (lf 129758144512170) (lf 117658213859356)) (node (lf 1876137) (lf 15906513101) (lf 1711436585126035516) (lf 136351656640566))) (node (node (node (lf 112161729937549) (lf 1966314) (lf 112161729937549) (lf 112161729937549)) (lf 132504104607889) (lf 53332287234073) (lf 3473729)) (node (lf 101715094462613) (lf 106115288703129) (lf 53332555735073) (lf 3391869)) (node (lf 18144022470673) (lf 1745101) (lf 16175145169) (lf 123155906297886)) (node (lf 3825541159) (lf 132505178579089) (lf 1974497) (lf 117660629778496))) (node (node (lf 97316510998665) (lf 1089973376620331187) (lf 123709622395033) (lf 3342675)) (node (lf 32437539397643) (lf 103366643761306) (lf 133606435250403) (lf 119856431841296)) (node (lf 53330676293657) (lf 5973286921) (lf 66528306159701) (lf 1916963)) (node (lf 1342096881098178570) (lf 14698586323) (lf 3178773) (lf 1966147))) (node (node (lf 1243039680132481045) (lf 16443154581) (lf 53332555817045) (lf 3490145)) (node (lf 14698373275) (lf 103916399665309) (lf 127558852821158) (lf 117657945423896)) (node (lf 123705863938193) (lf 15705145547) (lf 2039929) (lf 1966254)) (node (lf 11879686315) (lf 16443416787) (lf 3178789) (lf 15369715802)))) (node (node (node (node (lf 2885787659) (lf 1966309) (lf 2885787659) (lf 2885787659)) (lf 97318524526737) (lf 1777753) (lf 3506487)) (node (lf 100615985504407) (lf 66524816023605) (lf 139103053766813) (lf 3539315)) (node (lf 1288047087694594062) (lf 12953460897) (lf 1639370194458083372) (lf 15704752156)) (node (lf 125356406571176) (lf 663627) (lf 16980484317) (lf 117660227125306))) (node (node (node (lf 2080497675) (lf 16242311282) (lf 2080497675) (lf 2080497675)) (lf 11289920813158069854242) (lf 136903762043093) (lf 3178821)) (node (lf 119309428007061) (lf 9150449853405433594008) (lf 1585320401323098144) (lf 3539325)) (node (lf 53328528793625) (lf 5839069255) (lf 1990771) (lf 16107421726)) (node (lf 7046897705) (lf 1080987069898653896) (lf 3162371) (lf 15369502784))) (node (node (lf 7674638256168252833928) (lf 4094107701) (lf 9150593986187708924056) (lf 3490135)) (node (lf 50029859659787) (lf 35738222026797) (lf 860261) (lf 15704653840)) (node (lf 106113677910173) (lf 15638012103) (lf 112434528969722038816768052) (lf 16912449571)) (node (lf 129205167055019) (lf 16309215443) (lf 3522841) (lf 119861129461846))) (node (node (lf 14295474325) (lf 1396146674501828630) (lf 68725718605909) (lf 3228003)) (node (lf 121506840682651) (lf 139100906021021) (lf 1908841) (lf 15436283928)) (node (lf 123708011454617) (lf 7315497035) (lf 1693419988130136120) (lf 102266795671606)) (node (lf 12685025453) (lf 16443482325) (lf 3309861) (lf 133055537627226))))) (node (node (node (node (node (lf 1543577607) (lf 15436873824) (lf 1543577607) (lf 1543577607)) (lf 8707709976289488486540) (lf 1540279456911474758) (lf 3309867)) (node (lf 30238650343447) (lf 101167352135846) (lf 68725987057741) (lf 3309929)) (node (lf 121508719730829) (lf 9298023808194401632412) (lf 9150634525732254580904) (lf 138548666662936)) (node (lf 811043) (lf 6241755149) (lf 136904835801273) (lf 123157516910646))) (node (node (node (lf 5033517067) (lf 16912449637) (lf 5033517067) (lf 5033517067)) (lf 106114751783057) (lf 53332287348761) (lf 3473723)) (node (lf 14429905047) (lf 101717107974297) (lf 139103053652125) (lf 3424633)) (node (lf 720663361889681550) (lf 811075) (lf 139104127639725) (lf 11678236702)) (node (lf 127005875314855) (lf 581647) (lf 2072825) (lf 15436562490))) (node (node (node (lf 11678236815) (lf 138555109113976) (lf 11678236815) (lf 11678236815)) (lf 12550840499) (lf 136903762043081) (lf 3342661)) (node (lf 7969822190145161576596) (lf 1414163272303001626) (lf 123709890961569) (lf 9663963152)) (node (lf 35736342732825) (lf 1646665) (lf 1666395090623021106) (lf 12214255651)) (node (lf 12416589993) (lf 12470404365078758056002) (lf 3350935) (lf 136352327729216))) (node (node (lf 1269911) (lf 12685058227) (lf 1558296054712582170) (lf 3490139)) (node (lf 120407194837147) (lf 35738221912093) (lf 1941733) (lf 85772107743256)) (node (lf 106113677910161) (lf 14564270217) (lf 139104664576213) (lf 14362722390)) (node (lf 7315234859) (lf 6241853525) (lf 3522845) (lf 15705227350)))) (node (node (node (node (lf 2617434119) (lf 136354475212896) (lf 2617434119) (lf 2617434119)) (lf 96768768688270) (lf 119311441748167) (lf 3162419)) (node (lf 30238650327047) (lf 1515577) (lf 123709890977997) (lf 3342701)) (node (lf 8117414157133615939724) (lf 1441187618913452080) (lf 130307900137643) (lf 102265050841116)) (node (lf 10773348927599370633250) (lf 15906480331) (lf 1711436585663037532) (lf 15704965174))) (node (node (node (lf 95118293082253) (lf 16242229362) (lf 95118293082253) (lf 95118293082253)) (lf 132503030833297) (lf 53332287332377) (lf 3375425)) (node (lf 48932092846101) (lf 101717107875993) (lf 9298154428528259072156) (lf 3187075)) (node (lf 87421510402190) (lf 1679561) (lf 16175177961) (lf 10603749406)) (node (lf 126456052383911) (lf 6510223433) (lf 2040049) (lf 136351925076026))) (node (node (lf 79724190736521) (lf 133603213631667) (lf 123709622493337) (lf 3162451)) (node (lf 1269787) (lf 103916399583387) (lf 1013430876934635680) (lf 105562780467216)) (node (lf 53330676293661) (lf 7047094345) (lf 133605831098546) (lf 14630469667)) (node (lf 15637749897) (lf 133605092925651) (lf 3383707) (lf 15033172035))) (node (node (lf 1728667) (lf 16443187381) (lf 120960977551514) (lf 3375457)) (node (lf 12550660251) (lf 106115557187757) (lf 128108608413863) (lf 102264782405656)) (node (lf 106113677893785) (lf 6107521035) (lf 9150688575524852891828) (lf 1876142)) (node (lf 4094009357) (lf 7852433429) (lf 3473695) (lf 138552827412566)))) (node (node (node (node (lf 110512261243017) (lf 1917029) (lf 110512261243017) (lf 110512261243017)) (lf 35737416605713) (lf 118761685926038) (lf 3359031)) (node (lf 10671562903) (lf 66524816023607) (lf 121510733455517) (lf 3391859)) (node (lf 18144022454295) (lf 12953559225) (lf 129758144315562) (lf 119857237147676)) (node (lf 1482925) (lf 14027432077) (lf 16980549869) (lf 138550679928886))) (node (node (node (lf 1171471) (lf 16242262130) (lf 1171471) (lf 1171471)) (lf 1466419) (lf 66526963769369) (lf 3506497)) (node (lf 101715094462601) (lf 106115288604825) (lf 53332287299617) (lf 3416479)) (node (lf 35736342749213) (lf 1876173) (lf 16175145137) (lf 15369224222)) (node (lf 3825606697) (lf 123709085524113) (lf 1974465) (lf 119859653066816))) (node (node (lf 114908697043081) (lf 1482805) (lf 136904298930329) (lf 3359063)) (node (lf 50029725442059) (lf 102816283967642) (lf 133056343867619) (lf 123154966773776)) (node (lf 53330676293649) (lf 7047028745) (lf 66528306159669) (lf 1966115)) (node (lf 102816082665643) (lf 16309199059) (lf 3277077) (lf 16241279043))) (node (node (lf 1243039680132513813) (lf 9002857885867424759956) (lf 53332555817037) (lf 3514795)) (node (lf 1286173) (lf 139100906021045) (lf 1044962122311188646) (lf 119856968712216)) (node (lf 123708011454621) (lf 15705260235) (lf 66528305946681) (lf 16241770610)) (node (lf 12684992683) (lf 14832836821) (lf 3195173) (lf 15436824666)))) (node (node (node (node (lf 1812062219) (lf 16241279077) (lf 1812062219) (lf 1812062219)) (lf 132503030849709) (lf 53332287348821) (lf 3522871)) (node (lf 118208171548823) (lf 35737953443865) (lf 123709890928797) (lf 3309941)) (node (lf 1288047087694561294) (lf 869298094524989600) (lf 139104396091627) (lf 16107405340)) (node (lf 1368103) (lf 663623) (lf 16980484285) (lf 119859250413626))) (node (node (node (lf 2080497671) (lf 16644964472) (lf 2080497671) (lf 2080497671)) (lf 11289920815357093109794) (lf 119311441764505) (lf 3195205)) (node (lf 119309428072601) (lf 9150449853405433495704) (lf 1585320401323032608) (lf 3383707)) (node (lf 35736342749201) (lf 4899528711) (lf 64329148424243) (lf 133051511095326)) (node (lf 11879653543) (lf 1008921229187940496) (lf 3187075) (lf 15436611648))) (node (node (lf 1237141) (lf 3825639445) (lf 1794139) (lf 3539287)) (node (lf 50031738740763) (lf 35738222026781) (lf 893029) (lf 16107307024)) (node (lf 123705863954589) (lf 13490512009) (lf 112434676543674628493180980) (lf 12215238710)) (node (lf 102266259734699) (lf 16309248211) (lf 3244315) (lf 123159664394326))) (node (node (lf 99516339658901) (lf 1396146674501730326) (lf 68725718605901) (lf 3309923)) (node (lf 121508719730843) (lf 106115557138589) (lf 1621353596925313064) (lf 15704719384)) (node (lf 8265006124671490523280) (lf 6241787981) (lf 1693419987324829752) (lf 105565330604086)) (node (lf 11879686285) (lf 14832803989) (lf 3326245) (lf 136354072559706))))) (node (node (node (node (node (lf 2617319431) (lf 15705309280) (lf 2617319431) (lf 2617319431)) (lf 96218744414351) (lf 1540279456911474710) (lf 3326251)) (node (lf 47830836387863) (lf 101167352135830) (lf 53332555702301) (lf 3342697)) (node (lf 6936696433977169445004) (lf 9298023808193998979228) (lf 9150666052578913616040) (lf 86871887822876)) (node (lf 368675) (lf 7315496973) (lf 1121530463204868280) (lf 12214640694))) (node (node (node (lf 15944059559947) (lf 16913309820) (lf 15944059559947) (lf 15944059559947)) (lf 132504104607919) (lf 66526426882121) (lf 3506491)) (node (lf 118209782210711) (lf 136901614297269) (lf 9298167940976811344076) (lf 3449251)) (node (lf 87971601793174) (lf 630857) (lf 130307900154029) (lf 100066161770526)) (node (lf 127005875364007) (lf 1504246260973486094) (lf 2072817) (lf 15704997946))) (node (node (lf 1187857) (lf 133603213615283) (lf 119311441666201) (lf 3359055)) (node (lf 7969822186296669536392) (lf 1414163272302936090) (lf 15101305041) (lf 11678122000)) (node (lf 53328528777241) (lf 5436416071) (lf 134156727894226) (lf 12482723875)) (node (lf 15637815465) (lf 12470512451469814947906) (lf 3449251) (lf 138551351017536))) (node (node (lf 1466519) (lf 16443154611) (lf 1558295504352788506) (lf 3539291)) (node (lf 12550643867) (lf 68723839311917) (lf 2007269) (lf 86871619387416)) (node (lf 123705863954577) (lf 8560262142083443769480) (lf 139104664576181) (lf 14631157850)) (node (lf 4094042157) (lf 7852466261) (lf 3359007) (lf 16107880534)))) (node (node (node (node (lf 4765048839) (lf 138553498501216) (lf 4765048839) (lf 4765048839)) (lf 96768768655502) (lf 119311441649815) (lf 3277107)) (node (lf 47830836371463) (lf 35737953558581) (lf 139103322218715) (lf 3285391)) (node (lf 8117414155484147122316) (lf 1441187618913452064) (lf 129207851638955) (lf 105563585773596)) (node (lf 1417385) (lf 13758980237) (lf 1711436585663037500) (lf 16107618358))) (node (node (node (lf 112710479126669) (lf 16644882552) (lf 112710479126669) (lf 112710479126669)) (lf 106114751733905) (lf 66526426865689) (lf 3408193)) (node (lf 84628054252200188107210772) (lf 136901614297257) (lf 9298167940976408625308) (lf 3219847)) (node (lf 1318945) (lf 1745097) (lf 16175177937) (lf 117658348077086)) (node (lf 1384489) (lf 6510223377) (lf 2040033) (lf 138550948364346))) (node (node (lf 97316511015049) (lf 16308953267) (lf 136903762026649) (lf 3277139)) (node (lf 32437673631771) (lf 103366643826858) (lf 1859683) (lf 9664225296)) (node (lf 35736342700049) (lf 5436416009) (lf 2007157) (lf 15033172003)) (node (lf 8560118009301034123400) (lf 14430150867) (lf 3178765) (lf 1884227))) (node (node (lf 1728691) (lf 12685058197) (lf 120410617757850) (lf 3408225)) (node (lf 14698143899) (lf 106115557187741) (lf 127008828350631) (lf 105563317338136)) (node (lf 123705863938201) (lf 129207314784459) (lf 9298262528114529304756) (lf 1884334)) (node (lf 7315365933) (lf 14564368595) (lf 3490079) (lf 123159932829786)))) (node (node (node (node (lf 109962438246537) (lf 1917157) (lf 109962438246537) (lf 109962438246537)) (lf 35737416572945) (lf 118761685827734) (lf 3408183)) (node (lf 12282175639) (lf 66524279136281) (lf 139103053766861) (lf 3424627)) (node (lf 17044242358287) (lf 12953526449) (lf 129207784521898) (lf 123155772080156)) (node (lf 1876141) (lf 15906611405) (lf 16980549853) (lf 105565599039546))) (node (node (node (lf 17043571204103) (lf 16644915320) (lf 17043571204103) (lf 17043571204103)) (lf 63225878470707) (lf 66526426767385) (lf 3522881)) (node (lf 119307817394325) (lf 136902151184537) (lf 1585320401323098192) (lf 3441021)) (node (lf 53328528793629) (lf 125358554317000) (lf 16174948529) (lf 15436333086)) (node (lf 7046832169) (lf 132505178546321) (lf 1843393) (lf 123158187999296))) (node (node (lf 7674566190327676371080) (lf 3825639475) (lf 136903761928345) (lf 3408215)) (node (lf 50031738724379) (lf 1548349) (lf 133056612303075) (lf 9664503824)) (node (lf 88521357631641) (lf 14027399367) (lf 68727597867093) (lf 16241279011)) (node (lf 129204361732267) (lf 133605361377491) (lf 3375385) (lf 16643981379))) (node (node (lf 10537345173) (lf 1499191) (lf 68725987057755) (lf 3539297)) (node (lf 85837127663781805736280084) (lf 103916399599773) (lf 127558852591782) (lf 123155503644696)) (node (lf 106113677861009) (lf 1679437) (lf 1693419988130267224) (lf 16644423800)) (node (lf 11611234445) (lf 16443449557) (lf 3227941) (lf 15705260122)))) (node (node (node (node (lf 5033287691) (lf 16242221170) (lf 5033287691) (lf 5033287691)) (lf 106114751783081) (lf 66526426882133) (lf 3359035)) (node (lf 118209782161559) (lf 66524816023593) (lf 123709890863261) (lf 3252619)) (node (lf 1288046537603203086) (lf 581699) (lf 132507057873101) (lf 133051376877596)) (node (lf 1324080283297005574) (lf 663567) (lf 16980353213) (lf 123157785346106))) (node (node (node (lf 96217938927759) (lf 16913399932) (lf 96217938927759) (lf 96217938927759)) (lf 102816619602099) (lf 123709622509769) (lf 3227973)) (node (lf 119309428007049) (lf 9150449853405299277976) (lf 1585320401054597152) (lf 83572547584016)) (node (lf 53328528793617) (lf 127008023060679) (lf 1666395641519816786) (lf 136350046027806)) (node (lf 12416524455) (lf 1728595) (lf 3227907) (lf 15705047104))) (node (node (lf 1269909) (lf 7852204085) (lf 50033349713947) (lf 3359067)) (node (lf 10404369013426366930954) (lf 68723839311931) (lf 958565) (lf 133050571571216)) (node (lf 88521357598865) (lf 14564335817) (lf 139104933028083) (lf 12483674170)) (node (lf 128655344107691) (lf 1744981) (lf 3375389) (lf 14362124374))) (node (node (lf 117108525703317) (lf 1396146124410372118) (lf 68725718605853) (lf 3342691)) (node (lf 103914654638229) (lf 106115557073053) (lf 132506789404873) (lf 16107372568)) (node (lf 319523) (lf 7315529805) (lf 16712114409) (lf 12214362166)) (node (lf 15906250925) (lf 9003002018649834406036) (lf 3162407) (lf 138553095848026))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xcda423c3d70825 0x1af42f3484986be 0x464426c62d1097 0x214621a86fa909f) (w 0x20f440484350dfd 0x18de2e5863690a7 0x214440248558626 0x172431a4851905e)) (q (w 0x1a9242bc5ef0626 0x216e31888598d4e 0xcda42ec4d309e1 0x1a9c338485f888e) (w 0x12fc352c6a510c3 0x12fa432c57b10c7 0x212c33648678282 0x21ae35e86a090d3))) (q (q (w 0x19b430fc6bd0c3d 0x15ec42d831290db 0x21ae435861490df 0xa2a438c28d050d) (w 0x21ce127854d09de 0x46c2f8c5cb0be1 0x21de0e8851290eb 0xb3a43cc1db0421)) (q (w 0x11e438e487b849a 0xb7438e487d8ff2 0x4ac032812890ff 0x94407682d09103) (w 0x1c940ed87289107 0x221e077846a910b 0x1b52444c0dd0235 0x4aa445c141027a)))) (q (q (q (w 0x1ab4306488d82ce 0x63411d85f30c1b 0x2246053812c911f 0x151a449c29504f1) (w 0x22561e6841507ee 0x225e1ad84ed0a09 0x15c244cc2df0619 0xd7c20b489b84da)) (q (w 0xd5c1a1489d86ae 0x4ec042811c913f 0x228e30f862c9143 0x50416f830f0586) (w 0x229e0b4812a914b 0xcac334869f0c7d 0x69c279448b8916 0x157e2af854a8cd3))) (q (q (w 0x22a6188884d0239 0x22ae35986b50cdd 0x27409348ad897a 0x1cca457c7250eca) (w 0x173435848b182de 0x19ce33a86729167 0x22de25e88b58c6a 0x1862324c6910c91)) (q (w 0x22cc2f345c78b8e 0x186643484bc8bcf 0x22e635986b50c5d 0x19b445dc6bd0cbd) (w 0x22fe2e48626917b 0x17a4310c6b50c41 0x22fe45f86649183 0x230e07380e90f39))))) (q (q (q (q (w 0xc42462c8bb0d61 0x1a3c2fc48c7916e 0x1ce039818d0baa 0x17f419585c50c89) (w 0x217e21e885e8bf3 0x9f230ac6bd0c29 0x216c2bd486b90d6 0x232e30a862c9193)) (q (w 0x186a466c2350589 0x17bc13e88cf8b92 0x234e353865891a3 0x235e20488d58bd6) (w 0x1a8432ac6bd0ca9 0x171e2e385ea91b3 0x236e2f788cf04fd 0x1ecc3c082950fd5))) (q (q (w 0x237e0d3828a91bb 0x1e4a470c497066d 0x238e3c287810846 0x1aca472c6550cd9) (w 0xadc06548e78d6a 0x17262e485ee91d3 0x1e143db82951019 0x1f863f0819a8bdf)) (q (w 0x66a475c63b0655 0x17142fe48ed904e 0x97432285c5831a 0x25409345fd8656) (w 0x1522478c0ed11df 0xc42479c4e109ce 0xf6420a48f5916a 0x23e60ed820a91ef)))) (q (q (q (w 0x144a47dc1db0a29 0x3bc09348fd89a6 0x191e35e864691ff 0x195c480c6b50cc1) (w 0x2416269854c9207 0x241e0d1850109ed 0x842484c1a709ed 0xb74391490b834e)) (q (w 0xba43bc490d85be 0xba441c490f8e12 0x215c08e49118e36 0x1c5c06887ee9227) (w 0x13842738546922b 0x24661e78414922f 0x92c143491b887a 0x108c3bb491d812e))) (q (q (w 0x11fc3f7491f8eca 0x1452490c717101e 0xaea491c1f50406 0x1a5a15dc2bd0322) (w 0x1a5e31182bd8d4e 0x49a353c6bd0d25 0x249604e86bd82ae 0x249e0c781950571)) (q (w 0x185a494c8b9061d 0x1a4a495c6950d6a 0x1a9426046939166 0x22ce07081268983) (w 0xb42294c4e50a51 0x49a496c26304d2 0x228c162492f82b6 0x1ab42dd4931861e)))))) (q (q (q (q (q (w 0x24d627d85789267 0x15ea2a9c5530af5 0x154439f4937886a 0x1a5635a86949273) (w 0x9fa49dc6a70d41 0x5a49ec5411256 0xa543df493f86ca 0x24e43a04941906e)) (q (w 0x16f42dd80009273 0x16f62a885428b77 0x12ba4a1c1f303bd 0xa54381494587e2) (w 0x228c16349478526 0xa543b04949861e 0x3c4235494b8eba 0x172e2e58628929b))) (q (q (w 0x1304314c297126d 0x138426a44c1886a 0x24de30f86b089ab 0x1caa4a7c51d0a25) (w 0x124c4704951852a 0x238603481268927 0x8324a9c0f308d5 0x8324aac1f503f6)) (q (w 0x8dc1624957837a 0x1936356864c92b3 0x5a4093495b8c76 0x13d627d84f492bb) (w 0x10524afc2970f89 0x123419b44c5898a 0x258e170870e92c3 0xcda435c86b0af1)))) (q (q (q (w 0x227420a896587ea 0x1314235489d8722 0x259e1c5846a898b 0x25a61fb8365066d) (w 0x10e621c843f066d 0xa3414b82890ef9 0x1146228833692d7 0x49a4b6c2370ef9)) (q (w 0x63c15f496f8996 0x25ce214857a92e3 0xa2c14381bf0355 0x173435885928357) (w 0x4499863a8b9b 0x9c42b8463b8656 0x93414549338b42 0x4a403288a692eb))) (q (q (w 0x25de12682d4914f 0xd022fcc5f90319 0x23d425d497986b2 0x12a419984aa91eb) (w 0x12ae1eb84148953 0x125e24b836f08d9 0x11ac4bdc3fb0a8d 0x58c478497d87a2)) (q (w 0x2606269876e92ff 0x4644c1c8690975 0x259e4b3846e930b 0x13524c3c0870231) (w 0x904143498989de 0x263635a85e89317 0x4f416288c10235 0xdb431d498f85be))))) (q (q (q (q (w 0xd5c27b499186d6 0x110420a436186c2 0x9ec2e3811c8883 0x2656174830e9327) (w 0xb42464c8c9061d 0x173432f499781e2 0x143c16a45cd88c2 0x2666078846f0cbf)) (q (w 0x266e20488e5097d 0x19824cec0dd0231 0x113419b4661931a 0x112c228444d88a6) (w 0x99c13882ce8897 0x263643484be88a3 0xe41d7899f8236 0x268e06781189343))) (q (q (w 0x269640785a51019 0x261c043842511ad 0xcdc1e58370934f 0x26ae23b84649353) (w 0xc1a4abc9570421 0x12ea4d6c5b70b52 0x1a6245ec463117a 0x26be332853f0cea)) (q (w 0x4aa4d8c5230a21 0x148428349b382be 0x15862b485610336 0x196a4dac15f0245) (w 0x171c13d48cf919e 0x196443084ba936f 0x101c46a811c8cb3 0x26e64c6811890c3)))) (q (q (q (w 0x235e04888d70231 0x26ee0d2850109e5 0x12ea4dec3ad097d 0x191419549bf8cde) (w 0x270604f86e88c8b 0x49a45cc8b90b25 0x19d432d49c3825e 0x27161a184128cb7)) (q (w 0x271e33b86371329 0xb1230ec6390c39 0x58c09349c985c2 0x69413f875c9397) (w 0x66c28084f3033a 0x1ad430b87730a42 0x1db423b858d0d66 0x6a2359c0810a32))) (q (q (w 0x134c2b084f30506 0x63c2d9852a8507 0x105435987690506 0x15a42a7876d0666) (w 0x1de42a6823507ee 0x1dbc26985470aca 0x1ace1a084f08507 0x1586269818f0ac2)) (q (w 0x14ac0cd85010d65 0xccc3b382830ac2 0x151c2b285690eda 0x25f2141c76f09a6) (w 0x134c2a6828300d6 0x21a408d42838ede 0x147c4154561897a 0x21a63b68283066e))))))) (q (q (q (q (q (q (w 0x153428b825103b9 0xe34293886909a6 0xa0e3b68283066e 0x1a72293c0910231) (w 0xcac2ae86430cd6 0x19c446984068abb 0x2736034828690d3 0x145a4e7c3690a2d)) (q (w 0x69427949d183ba 0x18fe31f832a93a7 0x27424eac4fb0d65 0x14040cd824706e2) (w 0xfcc2a484d30d66 0x147c19b83d1079a 0xa0c3b687730a42 0x11a2141c76f09a6))) (q (q (w 0x11924e8c36f091a 0x190c19549d781ba 0x153413385708c87 0x26437449d98a8e) (w 0x276e20d8435082a 0x22bc39280e10e11 0x10040978141029a 0x27762d38778915f)) (q (w 0x19924adc95b0655 0x24413d46658cea 0x271e4e384ba93bf 0x27024f0c3710a21) (w 0x27063b0894b0542 0x11aa42dc85b061d 0xccc1fd837100d6 0x15da4f1c54d0a8e)))) (q (q (q (w 0x1ddc359891f09f6 0x134c4f1851093cb 0x27624f1c76f0506 0x278c3b985a70b5a) (w 0x278e3b784d30eda 0x46a4f3c2a11191 0x139c2b649e98072 0x15be273856e8adb)) (q (w 0x15aa44bc4e3112d 0x139c44d456b89ce 0x15c627385709137 0x14aa283c4e30a0d) (w 0x138c282452b89ca 0x25a627389688a0b 0x74a499c3fb1265 0x136c27e41d38302))) (q (q (w 0x156e26f855a89fb 0x8ea11ec1830479 0x60c11c423b8306 0x146e26e851a8473) (w 0xf121e4c3230791 0xc8c1e343c58646 0x67e0bf819e878f 0x246a0c2c18509a1)) (q (w 0x60c44744d18132 0x246e150896a911f 0x24b5c3211321 0x170c00045c18b82) (w 0x62df80008b87 0x6322dfc5f30319 0x17dc0c645f38bea 0x6362fd818c8beb))))) (q (q (q (q (w 0xcaa2fbc63d0655 0x1ad42f0432b8c82 0x174634885d08bc3 0x178a2ecc6750bb1) (w 0x18e42ed45e38cea 0x179631c85e48bb7 0x17fa2fdc6ad0cf1 0x1abc2f945ff8d5a)) (q (w 0x17de35785f68be7 0x1a0a31cc69f0cf5 0x1a7c000463d8d3e 0x17d634f85f48003) (w 0xcaa31fc69f0c7d 0x19ac328432b8d1e 0x170633585c08c83 0x181a321c66b0c85))) (q (q (w 0x18ac30946078c56 0x170e31585c28c27 0x61626c83250309 0x225a26bc4e109ad) (w 0x139c49944d98386 0x194609f89a08c57 0x190a335c13b134d 0x272220fc427083e)) (q (w 0xb74187467581ae 0x18462e086108cf3 0x19ee2bd88d9080d 0x25ea341c0d10a4d) (w 0xfcc2a6468f87e2 0x23c2e143f38a92 0xb9c2e24691823a 0x1ab626789d48d3f)))) (q (q (q (w 0xa1a357c3bf0a95 0x151a35ac24f0142 0x25ac23248978a9e 0x118c48184069267) (w 0x25ae1e18429010e 0x118a33dc08b0cf5 0x25ee2c886750a7a 0x145c4c8c1f90a55)) (q (w 0x269e04584069343 0x15da33dc2970cf5 0x1a2a356c53f0d5a 0x7bc4e4c51b0c86) (w 0x17cc34084fc93ab 0x27b6032841493d7 0x27be20a806508d5 0x25ea4f8c8e70b1d))) (q (q (w 0x118a4bdc47f01ae 0x198a4f9c0d108fe 0x26bc23049f5857a 0x27de3b6819a935f) (w 0xf1a4fcc14d11e9 0xe7425b49fb92b6 0x234c337840513fb 0x10124ffc6631202)) (q (w 0xe6c1d084b711ca 0x13f24ffc9ff08c2 0xf0c4ff4a018376 0x281604e84149407) (w 0x128e25184a5066d 0xc3a252c3a30235 0x22bc3744a0782a6 0x105c03484129413)))))) (q (q (q (q (q (w 0x16440f7851a9417 0x244994a0d8b1a 0x1a2428d49338236 0xcfc27f84f0941f) (w 0x374499899c9423 0x129625289aa9267 0x95417b82ad13ed 0x1d7411c82d1050e)) (q (w 0x8d438485c3011a 0x34406d80810ebe 0x4744998541019a 0x17c445d86a70236) (w 0x1c9450686bb0d62 0x6144d783bf140a 0x1914344860f0cfa 0xeac31f832b0c86))) (q (q (w 0x1dac25a839b073e 0x8e620d87430ec6 0x8d42a183bf13b5 0x129439244b585a2) (w 0x1d7c25a80cd01c6 0x164416b890f05be 0x17c445d86a711ce 0x12f433b866d0cde)) (q (w 0x1de445785510472 0x1ba42da85a70ec2 0x247c218842b086a 0x283211cc7730eee) (w 0x1a1c34684fd064e 0x7bc0dd825b0b8a 0x16342c885770af6 0x19bc33888e710b2)))) (q (q (q (w 0x54c5044327896e 0x8d40c28540894b 0x27042e282870cfe 0xb8c0dd828d1296) (w 0x16442bb857b03de 0x1a9c47388590b1a 0x12ec336866f0ce2 0x1d843bc8551094a)) (q (w 0x280c3b285b50b4e 0x1ddc3a1876b0472 0x11dc4ee42398ee6 0x13c211cc7730472) (w 0x134c50844b5867e 0x1dd41ed89e28ebf 0x1dba487c771115f 0x1dc448789338ebe))) (q (q (w 0x8e448f87730eea 0x16d42528760921f 0x24cc11c88ae894b 0x1dc411c87730eea) (w 0x24ce26989d8915f 0x1474141832f0ede 0x1dcc11c87750eda 0x22bc3b289ff077e)) (q (w 0x278228ec771121e 0x11744f1832d1302 0x1dc44ff83bf0eea 0x8e445787650a3a) (w 0x134c2884239921e 0x1de42d387728a3b 0x151a11cc23908ee 0x13da2b2c565079a))))) (q (q (q (q (w 0x159c2a448af867e 0x252e1e48404921f 0x260614184ff10b9 0x27624d7c48113b9) (w 0xa0c4e0c32f07ba 0x1dc42d384d30eda 0xeb44ad894a8507 0xf444f1495b873a)) (q (w 0x27044fbc76d066e 0x169c141851d06de 0xa0e3b8876d09a6 0x15ea4e0c0e508d5) (w 0x1c924ffc5771402 0x33407286ab10ea 0xefc340846b13fe 0xeb425984050bee))) (q (q (w 0x1d8c3b5839d073e 0x3a423544b388e2 0x280620283bf10eb 0x17de2fb868113fd) (w 0x1d8c3b58a010676 0x394470846a8d03 0x12fc433812f0e4a 0x12cc34086a90ce6)) (q (w 0x1d9423885b50ec2 0x1dd42a88485123e 0x277424487090eee 0x8e43b787670506) (w 0xefc4e087248967 0xd141d686ad10ce 0x1a842da87610bee 0x234c32a86950ce2)))) (q (q (q (w 0x154438484b30cae 0x1dd44ee8489090a 0x1ddc3b1876b0506 0x1d9c3b7891f08e2) (w 0xa0e3b989af0472 0x1a9c259c3c50a7d 0x19342a885f70d42 0x1d7c4f1468191d6)) (q (w 0x19f40c246ad87ae 0x27b2340c6430d02 0x11a4235836f10be 0xdbc28848e18eda) (w 0x129425f49af8a3e 0x14e24e0c6a90ce6 0x19440f986c70766 0x394075872503ba))) (q (q (w 0xdbc28a846d019a 0x21d41e583370a3e 0xeb44e0857709f6 0x15443848681068a) (w 0x1dac3b68489090a 0x1dd420084710ec6 0x1dbc3b987710d5a 0x169c3bc84810ece)) (q (w 0xa0c11c87770ee6 0x1dc41ec88e08d03 0x10d437484710ece 0x1ddc34082390506) (w 0x1a061eb89ee8507 0x1a2435188e71419 0x18fe2a8863f0bee 0x28344ff863d0d11)))))))) (q (q (q (q (q (q (q (w 0x195447386a10c7b 0x18fc1e084050cae 0x15441ce83ad0756 0x1dac4ee8551064e) (w 0x1dcc3bb87430ec6 0x256a193c2830eca 0xeac1d685f711b2 0x6ec2e286868783)) (q (w 0x15ec4ff81ef04b6 0x1a842c685910aee 0x101432b865511ce 0xf041ef8933077e) (w 0x151a1e0c3ad073a 0x153c31fc54900de 0x1d8c3b5876d0782 0x134c3b287770e86))) (q (q (w 0x1dcc3b885a70ef2 0x1dbc19387750506 0xd144f543c18472 0x27940f7825b0376) (w 0x16342c885770af6 0x1dbc3bb87430ed6 0x14741b789f691b3 0x238642e898109fe)) (q (w 0x101446c83bf112d 0x19c432a88e710b2 0x1de425b866d0cde 0x134c3b285a70782) (w 0x1dbc3b888e10672 0xa0c3b983270eea 0x18f2193c2390ece 0x19bc33888e710b2)))) (q (q (q (w 0x129425d43c18aa2 0x1dcc1d683ab0782 0x283419484b28783 0x19042fd8689030a) (w 0x96c0c685bf0bea 0x15dc2bd81ef0376 0x239c42c85910b1a 0x19b433786710d4e)) (q (w 0x1dac2a883c1096e 0x1ab43ba84010e86 0x1d9c3b9876f0ee2 0xa0c3b9877713ba) (w 0x12ea0ddc239064e 0xc9e2c8825b9156 0xca618788b50975 0x61450686930965))) (q (q (w 0x23ac33e868b0c9a 0x4fc36343c18c86 0xd9c25e8725076e 0x1a6400a8673013a) (w 0x13dc29f809f0352 0xcfc27f84cf082e 0xddc1d583371422 0x276c1df83cb0782)) (q (w 0x106c3b1876b0eda 0x1d9c21584230862 0x1dd42a884350dd2 0x190c3458a0c802b) (w 0x5600a876e86cf 0xa0c00a83d713b5 0x6ec11c8767123e 0x563b989dd0eee))))) (q (q (q (q (w 0x13ca0ddc011039d 0xb4a11cc4f906b6 0x21a425d428385e2 0xf0616e89f885e3) (w 0x27821e5c2710ae1 0x1296269851d0716 0xb522fdc6190231 0x91c2a4463d84a2)) (q (w 0x1b423646418ace 0x12341b789d10d5b 0x1b1e0358286891b 0x5600a85b30ed1) (w 0x11ac2a580cd1199 0x5600a87728e87 0x1d9e17681d905a5 0xa123b4c33f1415))) (q (q (w 0xa34187476b849a 0x126424a83368edb 0x145c1cb89908edf 0x180c0e947718a22) (w 0x22ac2c946038bea 0x1dde24482e1097a 0x13ca434c5ad0ee5 0x10ec19b48978352)) (q (w 0x140c25a443b888a 0x115c2278336896b 0xfd41c88848889f 0x1ab635684689093) (w 0xc3a455c523066d 0xb7c18848d985be 0x247e1b789b091c3 0x256e167806b05a5)))) (q (q (q (w 0x15ba4c0c24b0515 0xb7c47a499184e2 0x24a649485909363 0x4624e0c3dd0a99) (w 0x93416849d1810a 0x56434801493b7 0x25ea25ac4d30969 0x7e40ee486985c2)) (q (w 0x8642f9860892f7 0x182601681068be7 0x11b24d3c425134d 0x1e403849dd8ede) (w 0x278e2a8859080f3 0x11aa4f2c6a50975 0x24408e49ed9186 0x27de12b888e93df))) (q (q (w 0x27e6321869d0ab5 0x1052500c26107ce 0x1632501c3db014a 0x1052500c5931402) (w 0x215433b4a0987b6 0xcb4199845890ab 0x284e048899c941b 0x28562c985190a71)) (q (w 0x17da50bc423097d 0x1a8425f8577069a 0xf4c2354a198cda 0x28761ee88749437) (w 0x49250fc3c3080d 0xf0c202412581c2 0x288e2a888c89443 0x49a512c25105a1)))))) (q (q (q (q (q (w 0xa844374a278142 0x8d4142486f829e 0x28ae04289929453 0xc9a516c489064d) (w 0xca517c4890296 0x35c2314033871e 0x28ce2d3878e9463 0x54c39380950dd5)) (q (w 0x12243ca4a358282 0x1e3c0ac85a70e16 0x26c251bc3af0d92 0x215425f49b188ee) (w 0xfa412e807290ab 0x3dc0da81e9015a 0x1794187831101f2 0x1ce16e86770c6e))) (q (q (w 0x1e5412b82591251 0x183c1e185a50476 0x2814195878111c6 0x118c1bc83bf07c2) (w 0x187c45d82c508ca 0xd2c20d87870efe 0xe041f485fc815b 0x3e407b81b503d2)) (q (w 0x177c187831103d3 0x1dfc06b80ad0c5a 0x2b61a587870e8a 0x1c2c3938a351165) (w 0x8ee097814d0282 0x55c12ec0e111dd 0x177e221841687d3 0x1e0a2fec5b50ef9)))) (q (q (q (w 0x183e238847708da 0x1e424e3c489138d 0x122447a4a358a96 0xb0c3bd4a3985d2) (w 0x223c47e81d103b6 0x6d410a85190f22 0xc442c985590aa2 0xba42448a2f132a)) (q (w 0x76c31e4a2f8f0e 0x15443bd87911477 0xa84187857b05be 0x1c2c07083e90dd6) (w 0x172c4738859145e 0x19dc33786710c6e 0xebc11d8a2f897e 0x1e143ca879311c6))) (q (q (w 0x1e2c2d985a70b5a 0x1b24200878f0f1a 0x1e3a51ec75d007e 0x29063be8a3f8b6a) (w 0x28bc3ca4a3d947a 0x8ec2d687930b4e 0x1e2c3c685b50efa 0x1e1401f86c9075e)) (q (w 0x28be3ae878f0b66 0x154423b88ad06cd 0xcdc3c8878306ee 0xcfc1e783db07b2) (w 0x10c42158417082a 0xebc0518a2f0836 0x1d7401f86c90f16 0x1e043c3877f0f12))))) (q (q (q (q (w 0x1e4c2d38795147a 0x16cc3c2823b0b5a 0xd9e3c785b50efa 0xb5c16f82d10ef5) (w 0x22b6150879286ef 0x1dec517c1db05a9 0x1e4c2d28794947b 0x11dc45b88e09487)) (q (w 0x291e2698516948b 0x1e14524c5b30f1d 0x1e142d487949497 0x1df2526c47908fe) (w 0x7441064a4f8b62 0x294e3ae8a51858e 0x1e4c52ac5ad0f1d 0x295e31b830f0542))) (q (q (w 0xb740af86eb025e 0x1df40ac870b0ef6 0xd9c032812b02ca 0x12245214a598d92) (w 0x290e25f84bd086a 0x1e4c21a8a370975 0x57c3758a4314aa 0x1c2c097888d0f0a)) (q (w 0xd9c032812b02b2 0x3c452c86770d92 0x295421a8792946f 0x3b452c86770976) (w 0x4bc51b8783149a 0x57c375888d0f0a 0x19409581590e16 0x1e4a51bc6c906ce)))) (q (q (q (w 0x172c5294a438b5a 0x12ec1e086770426 0x1cc25e43c185ba 0x293416e83c1015a) (w 0x1c2c0be87830ef6 0x1d1407080ef01da 0x11c06683670f0e 0x220418484b1146e)) (q (w 0x1ce5258a4106ce 0x1e12056c8b911c1 0x5240a5877d0b6e 0x28dc03980e10e16) (w 0x153c2a88a3480e7 0x11dc44387828783 0x1a4524878508e2 0x22e61b38073025a))) (q (q (w 0x28fc3be807306ed 0x1bac212878086ef 0x19da51ac0950146 0x22e41bb84bb14ae) (w 0x28d43758a330f2a 0x4bc096809500ce 0x1df41b380730252 0x1ce5248785147e)) (q (w 0xca621a82a10651 0xc3a1b3c0d90b85 0x16421bbc29b05c6 0x97e171830f04be) (w 0x16442a882510f21 0x239c16982d505ae 0x127419b48b98cde 0xa641874a33893e))))))) (q (q (q (q (q (q (w 0x99416a4a3585b2 0x1e240cd4a3785a6 0x26740328a3c947f 0x20403987270276) (w 0x1e343ae86eb0832 0x14fc2a083bf046a 0x1e4c3c284cf0aa2 0x217c21d843f1422)) (q (w 0x21743c8832d0f12 0x169c3ca83590f16 0x212c1b1878d0f1e 0x154429f443b8d4e) (w 0x19f43c98185147b 0x11ec3c286430896 0xe84230847708fa 0x10ec3c083c31442))) (q (q (w 0x1e2432a88bb0d4e 0xcb420d87870efe 0x1e2c42e8791068a 0x1e3c2d3879506b2) (w 0x27fa21dc3630f1a 0x112c34287930aa2 0x11f423d87850c86 0x1e1c3bf878908ee)) (q (w 0x1e441a2832d0836 0x1e541ac878b10ba 0xd8c3c6878f0b4e 0x171221dc43b0d42) (w 0x15ec1738687053e 0x21641bb859113fe 0x19bc338863711ce 0x1df40a084bb0cee)))) (q (q (q (w 0x154403985b50e4e 0xd1420d87870e8a 0xd643c5885d0f22 0x1e343c785a70f2a) (w 0x290c524878506c6 0x218c2fb444b8f1e 0x12142408155075e 0x114c43786ea88f7)) (q (w 0x1df4364847b0f0a 0x1dfc10982270452 0x1d741a2841b0f0e 0x29543c985510896) (w 0x1e443c785a70f2a 0xd643c5878d10ba 0x3a4385445386c6 0x1e1428484890c1e))) (q (q (w 0x114c29c85b309e2 0x1e54225843b0f06 0x1e343c5878f0b4e 0x10ee1af835906c6) (w 0x1182225c4791179 0xfbc2a344538742 0x26bc19b847b87ee 0x76c45c447d89a6)) (q (w 0x222408d877b019a 0x1e4c3ae80730e4e 0x12ec33b85f10b5a 0x8ec2d3879508ee) (w 0x16cc3c285b50efa 0x76c3bd45f78f1e 0xd41d1820d13ae 0x12ec33688bb0bee))))) (q (q (q (q (w 0x1e54039872708ee 0x16cc3c2823b0b4e 0x1d7411485b50efa 0xa34494460f8f1e) (w 0xc1448682750912 0x1ac51f877b0e16 0x75c0ed81a301d2 0x8ec3ca820d041e)) (q (w 0x121425d46878efa 0x46c425866d1432 0x3342a88687006a 0x1e0c23e846b0f22) (w 0x1dfc3c482290c1e 0x1e3421d841b0f0e 0xfd41ef80730e4e 0x1e2c1f783f707f2))) (q (q (w 0x1e542d687930eba 0x16cc3c2823b0b4e 0x1a1e3c785b50efa 0x33423585f70f05) (w 0x1a1c36480390ca2 0xfbc3c785b30f0a 0x1c9c3c6841b07ea 0xe42fb468780e6)) (q (w 0x106c03987270f1a 0x1e442678a3c90c7 0x218c3c1847d135e 0xebc25f866d0d4e) (w 0x1cc393841b027e 0x10641df87930f16 0x169c3ca845b0132 0xcdc3c785ad08b2)))) (q (q (q (w 0x12c421d878d0f12 0xf643c1447d8d0e 0x106423e86c90c1e 0x12c422c845b0132) (w 0x1a1c3c785ad0836 0x1e1223ec78d0876 0x1e3c23e86878b66 0x218e06e865088fb)) (q (w 0x278a437c7830e4e 0x8a410648b985be 0x28660ed82d293af 0x12da520c4d308f5) (w 0x14ec4c44a4388ee 0x25861fa8960949b 0x250e10789430421 0x83a529c2690181))) (q (q (w 0x19443934a578452 0x76c16980cd01c6 0xb5c174877b0e16 0x19dc31b831111c2) (w 0x1b241d78155097e 0x84c11382290efa 0x1e0c23b858c94b3 0x334337846b11ce)) (q (w 0x296e1d78651097e 0x3cc035830504e9 0x68c51f82bb01d2 0x142435984f310be) (w 0x183c3c1846908d6 0x5042a88a5b0d92 0x2904393877d0f22 0x1cc2da85190a42)))))) (q (q (q (q (q (w 0x169c3ca8a590a72 0x1e3c3c5878d0836 0xfd452a87930eba 0xcdc1f783f707f2) (w 0xd02182c7890876 0x15ec15086eb10be 0x106c52087910aa2 0x1e4c3c5878d08fa)) (q (w 0x1e2421d833714aa 0x1e5420d88670d4a 0x17f41d4878f0b4e 0x13ca182c78f060a) (w 0x1cc39343f98346 0x288a182c3050a13 0x1e4409d85fd85be 0x2254393877d1236))) (q (q (w 0x103c37580730b6a 0x76c4bc877b10be 0x296427684e90416 0xcdc2d38795060a) (w 0x11f421d841b0f12 0x1d743c7878b0f1a 0x17da182ca550f26 0x26bc1078783006a)) (q (w 0x1e2c29c84ed09d2 0x1e343c7851f0eba 0x10ee2d38794881f 0x1e3c3ae840f14b2) (w 0x11a4437440f8f1a 0x23ec364877b00e6 0x103c42483890766 0xc1428f8a0d081a)))) (q (q (q (w 0x11f420d87890962 0x29543ae878f0f1a 0x4a2182c78f0d0e 0xb3a207c0e302ba) (w 0xe341b8447d848e 0x13b628b84e98a26 0x17de17f82fd147d 0x436086805f0221)) (q (w 0x183e28e84d31341 0x82a343c2511381 0xbac51f475d8346 0xad451f486f85da) (w 0x52c38348958566 0x2956249846a9343 0x11aa52cc54f0b0d 0x24ec29f4a5b87ea))) (q (q (w 0x29761c483bc9277 0x259c52dca5b066d 0x2986132830694bf 0xb7c4944a6383f6) (w 0x23fe05188fe94cb 0x106420a83590685 0x1532534c3d914cf 0x69c1444a6b87ae)) (q (w 0x13e40e181a894db 0x54c37a41a989e2 0xb740a4831094df 0x145c4bd851094e3) (w 0x29ce051812692f7 0xcda53ac36309ed 0x8dc2a14a77867e 0xda428c851494f3))))) (q (q (q (q (w 0x29f611b827894f7 0x29fe1b1835b082d 0x2a06316861504f1 0x14aa2d0c5a11321) (w 0xcfc52f49918406 0x105a52fc419082a 0xfd420a4a83867e 0x19c1424a85879e)) (q (w 0x152a144c289150f 0xe3428b4a8980d2 0x244203438d8a26 0x1cac09f86cc9517) (w 0x33c38e4a8d8f6e 0x12ea547c7a90e76 0x14842894a918912 0x2a5604889929527))) (q (q (w 0xe34289899105a5 0x2a5e2e086049323 0x23ba54cc0f105a9 0x7544ad48ef81de) (w 0x2a7639a819a9537 0x226a54fc7bb0335 0x278a550c54907e6 0x3b409646938d26)) (q (w 0x15ea552c0951547 0xa0415c49e593ca 0xd0215cc1bf04c6 0x1ac5134aa78472) (w 0x134c27c4aa98516 0x2ab626984f29557 0x152a557c269059d 0x6fc1054ab180da)))) (q (q (q (w 0xbe44ad4ab3838a 0x11bc4b38372956b 0x8440eb8942956f 0x149629285129573) (w 0x25541694abb83ae 0x98c5574abd83aa 0x11dc23c8722955f 0x2b0619983bc957f)) (q (w 0x2b0e39084350dc9 0x2b163fe84350de9 0x299a563c0e114e5 0x3b45394ac987b6) (w 0x3c41ec8ab694e7 0xebc25f4acb83b6 0x2b3e23b88bc959b 0x2afc38a84890ffd))) (q (q (w 0x2b461d786e0957f 0x287a569c06705a1 0x25409146598cb2 0x76c2764ad581da) (w 0x1abe2a786ae89db 0x248256bc5b30f81 0x2ac45124921957e 0x2b66540830c9563)) (q (w 0x2b6e1d883b5066d 0x2b02549c1d71525 0x4c0614ac1865e 0x2b7e1db833695bb) (w 0x141a075c0eb08d5 0x16162c281cb06c6 0x2172570c4770e61 0x25ea1b1c36306b2))))))))) (q (q (q (q (q (q (q (q (w 0x2a7428084f30346 0x145c30781f904a2 0x225a571c4d30a3a 0x2b960c781d70a0e) (w 0x68c27985010e75 0x2b9e2698a9d03ba 0xdc42d3833313b1 0xd6c1a08ae514be)) (q (w 0x2b9c0c781d7112e 0x924127806b00ce 0xd6e269873500de 0x1c9654e81d70e49) (w 0xd6e1ad82c11109 0xd0419683dd13c1 0x14341ad854d07b6 0xf741b8435b89a6))) (q (q (w 0x151c2ca89d8912f 0x144c39a832f112e 0x1656269835b071a 0x1ac0338a5f0681) (w 0x165419b83f307a2 0x134c39a835b071a 0x134c1ad838d06e2 0x151c2b48ae286b7)) (q (w 0xccc1f983cd0aca 0x2a84143459589a6 0x165445589d8912f 0x1474269873507b6) (w 0x1cca2cac34106b6 0x10a433d48ab8b66 0x18c06386e715c7 0x9442a683bf00d2)))) (q (q (q (w 0x6940d1872712f6 0x7e42b38a9d037e 0x153c26985170a3a 0x19ec143872692f7) (w 0x18c06386e70852 0x226c1df806f00d2 0x18fc2a7897b13b2 0xcfc1ae82390e5e)) (q (w 0xd6c2ca832f06b2 0xd6e26987350e7e 0xd6e1ad85ad0e75 0xcda2cac33306e1) (w 0x183a33dc51f09fe 0x159c33d8507065a 0x25ee2b1863e8cf7 0x25ec31f85690cf5))) (q (q (w 0x1cd40fc850d153a 0x217426984f90386 0x22c408541f986b6 0x35c23884770e0e) (w 0x1caa33dc46708c2 0xa54062873302f6 0x15dc2bc841b0846 0x1b9c33d866310b2)) (q (w 0x1b4398872f15c6 0x1c9c44283dd07b6 0x1d041df8069050e 0x9b4139856713b2) (w 0x153c2b4826704e2 0x1cd44bd863f0e7e 0xd6c42e84fb09a6 0x1c940fc851d06d2))))) (q (q (q (q (w 0x217426984f90386 0x14b439d417b86b6 0x5ec289835b10ba 0x10a437b417b89a6) (w 0x109440641f98846 0x1bca1adc1f90e06 0x1b9a31fc7dd086a 0x284554467b886a)) (q (w 0xd6c31f87ea8e4b 0x1c04212880a86b7 0x74401a8208910b 0x22c60bd873c8413) (w 0x25ee0e381c3041d 0x24824e8c13113a1 0x1cca554c47108d6 0x222e44586c302aa))) (q (q (w 0x28fa573c1db08a1 0x231a574c22b045e 0x2582463c2dd029a 0xfec2d0443f887e) (w 0x225615588948b43 0x18fa445c88b1519 0x245c4ec41f983f2 0x258619189fa8c7f)) (q (w 0x28e24ecc4df13f1 0x94455849f9829a 0xca60a9832893f7 0x1c8a51cca5b06e1) (w 0x152252dc80f026e 0x24a2546c3f30ae2 0x11c42354ab185d2 0x2bb61a0885c95d7)))) (q (q (q (w 0x1b02577c3af0dc5 0xa8c0cd4af1875e 0xe241b842a38552 0xcd427289e095e7) (w 0x1bc533433589c2 0x2bde0708a2695eb 0x2be6050824f0515 0x1c3a57dc5af0f6d)) (q (w 0x8e42834afd828e 0x1b1c5134aff89e6 0xfc44046c78142 0x49a581c6dd1603) (w 0x7742894b058136 0x223601f888c83bb 0x14aa583c2e113c5 0x66a584c513071a))) (q (q (w 0x2a9c27c4b0b9046 0x1fbc50f87dc954f 0x1fa42a887ec961b 0x2c462d387c6961f) (w 0x83a589c5b71011 0x75c1054b158082 0x27cc4628590962f 0xbb4175819a918b)) (q (w 0x2c6603282d093e7 0x10e258dc24d1541 0x13841514b1d893e 0x207c2a888268547) (w 0x66a413c19b1046 0x8fc0cd4b1f89c2 0x20fc2a8883a9643 0x1c8423f87fc9647)))))) (q (q (q (q (q (w 0x1c7c23f87fa964b 0x2ca62a88792964f 0x151a595c1db12b5 0x20c2e14b2d87ae) (w 0x8c01380f88107 0x9e03282d48047 0x105420c835912c9 0x13d619c84f4965f)) (q (w 0x7fe58481ff0a25 0xa12598c0a5050d 0xefc5754b33834e 0x118c3578590966b) (w 0x2cde2da873a8d5f 0x1ce210fc21f0eb9 0x87a59cc73d02f6 0x29c5364b3b83b6))) (q (q (w 0x2cfe11b827a967b 0x2d065578ab3163d 0xabe15382af163d 0x17e25a1c6f90335) (w 0x205c0cd41b98372 0x3740678714968b 0x6740e8820a968f 0x287c47284b89693)) (q (w 0x1c1a25cc08b084a 0x1c325a5c0d701ba 0x10d425b4b4d81a2 0x200e401819a969f) (w 0xf5c4b38b2f08d5 0xd5c1af884696a3 0x2d4e048827c86bf 0x236a4e8c0cf13a1)))) (q (q (q (w 0x19c20a48db8122 0x14960ec852496ab 0x2d5e1498139061d 0x7fe289853103fd) (w 0xb0c162802103a5 0x93c54482868a63 0x2a260338a8896b3 0x42c083802f094d)) (q (w 0x29e61e18a7896b7 0x2316174847f1189 0x2d525aec24d0a95 0xfc4eb4b5f80de) (w 0x25c60ca897093af 0x1e6a5b0c68b0a35 0x2d8e16b82df1656 0x16d43d985a70fda))) (q (q (w 0x2d9e240864296cb 0x2b62503c2a1140d 0x9545464b69847a 0x2b6656c8b69046a) (w 0x1b4234fc2e30d3d 0x5040aa872f1602 0x2b4c09346d1825e 0x80c4ad4ad381c6)) (q (w 0x2da60ed85131612 0x5343978ad30e25 0xc4c16b812f0282 0x2b4e44c879b061a) (w 0x2dae24284810c89 0x1f9a5b6c5b30fcd 0x10c44de4b6f8b5a 0x2d9e2428b66937b))))) (q (q (q (q (w 0x16441bf85570c85 0x26f45b384bd0b26 0x1f7c3e487650da2 0x2dbc3f582df0fba) (w 0x18bc31a88e70ce6 0x1d922abc1850cfa 0x1f742ab88e10da2 0x2b625b8c79b16da)) (q (w 0x1e0446e8b0f0aa2 0x14640ce81a70b1e 0x144c0ff820b0fd6 0x133c5b481db0b5a) (w 0x1f942c483090fc6 0xb040c2867f0c26 0x18bc473876516e2 0x7fc5b1876483ff))) (q (q (w 0x23c439741ff8fca 0x4bc0a981410de6 0x1e0448e86f28c27 0xb9c2e28291053a) (w 0x2b4c146831105c6 0x7fc309874b0fbe 0x19fc5b687dd16e2 0x2db42ab41ff830a)) (q (w 0x164c4de8b668aaf 0x1d940ed85130a32 0x1f9426787df0f92 0x239c3f581850cfa) (w 0x16b431a86730c5e 0x1f9c2d987dd0c26 0x1d922abc5570f36 0x1f9c2ab872f96ca)))) (q (q (q (w 0x2a1c53645578fca 0x23743c0c1a70e97 0x1f74368830f051a 0x1f8c3b287e70b66) (w 0x155c5b782df0612 0xc3c0d388dc950f 0x1d940ed8b650416 0x16cc2d687dd0c26)) (q (w 0x155c543879b0fce 0x84c3f283090fc6 0x2ccc46e41ff83fe 0xc24368830f051a) (w 0x13c41ab86b28aaf 0x2a1e28083f889e3 0x39c569c24505a1 0x67e006819e95b3))) (q (q (w 0x7fc3f685a70fcd 0x1ecc2da87e683ff 0x72c3a541ff83fe 0x1d2e33481a715fe) (w 0x1c4a5b1c03f0251 0x11dc24487db143a 0x2d962c987db88e2 0xf1432789bd0655)) (q (w 0x164423b84850902 0x1f243f48b0f0a7e 0x16cc3ee81ff0fbe 0x16b43f585a70fda) (w 0x153c3ed859083ff 0x74416182350a92 0xb7c2d987dd11fa 0x169c3f685b50f66))))))) (q (q (q (q (q (q (w 0x14645b247db8fce 0xb7c2d987dd0fb6 0x169c3f685b50f66 0x27c431747db8fce) (w 0x239c33981fe8fbf 0x18b431786350d4e 0x69c1468a2883ff 0x187c47387da93e3)) (q (w 0x1f6e269862d0c5e 0xc3c2ab824311b9 0x2a4c54387e10fb6 0x16b43f187e509a6) (w 0x169c3f6879b05be 0x1ecc2d987dd0da2 0x7fa3edc7e70b6a 0x1fb42da87b305be))) (q (q (w 0x19c53647e18b4e 0xa3446e87e30aae 0xb7c2d687e1061e 0x1f7436885a70fda) (w 0x1f9c2da87b30b66 0x155e3b2879b0fb6 0x1f8c269868709d9 0x1a1e3b285570fca)) (q (w 0xc3c146891d11b9 0x1a1c0ff8a070de6 0x16cc3ee85570c26 0x16b43f585b50f66) (w 0x1f9c3f2872f0fce 0x155e11a88a483ff 0x16ea309c50f08dd 0x17d4507468781b2)))) (q (q (q (w 0xf161e285448da3 0x1aba092c0950249 0x83a357c8e71202 0x2d9c0c646f3806a) (w 0x1d960ce88928e5f 0x18ea3edc08d0b75 0x641f680090696 0x12ec25e85910702)) (q (w 0x3e407b811b0232 0x178c2e486730d62 0x122416286270c3e 0x41a00cc2e1019e) (w 0x11e451840f783fa 0xe062ff85be83fb 0x178e316861f12b1 0x17fe33b85cb12b1))) (q (q (w 0x12f433b85f113d1 0x1f8631089588fbb 0x6340c285550a81 0x1f6c2df47e58cfa) (w 0x11dc06e86ae91bb 0x24762698aa68d5f 0x1abe06e88cd0d5d 0x2b7a503c1d70a29)) (q (w 0x27dc1614a0f8766 0x28a6016805893ef 0x31a4e9c1cb13a5 0x1f40854adf8026) (w 0x9941348284961f 0x270612789c0850b 0x1c8a5b2c1a10511 0x1c2a5b6c71f0aa2))))) (q (q (q (q (w 0x184411e4b6f852a 0x211423b87fc8c23 0xc3c2c5857a96e3 0x177406f458b8d42) (w 0xc8c20540018002 0x83c00a40df863e 0x84c01a819d0bbb 0x60e0c1861096e7)) (q (w 0xa44308c2170625 0x2444db85268523 0x2dd623b8590936f 0x1de641c81db0ef1) (w 0x5ee39c817b0e6d 0x266a5bbc19d10f1 0xcee19d8421075a 0x26125bcc3af0db9))) (q (q (w 0x86c106498581a2 0x1baa5bec1d516f7 0x1bba456c947115a 0x31a4afc94712be) (w 0x11e44c14b7f80ce 0x11e44c246838d06 0x245e48b881e9307 0x66a4c2c8d513dd)) (q (w 0x11dc3694b81903e 0x2b843a046d38dc6 0x1c74174883e95c3 0x1c7406887f89707) (w 0x121c2418644970b 0x69414444838b86 0x16441bf89d4890f 0x8b4514437f8b1a)))) (q (q (q (w 0x1a7e34f8b6a845b 0x20ca133c2670335 0x8124eac82b09a6 0xbc084420585ae) (w 0x125403f81089453 0x2e261b38b6a970f 0x2e2e0a681550d81 0x2e3614a84230af9)) (q (w 0x2a725c7c24705a1 0x1c8254ec2f705e6 0xa545854b6f96de 0x1f4c2fc4b91947e) (w 0x1fda2fcc7551032 0x4225c9c83908ee 0x1c3a181c3030402 0x4542314b95826e))) (q (q (w 0x66a08ac3c3143e 0x4fc36041f383e6 0xfbc22c4b97826e 0x296e52d874087df) (w 0x26865cb89a10d85 0x1c5a5cbc1371345 0x4dc34141338266 0x1bfc0a987c08d07)) (q (w 0x50409d86ee9733 0x5040a986e69737 0x4ec09b86e4973b 0x1b9c0a38706973f) (w 0x206c0cd4b9f973e 0x1fce3f9819a9743 0x1afa5d1c4350f59 0x12f41d786e1086a)))))) (q (q (q (q (q (w 0x10d44224ba58976 0x2e8c3764ba78e0a 0x2ea624487209747 0x12fc25d847715dd) (w 0x20fc244871c9757 0x2e9423b8ba6975b 0x2ea65d48844975f 0x1c725d5cbaf1755)) (q (w 0xb4a5d7c6ff028e 0x8ac18e4bb181c6 0x16d441f417182e2 0x1b4c5628acc9767) (w 0x5c2369cba51756 0xccc22d417185fe 0x2eae1d786de974b 0x105420c835908b5))) (q (q (w 0x2ede068879c976b 0x1bfa4c5c0971315 0x267438a4bb98b6a 0x10943f34bbb9346) (w 0x3bc5134bbd8dfe 0x2b661798ad8977f 0x272258cc0671631 0x137436849c989ba)) (q (w 0x6609b80188da3 0x229a5e0c4d30a8d 0x4dc4c148a782d2 0x271e0a689c69307) (w 0x20f43f38b2312e5 0x35c2254bc38dfe 0x2f162e582c48897 0x2f1e17682eb1615)))) (q (q (q (w 0x1fd25e4c0df0f91 0x23e25e5c71901ae 0x69c57f48f98342 0x1e6c211879e95ff) (w 0x163c2448b6c8f37 0x4cc3994bcd8b26 0x1fb2099c9a10daa 0x1fd23f6c80f0846)) (q (w 0x2b0c38b4bcf88ee 0x1d0401c86e297a3 0x2f5606782c497a7 0x11fc5834bd785c2) (w 0x1f9c2118808960f 0x1e6c3d64bd9907a 0x2f6e2da882a8f37 0x525eec24f1661))) (q (q (w 0x2f865ed8bdf8f02 0x2942a583f71769 0x2f8e1ed8a03049e 0x27925f2c0a511ed) (w 0x41c2a78b9f1552 0x1a4032805d1512 0x2f8c392828b06b6 0xa342db85ab049e)) (q (w 0x7dc18a82ab0632 0x82c15181d709ae 0x2f6c57f8317034e 0x16d45f082a9002a) (w 0x16dc40485b5107a 0x2e7439541f78b6a 0x54436642a39736 0xaae0ac8a268553))))) (q (q (q (q (w 0x6ae12580a50355 0x2dd218ac03f1365 0xa2a12dc47704b6 0xfc0be431780de) (w 0xd6e12582d08633 0xbc24d9c09f03fd 0x11bc23683bf08e2 0xaa615486ee85e3)) (q (w 0x2bfe03b816b0181 0x106c211841503fd 0x2e565ca872a96eb 0xb525cfc16b020d) (w 0x1c1a5f0c1db0496 0x2e565ca814d0282 0x1cda5f1c49b08d5 0xd6a5f3c7bd0282))) (q (q (w 0x24fc0604be985f6 0x172c528493f818a 0x9ac05d82be94a3 0x280c14580710342) (w 0x29412783db17ba 0x2fae0ab8b048177 0x525f6c5a71085 0x108c3f14bef841a)) (q (w 0x545f0882897e3 0x184614f861097e7 0x96a301c1810c05 0x1ef4418855105be) (w 0x7dc0ff87a50846 0x20ac2d3882d17e6 0x1ef445c883097eb 0x1e9425d866f11ce)))) (q (q (q (w 0x22e423b88309173 0x20aa45cc82d03ee 0x2fcc45c8bf78b4e 0x11dc2a88a649173) (w 0xa340fb87bd1062 0x8744738a1494cb 0xa941878b810c5e 0x1c0444f847705be)) (q (w 0x7dc53287c31086 0x106c20b84351056 0x1e942d3828d014a 0xc5c59881a109b2) (w 0x106c5ba841700de 0x2fcc5fa80a51172 0x2d6226cc82b002a 0x19dc2a786370eda))) (q (q (w 0x11dc16f84bb04b6 0x169c0fb87bd1062 0x2fcc26c87a51056 0x136405d81ff0846) (w 0x82a26cc1f7002a 0x1fd23b6c2230342 0x7dc3de44d989b2 0x1a44388a22913f)) (q (w 0x227c23588350496 0x227e26c835b05ae 0x11c419385511069 0x20e41ad82d7113e) (w 0x227c5f08014913f 0xc9e2a88326913f 0x106c26c8be50fc5 0x20ac2d3889f0846)))))))) (q (q (q (q (q (q (q (w 0x22e61d786ca913f 0x1a140c2893b13fd 0xcdc1a28b670cfa 0x1f3c408881307a6) (w 0xb7c1938551077e 0xb7c1938aeb0f4a 0x135441689af0f4a 0x24ee41887bd1052)) (q (w 0x24ea4e6c06f1399 0x7dc41584d9113e 0x108c5f281fe913f 0x136444f893b8836) (w 0x31a44fc82b0b4e 0x11aa50ac35906ba 0x299626c889f07ba 0x1ad42a583fb1135))) (q (q (w 0x84c47046b5849e 0x2ec20487e295d7 0x5ec040811d074a 0x152c1fd889b050e) (w 0x17c432a824f0d6a 0x11c425d86770cda 0x27c42840bb83ee 0x2ec2118b7503fe)) (q (w 0x299400a83dd0962 0x20ac2d384d9113e 0x1f1c244870e8177 0x6ae27681aa89b3) (w 0x1ffa35ac3c3159d 0x146416b8465179a 0x145c289895b06d2 0x22ec473801503b6)))) (q (q (q (w 0x2afc25d866d0cde 0x2fc426a80cd01ce 0x2ec26a88290356 0x1f8e21183268357) (w 0x6ae05d80f30355 0x1ad63e186b50f8d 0xb1c14f81e1111d 0x18dc2e5830f058a)) (q (w 0xc9c26f85590cee 0xb7c23b825b0976 0x1e9435a88311362 0x9dc3fa81ff019a) (w 0x299c05d81f70356 0x1ad605d806d00ca 0x1ad4032806d16e9 0xb8419346b58176))) (q (q (w 0x1f1c38784d910a3 0x28b244fc7970f86 0xb1a4d8c71905d2 0x642e5888f03c2) (w 0x1cf43d58677053e 0x27e44e387d50eae 0x15642a882e91522 0x20c44d884df16da)) (q (w 0x33407780e9113e 0x9dc0d586b51276 0x20ac2d380bb03ee 0x1ac036854c8357) (w 0x21941d48538853f 0x2c7c282821d0a42 0x9b444d81a1065e 0xa2c5ba854f051a))))) (q (q (q (q (w 0x1b414f854b050e 0x542d3806b00ca 0x20ac05d81ab1052 0x5540a986be8177) (w 0x14160978a268357 0x2f9a35ac68f094d 0x14160fb80bb0a0a 0x2e2c387814b0d99)) (q (w 0x384095803f113f 0x14145f3812f00ca 0x2ee00a80bb03ee 0x141639a81410f75) (w 0x1cd631082df0d5d 0x24ee12783db0a99 0x286a4d8c0a514d1 0xf644a949f981de))) (q (q (w 0x28b64e984869437 0x1afa34bc69712b1 0x27418a46bf8292 0x5140a786c094cb) (w 0x28260518a088d83 0x1bfa35fc6bf0dc9 0x24a2534c6dd029e 0x211a567c2e90aa2)) (q (w 0x1b0435f484794ee 0x257e4af877c8d7f 0x1efa53bc0dd08c5 0x1ed2598c8070282) (w 0x1ce25acc7310282 0x4c43954bcd9662 0x1b92098c70f0dde 0x29bc3da4bf18272)))) (q (q (q (w 0x1efc0a986fc94df 0xe5c34784ac97e7 0x2362256c4a509a6 0x2144274bf58c6e) (w 0xcbc2534b5796ae 0x53c36a4bf9865a 0x23620a7c1ab0dee 0x17a44f441ab8c5e)) (q (w 0x37440386db0e6a 0x2d665ac87ee97f7 0x20dc39a82950355 0x25220d5c8070f1a) (w 0x69c146820b03a2 0x5441481ab0f02 0x1ad20d5c0dd05be 0x1ad625284d3072e))) (q (q (w 0xfec2e588cd0a95 0x164c25386bb07e2 0x23362388519072e 0xb1a3eec3af0fb9) (w 0x252606e8a77117e 0x540d5822917f5 0x6ae0bd87bf1662 0x23340e8838b0a29)) (q (w 0xfc416f8949094e 0x1ad44e287bd077e 0x11c40bd80dd0356 0x16b42d98a0917f2) (w 0x1fdc35a87f487e3 0xfc62da85b307e2 0x129e41c86b51061 0x20cc1f8c3f10b66)))))) (q (q (q (q (q (w 0xefc1b485cc919b 0x1464347863f0ee2 0x11c441584a509a6 0x1a3c16f87c08d1f) (w 0x20aa347c8cd07e2 0x16dc34747718d6a 0x1a3e1f888cd0ee2 0x1a3e34783f10ff1)) (q (w 0x12b435a84e51465 0x1a3c46684a5096a 0x1aba25ac3f11056 0x12d441f468f8c42) (w 0x4d45f843f187e2 0x1abe26183f0896b 0x12a42dc83e90355 0x2fe41fa845b0d6a))) (q (q (w 0x1ad43fb83f10d5e 0x16b441941ab8d5e 0x1abc35a81ab0ee3 0x1cd639a89be8357) (w 0x116e1fa83e908b5 0x201439b8be70e69 0x106c238845b0f7a 0xfc45fc84a90fea)) (q (w 0x20aa1f8c1ab0d5e 0xfc40d5845b8b5a 0xfc62da88328357 0x1ad45ed47358356) (w 0x129c35781ab0e6a 0x2fcc40341ab8d5e 0x20cc2d381aa894f 0x1c5c09a87328d5f)))) (q (q (q (w 0x153239acb950f6e 0x462466c41500ce 0x26406148d191a2 0x166c25249bf80ee) (w 0x6ae0d586af17ee 0x1eda357c29b0b7d 0x1f02154c14f0552 0x22b4189487f90fe)) (q (w 0x2cc65cc84ba938b 0x1c1a5cac5b30951 0x4c425a86e7028a 0x12d65ca88328263) (w 0x12b45cac5b31055 0x1f1a256c4a9096a 0x66a25ac723026a 0x1e9a123c24703aa))) (q (q (w 0x3ec08081ab144a 0x6ac3d340fb895a 0xb4c12382d097b7 0x47410a88dc848f) (w 0x239c12f82910626 0x19dc33786370be2 0xe43ee84bd01b6 0x1b6c3c68295075e)) (q (w 0x1f443a98815106e 0x11c43df817b100e 0x16cc07d8bdb14e6 0x2376052828a8db7) (w 0x9361268bf1834e 0x2f6c12686db1071 0xf6c2a5424d8b5a 0x2d1436dc75d0596))))) (q (q (q (q (w 0x289417b82f30c56 0x93411485ad01ce 0x200a126c4ad17b6 0x18ac36d819b0a0a) (w 0x289417982f70b5a 0x934445822901ce 0x16cc07d8bdb14e6 0x20a400a87f7095a)) (q (w 0x39c51240fb8b6a 0x3ee07d8832849b 0x3ec2d986b50f49 0x6ae0d587a90356) (w 0x141618782d712b5 0x12b412680fd0c79 0x540d580fb03b6 0x1c740a6880881f7))) (q (q (w 0x6ae31c868881fb 0x12b640681410e7d 0x18ae3c281410e4d 0x166c2d384a51065) (w 0x3ec2d3882b01f6 0x49c18c812c81f7 0x2c1c49b86748633 0xb1449b89e2894b)) (q (w 0xe8c1cd85608b37 0x46c1cf84bc8ac3 0x199c45d85f10cda 0x24c22b0c56108ca) (w 0x29b4145828d046a 0x5743874639834e 0x1ad646a840a8d13 0x1b6e38c82e10f49)))) (q (q (q (w 0x118a401c8bf1461 0x2d32498c5e91202 0x47249bc119133a 0x22d425f4a318072) (w 0x2a9c0eb84d6960f 0x46a5a6c21b0416 0x29c60678a71109a 0x12f248cc0a51231)) (q (w 0x46a5edc3ab08ea 0x7145b24bf3819e 0x2fe611486de96cb 0x18ea1f1c3e30c75) (w 0xab40dd43eb87d6 0x21020ddc1a50a02 0x22cc38f463b8b5a 0x4bc0a0873d029a))) (q (q (w 0x54c39e8701012a 0x16d441d48b38282 0x22cc5fec7c317f7 0x30c424805a9167) (w 0x2ffe082805a9093 0x20ea600c3930a29 0x22cc4058c038b66 0x30161528b809167)) (q (w 0x1f0a4abc1db12ad 0x5840934c078b6a 0x109457d87c49813 0x287c3da4afb8852) (w 0x9e12580269817 0x30360798069156d 0x1f12607c5ad0f89 0x2c443e04c118176))))))) (q (q (q (q (q (q (w 0x1edc23f86889623 0x69c27c468988ee 0x144c29089909827 0x305635a811e9323) (w 0x5234bc69714f1 0x19842334c178446 0x306e11b87a89833 0x3076377808b0ef9)) (q (w 0x7be0f781e5058d 0x118a456c8ad12bd 0x2304163495f8786 0xcdc24989f8983f) (w 0x1e7c33c87168927 0x24dc3ce49f98f6e 0xe244f049379776 0x4e45ab4bbb8a22))) (q (q (w 0x2d4e4658b5296af 0x2dea282c1db0a09 0x4e44c34b7b83ae 0x308624f8a28930f) (w 0x46a611c4770975 0x1dc084485790ae 0x754176895a984b 0x6b60d6820a85db)) (q (w 0x253a613c47908c9 0x6dc4f54c2983b6 0x30ae1ab834093d7 0x1023b2c2350ec9) (w 0x66a616c20d01da 0x29e2617c2f705e6 0x2445458b3f0aea 0xaf446986670c3a)))) (q (q (q (w 0x19122bac3c30cc6 0x287a618c41d0842 0x287e21284bf11ca 0x1aba613c0d7184d) (w 0xc441878215042e 0x30ce09a86788d5f 0x7da61ac1a71055 0x76c41941f78b62)) (q (w 0xa941568ba0986f 0x260661a89809873 0x2602427c84f061d 0x1c6a4c0cc37004e) (w 0x133261ac83908fe 0xa543cb4c37889a 0x4d43904c3b8f5a 0x22cc4f74c3d8f8a))) (q (q (w 0x1ea261fc7910e7a 0x1eda620c7f901ba 0x28bc00a4b9b9736 0x31161c186d09887) (w 0x2744623c8c117ad 0x88c3ae4c49846e 0x10244678b3e9897 0x313621488cf8116)) (q (w 0x313e59f88cb11b1 0x102420583e10791 0xf861b789dc8793 0x18ea628c3a50811) (w 0x5ac56e4c53852a 0xbee17d8bb095bb 0x8843ae84d509d9 0xd944b24bb183b6))))) (q (q (q (q (w 0x41a1b2c0c1018a 0xa943f9496581ce 0x2c640964c55855a 0x24435a89ee98af) (w 0x11b44a2846e8d6b 0x316610e819a928b 0x8fe11f876d0416 0x1ccc5cdc1391735)) (q (w 0x52151c2a30dee 0x31762d68c5b9302 0x1f0c605cc0b0f65 0xe261c48c0098bf) (w 0xc42600cbbd1011 0x1cca630c7c11706 0x2de44044ae195c2 0x31960ed851298c7))) (q (q (w 0x1b22633c6590ff1 0x22c2044c698072 0x311c4d14c6b884a 0xce41df84049347) (w 0x31b617c8b80988f 0x1b82637c4230975 0x2f8c39a4c718072 0x19742f8811e98e7)) (q (w 0x8bc15a831c98eb 0x2e6e0548b9a845f 0x262a117c177045d 0x384155498b854a) (w 0x6ee11881ba8557 0x1f72118c1731841 0x4d453847dd827e 0x27ae26d89ea94e3)))) (q (q (q (w 0xf8a610c2971899 0x76c10643e38646 0x2ee2b980ba989b 0x203a4c8c1db1321) (w 0x80c2944c778b6e 0x31e60e584f68a53 0x279263dc0e50d79 0xbd458f4c7d8846)) (q (w 0x25443934c7f85f2 0x320645a8c6e92a3 0x320e3958733061e 0x1bca465c8cb1125) (w 0x3bc5a846f38426 0x321e1d78864990b 0x2eda644c0d70e2d 0x230c3864bb7968e))) (q (q (w 0x1174238848908da 0x322e06885609187 0x46a646c0dd0ac1 0x4c2330c4630cc2) (w 0x42a647c12f0216 0x5dc00b43038606 0x1d72063c0c7018a 0x1532648c3f9038e)) (q (w 0x1f12649c3db04a2 0x254439f44ad895a 0x30ee61d877a992b 0x1e3c3e082951079) (w 0xfde1fb8570992f 0x2bfa64cc29511b1 0x217c4df4c9b8132 0x23e40e2876a993b)))))) (q (q (q (q (q (w 0x26403841a18342 0x1c3417487ae91f3 0x88c62c490d921a 0x2b616f80ac98b3) (w 0x151464fc23511bd 0x328629d84cf09aa 0x210a651c5ab107d 0xb1c16482df046e)) (q (w 0x68c11181ce994b 0x2c9e5938842839f 0x1c5c3db81490da9 0x112420a4149913e) (w 0x12fc1d68b6a913f 0x7843014ca78976 0x32a616282c30042 0x1b9e37382a10e7d))) (q (q (w 0x3020f4c34b03d1 0x19c03082cb1566 0x32ae59587388597 0x39c1658a2f0e71) (w 0x4bc59b87350022 0x16cc39d42cb9956 0xa8a165c2cb195b 0xb2c6568caf966e)) (q (w 0x122e1c1848a8597 0x32b659b8cad0e69 0x32b41658a9d1955 0x2a7603b89648597) (w 0x129245fc8bf12b1 0xf0c5714cab846e 0x32413580c2995b 0x3445a5870c8193)))) (q (q (q (w 0x462135cb470f3a 0x13544a749319262 0x4f4364494f9052 0x1a41ff4b478efa) (w 0x4221ffc07f0186 0x1daa5a5c06b00c2 0x1c720d2c1a518f2 0x219a63cc73b026a)) (q (w 0x17ac4698409073a 0x12ea433c84b0cda 0xc4418784bd03d2 0x212c2f0862d0cda) (w 0x1b820f4c2dd0bd2 0x1b72658c80d02aa 0x19446f4cb38b6a 0x134c14f4cb5849e))) (q (q (w 0xfcc23d8b54996f 0x51438b447b879a 0xd45bb879696ab 0x22844ce827d16ef) (w 0x2c4265cc5f10c3a 0x10d465c86771846 0x12c45cd88ad0f8a 0x2c46377877d010a)) (q (w 0x2cfc005801d0001 0x1874450811904fa 0x2a442bd86ab0be2 0x1ec42d387c70aa2) (w 0x12c45cd84350e92 0x2cfc5bb4001810a 0x17c430e88a104fa 0x43e04b77810a))))) (q (q (q (q (w 0x1f145888b770cee 0x637788ad0efa 0x52588c34f07d5 0x25418a40018002) (w 0x82c27784ec96ef 0x10643e08c590f7e 0x1eec16a806f048a 0x11743b082d515ea)) (q (w 0x1d840ed87be95eb 0x312c6174af595ea 0x1ef43b08a1903b6 0xbac5c74b9b8f76) (w 0x11f6175847c971f 0x1f0436e813d0e75 0x2d1e5a387269973 0xcda65dc55114f1))) (q (q (w 0x11a265eca4106c6 0xf5c1de8a5d0722 0x69c608435f86be 0x149c01a877d041e) (w 0x12fc33b85f1133e 0x28c21dec7c50846 0x83c0d3877d0122 0x108c25f86770be2)) (q (w 0x1df4615890888d3 0x1004234803513de 0x108c25f86770be2 0x1cac44587bd0752) (w 0x16cc3db85330a6e 0x11a636685ad0f8a 0x5240a883e90ddd 0x1e5a4cfc6cd0f6e)))) (q (q (q (w 0x1ed44cc878112da 0xefc1e18235051a 0x154429f854110ca 0x1a9c3df84d30f86) (w 0x133c21184bf0cda 0x1ef41d4840109e2 0x14cc234899f12db 0x16b43e285b30f6e)) (q (w 0x25b2234c5a70f8e 0x1f142d987b70a66 0x25b62d387c70b5a 0xfc4b6812f1101) (w 0x8dc49e488188d2 0x31343e187970aa2 0x1df404887bf09a6 0x1ef427881a7099e))) (q (q (w 0x1cac299820f033a 0x169c3e387c51102 0x13c620085ad0a6e 0x24f61e9876f10e9) (w 0x1efc27b82070a29 0x13c449e8af30f7a 0x1cd41a085330a5e 0x16cc3dd8a0f1102)) (q (w 0x13c623483b70802 0x3743df8b9b0f2d 0x3343dd893d0f6a 0x415c8b7e92db) (w 0xff4028820b0f86 0x76c51d8be1145e 0xdcc51c846b189a 0x1ed43cb894507a6)))))))))) (q (q (q (w 0x25b438780d1019e 0xecc3dd8a0f076e 0x220439583bd019a 0x1edc2d6846909e2) (w 0xea42d385370b66 0x241400087c28573 0x28c03380a50e56 0x1f0c46f800086e7)) (q (w 0x221c65e806b0e56 0xdcc59788f714be 0x16cc3db87bb0f7e 0x246c43243bd8b5a) (w 0x1f0c20c855109de 0x1efc288851d06e6 0x1bbc3de83bd15e6 0x14bc1d484d1079e))) (q (q (w 0x16b43e285b30f6e 0xae43d985a70f8e 0xece1d987bb141e 0xecc21a84d10ddd) (w 0x16cc3db87bb141e 0xae43d985ad0f8a 0x11c443a84d88767 0x297c04c8372877b)) (q (w 0x1e5c170870f01d2 0x239c2c882d71656 0xf641de84bd0cde 0xd7c3e185510f7a) (w 0x1f143e387bf0f76 0x1afc3a90f6e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,5030619471559233034823523358998559),(10,174),(12,2535548817783202240660741470543901),(17,703177750375228977241928114187),(19,102816619511959),(25,111611974123661),(57,12215115830),(60,7859258829188887683222),(65,123615100178952994213257226),(86,37782916774043986778521632),(93,126456119107681),(99,534850550383536977367725686932),(100,7969808679346279465096),(111,188022327369750),(117,990912328639144093),(123,56826044448500371395133588),(125,133605495619799),(126,1080987066340745249),(134,990895282853224588),(138,7018560508610361091499881717309471),(146,720663362091032718),(152,864778000343957537),(153,1008893188419747873),(164,1008911880117420065),(167,1008889889078911009),(184,869295894763380881),(189,16308748318),(193,34456821090472030252384262),(194,2900067),(198,14905419600110310195234),(207,161630893957143),(208,8966176068551893704873),(210,8966158060200966676649),(212,1040455772025569454),(213,2990435),(214,8486322025807343861928),(220,16617053857906804222971016431100248073),(221,8892371075658583056529),(231,72846340961464289745772680),(233,163830185680906),(238,8707921672960638042284),(244,390660774542806199975480254115423709274138),(247,1414190210337841178),(249,1026919682966642856),(251,1581239),(252,1008923974476701785),(254,12765583798204147130397),(255,1753174),(258,8707655931444491026493),(260,792729752825061391),(271,1040437628540108969),(278,72845455256526777952116878),(279,869298093518168209),(280,8301958157414907936913),(284,127008761258150),(285,819708462857895969),(286,1378164162030895155),(287,596756014607177867081553363110),(291,73450656103665879947215002),(294,133603280773277),(301,37783211944481459865616416),(302,87971601817753),(303,114859759342597481028821024),(307,1103507265045233832),(309,8043618172539943247899),(321,1139516821147566234),(322,103916131229862),(324,12349530278),(328,11806208971389213605905),(335,16309305499),(337,1008911880251703329),(340,1008911879848984609),(341,100615985537169),(343,1121521114201645228),(348,8892272001414985343040),(349,1116998273120780440),(350,3449203),(357,6899870500373311791134),(374,106115422871725),(376,542278793642921171429886263318),(381,1139513521471742109),(385,5111711971772808855189187672096916),(386,14564114486),(394,788217356233130129),(395,116010759012502),(396,554655172496268449266531500182),(403,309521584070576447957808676896),(404,4464548965583463874585),(405,14794739153262386675778),(410,15772459226),(413,436896997509955606),(429,103366643867802),(431,343045836467977337505797201931155272106016),(432,127007620407462),(433,1094503917571219657),(434,564567458592767445992035500180),(435,123615100291544634567647238),(443,11806479223652350337056),(447,7707625169459994638185018889404482),(448,10884029392041627942946),(452,129206643695786),(454,129207784546474),(473,72845492235591563822497824),(480,63475320946320323218677814),(482,916177787546131378791089078322),(483,1522279351986061395),(484,103375628089504463476801558),(485,1135043461982617789),(496,71032804604058107328569498),(497,247616118444883924500302872582),(500,10671595673),(501,2028471240184721324206693374050310),(503,9150593986187843231944),(504,1917121),(505,133605831123122),(507,1135043461982658740),(508,1044962122311000233),(511,604181238061297173290005241992),(519,1013412731167154318),(527,122408203798455938494070850),(540,1026944424662982860),(541,132503365976118),(543,8412728729038447386839),(544,1121520016703504534),(549,29319808829438023770046493),(550,1026944424662892697),(551,1121521666105114777),(552,134702725243050),(553,1558296054712647751),(557,2040038),(573,133605831139541),(574,1094480824873951402),(577,2028481148842970340611067096416262),(579,127005942538409),(581,2211030263823540322784191168659484),(582,129207717552333),(585,9335079442422288679071),(587,1139539913039519898),(593,1139536064882999453),(594,37783396492986988307562525),(595,1053965470993154081),(596,1135030266232520860),(597,1094495120471548054),(598,9150593972440189042721),(601,916177787583101432530488442964),(602,9298023790048297885727),(604,2332717292596215012942302222221337),(608,299616551934913576221182001177),(610,68010157995616555272192150),(616,14430150809),(618,16242229475),(619,16242262243),(620,9298023790046486437952),(628,1058470171877400746),(630,1058470171877269679),(634,1040455769877454919),(638,197919140020264),(642,96722736381154319414001696),(643,1117024664621220008),(644,12214255646),(653,200118431744044),(654,1094504467595583690),(658,1139539913509134509),(659,10551929453568162258970),(660,1135037413930401981),(661,1135039063399170220),(664,11585897383967863488556),(681,13872496542212319518776),(683,443220316574990212290379595807),(685,13724918087124272185396),(686,2515308503280075497729613917339700),(687,1139547611231568050),(688,3579082731495297900570),(690,1139544311555875029),(693,1135043461982863540),(694,1117027414004367540),(695,1135041812513849524),(696,1135043461982617780),(698,859166961513258265664530341919),(706,131957033476281),(709,8357145076113027251948350610014240),(714,14631477451),(717,309521584070553912365539541018),(720,134706416558269),(733,1751936541212622854),(734,13651153631026661179442),(735,14315123789751604543522),(736,1823994135250550790),(737,1842008533760032774),(738,15089887040847405711394),(739,2547999),(740,3514655),(741,3547451),(742,37782916774058281973399612),(744,3481873),(748,3514649),(749,3547417),(750,11812520078),(751,1013428126947156118),(752,3416349),(753,11843327642267988451354),(754,3547421),(755,3121439),(759,9150593972441799458873),(760,3547423),(761,30225064172449968842620944),(762,14647165183078376472610),(763,7121294492848293650486),(764,72538648572195291275821096),(765,29319845686869884500394006),(766,309521584070535900715809177632),(767,13023919262985399754778),(769,3689583026114675408906),(771,3350827),(772,56825896815999337094086801),(774,3186995),(775,76171292834334579537576138),(776,11806461178465904492561),(777,8670992152169519866010),(778,3383607),(780,1292586425543950368),(782,3547447),(783,3383611),(784,3416379),(788,13872496542762679066649),(789,8264961087019841667105),(795,3547457),(796,4685689757393953241241532473016346),(797,133057081180274),(798,133603213525146),(799,9298276039463033012434),(800,1139544311555645621),(801,14942313105852063088706),(802,15052993570294320398402),(803,3383631),(804,3481935),(806,3187027),(808,436897544447148049),(810,3383639),(812,284755528881373903497283764246),(813,3514711),(815,8670992143371883397274),(816,27808651527870649867649038),(818,3514715),(820,1044962122311065775),(821,3579060201952221806617),(825,3514721),(826,11585118278274758623261),(828,11806208973589243494429),(829,5829855740962542395422),(832,1094495670428696791),(833,29319808829440772280672285),(835,117570471193471488694116358),(836,58034379909235001332031552),(839,1032515439619671655611281924127),(840,8296213655892576140887563882840074),(841,13688047119174080364604),(842,3416435),(843,287236849089221411937397956634),(847,20771215915288153484462613428554760226),(850,3088737),(851,3383667),(854,14765744330),(855,7870367244415686452791706793541649),(857,1044962122311319752),(858,26297162157928485549760526),(862,716158662750707862),(863,702645114417717281),(864,702640711069343769),(867,101167351988383),(872,4021732510230617849890),(873,871585959134110364018242494496),(877,1035930179346604093),(883,9150296712868308394014),(889,96218407903247),(914,100616455323807),(919,20771215915288153484462606280588328994),(922,1008911880251736097),(929,777500098112323837167787278395),(933,9150666051479267631279),(942,1040428282691272873),(943,8966203116541158547657),(946,11437787561850562945079),(947,1058452027854921882),(948,127008090284233),(949,1094477526137757862),(950,1085468127255675049),(951,1026942225773822109),(952,2040042),(955,37782916796570231252451357),(956,138551015858300),(960,127005942538415),(973,9150593984536695742522),(1005,117570471175457090184601610),(1006,436899743470403601),(1007,1445724207648178236),(1008,15385102504420222361626),(1009,309521584070576447957741568032),(1010,8195009592078595277545054084071458),(1014,9298167937122211668057),(1017,981883686357368922),(1025,11621863147636018077725),(1043,76171477310752275358351477),(1059,601708682971479263127449272524),(1060,37887480728195765903539943364824760456),(1061,3383583),(1062,2629919),(1063,19647258430245742634549270),(1064,2535600816706162261670368614023197),(1065,1117024664016846937),(1066,29319698112935438443741216),(1067,19647110820264355939172366),(1068,3449209),(1069,1697892797673570336),(1070,1094503917638443206),(1071,1026940026482163865),(1072,26599578134303431016497166),(1073,3579078226248215027729),(1074,36574286124865180886564896),(1075,86744006622064543264923670),(1076,940939013525403965817992208413),(1077,36574286156372784414244886),(1078,2892091),(1079,7121294495598012334134),(1080,100617260548153),(1081,8966158066798841749654),(1082,120960977617053),(1083,129758144512043),(1084,1058448728514674830),(1085,1094478076094898346),(1086,1080983767806124125),(1087,1080969474154668091),(1089,133603280773279),(1090,8929233021562488823895),(1091,120960977617055),(1092,10551947470165694996494),(1093,1008911880251637793),(1094,1013406134097330321),(1095,34458075451054643992690728),(1096,968374535870169230),(1097,11437526296992653131814),(1098,869296444452053046),(1099,76171477315281164491440278),(1100,11806479192865622130736),(1101,1135043461982617785),(1102,8412710711340798976150),(1103,1121514518809354390),(1104,10551974489564368805902),(1105,2629947),(1106,309514328670813196232205615135),(1107,123708011438222),(1108,19647258394216945615552526),(1109,132501755133982),(1110,1116998272919207993),(1111,1044962121573015718),(1112,1058472916629209118),(1113,16241279009),(1114,2892097),(1115,1445708812874547232),(1116,837748702038335546),(1117,3383643),(1118,29319845736440270149648410),(1119,12802558334100885135386),(1120,2580767),(1121,66196141946244982651985978),(1122,37783211917454912755327005),(1123,29319845686888028321480733),(1124,36574286084320138514333728),(1125,11843354666614263267366),(1126,1094498968762245330),(1127,284752808613717738307371589657),(1128,16926990787607296603275286),(1129,3449175),(1130,2810143),(1131,26599578080272879938953242),(1132,11806479192865622130720),(1133,10588822941716789379103),(1134,118209782366374),(1135,1040432131183337622),(1136,11806479192865622065184),(1137,9150593984536427307062),(1138,2892119),(1139,3416445),(1140,75263602133733207933354120),(1141,14315123807345938333762),(1142,1135006073687965820),(1143,120407261962393),(1144,102815075917977),(1145,16309330098),(1146,29319845722916825407553568),(1147,120411020517526),(1148,7933045805483725889684),(1149,1062978718233223343),(1150,1094504467595583658),(1151,120410952958111),(1152,3416411),(1153,2842967),(1154,1094503917571162290),(1155,1085494517078286505),(1156,1044962120432017583),(1157,1040432130981970062),(1158,1135009371148263485),(1159,1139544311555596466),(1160,1135035759427330109),(1161,19647110820264355939139598),(1162,8265123215508995563547),(1163,15369650290),(1164,118761685950647),(1166,1094503917571195046),(1167,1139539913509396685),(1168,1135030266030686301),(1169,129206173802669),(1170,968361341596418201),(1171,1116998273120780461),(1172,37783211921949166198521888),(1173,3039543),(1174,102816753819802),(1175,869282149794267286),(1176,27808651527870649867649046),(1177,623996742166823858302160109778),(1178,1693481561117065272),(1179,86446239720617418101612566),(1180,9298275992726473170974),(1181,133605831139511),(1182,1026941125859541149),(1183,55616786528941771532173456),(1184,1117021363333701687),(1185,1053944579131490446),(1187,1116976274834137143),(1188,27808651527886044909617183),(1189,846853145309220565352855535686),(1190,990912328639144095),(1191,1139543762806816938),(1192,7084369466306188484638),(1193,120960977617083),(1194,103915594293390),(1195,1058448728514699406),(1196,11585073225236054728730),(1197,12617998506),(1198,1013416029702013078),(1199,12765664863547799822362),(1200,34458075595187426402336840),(1201,7084252354570109820987),(1202,6936818032816577216652),(1203,120410617782426),(1204,134704738697353),(1205,299616249518986732073845473305),(1207,1013429223841546390),(1208,1116998273120706712),(1209,13872496542762007986201),(1210,1094477526070509718),(1211,1094477526070542490),(1212,14564376775),(1213,128104850071694),(1214,1094498968963555482),(1215,123707608785049),(1216,131953946189999),(1217,3579078226246335963158),(1218,12654858277971051143182),(1219,10551929459065653248025),(1220,133056142303399),(1221,12282405017),(1222,1292586425275514912),(1223,309504657042854804172140847118),(1224,76170997623352613364146330),(1225,16926990841650492131688462),(1226,11806479192865420607517),(1227,986391685037965471),(1229,29319698144468883111936022),(1230,10551947470165694996502),(1231,8265006123571172868129),(1232,711654512695975969),(1233,37781108803955435071840278),(1234,123153624793184),(1235,12618009843415447429145),(1236,8412683687543608795336),(1237,12765709902292852490266),(1238,1013413832088191132),(1239,1085496717980950733),(1240,126458535796919),(1241,100615582834774),(1242,5866758253904959512718),(1243,26296202859679909463449626),(1244,29319698112917294823981078),(1245,1085494518957400233),(1246,1585333595798052896),(1247,7969961801733878521992),(1248,133605831172279),(1249,87421510402081),(1250,96723215973969593341706272),(1251,4612122915974116999197),(1252,4021768552223655608364),(1253,1013397337668788374),(1254,14161477815),(1255,129207784259659),(1256,10551803352778528759833),(1257,1040455771153162409),(1258,16309420259),(1259,1085463728873529489),(1260,297140974714950986839901093940),(1261,1094478076094898330),(1262,8412701696994047139994),(1263,11437373169657520209951),(1264,1062978719844090060),(1265,14020088512500852293692),(1266,36574286124867380446691360),(1267,36574286084320138514137113),(1268,1288047087694594065),(1269,3874140543242767532066),(1270,8117553796209854595130),(1271,10551929453568162258958),(1272,1040432130981044275),(1273,1026926830597660840),(1274,3039579),(1275,52174511276858908223245567086349860904),(1276,792349332072929274772731658272),(1277,134156727582907),(1278,1585320401323098183),(1279,13873572905823675023432),(1280,517249969341432039186687935647780430217282),(1281,133605160050871),(1282,972895731106177177),(1283,1062978718233125037),(1284,133605160050847),(1285,14497276102),(1286,1117015867454570701),(1287,1085492868750647441),(1288,1085494518957662409),(1289,86441553801713007995387935),(1290,7416487435122425118868),(1291,12987052816778589241376),(1292,1058449279075868826),(1293,120960977658043),(1294,133605428519069),(1295,284755528844462396549617623062),(1296,12618090910408166268998),(1297,309521584070535900715876286496),(1298,133603280773274),(1299,100616052662426),(1300,66498483964537087903039633),(1301,16926990841650492131713038),(1302,127008761110697),(1303,1058448728716075162),(1304,1288047087694561297),(1305,1026944424931295389),(1306,11806208973589042167833),(1307,102816485294234),(1309,1094503914618085530),(1310,13651153631026661310546),(1311,819754099772031030),(1312,1094503917571219669),(1313,12987070831177367224400),(1314,309514329630138468605683433504),(1315,1094503917571096746),(1316,15100985398),(1317,12214599734),(1318,124807925784691),(1319,136901411995702),(1320,130872714015405558066536474),(1321,57128423418805974448898184),(1322,9335079442422691332250),(1323,1085463728604979342),(1324,1121523865061097589),(1325,9298167906338033598497),(1327,69823878784448976383066262),(1328,9298023808193931870364),(1329,9298023808193931911324),(1330,968370137823649937),(1331,126458267320470),(1332,1080947483116838945),(1333,1094498968963571890),(1334,1040432681274695830),(1335,8043645190835213647905),(1336,19647221500728248306376718),(1337,118210050654367),(1338,1040450824424702118),(1339,12765561280206010277919),(1340,111829918476942290041921591),(1341,129204025663563),(1342,11437499272096421175334),(1343,128107534688406),(1344,1445686270402904102),(1345,1040450275608436886),(1346,121510465020054),(1347,1085494518957334697),(1348,16376553623),(1349,12617969311018801094687),(1350,9298276039463032750258),(1351,1080966175754780699),(1352,12987070831177165439005),(1353,1085496717980590253),(1354,26296202859679909463449614),(1355,1346612574749278214),(1356,986391134678106271),(1357,103366643802285),(1358,6936818032816577257612),(1359,864790096045736000),(1360,9298276039463032791218),(1361,102815008735374),(1362,102815008759950),(1363,127008761364646),(1364,9298167934925336166493),(1365,1094503917571063974),(1366,1094503917638443174),(1367,102816753819818),(1368,37783211921949165929889821),(1369,101716571013289),(1370,139100771688618),(1371,128657559011482),(1372,837765749569536142),(1373,1139539913509036205),(1374,842269349196808334),(1375,1135026963334570077),(1376,123159598211216),(1377,9150287705671201398812),(1378,9150566928848098377817),(1379,118208238706845),(1380,133606099574934),(1381,8080642281020750913695),(1382,1585320401054203921),(1383,309521584070553915114117136413),(1384,1116971880478941265),(1385,103366643851418),(1386,842261101920067726),(1387,15101067328),(1388,12550840477),(1389,1026944424327389329),(1390,65289410557456870878118033),(1391,65289410679054060817121425),(1392,9298167939323516395550),(1393,4464634531228745654297),(1394,5030631863957386563715866889134251),(1395,1103511113872875695),(1396,7121262966551994310710),(1397,11806713413031996907552),(1398,8966176093294126874824),(1399,1134986279256858705),(1400,702640713217220636),(1401,14631444683),(1402,64986847196268425388974144),(1403,100616052662429),(1404,133602945056927),(1405,864740062561566745),(1406,7084252339176946802713),(1407,6789108968389319205000),(1408,96218006151313),(1409,1080960128575070224),(1410,824246703410593945),(1411,1445708812606111776),(1412,9298240006267967209642),(1413,1116991675178483832),(1414,846818694760842776950768074774),(1415,66497856869815823421882521),(1416,16617236411973846406574649498386112518),(1417,16107708512),(1418,792729752826003600),(1419,1058442681200779430),(1420,12617998487),(1421,76171477315281164759933111),(1422,8412728729038313152669),(1423,124806650757288),(1424,8412557571359201657000),(1425,1135040163111444597),(1426,9150566931049000927325),(1427,9298249004116675018845),(1428,9150404784419448447030),(1429,129205234262191),(1430,1099011914909573335),(1431,8412710711340798935190),(1432,106394327428017445808078936),(1433,1040432681274720431),(1434,120406858768467),(1435,12953305118),(1436,127004197142558),(1437,8671010152272834715817),(1438,8523364137141049614495),(1439,11437499272096421175318),(1440,8375664084311025746090),(1441,810742502202212376),(1442,128654941454504),(1443,7084369466307731963937),(1444,96768767647783),(1445,990890335050899596),(1446,73148535446313658018480273),(1447,12987052816778924785689),(1448,8966144560948835467414),(1449,11843201539279130247199),(1450,8264843959344669401113),(1451,2398346975798534291481),(1452,8265123235304366096417),(1453,41875225666782005104206695762565955729),(1454,1099011913835569335),(1455,14497276083),(1456,222108664299564),(1457,788217906391629969),(1458,100617193644201),(1459,122408351372412926619615298),(1460,9298240006267967332527),(1461,123315045737123898500644930),(1462,9298248970029465772060),(1463,9150404801458388541468),(1464,9298276025712023183453),(1465,3288653839),(1466,945838393240854617),(1467,96217938993297),(1468,131951059804241),(1469,1058442131310518414),(1470,842269349196734606),(1472,1089970077414260850),(1473,1135039057962213437),(1474,1080983767805583387),(1475,66196547657538609962229900),(1476,170157800778040553344717702170278820536326),(1477,702640713217089569),(1478,113643491624268673533354039),(1479,1094480824873951386),(1480,74960116241692341310070841),(1481,1135035763588341853),(1482,1884385),(1483,10551974491763392094230),(1484,1080969473886527521),(1486,711652310518341665),(1487,56825306493165181198278796),(1488,131953476337832),(1489,9150422813660022513722),(1490,9150593986187239162008),(1491,9298275989428407902297),(1492,9298275991627162722397),(1493,1089950282312065105),(1494,1135039057962475613),(1495,1080949682677227553),(1496,73148683038287243408384145),(1497,16913014908),(1498,74961665925842512922214550),(1499,8043618171432042995739),(1500,12953255960),(1501,1062978719844090065),(1502,1080981568514433113),(1503,120408805474463),(1504,1099011915513651410),(1505,931007081019916751987667042360),(1506,1950091627960090650),(1507,9150454359204419666040),(1508,188030850195478),(1509,1035947771532107803),(1510,1053965470993203233),(1511,1035947769452044381),(1512,9150593952648576835612),(1513,1134993977180651535),(1514,11584825526706189361181),(1515,11585118260681968443421),(1516,1117024664017354841),(1517,1585320401255899168),(1518,133605092688055),(1519,15503655095),(1520,1058448729051619482),(1521,1139531116342124698),(1522,120411020517559),(1523,1035933478015475745),(1524,1139513522344140954),(1525,824246153520562329),(1526,133057081213042),(1527,11812552846),(1528,1040449723704950959),(1529,10551803340134145040398),(1530,15975443353523980795936),(1531,2072806),(1532,8929309596504143314960),(1533,16241926258),(1534,16241279040),(1535,547232368480420023590592848008),(1536,1080987070233772121),(1537,16242188402),(1538,73146838206245638688153714),(1539,133057081131072),(1540,869282149592932502),(1541,846816881224440323224990384150),(1542,128657558823063),(1543,132504037032000),(1545,1040455772025577647),(1546,26297162157915291007500302),(1547,16174686377),(1548,1292583126337929242),(1549,1080966172868272179),(1550,7084369463005371957271),(1551,1292566082363932698),(1552,36574249186331140179812377),(1553,12987070831177367224352),(1554,8117288054694580789388),(1555,12765583798203610259485),(1556,9335137998015013806255),(1558,6899875013320466718864),(1559,1026924631440031901),(1560,123314123386405015691821122),(1561,11806208973589243486237),(1562,1135035759427559515),(1563,68917073743773313178796185),(1564,1080965627676819609),(1565,9150449853955188408377),(1566,9150449837458353037343),(1567,86447125146319662665621518),(1568,1080983769818849307),(1569,129205167079578),(1570,4021809071424283148322),(1571,1540347084392824919),(1572,37783174879836731571675161),(1573,1085494515534741673),(1574,1058448728581857422),(1575,309519768837001462063827255318),(1576,1540279456910983183),(1577,8929309561862144598071),(1578,8043613682685285965914),(1579,846779544954421390),(1580,1085492866602901679),(1581,16107659447),(1582,16711639223),(1583,846824134927031085112714854422),(1584,96723363809152957745070112),(1585,131956428898385),(1586,1062978719843836079),(1587,4868318081493725724197634821062678),(1588,819734300642762767),(1589,12618009843414642122777),(1590,76473487166040116714340466),(1591,12987052816778924843040),(1592,1116971880478400527),(1593,626465367804920604102992543777),(1594,1544751716363321358),(1595,138551418126432),(1596,1080950782457028641),(1597,986375740105891990),(1598,36574286124867380379582496),(1599,1139535512979595432),(1600,11843354684208932642848),(1601,37222278495847171376844260680000602142),(1602,8966144560948835508374),(1603,36574286124865179275755537),(1604,8264843959346414444571),(1605,3579082731495297900573),(1606,3579082731497109848095),(1607,544751652661596248284513599521),(1608,1040455770481967273),(1609,133605831139515),(1610,9150449851754554531870),(1611,1117024661869609017),(1612,96718677800160054364004384),(1613,7932928700348474990728),(1614,68916704736807853516595336),(1615,1040432130981806131),(1616,111834013960417611940257874),(1617,16107708540),(1618,777502515926371432365142917146),(1619,1010265462141132823407404531744),(1620,777456570030584208179836887080),(1621,37783396492986988307603485),(1622,36574286205931623916429337),(1623,1008893188150403102),(1624,9150593946049359388705),(1625,12953190416),(1626,1094501715326394523),(1627,133606435250331),(1628,1080969474289565729),(1629,916113412467674390415538610231),(1630,8966176092744169758924)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2457769,get4 s2457769 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2457769 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8d411b8bf10ef9 0x14743e185510a82 0x1e5c33687bd0d4e 0x11dc47d84cf097a) (w 0xd7c3da8af31776 0x1edc3e287c70f7e 0x16b42d983b30752 0xae43d985a70a5e)) (q (w 0xdce4cf888a86bf 0xfc1d9c0a30255 0x11a626882a2877b 0x4bc1b98a0f077a) (w 0x1eec15c87b306be 0xae60fb80150b66 0x26721afc4230809 0x8121b9c8d9109a))) (q (q (w 0x816189830f0426 0x1c720fcc1f913cd 0x13c639a83bd8b66 0x14be5ee85831405) (w 0x14de5178a611431 0x522c1c5ad0e39 0xe6c230488196ee 0x13ca48dc3bf11f7)) (q (w 0x165c31f49458a6a 0xf744be854708d6 0x27345b74597853e 0x240c53b496d851a) (w 0x1c3460487071516 0x2b8c5c784230dca 0x1c2c54689210e2e 0x1c840fb85ab0b6e)))) (q (q (q (w 0x160c2cb8715053e 0xf6c3898069077e 0x240e03785490a9e 0x266609781270e69) (w 0x31f24b6c58312d9 0x1c1a4cfc4b11332 0x24a44a4812f024e 0x2c24386890d03a2)) (q (w 0x2a341e5819505a2 0x1c5c2d485b30e46 0x1c5414f8721133e 0xf5403483bf0b2e) (w 0x153c2c183db0e26 0x25b438d806f0a92 0x13c20cac9030e1e 0x1c1a4a4c12f024e))) (q (q (w 0x31442581631426 0x232446c841b0c5a 0x1c3448686e51292 0xf2c38582d115c6) (w 0x16a43918aa1112e 0x165c38a829f0e42 0xf540318069077e 0x153c2c183db0e26)) (q (w 0x1c3c4b6806f0a92 0x169c38e43d59206 0x6541ea89210dcb 0x96a0cac5830b2e) (w 0x26643878423121a 0x1c742d985b50e2e 0x1c8c2b8847b0e26 0x94403382490dca))))) (q (q (q (q (w 0x6542a3854d0a9e 0x1c8414f85970e2a 0xe6c25e41958b06 0x1c64269871a87ab) (w 0xef438b4195832a 0x1c562da871c8e27 0x21cc20c48978e1e 0xe74202487387b6)) (q (w 0x195431b858a9207 0xb44486458b8cba 0x1c3c4b6892905ae 0x16d43918b6d1242) (w 0x1b42c187210b4e 0x2d7c38e819507b2 0x7fc04c8b750962 0x160c39084231586))) (q (q (w 0x1a9c2de49498836 0x100e627862d0806 0x1c4a4a4c9490e25 0x25b62c187210846) (w 0x1c742d9806d1331 0x25b40ff8099082a 0x225c18489490836 0x225c1de8bd0912f)) (q (w 0xef418c48978b06 0x237c38c49498142 0x2844a4896d80d6 0x25b6050896c9293) (w 0xa342d38b6d10c9 0x2ec5788a6d0e3a 0x49c09781630e2e 0x1c844a4831512da)))) (q (q (q (w 0x65405088970b06 0x2c040a449498e12 0x16f24b6c709025e 0x1a9c2358235077e) (w 0x11c4490899701e2 0x279416b890d0d42 0x1c8c5b68a230af6 0x1c5c4b6871d0b4e)) (q (w 0x225c39081950e3e 0x1c3c2c1894916de 0x2ec38943bd877a 0x18dc282871a8e27) (w 0x288c2bd890d0d56 0x65438f872316da 0x1c2444b85830e42 0x1c4a0cac6e50e1e))) (q (q (w 0x2dbc1448709034e 0x160c3908195051a 0x1c541de84f10e1e 0xef645a88d8832b) (w 0x2f02278c0cd1385 0xc41cc45818b02 0x5641d9403186ea 0xbfc0cd4375807e)) (q (w 0x69c55342fd85fa 0x59e0b38b628733 0x2b1a1d9c1631609 0xdc343415b82b6) (w 0x2a4201bc11d0232 0xa5c42045838846 0x1c2644284be8dcb 0x202a389c30b13ed)))))) (q (q (q (q (q (w 0x27ac2bc47158b66 0x225e2d288408e2f 0x28ba45ac3110f85 0x1dd441a806700ca) (w 0x25b614b827c9293 0xb7c55483290e01 0xf64405893d09a2 0x16cc19b87c31082)) (q (w 0x20b450885b50b5a 0x267e4d78843103e 0x1eaa4e1cc530f21 0x1cf24f3c7e9133e) (w 0x237c04080a1023a 0x212c30f82c3046a 0xd40e8830f0c5a 0x1e04107820b051a))) (q (q (w 0x27de3ba84d5034e 0x284e5eb88c117e5 0x5e440584890979 0x1c041cf80390dbe) (w 0x17243398bf313a2 0x69c16387910c4e 0x1dd4106820f03a2 0x20b406782e1025e)) (q (w 0x1eac421871f0e7a 0x27a45fc883a82f3 0x1dd4188862d1096 0x274610980cf05c2) (w 0x27443e182271075 0x210c097877502f2 0x5e63d5871f0e7a 0x74c28d86070d19)))) (q (q (q (w 0x164c0f1801b0052 0x11c020401b81f2 0x17d430581e10432 0xc3c0f08257036a) (w 0xb1c5fd87c30622 0x17a442586210c5a 0x5e401a8bf31426 0x20743ab873d019e)) (q (w 0x1eac38f82e1025e 0x239c00d40299086 0x16b4372827c8037 0x5e625e86770c3a) (w 0x86610982271169 0x10d44e4818b13b1 0x164c1d683ab07ce 0x1ac425e8a910b22))) (q (q (w 0x301a12bc4890cda 0x202c244863b0652 0x10d431d45f58e3e 0x1c042fa883a8c0f) (w 0x1a3614a87128c17 0x187c34686351329 0x8340e885ad1082 0x85410b866d0ce6)) (q (w 0x2eac46384bd0426 0x5840af87c30dbe 0x202c244883b0c16 0xb840978775103a) (w 0x17d4380460b8e3e 0x32a22fac83b02c2 0x15643088295111e 0xc3c31d8215103a))))) (q (q (q (q (w 0x16442fa87c3118e 0x19bc31b85cb11ce 0x1b7c5d584bd0cee 0x182c244803f1076) (w 0xb840148c031016 0x4bc3d587750e3e 0x2a5c0e940299086 0x31b20f7c2c703de)) (q (w 0x1e044e1455985ea 0xc3c146883b105a 0xb7c163861f0c5a 0x1dd22facbfd0eea) (w 0x17d45f642198432 0x182e1568c048beb 0x1eac51782651431 0x1b96114883a8d1b))) (q (q (w 0x28bc3ae82651701 0x29b2389c77503b6 0x24438087910c16 0x182e3ba8081010e) (w 0x18ea405c5f50f55 0x98c46f488f8846 0x221456387e8916b 0x225a442c3e902b2)) (q (w 0x1eaa44bc701086a 0x22cc3ba850511b2 0x1e443c080ba9387 0x1f0c4e1828d052a) (w 0x21044e8c7750b6a 0x69c05d49e98b5a 0x1dd43728baa9473 0x231c2448bec8dcb)))) (q (q (q (w 0x1b9441d82270f86 0x12fa52ec2130eea 0x238431a86730c0e 0x89c3e185a71086) (w 0xfa438086e51076 0x22cc3ba8a5d0e3e 0x38c50c46078426 0x2cac3ba4a5d85e6)) (q (w 0x29de076853694c3 0x2e0452e8a610ab2 0x1dd41138223043a 0x1eaa2acc8351076) (w 0x1fa22acc5590c0e 0x20449746078e12 0x187446c827d0f86 0x2eaa384c8b30c6e))) (q (q (w 0x22cc25d84bd110a 0x269c3f448858962 0x1fec23583bf07b2 0x19dc442847108ee) (w 0x301a442c7010cba 0x210c44287090526 0x20ec380819d0b4e 0x12fc44b88428e13)) (q (w 0x18d431b8673110a 0x270c5f648859166 0x16d43e18293110a 0x1c24107803f1756) (w 0x20d438085590eea 0x274c5c047099076 0x237c16f826313ee 0x169c0eb80a11086))))))) (q (q (q (q (q (q (w 0x69c3c087c30416 0x1564459877503ee 0x2216416883b106a 0xfc0518bab0c0d) (w 0x19cc13e819d041e 0x18b431a80810c2a 0xc2414986790632 0x156425888b30eea)) (q (w 0x1e44384871f0e02 0x181e41d8c07110a 0x26ac0f785e50045 0x187c45d80890cee) (w 0x95c3bb8179097a 0x1c7c3fd8b2705c2 0x2eac07080ef1086 0x275c0ce85a70dbe))) (q (q (w 0x3342fa81d10416 0x1d5c44287910c0e 0x156445987750faa 0xc62011c83b0e02) (w 0x1d7461689f3185e 0x2cac62681db007e 0x20b401187ab1292 0x12c43ba881f106a)) (q (w 0xa544e340238ab2 0x210c4208b7502f3 0x1bc3c88ab50b5a 0x2f8441d882d0e26) (w 0x1f0c59581db145e 0xfa438f8c09106a 0x1dd42ac89490046 0x179400d41ef81da)))) (q (q (q (w 0xb8425e86770cde 0x169c0778843164e 0x1b7c5d5883b0bea 0x1dd40668095062a) (w 0x8c1f4871f1166 0x49a00dc1ef0f56 0xfa42d380950052 0x6c0f780231076)) (q (w 0x20ec447899a8037 0x24461f83a5073e 0x1e4400d873d1166 0x3744cf87fa8047) (w 0x313450587ab1312 0x47408c8035041e 0x169c00d873d1166 0xa641a87751076))) (q (q (w 0x83462681d11015 0x1dd401a811703df 0x95e00d873d1166 0x156606e83d90ff5) (w 0x15643d5806f145d 0x20420a82570236 0x22cc3ba883b0052 0x1fa441a801b0e7a)) (q (w 0x14e42dc40298046 0xbb455a820309d6 0x1c4c105838d0712 0x12c43ba8b2b03b6) (w 0xf843fd4257906a 0x1eac06780dd0e3e 0x217c223844904ae 0x207c08d88a10e02))))) (q (q (q (q (w 0x20d400d873d1166 0xa401187e90f22 0x210c31b89d08047 0x20ec25f85a70cee) (w 0x20ec31d88b3073e 0x20d4014841b0046 0x169c4f488428047 0x212c316883b0053)) (q (w 0x472011c8350046 0x27dc42589e70c16 0x270c16f87fb0c5a 0x169c2fa884301ba) (w 0x1f0c00d873d1166 0xd43c0828d03ee 0x1eac0eb81d1041e 0x8c0d3820b03b6))) (q (q (w 0x20b441d8775106a 0x95e1ce88d68047 0x46c425862d0051 0x22cc0f787748053) (w 0x7bc01a802883df 0x8c06688351076 0x8e00d873d1166 0xe140f683530371)) (q (w 0x1944024804b07ca 0x1f543ab8bab0fba 0x95411486df103a 0x174410e82231702) (w 0x18b418982190bda 0x6c39e811b1096 0x22cc3ba82270f86 0x1b7c01c80230426)))) (q (q (q (w 0x6c39e87750452 0x2e22014c83b0046 0x12fc25e8353000a 0x22a42e886730096) (w 0x238416f86330c6a 0x1f543ab85a71086 0xa410988b3103a 0xe411387c30dca)) (q (w 0x1dd441d82290dbe 0x1a3400d873d0046 0x20ec111821d1702 0x8c3ba8029019a) (w 0x13da002c715106a 0x20ea00dc1c7037a 0x7ec5a04005800a 0x2ccc5578a9e8047))) (q (q (w 0x1eec11f8c4b043a 0xa60d3820b03ee 0x82c5998023059d 0xa43e04023834e) (w 0x31d2014c1f703b6 0x6e63da8c5f01ba 0x28402082290f81 0x7dc0d3890b0416)) (q (w 0x184c55341bd91be 0x19403481a711ba 0x1eca0f6c8df037a 0x6e20f7c1f715f6) (w 0x1e5c0f681ef120a 0x69c46e80810052 0x1bbc050872b00d2 0xd40fb88df012e)))))) (q (q (q (q (q (w 0x11c4647899c8373 0x37432e896b0be2 0x10a439587b518be 0x7b400287b30dde) (w 0x9b414287c51782 0x83c0e2819b054e 0x19404b805d0372 0x75c46e80a100d2)) (q (w 0x1e5c0d387bb037a 0x237c04081f70052 0x9040cd40299666 0x1760fb80290f76) (w 0x7dc02e821d0f81 0xae429c405d96ca 0x274c0e5850b0f82 0x82c13181d70336))) (q (q (w 0x1eec014805d0f02 0x1efc0fb8761034e 0x25c4b8402983ee 0x1c3a02ec1f703be) (w 0xf5c3a141b981ae 0x16cc37f41bd800a 0x7b6146878083bf 0x7be53e8b490585)) (q (w 0x86611b861d0b96 0x12113cb010dd1 0x11d447542859556 0x89c5ce42a788e6) (w 0x89e097814f0dee 0x1a0215cca6b0009 0x1a3c00242cf997a 0x1bfc045878e86a7)))) (q (q (q (w 0xe2443e8c668713 0x139c13343e19012 0x139e247846a84cf 0x122a6c54d0009) (w 0xbe458545598abe 0x14e22afca3705a6 0x248c6328af309d6 0x80c1058837107a)) (q (w 0x2c2c2f2c2d303f6 0x312c41e45ed905e 0x20bc51b85ed0beb 0x17d4417460783b6) (w 0x2b0429c460b83b6 0x49c26485b9095e 0x19c020806f129a 0xbdc1b7820b09d6))) (q (q (w 0x248c0fd89550406 0xb541698b0b178e 0x76c4178607146e 0x2af458544c98c16) (w 0x181e0ed8a3712ae 0x30f43f588db13dd 0x1e4c037873f14be 0x6740d3803f00ce)) (q (w 0x17944c8820b0992 0x2c2c5e381fb05ee 0xb4c41788230abe 0x76c16a8235146e) (w 0x20bc2fa8607006a 0x158440641fb83b6 0x16d42d98b25187a 0x39c3fe85a7108a))))) (q (q (q (q (w 0x3b439f80cd01e6 0x2a62264c83d03f6 0x20da2afcab700de 0x18f400244c98992) (w 0x17d656480048bcb 0x12ea303c5990795 0x2b5c39a460b96ea 0x18f62d787348c77)) (q (w 0x1cec0ca81350f81 0x1a3639a85b30d03 0x17c432a8c5113dd 0x1a3e04886770cda) (w 0x1bba36fc08114d9 0xb7c16246e5844e 0x15a45e046e981ba 0xb5c59547019266))) (q (q (w 0x1c4e2d6882e8e13 0x20c428c858f0aa2 0x1426a894f18ca 0x20a438481db0d72) (w 0x1c4a38ac0151056 0x25dc11a878b1126 0x82c0ce882b145e 0x1c7e00a882903b6)) (q (w 0x6445738b5d0359 0x39c03685a7060e 0x2cac184882b0e3e 0x1c7e00a882903b6) (w 0x814128802710e1 0xbdc10081ad0d1a 0x2cac38f818f0406 0x76c184861b0c6a)))) (q (q (q (w 0x44c38a80151052 0xc4409e86d8804f 0x1c2401382130452 0x18d4414882b002a) (w 0x8dc1478ca8804f 0xe7c4cd4205836a 0x1c26433811d074a 0x1c4a38ac087084a)) (q (w 0x2c5a389c82b0176 0x1c4c402471f843a 0xebc30c8a308e27 0x1cf647e80048c33) (w 0x1233dc67b0e7d 0x90c00243d787ae 0x92612480048487 0x122b1c5630009))) (q (q (w 0x159c00245698ad2 0x15262a480048acf 0x122a3c5470009 0x134c002454b8a96) (w 0x15b629d856c89a7 0x122b7c53b0add 0x14ec26b425184a2 0xf361e6800489af)) (q (w 0x121e8c3d10009 0xf6c00243dd87ba 0x15ae29d856a87b7 0x12129c53b04a5) (w 0x220c002424f849e 0x135629d84d48eaf 0x123bac97d0009 0x25d4002463f8c7e)))))))) (q (q (q (q (q (q (q (w 0x1e4649980048eef 0x122b2c5650009 0x2174002475f8ebe 0xfce1f980048f57) (w 0x1228ec51d0009 0x280c00247438e86 0x1f0e52080048f67 0x123eaca1d0009)) (q (w 0x14ec2d0460f8c1e 0x1fa651280048b43 0x123fdc9fb0009 0x2a84002436386c6) (w 0x207658d80049017 0x1240fca8d0009 0x2cb4002482d95da 0x20ee29d8b22906b))) (q (q (w 0x12413c53b104d 0x1dac002484190f6 0x210e48780048ed7 0x1242ecb5d0009) (w 0x2d4400244ab8956 0x1906320800490e3 0x1243dca890009 0x5ec0024883948e)) (q (w 0x22164ea800482f7 0x12447c53b1785 0x24ec00248979782 0x23f64e080049167) (w 0x1214fc29f0009 0x93400240fb81f6 0x23364668004849b 0x12123c2470009)))) (q (q (q (w 0x28240024847908e 0x248e4bb8004921f 0x2ec2497c53b1699 0x241400249338a76) (w 0x24ee5568004920b 0x124a4c9db0009 0x69400248f391e6 0x14ee29d8ca4834b)) (q (w 0x124a6cc930009 0x11f400241a18342 0x253e642800488fb 0x124aaccb70009) (w 0x32f4002487390e6 0x25d651d800492d7 0x1223dc47b0009 0x14bc0024977996a))) (q (q (w 0x165e2cb80048a5f 0x122c0c5810009 0x2474002497d95f2 0xb3e1678004923b) (w 0xc42002c7010009 0x21fc3d4470183c2 0x115e22b8ade9313 0x2c7c59d84d512e9)) (q (w 0x76c0768a3705da 0x266c2da8b689337 0xa0e0ed80ed0506 0x20ca4cfcba7101d) (w 0x1ed2141c5b50506 0x1eec57a87bd14be 0x2a142cf84ae9383 0x286c0808967098a))))) (q (q (q (q (w 0x318c5838808898b 0x82c1098c590622 0x1054526841b12de 0x131427683350832) (w 0x29cc09782831382 0x256c16b812d007e 0x3b451b82d500de 0xc9c2f643358146)) (q (w 0x2aa420d8839100e 0x10542d385b30b5a 0x20cc4148c4b185e 0x3b451b8a73025e) (w 0x205c051895b05ae 0xb5403783350abe 0x2a1c414433581da 0x754122819b1066))) (q (q (w 0xcd40ed84d7102e 0x105405b817c898b 0x1c413780ff135a 0x29cc26282d100e3) (w 0x28c09681d5007e 0x2de141833501da 0x14cc61784a90061 0x13cc54383370a5a)) (q (w 0x20a450885a70b66 0xf3c03782d11066 0x81c40b84d7016e 0xcd40ea81db1596) (w 0x3b4051812d007e 0xf6c0ea80708063 0xc42f282510fd2 0x4b401f8a730506)))) (q (q (q (w 0x2b3a018c0ed0146 0xf6452f4071852a 0x15443e140b781de 0x10543778bb50982) (w 0x1e4207fc7c50f6e 0x55c268870f10d2 0x22ec47385ad01fe 0x19b433787c10b96)) (q (w 0x1edc25d83af0cee 0x1eec018879712de 0x1b343e381270d12 0x105420d812d007e) (w 0x9be401867481ff 0x1a9c3e085bd181d 0x1edc1d784bd0cda 0x8dc137870f02ba))) (q (q (w 0x1b3407f83bf07b6 0x4b4093803f0d12 0x3fe01887970f8e 0x19cc2208c230f6d) (w 0x32ac20d86270f8a 0x1c3c11b84150cea 0x3fc070895500da 0x1f1c3dd80b70f6a)) (q (w 0x1efc05180310f2e 0xa0e0978ac681ff 0x77c221806d0829 0xfc14181490d82) (w 0x4bc05181270256 0x7f43f88204866b 0x105448783bf07b2 0xf6c3c844a98892)))))) (q (q (q (q (q (w 0x208c4108837040a 0x22ec18782950952 0x19dc33686370b96 0x294433b44a989a2) (w 0x130647a84bb0426 0x13163168615167d 0x1df2296c8e51441 0xcb45d245338b6e)) (q (w 0x17b62d5877c8abf 0x15444f1848b0b1d 0x19be0a08a4e8917 0x17162c781eb0b89) (w 0x83a33ac13b0a11 0x1a260d18221007e 0x1b063c2813f0a11 0x1cc2d4862b0bd9))) (q (q (w 0x1e1409b87268bdb 0x1bbe38585b700e6 0xff619983fd06c9 0x1bbc3be81350a11) (w 0x8cc3c745098e16 0x1bbe03b85088467 0x4bc37783050195 0x1eee04a862a8ddf)) (q (w 0x18aa118c2310899 0x9a451f47e99492 0x1dc0614803838a 0xc1409780951047) (w 0x2b6c26648698a12 0x1fa203fc07f0206 0xb444a877d10d2 0x422081c6ef0a12)))) (q (q (q (w 0x1424097849d00ca 0x1bbc05981030f76 0x17dc0328106893b 0x2cc284812f056a) (w 0x249c401805a8f77 0x1942d78adb173e 0x4bc3c480950c56 0x1df424e80b30a12)) (q (w 0x208c37781030f76 0x2ce2848305025e 0x14240978077020d 0x17dc11d877c8207) (w 0x40e3c285090206 0x4542a583fb0ae1 0x15ec35086551176 0x10541e081ff11c6))) (q (q (w 0xa3405f82b308e2 0x17dc18e81110f06 0x19403680e900d6 0x1c9c315877d00ee) (w 0x4bc3c9810301c2 0x4428485ed0f2a 0x136059804d009e 0x16c43be825d0c55)) (q (w 0x136284812f009a 0x13451983050999 0x1424097878900a2 0x30da026c0b30026) (w 0x4c519802f00aa 0x1560708128809f 0x4bc2fb877d0c56 0x13405980110a12))))) (q (q (q (q (w 0x4bc09241039492 0xc7208ac04d0a12 0x18ac3be80b50466 0x40c0978a49022a) (w 0x1a942bd40b58166 0x10541d488e3096e 0xa3444a822b00b2 0xc140368b29018a)) (q (w 0x1df402685ed0f2a 0x1c9c33787930c56 0x11c45248785022a 0x40c2848107016a) (w 0x1ac2a54125825e 0x1641c8833707f6 0x4bc3c488950456 0x31c1fe845880b3))) (q (q (w 0x41c3c4806d00b2 0x49407d812f0a12 0x1c9c337804d0022 0x18ac3be81030f0a) (w 0x14243b78a49022a 0x2d405980130f12 0xb444a8364809b 0x4bc3c4804d005e)) (q (w 0x454315877d0a12 0xc72026c0b51492 0x4bc03e80b915d2 0x225418e40598a12) (w 0x134088802d00a6 0x454315877d00b2 0x4bc0598a490206 0x16dc360404d8a12)))) (q (q (q (w 0x2d1a029c04d0d92 0x136026805300e6 0xbc226807f0185 0x1c9c09c853280a7) (w 0x16602686eb00e6 0x1bac02c86750f09 0x134c5b4404d809a 0x1fe65887c480b3)) (q (w 0x1e5c386814d0f3d 0x1aac2be88368167 0x2e62f18678816b 0x30e0c781d50359) (w 0x1fba063c1b90f69 0x19cc4ac84bd1912 0x40e31686350c3e 0x1c3c25e80d70bfd))) (q (q (w 0x40c18789f90f6a 0xa5406b87fc8207 0x172c4ac80c716de 0x40c2f784bd0cee) (w 0x216c2bc40c784ee 0x67c13c4103852a 0xd6453a411584f6 0x67e2d586e4824b)) (q (w 0x6b660581531619 0x162421284291349 0x6e625081ff033e 0x23ea119c5a71011) (w 0x8cc53784b70786 0x195c32a89010cda 0x7fc0cf81b9035a 0x12842d584710936))))))) (q (q (q (q (q (q (w 0x6b62d38b98833f 0x48c0dcc03f0029 0x6b43db814f01c2 0xa8c097819f0102) (w 0xa8a091c4a10b56 0x48c250812f158e 0x54c5aa41238b56 0x53c57e87b6829f)) (q (w 0x48c2d4814f8dca 0x139c63941238b56 0xa7c0338870833f 0x8ce3c481ad8572) (w 0x1e3411984d30f15 0x252c46a811a8467 0xd9c2e1864d0076 0x8ee047864511d6))) (q (q (w 0xdf411d84810875 0x1e1c63789bd097e 0x1174026877f0e8a 0x20b211dc23303fe) (w 0x15dc31f84fb065e 0xefc44b854f0b4e 0x19c432a8859080a 0x1e4c471823b0cda)) (q (w 0x8cc0ff84d30b5a 0x1dec3c7878b0962 0x2a4c0d4423b9496 0xf441f9889704ce) (w 0x1e3c4d784ff066e 0x134c14287ab0386 0x1e2411d83390f16 0x2ca434289fe8353)))) (q (q (q (w 0x1e4c3bf878716ce 0xb44030810a8477 0xae6132825284f3 0x8dc61d85ad0f51) (w 0x1aca1acc27f04fa 0x2882198c33109c6 0x22ec469866d13fa 0x14b452143a98cc6)) (q (w 0xea4230839b0742 0x1a4c65d439b8786 0x7be11b81ee8783 0x135a1cdc4770735) (w 0xea423143d190f2 0x112c38e43a98786 0x138419843f38f52 0x201c211883687fb))) (q (q (w 0x10ee01f89b48853 0x1e3c4c488bf03f9 0x20320fec7a90e3a 0x2d0450a444b96e2) (w 0x31fc00d83190682 0x82c17d806700c2 0x135c0ed8a2f1432 0x16a42d580ed154e)) (q (w 0x28dc5d042fb802a 0xbd45d0431981da 0x3b418c820718ae 0x542d382fb0346) (w 0x256c1038c5685eb 0x12ec40442fb81da 0x2d1218cc6350ce6 0xc3a22cc8330446))))) (q (q (q (q (w 0x3b40944463852a 0xbec107431b8636 0x12860b08ad4893b 0x2afc3f984b91685) (w 0x21bc097816516f2 0x4a440382ef05d6 0x229c0768c0d093a 0x83c55181a30942)) (q (w 0x16d462681f703fe 0x2a9a0b2c2f50636 0x2cec0d1831b89ae 0x66c58f8330893b) (w 0x1276175849d0663 0x256a250c99b09ad 0x12742508aa7040e 0x76c18d416582ca))) (q (q (w 0xcbc2b78586893b 0x5744bc83410b72 0x316409381c70036 0x28dc29b8067163e) (w 0x135c0768b41145e 0xbd410583fd154e 0x154449a401b82ca 0x6e24e801a838f)) (q (w 0x12760cd80ed146d 0x6c0d1820707fa 0x128655288ac8037 0x20e42d984291445) (w 0x20dc16b87bf1066 0xb34094812f0942 0x1efa106cc4d041a 0x30343fb44a194ee)))) (q (q (q (w 0x18bc47389e3186a 0x28bc41b88390622 0x99410682130942 0x4bc09682d705e6) (w 0x8360ff80ed0252 0x2c2c0cd81f90df1 0x83a250ca9f104e 0x12844ab81a308b2)) (q (w 0x834183840f02ae 0xb5c0768129025e 0x25ec26b84f2841b 0xcc619889570346) (w 0x8d41e189970fed 0x10a2207c5410a7e 0x216422cc57b0b66 0x20cc41b858f0d6e))) (q (q (w 0x116441944a19072 0x146a22cc8370aa2 0x103c0f581850356 0x1a8431b86a7061a) (w 0x15441c184590d56 0x109c4f541ab906e 0xc342bd857903d6 0x1aec35b863710b2)) (q (w 0x250425081ab13c6 0x1efc2a8878d0ea6 0x6ae12a88371072 0xcc2207c2fb10f1) (w 0x83420781ff0356 0x102c27a85788357 0x18b4318865510b2 0x25445643318626)))))) (q (q (q (q (q (w 0xf0c55b87f6884f 0x4bc0908331077e 0x4a4213808109ae 0x154448880e3025a) (w 0x84c41b88390f7e 0x103c0ff82fb041e 0x59400d820d0356 0x255c24e412185ea)) (q (w 0x4841fe877103b6 0xf441cc41218036 0x5400d8121034e 0x24344b187c68243) (w 0x6ae640846282cb 0x3aa106c4431409 0x319440b40eb8922 0xbd600a84e509c2))) (q (q (w 0xbee479806f122d 0x188440b88770585 0xbec11b8a7d0c2e 0x5433487891722) (w 0x16b440984f3033a 0xb7c27284e309c2 0x23b454f82f50f46 0x169c0cc81970326)) (q (w 0x16d440d41939036 0x37460c41938326 0x5043e04197933a 0xbd63f688448333) (w 0x5960b2890d0f2d 0x15e42be855105e9 0xbee1b786ac85eb 0x217a198c193066d)))) (q (q (q (w 0x64c44e43378326 0xff60c9843887a3 0x1132207c1931351 0x64c3c844278326) (w 0x66e0c9819a8873 0x113a226c1930edd 0x64c251444f8326 0x12760c98a5488b3)) (q (w 0x2b6a250c19314bd 0x64c59044a38326 0x13860c989f28973 0x21c2271c193165d) (w 0x64c4ee44e58326 0x91e0c9824689eb 0x2c72284c193108d 0x64c519452d8326))) (q (q (w 0x14fe0c98a0e8a67 0x124a2f6c1931091 0x64c0f944938326 0xd960c9836483e7) (w 0x316211fc193047d 0x64c4a745f78326 0x18ae0c9896a8bff 0x24f217ec19305f9)) (q (w 0x64c167463f8326 0x160c98004859f 0x8c205bc193016d 0x64c02742318326) (w 0x14e0c98052809f 0x6b2331c1931939 0x64c21f41ad8326 0x10fe131880a8327))))) (q (q (q (q (w 0x2ada337c08b12d9 0x2c44058467587ba 0x28f21bec37d015e 0x1f62349c323064a) (w 0x16b43eb46b38b4e 0x1134074810a8d83 0x2a4c54382668ddf 0xf5c2698897120a)) (q (w 0x141446c879884cf 0x1f2c23b84608df3 0x22ec353869304ce 0x1f6414a86f90c5a) (w 0x16b42d387b10fae 0x1f4419183210b6a 0x236410288e084cf 0x99c3e6476f85be))) (q (q (w 0x16d43d842678b66 0x326436047718282 0x169c2da87d90f62 0x1b3c1148c4d0f32) (w 0x197401a80390c6e 0x1f2404880df0d6a 0x16cc3e6877104ce 0x37e3e88323063e)) (q (w 0x20d419883fb059d 0x99e269875f135e 0x152206fc0df0ec5 0x13ec2a7893b0eca) (w 0x18743508b8d0af6 0x108c202865d0caa 0x1ec43eb87cd052a 0xc7c2da85ad0b66)))) (q (q (q (w 0x1f243e884d30646 0xb3c0188762859f 0xb1a35ac0df0e5a 0x172c0e88c9909e2) (w 0x199c39e809d0c6e 0xca423085190de2 0x1f6416f84770b9a 0x169c3d887d70f9a)) (q (w 0xc842da85ad0b66 0x1f2c06f872d0646 0x1e643e884d3035a 0x1be2167c2cf0d6a) (w 0x108c3e48763066a 0x1a9c31b86a10af6 0xa5434985510d36 0x1ec43eb87cd0fb2))) (q (q (w 0x16d42d685b30b4e 0x1f4406f872d059e 0xc7c1af40df8f9e 0x32440cd42cf8646) (w 0x1640ed86410a4a 0x37c3e9405989a6 0xca62d987d281bf 0xcd616788e518dd)) (q (w 0x2c7a1afc521140d 0xd7e1af85170eda 0x7dc3d8858b0d65 0xcd421180df0efe) (w 0x88c1074335859e 0x202c121819a8447 0x1e0454989bb0b4e 0x1dfc3e8876309a6))))))))) (q (q (q (q (q (q (q (q (w 0x12da121c5ad01be 0x90c3e744b788e2 0x2fd43cc42438fa6 0xc432587d9051a) (w 0x1d8c1d385a7167a 0x1b3c1d787d30f9e 0x49c01a812f02b2 0xc7c05380e11122)) (q (w 0x1dfc0fb87b10642 0x4bc19a432181be 0xabc14687d70e4a 0x69c1cc871f0512) (w 0x1f4c3e787d10ec6 0xa263e480df0efe 0x2d8a157c7cd0642 0x237c3b1432182b2))) (q (q (w 0xa2406f877f014e 0x1d8a144c7cf0f9a 0x1f5c37882b114da 0x10141678081084a) (w 0xc8c18f87c91792 0x1be2167c0df0efe 0x169c53687d9051a 0x29c3e987d10ec6)) (q (w 0x1dfc0fb87b1059e 0x18dc32d87cf01be 0x8d42a2869b0d32 0xabc388814d0512) (w 0x7dc3d88323064a 0x1f3412180df0efe 0xabe16e8bd48513 0xc7e1b7840f08d5)))) (q (q (q (w 0x1f3c06f87810efd 0xa3437c86b2866b 0x1cb40a087d3066a 0x1dfc0fb87b10512) (w 0x1f443b187cd01be 0x8d42a2869b0c6e 0x90e1218323064a 0x17c418986f30239)) (q (w 0x29416743238c6e 0x20414683230cba 0x50412188df1666 0x7dc3d882890e5a) (w 0x37c3bf81a70f9a 0x327a06fc7cf0ec6 0xca406f42438102 0xa260798be081bf))) (q (q (w 0x141c19683710c1d 0x70c2d985af0b52 0x220a0e1c2850f56 0xc9626982cf89d2) (w 0x16bc21c83db0681 0x134c4f0832d0653 0x278219ac5a90386 0xcd626983350666)) (q (w 0xccc1b8c5b30c1d 0xc9419a850d0b52 0x16a419481c2880b 0xcb41b841c3880a) (w 0xc9419a850d0b52 0x36c08d41c38386 0x37c04143258076 0xca61798ad28107))))) (q (q (q (q (w 0x66a111c1a30445 0x26043d44335854a 0x15ec2aa89ea86e3 0x128c26644058afa) (w 0x13a62db87c6881f 0x13a2278cc770f8d 0x13a609d880f0272 0x255c55e8a370335)) (q (w 0x16ac64b450783b6 0x1e61e780788a1b 0xf3e06e8c1f0231 0x37c23a84730ab9) (w 0x13a627487408a2f 0x18aa0a2c1450cf1 0x12ae26984ab123e 0x1486198862b1505))) (q (q (w 0x66a292c3db0829 0x169c57281dd0346 0xcb42d38ae483bb 0x19cc23c860a8abb) (w 0x20f42bb86a90ff2 0x166408781951012 0x7340e580c1025e 0x13ec2ae819b0a02)) (q (w 0x1842a781dd1276 0x22cc2a688970492 0x106c14f83db129a 0xe2c2d285250abe) (w 0xe34291851d071e 0x12ac29081c3065a 0x10e2087c4d30aca 0x72e26983db08f6)))) (q (q (q (w 0x1e3c41e8c990f51 0x16020e6c83f0f82 0x43c0e5852507b6 0x10742ad837e821f) (w 0x19b425e8c230696 0x11dc2f4884b11ce 0x169441f41dd81be 0x142b388968697)) (q (w 0xdfe21284be800b 0x31aa1c7c48910a1 0x10962f588d3073a 0x11ee25f868f0e75) (w 0xa9e19287db054d 0x149c01a80cd0a0d 0x171c08c432593de 0x31bc40444ab84f6))) (q (q (w 0x22ba247c471091e 0x724062451d94fe 0x1dc221816f137e 0xbdc0ec895a8393) (w 0x255c499804083b3 0x46c2f385928a43 0x20fc39d8c791706 0x97c1c386d08a4b)) (q (w 0x2e0c3aa852501f2 0x6d42f488e70bc2 0x318438e883f132a 0x1cec08d884b0c5a) (w 0x318429281eb0612 0xc2408d884b0c5a 0x17045b0425f8e76 0x241bd801f03e2)))))) (q (q (q (q (q (w 0x46423280f90b26 0x212c45d85e111ce 0x37c23f862d0c5e 0x3e62d488088013) (w 0x2d5a0f8c8df0029 0x328a184c7c11312 0x1c7439d83091892 0x6458943098f52)) (q (w 0x20643aa85ab107e 0x1ea411b871d0e76 0x37c07780f301d2 0x1f9c44f8c9686f7) (w 0x172431685271866 0x31e415786270c3e 0xc2437f837b0f82 0x1cec0368065019a))) (q (q (w 0x8dc074871d01de 0xdee3c780f30f52 0x1cec09b8b130d19 0x255441943878e3a) (w 0x237c1bd45259056 0x54415806b00ca 0x4ec4f2437b8a4a 0x64c41e8809052e)) (q (w 0x64e238841b088a 0xe1c09d84911011 0x1424415455b8e76 0x153c1fd83310326) (w 0x19c39d86ff0a96 0x259c27280a30132 0x14261ee837b08d6 0x20cc44b857f0f55)))) (q (q (q (w 0x102419c855d9056 0x2ef425d866d0caa 0xdec23584710712 0x1e3c28487e707ba) (w 0x169463d84ae8abf 0x259c2ae8341065e 0x14242aec09508d6 0xdec404855f0f1e)) (q (w 0xe7c4f7456587ba 0x16c43e0457f8e76 0x1c7454781e90b03 0x1ea423888190eaa) (w 0x1f020f4c0df1012 0x166614682b711b2 0x5ac41f80130196 0x7a45f1844d00ee))) (q (q (w 0x1ea4235884b0c5a 0xf741bd8967089e 0x32c31b859883d3 0x5ac33b883f0026) (w 0x12f45f1844d00ee 0x7a4293857f151e 0x1cec22787a908e2 0x11ac28487e71012)) (q (w 0x7a61ee837b12ce 0x2440f486190db9 0x20242af85650e76 0xf741bd846b08e2) (w 0x7a63c785090fce 0x7a22afc54f0b21 0x15745cc41e98b5e 0x20241ee837b0b62))))) (q (q (q (q (w 0x7a43c785090b5e 0x1f0400988e88a13 0x1dc09f81410dba 0x124437f8809089e) (w 0x1cec1c3855b089a 0x259c0f4812f0a12 0x7a61ee837b08d6 0x521fbc3f70a95)) (q (w 0x2f8c41f444f844a 0x6ac5f189888a13 0x18dc3c787c1039a 0x73641e8c6f0cee) (w 0x7a60f488850b2d 0x7a60f4888511f9 0x7a4128865f0a99 0x2adc1bd83dd08de))) (q (q (w 0x1bfa0f4c3dd06f6 0x20240a087e70e2a 0x156e31c882a8a9b 0x1ea41c38989151e) (w 0x20aa2aec1f70f82 0xd941408c39125e 0x7a40b583030932 0x9040fb806700c2)) (q (w 0xa06037837b17c6 0x159641581a71571 0x2e8461c84871055 0x157414080410aca) (w 0xa0600a824100ce 0x2a9c109850f0415 0x11c441588c7034e 0x10c237846b156e)))) (q (q (q (w 0x57c38e880918c6 0x2efc5f5812d0766 0xdec0fb87c10502 0xa063d4806f00ce) (w 0x11ac23885a50399 0x85c2e58ca8890f 0x2eb425e88c70cee 0x26244048c63090e)) (q (w 0x206460481630f82 0x1c7409786dd0f52 0x202423887dc890f 0x284c41f84e708d6) (w 0x121c39d8a8f0072 0x4bc36e87a90e3a 0x85410b872e890f 0xb7c454833b0c32))) (q (q (w 0x1f0440480910072 0x5b40b7873b107e 0x4bc243815717c6 0x20643aa86dd127e) (w 0x37c3c787a906f6 0x5ac4d1871c890f 0xe1c4d1455d825e 0x4c37785658e3a)) (q (w 0x18411a855d0182 0x732060c73b00ce 0x2024238836502ee 0x259c2358457070e) (w 0x20fc24e8be30b52 0xc5439d80910182 0x18411a837b090e 0x1e3c3d4806f00ce))))))) (q (q (q (q (q (q (w 0x98c12a81910572 0xa0400a81e904a6 0x139c40440c18fce 0x19cc3508b4f111e) (w 0x9ec1ce861b0c2a 0x16c441e82971842 0x1f9c3d4846b08e2 0x300459841778dfe)) (q (w 0x51438e84911012 0x11ac339862d08e2 0xa4c13d861b0c2a 0x1e3c1c481770f82) (w 0x1ea4037823506f6 0x30437f87e703d2 0x300418c88d882ef 0x16942d782a9107e))) (q (q (w 0x82c5d082bf0436 0xa34238850f1566 0x69c237846b154e 0x1f04419882b14da) (w 0x1bc033837b03ee 0x5dc12080c10f52 0x128453340c1802a 0x1bc033837b0182)) (q (w 0x5de2b2873a8183 0xe1c0a080eb1011 0x73609781270e76 0x259c4a9806709c5) (w 0x86e060837b00de 0x2adc0edc1db0029 0x1352120c37b00de 0x90400a85131676)))) (q (q (q (w 0x7a43b38ba10a56 0x1bc55b8967048a 0x2a04187424186f6 0x12bc1fa8587051a) (w 0x20f40ce84eb0b5e 0x1c7453180710416 0x20fc3c78471046a 0x94e26a82d70f82)) (q (w 0x6c1b2854d0e75 0x3ac0ec81011682 0x28645b484d504a6 0x1f040e689670a0e) (w 0x254c03081e9002a 0x86c1208ab70496 0xdec033806f0182 0xdec0378ab703b6))) (q (q (w 0x167c50c401b8182 0x2adc4a9801b002a 0x6e060837b00de 0x20f2075cc431065) (w 0x4e462741cd9076 0x264271421b810a 0x15bc2d2856c8483 0x1bc0f4895307f6)) (q (w 0xdec16882450036 0x9562d0846a84a7 0x6a075c37b01d5 0x94c075806f04aa) (w 0x30400dc1e906f6 0x7c60f8882a81d7 0x1aac27385af111d 0x69c599828d0646))))) (q (q (q (q (w 0x1bfc09c87e7010e 0x237c03481f70f82 0x7a41bd80151056 0x20aa129c0eb0e76) (w 0x25c075825591be 0x13e027805284c7 0x14e12982630029 0x804027803308d9)) (q (w 0x5bc248810b0212 0x16a441f403380ee 0x11aa0bbc1770403 0x5dc248803300d2) (w 0xce00d87a906f6 0x20fa0bbc5af1079 0x16a43e08c970436 0x86e3c785b70b5e))) (q (q (w 0x1bfa129ca8f0611 0x8dc04880330436 0x6c3d480530f1e 0xce3f3873b03d2) (w 0x11ec212839f1141 0x4ec3e081f70f1e 0x1cec37f854d1802 0x27ba029c8090fce)) (q (w 0xa3c5b98ca91182 0x236416f88e10366 0x6ce40c85a5107e 0x11ac17d83d30661) (w 0x2304157421b889a 0x29642a04263972e 0x18b462786a7051a 0x140c2d281b3107e)))) (q (q (q (w 0x504131871d0436 0x2a9c26785b10f82 0x20241bd841b17b2 0x7a400d87a9046e) (w 0x20cc41587e70122 0xe7c23d41b3833a 0x2444338141023a 0xe7c4c2840884c7)) (q (w 0x24423d8281873a 0xad41598ba08573 0x4c09280ca85f7 0xe1c03b821b02da) (w 0x89410581d705f6 0x1f0415c813f0dba 0xdec0ce81b304c6 0x14c40487e70e76))) (q (q (w 0x54419882b0066 0xe7425b846a824b 0x6ce2038409077e 0x1f0441f81410edd) (w 0x6cc5ec85b10b4a 0x196c33986210c5a 0x9fc30d86170c2a 0x206411b8091024a)) (q (w 0x1f9c39d87a906f6 0x7a400d80331012 0x1e3c04b81f0824b 0x3ac0198053024a) (w 0x11140e681928067 0x2f8c226833f0826 0x29437f878f04a6 0x11ac4b384a10482)))))) (q (q (q (q (q (w 0xdec01983d91056 0xce39d801b03d2 0x2041c480b70fcd 0x214a075c82b0066) (w 0x79c1a2840502ba 0x20f44e28493061e 0x313c41f85a5092e 0x20cc1bd8755025e)) (q (w 0x51438e86a10066 0x3ac59f86150c5a 0x1e3c14981e90152 0x1422092c01b0f52) (w 0x49c5348069189e 0x51438e812516c6 0x3ac59f86150c5a 0x7a41bd80a90526))) (q (q (w 0xcc00a801b0f52 0x131433c41258f1e 0x12f44368204828b 0x325c2d28bad118e) (w 0x1c743c787c11032 0x34c21084828327 0x19cc4ac84bf097a 0x18b431a80930c3e)) (q (w 0x318c0c98679028a 0x1c744c487e71012 0x31ec05b812f02c6 0x1bfc04a88ef0876) (w 0x20643aa878f024a 0x7a400d87a906f6 0x1f0401980151056 0x3040f840d381be)))) (q (q (q (w 0x306019801b0142 0x202460081b30fcd 0x196c1bd895d016e 0x3ac59f861b0ce6) (w 0x1bfc14b801b0f52 0x20ac06985b1107a 0x3043c781e90066 0x223c091848e824b)) (q (w 0x1a4051846b0fce 0x185433986a1024a 0x3ac14b8b3f0c36 0x1ea40f4837b0dfe) (w 0x16c441e878f0036 0x6e01980c101a6 0x34c00d80951811 0x6e1bd80330182))) (q (q (w 0x1c7440480d703f9 0x49c160815702c6 0x1f9c1e180951812 0x52060c01b0ff2) (w 0x12f45bc80d3862a 0x30243e0887d029a 0x70c41540eb8e3a 0x272c40441239066)) (q (w 0x1af404a801b01d6 0x273c61340eb812a 0x134c48e87a9040e 0x2024415883312ea) (w 0x4b40ab81630e3a 0x25400d87f9024e 0x49633680151176 0x55c404887d08a5))))) (q (q (q (q (w 0x102c3d488f112fe 0x22ec09283c30182 0x1fe4075866d0caa 0x2882060c7e70036) (w 0xe841b585c31862 0xf0c4af846101aa 0x19b409286551176 0x2024631887d097a)) (q (w 0x4bc0ab81630e3a 0x24c3b98315024e 0x20643aa87e70182 0x1e3c04a801b0ff2) (w 0x1694063409381be 0x20cc41584a9021e 0x318c43e84bd118e 0x4bc0b1871d1012))) (q (q (w 0x1ea4093892510fe 0x1f0400d8031062a 0x24c3c780951812 0x8d45e240938ee6) (w 0x95433b898901ae 0x10c25e898106e2 0x202438e887d18c6 0x2fac097815f025a)) (q (w 0x30240498a270766 0x24e04a801b0ff2 0x24c060c06b03e1 0x3e441f40c7812a) (w 0x6c3fc847f10fa 0x35604980e10e3a 0x1fe41e1826f0401 0x8343f340eb846e)))) (q (q (q (w 0x20ac419895501d6 0x6c07687a900da 0x1e3c04980e10e3a 0x312075c0d5018e) (w 0x3e620d8bd9056e 0x100407c83a90a49 0x3e640480cd0ff2 0x20f2092c2e11945)) (q (w 0x112441f814b071e 0x10542d586dd0836 0x1f9c2928015062a 0x17c04a816101f2) (w 0x6c07687a900da 0x35404980e10e3a 0x309a02fc0eb1012 0x189c332867307aa))) (q (q (w 0x3f4292809592b2 0x202402f87c11312 0x31c3c780d501d6 0x3b407087a90e3a) (w 0x6c3fc8093019a 0x24e0d3897c80bf 0xefc13f82351209 0x24741c489a7033a)) (q (w 0x18743c786ff0fce 0x31e33686550cee 0xdfa06ac0a3021d 0x31e3f386ff018e) (w 0x31c09781511605 0x20cc0e180d51012 0x24c02f86ff0036 0x158c337883c818f)))))))) (q (q (q (q (q (q (w 0x92432e85490c3a 0x1f9c0ce819b18d6 0x2a9c01f8b7b0d12 0x2214631839d01aa) (w 0x1e3c02f86ff1066 0x31e25880c70126 0x31c40481c31065 0x12ea063c82b0036)) (q (w 0x52075c87d175e 0xe6c41f40c7818e 0x1f9c3fc8b990b56 0x32841cc40f9977a) (w 0x19b404083890d4e 0xc84631837f143e 0xf0c37f882b002a 0x17c07c87e70962))) (q (q (w 0x38400d87f9018e 0x20f441d8ae281f3 0x1e3c07ec5af0b52 0x3840ae8a27028b) (w 0x1fe41e180f91012 0x1bfc06387e70036 0x59c00a40f980be 0x586446801482bf)) (q (w 0x7c20afc15f00ca 0xf8404081638496 0x21f45d7865907e6 0x17c0af88091802) (w 0x1fe406387e70786 0x289a0afc0f90036 0xf8407681f702fa 0xf0c4048c0107e6)))) (q (q (q (w 0x50c00d87f90fce 0x1c7402f86ff0dba 0x20ac31c804282cf 0x58c3d4898901ae) (w 0x7dc05087c1025a 0x1b740a1801b0ff2 0x57c38e805f0dfe 0xf0c0a2404381f2)) (q (w 0x3f61e180fc828b 0x3e40b380430289 0x1bfc06387e702be 0x10e00d87f900be) (w 0x1ac07e81f10f1d 0x57c0b3804300ca 0x6c3fc87e701f2 0x10e063805f0dfe))) (q (q (w 0xdb422f86030591 0xe9c6508217042a 0x191c3538a350626 0x19dc33686370b96) (w 0x20644048c63097e 0x541b881f70f82 0x129441f40f98dba 0x57441e85a90e3a)) (q (w 0xce433480f90882 0xd401f812f0836 0x105420c828d0b0a 0xdc45368891144e) (w 0x5411a806b00de 0x6c3fc882b03e2 0x28c063805f0dfe 0x35c05c40f98086))))) (q (q (q (q (w 0x1f0438e89890526 0x1ea4097816902ba 0x16a4655883e8173 0x1c740368441107a) (w 0x1fe405c8ac7024e 0x31c02f86ff0036 0x10c01887a90146 0x2e600a80f90f1e)) (q (w 0x25604a81251311 0x1c7443e8baf019a 0x6c3fc8ac7024e 0x1ea405180c700be) (w 0x3e43c780430062 0x49605c8809002a 0x1c7443e80d70129 0x236204ac7a90ff2))) (q (q (w 0xe020a2c477116e 0xc4c1488115042a 0x155433b86370c3a 0x20f44298865097e) (w 0xa4c0a2883f0b4a 0xdd43e086dd18c6 0x494097809502b6 0x1ea411b80b91012)) (q (w 0x20643aa80150062 0x17c37f801b0ff2 0x3e43c78043018e 0x25607e87f88087) (w 0x2641ed84430829 0x21344f740b98fce 0x6c09140f988c6 0x2e84136854a824b)))) (q (q (q (w 0x1f9c0df897107b6 0x20404382870516 0x93c0fb80430e76 0xb7c5ab415b8dfe) (w 0x156a0aec7a91882 0x31040fb87c1014a 0x1ea400d80430e76 0x31042ad801482bf)) (q (w 0xb7c00d80430e76 0x58e0fb87c10f52 0xa6431687010c05 0x1bfc4258025053a) (w 0x4641e7884f032e 0xf0c0b18081012e 0x49440c815f0fce 0x1cec62082df002a))) (q (q (w 0x7dc3e087a90086 0x9662d801b0ff2 0x8020afc0e717d1 0x3040844025804a) (w 0x4bc04b804f00ee 0x1f0439d81390dfe 0x10c0fb80251972 0x14cc2618adc8183)) (q (w 0x25c03b8cb90182 0x1cec01281390dfe 0x960fb87c10086 0x20ec3d4869514f1) (w 0x2a2c41e80e70cae 0x1cec20d84550462 0x1dc012878f0086 0x1fe409283c30b52)))))) (q (q (q (w 0x131c5ff40c18036 0x13341ff84a282c7 0x4406581c502c6 0x58e0b782f71742) (w 0x1dc58c804f12c9 0xca42b5816302de 0x16a403b812501ce 0x1344207404f8b5e)) (q (w 0x1a5c2cd87e708e2 0x1ea462082df046e 0x1cec00d87f9009e 0x20fc012878f0086) (w 0x5bc2d7883d1076 0x16dc3e081250b52 0x110c06087e6809f 0xe408f404f809e))) (q (q (w 0x15ea060c0911882 0x42c41d82ef192e 0x1a8406080e70b52 0x2a2c32e86550be2) (w 0x1f9c41e849f0786 0x106c2218455084e 0x10c39d801b0ff2 0x1dc09280250f1e)) (w 0x30602786dd02de 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,5030619471559233034823523358998559),(2,9150643533480057020530),(4,53337808857393428150824410414122745871),(10,174),(12,2535548817783202240660741470543901),(13,1966299),(17,69823841746828046554751146),(18,131956496326813),(19,1927667096901656607),(20,15503646784),(24,118210050777247),(25,16107921566),(27,7890565457472423925014783756255249),(33,1966239),(38,12214255649),(39,1080987616164389009),(41,1080987070233821336),(42,87971601817742),(44,8855495628299160641650),(46,74962034730104752700743831),(47,16107430041),(56,309521584070553915114050027549),(57,12215115830),(60,7933059316282608001174),(63,9150593972439249518625),(65,15089589791725851959306),(73,1040432130981879922),(74,72543851193558866304884761),(86,37782916774043986778521632),(89,8265006138415385100321),(90,15939103901042480971832),(91,1040451924875534486),(92,1080987615895634006),(93,126456119107681),(96,1080987620190953625),(97,8486344547104082747565),(99,16107430002),(100,7969808679346279465096),(105,87421443293329),(106,1058472920454783090),(111,67),(117,106394327545113238833995864),(123,56826044448500371395133588),(124,299607786041985620508739362830),(125,121510666362994),(126,72543850729674910546190361),(127,5111739213405217934749683587407904),(129,36574286156377732552253472),(134,990895282853224588),(135,1058472920454709362),(138,11438305414780385902632),(144,8523359635189951357043),(145,131956496613490),(146,16107970674),(152,864778000343957537),(153,1008893188419747873),(162,309514329630138468605683499040),(164,1008911880117420065),(167,1008911880117485601),(173,9150666025086021943319),(174,594277112176903310352794771481),(175,139100771770525),(176,123705729663121),(178,1135012671697158205),(184,869295894763380881),(187,16107970680),(188,37783396411920546150146077),(189,10604134430),(193,34456821090472030252384262),(194,2900067),(198,14905419600110310195234),(202,1277980),(204,1080969470195015711),(205,12081004712),(207,76472638710391065552306209),(208,8670811988390866919538),(210,8523287577596651708530),(212,581898014015761143377825095703),(213,299610809352780439751368302624),(214,124259512541298),(217,871613158894852276283039735830),(220,10671497359),(221,8892371075658583056529),(222,777500097263769103972054827067),(225,1058472921126355058),(227,13873000950870357991480),(228,8302003200008452776086),(229,9298276035065322070130),(230,1135043461646295155),(231,72846340961464289745772680),(233,163830185680906),(236,129205167038621),(237,15772115115),(238,506387850568303558014404778927011718922272),(239,15100739608),(244,16107921522),(246,127005875363897),(247,6369444191570174390306302847287351),(248,131953677713558),(249,98967926169768),(251,1581239),(252,4543789635498434097596882393235481),(253,9150643509288452178040),(255,1753174),(256,16107970684),(258,6368961371981203987926392372650033),(260,792729752825061391),(262,1013428127752511641),(268,1072109273214080734491128037431),(269,1058466322378367130),(271,1040437628540108969),(273,1085494515534733454),(275,1008889883777048600),(278,72845455256526777952116878),(279,869298093518168209),(281,986406528108871734),(284,127008761258150),(285,62478746290120709115673485226734583862),(286,1378164162030895155),(287,72844680538322124993282214),(289,1040432130980995095),(291,6936818041063652671602),(292,12148170866),(294,103366643654770),(295,12282388594),(296,12550824050),(299,26599578129812475840028698),(301,37783211944481459865616416),(302,87971601817753),(303,5111761479097403602662410678386702),(307,8892389116448727556210),(309,8043618172539943247899),(311,37782326473739374294351901),(316,8117414171977224265882),(320,26599578129812475840028694),(321,118208171581473),(322,1058472919313989746),(324,1058466321506164911),(335,15167873138),(337,1008911880251703329),(339,3189142692455423422937087877049983862705479703),(340,1008911879848984609),(341,100615985537169),(343,11584848044704326213661),(349,1116998273120780440),(350,3449203),(357,6899870500373311791134),(359,8671010170416856907890),(374,106115422871725),(376,542278793642921171429886263318),(378,7626810007714493832351594782195768),(381,1080970025857548441),(382,106115557032093),(385,5111711971772808855189187672096916),(386,14564114486),(395,116010759012502),(397,1053969320760361075),(399,71032509456158425735561370),(400,788217356501598353),(401,1072108970650359255324858507286),(402,708172733763010338040922243103),(403,309521584070576447957808676896),(405,14794739153262386675778),(408,14228750536),(410,833266547921584281),(411,119311441690777),(413,436896997509955606),(421,16712073340),(425,1032479775902164654429017956383),(428,767580859659285786415587442710),(429,103366643867802),(431,72846451511323793389117610),(432,127007620407462),(433,1058472920589344882),(435,123615100291544634567647238),(441,309512515282083774287235506198),(443,11806479223652350337056),(446,25577393817150391245302906748612852971103158616070),(447,12986944724889504055321),(448,10884029392041627942946),(454,129207784546474),(455,309521584070576445756839034909),(460,1040455773099319471),(461,4612203985716957085783),(478,13023964301730452537376),(480,2535600816705977789725482202652727),(482,916177787546131378791089078322),(483,1522279351986061395),(484,103375628089504463476801558),(485,1135043461982617789),(486,118211795902578),(488,995413729243439254),(491,120410953375858),(493,14430134386),(494,14698569842),(497,247616118444883924500302872582),(500,10671595673),(501,2028471240184721324206693374050310),(503,9150593986187843231944),(504,1917121),(507,76171477198178777885458546),(508,1044962122311000233),(510,123709622509772),(513,3579439765654531617179110517549393493321203744),(514,7626485627222399406598216510439458),(519,8302025743848803926161),(527,122408203798455938494070850),(531,123709622419609),(532,1117021365481447511),(540,76171477279255118197964914),(543,9298276030114432458866),(549,9298276029017134923869),(550,121510733349021),(551,12953460881),(552,134702725243050),(556,139103053611165),(557,2040038),(561,11806461178467179749408),(564,8265109736052638335009),(574,869297544567799922),(581,4237311749011185027091816076414821594164592668),(582,129207717552333),(592,8523382168583801094294),(593,123709286916241),(595,1053965470993154081),(597,16926990841650492131721238),(598,9150593972440189042721),(601,916177787583101432530488442964),(602,9298023790048297885727),(604,842273747646120104),(608,29079742750146929419105613692732178458),(612,136351992635512),(616,14430150809),(617,129208120270962),(618,15436898419),(619,15705333875),(620,9298023790046486437952),(624,106115557187752),(626,986406526230118514),(628,1134993975837728793),(630,1058470171877269679),(632,138546787385408),(634,986399382491603098),(638,197919140020264),(642,96722736381154319414001696),(643,1058448728514576526),(646,1139547061274198073),(651,2515308503280075556285756197109812),(653,200118431744044),(654,1040449724912812182),(656,71032435525044950306898035),(659,10551929453568162258970),(660,1135037413930401981),(661,1135039063399170220),(662,1013431426757615773),(663,136903627563122),(664,11585897383967863488556),(665,123709890822301),(667,623992811276126011666770133146),(669,777502511240898437642916806682),(671,132505379938449),(675,134155586912370),(677,134154512908402),(681,13872496542212319518776),(683,443220316574990212290379595807),(684,1139547609016713330),(687,1711502556964552764),(688,3579082731495297900570),(691,139104664068210),(692,134704470073458),(694,1117027411990839411),(696,1135043461982617780),(698,859166961513258265664530341919),(704,16712073280),(705,106390084357094681826557981),(709,849264650346164774728439889952),(714,14631477451),(715,136354610241650),(733,1751936541212622854),(734,13651153631026661179442),(735,14315123789751604543522),(736,1823994135250550790),(737,1842008533760032774),(738,67964488909673283996701188193312374818),(740,3514655),(741,3547451),(744,3481873),(748,3514649),(749,3547417),(750,11812520078),(751,1013428126947156118),(753,11843327642267988451354),(754,102815746965618),(758,4482848325663525781442146834940040),(759,9150593972441799458873),(760,3547423),(761,30225064172449968842620944),(762,126458266828914),(763,132503232192687),(764,72538648572195291275821096),(765,29319845686869884500394006),(766,309521584070535900715809177632),(767,986406526565662834),(771,136355885252797),(772,56825896815999337094086801),(774,3186995),(776,11806461178465904492561),(777,8670992152169519866010),(778,3383607),(782,3547447),(783,3383611),(784,3416379),(788,13872496542762679066649),(795,3547457),(796,4685689757393953241241532473016346),(797,864778000343236641),(798,1121501870935998497),(799,120410819068061),(801,14942313105852063088706),(802,15052993570294320398402),(803,3383631),(804,3481935),(806,3187027),(808,436897544447148049),(810,3383639),(816,27808651527870649867649038),(817,7933018773990558343304),(820,1044962122311065775),(821,3579060201952221806617),(825,3514721),(826,128657558552690),(829,9150296712870456139806),(832,1080969474289664033),(833,29319808829440772280672285),(835,117570471193471488694116358),(838,105563720744993),(839,13023797680638599102495),(840,8296213655892576140887563882840074),(847,20771215915288153484462613428554760226),(850,3088737),(851,3383667),(854,14765744330),(855,7870367244415686452791706793541649),(863,702645114417717281),(867,101167351988383),(873,871585959134110364018242494496),(877,1035930179346604093),(879,1040432681274695703),(882,1008911879848075288),(883,9150296712868308394014),(884,94905288935630121780789279),(900,29319698144460634224582678),(905,15436873911),(906,3579060199203509887001),(907,7626485627524040493631722037280802),(911,1085496714558021798),(914,100616455323807),(922,1008911880251736097),(926,1062978720179241074),(929,777500097263769101223275757627),(933,9150666051479267631279),(939,103366643671154),(942,1040428282691272873),(948,127008090284233),(949,842274297670320242),(950,1085468127255675049),(954,1017933926604423282),(955,842273746773524594),(956,138551015858300),(960,127005942538415),(973,9150593984536695742522),(985,118761685704818),(993,1058472920589443186),(1002,120960977182834),(1005,117570471175457090184601610),(1007,1445724207648178236),(1008,15385102504420222361626),(1009,309521584070576447957741568032),(1010,8195009592078595277545054084071458),(1014,9298167937122211668057),(1021,134153036587122),(1029,9298276030114432434290),(1038,76171477238698530483658866),(1039,9298276030114096889970),(1043,76171477031524700146016371),(1046,8671014676764995158130),(1053,1135039055613829235),(1056,846779546565165170),(1057,1139534962686836850),(1061,3383583),(1063,19647258430245742634549270),(1065,1117024664016846937),(1066,29319698112935438443741216),(1067,19647110820264355939172366),(1068,3449209),(1070,1098993770350174322),(1072,26599578134303431016497166),(1073,3579078226248215027729),(1074,36574286124865180886564896),(1075,86744006622064543264923670),(1077,36574286156372784414244886),(1078,2892091),(1081,1040449723704721522),(1082,120960977617053),(1085,16375799922),(1086,1080983767806124125),(1087,1080969474154668091),(1088,10671562897),(1090,16107987058),(1091,120960977617055),(1092,10551947470165694996494),(1093,1008911880251637793),(1097,11437526296992653131814),(1100,11806479192865622130736),(1101,1135043461982617785),(1104,10551974489564368805902),(1105,2629947),(1106,309514328670813196232205615135),(1108,19647258394216945615552526),(1109,132501755133982),(1110,1116998272919207993),(1112,1058472916629209118),(1114,8523229028602338467990),(1116,837748702038335546),(1117,3383643),(1118,29319845736440270149648410),(1121,66196141946244982651985978),(1122,37783211917454912755327005),(1123,29319845686888028321480733),(1124,36574286084320138514333728),(1125,11843354666614263267366),(1126,1017932277471658098),(1127,284752808613717738307371589657),(1128,16926990787607296603275286),(1131,26599578080272879938953242),(1132,11806479192865622130720),(1133,10588822941716789379103),(1134,118209782366374),(1135,1040432131183337622),(1136,11806479192865622065184),(1137,9150593984536427307062),(1139,3416445),(1141,14315123807345938333762),(1142,1135006073687965820),(1144,102815075917977),(1146,29319845722916825407553568),(1147,120411020517526),(1148,7933045805483725889684),(1151,120410952958111),(1152,3416411),(1153,1540279456911474769),(1155,1085494517078286505),(1156,1044962120432017583),(1157,1040432130981970062),(1161,19647110820264355939139598),(1162,8265123215508995563547),(1164,118761685950647),(1165,1558361475721683025),(1166,1058472920387731570),(1168,1135030266030686301),(1169,842273747041992818),(1172,37783211921949166198521888),(1173,3039543),(1174,102816753819802),(1175,69823362077433436214272115),(1176,27808651527870649867649046),(1179,86446239720617418101612566),(1180,9298275992726473170974),(1183,55616786528941771532173456),(1185,1053944579131490446),(1186,1085494518957351078),(1187,1116976274834137143),(1188,846779546565034098),(1189,846853145309220565352855535686),(1192,7084369466306188484638),(1193,120960977617083),(1194,129208119681138),(1195,1058448728514699406),(1196,11585073225236054728730),(1197,12617998506),(1199,12765664863547799822362),(1200,34458075595187426402336840),(1204,134704738697353),(1209,13872496542762007986201),(1210,1058448728514576498),(1211,1040432130981847154),(1215,123707608785049),(1217,3579078226246335963158),(1219,10551929459065653248025),(1221,12282405017),(1222,1292586425275514912),(1223,309504657042854804172140847118),(1224,76170997623352613364146330),(1225,16926990841650492131688462),(1228,8265006121922577219617),(1230,10551947470165694996502),(1231,9298276029012705771609),(1232,711654512695975969),(1237,12765709902292852490266),(1240,126458535796919),(1241,100615582834774),(1243,26296202859679909463449626),(1244,29319698112917294823981078),(1245,1085494518957400233),(1246,1585333595798052896),(1247,7969961801733878521992),(1251,4612122915974116999197),(1252,4021768552223655608364),(1254,14161477815),(1260,297140974714950986839901093940),(1263,11437373169657520209951),(1265,14020088512500852293692),(1266,36574286124867380446691360),(1269,3874140543242767532066),(1270,8117553796209854595130),(1271,10551929453568162258958),(1272,1040432130981044275),(1274,3039579),(1280,517249969341432039186687935647780430217282),(1282,972895731106177177),(1286,1117015867454570701),(1288,1085494518957662409),(1289,37781108803955435071840270),(1291,12987052816778589241376),(1292,1058449279075868826),(1297,309521584070535900715876286496),(1300,66498483964537087903039633),(1301,16926990841650492131713038),(1302,127008761110697),(1303,1058448728716075162),(1304,1288047087694561297),(1306,11806208973589042167833),(1307,102816485294234),(1308,824254950284402785),(1314,309514329630138468605683433504),(1316,15100985398),(1318,124807925784691),(1321,57128423418805974448898184),(1323,1085463728604979342),(1325,9298167906338033598497),(1329,9298023808193931911324),(1330,968370137823649937),(1331,126458267320470),(1334,1040432681274695830),(1336,19647221500728248306376718),(1340,111829918476942290041921591),(1341,129204025663563),(1342,11437499272096421175334),(1344,1445686270402904102),(1347,1085494518957334697),(1349,12617969311018801094687),(1353,1085496717980590253),(1354,26296202859679909463449614),(1357,103366643802285),(1358,6936818032816577257612),(1363,127008761364646),(1364,9298167934925336166493),(1368,37783211921949165929889821),(1370,139100771688618),(1371,128657559011482),(1373,1139539913509036205),(1376,123159598211216),(1378,9150566928848098377817),(1379,118208238706845),(1382,1585320401054203921),(1384,1116971880478941265),(1387,15101067328),(1388,12550840477),(1390,65289410557456870878118033),(1392,9298167939323516395550),(1397,11806713413031996907552),(1399,1134986279256858705),(1403,100616052662429),(1407,6789108968389319205000),(1415,66497856869815823421882521),(1417,16107708512),(1418,792729752826003600),(1423,124806650757288),(1429,129205234262191),(1433,1040432681274720431),(1434,120406858768467),(1435,12953305118),(1436,127004197142558),(1438,8523364137141049614495),(1439,11437499272096421175318),(1440,8375664084311025746090),(1445,990890335050899596),(1449,11843201539279130247199),(1451,2398346975798534291481),(1452,8265123235304366096417),(1453,41875225666782005104206695762565955729),(1455,14497276083),(1457,788217906391629969),(1459,122408351372412926619615298),(1460,9298240006267967332527),(1461,123315045737123898500644930),(1466,945838393240854617),(1470,842269349196734606),(1473,1135039057962213437),(1474,1080983767805583387),(1475,66196547657538609962229900),(1477,702640713217089569),(1478,113643491624268673533354039),(1481,1135035763588341853),(1482,1884385),(1487,56825306493165181198278796),(1488,131953476337832),(1489,9150422813660022513722),(1491,9298275989428407902297),(1492,9298275991627162722397),(1497,16913014908),(1498,74961665925842512922214550),(1499,8043618171432042995739),(1500,12953255960),(1501,1062978719844090065),(1509,1035947771532107803),(1510,1053965470993203233),(1511,1035947769452044381),(1513,1134993977180651535),(1516,1117024664017354841),(1517,1585320401255899168),(1519,15503655095),(1522,120411020517559),(1523,1035933478015475745),(1527,11812552846),(1531,2072806),(1536,1080987070233772121),(1545,1040455772025577647),(1546,26297162157915291007500302),(1547,16174686377),(1549,1080966172868272179),(1550,7084369463005371957271),(1553,12987070831177367224352),(1554,8117288054694580789388),(1556,9335137998015013806255),(1560,123314123386405015691821122),(1562,1135035759427559515),(1564,1080965627676819609),(1565,9150449853955188408377),(1568,1080983769818849307),(1569,129205167079578),(1570,4021809071424283148322),(1571,1540347084392824919),(1573,1085494515534741673),(1575,309519768837001462063827255318),(1578,8043613682685285965914),(1581,16107659447),(1582,16711639223),(1585,131956428898385),(1586,1062978719843836079),(1588,819734300642762767),(1591,12987052816778924843040),(1592,1116971880478400527),(1596,1080950782457028641),(1597,986375740105891990),(1598,36574286124867380379582496),(1599,1139535512979595432),(1601,37222278495847171376844260680000602142),(1603,36574286124865179275755537),(1605,3579082731495297900573),(1606,3579082731497109848095),(1608,1040455770481967273),(1610,9150449851754554531870),(1611,1117024661869609017),(1612,96718677800160054364004384),(1613,7932928700348474990728),(1617,16107708540),(1619,1010265462141132823407404531744),(1622,36574286205931623916429337),(1623,1008893188150403102),(1625,12953190416),(1628,1080969474289565729)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2457769 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10408fc5070029 0x13c07380431066 0x32e4627883e82c7 0x16bc2d487c1192e) (w 0x2440b187a90b6e 0x1e3c09280430e76 0x177a0b1c04f004a 0x26fc0e4801706ba)) (q (w 0x58c3f38099002f 0x13e0b7804f0182 0x3065af8a2f1065 0x14b451182d704f1) (w 0x3f43f341638836 0x49400d809481fb 0x13c37f80250f1e 0x58c0608014812b))) (q (q (w 0x4e441f815d01ce 0x1f0464b85a9107a 0x2543f385b70b5e 0x1e3c00d80430e76) (w 0x13c37f8125004a 0x57407380c0812b 0x6c2d484cb107e 0x5d43e086ff002a)) (q (w 0x254012878f009e 0x12aa04ac0430e76 0x3063d48c41046e 0x13c37f809501f9) (w 0x1fe409280250f1e 0x20ec0bb40258036 0x31e441d8ab0809f 0x16bc3e08c97107a)))) (q (q (q (w 0x16a441f847f0b6e 0x6c012871d0ff2 0x299a04ac04304ee 0x236431c828d139a) (w 0x1d5412f8009002a 0x10c63c873b170a 0x11fc0fb87c11706 0x1c7400d87f9107e)) (q (w 0x9462d87a9014a 0x2312004c0950f1e 0x243f383c3009e 0x1cec38e87f9107e) (w 0x1e3c0fb87c10036 0x16a40218025012a 0x13e048884e8013 0x2d5c427815b0f1d))) (q (q (w 0x1cec5c280a90542 0x10c004868d0036 0x16a45c185af107a 0x3f62db87c1004a) (w 0x93c4c58885103d 0x1e3c64b804e824b 0x2e4092804f8f82 0x1a345c180fd0dfe)) (q (w 0x16dc2d785a90f82 0x6c0128b850012 0x7c2004c0430e76 0x260a012c097049e) (w 0x20243f38c01010e 0x14bc5da40878dfe 0x20c32983c707be 0x22ec08d8465003e))))) (q (q (q (q (w 0x22f433b866d0be2 0x1ecc20d80eb1306 0x21c20083db014a 0x1fe43aa871d10fa) (w 0x7dc3e081410036 0x2440480430e76 0x20ca00fc0250dfe 0x14bc5da882b0f86)) (q (w 0x241ed80a50f66 0xd2428b4083804a 0xa844b9866b0afa 0x17ac42c8819107a) (w 0x212c3368c230976 0x16940a087e7130e 0x20fc0af87a9146a 0x212c316866d1846))) (q (q (w 0x20c3f38c01130e 0x50401286ff003e 0x6c3fc81f70f82 0x2440480430e76) (w 0x1fe423b834a803f 0x146c0c581dc804b 0x2804321868b0d3a 0x169441f89ab06f2)) (q (w 0x12ec2fd8421083a 0x2404473866d004a 0x206429385e91096 0x1f9c04888090ff2) (w 0x1602012c0df0ae6 0x202400d80250282 0x1cec00f878f0012 0x19c1fb40258086)))) (q (q (q (w 0xc0457f80cb00d2 0x5b403b822f0022 0x308c65140838322 0x4fc293884b0cda) (w 0x28344b440878dba 0x2d6c0328aff018a 0x92413a85670ad2 0x21c04182fd1742)) (q (w 0x1a0c38e816d00ee 0x24404802517b2 0x7c3c7801b0ff2 0x21e021873b0fce) (w 0x24fc18e806501ed 0x21c0c7817105fe 0x1a0c38e816d00ee 0x24404802517b2))) (q (q (w 0x7c3c7801b0ff2 0x21e021873b0fce 0x12ec61182590a2d 0xd1c42c866d0af6) (w 0x26e44db85eb1096 0x25e048852711ae 0x4c1fd84590ae1 0x1ac03685ed0a96)) (q (w 0xb4088810700ca 0x25c09f86dd0456 0xad415982fb05fa 0x20640b68087051a) (w 0x1a0c38e8077107a 0x24404802517b2 0x7c3c7801b0ff2 0x21e021873b0fce)))))) (q (q (q (q (q (w 0x1f0464b8141012d 0x2e641e878f1032 0x1bfc09d8297012d 0x20f45ec80b9010e) (w 0x1fe440c87e7004a 0x2024021873b0036 0x9600f878f0012 0x308c12c834d0a2d)) (q (w 0x19b42bd857d0976 0x12ac2f5884b10b2 0x1ea2043c1191372 0x8d41288261058a) (w 0x153c1a6854b0a2e 0x19b42bd857d097e 0x17ac425862110b2 0x941ed88190bd2))) (q (q (w 0x244048477107a 0xa9a04bc01b0ff2 0x1d5405cc9bd01be 0x151a065c7f91032) (w 0x21642bd854f110a 0xf6c04b80cb0ce2 0x24404883d010e 0x1cec40c801b0ff2)) (q (w 0x9400f878f0086 0x1cec2b087f8812f 0x6c00488090086 0x25c286883e8197) (w 0x6c3fc80cb08ee 0x25e00f80091012 0xbc00d80fb0219 0x105419b813f0dba)))) (q (q (q (w 0x1bfc01283db0132 0x1cec09b871d0276 0x4bc00488090086 0xbec04140cb812e) (w 0x1c7406582ff05fa 0x4dc3e086ff0dba 0x25c0a0813b027e 0x2440480430e76)) (q (w 0x25e04c84148107 0x24041841b10a6 0x1192041c02507b6 0x17a44b0890106f2) (w 0x11dc08c89310bf6 0x20fc09d842d0866 0x19c04c85590dfe 0x206420d84150102))) (q (q (w 0x2024021873b0ff2 0x941ed84010012 0xd2a065c0830036 0x464425866d1846) (w 0x25a075c13b010a 0x32c07586ff0892 0x1e3c01283db0106 0x1cec00d87f9003e)) (q (w 0x7e00488090086 0x1702012c0df083d 0x37c2e1408381be 0x3ae06f86908197) (w 0x190a07bc0df0655 0x37c47540fd81be 0x56e06f8644824b 0x27620aec0df0b75))))) (q (q (q (q (w 0x37c1b3415f81be 0x59e06f89c882c7 0x2daa0b4c0df16cd 0x37c00c416d81be) (w 0x5be06f87da8033 0x60a0b8c0df0d0d 0x37c1f5417581be 0x5f606f8c3082ef)) (q (w 0xda0c1c0df194d 0x37c34f403781be 0x63e06f848a8317 0x20ca06fc0df06f9) (w 0x16600a882b00b2 0x2eda018c0310029 0x44c135419381ea 0x6fe0528872832f))) (q (q (w 0x1c520e4c1371915 0x2aec4c841d78276 0x79e2d9888a83bb 0x1cfa0f8c4891251) (w 0x32a0fecc951906 0xf5c235422b8076 0x154c0ae8124845f 0x14cc20786e28463)) (q (w 0x16dc3e384b5027a 0x4bc27487050886 0x906199832d0e82 0x203c0a08bb30f8d) (w 0xcc2120c2410e82 0x10540318add09a2 0x90419b8a5b00c7 0x18c25a42538b6e)))) (q (q (q (w 0x1c1419b874104a6 0x13c2031c24109d2 0x18c371813d027e 0x39c1ad40638e82) (w 0xb6c17287af0e46 0x4f616b81f70f8e 0x11c577815510a9 0xb0c01082c48483)) (q (w 0x94e2f183108043 0x30614980850181 0x19cc2038b350975 0x95631686350caa) (w 0xd3c001847502ed 0x2c405784bb097e 0x7430d85d90ce6 0x4ec515827b0956))) (q (q (w 0x36c06f401d810a 0x228425d84bf0006 0x172433980b10232 0xe042813b0bb2) (w 0x36c23a853d1179 0x18340ae80f7047a 0xfb403a85d30baa 0x2c40578355000e)) (q (w 0x5d2003c2590276 0x2c23a834d0462 0x228425d84bf01b6 0x176c42586770232) (w 0x9f412c80070bae 0x1aa430d86290afa 0x4ec042801d0006 0x32cc1544003886a))))))) (q (q (q (q (q (q (w 0x1e0a880a90962 0x1c097803f00a9 0x12c46578147032a 0x1e00a813b0152) (w 0x2e00383e91771 0x7639d813f0db9 0x1c72005c00b0b6a 0x2c2da8cb30296)) (q (w 0x222c097825c8017 0x2c00386e50292 0x2204372403f8962 0xfe01f84b1000e) (w 0x1ca202ac1990e75 0x1f1a03ac7970282 0x66a042c7410282 0x2a6124806b0c12))) (q (q (w 0x2da057c4231319 0x306c3c740b18146 0x37e5368014816f 0x20c209dc1cf0029) (w 0x11dc41f413f979e 0x22d453641478ff2 0x54609f85608297 0x5d64ac88a308c5)) (q (w 0x20942e486730171 0x47205cc4770eb6 0x12f4092839f02de 0x5de2e4867317b6) (w 0x18d435487170625 0x11dc4f1417782ee 0x1e0038bb88333 0x16dc0e7c5b51011)))) (q (q (q (w 0xa12003c0070463 0xad464d423d8822 0x105212cc0070022 0x2e7c2f6806d017e) (w 0x1dc0cd802d021a 0x1c18e82b30132 0x96417e8259025e 0x96654d8014821b)) (q (w 0x73a086c44f0219 0x6520e7c5b7026e 0x43659b81cf021a 0x4342da801d0461) (w 0x742da805e803b 0x50c3874007800e 0x201200ec6bf0d9a 0x1d43cf405f97ce))) (q (q (w 0x8440e281f280eb 0x67c031410d841e 0xa8c04c83d901d2 0x203a031c0070e6a) (w 0x4c3314085810a 0xc0a0a1c499089a 0x23e40a1810b04ca 0xa8c097807707b2)) (q (w 0x1624003888b0e6a 0x1c39a806301d2 0x50e2d9883280c7 0x25a0cfc0070d19) (w 0xf6400381310886 0x25c2488874812f 0x4bc47f806307b2 0x274069814880c7))))) (q (q (q (q (w 0x25e1418007029e 0x76003801d03bd 0x274106806d024d 0x25c141812f003a) (w 0x25c0518160803b 0x25e0cf801d803a 0xec425183fd1231 0x1942b4830281a7)) (q (w 0x1054033854b00f6 0x128c1fe85a9079a 0x18c003812f01f6 0x13404a80970762) (w 0x32e203dc3b901a6 0x74003807b0b66 0xe441ca8c2480f7 0x25448c8330812b))) (q (q (w 0x1c1518735025e 0x7403d835700da 0x2d2c1454097881a 0xe4c5e68bbb09de) (w 0x10541e88337072a 0xa8c097809f012e 0x1c03d80630e6a 0x25e1ab8343003a)) (q (w 0x10f4224853f0b71 0x34e003888b0546 0x1ac43748ae113c5 0x150c34d86a70b96) (w 0x43c1df82370aa2 0xa8c04c82df082a 0x1340318b5900ea 0x4c6003801d010a)))) (q (q (q (w 0x1ec00380990545 0x1b404a4161803a 0x58420a85ad0776 0xa8c0978131095a) (w 0x34c1ab83430e6a 0x7403d8007012e 0x74003807b179a 0x25e02a8808812b)) (q (w 0x7403d80070b4e 0x1c04b4095812a 0x222c29f809681a7 0x7403d82a3087a) (w 0x26420b4097800e 0x1ec1518095012e 0x1f0204ac007003a 0x1ec04a888b0a7e))) (q (q (w 0x11a204ac01d000e 0x1ec04a801d000e 0x1c5ca805e80f7 0x1b4514405f803a) (w 0x1dc26884150662 0x14545e640958132 0x41c134819b03ea 0x1054062801100da)) (q (w 0x1dc04c812f137e 0x16e204bc01d000e 0x16c02b80450452 0x2f32022c12f017e) (w 0x1a9c2a084cf0a22 0x14e427d85770d42 0x8dc2dc82290836 0x2142a88a6d009a)))))) (q (q (q (q (q (w 0x11400a8007095a 0xe2c07d80970892 0xcc403a802f072e 0x18c003853308b2) (w 0x134404c807b003a 0x111c56e404580be 0x18e4aa8bcc80af 0x1c069851f1799)) (q (w 0x13ec2a88576812f 0x8a42d38539010a 0x256431180d310b2 0x25c00a88df009a) (w 0xb5c03a84ad00c6 0x110c22480cd00d6 0x25408481110836 0x15c1988045005e))) (q (q (w 0x1ec00e8007025e 0x1dc02f84d10132 0x222c2218016808b 0x74003812f008a) (w 0x74003868d0132 0x1161148014802f 0xa8c02bc5b30011 0x5e003801d002e)) (q (w 0x41a00ec9570029 0x2a7202fc07d05e6 0x5c097802d05ee 0x1c44587350546) (w 0x326c0e285ec80c7 0x17c084819b0022 0x4bc073809900ee 0x222c39a82a3002e)))) (q (q (q (w 0x1e202fc063000e 0x44198819b048a 0x39c04c807715ba 0x17c01783370cc6) (w 0xa8c39a888b00c6 0x15c00b8007025e 0x2b1a003c0170062 0x97438d401182b2)) (q (w 0x1efc5e684a7029a 0x5e1f8812f0962 0x15e1ec80a30829 0x5202fc67306fd) (w 0xbb400a4063843a 0x1ee0ea801480f3 0x63db80010e55 0x25e3e281d70e7d))) (q (q (w 0x2cfc1ce805f0c35 0xef4611405f919e 0x25e04b87ea817f 0x12fa069c3250029) (w 0x219c347811d073e 0x426282801481f7 0x9f2098c3bf10c1 0xc2c102414d833a)) (q (w 0x63416d86ae82b3 0x474047808302ba 0x19dc31b85f10c22 0xebc32884bf01b2) (w 0x1d143c38c690d92 0x1e6c07d879682bb 0x24407d41618122 0x1a3c1408a1681f7))))) (q (q (q (q (w 0x1e6c1cd87ae831b 0x30a0cfc1ff0f3a 0x43453640c3843a 0xb7c1a985e8821b) (w 0xd1c00783e2838b 0x1024545827d097e 0x121406c86150ce6 0x213c31686350b16)) (q (w 0xa5416f8c990356 0x17412788de801f 0x3ee07d878c80bb 0x1dec471815d0f25) (w 0x1b820aec1ff0efa 0x73e3d6873f131e 0x5ec21480fb0f7d 0x6a604881a881f7))) (q (q (w 0x28c2007c423001d 0x452057c3af015e 0x9c3de41d58702 0x69c0a5810c804f) (w 0x43c033880a821b 0x304c11c834109a6 0x75e26981a70f02 0x1e4c42282df12b1)) (q (w 0x20431c41df8f8a 0x65e0cb893703e7 0x2792102c0410219 0xa3446e8b5f0836) (w 0x1ebc2a884770f02 0x1e7c3d685a7033e 0xc5c5ba419f834e 0x20342258560841b)))) (q (q (q (w 0x83604f820c841f 0x1b8c36988630fda 0x87606e820f101e 0x18841b989f10dd1) (w 0x1fb2118c99d0bd2 0xb6c11a840511ba 0x74418783130592 0x8a43c0820b051a)) (q (w 0x203c3ad821d137a 0x2164316866d0462 0x17a42f5884b0c42 0x83c0d38029133a) (w 0x540cf80dd0b4e 0x215c02385f2843b 0x1043ad8825035e 0xb640cd8035051a))) (q (q (w 0x43453682df05b6 0x87404086390296 0x69c01481130e3e 0x169c00a819f01ba) (w 0x201c5c98560843b 0x3742d3821d0473 0x5da0cfc015033e 0xb9c06d84310856)) (q (w 0x24a42b089e505c6 0x169c3d7855108ee 0x1e5c3d6877b1876 0x36e3cf87a10e8e) (w 0xc4c53e81b103a9 0xb6405c86350c36 0xa540ba84ab05b6 0x1d6c4128795046e)))))))) (q (q (q (q (q (q (q (w 0x2e606e856108ee 0x1e140bbc2df02e9 0x2e606e80b9101e 0x1f1c10ec4770ac1) (w 0x83c05c825f8f6e 0x67c06d80dd0b4e 0x1e04497833481b7 0x30520cfc1a70376)) (q (w 0x15d423383a30742 0x3740cf804d0122 0xa8c03a84ad0786 0x36c00381ff03ce) (w 0x8c206dc0150226 0x7ce06e82df03e6 0x20e206dc5b301b5 0x169c0eb87a703e6))) (q (q (w 0x7fa118c0150052 0x43a0b0c79f02c2 0xc37681610132 0x169c3d784770392) (w 0x1eb43d3877b1876 0x8c43cf87a10e8e 0x8743ca400381b6 0x8f4466421d8f0a)) (q (w 0x106c3f6819d021e 0x203c269808711a2 0x43c0ff4087904a 0x21a087c0810122) (w 0xa5406e810f06e6 0x83c10e823904be 0x8c400180dd0b4e 0x172001c5b301b6)))) (q (q (q (w 0x1e042d3820b03ae 0x32202ec229034e 0x10e41fc819b00d2 0xcbc1b184ff0026) (w 0x312043c4d31526 0x1f421f83ef00d2 0x20b4280819b000a 0x2f342698a93010e)) (q (w 0x1a34003812f0546 0xc0f385a70b66 0xe00a811301b6 0x1bd456282a11445) (w 0x31543c0407d8ffa 0x63c07a8196810f 0x10dc217884b11ce 0x2364464862d0c5e))) (q (q (w 0x21c37a807d0542 0x1c7c3ff855105be 0x1e743f881a70b4e 0x5b40c7407d8ffa) (w 0xf94473819302c6 0x18bc046817506a2 0xb7c08188c91252 0x1ffc2a88c99189e)) (q (w 0x1f43c182950b4e 0x1ff43ce87f10e9a 0x44c2d98b5880fb 0x3c0e581fe810f) (w 0x1ffc0eb8783021e 0x1f40e185a70fde 0x1ed43fb87fd010e 0xc3a687f10f3a))))) (q (q (q (q (w 0x7cc00a4003802a 0x218c1068852801f 0x1f60d3883d0dba 0x21e36e8bd910c5) (w 0x2024043807d0029 0x21e052810c80fb 0x2dd44de840510ad 0x216433682db051a)) (q (w 0x212c31c8a6d062e 0xd444480a50bd6 0x1d540d380dd010e 0x1c2461c86de810f) (w 0x7fc4978bd900a6 0x44c0d3883d010e 0x1fe403e8809002a 0x17e2029c0030f52))) (q (q (w 0x194442b8431042e 0x1da404a407d8072 0x9cc2b6408782d6 0x148c01785a30222) (w 0x5ac0438337087a 0x11cc23a807d0dba 0xb640ff856108e2 0x1bfc16b887f05b6)) (q (w 0x3040ba8833136e 0x3743c78c97016e 0x20f405c8003107a 0xc02987a90006) (w 0xc3fc80031012 0x14e00187a8805f 0xc029800f0401 0x5dc1004053805e)))) (q (q (q (w 0x14c3d480dd0f1e 0xc41e8003005e 0x2022017c0030ff2 0xbc0a080030012) (w 0x7a017c0030f82 0xe01780031882 0x7e00a84d30e95 0xa340e8855711b9)) (q (w 0x169c3c0820b108a 0x12f2017c229034e 0x14fa029c3ab090a 0x5ac016822d170e) (w 0x52c0d788ec80fb 0x209416c80810be6 0xc3c191813d0eb6 0x1c7c14688d90626))) (q (q (w 0x11c0d385a70f02 0x2dd42bd40878c6e 0x204318831710b2 0x1e6a04ac9130626) (w 0x27b2052c41b17ca 0x11c41918081062e 0x15ec4f281650d56 0x1e0414680a51446)) (q (w 0x69c2d387af0aa2 0x11743d6879f002a 0x7b418740a58006 0x28c416f884b0c5a) (w 0x12fa05bc6e1108a 0x7fc336809f133e 0x2bbc51880af1096 0x2be040880f0dc6)))))) (q (q (q (q (q (w 0x4644de816302d9 0x19cc25e86c50dae 0xe7c01e80391096 0x2384454862d0c6a) (w 0x1a430940b985be 0x19a401a890b00ca 0x2c5410985351152 0x20405b80af05be)) (q (w 0x44c0d385a7040a 0x2be0528003002a 0xbc0cf80970e05 0x28b2017c113101a) (w 0xc5c413846f0a1e 0x25404080cd0296 0x2560d3891310ae 0x101417a841b17c9))) (q (q (w 0x25e16d82d913d6 0x187c08e82430585 0x2de187862d1096 0x1d6c4de80970129) (w 0xbc05b82df101e 0x82c01a828d03a2 0x295c33b86ab0f02 0x169c04382290e3e)) (q (w 0x2bc0528003034e 0x21e0c284b2805f 0x163c2c883771889 0x17a442588e70c5a) (w 0xbe0178014812b 0x12f41d383691185 0x105c32386730672 0xc4c040862d0c6a)))) (q (q (q (w 0x1a942bc40979226 0xb8c0c589eb097a 0x1a12052c8650862 0x24a4057c4fd02d2) (w 0x85410b80a50206 0x58420d8431012e 0xc3d7855110ca 0x1dec3d687470f42)) (q (w 0x1e7c1d780391876 0x25e01786cb0b4e 0x14c2e781e30055 0x19cc0b782c30092) (w 0x18d406c861f0ba2 0x73c454862d0c66 0xebc53882df11c2 0x1b846388845046e))) (q (q (w 0xae08987590f26 0x56c02483850979 0x10ac0b185d10ce6 0x23431986350862) (w 0x215c48983130482 0x20943718aef052a 0x21a024c7950eb6 0x61c32780eb0cfa)) (q (w 0x59c07b815b01fa 0x26f406c848109ba 0x46c4f1858f00a6 0x212c35388e70ce6) (w 0x2384316862f0c6a 0x12602482df0aa2 0x2f4c0bb81170171 0x44c015804918d2))))) (q (q (q (q (w 0xda015c00308ba 0x189c2df85c902de 0x85c10a8159051e 0x74c0418604806f) (w 0x2294052c08d0093 0x73c06c8037189e 0x31c44228237042a 0x20843ac87930dc2)) (q (w 0x24ac08a40378226 0x23da05bc6010fca 0x20c06c86510836 0x7fc040808d016e) (w 0x85410b8a951326 0x20943718237052a 0x288a05cc7950eb6 0x23dc0ae88e30536))) (q (q (w 0x85c04a8a310102 0x1d1418286c9042a 0x25c16f802f0006 0x5a405b40958aa2) (w 0x6dc1a8818103c2 0x2294511892909b6 0x25411b82950206 0xc05c82df0aa2)) (q (w 0x25c2d3802b006e 0x45c6274095805e 0x31a45e9829502ee 0xac01b8113012a) (w 0xae01780970b4e 0xf941a888e7031d 0x24a408180378c5e 0x8dc64c8a131446)))) (q (q (q (w 0x17bc01c82df0aa2 0x203436a880f0f0a 0x25c2d3802b1002 0xae017800308ba) (w 0x49433e864d010d 0x14c4de842b01fa 0x1a9c42c86730af6 0x18b431886350802)) (q (w 0xc22e831302c2 0x1eb42a8879f0f42 0x3341ec84a08073 0x10c40db80ae812b) (w 0x154451189290206 0x2be0b684bc812f 0x46c01d839f0196 0x20404689bd012a))) (q (q (w 0x216443585eb0ce2 0x17cc0db81b10af2 0xb8c3a387a1008e 0x58404b87af05ce) (w 0x169c3d785510072 0x1eb43bd8c3b0f3e 0xac01780030f42 0xeb419e83a68073)) (q (w 0x19f40418169007a 0xefc1b48545030a 0x256238846b08da 0xf9c0f283ad02cd) (w 0x23d42c880ad097a 0x19cc1618053012a 0x187c32386a711ce 0x18bc31a80cd01b2))))))) (q (q (q (q (q (q (w 0x8dc47082530c5a 0x2542c940ad85be 0x192415e86b103d6 0x1894311861f0be6) (w 0x8dc0da8159051e 0x25606c80cd05be 0x229462781e10149 0x2b411b80d9012a)) (q (w 0x12040c283c4812b 0x32c25e867f0ca6 0x149c01d803d073e 0x172433982bd0236) (w 0x2540ef86270c46 0x21143ac882108ba 0x21a04ac793046e 0x3dc211867d0c9e))) (q (q (w 0x26f4240823b02d2 0x216433989e300a6 0x18c431a86a711ce 0x15443c3862d0c5e) (w 0xe7c0b180ae810f 0x8ec63740a5807a 0x20447b81ff11c6 0xb1c4de80a5023a)) (q (w 0x17c42e5867310b2 0x163c35d86b90d6e 0x6d42f981eb03c2 0x21c1bb88e111b2) (w 0xc143ca82df0aa2 0x21e22e87870e8a 0x14ea057c31f09e9 0x2bc06688570412)))) (q (q (q (w 0x7fc391851d089a 0x277c157819d0102 0x185430f8893167e 0xa5411b83130c5a) (w 0x23b42388b0e8173 0xd41cf807d097a 0x1134057407d82d6 0x264c0408417067e)) (q (w 0xbd420d8ba700fa 0x19cc35089bd080a 0x6c453e861b0c2a 0xb642f981af036e) (w 0x8dc02382d705b6 0x334412875b052a 0x2da03ec0cf0e46 0x340d881e10106))) (q (q (w 0x187c4498b3f0586 0x1f4231862d0c2a 0x1d6c14a823701b2 0xec024407d904a) (w 0x1724310811b0a76 0x6c453e861b0c2e 0xb6c16c808d0be6 0x2e403e81750956)) (q (w 0x8a4023875b104a 0xee14a8237002a 0x10c426d80cb02d9 0x24a406c8181011a) (w 0x22946278a230206 0x12616f855102ee 0x21c11b82950076 0x11c01c85a7012a))))) (q (q (q (q (w 0xae001802f0056 0x40c49480cf006d 0x15440bb8c991446 0x203c3c285ef05be) (w 0x169c0158801101a 0xc22e802f0072 0xac00d80028057 0xbe0eb80148057)) (q (w 0x169c01781610ef5 0x1ea4015800304ce 0xbe2d3802e806f 0x1dd404781310871) (w 0xe626980cd02e2 0x149a017c02b005d 0x18d44258673014a 0xcec47088a90c5a))) (q (q (w 0x57c2e2403b85be 0x14c0da828f02fa 0x239c316866d061e 0x11e20e85e91096) (w 0x1f632986550791 0xe9405281630cda 0x11c08e8527007a 0x211416f803b0e12)) (q (w 0xcec41087590f26 0x11e21187088077 0x7fc01781a90076 0xc22e85a704ce) (w 0x7a017c0370056 0x20f200fc02f0056 0x6b40ff81a9008e 0x134c001802f003e)))) (q (q (q (w 0x58c03e401f8056 0x213c316803d074a 0x17bc0d48c9901f2 0xb7c00a81d70f0a) (w 0x169c133880f03fe 0xdc015800308ba 0x202400f880d0e9e 0x6ac3ca401f803e)) (q (w 0xd62015c423064e 0x2040ce869b0c3a 0x133c20b84f70a82 0x13fc2238a11067e) (w 0x154400c870f089a 0x1ee43a485a70f8e 0x1ab43cb877d046e 0x26e200cc7c50006))) (q (q (w 0x24417880cd04ae 0x400c81ff0846 0xc08980290efa 0x6600f87b70f8a) (w 0xcdc017c09911ed 0x108c048818c806f 0x1df4000803703fe 0x44c00c836f0052)) (q (w 0x7c3db87c50006 0x49401c88d68003 0x14c240839d073e 0xcec3478c6f142e) (w 0x108c014877d0352 0x169c13387c703fe 0x1ee43a480030002 0x7c3db87c50f2e)))))) (q (q (q (q (q (w 0x16cc000c01f0f82 0x6400480008033 0x661ee84388003 0xa8c00fc19f0029) (w 0x408980071116 0xde00081411012 0x78405b83830049 0x278c161858f0af6)) (q (w 0xb7c2a88899036e 0x1a842d3808505ea 0x202431088e70c5a 0x8dc4ef86170c2a) (w 0x7fc01b804d0bde 0x1d3c00384ad00ea 0x408981411002 0x125424d8018804b))) (q (q (w 0xc3ea87350033 0x9400081130e6a 0xed431f84a2804b 0x1bfc2488427099a) (w 0x16cc09c812f1972 0x12340898135032a 0x9601280030002 0x1ae432a86730365)) (q (w 0x14e428c858d0d62 0x2443b080e90452 0x13fc1db8029009a 0x126c3e380550aa2) (w 0x44c4458471089a 0x1c0ff87b70846 0x1a40098a52806f 0x11ac10d83030216)))) (q (q (q (w 0x4bc2d380e900ee 0x18ec01b888b0546 0x401287c50226 0x4e01287c10006) (w 0x18ec00180190fa9 0x4c01280010226 0x40128ad68003 0x4e20883168003)) (q (w 0x26f424081eb02cd 0x23844f1858f00a6 0x1aa431b88e70ce6 0x154416f86ab0d46) (w 0x29b44d986fc8033 0x15dc14682a10846 0x19a427d80190af2 0x169c41c855109ae))) (q (q (w 0x5441987a7106e 0x169c02488388033 0x643c68237052a 0x20cc41b88070f4e) (w 0x40898bcd0002 0x56c21581828033 0x1efa012c053137a 0x20da00cc0010032)) (q (w 0x43d340378002 0xee00c81be8073 0x1d0a01ec05d0029 0x13ec2388909188e) (w 0x195433980b518de 0x18d431b854f0c3e 0xb7c46c88c90c5a 0x1e042d3828d1072))))) (q (q (q (q (w 0x40018423002a 0xec0ff80390032 0x20cc0008807006e 0x40898bcd0002) (w 0x58c046811c8077 0x2341154047814a 0x94023884f0236 0xa544de88150ea6)) (q (w 0x19cc316884b05be 0x169c41c8c990c6a 0x3ec0ff40258466 0xc0898039004a) (w 0xec01b80190002 0x44198001100e 0x1efc0008113179a 0xe00081430002))) (q (q (w 0x1e2a00cc5a71056 0x154449482950176 0x1e9441882df105e 0x2b414a8096804b) (w 0xb7c40887510f16 0x2014012813f0e26 0xc3d28831105e 0x6441840378032)) (q (w 0x16cc01b40198006 0xe63ef830e806f 0x20aa01dc0030f49 0xc3de8003006e) (w 0x137c26e858e806f 0x12614a878a808f 0x542029c0cd04a9 0x1fd406e80190b12)))) (q (q (q (w 0x201202ec03b0006 0x20ac001805d0b66 0x2ec402405d8006 0x152c238855e80ef) (w 0x9ec0668235045e 0x299a03ec3d7109e 0xf5c119807d0102 0x239c316861505be)) (q (w 0x213a03ec8d90c5e 0x7fc0d4842300a6 0x1dc02488d900fa 0x17441782df100a) (w 0xc01b803b0032 0x20ac2d980031052 0x6600187bd0006 0xde2328a7b0b25))) (q (q (w 0xc0a08b951009 0xe00187bd0032 0x158200cc5b50035 0x1fe406e85ab028e) (w 0x2c4c2da87a90032 0x48c40440198b6a 0x12623f826e8077 0x257a029c1130065)) (q (w 0x7340a38a7913ea 0x7dc02680dd0b56 0x20243fc800703fe 0x6402987a90b62) (w 0x201a029c5b50b6e 0x1840544017802e 0x68c17e831d1016 0x16c42d58195123a))))))))) (q (q (q (q (q (q (q (q (w 0x4dc0058015044a 0x4bc44288091066 0x16d40298019000e 0x2e2da882b0b6e) (w 0x2f2c16381d1006d 0x663fa87a50db6 0x1cea01bc423071d 0x16d400580538086)) (q (w 0x22c14b805e8017 0x5202ec705108a 0x84400a405f8416 0x2160d3801480fb) (w 0x52043c2070029 0x88400a408d8346 0x2564838014811f 0x5204bc75d0029))) (q (q (w 0x2a4c00a409989da 0x2a659e8014814b 0x52056cb410029 0x2df400a40af950e) (w 0x2de3b68014816b 0x5205cc2470029 0x286400a40bb96c6 0x3160ee80148183)) (q (w 0x52064cc650029 0x30a400a40cf9576 0x36e595801481b3 0x5206eca650029) (w 0x2ccc00a40e99896 0x3d611f801481d7 0x5207bc2cb0029 0x324400a40fb8bee)))) (q (q (q (w 0x40e0d0801481fb 0x52085c3990029 0x25d400a410d94ae 0x44e4bb80148223) (w 0x5208bcb690029 0x7ec00a41238a6e 0x8e01180148263 0x5209ac4c90029)) (q (w 0x1c7c00a41398432 0x50e51c8014827b 0x520a8c1ef0029 0x30c00a415b8982) (w 0x3fe07f80148187 0x520aec9430029 0xa2400a415f86be 0x58e111801482c3))) (q (q (w 0x520b3c5210029 0xc8400a40938126 0x5b610f801482d3 0x520a5c14b0029) (w 0x2c5400a416f840a 0x5c600381fe802b 0x4e609c86ab0af5 0x2b8449483c102e1)) (q (w 0x5d63a082df0e62 0x5de00580030e6d 0x89c440825d1715 0x1ef20a9c12f02a6) (w 0x2fdc418417d8016 0x1d4400683e28303 0x842de84850862 0x942fe8c4f14fa))))) (q (q (q (q (w 0x187c30a8295046e 0x239c023862d0d4e 0x61616f8c990c5e 0x28e07780a309c9) (w 0x641d780110db1 0x66051813f097a 0x494326839d1295 0x2fc2428481069a)) (q (w 0x108c6378a17171a 0x11c0c2801903fe 0x22ec47388590ce6 0x18c431a861f0caa) (w 0x326416f862d0c5e 0x5f43d282950302 0x66402817717ee 0x640bb815302f9))) (q (q (w 0x11e12e81488033 0x2012051c12f1102 0x665ca882f0032 0x5a2092c00b0f81) (w 0x554365815381c2 0x2c3cf87970166 0xa4c0458c4e8167 0x6622d80188117)) (q (w 0x14a0aac157158d 0x14e00c800b0002 0x84c16188a30619 0x5f603e85dd03a2) (w 0x5d639f893902e9 0x19ea0c0c03f1011 0x5d42fe841b005e 0x1cfc4a885a70e82)))) (q (q (q (w 0xbe399872b04ee 0x17f40bac5a70e81 0x7fa0c3c423030b 0x1cfc4a88187005e) (w 0xbe399872b04ee 0x1d0449c82df0271 0x222c21180450b4e 0x2544399802f02e2)) (q (w 0xbe39582770e7e 0x181408a81890a61 0xba041c0830c02 0x6400087290b66) (w 0x321a017c0530016 0x4436581551746 0x9dc61d87ad0f3e 0x5a445c41158016))) (q (q (w 0x219423b879d01ca 0x4540ff879b18fa 0x9dc61d87ad0f3e 0x7c438640e58016) (w 0x1ebc2a880e502ca 0x1eb43cb8c3b0b4e 0x14c00582770f3e 0x2cfc1f48c1c81cb)) (q (w 0x108c2bd86ab0c3a 0x3fc3e381ff0aa2 0x22b208ac2770b4e 0x1f1413b811507d2) (w 0x1f1c01b81fe822b 0x45438785a701fe 0x2c00c87c50f6e 0x45601780e500a6)))))) (q (q (q (q (q (w 0x85410b861d03a9 0x1d6c36982410cee 0x4e65d386e3104a 0x2bbc09c855510c9) (w 0x1b4a09cc295174e 0x4e464c86350ce6 0x4e60aa82370162 0xe0c01083e30b79)) (q (w 0x10dc044861f0d4e 0x313c31680391252 0x32642a882df0bfa 0x1bdc3a78801101e) (w 0x8dc00881550272 0xfa402e4011852a 0xe614a84230bfa 0x203c64c84030bf9))) (q (q (w 0x169c00881ff0072 0x20a008c295046e 0x2cfc010817f001a 0x18b430a861f14fa) (w 0x442d3816508c6 0x14c0058019052a 0x45401780e5046e 0x12c05587028023)) (q (w 0xd41d781570306 0x5f437081270196 0x341098045019a 0x54401081df033a) (w 0x187c2e8867314fa 0x18cc31a80810c2a 0x9dc46c8c4f0c5a 0xb7c4108759046e)))) (q (q (q (w 0xfa44a3400d908a 0x2b42006c5a7001a 0x19cc0a884bd008a 0x18b431a86150c3e) (w 0x21b40ac402191b2 0x1b841d788c7097a 0x2ea401089471102 0x1c8416e85a7108a)) (q (w 0x44410880d001a 0x14c00580e5022a 0xfc3db400d805e 0xaa407080ba8023) (w 0x53a010c12f0146 0x8401cc1491102 0x36017800b001a 0x3600685b300a5))) (q (q (w 0x66c002806f1085 0x134c0678aa7011a 0x406a88b08043 0x8400c800d0016) (w 0xb3a010c00d0032 0x2a9c034812d010e 0x25542cb819b000a 0x134c05280af01aa)) (q (w 0x16e42cb81c2800b 0x84002c4d3000a 0x6400580011162 0x362d28001801a) (w 0x8600085ad0035 0x1d2017c81902b1 0x51c646403f8166 0x1ea43fc88090e76))))) (q (q (q (q (w 0xfa40ca404b801a 0x12604580490dfe 0x5f4187819d1501 0x3740dc86ff0526) (w 0x19dc2e5802e80a7 0x318c25e8145148a 0x20fc0a382df00a6 0x8dc07f87f91012)) (q (w 0xf0c024883e805f 0xbc0ff87c10ff2 0x2c3d4804b046e 0x1cea006c00d0032) (w 0x60409288090282 0x84005800d005f 0xfa006c0010b5a 0x2c01740218016))) (q (q (w 0x42d7800c805f 0x267201fc1e9001b 0xec3fc883f038a 0x169400587c1007e) (w 0x2ce43d4810f0002 0x31a00cc019001a 0x16bc0178019001a 0x600085ad0002)) (q (w 0x3600580031271 0x6e409780470551 0xbe00088328033 0xee040814d02b9) (w 0x4aa01fc0011051 0x400580190076 0x169c017403b825e 0x251c440807e808f)))) (q (q (q (w 0xee005803b052a 0x12600580010f7d 0x13ca025c0010f4d 0x29f40ce8837038e) (w 0x18b4318861510b2 0x426b803f11b2 0xfc14a8836807f 0x402388390002)) (q (w 0x1caa01fc04b0092 0x11c41c40118022 0x3343f040478002 0xec00c81290c2e) (w 0x4402382df0e72 0x401f812f0042 0x1ce2008c00b0006 0x6600580030002))) (q (q (w 0x51420d891b1409 0x17fc3fb84771846 0x10d437e4021813a 0x11c40de403b906e) (w 0x232425d87f70a9e 0x19cc010803b017e 0x18b431a861f1176 0x201c41b82951932)) (q (w 0xefc481402185be 0x187c3398743142e 0x11c42c587f70a9e 0x2fc464862d0c6a) (w 0x10a414a8c990356 0x840ff8807106e 0x12c02382df0032 0x5c00880010092))))))) (q (q (q (q (q (q (w 0x16b401785b30002 0xc39d4001805e 0x662d280118016 0x1fe2010c0010f1d) (w 0x1cec415800f0036 0x84092883f0f52 0x4039400f8032 0x3e021800e8033)) (q (w 0x2022008c0430021 0x2c00880550b5e 0xac4363401b801e 0x84155814e8043) (w 0x2bdc0a44021825e 0x134097800b0042 0x4400d85af0002 0x184083400f801e))) (q (q (w 0x7d446e802d00d6 0x17c00f82a50336 0x1cfc0a1804517be 0x2c00187270376) (w 0x3a008c00f0002 0x44399401b8b4e 0x2c00181770b66 0xc0bb8b39001e)) (q (w 0x16cc00740118016 0x1ccc33d81848043 0x1ca439f85b3007a 0xc393872b0dce) (w 0x5dc00780010016 0x61401e40118022 0x1ca400087270e7e 0x2c001872b0dce)))) (q (q (q (w 0x1ccc33d8177001e 0xc008816b02e6 0x23640ba40118016 0x1c9c04f816e805b) (w 0x2bac3a0402f8002 0x19dc2d38637002a 0xebc01781ff142e 0x1ca439f85b30e66)) (q (w 0x3c00886c30e56 0x2c0018727010a 0x1ca200ac1770002 0x3c005872b005a) (w 0xbe33d8acc805b 0x19cc01780210e65 0x54373802d0c6a 0xc00886c30e56))) (q (q (w 0x27c06f40118016 0x108c55881ff051a 0x1d04006838f0912 0x1cfc007817b0b4e) (w 0x1c1c0bb872b0e52 0x2c00187270022 0xc00788ab0002 0x19ec4e3400d8016)) (q (w 0x842d387330e82 0x1cac007800d0dce 0x2c00180110e0e 0x2c2d982a2801b) (w 0x7c01e4011801e 0x440bb81e7001e 0x2c0018727001e 0xe00680070002))))) (q (q (q (q (w 0x400580290ef9 0x3c2d68002800f 0x1ef401288048007 0xdc38c400d9242) (w 0x1e9441788051062 0x26c4d88c7b03fe 0x55c57b40118032 0x640058011001a)) (q (w 0xb7c2a881f8801b 0x1e9441788310df6 0x644d8800b0f7a 0x4fc012400d801a) (w 0x6c00687bd100a 0x2da006c0030016 0x42c58f846f0a1e 0x2c4077814b062e))) (q (q (w 0xc007813d0142 0x2f415f4011810a 0x52c3928057002b 0x26ec08580a70152) (w 0x64042801109ae 0x3c00680030016 0x11e406b815a8023 0x1bac385843505ba)) (q (w 0x1dec3c287930f06 0x22040a9810d010a 0xc00780010372 0x2ed41a04007800e) (w 0x142c29c8ac106c2 0x25428082ad1376 0xc5c0cd80fb016e 0x4f45ef80a10296)))) (q (q (q (w 0x6e0428003001e 0x10540a580150e49 0x42c05380a90026 0x6c26b89bb09f2) (w 0x440038019010a 0x3c00680030016 0x40398002800f 0x1e0108006801b)) (q (w 0xc0008af70099 0x2c01c4001825e 0x3c2d980010006 0x600785ad000e) (w 0x16cc0068077105d 0x40494007801e 0x16b4001800d000e 0xe02c8001801e))) (q (q (w 0x44d0813701ed 0xb540378ab6800f 0x914000400b8002 0x3e1758000801b) (w 0x2008c2f30001 0x944000401383b6 0x660798000802b 0x200dc0f10001)) (q (w 0x3b4000401f81c6 0x9607380008043 0x2014c2d30001 0xb54000402d85a2) (w 0xde03d8000805f 0x201cc2f90001 0xb34000403b85ee 0xfe4788000807b)))))) (q (q (q (q (q (w 0x2023c97f0001 0x114400040498eee 0x1364a980008097 0x2029c5e50001) (w 0x264000405592b6 0x1663fd800080af 0x202ec92d0001 0x12e40004061903a)) (q (w 0x1ae420800080d3 0x203ac76b0001 0x2174000407789c2 0x1fe12c800080f7) (w 0x2041c0ad0001 0x1de4000408795b2 0x22e05a80008113 0x204cc24d0001))) (q (q (w 0x248c000409b8172 0x27e0608000813b 0x2050cc430001 0x316c00040a3818a) (w 0x2a60648000814f 0x2055c0d90001 0x252400040ad81b6 0x7600e80008163)) (q (w 0x2059c1090001 0x31fc000407980f2 0x2de62e8000816b 0x205cc0f50001) (w 0x69400040bb956a 0x2fe0818000817b 0x2060c47d0001 0x45c00040c58222)))) (q (q (q (w 0x3260918000818f 0x2065c1310001 0x28dc00040238046 0x35609a8000819f) (w 0x2061c0c30001 0x48400040318062 0x3660b0800081af 0x206dc24b0001)) (q (w 0x34c00040dd823e 0x37e0ec800081a7 0x2070c1670001 0x9c00040e38eae) (w 0x9e00988288003 0x16a072c019005d 0x16d418381050202 0x12542da80c880b7))) (q (q (w 0x17c0e0805b0a7e 0x1bc07d819b009a 0x37404f80cf0082 0x135405580e50032) (w 0x136013882b0186 0x9c026801501c9 0x36441440279052 0xd406e4027804e)) (q (w 0x13608c811d019a 0x17d202dc4d500ad 0x18b4425804d0102 0x20bc3de82950166) (w 0x34c2e48000809b 0x1e2c02d804d03fe 0x9c41587370b6a 0x312000c82b0b5a))))) (q (q (q (q (w 0x16d40008735004a 0x20a4415802700b6 0x136013805a8003 0x9a444d859502bd) (w 0x194036828700f6 0x1ac02b80b50b72 0x134127809d017e 0x40fb80270026)) (q (w 0xe403f40279052 0x2dc01340398336 0x40406440018002 0x14ac44381270b6a) (w 0x27c03780670b3a 0x28c050838d0152 0x1354414801b0026 0x16c414401b8002))) (q (q (w 0x84062401b8036 0x6414801b0002 0x200dc0db0141 0x440cd4001972a) (w 0x4c41940278076 0x16e03c819a809b 0x1ae000816d019e 0x23c020407b809a)) (q (w 0x3740008039012e 0x16e201cc04d019e 0x2603d80390012 0x66a01cc08f012d) (w 0x20ca03dc0bb019e 0x1fe2da80098012 0x1c3c3db866d0b05 0x27bc07c884b0f8e)))) (q (q (q (w 0x1edc26c87e28103 0xa545a9409d8f8e 0xc9a051c09d08c6 0x1c2c47187850912) (w 0x213a054c7930f2a 0x2740158295122a 0x28a015c0911242 0x135c5538837033a)) (q (w 0x4416b87390152 0x4c26b80af0336 0xf642d981ff006e 0x240008ab70b4e) (w 0x20e2048c01300fe 0x20dc3c687bf00e2 0x1c62d981951242 0x1fdc41c8c3513c5))) (q (q (w 0x1efc231862f11ce 0x24400880708147 0x2bc0cd807f005a 0x2400984d70b4e) (w 0x20e203fc0370002 0x239c40387f70332 0x1e343df84630c5e 0x340cd4091906e)) (q (w 0x400484d7015e 0x36009807f006e 0x1cd405780870335 0x135c00685b50b66) (w 0x240008013006e 0x27407c81fc801b 0x1cd455480a903fe 0x2942d984ef0832)))))))) (q (q (q (q (q (q (w 0xb5c0cd80df027a 0x1ac01a806f00ce 0x374050809f019e 0x24074807b0196) (w 0x2a203fc00d0002 0x24a2015c1ff0056 0x1d0449c870708fe 0x21e3958c950e62)) (q (w 0xaa035c00d00d5 0xec038402b8b66 0x1ec01480cf0336 0x34035800b01d2) (w 0x36004807f0002 0x1fc00685b3002d 0x4c33a400d8012 0xf6c2a5406b801a))) (q (q (w 0x14409d407184e2 0x134429482bb0a72 0xf6c2a583cb0666 0x58c2808c170082) (w 0x169c2da80710336 0xb401b80090002 0x201a028c013001a 0x1efc3c688370356)) (q (w 0x14a429c40719242 0xd04196836100f7 0x2342808c17012a 0x7fc03880110336) (w 0xb416b806b00a2 0x42d385b30b6a 0x5c01b80130012 0x342d98013002a)))) (q (q (q (w 0x232c23140178012 0x6743df878d005b 0xec02f873d0d1a 0x3ec11a80d50406) (w 0x33c01782d70336 0x16d400b80e90052 0x260008009001a 0x169c026400d8032)) (q (w 0x6541748088802f 0x16d404880250f7e 0x13400980090b66 0x1cd200bc017001a) (w 0xbe2da85b3004a 0x5e004804d002e 0x238c3c282e904b5 0x1463ca87830efa))) (q (q (w 0x5e2035c0170005 0x1efc41c88070852 0x262038c78d106e 0x1fe00b8009007a) (w 0x1e34403829513c9 0x106c06a89210f7e 0x1b402c84150a9e 0x2401e807f00ca)) (q (w 0x169c2d985b50026 0x166006801700d6 0x7fc03f80710329 0x16d42d985a700b2) (w 0x201a02cc01300d6 0x1a340ca85b7000e 0x5c02c8099000f 0x5e0048013007a))))) (q (q (q (q (w 0x25c04780410039 0x15c05a8054803b 0x400b801d001a 0x1e40078b1e807b) (w 0x292423187c0801f 0x35408d884b0c5a 0x106202cc07d006a 0x2934035c06500da)) (q (w 0x21c06685b900b2 0x15c000801d001e 0xb5c0048017004a 0x7fa02cc03d001a) (w 0x3c0438059009e 0x3402b80cd05ae 0x2400b801d004a 0x20cc056803d0002))) (q (q (w 0x17c0228040803b 0x15c0358a4d00fa 0x3540158086807b 0x169c056807705ae) (w 0x3401e802501d2 0x40048017003a 0xf62d3801c8057 0x16d405182d700a9)) (q (w 0x2406a878d004a 0x34015801d002e 0x94099400d807a 0x3c18e844f0b6e) (w 0x5b403c80c70106 0x3e09780010b56 0x2400780250d01 0xbc419800d002e)))) (q (q (q (w 0x16a006c009001a 0x3e000816d0182 0x200ec00d0005 0x204028402b92aa) (w 0x106439c854f03fe 0x65416b84ef0a96 0xa7c00a806500da 0x9402a803501aa)) (q (w 0x3c00c805f17de 0x742d3802b0b66 0x2400b800d0002 0x12c036854a801f) (w 0x3c031819b0492 0x34000801d01d2 0x1a007c009002e 0x34015800f004a))) (q (q (w 0x181c43d40078012 0x66c05e8341065e 0x1d402480b100ba 0x21412788dd006e) (w 0x3605380068013 0x26ec03488dd154d 0x214009803709ae 0x3e0008007001a)) (q (w 0x18c07580831289 0x214007805f0172 0x3e0008007001a 0x18401181130011) (w 0x169c007824f17be 0x1e0008007001a 0x1982004c8db01a5 0x243c183c301a2)))))) (q (q (w 0x37c070819a8013 0x1cea006c0331066 0x293420c81ff0012 0x298c490805f033a) (w 0x19c2d78195006a 0x37404f823500de 0x16942d880c70142 0x34019804d000e)) (w 0x2602680cf1066 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,230),(1,1966194),(2,76171477279255116855369842),(3,2031774),(4,8855256897384520507424),(5,128657558683802),(8,12685058205),(12,1794203),(13,15772082330),(15,10671595675),(16,1302683),(18,1286299),(19,12684951709),(20,12617859226),(22,36572404390318332344320032),(24,1761439),(27,1417387),(28,127005002899601),(29,12684992669),(31,10738720921),(33,1966239),(35,15100797081),(38,1966251),(41,11409768562),(42,1540266),(47,11812552870),(49,16174686381),(56,623996741834732903935922331677),(57,12215115830),(61,623994626214584615929455812784),(66,15503646887),(69,11611021454),(70,15503532199),(73,127005875232882),(74,132506654916777),(77,103365368561778),(78,41875225602392195627825910310106529824),(80,15772041370),(91,2039991),(93,16979959978),(103,12148097178),(106,2031736),(107,1040449173210783859),(111,15772000413),(113,12617769074),(126,127008761004201),(202,1277980),(205,12081004712),(220,10671497359),(228,436899747496976413),(255,1753174),(397,1053969320760361075),(432,127007620407462),(619,15705333875),(798,1121501870935998497),(863,702645114417717281),(922,1008911880251736097),(1093,1008911880251637793),(1168,1135030266030686301),(1228,8265006121922577219617),(1547,16174686377),(1622,36574286205931623916429337)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2457769 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (w 0x1cec3fc81c91011 0x16942d781951242 0x1c0048019004a 0x37c01c819a8013) (w 0x19c2d789991116 0xa2006c5b10142 0x16c439a400f804e 0x135c07e800f0b5e)) (q (w 0x1c0268009001a 0x9431e400d8002 0x2600380090b62 0x24067400d801a) (w 0x16b4001800d009a 0x2dc0034003800e 0x1afc3df40038006 0x260108002800f))) (q (q (w 0xa006c1b90115 0x4e2da800f8086 0xb5c11a802d0139 0x28406f80730b66) (w 0x67405d81ff00aa 0x35c01b806300be 0x55c38d40158062 0x1bf4023803f00e2)) (q (w 0x20e43fb8551195a 0x7fc00a800b0f1a 0x35c01b80d50176 0x284003400b8062) (w 0xfc01480670076 0x4c005812f024e 0xdc004800d0b5a 0xc018800101ae)))) (q (q (q (w 0x1ec0714007801e 0x2541a0832d06c2 0x66c0468501182e 0x16d40028031006e) (w 0x400385a70b5a 0x14a005c00f0006 0x1c001800b0042 0x6542d980708017)) (q (w 0x64404d8011001b 0x14005803103fe 0x1c2d385ad0b6a 0x2e00780030002) (w 0x14005801f0019 0x1c2d385ad0b6a 0xc400081ff001e 0x6c18d40058006))) (q (w 0x21400180310012 0x140498001000a 0x10006 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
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
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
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
  intro h39 h55 h59 h73 h95 h128
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u69 := (R u73 (R u65 Z28 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u9 := (R u73 Z406 73)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u61 := (R u63 (R u55 Z3238 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u56 := (R u63 (R u55 (R u39 Z2814 39) 55) 63)
  have u53 := (R u63 (R u55 (R u39 Z2820 39) 55) 63)
  have u51 := (R u63 (R u55 (R u39 Z2823 39) 55) 63)
  have u23 := (R u63 (R u55 (R u39 Z2826 39) 55) 63)
  have good : Claims4 f s2457769 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u9 9),Z4133,(R (R (R u1 Z18 1) u2 2) u9 9),(R (R (R u1 Z18 1) u2 2) u9 9)⟩,(R u82 Z1119 82),Z2170,Z3505⟩,⟨Z512,Z1369,Z2341,Z3794⟩,⟨Z713,Z1542,Z2680,Z3937⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1918 34),(R u128 Z3109 128),Z4039⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4149,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1214,Z2228,Z3591⟩,⟨(R u73 Z550 73),Z1413,Z2371,Z3858⟩,⟨Z751,(R u34 (R u1 Z1666 1) 34),Z2783,Z3959⟩,⟨Z948,(R u55 (R u39 Z1970 39) 55),Z3222,Z4057⟩⟩,⟨⟨⟨(R (R (R Z348 u67 67) u69 69) u103 103),Z4165,(R (R (R Z348 u67 67) u69 69) u103 103),(R (R (R Z348 u67 67) u69 69) u103 103)⟩,(R u73 Z1264 73),Z2255,Z3637⟩,⟨Z612,Z1447,(R Z2461 u64 64),Z3896⟩,⟨Z787,(R (R (R Z1794 u67 67) u97 97) u103 103),(R (R Z2934 u59 59) u61 61),Z3980⟩,⟨(R u82 Z999 82),Z2067,Z3325,(R Z4075 u56 56)⟩⟩,⟨⟨(R u73 (R u65 Z440 65) 73),(R u18 Z1306 18),(R (R Z2297 u47 47) u61 61),Z3735⟩,⟨(R u73 Z645 73),Z1510,(R u98 (R u82 Z2577 82) 98),Z3916⟩,⟨Z809,(R u98 Z1837 98),Z2994,(R Z4019 u23 23)⟩,⟨(R u18 Z1077 18),(R u34 Z2119 34),Z3452,Z4117⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4137 u56 56),(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z1176 u95 95),(R (R Z2195 u47 47) u59 59),Z3546⟩,⟨Z520,(R (R Z1392 u95 95) u123 123),Z2345,Z3813⟩,⟨Z719,Z1606,Z2732,(R Z3943 u23 23)⟩,⟨(R u18 Z890 18),(R u98 Z1932 98),Z3177,Z4043⟩⟩,⟨⟨⟨Z262,(R (R Z4153 u51 51) u53 53),Z262,Z262⟩,Z1218,Z2233,Z3596⟩,⟨Z565,Z1425,Z2378,Z3863⟩,⟨(R (R Z774 u95 95) u111 111),(R u34 Z1723 34),Z2804,Z3965⟩,⟨(R (R Z964 u67 67) u81 81),Z2011,(R u128 (R u127 Z3293 127) 128),(R Z4061 u56 56)⟩⟩,⟨⟨Z377,(R u73 Z1271 73),Z2259,Z3684⟩,⟨Z616,(R (R Z1473 u31 31) u61 61),(R u128 Z2477 128),Z3901⟩,⟨Z791,(R u34 Z1802 34),(R (R Z2960 u123 123) u125 125),Z3987⟩,⟨(R u82 Z1010 82),(R Z2089 u9 9),Z3337,Z4081⟩⟩,⟨⟨(R u73 (R u65 Z447 65) 73),(R u82 Z1325 82),(R (R Z2323 u111 111) u125 125),Z3745⟩,⟨(R u73 Z651 73),Z1516,Z2623,(R Z3922 u23 23)⟩,⟨Z813,Z1852,Z3001,(R Z4025 u23 23)⟩,⟨(R u18 Z1088 18),(R u34 Z2132 34),Z3462,Z4121⟩⟩⟩,⟨⟨⟨⟨Z184,(R Z4141 u51 51),Z184,Z184⟩,(R (R Z1181 u95 95) u119 119),Z2211,Z3560⟩,⟨Z531,Z1399,Z2359,Z3830⟩,⟨Z723,(R (R Z1630 u31 31) u64 64),(R (R Z2747 u119 119) u125 125),Z3947⟩,⟨(R u82 Z907 82),(R u98 Z1942 98),(R (R Z3200 u61 61) u64 64),Z4047⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R Z4157 u51 51),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,Z1227,Z2240,Z3616⟩,⟨Z590,Z1430,Z2435,Z3873⟩,⟨Z778,(R u98 Z1737 98),(R u128 Z2900 128),Z3971⟩,⟨(R u18 Z971 18),Z2052,(R u128 (R u127 Z3297 127) 128),Z4065⟩⟩,⟨⟨Z386,(R u73 Z1280 73),Z2266,Z3704⟩,⟨Z622,(R (R Z1496 u95 95) u125 125),(R (R Z2511 u51 51) u53 53),Z3907⟩,⟨Z795,(R u34 Z1813 34),Z2966,(R Z4005 u51 51)⟩,⟨Z1023,Z2096,Z3395,(R Z4093 u53 53)⟩⟩,⟨⟨(R u73 Z455 73),(R u82 Z1332 82),Z2329,Z3760⟩,⟨Z660,Z1530,(R (R Z2641 u119 119) u123 123),Z3926⟩,⟨Z817,(R (R (R Z1900 u69 69) u97 97) u103 103),Z3017,(R (R Z4029 u23 23) u53 53)⟩,⟨(R u18 Z1095 18),(R u98 Z2148 98),Z3467,Z4125⟩⟩⟩,⟨⟨⟨⟨(R u1 Z195 1),(R Z4145 u56 56),(R u1 Z195 1),(R u1 Z195 1)⟩,(R (R Z1205 u23 23) u56 56),(R (R Z2222 u111 111) u123 123),Z3575⟩,⟨(R u73 Z542 73),Z1406,Z2364,Z3840⟩,⟨(R (R Z747 u31 31) u47 47),(R u128 Z1651 128),Z2753,(R Z3955 u51 51)⟩,⟨(R u82 Z914 82),Z1955,(R u128 Z3216 128),Z4051⟩⟩,⟨⟨⟨(R u39 Z309 39),(R Z4161 u53 53),(R u39 Z309 39),(R u39 Z309 39)⟩,(R Z1256 u9 9),Z2250,Z3620⟩,⟨Z605,Z1442,(R Z2457 u47 47),Z3878⟩,⟨Z783,Z1746,(R Z2908 u119 119),(R Z3976 u53 53)⟩,⟨(R u18 Z984 18),Z2057,(R u128 Z3316 128),Z4071⟩⟩,⟨⟨Z403,(R u18 Z1297 18),Z2270,Z3719⟩,⟨Z632,Z1501,(R u34 (R u18 Z2551 18) 34),(R Z3912 u51 51)⟩,⟨Z805,(R u98 Z1827 98),Z2978,Z4013⟩,⟨Z1058,(R u73 Z2103 73),Z3437,Z4101⟩⟩,⟨⟨(R u73 Z489 73),(R (R Z1363 u31 31) u59 59),Z2333,Z3765⟩,⟨Z695,Z1535,(R (R Z2646 u119 119) u123 123),Z3933⟩,⟨Z821,(R u34 Z1906 34),(R (R Z3093 u59 59) u64 64),(R Z4033 u23 23)⟩,⟨(R u82 Z1109 82),(R u98 Z2158 98),Z3493,(R Z4129 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z89 1),Z4134,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z1120 82),Z2174,Z3521⟩,⟨Z517,Z1381,Z2342,Z3795⟩,⟨Z715,Z1548,Z2681,Z3938⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1922 34),(R u128 Z3116 128),Z4040⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4150,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1215,Z2229,Z3593⟩,⟨(R u73 Z551 73),Z1421,Z2374,Z3859⟩,⟨(R Z771 u95 95),(R u34 (R u1 Z1668 1) 34),Z2787,Z3960⟩,⟨Z950,(R u55 (R u39 Z1974 39) 55),(R Z3228 u125 125),Z4058⟩⟩,⟨⟨⟨(R (R (R Z349 u67 67) u69 69) u103 103),Z4166,(R (R (R Z349 u67 67) u69 69) u103 103),(R (R (R Z349 u67 67) u69 69) u103 103)⟩,Z1265,Z2256,Z3639⟩,⟨Z613,(R (R Z1469 u31 31) u61 61),(R u128 Z2473 128),Z3897⟩,⟨Z788,(R (R (R Z1795 u67 67) u97 97) u103 103),(R (R Z2935 u59 59) u61 61),(R Z3981 u23 23)⟩,⟨(R u82 Z1000 82),Z2076,Z3327,Z4076⟩⟩,⟨⟨(R u73 (R u65 Z441 65) 73),(R u82 Z1316 82),(R (R Z2299 u47 47) u61 61),Z3737⟩,⟨Z647,Z1513,(R u98 (R u82 Z2583 82) 98),Z3917⟩,⟨Z810,(R u98 Z1839 98),Z2995,(R Z4020 u23 23)⟩,⟨(R u18 Z1082 18),(R u34 Z2122 34),Z3456,(R Z4118 u51 51)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4138,(R u1 Z100 1),(R u1 Z100 1)⟩,(R (R Z1177 u95 95) u119 119),(R (R Z2196 u47 47) u59 59),Z3547⟩,⟨Z522,(R (R Z1393 u95 95) u123 123),Z2351,Z3816⟩,⟨Z720,Z1617,Z2733,Z3944⟩,⟨(R u18 Z894 18),(R u98 Z1936 98),Z3196,(R Z4044 u51 51)⟩⟩,⟨⟨⟨(R Z272 u2 2),(R (R Z4154 u51 51) u56 56),(R Z272 u2 2),(R Z272 u2 2)⟩,Z1222,Z2235,Z3613⟩,⟨Z574,Z1426,Z2379,Z3864⟩,⟨(R (R Z775 u95 95) u111 111),(R u34 (R Z1729 u2 2) 34),Z2805,Z3966⟩,⟨(R (R Z966 u67 67) u81 81),(R u39 Z2013 39),(R u128 (R u127 Z3294 127) 128),Z4062⟩⟩,⟨⟨Z378,(R u73 Z1273 73),Z2261,Z3688⟩,⟨Z617,Z1478,(R u128 Z2480 128),Z3902⟩,⟨Z792,(R u34 Z1810 34),(R (R Z2961 u123 123) u125 125),Z3995⟩,⟨(R u82 Z1011 82),Z2091,Z3339,Z4083⟩⟩,⟨⟨(R u73 (R u65 Z449 65) 73),(R u82 Z1328 82),(R (R Z2325 u111 111) u125 125),Z3756⟩,⟨Z654,Z1527,Z2624,Z3923⟩,⟨Z814,(R u39 Z1854 39),Z3013,(R Z4026 u23 23)⟩,⟨(R u18 Z1089 18),(R u34 Z2135 34),Z3463,Z4122⟩⟩⟩,⟨⟨⟨⟨Z185,(R Z4142 u51 51),Z185,Z185⟩,Z1182,(R (R Z2217 u111 111) u123 123),Z3561⟩,⟨Z532,Z1400,Z2361,Z3833⟩,⟨Z724,(R (R Z1631 u31 31) u64 64),(R (R Z2748 u119 119) u125 125),Z3950⟩,⟨(R u82 Z909 82),(R u98 Z1943 98),(R (R Z3201 u61 61) u64 64),Z4048⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R (R Z4158 u53 53) u56 56),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1228,Z2241,Z3617⟩,⟨Z594,Z1432,Z2450,Z3874⟩,⟨Z779,(R u98 Z1739 98),(R u128 Z2902 128),Z3972⟩,⟨(R u18 Z972 18),Z2053,(R u128 (R u127 Z3298 127) 128),Z4068⟩⟩,⟨⟨Z391,(R Z1283 u81 81),Z2267,Z3706⟩,⟨Z626,(R (R Z1497 u95 95) u125 125),Z2525,Z3908⟩,⟨Z796,(R u34 Z1814 34),Z2968,(R Z4007 u53 53)⟩,⟨(R (R Z1046 u23 23) u53 53),(R u73 Z2097 73),Z3412,(R Z4095 u56 56)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),(R u82 Z1334 82),Z2330,Z3762⟩,⟨(R u73 Z663 73),Z1532,(R (R Z2642 u119 119) u123 123),Z3929⟩,⟨Z818,(R (R (R Z1901 u69 69) u97 97) u103 103),Z3071,(R (R Z4030 u23 23) u56 56)⟩,⟨(R u82 Z1103 82),(R u98 Z2151 98),Z3488,Z4126⟩⟩⟩,⟨⟨⟨⟨(R u1 Z200 1),(R Z4146 u56 56),(R u1 Z200 1),(R u1 Z200 1)⟩,Z1211,Z2223,Z3578⟩,⟨Z544,Z1407,Z2365,Z3841⟩,⟨(R (R Z748 u31 31) u47 47),(R u128 Z1652 128),(R (R Z2776 u53 53) u56 56),(R Z3956 u53 53)⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u55 (R u39 Z1961 39) 55),(R u128 Z3217 128),Z4054⟩⟩,⟨⟨⟨(R u39 Z315 39),(R Z4162 u56 56),(R u39 Z315 39),(R u39 Z315 39)⟩,(R Z1259 u9 9),Z2252,Z3632⟩,⟨Z607,Z1443,(R (R Z2458 u47 47) u64 64),Z3879⟩,⟨Z784,(R u39 Z1751 39),Z2912,(R Z3977 u56 56)⟩,⟨(R u18 Z985 18),(R Z2058 u103 103),Z3317,Z4072⟩⟩,⟨⟨Z405,(R u18 Z1299 18),Z2275,Z3722⟩,⟨Z633,Z1502,(R u34 (R u18 Z2557 18) 34),(R Z3913 u53 53)⟩,⟨Z806,(R u98 Z1828 98),Z2989,Z4015⟩,⟨Z1064,(R u73 Z2106 73),Z3439,Z4114⟩⟩,⟨⟨(R u73 Z492 73),(R (R Z1364 u31 31) u59 59),Z2335,Z3769⟩,⟨Z701,Z1536,Z2647,(R Z3934 u51 51)⟩,⟨Z822,(R u34 Z1911 34),(R (R Z3094 u59 59) u64 64),Z4034⟩,⟨(R u82 Z1113 82),(R u98 Z2160 98),Z3495,Z4130⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z90 1),(R Z4135 u51 51),(R u1 Z90 1),(R u1 Z90 1)⟩,Z1126,(R (R Z2191 u47 47) u59 59),Z3524⟩,⟨Z518,(R (R Z1389 u95 95) u123 123),Z2343,Z3799⟩,⟨Z717,Z1550,Z2697,Z3939⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1923 34),Z3117,Z4041⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4151,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1216,Z2230,Z3594⟩,⟨(R u73 Z554 73),Z1423,Z2375,Z3860⟩,⟨(R Z772 u111 111),(R u34 (R u1 Z1669 1) 34),Z2788,(R Z3963 u23 23)⟩,⟨Z952,(R u55 (R u39 Z1977 39) 55),(R u128 (R u127 Z3291 127) 128),(R Z4059 u51 51)⟩⟩,⟨⟨⟨(R (R (R Z352 u67 67) u69 69) u103 103),Z4167,(R (R (R Z352 u67 67) u69 69) u103 103),(R (R (R Z352 u67 67) u69 69) u103 103)⟩,(R u73 Z1267 73),Z2257,Z3641⟩,⟨Z614,(R (R Z1470 u31 31) u61 61),Z2474,Z3898⟩,⟨Z789,Z1799,(R (R Z2938 u59 59) u61 61),Z3983⟩,⟨(R u82 Z1007 82),(R Z2086 u9 9),Z3328,Z4077⟩⟩,⟨⟨(R u73 (R u65 Z443 65) 73),(R u82 Z1319 82),(R (R Z2300 u47 47) u61 61),Z3739⟩,⟨Z648,Z1514,(R u98 (R u82 Z2586 82) 98),Z3918⟩,⟨Z811,(R u98 Z1840 98),Z2997,(R Z4023 u23 23)⟩,⟨(R u18 Z1083 18),(R u34 Z2128 34),Z3458,(R Z4119 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4139,(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R Z1179 u95 95) u119 119),Z2198,Z3553⟩,⟨Z529,Z1394,Z2357,Z3817⟩,⟨Z721,(R (R Z1628 u31 31) u64 64),Z2736,Z3945⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1937 98),(R (R Z3198 u61 61) u64 64),(R Z4045 u53 53)⟩⟩,⟨⟨⟨Z287,(R Z4155 u51 51),Z287,Z287⟩,Z1224,Z2236,Z3614⟩,⟨Z581,Z1428,Z2380,Z3866⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1735 98),(R u128 Z2896 128),Z3967⟩,⟨(R (R Z967 u67 67) u81 81),(R u39 Z2016 39),(R u128 (R u127 Z3295 127) 128),Z4063⟩⟩,⟨⟨Z380,Z1274,Z2262,Z3697⟩,⟨Z618,Z1481,(R Z2483 u111 111),Z3903⟩,⟨Z793,(R u34 Z1811 34),(R (R Z2964 u123 123) u125 125),Z3997⟩,⟨(R u82 Z1012 82),Z2093,Z3341,Z4085⟩⟩,⟨⟨(R u73 (R u65 Z450 65) 73),(R u82 Z1329 82),(R (R Z2326 u111 111) u125 125),Z3758⟩,⟨(R u73 Z656 73),Z1528,Z2630,Z3924⟩,⟨Z815,(R u39 Z1867 39),Z3015,(R Z4027 u23 23)⟩,⟨(R u18 Z1093 18),(R u34 Z2137 34),Z3464,Z4123⟩⟩⟩,⟨⟨⟨⟨Z187,(R Z4143 u53 53),Z187,Z187⟩,Z1196,(R (R Z2219 u111 111) u123 123),Z3572⟩,⟨(R u73 Z539 73),Z1401,Z2362,Z3835⟩,⟨Z725,(R u128 Z1645 128),(R (R Z2750 u119 119) u125 125),Z3951⟩,⟨(R u82 Z910 82),(R u98 Z1944 98),(R u128 Z3214 128),Z4049⟩⟩,⟨⟨⟨Z300,(R Z4159 u53 53),Z300,Z300⟩,Z1235,Z2242,Z3618⟩,⟨Z599,Z1437,Z2453,Z3875⟩,⟨Z780,(R u98 Z1740 98),(R u128 Z2903 128),Z3974⟩,⟨(R u18 Z981 18),Z2055,(R u128 (R u127 Z3299 127) 128),Z4069⟩⟩,⟨⟨Z392,Z1288,Z2268,Z3716⟩,⟨Z627,(R (R Z1499 u95 95) u125 125),(R (R Z2538 u81 81) u97 97),Z3909⟩,⟨Z797,(R u34 Z1815 34),Z2969,(R Z4009 u56 56)⟩,⟨Z1051,(R u73 Z2100 73),Z3417,Z4097⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z1337,Z2331,Z3763⟩,⟨Z671,Z1533,(R Z2643 u119 119),Z3930⟩,⟨Z819,(R (R (R Z1904 u69 69) u97 97) u103 103),Z3087,(R Z4031 u23 23)⟩,⟨(R u82 Z1107 82),(R u98 Z2154 98),Z3489,(R Z4127 u51 51)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z205 1),Z4147,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1212,Z2224,Z3579⟩,⟨Z545,Z1411,Z2368,Z3848⟩,⟨(R (R Z749 u31 31) u47 47),(R Z1653 u95 95),Z2781,(R Z3957 u56 56)⟩,⟨Z917,(R u55 (R u39 Z1964 39) 55),(R u128 Z3218 128),Z4055⟩⟩,⟨⟨⟨(R u39 Z318 39),(R Z4163 u56 56),(R u39 Z318 39),(R u39 Z318 39)⟩,(R Z1260 u9 9),Z2253,Z3633⟩,⟨Z610,Z1445,(R (R Z2459 u47 47) u64 64),Z3881⟩,⟨Z785,(R u39 Z1753 39),Z2922,Z3978⟩,⟨(R u82 Z997 82),(R Z2059 u103 103),Z3318,(R Z4073 u51 51)⟩⟩,⟨⟨(R u73 (R u65 Z434 65) 73),(R u18 Z1302 18),Z2276,Z3724⟩,⟨Z634,Z1503,(R u34 (R u18 Z2560 18) 34),(R Z3914 u56 56)⟩,⟨Z807,(R u98 Z1829 98),Z2990,(R Z4017 u23 23)⟩,⟨(R (R Z1070 u69 69) u81 81),(R u73 Z2109 73),Z3445,Z4115⟩⟩,⟨⟨Z497,(R (R Z1366 u31 31) u59 59),Z2337,Z3773⟩,⟨Z707,Z1538,(R (R Z2670 u51 51) u56 56),(R Z3935 u53 53)⟩,⟨Z829,(R u34 Z1916 34),(R (R Z3096 u59 59) u64 64),Z4035⟩,⟨(R u82 Z1114 82),(R u98 Z2161 98),Z3496,Z4131⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z91 1),(R Z4136 u53 53),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1167,(R (R Z2193 u47 47) u59 59),Z3525⟩,⟨Z519,(R (R Z1390 u95 95) u123 123),Z2344,Z3800⟩,⟨Z718,Z1552,Z2699,Z3940⟩,⟨(R u18 Z886 18),(R u34 Z1924 34),(R Z3121 u123 123),Z4042⟩⟩,⟨⟨⟨Z249,Z4152,Z249,Z249⟩,Z1217,Z2231,Z3595⟩,⟨Z557,Z1424,Z2376,Z3861⟩,⟨(R (R Z773 u95 95) u111 111),(R u34 Z1719 34),Z2789,Z3964⟩,⟨Z961,(R (R u39 Z1980 39) u47 47),(R u128 (R u127 Z3292 127) 128),(R Z4060 u53 53)⟩⟩,⟨⟨Z353,Z1268,Z2258,Z3680⟩,⟨Z615,(R (R Z1471 u31 31) u61 61),(R u128 Z2475 128),(R Z3900 u23 23)⟩,⟨Z790,(R u34 Z1800 34),(R (R Z2959 u123 123) u125 125),Z3985⟩,⟨(R u82 Z1009 82),(R Z2088 u9 9),Z3333,Z4078⟩⟩,⟨⟨(R u73 (R u65 Z446 65) 73),(R u82 Z1323 82),(R (R Z2302 u47 47) u61 61),Z3741⟩,⟨(R u73 Z650 73),Z1515,(R u98 (R u82 Z2587 82) 98),Z3919⟩,⟨Z812,Z1850,Z2998,(R Z4024 u23 23)⟩,⟨(R u18 Z1087 18),(R u34 Z2131 34),Z3460,(R Z4120 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4140,(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R Z1180 u95 95) u119 119),Z2205,Z3559⟩,⟨Z530,Z1395,Z2358,Z3823⟩,⟨Z722,(R (R Z1629 u31 31) u64 64),Z2745,Z3946⟩,⟨(R u82 Z906 82),(R u98 Z1938 98),(R (R Z3199 u61 61) u64 64),(R Z4046 u56 56)⟩⟩,⟨⟨⟨Z288,(R Z4156 u51 51),Z288,Z288⟩,Z1225,Z2239,Z3615⟩,⟨Z588,Z1429,Z2381,Z3868⟩,⟨Z777,(R u98 Z1736 98),(R u128 Z2899 128),Z3970⟩,⟨Z970,(R u39 Z2020 39),(R u128 (R u127 Z3296 127) 128),Z4064⟩⟩,⟨⟨Z385,(R u73 Z1277 73),Z2265,Z3703⟩,⟨Z621,(R (R Z1495 u95 95) u125 125),Z2488,Z3904⟩,⟨Z794,(R u34 Z1812 34),Z2965,Z3999⟩,⟨Z1021,(R u73 Z2094 73),Z3372,(R Z4091 u51 51)⟩⟩,⟨⟨(R u73 (R u65 Z452 65) 73),(R u82 Z1331 82),(R (R Z2328 u111 111) u125 125),Z3759⟩,⟨(R u73 Z657 73),Z1529,Z2636,Z3925⟩,⟨Z816,Z1886,Z3016,(R (R Z4028 u23 23) u51 51)⟩,⟨(R u18 Z1094 18),(R u98 Z2145 98),Z3465,Z4124⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),(R Z4144 u53 53),(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,Z1199,(R (R Z2221 u111 111) u123 123),Z3574⟩,⟨(R u73 Z541 73),Z1404,Z2363,Z3837⟩,⟨Z735,(R u128 Z1650 128),(R (R Z2752 u119 119) u125 125),Z3952⟩,⟨(R u82 Z912 82),(R u98 Z1948 98),(R u128 Z3215 128),Z4050⟩⟩,⟨⟨⟨Z305,(R Z4160 u53 53),Z305,Z305⟩,Z1248,Z2243,Z3619⟩,⟨Z604,Z1439,(R (R Z2456 u47 47) u64 64),Z3876⟩,⟨Z781,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u128 Z2905 128),(R Z3975 u51 51)⟩,⟨(R u18 Z983 18),Z2056,(R u128 (R u127 Z3300 127) 128),Z4070⟩⟩,⟨⟨Z401,(R u18 Z1290 18),Z2269,Z3718⟩,⟨Z628,Z1500,(R (R Z2539 u81 81) u97 97),Z3910⟩,⟨Z804,(R u98 Z1826 98),Z2977,Z4011⟩,⟨Z1053,Z2102,Z3432,Z4099⟩⟩,⟨⟨(R u73 Z486 73),Z1341,Z2332,Z3764⟩,⟨Z694,Z1534,(R (R Z2645 u119 119) u123 123),Z3931⟩,⟨Z820,Z1905,(R (R Z3092 u59 59) u64 64),(R Z4032 u23 23)⟩,⟨(R u82 Z1108 82),(R u98 Z2157 98),Z3491,(R Z4128 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z207 1),Z4148,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1213,Z2226,Z3589⟩,⟨Z548,Z1412,Z2370,Z3854⟩,⟨(R (R Z750 u31 31) u47 47),(R u34 (R u1 Z1663 1) 34),Z2782,Z3958⟩,⟨(R (R Z940 u23 23) u51 51),(R u55 (R u39 Z1968 39) 55),(R u128 Z3219 128),Z4056⟩⟩,⟨⟨⟨Z334,(R Z4164 u56 56),Z334,Z334⟩,Z1262,Z2254,Z3635⟩,⟨Z611,Z1446,(R (R Z2460 u47 47) u64 64),Z3895⟩,⟨Z786,Z1780,(R (R Z2933 u59 59) u61 61),Z3979⟩,⟨(R u82 Z998 82),Z2064,Z3321,(R Z4074 u53 53)⟩⟩,⟨⟨(R u73 (R u65 Z437 65) 73),(R u18 Z1303 18),Z2294,Z3733⟩,⟨(R Z643 u9 9),Z1504,(R u34 (R u18 Z2561 18) 34),Z3915⟩,⟨Z808,(R u98 Z1836 98),Z2992,(R Z4018 u23 23)⟩,⟨(R (R Z1074 u69 69) u81 81),Z2117,Z3451,Z4116⟩⟩,⟨⟨Z498,(R (R Z1367 u31 31) u59 59),Z2339,Z3774⟩,⟨Z709,Z1540,Z2679,(R Z3936 u56 56)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1917 34),(R u128 Z3108 128),Z4036⟩,⟨(R u82 Z1115 82),Z2166,Z3498,Z4132⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
