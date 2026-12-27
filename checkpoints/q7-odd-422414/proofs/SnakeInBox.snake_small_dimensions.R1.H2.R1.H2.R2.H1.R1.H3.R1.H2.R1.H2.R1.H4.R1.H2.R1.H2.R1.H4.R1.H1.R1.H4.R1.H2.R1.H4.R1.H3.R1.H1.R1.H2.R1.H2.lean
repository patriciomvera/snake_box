import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def s2394469 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 131955220676686) (lf 141838208024582) (lf 141838208024582)) (lf 106113677910169) (lf 44535523139599) (lf 7852417075)) (node (lf 43431850270727) (lf 11879686285) (lf 6241853525) (lf 3195139)) (node (lf 86321931657363) (lf 1515577) (lf 1558297153620230170) (lf 3195205)) (node (lf 2080595979) (lf 1745101) (lf 66528037642343) (lf 3375485))) (node (node (lf 11208417415) (lf 8265006124671624741008) (lf 53331750412365) (lf 8121147495)) (node (lf 113811198713999) (lf 96768768688294) (lf 65426781003799) (lf 3490065)) (node (lf 10256777027746147745798) (lf 136901614182553) (lf 6241820701) (lf 3539279)) (node (lf 121508719730837) (lf 1035941177416278150) (lf 1117020816129196200) (lf 95667175669776))) (node (node (lf 5033271307) (lf 3825606697) (lf 132506252353743) (lf 136905574121688)) (node (lf 79724190736521) (lf 91882494582086001678942224) (lf 66526963769431) (lf 3440927)) (node (lf 31337759301641) (lf 499757) (lf 6375989279) (lf 3473761)) (node (lf 720663361889681550) (lf 14027399305) (lf 16175177933) (lf 1277980))) (node (node (lf 15944059559947) (lf 11745468587) (lf 5839167571) (lf 909407)) (node (lf 1204243) (lf 8855301943827497320616) (lf 119311441666201) (lf 3211569)) (node (lf 6789122479188201341064) (lf 96718788228421268288241712) (lf 23757373539) (lf 3457393)) (node (lf 18143888220177) (lf 7315529805) (lf 62129722695761) (lf 126455514972206)))) (node (node (node (lf 9799024774) (lf 123708011454623) (lf 43435743043599) (lf 1666396741098422322)) (node (lf 43432789794827) (lf 15906218125) (lf 16443416787) (lf 3293443)) (node (lf 117110136348821) (lf 35737953443865) (lf 794717) (lf 3162439)) (node (lf 87421711769739) (lf 56630687948871) (lf 66528037642281) (lf 3506557))) (node (node (lf 13745036271623) (lf 1482921) (lf 62128917192783) (lf 7986798679)) (node (lf 96217938911367) (lf 1450033) (lf 103367511432038389123694614) (lf 3211543)) (node (lf 87421443301511) (lf 1414164371881738282) (lf 1008927826794610844) (lf 3490135)) (node (lf 8117414157133615939732) (lf 7047028807) (lf 15906660523) (lf 123154966773776))) (node (node (lf 2885902347) (lf 11879653543) (lf 123709085556881) (lf 8657805373)) (node (lf 97316511015049) (lf 106114751783081) (lf 66526963769429) (lf 3326241)) (node (lf 84628054252196339615170568) (lf 4094074909) (lf 106390194929471084095471648) (lf 3162467)) (node (lf 87421510402190) (lf 8560262142083443769480) (lf 7584211023) (lf 126454307012636))) (node (node (lf 86321394720907) (lf 3288703019) (lf 712787) (lf 1056889)) (node (lf 5570224147) (lf 3825639475) (lf 136903762026649) (lf 3391803)) (node (lf 7969822190145161576584) (lf 106115557171377) (lf 65427989127207) (lf 3359091)) (node (lf 53328528777233) (lf 14027432139) (lf 111225898279995991999184976) (lf 1753174)))) (node (node (node (lf 2617434119) (lf 106113677893777) (lf 100949364644899552838074382) (lf 8121131061)) (node (lf 87420906365067) (lf 61026184060971) (lf 14564368533) (lf 3482023)) (node (lf 17044108140563) (lf 11511056563710483300376) (lf 761933) (lf 3490121)) (node (lf 85837127537679366701088780) (lf 118211393167559) (lf 136905372803303) (lf 3408255))) (node (node (lf 84122371432583) (lf 56628003282983) (lf 53331750363153) (lf 66528440393785)) (node (lf 6420178585566483398790) (lf 62126769446959) (lf 118761685926086) (lf 3490073)) (node (lf 118208171532423) (lf 1414164371210584090) (lf 794719) (lf 3440987)) (node (lf 17044242358287) (lf 7047028745) (lf 1859787) (lf 86871619387416))) (node (node (lf 10403029131) (lf 12416589993) (lf 132505178546321) (lf 1711438234393477180)) (node (lf 114910844559501) (lf 132503030849681) (lf 66526963769369) (lf 3260709)) (node (lf 119307280507029) (lf 105565801316524) (lf 123709890896033) (lf 3342697)) (node (lf 35736342749213) (lf 1486230763086635018) (lf 7449731119) (lf 105563719991326))) (node (node (lf 112710479126669) (lf 3288702989) (lf 118211795902611) (lf 8658034801)) (node (lf 10403111059) (lf 7852204085) (lf 136903761928345) (lf 3375425)) (node (lf 2080612379) (lf 106115490054304) (lf 128108608413863) (lf 3375481)) (node (lf 53330676293657) (lf 15906513101) (lf 132506789224625) (lf 2031736)))) (node (node (node (lf 13355786375) (lf 123705863905425) (lf 114363102478478) (lf 8121131061)) (node (lf 96216999387271) (lf 91277957943850287122137102) (lf 65426915254355) (lf 3195149)) (node (lf 47830433718279) (lf 136901614280857) (lf 53332555767837) (lf 3408207)) (node (lf 103914386186389) (lf 118211393151111) (lf 136904835915945) (lf 3539327))) (node (node (lf 900812294115631238) (lf 95668787273862) (lf 114912858316945) (lf 113643749955258445950943288)) (node (lf 9346855575561) (lf 35737416572945) (lf 1777753) (lf 3490077)) (node (lf 31337759301653) (lf 4362575901) (lf 778327) (lf 3318163)) (node (lf 86441664369572064459407374) (lf 15638012103) (lf 1941613) (lf 131951596797976))) (node (node (lf 11476885643) (lf 15637749897) (lf 8855446076609906966672) (lf 1056831)) (node (lf 7674566190327676371080) (lf 132504104607913) (lf 123709622509769) (lf 3244331)) (node (lf 101715094446217) (lf 4362592287) (lf 123709823778976) (lf 3342701)) (node (lf 53328528793625) (lf 1679437) (lf 62129856946225) (lf 131951999451166))) (node (node (lf 1171471) (lf 11879686315) (lf 1744981) (lf 8657969217)) (node (lf 15944596496403) (lf 16443187381) (lf 9150593986187708924056) (lf 3506497)) (node (lf 237595) (lf 630857) (lf 1044962122311188646) (lf 3506553)) (node (lf 88521357631633) (lf 15906480269) (lf 132506722107568) (lf 136352327729216))))) (node (node (node (node (node (lf 1138823) (lf 131956428636256) (lf 1138823) (lf 1138823)) (lf 123705863954585) (lf 61028331806791) (lf 7986634803)) (node (lf 25840603766799) (lf 15906250925) (lf 5973385237) (lf 3227907)) (node (lf 99516339626131) (lf 35737953542169) (lf 1810525) (lf 3260741)) (node (lf 253979) (lf 14228750536) (lf 66527500755017) (lf 3391869))) (node (node (lf 13355901063) (lf 8265006124671490523280) (lf 62127843434573) (lf 8121147479)) (node (lf 96217938911371) (lf 96768768688270) (lf 103367511432038939215151174) (lf 3522833)) (node (lf 10256777031044682629126) (lf 864792845361676440) (lf 123709890928797) (lf 3359063)) (node (lf 121508719730829) (lf 1035945575462789254) (lf 1117024664621220008) (lf 1179664))) (node (node (lf 1812062219) (lf 7046832169) (lf 123709085573265) (lf 136905574121656)) (node (lf 97316511015053) (lf 106114751783085) (lf 53332287348761) (lf 3473695)) (node (lf 48932092846103) (lf 499741) (lf 1843297) (lf 3490145)) (node (lf 87971601793174) (lf 15638143177) (lf 16175177901) (lf 105563585773596))) (node (node (lf 24740957921293) (lf 11745452171) (lf 5839167571) (lf 909375)) (node (lf 5570207763) (lf 434227) (lf 136903762043033) (lf 3178809)) (node (lf 7969714099905612644488) (lf 96718788228421268288241696) (lf 1884387) (lf 3482023)) (node (lf 35736342732825) (lf 5436448781) (lf 62129722695729) (lf 131953073193006)))) (node (node (node (lf 1105927) (lf 88521223381137) (lf 61028197556239) (lf 2007157)) (node (lf 43432789794823) (lf 8707709976289488486540) (lf 14295916693) (lf 3326211)) (node (lf 954862087250813074) (lf 66524816023593) (lf 6510321693) (lf 3211591)) (node (lf 85772310036618) (lf 47834057990151) (lf 62129453998121) (lf 3539325))) (node (node (lf 22541666230281) (lf 1482925) (lf 53331750412305) (lf 2039929)) (node (lf 113810124955783) (lf 35737416622125) (lf 119311441748119) (lf 3277079)) (node (lf 118208171548823) (lf 1414164371881738266) (lf 123160135106716) (lf 3539287)) (node (lf 8117414157133615939724) (lf 5973352521) (lf 1941707) (lf 126453501706256))) (node (node (lf 5033385995) (lf 12416524455) (lf 132505178579089) (lf 1711438234930479196)) (node (lf 114908697059465) (lf 132503030849705) (lf 53332287332377) (lf 3178789)) (node (lf 84628054252200188107210760) (lf 4094009373) (lf 106390194929471083827036192) (lf 3309923)) (node (lf 1318945) (lf 1663051) (lf 7584210991) (lf 131951865233436))) (node (node (lf 95117487743115) (lf 4094009387) (lf 5839151123) (lf 1056881)) (node (lf 3422773267) (lf 4094074931) (lf 136904298930377) (lf 3506491)) (node (lf 7969822190145161560200) (lf 106115557171361) (lf 61029808365639) (lf 3391859)) (node (lf 53330676293661) (lf 14832738507) (lf 111225898279995991998988336) (lf 1835104)))) (node (node (node (lf 4764917767) (lf 123705863938193) (lf 114912858300615) (lf 958549)) (node (lf 96216999387275) (lf 61026184060943) (lf 16443482325) (lf 3514795)) (node (lf 47830433718291) (lf 11511308769138242388008) (lf 6241755165) (lf 3162443)) (node (lf 85837127663781805736280084) (lf 127007486189767) (lf 132506789404873) (lf 3441023))) (node (node (lf 92919001391241) (lf 56628003266567) (lf 62128917192721) (lf 66528440164409)) (node (lf 7600842271574581174410) (lf 62125695688721) (lf 118761685926038) (lf 3522841)) (node (lf 711652314142883974) (lf 1548349) (lf 6510338135) (lf 3473755)) (node (lf 86441664369572614550798358) (lf 99135754527527676485877768) (lf 1859755) (lf 1245208))) (node (node (lf 10403045515) (lf 11879653513) (lf 132506252353681) (lf 1056887)) (node (lf 114910844559497) (lf 106114751766673) (lf 123709622509781) (lf 3309861)) (node (lf 101715631349911) (lf 103915929829532) (lf 123709622460577) (lf 3178861)) (node (lf 53328528793629) (lf 13893214411) (lf 1974385) (lf 113260301500446))) (node (node (lf 112711552868493) (lf 7315267629) (lf 117661972979858) (lf 8658034785)) (node (lf 14161207443) (lf 12685058227) (lf 9150593986187843240136) (lf 3408193)) (node (lf 1946378259) (lf 106115489988768) (lf 127008828350631) (lf 3408249)) (node (lf 53330676293649) (lf 14027432077) (lf 132506990739664) (lf 113262583201856)))) (node (node (node (lf 10134610055) (lf 123708011454617) (lf 114363102445710) (lf 136905641074869)) (node (lf 113809185431687) (lf 97318524510351) (lf 48934106587159) (lf 3244303)) (node (lf 47830836371475) (lf 106115288604825) (lf 6510321741) (lf 3440975)) (node (lf 121506572230805) (lf 127007486173319) (lf 136905372803273) (lf 83572547584016))) (node (node (lf 900812294652502150) (lf 126455112851590) (lf 123709085573321) (lf 113643749955258445950812216)) (node (lf 82209907429036952849072140) (lf 62126769446953) (lf 53332287348821) (lf 3522845)) (node (lf 48929945346069) (lf 532541) (lf 778319) (lf 3375457)) (node (lf 88521357615255) (lf 13490512009) (lf 7584194637) (lf 136349643374616))) (node (node (lf 13624369291) (lf 1400875) (lf 8855446076609906933904) (lf 974959)) (node (lf 7674638256168252850316) (lf 132503030800529) (lf 136904298930391) (lf 3309867)) (node (lf 119309428007061) (lf 516143) (lf 123709555343520) (lf 3285391)) (node (lf 35736342749201) (lf 5436448843) (lf 62129856913489) (lf 136350046027806))) (node (node (lf 17043571204107) (lf 12684992683) (lf 5973385299) (lf 8657838145)) (node (lf 46731190542357) (lf 12685058197) (lf 1558297154291384394) (lf 3522881)) (node (lf 2080595987) (lf 178126521466952) (lf 127558852591782) (lf 3539321)) (node (lf 106113677910173) (lf 1695823) (lf 1085497268139327664) (lf 117661569302606))))) (node (node (node (node (node (lf 1204359) (lf 131956831289446) (lf 1204359) (lf 1204359)) (lf 106113677910161) (lf 61028331806735) (lf 1666396741098553426)) (node (lf 43432789811215) (lf 12684992653) (lf 14564368595) (lf 3260675)) (node (lf 99516339658901) (lf 66524816023605) (lf 6510321749) (lf 3293509)) (node (lf 221195) (lf 1630279) (lf 66527500754985) (lf 3416479))) (node (node (lf 13356032135) (lf 160532187676712) (lf 53331750412361) (lf 974951)) (node (lf 113810124955787) (lf 96768768655502) (lf 103367511432038939215151126) (lf 3227925)) (node (lf 87421443301523) (lf 1116998273120764072) (lf 123709890863261) (lf 3408215)) (node (lf 6936696433977169445004) (lf 1646665) (lf 1941731) (lf 105562780467216))) (node (node (lf 2885804043) (lf 7046897705) (lf 132505178595473) (lf 136905573990584)) (node (lf 114908697059469) (lf 97318524526737) (lf 66526426882121) (lf 3490079)) (node (lf 84628054144109948558278664) (lf 4362575925) (lf 106390194929471084095537232) (lf 3514795)) (node (lf 87971601793166) (lf 14564270217) (lf 131957301805228) (lf 113260167282716))) (node (node (lf 42333143965709) (lf 95669055742090) (lf 47834460741651) (lf 778303)) (node (lf 1812127763) (lf 417811) (lf 136904298930389) (lf 3211577)) (node (lf 7969822190145161576596) (lf 96718788228421268288176160) (lf 1892455) (lf 3506545)) (node (lf 53328528777241) (lf 7315628109) (lf 62129722499121) (lf 1572928)))) (node (node (node (lf 1543626759) (lf 106113677893785) (lf 100949364644900102929465358) (lf 991349)) (node (lf 43433863667727) (lf 1433647) (lf 14832836821) (lf 3350935)) (node (lf 954862087519248530) (lf 66524816023577) (lf 761941) (lf 3342663)) (node (lf 1286173) (lf 12027736546106405347334) (lf 13282160193960348811304) (lf 3359103))) (node (node (lf 40133852274697) (lf 12081004712) (lf 62127843434513) (lf 66528440393833)) (node (lf 113811198697607) (lf 35737416622121) (lf 119311441649815) (lf 3408153)) (node (lf 118207768879239) (lf 1414164371881672730) (lf 123160135041180) (lf 3359067)) (node (lf 8117414157133615890572) (lf 7047094345) (lf 1941675) (lf 131951059927056))) (node (node (lf 5033517067) (lf 11342766217) (lf 132506252353737) (lf 1711438234930479164)) (node (lf 114910844559503) (lf 106114751783057) (lf 66526963769417) (lf 3195173)) (node (lf 84122774184073) (lf 106115557138589) (lf 123709890961617) (lf 3178857)) (node (lf 18144022470681) (lf 5302231115) (lf 7449927759) (lf 136349911810076))) (node (node (lf 112710479093899) (lf 3020251149) (lf 5839151123) (lf 1056865)) (node (lf 10134659219) (lf 4094107701) (lf 123709622395033) (lf 3522875)) (node (lf 1269787) (lf 106115288670369) (lf 128108608643271) (lf 3424627)) (node (lf 35736342700049) (lf 15906480331) (lf 111225898279995991730552880) (lf 1884262)))) (node (node (node (lf 9597689991) (lf 123708011454621) (lf 114912858267791) (lf 958517)) (node (lf 113809185431691) (lf 61026049810447) (lf 14832803989) (lf 3547567)) (node (lf 17044108140551) (lf 106115288703129) (lf 761885) (lf 3342667)) (node (lf 85837127663781805736280076) (lf 127008023060679) (lf 132506789404841) (lf 3473791))) (node (node (lf 110511187435657) (lf 127005338443943) (lf 123709085573325) (lf 66528306077753)) (node (lf 7600842271574581174406) (lf 35737416605713) (lf 118761685827734) (lf 3375389)) (node (lf 963853893275631750) (lf 4362575925) (lf 6510338127) (lf 3490139)) (node (lf 86441664369572614550798350) (lf 14027399367) (lf 1663147) (lf 105563317338136))) (node (node (lf 11476787339) (lf 15637815465) (lf 8265082710607389065360) (lf 1056879)) (node (lf 114910844690577) (lf 132504104607917) (lf 136903762043093) (lf 3326245)) (node (lf 101715094462601) (lf 532543) (lf 123709823844560) (lf 3244397)) (node (lf 18144022437905) (lf 13893197963) (lf 62129856946281) (lf 123155906297886))) (node (node (lf 112711552966797) (lf 7315365933) (lf 14228807826) (lf 8658034753)) (node (lf 14161240211) (lf 12685090997) (lf 8265118743802991411352) (lf 3440961)) (node (lf 1946378251) (lf 106115221553312) (lf 127558852821190) (lf 3424633)) (node (lf 87046201075363972919787536) (lf 15906611405) (lf 132506990739632) (lf 126456722931776)))) (node (node (node (lf 11208351879) (lf 123708011454609) (lf 113813011087502) (lf 16443408564)) (node (lf 96217938927759) (lf 97318524477583) (lf 65426915254295) (lf 3375377)) (node (lf 47830836371463) (lf 136902151184553) (lf 53332555702301) (lf 3457359)) (node (lf 103914386137229) (lf 127008023044231) (lf 136905372803241) (lf 85771570872336))) (node (node (lf 1138699) (lf 3825541159) (lf 132505178595529) (lf 113643749955258445145505848)) (node (lf 82209907429036952849072136) (lf 62125695639569) (lf 66526426882133) (lf 3359007)) (node (lf 31338296188951) (lf 499765) (lf 778271) (lf 3408225)) (node (lf 88521357582479) (lf 14564335817) (lf 7584194605) (lf 86871887822876))) (node (node (lf 13624500363) (lf 3154468875) (lf 8855446076609772716176) (lf 974943)) (node (lf 7674638256168252850312) (lf 132504104607889) (lf 123709622509721) (lf 3326251)) (node (lf 101715631349897) (lf 516127) (lf 1013430876934635680) (lf 3375473)) (node (lf 53328528793617) (lf 7315497035) (lf 62129856913457) (lf 1425454))) (node (node (lf 43431850270731) (lf 15906218155) (lf 6241820755) (lf 3162371)) (node (lf 10182981059645284720658) (lf 16443220149) (lf 1558297154291384346) (lf 3547567)) (node (lf 2080595987) (lf 1679561) (lf 127008761233574) (lf 3187075)) (node (lf 123705863954589) (lf 44535523139655) (lf 7986913363) (lf 123159127523406))))) (node (node (node (node (lf 1204363) (lf 123705863954577) (lf 61028197556295) (lf 1666396741098553394)) (node (lf 43433863553039) (lf 15906349229) (lf 14832804051) (lf 3285391)) (node (lf 117108525703317) (lf 66524279119897) (lf 6510321741) (lf 3342661)) (node (lf 87421711769747) (lf 47834058006599) (lf 66528037642313) (lf 3441021))) (node (node (lf 7305658333200028598407) (lf 1417385) (lf 62127843434569) (lf 974935)) (node (lf 113811198697611) (lf 96218677297294) (lf 103367511432038939215052822) (lf 3277077)) (node (lf 118207768879251) (lf 1116994424494424216) (lf 123160135106764) (lf 3424599)) (node (lf 8117288054694580748428) (lf 5436416071) (lf 15906660555) (lf 113259361976336))) (node (node (lf 5033287691) (lf 7046766601) (lf 132506252353741) (lf 136904768684216)) (node (lf 88520417992841) (lf 132503030849709) (lf 66526426882073) (lf 3522847)) (node (lf 84628054252200188107210772) (lf 4362575901) (lf 106390194929471084095537184) (lf 3539297)) (node (lf 87971601760398) (lf 15638012041) (lf 7584211047) (lf 123155772080156))) (node (node (lf 9887797121271134789642) (lf 1417261) (lf 696403) (lf 14093888997944969642046)) (node (lf 3422740499) (lf 1482805) (lf 123709622493337) (lf 3359035)) (node (lf 7969822186296669536392) (lf 96718788228421268019740704) (lf 57731273482311) (lf 3539313)) (node (lf 35736342732817) (lf 7315496973) (lf 62129454063665) (lf 1687630)))) (node (node (node (lf 4764852231) (lf 123705863938201) (lf 100949364644900102929432590) (lf 8121131093)) (node (lf 81605370723237347941498886) (lf 26941189349391) (lf 16443449557) (lf 3449251)) (node (lf 1237015) (lf 66524279021593) (lf 6241820701) (lf 3424585)) (node (lf 85835946946058649289785356) (lf 12027736550504451858438) (lf 13282196222757367775272) (lf 3383707))) (node (node (lf 40134926082057) (lf 1368103) (lf 53331750395921) (lf 66528440393817)) (node (lf 113811198828687) (lf 35737416622097) (lf 118211661586583) (lf 3473689)) (node (lf 118208171532435) (lf 1414163271698956314) (lf 121510263619740) (lf 3391835)) (node (lf 1302559) (lf 7047159881) (lf 15906463915) (lf 85772107743256))) (node (node (lf 9597722763) (lf 15637749927) (lf 123709085524113) (lf 1711438234930348092)) (node (lf 97316510998665) (lf 132504104607919) (lf 53332287234073) (lf 3227941)) (node (lf 101715094462613) (lf 106115557073053) (lf 123709890961569) (lf 3211625)) (node (lf 18144022470673) (lf 5302214667) (lf 7449927727) (lf 1294366))) (node (node (lf 95118293082253) (lf 7315234859) (lf 679955) (lf 1056833)) (node (lf 10403094675) (lf 3825639445) (lf 136904298930329) (lf 3350935)) (node (lf 2080612379) (lf 106115490054320) (lf 128108608643239) (lf 3252619)) (node (lf 53328528744465) (lf 14832771277) (lf 132507057660081) (lf 1966192)))) (node (node (node (lf 11208302727) (lf 106113677861009) (lf 114363102478534) (lf 8121131093)) (node (lf 87420906365063) (lf 91277957943850287122169870) (lf 1761367) (lf 3383707)) (node (lf 47830836387863) (lf 136902151184565) (lf 6510321749) (lf 3359055)) (node (lf 86322065875085) (lf 127008023109831) (lf 136904835915977) (lf 3506559))) (node (node (lf 756688309946753158) (lf 127005338427527) (lf 132505178595533) (lf 113643749955258445950943320)) (node (lf 1187857) (lf 62126769446957) (lf 118211594469526) (lf 3391773)) (node (lf 1253401) (lf 4362575917) (lf 6510338079) (lf 3539291)) (node (lf 86441664369572614550765582) (lf 14564270279) (lf 129757540335786) (lf 123155503644696))) (node (node (lf 13624270987) (lf 15637881001) (lf 8855378520966094717072) (lf 1056863)) (node (lf 6493974569610265067656) (lf 106114751733905) (lf 119311441764505) (lf 3162411)) (node (lf 119309428007063) (lf 4362592303) (lf 123709823844512) (lf 3309933)) (node (lf 35736342749209) (lf 113263389532298) (lf 62129856946257) (lf 126454441230366))) (node (node (lf 918828891648401546) (lf 7315234829) (lf 14363025554) (lf 8657969249)) (node (lf 7748434236364146507923) (lf 12416622741) (lf 9150562459341049888920) (lf 3473729)) (node (lf 1946378251) (lf 869298094524989600) (lf 127558852821158) (lf 3449251)) (node (lf 88521357631641) (lf 14832738445) (lf 132506990543024) (lf 131954281152576)))) (node (node (node (lf 13355835527) (lf 7084274890716363292816) (lf 1712209) (lf 991351)) (node (lf 113810124972175) (lf 792729753094504590) (lf 47834326425623) (lf 3457297)) (node (lf 10256524826167014998022) (lf 136902151184537) (lf 6510321693) (lf 3490127)) (node (lf 121506572181645) (lf 963883583378350214) (lf 1080992019110232232) (lf 86871082516496))) (node (node (lf 2885787659) (lf 7046766631) (lf 114912858284177) (lf 136904835801273)) (node (lf 82209907429036952849055752) (lf 62126769446929) (lf 53332287348809) (lf 3408159)) (node (lf 48930482233367) (lf 4094009373) (lf 6376054863) (lf 3440993)) (node (lf 720663361889681550) (lf 15638077641) (lf 1639371844329504812) (lf 95667980976156))) (node (node (lf 7453250302387237781643) (lf 1342097980676988938) (lf 1728595) (lf 974911)) (node (lf 7674638256168252833928) (lf 7084346957107568115856) (lf 136903762043081) (lf 3522863)) (node (lf 119309428007049) (lf 1581121) (lf 1859683) (lf 3408241)) (node (lf 53330676293663) (lf 6241787981) (lf 62129856716849) (lf 105564793733166))) (node (node (lf 17043571204103) (lf 12685025453) (lf 7852433491) (lf 3187075)) (node (lf 10182981059645553156114) (lf 16443154581) (lf 1558297154291318810) (lf 3178821)) (node (lf 2080595979) (lf 1745097) (lf 1908841) (lf 3219847)) (node (lf 88521357598865) (lf 61028331806795) (lf 7986913331) (lf 126457662455886))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f7e15982bf0fbd 0x1f7c3d082b10f49 0x171c2e487fe8f43 0x201e1de83828fbf) (w 0x202620e83b50831 0x1f82405c12d0011 0x1f8a3f0c8050b96 0x1f863f085c70b9e)) (q (w 0x1bc435ec78f0d79 0x203e3c786f0901b 0x1bea408c4390831 0x1ddc3ba46fb8d2a) (w 0xd9a40ac6f51027 0x13841c14817857e 0x1dd43bb873e9033 0x77c29b854a9037))) (q (q (w 0x16043108636903b 0x208600d8008903f 0x199a411c6bd0e75 0x18ea34bc6970f1a) (w 0x1cea412c68f0eea 0x1e3c3c648278f1e 0x199c415c73b1053 0x1b9a417c54b105b)) (q (w 0x20a43b846e78f1e 0x207c2e386671053 0x93c2d1481f8c42 0x20ce00d841a9063) (w 0x106c41ac3e9100d 0x1e343c7875c906f 0x10e421f83829073 0x20ee34a86c6887f)))) (q (q (q (w 0x199a350c7450d41 0x1a543cc483d8f2e 0x152a363c6c70cce 0x6d241fc43303de) (w 0x188c3f848418306 0x20dc20e48438fd2 0x1fc431087ec906f 0x77c0ed87a8908b)) (q (w 0x212610381c6908f 0x17d2425c33b06c1 0xea426c5f907e2 0x1b9c378484f802e) (w 0x214e10481c690a3 0x1b4634386d10449 0x20d2352c76f0d49 0x1c0c1bd4835890a))) (q (q (w 0xc5411646878d0e 0x2156277816a8e07 0x1cf242bc4ed0ab5 0x156a42cc7830f0a) (w 0x4ac0e3485b8882 0x70c09587e890bb 0x218605781c490bf 0x58a431c0a30011)) (q (w 0x1f9a432c4dd0256 0x1f72433c7dd015e 0xc6c116486390c6 0x4ac270816290d3) (w 0x21b61aa836490d7 0x1be4437c7450e85 0x1c72438c5490df3 0xb641ba471d8ec6))))) (q (q (q (q (w 0x21d6226855a90e7 0x152238fc7450e3d 0x1e1437948779046 0x1e3c39648798f06) (w 0x1baa43dc73b0e5b 0x1e1437446eb8d26 0x1bae37587348dd3 0xd9243ec72d0f01)) (q (w 0x624004487f90e2 0xd4a441c1871103 0x22161b8837504fe 0x1b541bd868d0e0d) (w 0x22261cb8416910f 0xdca3c9c7930ccd 0xc6c381488b8506 0x206626b88188e07))) (q (q (w 0xe0a432c20310c9 0x14e43f4488d886a 0x13b4273888c911f 0x18ea448c5570ab2) (w 0x14c43f54893902a 0x1c9e3bb8726912b 0x1e3c39148978d82 0x1b7e34a86de8e47)) (q (w 0x210a44cc2c306e5 0x13043f8489b89de 0x1cea44ec7eb0fd2 0x1e143c1489f8e46) (w 0x1b1634986c49143 0x1522451c4e30c89 0x712349c6930e86 0xb0c11648a5814a)))) (q (q (q (w 0x22a605782a2914f 0x226a455c6ff06f5 0x1a3436a489b89ba 0xbbc383868d844a) (w 0x28c0e242ef86f6 0x22b609281c28dab 0x892453c2c9114d 0x1be41b246cd8d9a)) (q (w 0x22c605781c8915f 0x22459c2cf06dd 0x1e3c38b48b580b2 0x103c45bc73b0e2f) (w 0x22ee3c2872e9173 0x22fe27e88bd8e4a 0x15ea42ac31f10a9 0xdca460c2350b2a))) (q (q (w 0x68408648c385aa 0x2c2462c2fb092a 0x231e20d841700ae 0x156420b83eb0705) (w 0x231607688c49193 0x199c1b2880f0f19 0x1efa465c347101f 0x66c08647bf868e)) (q (w 0x12ca086c0ef092a 0x1f22466c4d708e2 0x1e5a467c7d702de 0x1b1c0db47978e8a) (w 0xef41e185f88d8f 0x234e348876091a3 0x171246ac5150f8d 0xe0422e48d787e2)))))) (q (q (q (q (q (w 0xe6c20d48d986fe 0x89c115832691b7 0x237e157836691bb 0x1da23b6c7770ed9) (w 0x7dc0e147698f1e 0x8ac192478f8256 0x94416f48e1844e 0x238e43c836285bf)) (q (w 0x1e1a472c2f506a5 0x1a3e3ba864f0d1e 0x4c43bac12f0011 0x192c450877291cf) (w 0xb3c2fa48e98c72 0x9e613c822c91d7 0x1b2c476c77d0cf9 0x1daa477c2250002))) (q (q (w 0x3240b0476b8f0a 0xf161e2803891e3 0x19f633f867d0001 0x19fe00180070269) (w 0x1d7a412c8250f0d 0x8c20d475f9142 0x23d6306860891e7 0xd8c428c8510659)) (q (w 0x23de33286570676 0x8a416c835306dd 0x10f41c148f9844e 0x23f6078800891f7) (w 0x193a34ac6950dd9 0x1e02376c51f0686 0x2ac0e348ff8dce 0x240e1ea841c9203)))) (q (q (q (w 0x1bda482c5810c79 0x22348c7610d22 0x1540e246f78152 0xa0c151476180b2) (w 0x9ec13f82a2920f 0x242e12482a29213 0x243609481250011 0x17ca487c5930be5)) (q (w 0x1df438949118b72 0x244e10481c28e27 0x205a48ac4410aa9 0x1eb240bc6650cae) (w 0xac43f1c7e3055e 0x1e843f14917851a 0x197432b89048fc7 0xe442698382920b))) (q (q (w 0x12d248cc4b70966 0x107248dc4d90722 0xd0c3e1491d872e 0x24862468382923f) (w 0x105a491c0af0831 0x9542d049258722 0xe0a493c5f30bee 0x12da494c4d309b2)) (q (w 0x13ac1c1492b8732 0x24be2438382925b 0x190432382f90c39 0x24ce2bf86469263) (w 0x190432282570b3d 0x24de12a8646926b 0x223249cc263054d 0xa1c445488d8876))))) (q (q (q (q (w 0x2bc20e488b91ae 0x24f622084169277 0x24fe1ba82f506e5 0x1bfa4a0c53b0fcd) (w 0x1bfe1bd800111da 0x3ec07c802d0052 0x23b60f081470296 0x250e25984870aad)) (q (w 0xdcc1b88251064d 0x251e2268382928b 0x155a4a4c0910389 0x13dc4a5c55b07de) (w 0x214a4a6c37d0702 0xe0a4a7c1c501e2 0x221c1124951889e 0x15641de8556910f))) (q (q (w 0x24410381c492a7 0x255e1db839e92ab 0x14b2457c8af0a8d 0x152a295c52b0702) (w 0x1d143b2452d8866 0x14c00e800892b3 0x190412b864492b7 0x1f7404187a292bb)) (q (w 0x25862b9856292bf 0x15624b1c7850d7d 0x18ea4b2c21d0892 0x1834414c6671052) (w 0x20b42a349678c3e 0x25a645d8790905b 0x25ae015830f0295 0x25b61e683cf0dfd)))) (q (q (q (w 0x25be1df83b50af5 0xd8a4b8c2870459 0x25d63378973868e 0x224e33a889306c5) (w 0x7b43f584530f45 0x11a43f4497783e2 0x25ee16c85f492f3 0xeee00c83bb0075)) (q (w 0x6ca4bec5910bf1 0xdc24bfc18306ba 0x258c3974981841a 0x60c27f897f0e5f) (w 0x13b4273838292c7 0xaa42bf85f89307 0x24b6272892c930b 0x152a4a3c447128d))) (q (q (w 0x10ac0da89879046 0x5bc0d94989810a 0x73c3d7498b86ba 0xe5c25b498d8f36) (w 0x264628484fe931f 0x1062485c90b054d 0x1f924c9c05b00a6 0x21ec2a3499583be)) (q (w 0x1bbc38a499789fa 0x266600083d10d16 0x1d0a4cdc1ff038d 0x7fc0df474392b2) (w 0x225c0db49598122 0x261c0d9499d894a 0x267e212854a930f 0x1e5e33387970e51))))))) (q (q (q (q (q (q (w 0x20b24d0c7910ccd 0x142441649a38a3e 0x1e0c3c28790934b 0x1e4632587838cce) (w 0x1942383c70706f5 0x209c2a249a790f2 0x1d14394478d8f1a 0x209e34a87988e53)) (q (w 0x25d24d4c8230365 0x7124bac7470df6 0x8c25949ab8396 0x7c20b49ad8962) (w 0xd0c19549af8832 0x26ce10d83709363 0x26d64d683a10961 0x26be20b89af0745))) (q (q (w 0x208e2a488230369 0x15524dbc4db1269 0x21ec2a449b989b6 0x15524dec4fd1377) (w 0x199a4dfc3f507e2 0x941cf48399072 0x15f24e0c5750aee 0x20c42be49c38736)) (q (w 0x164432048318aea 0x271e1e589ae938b 0x167a4d7c3d3135d 0x182c32749c9849e) (w 0x27360c184fe9397 0xdea4e7c89f0a89 0x14f433347058e0a 0x274e104894a93a3)))) (q (q (q (w 0x199a4eac81b0c6d 0x11844b6478d8f1a 0x152a4ecc46b13af 0x1d1439a48b99172) (w 0x209e41386668e6b 0xcaa4bac9750a8d 0x20ac2a44827904e 0x13f2415c50913a2)) (q (w 0x156a4b4c66712d2 0x18da4e8c559091a 0xe5c25849db8afe 0x23fe47f864e93bb) (w 0x6d24efc5910be5 0xe1420749e1810a 0x936126884e93c7 0x20723f1c35f0fc5))) (q (q (w 0x49c466481d8cf6 0x215610d8854909f 0x24e2466c53d12fd 0x14c44c849398146) (w 0x20fe33b883e92ff 0x14b2425c3551095 0xc343f2452d8cee 0x22be33d88ae9323)) (q (w 0x26924c4c5411311 0x14dc4c349a58a62 0x265e2988996930f 0x20aa4f2c66f1195) (w 0x754466482b8a6e 0x1a26344800093cf 0x2345c68b0001 0x1a0c00046818d02))))) (q (q (q (q (w 0x634280008d07 0x892342c6cb0449 0x1b4c11246cb8d9e 0xdee380837a844b) (w 0xeca367c7110765 0x1e6433343b38e1e 0x199e3ca86668da7 0xeca35bc7850d6d)) (q (w 0x1d8c34f43b38eee 0x1ac63a286b08d3f 0x1b3a35cc7450d71 0x1bf435146cf8e8a) (w 0x1ace37e86b28d47 0x1d2235dc6fd0d75 0x1df438446fd8efa 0x1b5e3be86d68e03))) (q (q (w 0x1a0234cc77f0d31 0x1dfc36646818efe 0xdee3bf837a8d9b 0x1b2a341c76f0d05) (w 0x1d6c00046cb8ede 0x1a2639c86888003 0x1b22382c7390e09 0x1bbc36e46c98dde)) (q (w 0x1a2e377868a8dbb 0x258a377c66f1095 0x7744c447098a7a 0x1c4633689a48e1f) (w 0x1c1239cc66d1055 0x105a25ec4c5097a 0x6c42084745870a 0x1c9c38e85010952)))) (q (q (q (w 0x26843c986671176 0x104645d87188363 0x17da3a4c1791361 0xc341b3475b87ea) (w 0x160c2c288868ec7 0x161634b86f08b07 0x1dbe16a82d90459 0x1dde08e811b0d15)) (q (w 0x5e4328887d09fd 0x69a3bec3430a2a 0x1dfe0c481c5009e 0x21b23c2c34f06e5) (w 0xd8a3cac33b0d22 0xd923ccc33b061a 0x3cc239482b934e 0x3b417d810a88e7))) (q (q (w 0x3b60e181a70356 0x149422482130ab1 0x90e121868c9097 0x1d7e2f5875f0c99) (w 0x258e1b388150c79 0x17dc2f982a90afe 0x2696002818a9313 0x17e42dc82a91055)) (q (w 0x6ca415c5910be6 0x25b24d8c83d0d8a 0x1bec1b149e988de 0x27b643e84fc93d7) (w 0x193a4f7c8bd0949 0xc7411649f18f02 0x1cbc27e49f3862e 0x5e44f6864e93eb)))))) (q (q (q (q (q (w 0x180427e49ed8686 0x193a4fbc64f0e92 0x43c25a49f98c02 0x25c048800893f7) (w 0x1a3e347863a93fb 0xe2c4ffc38712d9 0x157c30586049403 0x16fc38287569407)) (q (w 0x1812503c275140b 0x2826251856b8ad6 0x2f2505c097038d 0xc040a083750552) (w 0x2836101885c8283 0x8b24f6c51513d9 0xb5c13f8a0f869a 0x16f42dd88869423))) (q (q (w 0xdd415485ec9427 0x1dc431e83010c6a 0x28563b886370eba 0x193450bc33306e1) (w 0x18dc31d85d50602 0x224a2eac7710f02 0x1d2250cc30d0676 0x145430185fd11fe)) (q (w 0x286e17a822c8bfb 0x2876345870d0719 0x27da50fc45f0965 0x17b24fbc51502f2) (w 0x13f2348c3670d22 0x1cc2510c1710a2a 0x1acc4764a238eda 0x289e00f84b6944b)))) (q (q (q (w 0x204c31b857f0be5 0x14343824a298e62 0xe1c2b084fb0e96 0x1a5c2518605080e) (w 0x18dc3b887230ed2 0x17cc493857f0aca 0x187c1ec85c11452 0x1512514c4690c1a)) (q (w 0x21bc25184fb07fa 0x268441e87271176 0x100c2a243fd8f26 0x22ec393873d0946) (w 0x227c25144038e62 0x13ec1ff84070a8a 0x1e321fec3fd0806 0x1632201c5c90852))) (q (q (w 0x11a41fe458d848a 0x227e09584b28f1b 0x22515c61f1079 0x3cc23a4a2d830e) (w 0x16fa517c4b50962 0x28c6325864f04ea 0x1a2a519c7550b7d 0x15fc4884a358116)) (q (w 0xdca51bc6370c96 0x4ac25a4a3985ba 0x28f616e85f89477 0x163631b858d0c75) (w 0x158251fc0f30011 0x1a343a84a418e96 0x193c42c85468ea3 0xd8c37c85469487))))) (q (q (q (q (w 0x1c143ab8a308df3 0x291612482388eaf 0x6ca523c39d0969 0x1bc41b34a4990ee) (w 0x4b409380089497 0x29364a38558824f 0x8e2527c33b101d 0xe242514a51804a)) (q (w 0x5a4462816a94a7 0x134c2ab48c586e2 0xed45174a55949a 0xe545174a5786fe) (w 0x43c50f439586fe 0x22844098a3694b3 0x27d64fa81b2946f 0xdd252dc01b147d))) (q (q (w 0x297e18f8a5d85ba 0x193c180860b0c85 0x1cf437d88a106c6 0x20ac20f85490e8e) (w 0x1b2c36c825e9057 0x29860988a468db3 0x20aa531c1310969 0x1a4c41e482b8b22)) (q (w 0x152442c86508d27 0x15d2532c51f0686 0x12ca528c57714a2 0x1e44f147758eea) (w 0xe0a4f1c1c9096a 0xe0a533c4df09aa 0xdd2278c4f109d2 0x124c4984a69863e)))) (q (q (q (w 0x29b62c889c514d7 0x201e24683ef100d 0x29be1bf859b1261 0x191a538c5c10be5) (w 0xcec1b14a73863e 0x29de19d886c94eb 0x29e61bf83bf1261 0x29ee3c9876d0c09)) (q (w 0x26e253ec2fd0c39 0x17b253fc3e907d6 0x8a430e47958f2a 0x119c4f44a818b3e) (w 0x2a0e43d84fe93d3 0x294e312846914a5 0x294a542c94714e1 0x1e5e31385cd0f2e))) (q (q (w 0x20aa471c8e30c9d 0xd3c5074a538676 0x192c20f8910941f 0x142439d87810a8a) (w 0x1d161e587449223 0x7124fbc34313ed 0x13ea543c09f03f2 0x1c8c39684a30e8a)) (q (w 0x2a262e083828e8b 0xe32545c09f0389 0x1a2c4cc870d06f2 0x13f4009804b01ca) (w 0x12e25284a309f6 0x9fc1bcc2fd0459 0x186c322470d84aa 0xb0436686e0951b)))))))) (q (q (q (q (q (q (q (w 0xe6441984b48583 0x20ce04a841c8dc3 0x1c4e455871307a1 0x17aa440c8810389) (w 0x4c1c64a8f8e86 0x12a1c6c4a50946 0x276c488404b88d2 0x1cf451b873e9223)) (q (w 0x28ba51bc54713b7 0x1062548c37f0722 0x1dc44884a9380aa 0x1c8c3b48a089223) (w 0x11a430f860d1222 0x18f42ee83669413 0x2a5642c864e8bbb 0x151a54bc60d0c9d))) (q (q (w 0xdec385481b9036 0x14a61bf852886f7 0x10623a2c4690e89 0x8441b84a998796) (w 0x24861f589209537 0x13fa54ec57f0af5 0x106254fc83d0e6a 0xf4c4084aa187aa)) (q (w 0x22241f685f29023 0x105a1f6c4370b22 0x10dc47d4aa387a6 0x249621e892491f7) (w 0x17e24d7c37d135d 0xe042794aa584a2 0x16c0e244f386fa 0x7ec1b94aa7883a)))) (q (q (q (w 0x24be1f5892e9553 0x1cec391872d0095 0x152a555c6270a8e 0x17a62f48aad8e86) (w 0x11d2528c59114a1 0x3cc4ee4aaf890a 0x20c2558c397096a 0x8b2559c5750786)) (q (w 0xc843234ab585f2 0x179c1b343218b32 0x204c378854b0c7a 0x20f43c9869710de) (w 0x1d0e3a185ec956f 0x129255cc4330a5a 0x206451d4abb88d2 0x11a42514a3b872e))) (q (q (w 0x2afe2c085ec957b 0x2b06306861f1125 0x189c08b84691339 0x2b0e2498382933b) (w 0x17ca562c6950659 0x24b2563c38307ea 0xc743234ac9886a 0xdc42498a7c9597)) (q (w 0x123c30e4acd8c8a 0x14b2568c643159f 0x8b2547c433151e 0x290a569c2d705a6) (w 0x1d7a56ac51f03d2 0x23f23afc6630cb2 0x183434748fd9326 0x71a4c9c65f0cb2))))) (q (q (q (q (w 0x185c5094ad7813e 0xc3c31e4ad98c32 0x2b6e32f86590b12 0x28fa56ec17909f9) (w 0x7143e74adf8042 0x1f02570c1cb03a2 0x17443f34ae38a3e 0x2443180a515cb)) (q (w 0xf8c24182ee95cf 0x6540c9824104e2 0xbbe0298a2c84e3 0x22ba1f1c51f12e9) (w 0x219a241c3470a3e 0x1fc24bac5c90b96 0x4ac3d94ae9861a 0x14244388a7695d7))) (q (q (w 0x22742688aea90e3 0x1f9a575c5430fe2 0xd0c3284aed8836 0x12d4242883695df) (w 0x284a578c92b0732 0x29da579c5870b12 0xd141b149a7934e 0xbc43274af5860a)) (q (w 0x29da178c34506c6 0x214619d834590a2 0x2bde29285230705 0xc0c1b14af98aaa) (w 0xab41124afb866a 0x25d45764afd8556 0x14341bd4aff8b92 0x196c025838d0a22)))) (q (q (q (w 0x11a439687230cc2 0x2c062d285f286f7 0x15d2581c42b0f45 0x17343f683b71602) (w 0xf0c1de85c90fde 0x7414e8a449603 0x16c420b87e6948b 0x2c041de87ed0aea)) (q (w 0x17ca582c3b70786 0xedc1e184170b56 0x1fbc58087e7077a 0x28da580cb050b8e) (w 0x196c32a860d0a12 0x142c4cb4a378cc2 0xdd41438868960b 0xb741b9834d0bee))) (q (q (w 0x1ecc3d187e50f82 0x7640ee81df03a6 0x29c453348698396 0x1e343f687e90b22) (w 0x198c32a84b90b9a 0xdea538c6610cb6 0x14243318a090f1a 0x195432d860d1222)) (q (w 0x28f43f2437b8cc2 0x1ecc0f781f10f46 0xeb41bd87e91032 0x1e1c40986370afe) (w 0x28dc4ed864b0a8a 0x196c32a84b90a12 0x1f9a1bdc60d0cc2 0x1d1455e84fb080e)))))) (q (q (q (q (q (w 0x192c3c087230e5a 0x11a4330865b0caa 0x1e40428aec9223 0x7f43d187cf133a) (w 0x244428a87c10426 0x15643d987e90396 0xdec3f589831252 0x17041c1848d0c1a)) (q (w 0x198433184b90b72 0x1d8c3f249119602 0x137410a81cb0f66 0x14543f587c10ab2) (w 0x198c32a85030a12 0xbc07f81488ec7 0x1b2c08789f7061e 0x119c17584b70eae))) (q (q (w 0x1814303845f08de 0x1d5437e86a50ac2 0xf643d98a310ea6 0x198c25c892909ba) (w 0x192c13a86610cb6 0xbe32a860d0c9e 0x28ec07fc3d31111 0x7bc21587b30fce)) (q (w 0xb7443487a30f9e 0x1fac3f28a370a8a 0x1d8c327802f0676 0x1cb43b488a110de) (w 0x1de437d86b30d2a 0x18dc3bd87710ee6 0x249c2bf82a90aca 0x244430685f30bee)))) (q (q (q (w 0x196c32a84b90c56 0xbe2e98b010cc2 0x14245388aa30fcd 0x1fc453384db0fd6) (w 0x173c433402f805e 0x164443487ed0f9e 0x16ac39d85f30a8e 0x1f9c20b841b0e8a)) (q (w 0x198c32a85090f1a 0x1f9a0a4c6610cb6 0x1fb44d782eb8b9a 0x13944968a850b22) (w 0x1fa425c81490fd6 0x101c2804149805e 0x1a2420d81850fce 0x39c2be874b148a))) (q (q (w 0x1824009855f0ac2 0x1da455e84a50c0a 0x18dc3b887230e5a 0x17dc493857f0aca) (w 0x1fc4488860d0be6 0xbc3f484690292 0x198432d86550972 0x1424555402f9602)) (q (w 0x13943f487eb03ba 0xe0c41887a309aa 0xf4c2d880a10f9e 0x1f9c20b841b15fe) (w 0x172c2e487ed0fba 0x12e401787ef0b8e 0xbe58086610caa 0x1f920a4c0990549))))) (q (q (q (q (w 0x7dc0fd84f914a6 0x70c0e589f70f82 0x5b42e487ef1602 0x12ac2e687ed09fa) (w 0x195422f83fd0fd2 0x1fac284865b0cc6 0x1c3a1fec6610972 0x101e33186550306)) (q (w 0x2b9c004826300bd 0x12dc098812f1106 0x1e344fb87e90f82 0x1a5439688a107fa) (w 0x15143a3873b0e7a 0x196c33186550a12 0x1f3c1f9841f0cc2 0x1fac1f48381080e))) (q (q (w 0x1fbc22587a3088e 0x1f7425c802f0b92 0x152c3f543fd8ba2 0x21bc0e58553080f) (w 0x18ec17a877906e6 0x195425c8301064e 0x1fc420f86610cb6 0x142454a854a8b57)) (q (w 0x72c2a983330fd6 0x18342d5837506de 0x198432a84b90fe2 0x16942fa45ab883e) (w 0x14243c646098aea 0x260c40c87eb0fd2 0x196c33186550972 0xb3c2d546a58cc2)))) (q (q (q (w 0x17443ee85c90fde 0x1f944bb8a188b57 0x12e43f8860d0b56 0x17243f7865b0cc6) (w 0xb4422a45ab8f66 0x16ac2c884e50c12 0xfec01788c10d4a 0x17243f785cd0fda)) (q (w 0xff41c185d10fba 0xb4415143fd9602 0x1f940f988708e1f 0x198432a82a9059e) (w 0x16d41514745883e 0x2bc49d87450eab 0x11143d184410fd6 0x1d161fe87e7005e))) (q (q (w 0x4bc0048ae71205 0x12c3f484b70262 0x151439d87230e5a 0x1d143ee85cf0a12) (w 0x198432d86550972 0x121422087eb083e 0x2c0401784370706 0x21c2025c3fd0fce)) (q (w 0x13a43f287b303e2 0xa8c41882a9059a 0x150c22e85b50b62 0x107c58086610caa) (w 0x10742e387ed005e 0x20dc1c085cb0fba 0x1f9c02587ef12ea 0x27bc28044e987fa))))))) (q (q (q (q (q (q (w 0x71c234816d021e 0x24a42a987e9038a 0xe041e584e90fd6 0x1fbc4ba8837083a) (w 0x198432d84b90096 0x12e1fe87e7005e 0x1294395883b13cd 0x1fa43d9811708d2)) (q (w 0x22343d184d309ce 0x198432d84b90886 0x1f3c1fe87e7005e 0x2a0c2a244e98096) (w 0x198432a85090306 0x1d1620f84b90796 0x152c3a3883b1081 0x195422287a303ba))) (q (q (w 0x1f9c20f86610cc6 0x172c05087dc8eaf 0x1e43ab87ef08ba 0x2c0425c8745083a) (w 0x1f3c1fe87e7005e 0xe0427487eb0096 0x210403c88368e8b 0x77429687471076)) (q (w 0x10dc21c87ef0f46 0x198433184b90706 0xff43f3802f1602 0x1fac3a2804b0f9e) (w 0x172c3ee402f89d2 0xff616382a28097 0x1072274c8e7096d 0x15cc1534745814e)))) (q (q (q (w 0x241c46b4573805e 0x1fb413185730b6e 0x15ce05387ef0b8e 0x152c39d87231579) (w 0xa8c16787e503e6 0x1fa4131841f070a 0x196c32a84b9072e 0x1fac053802f0cc2)) (q (w 0x1d5e22287a30882 0x1d8e485823b054d 0x15cc3ab877384c6 0xf5405380030832) (w 0x140c2ac87ea8ae7 0x210427e81cb03ba 0x1cac392883b1176 0x1e8c0c18abd08d2))) (q (q (w 0x1e405280950f9e 0x196c33184b91542 0xe5c3f483850cc2 0x15cc3ee85cf0fda) (w 0x273c55e4757805e 0x107c22087eb0a12 0x1fbc1cb87e90eae 0x1f742e785cb0fda)) (q (w 0x196c32a84b90ae6 0x15ce01783850cc2 0x19543abc5090a89 0x264431d478d8cc2) (w 0x1fc43d9860d0baa 0x154c56484e70fde 0x107c3c687eb0882 0x1cec32d86550972))))) (q (q (q (q (w 0x1e643f245d58ee2 0x8540e587f10f66 0x19542ac84e509ce 0x1e8a3ccc48d0cc6) (w 0x1c4c3e78431150e 0x5b40c1818507b6 0x14243c684fd09f6 0x11e42ea87990fd6)) (q (w 0x1cec37d846907f6 0x1a544fb87c10e46 0x22ec45086630e56 0xe1425c8abd0e4a) (w 0x1954330865b005e 0x60c45687ce830b 0x2aac27e81cb02da 0x19542a1850909ea))) (q (q (w 0x1c9445d84691602 0xe1425c87e9157a 0x1756330865b005e 0x72c0fe88410f9d) (w 0x198c20c80790ab2 0x1fac292888d0cc2 0x6141c183d30baa 0x22ec45089f70f82)) (q (w 0x1cac392883b0d2a 0xe6c3f48009157a 0x195425c87ed072e 0x2c04330865b0cc6) (w 0x15cc1fd802f070a 0x170426d89268737 0x1fa22b9c441135e 0x15cc1c18929030a)))) (q (q (q (w 0x171c3f785651602 0x16e41bd45738736 0xdee3f88b01124e 0xcec2bf88eb0fc9) (w 0x2284409864f0c6e 0x1d8c39e873f0b5a 0xdec20f84150f1a 0x299c1cc87f10c1a)) (q (w 0x12e41c181850fd2 0xbc580865b0caa 0x1f742e387ef0aca 0x1fac284839b0b9e) (w 0xa6c2fb41858ae6 0x10dc2e084190b6e 0x1fbc3ee818507a6 0x15942e385cf0ac6))) (q (q (w 0x11a445f41858736 0x8d4116437b957a 0x15ce28a87c08737 0xa9a2eac0471331) (w 0xafc3d14725804a 0x1394542892c90d3 0x1d1c37d8a76917f 0x1f94475c1f30a96)) (q (w 0x112c15482cf0f46 0x17044ef85f5083e 0x1f7433086550972 0x164445f87eb0ba2) (w 0x17243f785cd0fda 0xa92481c1850fce 0x242e22a890785a2 0x242c4ef85a9054d)))))) (q (q (q (q (q (w 0xe7c4e0801f004a 0x164445f890314ce 0x17343f6802f1602 0x17443ee85c90fde) (w 0x23aa2d4c1850fce 0xb443f287a30856 0x17e4475c2a9059e 0x1fbc33086550972)) (q (w 0x1f9c2e887dd0b92 0x8d42bb4903830a 0x17d42d286a50b56 0x17443ee85cd0fda) (w 0x1f9c2e487ef0b52 0x240c22a82d1030a 0x1f742e487ef1602 0x150c0c287e70ba2))) (q (q (w 0x255c40c85aa8aef 0x1f7401782a50132 0x6143f385a90ba2 0x2c04475854308aa) (w 0x195433085d10fba 0x165401785710972 0x1fbc2e687ed0aee 0x2660c287e70b92)) (q (w 0xa842d2c5ad0bed 0x15dc47585710132 0xbc33086550972 0x17243f785cd0fda) (w 0x6143f385d10fba 0x1fbc2e085f68133 0x195447585778b92 0x1fbc2e887dd0cc2)))) (q (q (q (w 0x18344ea46a58b92 0x196c2fa857f0f1a 0x1a94475841f0fe2 0x1f742d480990b82) (w 0x1f9c2e487ef0ba2 0x12e432a8661030a 0x26440f68ac08133 0x1e8c26e833b0f66)) (q (w 0xb3c16887e90fca 0x12e422385771452 0x2c0433086630caa 0x16a43f885d10fba) (w 0x17243f780990fd6 0x1e622bbc1850fce 0x1bec3e082cb0b56 0x9439589ed054a))) (q (q (w 0xe7c55e8469003e 0xe0c49489830fd2 0x195425c860d0aee 0xe1458086610cb6) (w 0x1fc42e887dd005e 0x1fbc04c87eb0b52 0xbe0c287e70b92 0x11ca04cc0af0835)) (q (w 0x17d43f74185890a 0x140445e84a288e7 0x152c1d9873e8aef 0xdd21d9c02d03de) (w 0x16ae16b85a98636 0x1a961a6831506e1 0xdc2395c2d30f09 0x94c1dd4785869a))))) (q (q (q (q (w 0x258a1ddc0d901b6 0x8ea3c6c2b10b02 0x2b8c2a44799849e 0xdd2475c1cb03f6) (w 0x10ac3f54903840a 0x274581490b8f46 0x2aea488c7dd10ce 0x10b43d149758c4e)) (q (w 0x297c3f249778fde 0x7a40f587b30f46 0x97a4c8c1cb03ca 0x16fc19787530dae) (w 0xf9c020835b0c02 0x27dc328864f04ee 0x1cb4450819509fe 0x1cec39e86bb0d2a))) (q (q (w 0x5e44cb85470e8e 0x2092197c5310686 0x18341ba864f0602 0x1f943f882dd0c3e) (w 0x7a40f589910f46 0xd0c3f7832f0396 0xf9e0298008865f 0x106236bc1e90f79)) (q (w 0x26c20d48258162 0x8bc14c409b8732 0x273e53586409323 0x27564988a811269) (w 0xf9a4edc43d082d 0x213422a49e78036 0x2abc25a484d8bf2 0x106c41a84b493df)))) (q (q (q (w 0xe64495893b106b 0x12cc1db83a09257 0x9ac47743b7896e 0x2bc098892a9413) (w 0x88e16782229257 0x71a514c0a5154d 0x79c4364a318262 0x4bc0e14a378672)) (q (w 0x15f61cb857c9477 0x8c6119823111dd 0xe5c48e8835131d 0x20d61cb857a8467) (w 0x257417a836b0645 0xcec1b2436b8c8a 0x107c54c498f855e 0x1834268868e94bf))) (q (q (w 0x29ae291888c8d1f 0x70a538c5570ab6 0x2ac46d4a8181de 0x2a0e490855891b7) (w 0x1562543c8d11511 0x2a2644a85571592 0x23ba1d1c3b90745 0x17ca1dcc06100c6)) (q (w 0x2343cf4a958b36 0x20c3d34a99810e 0x17b254cca990fa6 0x10a42f44aa7885a) (w 0x211c3e745e98cee 0x5bc3e248478fca 0x17242f44abb8fa6 0x2b2628f85468bd3))))))))) (q (q (q (q (q (q (q (q (w 0x13fa571c22b04c9 0x199432c850b1376 0x2b9e34486da9377 0x70c0e2812910c5) (w 0x2a40e34aed851a 0xd6c3ee4aff8252 0x10b42fb87ee9603 0x10442064b03883e)) (q (w 0x2c1e332866309fe 0x18344f684b712f1 0x2c1c1e585b712c2 0xa1c33286591606) (w 0x5e413d82a300f2 0x70c07a82a10a2a 0x218c43387a3024a 0xd3c18f87f10f82))) (q (q (w 0x2bfc151809d051a 0x25e61b98b0104f6 0x256e151895b0541 0x1c0a581c469132d) (w 0xd743e7820112f2 0x1c0c16187dc92f3 0x1f3a4bcc97906b6 0xd643e74b0986ba)) (q (w 0x121c23a4b0b8fca 0x25e64bc87e4961b 0x18ea37bc0a30ded 0x7fc505481b9036) (w 0x2c4613082a6961f 0x265a4bcc35512f1 0x92c14f4b1388be 0x10cc400429f84a2)))) (q (q (q (w 0x80c0e34b158856 0x2c6632c8b04962f 0xee258dc9470bf1 0x10ac45c4b1d8056) (w 0x22e633286630cb2 0xa8258fc3550fc9 0xe1445c4b2184c2 0x2c8e25984b70972)) (q (w 0x117c0bc850b1379 0x1f043f589111646 0x19640e581fb0412 0x1e40978b1f0cca) (w 0x2c8c3f549bd90ce 0x1f0425981e109b6 0x26f40e182ef01ea 0x1e404e88670f46))) (q (q (w 0xa34002812f0546 0x2c8c37b82a29647 0xb0c4bc87b31647 0x2c7c18b831d045a) (w 0xc5c18e822d04c2 0x2b62580cb01163e 0x17b431d8adb0b0e 0x1ac446987790bd6)) (q (w 0x24a41ec88ed0d5e 0x198c32f86590972 0x1fbc154810f0fe2 0x1de61bf852e8d63) (w 0x155c4a5855b08ae 0x1f9c21687c10d62 0x1d1a358c7a30fde 0x26ec41f83cd144a))))) (q (q (q (q (w 0x10b435887eb09a2 0x199411d891d0fce 0x7843f7810f0fe2 0xb3415387c10f46) (w 0x16c14f82a3059e 0x220c004803d00b2 0x714097813102da 0x1ecc58f8301038e)) (q (w 0xd6c3ee8b0112f2 0x2b6c01483b8807b 0x1a8c40980bb017a 0x12e420787210e36) (w 0x10b427484b3070a 0xdcc15482cf0fde 0x199433182e705ea 0x1e458087f1163e))) (q (q (w 0x3d407088670146 0x70c17787c103c2 0x1ecc0548863025e 0xf404e87a312f2) (w 0xdca14fc35b0fba 0xa7c19382c906a6 0x218c09781c305de 0x237458f803d0152)) (q (w 0xd6c3ee8b0112f2 0x16e45798472807b 0x19641a186190ca2 0x18f431d847f0afe) (w 0x1cf439f88a11026 0x5e42858b190a8e 0x1f041b6865f0cb2 0x8243f584d103f6)))) (q (q (q (w 0x1fc401e81cb163e 0xc044bc87b31602 0x92c11d403d8cca 0xa7e15182a10152) (w 0xa92177c1871475 0x11c41c143cd8496 0x155c4a5852e88e3 0x9e6128827888e7)) (q (w 0x17b230cc6430fe1 0x1c5c3b2840f0752 0xb405e869d0d42 0x10b433286630cb2) (w 0x6a41fb80768c7b 0xdf43bc46a1834a 0x1c8628488d48d63 0xdd23bcc6b112a5))) (q (q (w 0x2bcc3a148d5863a 0x2b54547883f0c2e 0xa923a1c1e10866 0x11244a848ed846e) (w 0x6c01082a492a3 0x28962b185b69377 0x190c32283c31391 0x28ee2e585ec9393)) (q (w 0x116622c837d08b5 0x152222dc38108a9 0x16442fa4b018852 0x2c9e4a38554964b) (w 0xe82228c4510705 0x2ca623a8a2f000a 0x18fc12b83c30b45 0x168e104855a8787)))))) (q (q (q (q (q (w 0x18fe1ad8179153d 0x1eca54fc97902c9 0x2b72263c7f1098e 0x103c38c88bb08d2) (w 0x5e4583896d0716 0x8b238cc6650cc6 0xc7418b8a0f1132 0x148c1c183bf0c8e)) (q (w 0x274c2ad85570d62 0x2bc04e8456960f 0x9ec14f89090b22 0xc5c11682c306e6) (w 0x124c4ae86410c8a 0x156c2ab8b070706 0x1c341ba495d93a6 0xf4322864706e2))) (q (q (w 0x25743f584c30fd2 0x23aa386cb090972 0x10cc2f6876510de 0x1fac15482cf0fde) (w 0x23ae10287a30412 0xf432282fd06a5 0x2c8a583cb090fd2 0x23ac1b78b0704f6)) (q (w 0x1fa401e86470afe 0x7ec10487eb0986 0x198c32c84b90e1a 0x1f741aa87e50cca) (w 0x22d2386cb0906b6 0x27740e28763025e 0x121c49580af1232 0x283c358838308ae)))) (q (q (q (w 0xdd416482cf059a 0x8242ad855706e2 0x1fa43f5803d13a6 0x1c343f884c709a2) (w 0x1f943ee87b31612 0x1c361ad83550972 0x252c2ab83bf1585 0x17c415148eb8ab6)) (q (w 0x115a1dfc3bf0b3e 0x2baa2cfc37f0702 0xbec17e8a9f0c8a 0xdc425c87eb045a) (w 0x8041ba82c30592 0xd6c3ee8b1f12f2 0xf0401c494b8e1a 0x231416482cd153f))) (q (q (w 0x2c7c2ad855706ea 0x2c1e101897915fe 0xd6c25c894b0fba 0x1c361ae87cf0e1a) (w 0x21d24a5caf30bd5 0x2a1a591c37d1306 0x123e3238643091e 0x93e12a824f0549)) (q (w 0x1f9a38ac6dd0e29 0x1fa2543c7ef0852 0x134c4464b2b89b6 0x24a42ad4b2d8ab2) (w 0x172c4a58a3a965f 0x2cc604687e69297 0x21fe19c81eb10fd 0x229c03b834d0359))))) (q (q (q (q (w 0xd6c3ee82a51622 0x12ac0c24b11963e 0x2c3607a8b0c830b 0x16aa352c20d0d49) (w 0x19bc53b45ab842e 0x273629e89cc94ef 0x2a5a21ec43d1529 0x14e44ba4a958cd2)) (q (w 0x2a5e0948b0e92eb 0xff237bc6f71611 0x14f451043fd84c2 0x27862a089e09443) (w 0x210252bc3bd14ad 0x189c55e48418a7a 0x2bd63348af4957b 0x17a257dc35515f5))) (q (q (w 0x19dc58045e98a6a 0x2a9e2e48aa69603 0x21423cbc53b0f2d 0xd5c4c7485186aa) (w 0x120e0f58482931f 0x259a40fc671103d 0x19dc20149678cd2 0x17f632985fc8807)) (q (w 0x1e52471c66f11c5 0x14c443847958cd6 0x15de29c857690e3 0xbc2547c677151d) (w 0x19b456a42f18cde 0x267629e899c95ab 0x293a1d9c4310765 0x187c3474a4f86aa)))) (q (q (q (w 0x1e361ab878c8d1f 0x6c20a0c13d0281 0x19c450a41b18a82 0x262633a89888a83) (w 0x2aaa50ac35514a5 0xc05a4a538a62 0xd7442040b38166 0x210629c8abc816b)) (q (w 0x2c02548c4df1521 0x19bc4284aab8a6a 0x263e337898e90a3 0x17f2201c5350805) (w 0x19b453245fd8686 0x21c633d887094cb 0xeca1bdc53906f5 0x19bc52743b3899e))) (q (q (w 0x1a3e334868e949f 0x28523c6c6790f19 0x19ec4154a158cf6 0x10ac043840e9057) (w 0x23a299c5330712 0x289a047c6830d36 0xd1c47146838036 0x72c10484068d37)) (q (w 0x101e38686650cb2 0x103c38d87271081 0x18ea38dc6650cc6 0xb3c1ba83010c1a) (w 0x2c7c386865f0cb2 0x284a513c35b0fba 0x2af63e08a950a42 0xaa414e8a9d0bd9))))))) (q (q (q (q (q (q (w 0x1c62580c6630cb2 0x11a428a89ed0c26 0xdcc46a8a0f0f82 0x1d7433286591602) (w 0x1fb41c3838501c2 0x1e437b871b0712 0x1c3458f873b080e 0x2c241ad87dd10ce)) (q (w 0xb3c2c886088e33 0xe243f687190fde 0x2c7c386871b070a 0xd6c3ee886700f2) (w 0x136c4ae46099612 0x1f7430487198fd2 0x2c2439d840706b6 0x145454a4609963e))) (q (q (w 0xccc44187c112bb 0xf409783710386 0x237417a839a961f 0xdd41b9857b12f2) (w 0x1fbc2a08b010afe 0xe141c487ed144e 0x1fc458787e90e36 0x1c34331865f0c12)) (q (w 0x101c3c087710eba 0x219c03c8b1f0e76 0x1f7458480a90dee 0xb24507439b86b6) (w 0x1f044bc837506e2 0x152c0f781e90f66 0x101c38686650cb2 0x1f7404e87a3163e)))) (q (q (q (w 0x1faa2a0cb0906b6 0xe6e39d85410736 0xb9c199834d1579 0x25e401081348c13) (w 0xdd401e8375054a 0x71407882cf0e37 0x3c438d4a2790a6 0x2c2458f8853038a)) (q (w 0x161c2c486088e37 0xdc417e86430fe2 0x8c2bd46098afe 0x1fb401e8135046e) (w 0x25e418b87f10b02 0x17ac116857f0c12 0xaa416182c90bda 0x3c451387ef0e36))) (q (q (w 0x198c32c8853038a 0x1e043ae835b0fba 0x2c7c584873b080e 0x1d5c3f5439b8736) (w 0x199432c873b0736 0x162c368439b8e1a 0x11fc07e86a70d0e 0x5e458c819301c6)) (q (w 0xb9c16787ef0e1a 0x7a416182c9045a 0x1f7458f82cd0f46 0x1aec46985ed06b6) (w 0x16ec2a587470e82 0x7a4532851f0b7a 0xccc50787c115aa 0x196409b897906e2))))) (q (q (q (q (w 0xaa438686650cc6 0xb3c3f782cd0f46 0x2c7c1ad87dd0592 0x3f63a1861881c7) (w 0xda450782fd0f82 0x8b417386590666 0xaa43d982c30592 0x1e8c33186650e1a)) (q (w 0x1f7416787ef059a 0x18ea1b4cb1f06b6 0x1fc42c3858915b2 0xda41b88301062e) (w 0x234c40985ed0afe 0x20fc54787410e7e 0x8b407187b303de 0xb0c16487a30fde))) (q (q (w 0x196415482cd059e 0x1c3433286630cbe 0xda61ad87dd163e 0xf3423fc9090459) (w 0xda41ba837305ea 0xda61ad87dd163e 0xe1412b824b0af5 0xf43f483890fda)) (q (w 0x198c332840f1612 0x2c621e6c39b0e2e 0x283c3e0817908d2 0x1ecc3f481ef079a) (w 0xdd41b98979007a 0x2743d18b1f0e1a 0xd6c43380790fba 0xf363f583691612)))) (q (q (q (w 0x91c020827711dd 0x7bc05e80bb0052 0x1ecc2f585ed05ce 0xb2407187ef045a) (w 0xf3415482cf0586 0x1d1c3a086a311a6 0x150420680e10f46 0x1e443386f7013a)) (q (w 0x198c32c87eb06d2 0x1f745848b1f0cca 0x38e1cd871706b6 0x2f4014802b11dd) (w 0x2c043b385bd0d46 0xaa414d83cf144a 0xb3c3f782cd0f46 0xb0c164822d05ce))) (q (q (w 0xe1458f835b0fba 0x199420683cb081e 0x16e41cd87170cc6 0x40c0c386a0848f) (w 0x2c72081c007069a 0x1a8c05e80bb0052 0x196412385eb0ece 0xb3c3f782a90cc6)) (q (w 0x38c4a780e105ce 0x8b408187c103c2 0x1e8c58482c30592 0xd6c3ee8b1f059a) (w 0x2c2458f894f00f2 0xf6422b410381c6 0x3ec4a985591156 0x6540c7802d0a06)))))) (q (q (q (q (q (w 0x78435186bb017e 0x1d9c2de85ea848f 0x1a141dc833f048e 0x1e8c15486630cb2) (w 0xb9c16787ef059a 0x2c7c16182c9045a 0x1bdc0e2816d07f6 0x38c1ad87dd0206)) (q (w 0xbf432142479612 0x1fc419fc31706e2 0x1dec2f68adb0afe 0x1c3433186590ece) (w 0x8b416787ef0552 0xd6c3ee82c30592 0xe1c38c4369963e 0x2a9c45587650d9e))) (q (q (w 0x19412287f101f6 0x2fc0a5896b028a 0xac1b486a30d66 0x1c3432c867d048e) (w 0x43c16787ef0552 0x2c2408186f710a6 0x78403e808101c6 0x1f7458f82cd0f46)) (q (w 0x1acc0a2414b86b6 0x1e8c386802b06d2 0xd6c3ee8b1f059a 0xc0450b818e848f) (w 0x1aec0a281470172 0xc4a1b4c1e10d66 0x1484372864f15b2 0xccc2de8a130d9a)))) (q (q (q (w 0xd5432c830106e2 0x8b417382cf0fde 0xd6c3ee82c30592 0xd0c0c74313963e) (w 0xc4c0a386ad0d6e 0x1e2c0f0802d0172 0x1f7416687a306d2 0xb63868b1f06b6)) (q (w 0x12942c384650e09 0xf418b87e90fe2 0x2c2438686650cbe 0xb2411682cf0fde) (w 0x2c7c1ad87dd0586 0xccc28a81928627 0x18c112831306e2 0x1a7c35b80bf00ca))) (q (q (w 0xb40a286af0d5a 0xda43b385eb0bda 0x7840a580f9048e 0x1c8c38686630cb2) (w 0xb343d182a90736 0x8b417382cf0fde 0x214c08782c30592 0x1bdc0e2816d163e)) (q (w 0x38c1ad87dd0206 0x25d43f4402d9612 0x71438688830262 0x2c2458f8853021e) (w 0x52e33f818a80c7 0x214c0e28371007a 0x1bdc0318b09163e 0x284a123c35b0fba))))) (q (q (q (q (w 0xc3e4c9875f061e 0xc3a189c4970295 0x145456e860d08ce 0xb9c396870d0fe2) (w 0xb343d181e10c7a 0xccc16787ef0552 0x18c3e0802d048e 0x1ecc08186650dee)) (q (w 0x8b41cd872301c6 0xd6c3ee82c30592 0xc4c38c402d963e 0x214c0e28063005a) (w 0x1f7458f81030dee 0x38c1cd872306b6 0x52a016c7b31612 0x1c641b88497069a))) (q (q (w 0xb0c164822d062e 0x714429835b0fba 0x18e58f8b09129e 0x62c08485231621) (w 0xe14010841b111a 0x129c09a867f129a 0x1c34332865f092e 0xb0c164822d059a)) (q (w 0x253c0e2835b0fba 0x2c2458f8853021e 0xe5c3b1402180c6 0x4c40048a2900b2) (w 0x7144a780210fd2 0xb43f3886710a6 0x1c8c1ad87dd163e 0x8658480e30736)))) (q (q (q (w 0x14543f38a0109fd 0x5b4514846108d6 0x12942538aed070a 0x584087890d024a) (w 0xd3417d87e90f82 0xdc426e84ed0072 0x844bc8b0715fe 0xb3416182c9045a)) (q (w 0x2c7c38686650cbe 0x1cb4391835b0fba 0x8658480e30736 0x197c08789d70949) (w 0xe2c1c387230e1a 0x103c20686f701c2 0x1c5c331866500f2 0x38c38d88670736))) (q (q (w 0x841ba803d0fd2 0xd6c3ee8b09163e 0x275c2878adc805b 0x70c0c387c112da) (w 0xe1c1c580e1005a 0x1bdc3f4840f081a 0x1c6c01e807910ce 0x198c071802106ea)) (q (w 0xd6c3ee8b1f0cca 0xe6c39687171612 0x2041c5840e8043 0x2c0a016c6650cc6) (w 0x276427f406382f2 0x19642858179132e 0x72c396870d0cca 0x7ec3e082090fd6)))))))) (q (q (q (q (q (q (q (w 0x8410287a3005a 0xe6c38b8b09163e 0xe6c3918840805b 0xb6386802d070e) (w 0xde2071c2cf1099 0xa8c1b7823504f6 0x182c3764103854a 0x161c084c7f10c86)) (q (w 0x19642bf80e30fde 0x22840fd87c10fd6 0xe9401e83fb0e7a 0x824203802d0fd2) (w 0x2c7c5848021040a 0x2c4a071c35b0fba 0x196413184e902f2 0x8243f581cb0e1a))) (q (q (w 0x2c2458f81fb0f82 0x147c0a5c35b0fba 0x1f740fd87c10546 0x38c1d9838506b6) (w 0x8143d186650cb2 0x8243f582010f66 0x2c7c01687e90042 0x26f437b42479612)) (q (w 0x8143d1835b0fba 0x1fba187cb09163e 0x91c15482cf154e 0x1f7432c80e3061e) (w 0x234c10287a306b6 0x2c2401084070e82 0x38e01687e9163e 0x91409180fb028d)))) (q (q (q (w 0x19f41dc86ab1156 0x603080650002 0x3e40a280e91631 0x2f4040800102e6) (w 0x72c386835d017e 0x8143d182010f66 0x7ec3e082090fd6 0xb43a386b30d46)) (q (w 0xb3c3f785ed01c6 0x234c32c86630552 0x2c2401084070e82 0xb24161822d05ce) (w 0x658f835b0fba 0x146428e8275110d 0x5cc07c8191031e 0x22e403e80b90cfa))) (q (q (w 0x16f43428701071e 0x159400080290056 0x8043d981cb0e1a 0x8243f582050f46) (w 0x1d1c35d81fb0f82 0x1fbc2f580e3005a 0x234c1548663059e 0x2c2401084070e82)) (q (w 0xb0c11682e70cb2 0x2c7c1ad87dd0592 0x1fb42c081088003 0x1fbc2f6857f0002) (w 0x198c32c82a9059e 0x8243f5835b0fba 0x1d0446981fb0f82 0x84203873d1142))))) (q (q (q (q (w 0xb43f4803d163e 0x182c56a40019612 0x15fc2c087f10c86 0x8143d1870d0cca) (w 0x7ec3e082090fd6 0xf4000836f0666 0xb43f48b09163e 0x93c11640298042)) (q (w 0x1fc44e482a48057 0x147c327860b15b2 0xa455385e9057a 0x1f7438686590fda) (w 0x8143d181cb06b6 0x7ec3e082090fd6 0x1cf4450874111a6 0xdbc19980e3080e))) (q (q (w 0x2c2458f803d0002 0xb43f4830f0ba6 0x2a5430c40298042 0xa8c28f814b0ae2) (w 0xc3c0148103054a 0x8243f5835b0fba 0x1cf445081fb0f82 0xdbc1998021080e)) (q (w 0xb43f4803d0002 0xcba000cb09163e 0x1c3432c80010a3e 0x7ec3e082090fd6) (w 0x658f8b090042 0x8a411d83970295 0xa94151890906a6 0x43f3886706de)))) (q (q (q (w 0x147c01e835b0fba 0x7ec3e082090fd6 0xa658f8b090042 0x17b4173857f01f9) (w 0xb0c16487ef045a 0x182c01482a9059e 0x196428f83430c9e 0x1ecc38686650cc6)) (q (w 0x1fac10287a30402 0x234c0fd87c10412 0x101c39e88a10e82 0x24ac01e8b1f0042) (w 0x1f9c584835b0fba 0x196403140018002 0x147c00087e90e1a 0x7ec3e082090fd6))) (q (q (w 0x840e58b1f1612 0x8600189a48003 0x1064014c5b5054d 0xb3c4bb402d883e) (w 0x81438d403d859a 0x10b421487a30fd6 0x1f9c01e82a480c3 0xd6c3ee8b1f005a)) (q (w 0x184584402d8002 0xd6c3ee8001007a 0x8244854061963e 0x93c116893f040a) (w 0x17dc2fc82a304fa 0x2c7c01e80610fde 0x107c584835b0fba 0x15c43cc40618002)))))) (q (q (q (q (q (w 0x10cc3f54063804a 0x1f610282090f46 0xdcc49f824b08fd 0x17e43f7807d06ea) (w 0x1f7420d8063163e 0x1f9c000841f06b6 0x2060168b0900c2 0x1f40e388fd0389)) (q (w 0x9404082cf0fde 0xb403087e70836 0xd6c3ee8b09163e 0x25c2012c001083e) (w 0x24fc2fb85f904ae 0x8243f7837506e6 0xf43d187eb085a 0x94433809d1222))) (q (q (w 0x2c243ee8001083e 0x151a000c35b163e 0xe8425a402590de 0xe141e58576805b) (w 0x1644ad403d8832 0x1b34372831080c3 0x2060c481c480fb 0x163a05cc87d1529)) (q (w 0x7ec3c240bf8ea2 0x1ea421687fc81c7 0x3ee04e884881f3 0x2a5207ec0ad11e5) (w 0xccc45941038686 0x48e29289288213 0x1fc20a2c4890c39 0x52e32581478c1a)))) (q (q (q (w 0x27520b9c4c70fd1 0x160431c41918926 0x93e08a868a848f 0x1ef213ec9cb0c89) (w 0xacc3cf42bd8a2a 0x19a43c18a94861f 0x1a5c4f843138c3e 0x190c5678646865f)) (q (w 0x23121aac31d0b32 0x86c1ba855704a6 0x2bcc262863686b7 0xdd21aec6691426) (w 0x2ac400443698436 0x6a4028807686df 0x60c3de4379835a 0x45c3f4438f82f2))) (q (q (w 0xece3e7839b8f66 0xf360ea81d90f51 0xdca203c4450bf1 0x44134461840a) (w 0xfe61fc85c488cb 0x8fe2b4823f0b1d 0x191a23fc5991595 0x80c277864511d6)) (q (w 0xf040658038898b 0x70c0778163098f 0x1fda274c125038e 0xb82287c9170f42) (w 0xb341b942e184a2 0x147604e870e8a33 0x15061c485cd081d 0x7122b4c20310ad))))) (q (q (q (q (w 0x145c38245718412 0x146c28b87068aef 0x162e266899e8b13 0x270a2bbc51b0aed) (w 0x91405f458f846e 0x17161e589cc817f 0x7122f4c0690349 0x2a5c0044609813a)) (q (w 0x18ee0c489488c33 0x238c3c486330049 0x18bc37c40258c9e 0x19f2012c0250c62) (w 0x1644321417f82fe 0x18c627786448c5f 0x1b4a319c6cb1465 0x110c2ad463d958a))) (q (q (w 0x155c29189508c87 0x212c4c1867f8ab6 0x1104101855a8d43 0x1ab615f8aa68d4f) (w 0x6fe0928187037d 0x156a357c73b1555 0xaa443646b392a2 0x60c2848a488d97)) (q (w 0x14de33685370002 0xf1e1e383c10bf1 0x1e62367c9830aad 0x22342aa46d1803a) (w 0x1bb62858adc8dcb 0x155a2cdc59b1635 0x220237bca4d09ca 0x25420dfc1bf15fe)))) (q (q (q (w 0x1be62ab855909ce 0x16a2386c3151365 0x19c412345a98402 0x23441fa8382848f) (w 0x5ec0bf470f8bee 0x15120bfc68502f7 0x24b42ad4719899a 0x148c292888d0e37)) (q (w 0x156c292892c8e87 0x1bf42b047518ab2 0x158430886068dfb 0x1562303c74b044a) (w 0x1c3a3abc20708a6 0x12e42aa470f891a 0x1d9622085f88ebf 0x1142318c31f0c61))) (q (q (w 0xac452744518896 0x23405a47678b96 0x1e0e02b83d68ef7 0x1be23c2c92d0aad) (w 0x123c2fa42198432 0x1be61c2857a891f 0x1e8a3c4c0ad0549 0xae41b34799855e)) (q (w 0x96612c81668f43 0x265c2a384a11351 0x126424e89f48943 0x142432744998942) (w 0x1286041879c893b 0x1ff63f685910fdd 0x2c543d384290f59 0x1eb62348a208f4f))))))) (q (q (q (q (q (q (w 0x209e2e885cf0ffd 0xa8a197c509065d 0x2cc43e742c5858a 0x212657487b2907f) (w 0x203a37cc22f0df1 0x126c27e484d8562 0x20e451d449b8e6a 0x48434086a89073)) (q (w 0x1a061c288408243 0x26c2354c5cb0fdd 0x1264416883d0936 0x126e30f86d28933) (w 0x21f62e885cb1001 0x1f2a440c79906c9 0x19f43a94887868e 0x10ac39c47538b7e))) (q (q (w 0x12660c184988e73 0x21b245cc1831361 0x1ba4378832d0522 0x2142148c6bf0d7a) (w 0xa4405a8293052a 0x2d2148c33b0306 0x293c31e86c5051e 0x60c19d8291107a)) (q (w 0xa4e2c886468523 0x192c32783e1140d 0x22ec1ed84fe852b 0xf6e28389a10d26) (w 0x1f721f0c071034d 0xce43ce485195ca 0xd64337829091d7 0x213633c884c8523)))) (q (q (q (w 0x13f238cc4250e31 0x58a477c4ff13d2 0x69a485c48d092a 0x41c0b54917900e) (w 0x25360c489589293 0x232e33d81eb1195 0x25661a88285034d 0x17d24adc4630dfd)) (q (w 0x18943f6496b850e 0x25de33687ea92e3 0x25e60e981dd0f39 0x2972187c30f0fb1) (w 0x1b5c3cf4993842e 0x5bc4f046d792f2 0x1f1e0e787c692f3 0x11823bdc77b0fcd))) (q (q (w 0x84446a499f85a6 0x7bc3d842d785ae 0x7643cd49a583ba 0x42a4d2c9a50f3e) (w 0x42e0d281ab092a 0x23324d4c2111471 0x1caa44bc975112e 0x60c0d9472b8422)) (q (w 0x13e61c084f89367 0x20c2419c3d51065 0x20c61cb8ab3072a 0x20da4dec3970969) (w 0x12b44ab49c3872e 0x283c1bb49578046 0x160441c49c9841a 0xacc55c48398c42))))) (q (q (q (q (w 0x27560c488a49397 0xdca3b0c76104c9 0xea4b5c2d512d6 0xee06b80db0782) (w 0x131a461c34f1185 0xa241fc44c7802a 0xfe6146850e8513 0xcb2195c0010655)) (q (w 0x4198432d8002 0xca600083288663 0x1502287c0010e91 0x19e4356453f8a7e) (w 0x1ab629886ec8a83 0x17f231dc1f90c75 0x189c1bd45fd8002 0x14ce2e8853286f7))) (q (q (w 0xd6a1aac22906a9 0x14d42c5435b8636 0x1bb61ab88de8b17 0x1e3238cc6730e31) (w 0x1427446218c42 0x166e1bf859a89d3 0x21fa350c20b0d41 0x19b419747498cf6)) (q (w 0xf8e33683e2865f 0x27da31ec0010c79 0x194c012478d8002 0x21fe334894a804b) (w 0x181a1aec62306b9 0x80442e46078c3e 0x237e07889e690bb 0x162a4a5c209129d)))) (q (q (q (w 0x14d438c458b8ce6 0x1276336849c8a6b 0x1d221dec3bd14f1 0x14c419747198002) (w 0xf8e0f583e2865f 0x23ba012c65f0049 0x10ac20645318a76 0x116e1bf845a8a77)) (q (w 0x1a0e341801f13dd 0x223a4c1791609 0x274427b48ef8c76 0x7543ce44f78ab6) (w 0x26364c687b0929f 0x253a4ebc9830ab5 0x29324a7c98d039a 0x2d24f3c55709ce))) (q (q (w 0x14fa4f4c83d0d8a 0x1734400453f885a 0xe23efc7df100a 0x1f1c3ea43c7878e) (w 0x5aa36bc6d70f52 0x22623d4c55b153e 0xe144fd47c7869e 0xa8c12d832c9003)) (q (w 0x289414d8418900b 0x22660b7832a8537 0x11244a889291285 0x250e25c8a1e8893) (w 0x1e7a081c5150205 0x253c4c687bd03c2 0x26361648374929f 0x235a310c30d0c41)))))) (q (q (q (q (w 0xa8c51284190506 0x27be13183d5014e 0x17a24cdc09d1335 0x2ab451d45e98416) (w 0x27d610581a493e3 0x1cfc37d88130bb9 0x258a2eec65b0e8e 0x17742a585df0bb6)) (q (w 0x5822edcab70cb6 0x20121e2c165078a 0x161437645dd8d2a 0x1214016458586ae) (w 0x2a4a016c47506fe 0xb41db405d80ba 0xede18587a0805b 0x59239fc60d1485))) (q (q (w 0x8841bc47a18416 0x11b6236895a8443 0x2b02402c3471581 0x1434147bf8f7e) (w 0x160418686908d07 0x256e33086650cae 0x205e1b1881711d5 0x11c648d84711231)) (q (w 0x205e3328657102d 0x2862475c0a51541 0x1fb24b1c65d0cca 0x256e3f787b312b6) (w 0x24a229ec53d0f9d 0x170449449f787a6 0x22241ea836e93f7 0x22244934a018dc2)))) (q (q (q (w 0x24d2503c3eb07ea 0x17413241918322 0x8ac1f583f50b6e 0x1876249861d0706) (w 0x224a402c8050f91 0x1974332860d110e 0x8243f281fd0396 0x205a449c8950a7a)) (q (w 0x72c4498905102a 0x8243f2820703fa 0x2b0240bc8950a7a 0x1ee63dc888703c6) (w 0x2622443c1311415 0x225432e866513f6 0x205c402465d8972 0x18344b187ae902f))) (w 0x199432e88168f5f 0x1f940fe81cb0972 0x197644a853d0412 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,63),(16,10470252679),(18,299617458629287300990058856480),(20,111612175630478),(21,1049437680969285774),(22,8486470661086043586694),(23,1777775),(29,435805674616520401644369838214),(30,4219253764885110528232711839694874),(37,11677868143),(46,114363102224523),(48,792729752087707787),(49,15637995687),(62,2361439975203838165016),(64,720663362090942603),(71,23575750664013640577925126),(76,936862535235526815),(77,968388282986668167),(89,927837191354318991),(90,157232310509582),(92,190773388345404),(95,36271648864101102483046444),(113,869295895300268189),(118,544757696257681158551681302668),(124,8265069165717538734161),(125,1013406134097330321),(126,936862533691826311),(127,1040449725382910157),(129,25502359581),(132,1085473625417834557),(133,465519862336850895076083253388),(134,121508115734677),(144,3172948079714691530758),(145,1013431426757615773),(147,118207768879242),(160,5517293305408403032455648127361038),(162,16443400372),(163,2031733),(164,792729752825897095),(165,1711504206433452124),(185,136353804386393),(189,213857092198406),(191,1918659564041710821382),(194,14564352151),(200,9187559539076595646664),(216,21270041529264990668553070548051542047),(223,6457081089160434098318),(268,123709823328401),(272,304929558669131933395574768967812839014544),(273,596754805312387332284288794768),(274,222104838832168),(280,31131758528153741401669642),(281,1040449725315334286),(287,13282196230454150496295),(289,1842029975445053484),(291,113643491687329515422146616),(294,109962371203209),(295,15089576277628300705802),(300,70427898814747242390536340),(312,386576056749472643801173466243810168381466),(316,101716906614955),(318,114857140314817162126262332),(324,16108069005),(328,4353854975497709289503),(329,1121528813870317752),(330,940873119763265755898979164232),(333,71335109796399563205386415),(335,8486335536606225973407),(350,86871888338974),(352,33851841631294956146851856),(354,788225053955334286),(363,1121502421430018193),(367,7084382987553988771984),(368,8855301948225745174700),(373,13825335399),(375,968361891486474387),(376,114859759193963849717293088),(391,8855148803289835233310),(393,4464607513479943274556),(400,1121523315305160857),(404,172627352502314),(405,172627352502298),(406,172627352436762),(407,4353954079431878754364),(408,172626681348122),(415,1121523863517569184),(418,316932297389292595606989307930),(426,136904701386921),(429,1013428676367556761),(430,7626485627525553365355790273511464),(436,1013416031379914905),(437,9187577545776375799960),(439,8523368657784717525126),(444,544755279439118145865691332752),(445,414379550068752410),(454,56831109177520624359330127009915977800),(455,10604478491),(458,127008090284233),(461,117657944973335),(465,1049465171377447046),(473,117658348617751),(475,792320315233275877970132860945),(476,15717511525130361974661126),(477,62871485144761566481203340),(478,16711819465),(479,70428415436174596618125454),(481,131957033476281),(482,455612715245090992391564951686),(483,8892123369431062618246),(486,1008885483583037465),(493,2596440616365724295143426646867994),(496,66498483964537087903039633),(497,29319919509893120380043293),(499,85221950218374),(502,9187564043225576104141),(508,1080969473349263407),(510,132502896615566),(513,35667481079691966308540478),(515,1085495067438088337),(520,2842959),(542,1121528814205788361),(543,116562259992721),(548,8302003221998886633617),(552,132505379938449),(556,1080987069898670224),(557,1008923428546789520),(560,869298093987979409),(562,38689980154717169128980506),(566,3210107309380807507974),(568,8302003220902327795859),(569,1013428677642551452),(575,1121523315305357481),(577,29319919509893120379977757),(583,1121528813937164464),(588,2596420805395976125845339489173535),(589,15938563406965192245310),(590,208914994700348),(592,5756032695184325312527),(606,1824024375511933004),(610,1121520014622711961),(611,114910240563337),(628,65289705754905495026737299),(632,136903761952921),(633,1117015867454570701),(635,74961702814824861019668632),(636,9150593986187239162008),(647,21072592925),(652,869298093920878737),(654,1085463728873529489),(660,1008927826257715356),(661,15034196124),(662,106389641527148872540094481),(664,12765561273608269152262),(665,100949106403997718168330257),(666,12987052816778924777545),(667,436893146467786774),(669,826977195281765158035220733966),(670,1294431),(671,100949475365900790123339790),(672,13577312602188029632529),(692,1013424278857834649),(693,111829992268433180697706567),(696,1013416029702013070),(697,1278045),(699,222657614946376),(702,1040455773166624934),(705,36573880323514957748928556),(706,2596440616365613484063049317089297),(708,224306882388040),(709,12987052816778052313120),(710,62481017786297585044886326282075963464),(711,1040455772629491847),(717,1121528813467541680),(719,1080981022584717456),(721,1013428677374386335),(722,132505111232683),(724,869291496448450713),(725,106114214731921),(738,190229135458335),(746,2878034390303264333830),(749,174244678830560877145520584947875298344992),(750,15975673097583686287386),(756,56825306493165181198278795),(766,7986634781),(771,122115158916683725074169896),(772,788217906391629969),(780,716156463190515850),(782,74055045375127234419425454),(784,299615645461891771488432029721),(791,1121530463808970936),(792,1121530462734917785),(793,4132561606655254822952),(797,87421711687819),(798,38689980154717169128914970),(799,316948317427443067098405134365),(801,1013428677307007121),(814,569518010230025809022732197944),(819,15643415500136571977790),(830,213856219643910),(831,1013428674152865937),(832,188029843734615),(833,118207567487111),(834,213308745809960),(835,220457719136328),(836,222652312666118),(837,224851335921670),(838,224853617901608),(839,4464548965583128297497),(840,21269940117222110271084279698156814368),(841,2596440616365724295151674192281632),(842,3547451),(843,15237587130514961842238),(844,3219725),(845,35062243262501873021878301),(847,3481873),(848,123705595469969),(849,3547409),(850,106115020071065),(851,8892344072205310877849),(852,16107036719),(854,190222021836829),(855,15200626076827052007456),(856,14832705692),(857,1013428677642551441),(859,3416349),(860,3514653),(861,3547421),(862,3383583),(866,3514655),(867,2596440616365613470539055221620750),(868,3350817),(869,11806713414681264357408),(870,216057524879400),(871,1013430876128936089),(872,128108541042831),(873,15938563405315924803646),(874,788217906391629963),(875,1008893188419747873),(876,1918668573440794230794),(878,3350827),(879,3547439),(880,972895730972352647),(882,1013430876934668495),(883,3383611),(884,3416379),(885,2842939),(886,96718788228417968880746513),(887,175926222979120),(891,1121528813467697312),(892,127558851551271),(893,3547457),(894,26106183779),(895,3099395317538511470598),(896,3187015),(897,106115288629401),(898,222656742391880),(899,224306009833544),(900,414371849796050966),(902,1013416031648391321),(903,1085489020795486384),(904,4353927050686684971040),(905,3099404326940615180298),(906,2711851),(907,3383631),(908,29319919527915765427994653),(909,1121520016233693344),(910,3481935),(911,3514703),(912,15033663581),(913,3383639),(914,896312544523829383),(915,3449175),(916,3514711),(917,106114483200145),(918,3383643),(919,2842911),(922,3514715),(924,292187098310413315935721218065),(927,316949223642192432154777452576),(929,9187491980133442781341),(930,932356186829086859),(932,4722803380417514962973),(936,1121520016233332893),(937,33853944681715447718035462),(938,111612242813070),(939,1085491220019667089),(941,1085489020191482032),(943,123709823778905),(944,783720904639381663),(945,1035924132972314758),(946,1085495068646301872),(947,4353940559834756014112),(948,3383667),(949,3416435),(950,3449203),(951,132504104632497),(953,1035924131093241990),(954,7969961829221803311238),(955,1842020078430904330),(956,123708548317340),(957,1288142746280001567),(958,576520132240162845),(959,8117288055794293702795),(961,113263389532303),(962,1121520017038999712),(964,932341891634348167),(966,14021083914122245685277),(967,968361341596418201),(968,316948317648876062374393249854),(969,15495841547546895564862),(970,34156213156227836360917024),(971,4722830402015615115326),(972,79169199677487),(976,65288783368158364753363089),(979,1080977169931051089),(980,4564077006535383658608659358941318),(982,190221350330397),(983,386283235902723957862351241244),(988,39880004305815991928966318697916858397),(991,3529525544900900655480160064487456),(995,869290946961080477),(1007,131956832059503),(1008,131956831797359),(1009,1080959577744744497),(1022,136904834941030),(1024,118761684787223),(1026,4665340482705910811639711103647776),(1027,14832836817),(1028,113813011112078),(1029,968358042658816138),(1030,2629919),(1031,2596440616365613484066348724518944),(1032,113813211979918),(1033,3449209),(1034,3088705),(1036,119311441690777),(1037,21270102396309607517792518952217673760),(1038,12986944725439260139551),(1039,36574286196931022201487422),(1040,83022926962826),(1041,21269615559050743809752956564605714446),(1042,515045625707151570402731442310),(1043,126457662529583),(1044,2596448046424512694996076985827384),(1045,41377110001477604666076760561070604320),(1046,2596440616365724295151674729152544),(1047,2596440616365724295149475169026080),(1048,9150666051479267893455),(1049,113812742217867),(1050,1044962121573064870),(1051,977397681265098894),(1052,21270102383928393957570216545164329007),(1053,3547423),(1054,15790989452726248390718),(1055,113260301246479),(1056,188022394642502),(1057,16644751479),(1058,16644882551),(1059,1008911880251637793),(1060,136349642924089),(1061,123708816728209),(1062,2393604140928703926024127220408352),(1063,118211795427475),(1064,13825851503),(1065,1013416029701980302),(1066,9187491964736656015496),(1067,1013424278857842841),(1068,3121505),(1069,1085491219751624864),(1070,968380033428299918),(1071,720663361889706070),(1072,932341340871843994),(1073,716152614698401838),(1074,8302003194510626160776),(1075,87420771614766),(1076,79172421034033),(1077,64987179116067311202762888),(1078,11806492703664571285536),(1079,3514721),(1080,436893148682518560),(1081,1085473625417785504),(1082,1085491219751575712),(1083,86745150360733360006496288),(1084,3121473),(1085,2892123),(1086,131955220668463),(1087,911160443089425731869303242799),(1088,792325151194808753520040599584),(1089,87421711769734),(1090,869295895233167516),(1091,968361891486376071),(1092,1040449725382910154),(1093,1080994216724144288),(1094,123709286916303),(1095,1753183),(1096,1013430876330262681),(1098,1835103),(1099,396364598112149526),(1100,1414163271698866205),(1101,123709622001783),(1102,136354475982937),(1103,972895731106177177),(1104,3416445),(1105,1121530462063755417),(1106,932333094467485835),(1107,106114953126063),(1108,932341891634380959),(1109,213310893555784),(1110,720663361889706131),(1111,1967626492090138453476072975892512),(1112,932341340804694166),(1113,1085473625686343855),(1114,94018647244934),(1115,2892111),(1116,316948317427443050602912014358),(1117,3416411),(1118,2842967),(1119,1121528813937500377),(1120,1085494517078286505),(1121,1085473624679514269),(1122,66801121396443998319747208),(1123,62871780463815627174445190),(1124,68009899709672679297040544),(1125,292187098310480871581412622365),(1126,157232310509590),(1127,1035914786183626779),(1128,132505715417264),(1129,3481969),(1130,1121502421899878560),(1131,131957301846188),(1132,1080987070167130256),(1133,1040445877024710791),(1134,136351858401432),(1135,10403111055),(1136,136352328261805),(1137,35062243262501873290510368),(1138,103916265373852),(1139,118208171532426),(1140,316949224417054771239547797560),(1141,114363102126219),(1142,1040428282691043463),(1143,716158662213771398),(1144,455615435328185125307208048783),(1145,936862532081139847),(1146,1666398390500081714),(1147,3505174138769738301466),(1148,1085473625417785500),(1149,132505379938511),(1150,936862532349649030),(1151,1418704259151265852),(1152,932333094467453063),(1153,869295894964723857),(1155,1085463728604979342),(1156,103915594293390),(1157,8154420235271450837128),(1158,87421443301514),(1159,1085497268072218825),(1160,716150962343518254),(1161,1013416029702013078),(1162,1085491220020134095),(1163,65591937173778705698422924),(1164,8302003222551797006486),(1165,1013428127551529110),(1166,1040449725315760270),(1167,105563585773629),(1168,121510599155912),(1169,936862535503962271),(1170,1085485721589465289),(1171,9150670557827942711496),(1172,123709622509772),(1173,968387731083485319),(1174,136904298930380),(1175,121510196502728),(1176,136904768684244),(1177,136903694680169),(1179,1121515066820534441),(1180,96218408804491),(1181,932356186829086879),(1182,1085491219147604166),(1183,106115020226720),(1184,1687647),(1185,118207567044691),(1186,9150454358654194024600),(1187,132506252378321),(1188,65289853400915678606860424),(1189,1013416029701955726),(1190,5866771764703841624203),(1191,711654513233231905),(1192,123709286916241),(1193,123709823721632),(1194,1013397337668722827),(1195,119310837670039),(1196,544751652698588818922605330580),(1197,4868347803238117861981489683890208),(1198,208915329941533),(1199,95667175546895),(1200,15235342503),(1202,1013430876196315281),(1203,4464607513479674839096),(1204,316948317427443067098942128154),(1205,1085495066498539680),(1206,3099408829990284967942),(1207,127007620407462),(1208,1884279),(1209,96718788228421268019609629),(1210,188022394642454),(1211,1835137),(1212,86441110967250403264274449),(1213,1085497268139204777),(1214,1121528813870252208),(1215,190222021771290),(1216,869298094524833945),(1217,123709622419609),(1218,132505110650929),(1219,2596388616234354967852985130106902),(1221,10551960966121103007766),(1222,869295894897696928),(1223,1441187618040840209),(1224,91280061088855168773382158),(1225,1085473625417654417),(1226,105559626096671),(1227,38689205310397982976507930),(1228,2878034390303264292870),(1229,788217356233130129),(1230,26599578044231438469111822),(1231,869298093786652817),(1232,15348267594957219151934),(1233,2596440616365724295149473960820765),(1234,711652313672720417),(1235,38689611138754958726660128),(1236,1085473625686122641),(1237,87421510336545),(1238,118761685926023),(1239,1035945575999725773),(1240,2596440616365613470539055221653526),(1241,10551960982613844549654),(1242,8486475169637500305608),(1243,75264635363109005894017224),(1244,1121520017039089872),(1245,96768768532615),(1246,1040450275608486038),(1247,130307229155533),(1248,8560329705974331457736),(1249,8523373161384681005198),(1250,1121530463808970968),(1251,8486466158589753491531),(1252,7121271971551621914777),(1253,21269940117222110898404196886522363921),(1254,190221686226975),(1255,136904768725208),(1256,123709354016928),(1257,1013428677173059743),(1258,932333094467510411),(1259,1013424279059169433),(1260,3210107311030276784134),(1261,1085481323207401670),(1262,1040450275608510671),(1263,1121528814205984976),(1264,86441110967250403264249873),(1265,55499650356856903830861492215396040783),(1266,292187098199669801099754471453),(1267,1085491220019675289),(1268,316948317427443050602912014350),(1269,130870942632534542473691168),(1270,576524530286739485),(1271,1080990368299081867),(1272,21269940102364714696087817548676325408),(1273,136902151184556),(1274,56825306493165181198278796),(1275,1013429227600077003),(1276,14020102007354668056627),(1278,87420973490319),(1279,26297235985448174767718406),(1280,1040450275608494287),(1281,1666466567536164946),(1282,4132561611054912176172),(1283,614091105420609666620350636232),(1284,18438037404183536125165574),(1286,1013428124329910414),(1287,106115557032093),(1288,869298643810885777),(1290,616566985867583821208428748832),(1291,106115221422141),(1293,103916265373864),(1294,30830486416546749686562822),(1295,118761685434451),(1296,190221014786077),(1297,3039579),(1298,129757808771242),(1301,15790989454375515832382),(1302,716158662817693830),(1303,118761685942470),(1304,968361891486351495),(1306,15089792453708613804042),(1307,11806492703663765823505),(1309,111225898279992691584794671),(1310,1085495067505336465),(1311,116008611299462),(1312,27112816739),(1313,316947712484917913868309069856),(1314,11879637135),(1315,1040450275608019079),(1317,124524082079557739037982752),(1318,1085491220020101280),(1319,4353927049035873910816),(1320,9187564043226314031272),(1321,316943481244540253267852640288),(1322,1085491220020125856),(1323,14430118089),(1324,118761684885527),(1325,116008611340426),(1327,113808983597131),(1328,1040450275608092807),(1329,972895730300870791),(1331,136903762043084),(1332,1121502421899804825),(1333,1013431426220679325),(1334,1121528813870358744),(1335,136905372664009),(1336,1013428677307007133),(1337,1121523865061171353),(1338,11806492703664705568800),(1339,175926222913568),(1341,316948317648876056876835029054),(1342,16443408573),(1343,1121520016703463627),(1344,720663361621237907),(1345,8302012228651271651488),(1346,1085495068646342861),(1347,131955220553809),(1348,1121517267387154527),(1349,932333094467485841),(1350,1121515068766748853),(1351,2292184664665857762898551278665745),(1352,136903627759817),(1354,208915330203708),(1355,87421443252359),(1356,927828394320977935),(1357,869298094524833937),(1358,127006881923177),(1361,114363102503110),(1362,1085495067505270953),(1363,111225898279992691517685777),(1364,869298093987979421),(1365,12987016787981905813536),(1367,14564352146),(1370,134702590951592),(1373,927828395126538267),(1375,911162559004888583535002779696),(1376,36573252963067570082480160),(1377,134705007132872),(1379,8892375600151817486536),(1380,106390194929471083826642973),(1381,1121523865061171369),(1382,9187473962985214902432),(1383,16443449524),(1384,1121523865128206516),(1385,106114953126033),(1387,932333094467453073),(1390,1558297154291384349),(1391,116009685147786),(1392,693632412302975005),(1393,99517480657034),(1394,13825335343),(1395,164378196393990),(1397,1116980128896524377),(1399,1711438234393477149),(1400,968387729405624455),(1401,4464621032526035189812),(1402,11806461178467313950752),(1403,123709890822301),(1404,1013428677374443677),(1405,11806492703664101392409),(1406,1819489987075645487),(1407,788217906391621767),(1412,1294399),(1413,12886196287),(1414,14832787611),(1419,1013397337601654926),(1421,1085495068646342832),(1424,96768768712870),(1425,1085491218744606873),(1426,1121528814205984944),(1427,1085491220020134100),(1428,69521204589671502350762184),(1429,136904298930262),(1430,8302025744398761451680),(1431,1013428127618662560)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2394469,get4 s2394469 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2394469 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x168e29e85a31129 0x205e0f181ed0f39 0x14f447586e10ee9 0xe642d787628eeb) (w 0x14f405780991246 0x183434d879c8b5f 0x22840a548938cca 0x16bc3ee86ed0de6)) (q (w 0x280432b89270b72 0x80c42489411126 0x72c29e81fd040e 0x22542aa85030ab6) (w 0x1d8a0a5c5a30fca 0x14f405789230b6a 0x228408187c08b5f 0x16bc3f183670de6))) (q (q (w 0x1f9433286570dc2 0x81c0fe81cb0b46 0x280444a853d0ab6 0x168c3f288490296) (w 0x225429e855b0406 0x1ee20a5c7f11282 0x1ebc40287bf0c42 0x2bdc50388170cca)) (q (w 0x21244a088950f66 0x168c32e85588b47 0x248c44489290972 0x27dc29e8419013e) (w 0x225426e88491282 0x237444245a38fe2 0xfd42db87610456 0x1f94104855915ee)))) (q (q (q (w 0x222449185630b46 0x250429e89f71252 0x52e0a5889509ba 0x14f444a812f08e1) (w 0x52e0a5888e88e3 0x246a2d1c1291201 0xe442ad841b037a 0x225429e894109b2)) (q (w 0x238a0a5c88f0296 0x191c32083010c16 0x14f41cc8a62837b 0xdae53e836a8723) (w 0x1f9c3d185410fdd 0xc8c57185b68733 0x18742978645137e 0x1dd42d7892f090e))) (q (q (w 0x29b42ce856311d6 0x2a444e7839103fa 0x14f410182091282 0x150644a854f0296) (w 0x2a442a08a010321 0x52c44a854f1282 0x26e44474191911e 0x64644a814b0322)) (q (w 0x6442ad84db111d 0x8b20a5c14b112a 0x80c2ab4191927e 0x153e10485568a83) (w 0x22522d7c9290aad 0x155a310c53d0a9e 0x27744db465795ee 0x124e26d84870926))))) (q (q (q (q (w 0x14f40fe8af71511 0x197644a814b0876 0x19964a5813510a5 0xdd41b988dd11c9) (w 0x1bb60948b168dc3 0x1dd649f88d50459 0x205c3d7c95b0fe1 0x1f7444583f90fca)) (q (w 0x62c02c89ef144a 0x12c420a8413038a 0x2bdc238848713ba 0x10d420f853d111a) (w 0x1fa421d84430882 0x15342a889410a72 0x104e3d9814b112a 0xdbc2d880a51239))) (q (q (w 0x2254220853d1062 0x1eba1b7c3910296 0x110420f89ef0fc6 0x72c0a589410886) (w 0x225429e82090fca 0xe441b784710012 0x52c4a084350aa6 0x16bc29c87e9112a)) (q (w 0x22544a084350826 0xdbe29c87e90296 0x23da055c0ab0391 0x104e0e587c102f2) (w 0xa2602f82891449 0x107c33087950fdd 0xc04323857f0296 0x6ec144825b0826)))) (q (q (q (w 0x26dc3f184891232 0x2941ea891d13de 0x18840e587e50012 0x223432e84931512) (w 0xdbc26d839108e2 0x10d429e85390fd2 0x250421d84430882 0x12d20ddc14b112a)) (q (w 0x13740958a0d082a 0x225429e81bb0296 0x52e29c87e91282 0x1e8a0ddc66f06c5) (w 0x1e72144c7e7010a 0x13f21b7c1db03a2 0x1cbc1c8c14b0306 0xf343ea4413919a))) (q (q (w 0x1faa1e6c9a50f6e 0x29d220ac7cf132a 0xc5c07144718002 0x14e637c82988927) (w 0x70c4a68a971459 0xdf41bf85268a7b 0x153616c88d486ff 0x1faa2a8c493045a)) (q (w 0x21dc4f045af83be 0x9f2310c14b0856 0xfbc3ad427d8602 0x1fcc2e687f48cbb) (w 0x16be2d787ce8cc3 0x1be650789a90f45 0x1d823adc44f0ab5 0x24dc46a479584f6)))))) (q (q (q (q (q (w 0x1a643a7479d863a 0x1d3e18d898c8d33 0x1a12294c37d0a51 0xac41b047af860a) (w 0x1abe39686ae8f73 0xcaa3adc21d0eb5 0x84428c47bf871e 0x1f5642483668a33)) (q (w 0x1f4e3e28a210fa5 0x26d20a4c2370291 0x27823f1c487091a 0x81c2ad47f383b6) (w 0x79c3cf4805889e 0x52c4b447bd8f7a 0xdbe1b787bc902f 0x1ef64da87e31651))) (q (q (w 0xe523f1c61f0fe1 0x208a091caf70246 0xffe0a5840b07fe 0x1cec0da84050a91) (w 0x13fc39b872d1076 0x206a1ffc14b07fe 0x52c0d944058296 0x6de0a581b68367)) (q (w 0x152a205c14b0945 0x52c2a344a38296 0x6d60a581b48a8f 0x13fa0dcc14b0371) (w 0x52c27e44ff8296 0x13ee0a584fa89fb 0x15122a4c14b0a91 0x52c25345458296)))) (q (q (q (w 0x12a60a584a8894f 0x1402252c14b0949 0x52c20645018296 0x103e0a5840e881b) (w 0x27922a5c14b0d8d 0x52c41646c78296 0x208e0a588ae9037 0x259a296c14b0a59)) (q (w 0x52c4c5482d8296 0x1a5e0a5869690a7 0x20a243bc14b13d9 0x52c36948298296) (w 0x1e4e0a587928da7 0x20f2445c14b1341 0x52c333483d8296 0x223e0a589b08ccf))) (q (q (w 0x1df23c6c14b0f19 0x52c515477d8296 0x22560a58a149127 0x20aa457c14b13c5) (w 0x52c547482b8296 0xe360a5838c91bb 0x20ba475c14b149d 0x52c241482f8296)) (q (w 0x18fe0a5863e8907 0x29ea47bc14b15b9 0x52c38c49058296 0x1a4e0a586928e33) (w 0x1e4240fc14b103d 0x52c18947918296 0x11960a584648627 0x203a3b3c14b0ecd))))) (q (q (q (q (w 0x52c012480f8296 0x126e0a5849a804b 0xf8a24cc14b0931 0x52c1ed43e38296) (w 0x18f60a5863c87b7 0xa42465c14b1195 0x52c42642918296 0x24660a589ca909b)) (q (w 0x14ea48dc14b13d1 0x52c4d9453b8296 0x24d60a58ac8924f 0x27c249bc14b1345) (w 0x52c39f49418296 0x16160a585848e7f 0x176a4a6c14b1485 0x52c41c45db8296))) (q (q (w 0x52e0a588b89073 0x2b2a45cc01d0475 0xc5c546495b8b3a 0xc74568895a92c7) (w 0x155a18ec2290b3a 0x86c18f84ef159a 0x259e33787e492b7 0x1f3a253c729094d)) (q (w 0xb3c3ee49698366 0x262e10a88c29313 0x24b44b185c30459 0x2c942fc83f11636) (w 0x19124c6c59106aa 0x23da4cac5a50aa6 0xbf44ca46eb8dd6 0x22cc1ba821506a6)))) (q (q (q (w 0x7418e823a932b 0x27cc4ca82a10546 0x1b44151423b931a 0x9842fa86d18542) (w 0x8ee4c6823b0b86 0x10343e285150e11 0x1f3c0db86c30e3a 0x253c099802d0766)) (q (w 0x15c4ad85711532 0xf5c001800700b6 0x114c22084470796 0x17dc5928a25083e) (w 0x8ec3ee86550b86 0x1f4a016c98b0cb2 0x13f202bc7fb08d2 0xb3c11d42bd857a))) (q (q (w 0x15d23e2c7dd07af 0x12e41c289c51406 0x1dac39389750952 0xecc46686bf0d82) (w 0x1f3c24b86530b22 0x11a40e582090436 0xe2451087c88ed7 0x15e234849700ae)) (q (w 0x24f428183cb09f5 0x12e41c28057122a 0x22ec39389750952 0x1dac46686bf0d82) (w 0x8543e7865308d2 0x125c1d981cb0412 0x1fa402bc21b0412 0x24bc45988248ed7))))))) (q (q (q (q (q (q (w 0xdac00280070f7a 0x122423a8947164e 0x82432386450b22 0x136c537821d0436) (w 0x2c9c32e852e86d7 0x1f2620787e68cbb 0xaf23e9c6550e3a 0x1b0c399838f016a)) (q (w 0x8ec3ee8a990fa6 0x121c4dc8915083e 0x117c1b5836d0cba 0x136c25a84b3070a) (w 0x85410481cb0ed6 0x19644b4423b843a 0xcb432484fc857b 0xaf435f86e91176))) (q (q (w 0x27cc016825b071e 0x26e432086450be2 0x11dc23a84870912 0x72c22f818501e6) (w 0x8ec08782150412 0xdb42d9802c830b 0x294432382f9045a 0x29bc1d08591138a)) (q (w 0x1fa44d684b1063a 0x15c1468b2b00ae 0xb215ec1850f8a 0x1914116836d0b4a) (w 0x29fc1c1861d12c6 0x4cc00380b10832 0x8244d6831d07ae 0x61411d821d0436)))) (q (q (q (w 0x29b42b182150d62 0x1fa415e8441122a 0xb602b8b2b00ae 0x6da02bc66b0fdd) (w 0x6c34140b1810a 0x8ee400840e830b 0x271414982f90289 0x132c2678706828b)) (q (w 0xc7617c8322857b 0x11c2191c385081d 0x6d21b5c0b5101a 0xdb60b78a37101a) (w 0x156a1d0c0950835 0x141c2a443d78e1e 0x5bc0da44b18842 0x1af439d84a28997))) (q (q (w 0x4411e8a08899f 0xa6414b80e50092 0x20ec36f81b7036a 0xa0c4be401185da) (w 0x170c592404993be 0xd9c008836481cb 0x21bc2a240118df6 0x8f633984c1107a)) (q (w 0x5aa176c70306ed 0x37a2a2c1a7100e 0x6b22b1c163100e 0x4340b1461d81a2) (w 0x13b43ad410d8aae 0x196631d890c8c93 0x2284445453d8a7a 0x18600380608cbb))))) (q (q (q (q (w 0x1a0e2ab880515ed 0x1b0e0348189034d 0x103a387c3571099 0x1cce21484a3116e) (w 0x1c3a3adc2010385 0x7543da470f8b96 0x1046208840c8ed7 0x14023dac469102d)) (q (w 0xa1406f47c588d2 0x1cbc28047d384fe 0x164445f89c48e5f 0xff61fe822c8ff7) (w 0x26ba400c27b0459 0x10f447d838313be 0x20361e587c4900b 0x9d613a826f0659))) (q (q (w 0x1562412c8490fc9 0x2d2426c20712a2 0x292a397c1830e5e 0x20c0da48b78d2e) (w 0x23ee23484fc8107 0x15d243ec87d0fb9 0x199a49ec9c1076a 0xafc2f5494f91a6)) (q (w 0xf4438a825e8bd7 0xb1613082c487a3 0x12a238ac7290951 0x102628081b90812) (w 0xf824b4c9eb0da5 0x61c45643e18a4a 0x2c8c57b89e69317 0x26562848546931b)))) (q (q (q (w 0x17e248bc0c5122d 0xc7432345958b2a 0xc8c2bd431d8c82 0xa8c45c82a09343) (w 0x22e621985488543 0x26324d1c4290945 0x1c7c41e498d841e 0x26a604f841a934b)) (q (w 0x19421ccc3990fc9 0x25e43e0465d8cba 0x87410a87cf0f46 0x70a4bcc1cb0412) (w 0x11c37f49b1921a 0x23dc4e680e908f6 0x6d4006873507b6 0x5bc447883d0d8a))) (q (q (w 0x11ee349881b0756 0x1bfe25d84bf0e0d 0x108e21384230e0d 0x9e61b9827906e1) (w 0x1a4a213c9291229 0x26d633689b38a3e 0x20f24dfc60d10ed 0xc4c3f844a7894e)) (q (w 0x272e00086969383 0x19724e6c0a91461 0xae43d7465d8676 0xad61b28363056a) (w 0x2ec251869f0e81 0x10bc21888aa8573 0x540ae80368d3f 0x15ec20d824b018e)))))) (q (q (q (q (q (w 0xe4c2ad86470792 0x13f201bc4eb0b2e 0x2c2c44540c7943e 0x744363415d92ce) (w 0x13ae39488408793 0x18ca2b6c56d0b6d 0x11c33e459787ca 0x19ac2e3883c8d8f)) (q (w 0x2bc2da84188cd7 0x18c2da841c8f5f 0x2bc3d785f1054a 0xefc03180988be3) (w 0x2bc2c885f1054e 0x41b643bf8452 0x17c62e0880486db 0x165a3d7c3350449))) (q (q (w 0x7f44a9459784e6 0x187606a861c900b 0x12724a9c21701bd 0x1e1243cc36510f2) (w 0x1e1657b884b0426 0x259c41e83570fc9 0x191424484749097 0x3e44014475955e)) (q (w 0x45c3db40f98f4e 0xc035803a8f4f 0x1ae28484988077 0x12663f3888d0ea1) (w 0x71a3dbc2cd06e9 0x273e057886101e2 0x106a125c24b064d 0x129a1f4c41d07d2)))) (q (q (q (w 0x8243ec44a78c4e 0x72c3e5880310a6 0xe44300849c8f97 0x22ec450832b0fb3) (w 0x2d40c186bf0dd2 0x173c2c248038a12 0x278e2ce85f88b0b 0x1e921d0c3a1118d)) (q (w 0xdbc3e187d1039e 0x1f0e1c08a8486df 0xda016c02d12cd 0x19b449a40378876) (w 0x11c633784708fa3 0x262a361c1f90d85 0x19dc45c48c783ee 0x24d633689949173))) (q (q (w 0x132a1f0c21307c1 0x19dc4d144cb8002 0x23d630f88f49317 0xeda4b9c00112e5) (w 0x19a44df43b78cea 0xee113803a8ceb 0x2462465c0011195 0x19dc4a049198cee)) (q (w 0x2536336894c9283 0x18820a5c0010295 0x19cc202462183ba 0x1ed631387b4880b) (w 0x1cca11ec6230479 0x19bc1b547338b92 0xf261ac83c886d7 0x19721b6c1d106d9))))) (q (q (q (q (w 0xc1d0465d8002 0x24de33689368743 0x1a4239fc6690e7d 0x19c441c46798cf2) (w 0x1a0e0fc86828ce3 0x21e21abc3571101 0x19ec2ed46918cf6 0xffe32a83fe8bb7)) (q (w 0x11ea008c3590021 0x27c20c43598002 0x259c1b2447b8886 0x172c48c465586be) (w 0x19de33b87328cf7 0x19c232ec66f0cb9 0x198c1ff466f8b96 0x198e000891a87ff))) (q (q (w 0x1f72247c591091d 0x83413c46719152 0x8542ab47338d4a 0xb0c48483729073) (w 0x104620884fe90f3 0x14fa085c04f0215 0x1fba314c629134a 0x117c27e48818b92)) (q (w 0x246628487ea9213 0x1f1a4acc9590351 0x1abc27e47c7841a 0xa8613082a08d5f) (w 0x1f9c3e787390f45 0xdd43f247399612 0xd662858358932b 0x6d21c7c38f0c79)))) (q (q (q (w 0x133c0da49a38d8a 0x146628c87dc899f 0x190a4d2c33b134d 0x1de4221847b1506) (w 0x176220805c88f7 0x22fc01b8ac30aa9 0x164422087c30ff6 0x1fb42e387ee8ef3)) (q (w 0x1fee2788a728f87 0x269e2468807158d 0x16224dfc2cb13c5 0x278e2a384a3084a) (w 0x194417882730d09 0x9ce1b283630482 0x9c2178c2690db1 0x12540b542718756))) (q (q (w 0x1d44227878486c7 0x15fc2dc88e886cb 0x1fe21d5c5f90bee 0x259c3fb87f5157e) (w 0x23dc45e84a88f0b 0x22043f347f588d2 0x5a417b81628fef 0x1fe616c859482d3)) (q (w 0x17aa440cad30f45 0x24a41ca45eb885a 0x5e419c863c872b 0x2c941f8897c917b) (w 0x17c61c085f087e3 0x22d2474c8ff0659 0x182428e8aff024a 0x11041fc48b59336)))))))) (q (q (q (q (q (q (q (w 0x76c3e743f98886 0x1daa47fc7e50f46 0x1e6a3b5c7a5131a 0x1dac0eb81db131a) (w 0x1d161ea87448ed7 0x23b23d2c5090479 0x4a40e048ed8152 0x7bc41749e5812e)) (q (w 0x253c51d49e78856 0x1f4c1a849e98b96 0x23ce00d88f293d7 0x1d414583f50355) (w 0xa2e15889408357 0x260a1fac4490ab5 0x11262ad821907ee 0x23ac34985e50cb9))) (q (q (w 0x18603087dc8bcb 0x181a32ec9cf0011 0x21642a446078e0a 0x19b42ec85df0ca2) (w 0x28ec11f82988bb3 0x196c32f86530566 0x16745528646847f 0x177e05789c28b3b)) (q (w 0xea32fc87b09f5 0x241201dc091040a 0x25b43a586130ac2 0x18221e7c3cf0d12) (w 0x4ec2544561840e 0x1cc435d87270326 0x11a41bd84fd0e6e 0x1e414e89a08277)))) (q (q (q (w 0x7240fd8020853b 0xbba254c131038e 0x1fc0bd461383f6 0x19b600081b70366) (w 0x1c162e5894f10fd 0x222bcc5a70af1 0x221c31d85a785de 0x5fe57d817e8c77)) (q (w 0x1cc62ab89651259 0x1c1a3a5c4ef06b5 0x206c4178505084a 0x20f443784b1057a) (w 0xab418488b6884b 0xc261eb8558855b 0x14021ebc19f02d5 0x1cd40be888f01d2))) (q (q (w 0xf2c4bf44b1907a 0x1b560c486d48a03 0x88e15289070445 0x97c2df86dd0eb1) (w 0x1944136803f00ca 0x1941e845bf832a 0xcb427f826d007e 0x1adc37488bb032a)) (q (w 0x172421489b4807f 0x9b610d889080cb 0x24fc38189f30495 0x11ac08d84088497) (w 0x10260f589b287a3 0x106a235c20d0e9d 0x235a36ec2a500c6 0x25842db82830bde))))) (q (q (q (q (w 0x17e2141c93b1246 0xe4c4ed45ef8dba 0x954124857a8dbb 0x24a421a8aa28493) (w 0x11043c185b684ab 0x17d42fb856f088e 0x15be43a8af6886b 0x25a210dc21b13ad)) (q (w 0xd7c4b3862d0c6a 0x42e08581c48b6f 0x1cdc2fb86fb0d95 0x1df40bc84ff0b72) (w 0xc4a316c33b0a2a 0x110450046cb8686 0xafc0ed88ea8eb3 0xcec13e84708efb))) (q (q (w 0x21411d80b084fb 0x141428388aa8477 0x21ee1028ad68f07 0x223a339c6730945) (w 0x12862a584a102de 0x21fe29189470ea1 0x1062334c6690fe1 0x62c2b848d78882)) (q (w 0x4fc09d49079296 0x5e43fa834306f6 0xe24281887f0f82 0x194c3f387ed0dee) (w 0x29b437b413b8fd2 0x24b209fc591117e 0x4ec220885b135e 0x1ef42ab413b827e)))) (q (q (q (w 0x4ec26d885b10ea 0x4ee3d98057027e 0x19a409d802d00ad 0xb44ad8668805b) (w 0x14fa016c97712ce 0x268c41e4057810a 0x205c3c089f88277 0x4fe016869708ca)) (q (w 0xb42e8808d0275 0x4ee4df87dc811b 0x1ee21bdc2cd14d1 0xfcc1bc453f805a) (w 0xbde17b82f5035a 0xde63cf81d70f35 0xde40f681db0f61 0x11a4306890483b7))) (q (q (w 0xcec1954379805a 0x16ec3c846538306 0xf42288c02d0a22 0xb1c59043d182fa) (w 0x1fac28f84028b77 0x100e3f387ef0f82 0x87426d89630d65 0xd9e01683668cd3)) (q (w 0x128a1b0c02d06c1 0xb42a344a3805a 0x18de01686368a8f 0x192a31cc02d0c71) (w 0xb4328464b805a 0x1936016864c8ca3 0x193a2a4c02d0a91 0xb42f6464f805a)))))) (q (q (q (q (q (w 0x1ace016886c8bdb 0x206a2a5c02d0a95 0xb44c34791805a 0x1e7e01689968f37) (w 0x1a5a0d8c02d0361 0xb443b4697805a 0x1ee601688288f63 0x1b4a2c6c02d0b19)) (q (w 0xb43c946d3805a 0x1ef6016888a8f27 0x199a3fac02d1079 0xb44474667805a) (w 0x1e36016878c9037 0x1e5a414c02d1125 0xb457d4797805a 0x21b60168a52907b))) (q (q (w 0x28da417c02d105d 0xb431f4875805a 0x21de01689048c7f 0x1a4a43fc02d154d) (w 0xb42324693805a 0x203e016880e88cb 0xa5224dc02d0935 0xb41ed4295805a)) (q (w 0x18f6016863c87b7 0x1d22331c02d0cc5 0xb45774749805a 0x52e016814a9117) (w 0x1f52310c02d0c41 0xb440b47d5805a 0x460168010902f 0x22da3dac02d0f69)))) (q (q (q (w 0xb41b6488f805a 0x224e016897286db 0xad21abc02d06ad 0xb415c42b5805a) (w 0xd6601683588573 0x129a45bc02d1395 0xb403544a7805a 0x18a6016862880d7)) (q (w 0x22f2267c02d099d 0xb44b448bd805a 0xeae01683aa920b 0x17aa491c02d1349) (w 0xb448d45eb805a 0x24ee01689e29237 0xe3a139c02d04e5 0xb4156438f805a))) (q (q (w 0x16160168584855b 0x23a22f2c02d0bc9 0xb438248e9805a 0x109601684248e0b) (w 0x16fa4a5c02d13d1 0xb40bf45bf805a 0xf3e01683ce82ff 0x12c24a7c02d13cd)) (q (w 0xb41a244b1805a 0x10260168408868b 0x9f2316c02d0c59 0xb4250427d805a) (w 0x123e167848e805b 0x1dca250c6eb0a1d 0x1d1a051c0030146 0x208c2a382a90bba))))) (q (q (q (q (w 0x21243f1888e8a1f 0x1bae3c687c08bbb 0x1eda084c3010211 0x221c3d14773842e) (w 0x4294894f1106 0x136427087b30fd6 0x209226cc02f0972 0x20b41898301142e)) (q (w 0x136c26e84e18fe2 0xbc25c85030002 0x21bc29a85308a53 0x1e8a298c8290e6a) (w 0xe741dd8971129e 0x138c3d984b7030a 0x220c00585310fe2 0xfdc29487eb0a56))) (q (q (w 0x1f9c0b680010706 0x201c01784b90a06 0x2e58684b3091a 0x2c26f87e309b1) (w 0x2e58687e70966 0x400587b50fd1 0x2e017850302da 0x140c3f886cb0f81)) (q (w 0x1ed226cc02f0002 0x136c295452982f2 0x79449b44d989b2 0x212426e87ea8a63) (w 0xbc25c882d126e 0x1f8c3f880010f82 0x147c41589708a6b 0x1f92411c347126e)))) (q (q (q (w 0x7840f187a312ca 0xadc0ba86d89057 0x1a54194832b0562 0x1d1c30a85ff0fde) (w 0x1f444a682411046 0xf8c2418535126e 0xbc25c81eb0a3e 0x5d63e083390002)) (q (w 0x13743d981e30a69 0x1f040ba87eb09b6 0x1f0426c882a82eb 0xade26e87b31252) (w 0x18dc290830715e5 0x51c365882d0c9a 0x43e084b90686 0x22dc3c087710fe2))) (q (q (w 0x29343f7802f0fc6 0x136c26e87b309a6 0xf4c20c432989b2 0x1f3c3f384cb00f2) (w 0xca42a9820912f2 0x1f8c3fa86c5056e 0x1f0401784db1252 0x5d60ba87e50002)) (q (w 0x1e3215bc37d09f1 0x1a5439683299142 0xf8e3a3873b0e7a 0x1f0425c81e50fa2) (w 0x1b2a241c1750fd6 0x13e63f884d98a3e 0x1fac24187b309c6 0x43e0802f02ea))))))) (q (q (q (q (q (q (w 0x1ca425c897482eb 0x5d43f486270fea 0x100a241c02f0002 0x1e8c534887b05ba) (w 0x7ac0f487cf0fca 0x24dc3d981cb03a6 0xbc25c87eb0a62 0xd1c13945318f82)) (q (w 0x244c33e81cb0fca 0x1ed40b681770386 0xecc08981190a2a 0x43c29884ef0f66) (w 0x1e0437887c10906 0x5d43f486270d2e 0x1fba0bbc001005e 0xd742ac87a308a6))) (q (q (w 0x193428185210772 0x5b41998193031e 0x4e4104891306e2 0x44c08c813d060e) (w 0xc043f887b3104a 0xccc4ae4119821e 0x1fba09cc7c106e2 0x140c2908a4d06ba)) (q (w 0xd1c1828a950c9a 0x139c10181390fca 0x1e0435a87c10232 0x1dc431b82450602) (w 0x1fa431381470d2e 0x5dc3f8882d02ea 0x46625c802f0002 0x16e43f784470bf5)))) (q (q (q (w 0xf2432682a90bc6 0x1f209cc57f068e 0x4e44ae83490696 0x1f3c1d981171306) (w 0x9143c087c10232 0x51c34b87710c6e 0x20b40ba87e90c4e 0xbc00081770fe2)) (q (w 0x13643e041178972 0x5dc3f8802f0002 0x82410188248233 0x1fac08b89748273) (w 0x43fa87290232 0x1fa425c8627005e 0x2240dc411782ea 0x118c455846d02f6))) (q (q (w 0x129c25283a90716 0x4663fa87290d8a 0xb8c18886fd0dc5 0x127c1c488f510ee) (w 0x9b43f3811909d6 0x1db43fa87cf06be 0x1dc431b82450f26 0x20b430f860d0d2e)) (q (w 0x4dc25c802f1612 0x13b457b84dd0fd2 0x4664c183d9022e 0x1d3434285bd0b19) (w 0x159c19d864d0dfa 0x1e0424f83a910ee 0x1a5c3b88637048a 0x20b4182861f0c1a))))) (q (q (q (q (w 0x1fa209ec4b9005e 0x4f44ba41759082 0x1fa408c87e502ea 0x187c3fa872909ba) (w 0x46625c802f1612 0x17840ea8141036d 0xb243f787a312be 0x19341ba876f15a6)) (q (w 0xdc4199834d141e 0x4643d98825042a 0x1dc43c086c50c6e 0x1a5c3fa83010d3a) (w 0x18ac30f860d105a 0x1f3c08b802f0972 0x1ca44ba41199612 0xe6c09ec6270fea))) (q (q (w 0x1fc426d84ef0fd2 0xbc25c8b090232 0x143434341198f9e 0x47c1e786ab09f6) (w 0x210447a801301ce 0x4dc0d7846912ea 0x260c1ec84dd0fd2 0x1db43fa87350e52)) (q (w 0x2bdc44887e70f26 0x18dc2c3881f09da 0x434b8771028e 0x226c25c802f03fa) (w 0x46408b898d0fde 0x3b208fc4ef0fe2 0x1da076c38307e6 0x704142804f018a)))) (q (q (q (w 0x1f9a03bc1a70352 0x220c3e289ff1202 0x43c089807702da 0x1cd420584a50026) (w 0x1fa441484690e52 0x134c24887f10fc6 0x12e41c0847909ca 0x47c3d98001005e)) (q (w 0x46408b81fd0ab2 0x4c409e87e880ef 0x2a743f640c5821e 0x1fa431387971296) (w 0x7c3ee82b3030a 0x107c0e380a9003a 0x29343f7884d0f46 0x156403b888d0fce))) (q (q (w 0x7f40008883018a 0x12e40178119022e 0x20142ac807701da 0x47c08b811903fa) (w 0x201c3a884e0803b 0x12e408f801d0a06 0x4640fe8001005e 0x11c3e2401d822e)) (q (w 0x117c1dd84b6803f 0xe4403c8289021e 0xfdc44480b5119a 0x1cb42718a6707d6) (w 0x1d1c39d87e91076 0x12e43c885470c4e 0x400e87eb005e 0x1de40385030f9e)))))) (q (q (q (q (q (w 0x1ecc3f2831f06e1 0x25c2062c1d903be 0xbc25c879100ee 0x140c000801d0fd6) (w 0x2b4c019895280ef 0x1e8c0d1834d141e 0x77406287b30fca 0x45c03b81d903be)) (q (w 0x201c3e7801d0fd6 0xd0419e807c80ef 0x20b41898637048a 0x1fc401784b9028e) (w 0x7640ef807d8fc6 0x1f8c34b87910ee2 0xbc25c850300ee 0x1f3c000801d0fd6))) (q (q (w 0x1e440ec807c80ef 0x1dc400e87eb0972 0xbc00087e30d2e 0x3163b7837480fb) (w 0x161c2de82e30c0d 0x3143f78af3103e 0xdc4199834d0c9a 0x18dc18082450002)) (q (w 0x51c416851b0a2e 0x45c25c87e500fa 0x1dc43f8801d0fd6 0x1e4c3b686970f02) (w 0x1f6000802f0fc6 0xe342af88310fd1 0x1c2c383847d10ee 0x195419b86cd0d1a)))) (q (q (q (w 0x262c2f387ed0fce 0x1cec37887ef103e 0xf7c3fa87290d2e 0x743f587e30f22) (w 0xc141d684b9005e 0x3163f886350616 0x1dc43f8860d0c6d 0xbc3f186970972)) (q (w 0xcdc121888e81db 0x18442db86350e0e 0x1a342c441198c1e 0x17e208fc01d0fd6) (w 0x47c19b86b30552 0x1ee4182830b018a 0x3b42bf83ad0232 0x20743c8841f07be))) (q (q (w 0x1bc439d807d03be 0x12e43f887e30d2e 0x400e87eb005e 0x283c230407d8f9e) (w 0x7c43e787e505ae 0x72c53440c583b2 0x466395870281db 0x4ac40383b50969)) (q (w 0x221c30988ee823f 0x364034890c8283 0x2a5c44141758382 0x5ee00e89d282ef) (w 0x1f3c0e789650f45 0x1e320c7c7c102f6 0x1b4c3c087350d2a 0x40c9c6970fea))))) (q (q (q (q (w 0x12e02587ee8347 0x240c4c981b7859a 0x27c2fb887c8373 0x267c06d8287013a) (w 0xc543818ad300e6 0x227c42140738372 0x1f4c44280ed02be 0x72c11582d3133e)) (q (w 0x7a43d181e50f66 0x36e3e081d30f9e 0x36c38188f11205 0x1d6c0e380f501de) (w 0x72c54b890d0012 0x7a43d181e50f66 0x1f043f581d30f9e 0x217431387e881b7))) (q (q (w 0x68c06d809101df 0x1e8c0e987cf00e6 0x1fac0f287b303d2 0x36e0e587c1031e) (w 0x1f8a077c0cd01dd 0x1f3c07780f581da 0x1ecc0f487a303a6 0x13e2077c7c103ca)) (q (w 0x7943d9800101da 0xbec1b842038fd6 0x2b4c069870302d6 0x100c25c820305a6) (w 0x1f9c3f785c901de 0x1e8c06d843908a2 0x1fac0f281e90f66 0x72c0008381031e)))) (q (q (q (w 0x5b43da40db8f82 0x7140dc87e901df 0xb4c066870310ba 0x72c3f5851f0002) (w 0x172c33887e6831f 0x111442842438b92 0x80c12187ef0a3a 0xdd4230870304f6)) (q (w 0x80a0c7c1cb031e 0xa1c2fb87ef0486 0xdd4230870304f6 0x63e3e0818f0396) (w 0xb4c38181b90325 0x63e3e08001031e 0xbf43f181170c89 0xb4c569870306e2))) (q (q (w 0x8640c780f50396 0x72c39886e081eb 0x3d43d981e50fd6 0x1c143ee418f8f82) (w 0xaa456982cd05ce 0x107c3f88843031e 0x1cc423c84d30fde 0x21343ab85590aae)) (q (w 0x3d43d981e50fd6 0x3d63e081cb0002 0x1ecc3f589830a81 0x3d43d181e103d2) (w 0x1e8a06dc0db0f82 0x73c3d987eb0432 0x36c3e781cd03a6 0x3d629580db8f82))))))))) (q (q (q (q (q (q (q (q (w 0x63e53480d310a9 0xb4c069870302d5 0x6e619983128327 0x63c3f8819308c2) (w 0x114c24a87ef0b92 0x410d89830706 0x1f9c32485030396 0xdd40af80de831f)) (q (w 0x185c211870483cb 0x1c343ee83330c9e 0x2b4c16687ef05ce 0x1e040f282a905ba) (w 0x226c27786970fe2 0xfbc1fb89d300e6 0x11ec36487e7031e 0x72c000813703ea))) (q (q (w 0x150c06d850306be 0x1ce05b80f5035e 0x1fa209bc17b01e9 0x4bc1fa417b8a52) (w 0x241c04b800902f6 0x1f9c3f7803b0b92 0x23542218453045a 0x140c000871b125a)) (q (w 0x4dc03980f501b6 0xee3e081cb127e 0x114c3f785c90625 0x140c000852f13a2) (w 0xccc09b80f501b6 0x72c01d87f108c2 0x3d40e5847b0fce 0x107c3f187048077)))) (q (q (q (w 0x4297847913a2 0x4dc07a80db0396 0xb9c16e87ef0552 0xec16687dd15a6) (w 0xc483417b8fe2 0x1c6c33480cd0cca 0x4dc01d8ad302f6 0xee07a81cb00e6)) (q (w 0xf0401c84c70dd9 0x13bc18f855b118a 0x172c3da40738e96 0x1dbc16187ef0fba) (w 0x4de06d85030002 0x43f782430f69 0x5ee02c816d0fd2 0x216c3f385d10f69))) (q (q (w 0x4dc15187dd02f6 0xe446283150e06 0x140c000880706b6 0x4a40e58a0d0fd2) (w 0x2434358805902da 0x1e8c0f087b3162e 0x36c07a85710076 0x742ad40398f82)) (q (w 0x72c07a803900b3 0x72c02c80f48073 0xf741c38a0480b3 0x1c7c445863f081e) (w 0x174c34b87f50f02 0x218c3f3859f0ba2 0x24340928129014a 0x423984791216))))) (q (q (q (q (w 0x99c20f80790a06 0xd6c26388c50e06 0x1fa402c88070072 0x7843d980731086) (w 0x36c07a803b0f46 0x217a039c1cb0f82 0x1cc24b812b021a 0xd6c26388c5062a)) (q (w 0x1ecc01c8059100e 0x72c01d87a303c2 0xe607a87c101b6 0xda418f86cb0fe1) (w 0x12543f781930b92 0x190c4a884530fce 0x72c00084dd0ab6 0x5c43da403b8a06))) (q (q (w 0x114c3f387ef0b92 0x1fa428180010886 0x1ecc0e787a30076 0x3d406d855b039a) (w 0xe43e787c10396 0xd8201cc0f5003a 0x1a5c2b186f10552 0x55c0ad815f0892)) (q (w 0x401788071136 0x1a5a01dc3010432 0x219437887e90c4e 0x415480d306c2) (w 0x86423984950602 0x156c22987ef0b92 0x11ec3f383470076 0x7443e781e30f66)))) (q (q (q (w 0x1fac0f387a30396 0x1f0401c87e503d6 0x35c028895480b3 0x864485890d0122) (w 0x78c3d9803b08e6 0x72c0e887cf068e 0x7ac3f581e70f46 0x1643e080390fca)) (q (w 0x131c0aa8b1680a3 0xec2ad80510066 0x1f3c0f187b3068e 0x79c3d181cb03a2) (w 0xe43f281eb0fd6 0x1724077403b8f82 0x131c3f487ef15c2 0x121c4e8889f08a6))) (q (q (w 0x8642818001091a 0x7443e7847b0fce 0xcc0f587eb0396 0x78c3d981e70f46) (w 0x1463e080390fca 0x72c028801d08e5 0xe43f281eb0fd6 0x2a040b040518f82)) (q (w 0x24404b890d0012 0x1e8c0f187b30396 0x1f940e887cf03ce 0x14401d87c10072) (w 0x201c1b1895080b3 0x1cc22480d880e7 0x86401d805100b2 0x79c3f587b30f46)))))) (q (q (q (q (q (w 0xe43f281eb03c6 0x157201cc1cb0f82 0x2b4a01dc98307ae 0x24342d787e50d4a) (w 0x14601c81cb02c2 0x65c56981750829 0x1a401d8051020a 0x72c06c80dd00e2)) (q (w 0x27942d740518072 0x4041bb80090fca 0x1a40e5819d032e 0x16bc4ca40598072) (w 0x72c02c8161121a 0x1ce068803900d2 0x1cc4c1894912a1 0x1ce01c81cb07e6))) (q (q (w 0x1f942d786c31219 0x584403861d1422 0x25e01c81cb02d6 0x1f942d781771355) (w 0x1a8404b810515a6 0x72c028807301ae 0x16ac50740518072 0x16bc3f2809786ee)) (q (w 0x144066810113fa 0x3360e580390d42 0x3342a288df02c1 0x14401c81cb00e6) (w 0x3361f0898280e7 0x72c06f8a1113e9 0x30c04b40d18072 0x3342d787e501a2)))) (q (q (q (w 0xe4486800901e2 0x58400d816b00e6 0x69a04bc0510396 0x244034805300ee) (w 0xe40e5816b012e 0x1a842d7409780a2 0xe456987e50187 0x1c401d8058819b)) (q (w 0x1cc01c81cb01be 0x414066403b812e 0x4044fe803b0072 0xee01c8051012e) (w 0x2b4c50785630359 0xe40e583150636 0xb82028c15b02ae 0x16606b80d908a2))) (q (q (w 0x266c02c82ef13f9 0x1443f288e10b5e 0x135c271881900e2 0x55c01c81cb09ba) (w 0xbd44f540738076 0x61c0e089f5122e 0x30c04bc15b02ae 0x1f9401d80390396)) (q (w 0x3461288a1a819b 0x149447080df035a 0xe40e5836512a2 0x9fc30e40d38702) (w 0x35c06c8059100e 0x34c2d7899b13fa 0xe40e58381019a 0x1f9401d815b02ae))))) (q (q (q (q (w 0x25c4fe81c6819b 0x72c06689830b5e 0x1f9401d81570072 0x6a417980f6812f) (w 0x121430c818712b2 0x55c0e5815b091a 0x23441c140cd8072 0x14fc15487ef019a)) (q (w 0xcec34b86f106c2 0x16bc421899b0fba 0x1c4034898309e2 0xe400087e5012e) (w 0xec0ab802f0602 0x1bc028407380e6 0xec01c80730e06 0x65c4f2800880a3))) (q (q (w 0x72c48681630202 0x30c01c806900a2 0xe403787030fca 0xbd41a840698076) (w 0xd9429188e1035a 0x16ba039c0390396 0xe41af80730cb2 0x1ce01d814f00d2)) (q (w 0x283c06b88df0349 0x72c18a831b15a6 0x37a04bc14f0072 0x25444fa88e101a2) (w 0x242d780f106ca 0x53c01c81cb121a 0x1a404b87e500e6 0x140c4e040c38076)))) (q (q (q (w 0x1f741b285d10666 0x16bc3f389f5034e 0x24404a80530126 0x72c000801b0186) (w 0x25c3f2814f0072 0x162048c03b00d2 0x220c36a89f504fe 0x25442d7890d0252)) (q (w 0x1cc04880d701b2 0x72c0a780970fca 0x166034803b0072 0x3644a881c70b5d) (w 0x1640b1810700d2 0x1ce01c80510396 0x2544192825101bd 0x1cc4fe85af06ca))) (q (q (w 0x5a4034803b06be 0x1640b18101020e 0x14601c80510396 0x1443f281190075) (w 0x40dc403b8072 0x2402a81aa80a3 0x69408381010706 0x14202ac0390396)) (q (w 0x16bc2fb87ef0486 0xa1c13d8a0f0fca 0x1fac01c850900aa 0x174402840558fe2) (w 0x27404f87dd0fce 0xd3428187e50b5e 0x8b408289f5034e 0x1fc401c81cb00aa))))))) (q (q (q (q (q (q (w 0x283c08c837680a3 0x14444185af0fca 0xc401a80390396 0x30406480cb0066) (w 0x220c45640358076 0x3b43f285af13fa 0xc401c81cb006a 0xe4350803b0192)) (q (w 0x1463508038806b 0x1f942d788830389 0xc401c81cb141e 0x14401a803b0066) (w 0x5342f4890c8067 0xe40e588830382 0xcc01a803b0062 0x1f940aa83708063))) (q (q (w 0x72c02880310b5e 0x59201ac03b0066 0x16bc3f280770232 0xe401a80510062) (w 0x2b4c1bb40358396 0xe40e5810502b2 0x1bc06782ec80ab 0x1f9402a8035035a)) (q (w 0x14401980310b5e 0xc601c81cb0076 0x1dfc129890d02c1 0x742ab40338b52) (w 0xcc3e781dd0fd6 0xe40e58371141e 0x1faa019c0310f46 0x2aa43e781dd0d9e)))) (q (q (q (w 0xd3c0d6828100ea 0xe40e580330e06 0x1502019c0310f46 0xd60f987eb003a) (w 0x1e8c01987e511fe 0x1bc437740338062 0x172418086270d2e 0xafc3f3816b0fd2)) (q (w 0x15a421d83c110d6 0x263457b87ef09da 0x1f9447f81f30fd6 0x1e8c01c81cb0002) (w 0x290201dc0330062 0x1fa41bc8511097a 0xe543f18147105a 0x1f74159866f0fda))) (q (q (w 0xc0438187f10f8e 0x17241e0816b10aa 0x43f7845908ae 0x1e8c01d80390396) (w 0xfbc403841f0062 0x1c0a028c7e70066 0x11541e0816b1186 0xe40e58051131a)) (q (w 0xfbc403803b0062 0x1dbc2d440518066 0x1f3c35288c3045a 0x72c42d87eb03ba) (w 0xdfc22e40558072 0x1e8c403805507de 0xc401c805114d6 0x86a028c03b0066))))) (q (q (q (q (w 0x229400440558a4a 0x72c02cc5a31106 0x1fac0ee87cf118e 0x1e8c019805100aa) (w 0x1a601d80390062 0x1fc431483550fd9 0x16a416c823d0fde 0x13c2e881a5141e)) (q (w 0x2043ee885f00f2 0x72c00086d50312 0x10ac0ee87cf0a06 0x1543f580690fce) (w 0xe4019803b00a2 0x58a037c0310f46 0x70c0e380150016 0x1a4037890d0012))) (q (q (w 0x1fac0ee87cf118e 0xcc01d805100aa 0xc43d180390396 0x1e9452387e88017) (w 0x3e433787eb0fda 0x1dbc3f885570fde 0x2aa418f815b0552 0x414018800106e2)) (q (w 0x2457f87dd0ba2 0x66c0cc87e70202 0x24340e581c30016 0xd43f240158072) (w 0x24340e1819b002a 0x2c01887a30396 0x13143f840158072 0x155c281833b0626)))) (q (q (q (w 0x1e8c00081f30fd6 0x1b543ee85d10062 0x2c0e1814f02a2 0xce01c81890396) (w 0xc843138147065d 0x1fac3f786290fda 0xccc507854105b2 0x1f941b888c506ea)) (q (w 0x5340a8814f0066 0x21c2e881c310be 0x5436a81890fba 0x1e8c01c81cb0002) (w 0x563f3800b0062 0x17c0c183cb0821 0x8b439987c70166 0x140c0d0819f0336))) (q (q (w 0x4140e5855706b6 0x172447f82890016 0x1fac4c687ef085a 0xe400a87cf03ba) (w 0x7401887a30fce 0x543e781dd0fd6 0x126a019c0310f46 0x9c11782990dbe)) (q (w 0x1fc43ee80b30566 0x1c0c18f814f0f8e 0x2bdc1b883b50782 0x42ab855b0342) (w 0x172447f82890396 0x7743f5898d0fde 0x1e8c3f380150f9e 0x40401980090062)))))) (q (q (q (q (q (w 0x1fac00e80390016 0x1e8c00a87cf03ba 0x72c2ac40158062 0xe40058107111a) (w 0x215c57b4027802a 0x41c0e5888d004e 0x9e00a80390016 0x1fac0ee80590f9d)) (q (w 0x2c0808015004e 0xe40e580310f46 0x156c1de86568017 0x72c01c8015803a) (w 0x75444087e4804f 0xc600587b303ae 0x1fbc2e481b91289 0x10ec22687e50fce))) (q (q (w 0x1e8c2818af703da 0x1a0c2ab855b0fe2 0x401887cf004e 0x2c3d980390396) (w 0x6e45544027803a 0x7540f687cf0fca 0x113c3f387a30b92 0x156c2818af70876)) (q (w 0xe40e580010aae 0x743f8800b0f66 0x114c2ad4031804e 0xd62b785568067) (w 0x283a01dc0390396 0x7b43f28aa911aa 0xe40e586830f46 0x1e8a028c00b0f66)))) (q (q (q (w 0x1443e781d506ca 0x9c01d87ef0062 0x1ecc01c81cb003a 0x142434740278016) (w 0xdd43f883330602 0x1e8c56980c5128a 0x1fac0f881ef0fca 0x1ecc01c81cb004e)) (q (w 0xd3455440278016 0x7c40ec87e50f9e 0x9c00587b30072 0x1f3c34187a28063) (w 0x24fc3f281d703da 0x72c01887eb003a 0x9c00587b30072 0x1fac00e86828063))) (q (q (w 0x7b40f887cf0f46 0x2c3d9803903ae 0x295c0b9882c8077 0x11343f387ef0b92) (w 0x155c2ad8af70876 0x1fc4180800b0002 0xe41a68371062e 0x9c01d87e50396)) (q (w 0x6dc4164051803a 0x7bc26887a30df2 0xc5c3f880510fd6 0x1f941a683710602) (w 0x72c00080310076 0x8a400587b30072 0x84c33f400b804e 0x1f3c1d9814a804f))))) (q (q (q (q (w 0x7401340318016 0xecc03c854a804f 0x209419d81ba8073 0x220a01dc00b0fca) (w 0x4f408781c31202 0x7f400081730fd2 0xcec48240318062 0x2cb441c40518016)) (q (w 0x10ec5974055842a 0x85402a8af70a4a 0x146000805080ab 0xc402a87e5104a) (w 0x1cb42e288088063 0xec1b586f100f2 0x10ec2ad81fd0f9e 0x4005850315ee))) (q (q (w 0x16641287e5005e 0x249c08789bd0765 0x1fb437886bd00d3 0x1f3c15f85c70faa) (w 0x24543f281fd0fde 0x1e8c00588390aae 0x1be0178001004e 0x16421d82150ab5)) (q (w 0x166017806f15ee 0xc602c87e30061 0x4f202cc8830381 0x220c09887e902e6) (w 0x1e40e381c5021e 0x251c3f785c90002 0x2bdc21d87e70a46 0x1be0fe855b0aae)))) (q (q (q (w 0x27642528113079d 0x1fa40b9838b0c52 0x103c20687290f66 0x172400087f50e3e) (w 0x107c01387a314ae 0x148c4a387ef074a 0x155c57b843b0fce 0x1be03781fd0ab6)) (q (w 0x1e404381bf0fb9 0x23d407583ce80e7 0x18a41c584690f6a 0x1fa4039840d081e) (w 0x1bc38f876d023e 0x17243f187f50f26 0xe9421d87ef0fce 0x2bdc291841f128e))) (q (q (w 0x42ab855b0a06 0x1fc401387a303fa 0x560fe8015003a 0x103c3f48385145d) (w 0x12641448057085a 0x155c3d185230e86 0x7400a87cf004e 0xdd202bc7ef0b8e)) (q (w 0xfec43f83990552 0x1f9a037c0b70fde 0x16043ae806f14e2 0x1a5c3b882470602) (w 0x1be3f785c70002 0x51c03780270f45 0x1c7c00e80570fe2 0x1fbc4b880010cd6)))))))) (q (q (q (q (q (q (w 0x1df43d140578fda 0x15c10a82130fca 0x171c4b880150f9e 0x17b202bc7ed0fde) (w 0x223c3ae83011266 0x8ea037c6970bba 0x1b1438f8555083e 0x17342a587f50766)) (q (w 0x2c48a87e70512 0x246a039c7a30f9e 0x235a03ac00b010a 0x1d43f389250072) (w 0x246a01cc7cf0016 0xe203ac00b0512 0x1f3c3fa87350b8a 0x248a01cc7a312e2))) (q (q (w 0x166c21e82a90b72 0xe42e687e70062 0x1f94039850315ee 0x40058215041e) (w 0x25c43f6801d002a 0x15c01a8057004e 0x9c03a4035803a 0xe600a80010f9e)) (q (w 0x83c15f800b00dd 0x441c85570fca 0x110c3d1841f003a 0x10ec57b84410fde) (w 0xdc01840578072 0x742ad8af9041e 0xe402b8031806a 0xc042bf8678806f)))) (q (q (q (w 0x1fbc3228641057e 0x27743ac86e50912 0xe64dc841f0016 0x15e35e87170475) (w 0x1be2bf85910731 0x191c039c30108e1 0x15c378875d00de 0x107c3f280390fce)) (q (w 0x48c4dc87a31072 0x1f8c31387e9004e 0x43e7800b006e 0xde01a801d002a) (w 0xec00580730525 0x1af405a40398fca 0x48c41c80390de2 0xd400e80010016))) (q (q (w 0x543e780270512 0x1f9c2e487ef131a 0x20e401c403b806e 0x263401a801d0002) (w 0xe601b85c90fde 0xe453681731339 0xecc05886bd0de2 0x26343d9803b0fd2)) (q (w 0xd400e80010016 0x1fbc01382890f46 0x1f3c01b87e70b92 0x11040184037802a) (w 0x83c0344031806e 0x43e7800b14e2 0xdc01a801d002a 0xcec32a40158d7a))))) (q (q (q (q (w 0x1e8c10a87e5057e 0x54378802714e2 0x7401b80310fde 0x193200ac0010016) (w 0x1a4a013c6f31142 0x22fc1bf40318a12 0x299c3f44035934e 0xe3201bc6270fc6)) (q (w 0xe63c1870108d2 0x12e401dc0010e21 0x743f5802f0016 0x14f403e4037806e) (w 0x7415b81170416 0x10fc07f4057806e 0xea034c9710702 0xbc00584b90fc6))) (q (q (w 0x1c42039c01d0fd6 0x1fac017800b0972 0x14e42074075803a 0x1cec04386df0e2e) (w 0x112c25187a30e8e 0x1f9c15489df083e 0x1ff41f683f10b82 0xbc00584b90fde)) (q (w 0x1f7401b801d0fd6 0x1fa44b8862500e6 0x20fa03bc0750c4e 0x8bc11c8299110e) (w 0x9244a0857f0af6 0xfec3ee82a901aa 0x262c3a386df0852 0x2a74145407d8016)))) (q (q (q (w 0x50406b87e5049a 0x2c03c883f03f2 0x2a6a040c42907f6 0x166414587e5141e) (w 0x2c25c857f0786 0x8441b940858ba6 0xac43f28355141e 0x2042bd822f0532)) (q (w 0x1b7c3ee837d00fa 0xfcc005898b0e8e 0x20fc0fc805880fb 0x255c1ce840f00f2) (w 0x1164042807d070a 0x1f7401b8117005e 0x189c3f484e312e2 0xfec2e9807300ea))) (q (q (w 0x262c39d87170852 0x2c03b801d0fd6 0x9342bd40598972 0x37a03ec3bb01b2) (w 0xe142bd8a45049a 0x1f603e80790cee 0x1f3c41f82b10021 0x1f410881f90fca)) (q (w 0xdf40178071010a 0x262c3a3842907f6 0x8fa008c4b90016 0x16f402080670d32) (w 0x2ec05e853b0762 0x19ec15988dd010e 0x234c02c80110f46 0x1d0436f86a30e2e)))))) (q (q (q (q (q (w 0x10a44c587470e76 0x634017800b0972 0xf6400e87eb022e 0x138c31587dd006e) (w 0x1dc03986270fd2 0x20d2008c07512e2 0x1d1c2bf86df1322 0x1e8c296867b0566)) (q (w 0x12e44e1806900f2 0x743f5802f0016 0x25c43ee80370702 0x1dc03a86270fd2) (w 0x10400887e68083 0xb441f840118002 0x22ac36387c48083 0x60c1d380130236))) (q (q (w 0x210409e891b0a0a 0x1ef441787271176 0x1fa431387910f26 0x1fac017800b0972) (w 0x401b83d9003a 0x20443f340138f9e 0x1e403d80890f46 0x23a02cc00b1236)) (q (w 0x1a2c33e84250d3e 0x141408a811100b2 0x1e44417891b0296 0x9ac12f40678016) (w 0xe44301832b0662 0x1cb434486db0a12 0x1d1c39d81110d2a 0x1fbc214898b0f36)))) (q (q (q (w 0xa2404580890082 0x2c03c89c30fce 0x19c4b881830702 0x1f3c00984e30f66) (w 0x1fac01b828d0002 0x4425c802f003a 0x1af439d89348027 0x2c25c8013016a)) (q (w 0x4e3e7801d0fd6 0x107c02b84190511 0x1f3c48d8079105e 0x4c3f1801d0fd6) (w 0x2c01784b90002 0x1a7c258867c8083 0x15c02087a30796 0x52c02c8505001a))) (q (q (w 0x1f8c3c8882f1236 0x2c25c87cf0026 0xdc00e87eb005e 0x2bfc44140138002) (w 0x13cc15b878f03ee 0x253c1ce89708083 0x7e455787a3096e 0x4c449581c70fce)) (q (w 0xbc25c80050152 0x138c3d980010fd6 0xdc00880130082 0x17a02bc117003a) (w 0x15d403685b30b62 0x72409784ad0012 0xae413b80be80b3 0xafc2f583a906ce))))) (q (q (q (w 0x103c1f887ef0732 0x1bc02c8079053a 0x1bec38b88d3107a 0x128c3a3873b0e82) (w 0x25c42ef87e70856 0xbc00584b90c4a 0x18ac00083810fd6 0x4402084e30f66)) (q (w 0x15c441801d006e 0x7ec3f281f90f46 0x26202cc013022e 0x24443f381c9095a) (w 0x164417894f083e 0x2c25c81f90f46 0x414687eb005e 0x4402084e30f66))) (w 0x15c441801d006e 0x20c1170026 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,63),(5,33),(8,1777838),(9,1777822),(10,1843357),(14,1843417),(15,1558293301570953227),(16,10470252679),(18,36574396805331821160529952),(19,176479401771068),(20,111612175630478),(21,1049437680969285774),(22,3164412460568345017231736471543830),(23,1777775),(24,4353927050686148100128),(25,1085491219751239825),(26,1121528813937467609),(27,1777868),(28,6936876269129330122141329437343816),(29,531485235679526944),(30,4219253764885110528232711839694874),(31,8457992609266242375713876269547537),(32,14564384929),(36,1121528813870252205),(37,16107552879),(40,64878568546360),(42,1013428127551463581),(43,14564384903),(46,1085491219147350155),(48,96767426256942),(49,15637995687),(50,35667481079684817737744413),(53,4058720593212873113631),(65,86440483710397902728937489),(70,35666226543444224330948634),(77,968388282986668167),(81,126455582548107),(85,932332544376094855),(90,157232310509582),(92,190773388345404),(99,12766119794734088814618),(113,869295895300268189),(114,1121528813869990061),(125,1013406134097330321),(126,936862533691826311),(129,25502359581),(132,1085473624812920889),(133,3813538712263556332951467646402699),(139,1777820),(144,3172948079714691530758),(145,1040455223813529757),(147,118207768879242),(156,1117016413451837497),(157,1121528812326428718),(158,495444343361355798),(159,4353927047936161054746),(162,1121528813870317779),(163,2031733),(164,1040428282691068039),(165,531485231316983830),(174,1873603008706560110),(185,136353804386393),(191,6490532018673301534517907301801990),(194,14429577351),(200,869291496649851040),(209,7919747101),(216,2393596706336702092157583566028831),(217,10551816850933027127318),(218,10551816850933027127310),(221,11806208975238779568160),(222,616564265231064832138430349344),(237,711652313672458273),(269,1013424279059439769),(272,304929558669131933395574768967812839014544),(273,596754805238559823592804253838),(274,222104838832168),(280,31131758528153741401669642),(281,1040449725315334286),(293,7121276475151517802656),(295,15089576277628300705802),(298,1013429227600076998),(300,70427898814747242390536340),(312,47189460052425859396275059923991371802),(313,960756330244649057171437748256),(314,172630640795674),(316,869298094256513184),(318,114859759901112006355722272),(321,62569364446896191171780767),(324,113259361591311),(328,531460493312000031),(329,1121528813870317752),(330,114852233012468613651243080),(333,71335109796399563205386415),(335,8486335536606225973407),(336,1035924683063926952),(342,292187097129745125778911395865),(346,960738189015429097558074720273),(350,1837521980254421017),(352,33851841631294956146851856),(354,96218878451854),(367,7084382987553988771984),(373,13825335399),(375,968361891486474387),(376,1918682085339187970058),(379,544756790485752738703819907216),(388,1085491219214500000),(391,8855148803289835233310),(393,544996034225881148),(398,9187523502581048737944),(400,1121523315305160857),(401,12323321318042336092174),(404,229271396630557),(405,172627352502298),(406,172627352436762),(408,172626681348122),(415,1121523863517569184),(418,19647332235245232813506586),(426,136904701386921),(427,11806564761258609205280),(428,4353927050682926620701),(437,292764764252397582),(438,2398292919408732020750),(439,864778000343892001),(445,9187347839653445312657),(455,5829873753712656613418),(456,190221686292511),(464,7674777888649368551563),(465,1049465171377447046),(469,596749969571972167598108016696),(473,117658348617751),(475,96718529974004235079254033),(478,16711819465),(479,75264524651106718908276895),(482,455612715245090992391564951686),(483,8892123369431062618246),(486,1008893188151312417),(488,7018560560292899092697763843137555),(493,35667370399219275968806938),(497,2891805),(499,85221950218374),(500,113813212414094),(502,9187564043225576104141),(504,1121528813870227632),(508,8301976199303757439023),(510,1085466477988216974),(511,33551270577030857826230298),(514,299617157098822182934153723936),(515,1085495067438088337),(516,35667370399220925437820957),(521,414376247842562070),(530,1010194739427269524693165801497),(531,8892344074404871397580),(538,596758434082319724361089867919),(543,116562259992721),(552,132505379938449),(557,1008923428546789520),(562,531485233196187674),(565,869290946692620441),(568,175926222979104),(570,136903359135890),(575,1121523315305357481),(583,9187564043224099520687),(585,1121502422235340957),(590,208914994700348),(592,50583038214173),(593,1585320401054597152),(596,968380033428209799),(613,1288047087694618638),(615,240186966941153587736965496846),(628,65289705754905495026737299),(632,136903761952921),(635,74961702814824861019668632),(638,190221686292506),(639,190221686226970),(640,190229135499290),(647,29079742750146929419105614792310915098),(652,869298092712796206),(665,100949106403997718168330257),(667,436893146467786774),(675,1585320401323098144),(676,1585320401323032608),(677,35667370241568547918757902),(678,1121528811319795872),(679,1013430876934512799),(680,75264524470943490950553757),(688,1013406134097363089),(693,111829992268433180697706567),(694,8707912668511236317354),(697,1278045),(699,222657614946376),(700,8744801653059095150758),(702,1040455773166624934),(705,36573880323514957748928556),(706,35667112000675510080503825),(709,12987052816778052313120),(711,1040455772629491847),(714,1085494517749383337),(715,4132561616001103700008),(718,1121528812863619241),(721,932333094467477639),(722,132505111232683),(723,7932820615057198104710),(733,132502896615590),(735,517276387585534503689617674246198225223697),(746,2878034390303264333830),(748,34156250018197383122657312),(749,2454463750046856939858572935102496),(754,292188005484474454112232521760),(759,8892267506061763010702),(760,1121528812729393357),(766,7986634781),(772,788217906391629969),(784,29319845682382777547440145),(790,8892267432936789508125),(791,1121530463808970936),(792,1121530462734917785),(793,4132561606655254822952),(795,13872496543863466164312),(796,13872496543863466164280),(797,968361891486474385),(798,531485233196122138),(801,1013428677307007121),(805,208914994790492),(806,208914994790460),(807,208914994659388),(808,208914457788476),(809,172627688046623),(812,716158662683582609),(814,7637740264422145867910),(815,194069976989770),(816,1035941176878686272),(817,531485231316983822),(819,233104384835646),(822,14352854936433725718545),(823,36574175471417937138941999),(825,12987052816778656350240),(826,8120844317),(830,213856219643910),(832,188029843734615),(834,213308745809960),(836,222652312666118),(838,224853617901608),(840,35062427729942610385960992),(841,35667370399227523514220576),(842,3547451),(843,227057070882878),(845,35062243262501873021878301),(851,8892344072205310877849),(852,16107036719),(854,190222021836829),(855,34155733486839824835149850),(856,14832705692),(859,3416349),(860,3514653),(861,3547421),(862,3383583),(866,3514655),(869,544996034225881117),(872,1049465168827113642),(873,237502431346750),(874,788217906391654539),(875,1008893188419747873),(876,1918668573440794230794),(878,1085494517682487497),(879,3547439),(880,9150454352055782047896),(883,3383611),(884,3416379),(885,208930431516828),(891,1121528813467697312),(893,3547457),(895,1837521980254511180),(897,106115288629401),(900,414371849796050966),(903,4353940543891501867040),(905,3099404326940615180298),(906,15827837887833084313622),(908,3579082725450198679581),(910,3481935),(911,3514703),(912,15033663581),(913,3383639),(914,896312544523829383),(915,3449175),(916,3514711),(918,3383643),(919,369335853522345998),(922,3514715),(924,62265509529863919625838624),(927,4464548965585007378464),(930,113812742463627),(932,436897547869749277),(935,869290946692645017),(937,33853944681715447718035462),(938,111612242813070),(943,123709823778905),(944,783720904639381663),(945,1035924132972314758),(946,1085495068646301872),(947,531486882799149088),(948,3383667),(949,72846082531392026856136735),(950,3449203),(953,869295894897565841),(954,1121502421899903136),(955,1842020078430904330),(956,1121528813870391503),(957,1288142746280001567),(962,7464540824947335808532202278879280),(964,932341891634348167),(966,208930431516701),(968,35667370399227524051091488),(969,230905361580094),(970,851275998561566879),(971,463919145969901630),(972,79169199677487),(974,1121515067424448672),(975,3579082729849385910298),(976,65288783368158364753363089),(979,8264825944947636297751),(980,4564077006535383658608659358941318),(982,190221350330397),(983,1819489987679584296),(984,7785299997),(987,869295894897623185),(991,1414217154882404402),(993,16108011631),(994,190221350682650),(996,12323352843239727611918),(997,708174245141582772754098946070),(1002,96723215838813775563456544),(1004,114860718447188524023570463),(1007,131956832059503),(1008,131956831797359),(1009,2031735),(1017,86441110980777694820778001),(1018,235303408091198),(1019,16107815023),(1020,1085494517749522601),(1021,1121523864255864985),(1022,136904834941030),(1024,103915929821352),(1025,436882151351509006),(1029,968358042658816138),(1030,190229135417370),(1031,35667370255095841421656096),(1033,3449209),(1034,3088705),(1035,4353927047937503248410),(1037,35667370241568547918790678),(1040,83022926962826),(1042,136352327991353),(1043,126457662529583),(1044,235303609417790),(1047,35667370399225324490965024),(1048,9150666051479267893455),(1049,113812742217867),(1051,977397681265098894),(1052,1013430876934512797),(1053,3547423),(1054,1441187618443493401),(1055,113260301246479),(1056,188022394642502),(1058,16644882551),(1059,1008911880251637793),(1060,136349642924089),(1061,1927646201550585903),(1063,118211795427475),(1065,1288047087694618646),(1068,3121505),(1069,1085491219751624864),(1072,932341340871843994),(1075,87420771614766),(1076,79172421034033),(1078,30831187482902893676838944),(1079,3514721),(1080,436893148682518560),(1081,1085473625417785504),(1082,1441187618107924497),(1084,869290946961080462),(1085,932351236409311377),(1089,87421711769734),(1090,869295895233167516),(1094,123709286916303),(1095,35667370255095841153220640),(1097,1441187618644819997),(1098,75264524642039040540418080),(1099,396364598112149526),(1100,1414163271698866205),(1102,136354475982937),(1103,972895731106177177),(1104,3416445),(1105,1121530462063755417),(1107,106114953126063),(1108,932341891634380959),(1111,6774859662702258768415709498835023),(1112,932341340804694166),(1113,1085473625686343855),(1114,8892118861434395500689),(1115,27716927598),(1116,12987016787981905428497),(1117,3416411),(1118,531485233531666461),(1120,1085494517078286505),(1121,1085473624679514269),(1123,87421711753363),(1124,68009899709672679297040544),(1125,4353927050685141352477),(1126,157232310509590),(1127,1035914786183626779),(1131,1085491219147604110),(1132,1080987070167130256),(1133,1040445877024710791),(1137,35062243262501873290510368),(1138,103916265373852),(1139,118208171532426),(1140,522468138336731162),(1141,531485233531715616),(1142,1040428282691182727),(1145,114363102060679),(1146,203417771982898),(1147,190221686292509),(1148,1085473625417785500),(1149,190221686333466),(1150,936862532349649030),(1154,35667370255095841421721632),(1156,190229672329242),(1158,87421443301514),(1159,1085497268072218825),(1160,716150962343518254),(1162,1085491220020134095),(1164,1835101),(1166,1040449725315760270),(1167,105563585773629),(1168,121510599155912),(1169,486439341653360672),(1174,136904298930380),(1175,121510196502728),(1176,136904768684244),(1178,193520556769312),(1180,96218408804491),(1181,15054128484548048707616),(1182,8560329705974331482318),(1183,106115020226720),(1185,118207567044691),(1199,95667175546895),(1205,1085495066498539680),(1206,3099408829990284967942),(1207,127007620407462),(1208,1884279),(1213,1085497268139204777),(1214,1121528813870252208),(1216,869298094524833945),(1217,123709622419609),(1218,132505110650929),(1220,132504104607790),(1222,132506251927705),(1223,1441187618040840209),(1225,1085473625417654417),(1228,2878034390303264292870),(1235,1085495068377948360),(1236,936862535235395729),(1238,118761685926023),(1240,720663361889706122),(1243,75264635363109005894017224),(1245,96768768532615),(1246,1040450275608486038),(1250,1121530463808970968),(1251,8486466158589753491531),(1252,7121271971551621914777),(1254,968370137890807943),(1255,932341340871843987),(1256,123709354016928),(1258,932333094467510411),(1262,1040450275608510671),(1263,1121528814205984976),(1264,86441110967250403264249873),(1273,136902151184556),(1282,4132561611054912176172),(1287,106115557032093),(1294,30830486416546749686562822),(1296,190221014786077),(1297,3039579),(1298,129757808771242),(1303,118761685942470),(1306,15089792453708613804042),(1310,1085495067505336465),(1311,116008611299462),(1322,1085491220020125856),(1324,118761684885527),(1325,116008611340426),(1327,113808983597131),(1328,1040450275608092807),(1331,136903762043084),(1335,136905372664009),(1339,175926222913568),(1342,16443408573),(1347,131955220553809),(1349,932333094467485841),(1354,208915330203708),(1355,87421443252359),(1365,12987016787981905813536),(1370,134702590951592),(1373,927828395126538267),(1376,36573252963067570082480160),(1383,16443449524),(1391,116009685147786),(1394,13825335343),(1395,164378196393990),(1397,1116980128896524377),(1400,968387729405624455),(1402,11806461178467313950752),(1406,1819489987075645487),(1407,788217906391621767),(1425,1085491218744606873),(1426,1121528814205984944)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2394469 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x15c02086d50b4d 0x1060088013022e 0x244448688830391 0x7dc41786d515fe) (w 0x1043f484f50c4e 0x45c017800b0972 0xe041be801d0fd6 0x4c000828d006e)) (q (w 0x1942df40118022 0x2c3f387eb0f46 0x1a543c08343065a 0x5e439b872d0d76) (w 0x1f04234862711ee 0x2a411b82a68027 0xa4c55a89c4806f 0x4a020c2cb058e))) (q (q (w 0x1d3c00887a90e42 0x98c02d82830fba 0xf14078818b1272 0x1dcc1b8888505f6) (w 0x1d3c57f870306ea 0x231c00440138fba 0x457f80130312 0x247a009c7e90fba)) (q (w 0x145447d40578676 0x1bec3c0827c80b3 0x1ec439b872d028e 0x208202cc51500b2) (w 0x197c2a4405b814a 0x19638a87f480bf 0x17a033c0f308ed 0x23cc20e841f0796)))) (q (q (q (w 0x1fac284801b0046 0x17e16787548037 0x117c09983cd0035 0x8340d3406981e6) (w 0x117c48c841280db 0x13c036406f8f9e 0x241ea841d00a6 0x4b403788470dae)) (q (w 0x122c079810f00d2 0x12ac2578a2f090e 0x3cc405404f80ce 0x117c00d405380ce) (w 0x2c07980530266 0x19c257804f1066 0x1fbc45c87ea8037 0x14e39d804f8f46))) (q (q (w 0x1a6187866f0fb5 0x15f2014c0290839 0x76c3ea406d8b62 0x107c00083f90f0a) (w 0x1f5a037c4410886 0x72c01687cb00d2 0x1b1403785571072 0x1a5c3fa86f10eba)) (q (w 0x1b44b889b70fc2 0x28fc09680290fba 0x2234220892f0912 0x107420f843b0886) (w 0x456f8a5b0836 0x19c25784ab021e 0x152a014c01b0a86 0x107403c87cf0d52))))) (q (q (q (q (w 0x1f8c2ab81cb07aa 0x1f744468441090e 0x12bc08783a10002 0x19c255801b0052) (w 0xa425783a0805b 0x54c2ab406980ce 0x1a4446848708ea 0x6c03384ab005a)) (q (w 0x3cc01480030266 0x19c25780290e8a 0x6e3b187dc8007 0xc03383d511cd) (w 0xb602d841c8053 0x11da02dc1f70da9 0xb2033c0f3095e 0xc014806701e6))) (q (q (w 0x12b426b88368007 0x11ac38189c88053 0xb610688c3059e 0x1f3c00585370fd5) (w 0x1a6507898080cf 0x1b63fa871f0f91 0x21ca037c10f00cd 0xc4de40718636)) (q (w 0x1ce533800393ba 0x3944f9407587da 0xa03bc2cf091e 0xb2c152407d89b6) (w 0x21625c827c8103 0x20da047c3391131 0x2461cb800309a6 0x24e04481810369)))) (q (q (q (w 0x28d204ac111049d 0x8d4040409782fa 0x1ffc3f987aa8103 0x2a611382a08133) (w 0x2872058c10f0465 0x12fc021817d001e 0x4f42a5881b00ca 0x19ca007c4690c4e)) (q (w 0x116c49840438982 0x130c251406592fa 0x2de10b837a8167 0xf7402382770ea5) (w 0x65432880e9001a 0x22840d98a2109fe 0x1bcc35e872d0d6e 0x11e00085150de2))) (q (q (w 0xa4205dc1f90c11 0x40ef806b0cb6 0x2fe0008298817b 0x6ca060c001052d) (w 0x40da40c38002 0x32600081ba818b 0x1e42065c0010a95 0x40d840cd8002)) (q (w 0x34600086d2819f 0x1fd2069c0010f25 0x433340d58002 0x366000881a81af) (w 0x20a206dc00113c1 0x447140df8002 0x3a6000879681cb 0x2b02075c00115e9)))))) (q (q (q (q (q (w 0x441740ed8002 0x3ce000869281df 0x203a07ac0010625 0x41ed40f78002) (w 0x3fe00085da81f3 0x1a6a080c0010c41 0x440b41058002 0x44e00081bc821b)) (q (w 0xeda08cc001111d 0x415a411f8002 0x1ae000806a824b 0x133a094c0010d21) (w 0x4482412d8002 0x4de00082728267 0x179209ec0010559 0x404141418002))) (q (q (w 0x53600084248107 0x4fa0a7c0010811 0x41a2413f8002 0x236000808c82a3) (w 0x1b20a9c00107a1 0x4365406d8002 0xc6000803082ab 0x24a0abc0010a1d)) (q (w 0x404c40938002 0x6000800e8133 0xbda007c6f10191 0x23cc47e41598456) (w 0x57e0e9835882b7 0x42a0b0c00b0e71 0x1dac1b74007800e 0x5bc31e410b908e)))) (q (q (q (w 0x59607b87e482c7 0x22da0b4c86901ed 0x2b4578416b8c4a 0x16440208064815b) (w 0x233c2e68aba80cb 0x546330815102e3 0x19720bac0450db1 0x25b20bbc9d50b46)) (q (w 0x54c06784bf0976 0x1b141c480e908d2 0x189406a87350e52 0x21642a440cf8b9a) (w 0x3620bdc64b02a7 0x53404a80cb012e 0x25606a86c50126 0x5ea04bc2db0b29))) (q (q (w 0x2c9420f85b90a12 0xc7430582510b3a 0x1fbc3fe89c50526 0x233404581208197) (w 0x1f72045c093016a 0x15cc07a40938f6e 0x5ee1378632829b 0xa611980290005)) (q (w 0x5f627e8a2311e9 0x1f720c0c79504f1 0x7e431d418785a2 0xcec284813e831b) (w 0x36452c810c831f 0x283c0c48006821b 0xbe44e2400783f6 0xb1c3ee41898526))))) (q (q (q (q (w 0x1f9c07487ec8327 0x3b619d80ec81d3 0x1834436856b1081 0x1424311803b08d2) (w 0x24d439d87690e46 0x11a42848412832b 0x21041d38038832f 0x35406680ef0e52)) (q (w 0x33616180a88073 0x3e43e285d50189 0x189c06a87350d8a 0x66e17587ec8333) (w 0x1bfa0cec4c10329 0xe400080f90eee 0x543d687c08003 0x15cc05c88fa81f3))) (q (q (w 0x2e63f8818300ae 0x19d40cfc0150f81 0x400f86628343 0x35439a87eb0306) (w 0x14a000c7e90c4e 0x57c3e0401f816e 0x100427f40538fd6 0x1b14062850901e6)) (q (w 0x60c3f580f381aa 0x1fac284802482bf 0x963f287f10676 0x6bc0ae88bb02bd) (w 0xbc2012c00b004a 0xe3c09982e30482 0x1ba402b87bf02ca 0x60c046801502ba)))) (q (q (q (w 0x1f940d786630112 0x9600580250fc6 0x1fac0c1850907fd 0x57e00580250113) (w 0x11bc3c5883b0115 0x1f0405c81a10206 0xdaa045c30d002a 0x15c06487c1008e)) (q (w 0x174c04580150306 0x11e0af87e50fe2 0x42c22982d10611 0x6bc0af80470396) (w 0x9601285d10fba 0xa023c0790161 0x11c331408b8022 0x2c63f180478296))) (q (q (w 0x1fa405cc0f90001 0x57445d87e70162 0x942b281af0fc6 0x1c9c34084168163) (w 0x4b436083cb083e 0x11a40c180b50e5e 0x3e60178002816b 0x1eba01ec03d0835)) (q (w 0x1a24092811f066e 0x1d1c03d86fb0cfa 0x107c22280430f46 0x47405a8079007a) (w 0x227444b87eb0236 0x11a40d084690306 0x3e432d87e90fca 0x9405887e70fe2))))))) (q (q (q (q (q (q (w 0x29dc40a8636804b 0x17dc2f982a90afe 0x18da058c60d0c3e 0x1bec4098a77130a) (w 0x16e4326878b0f0e 0x183430f833b0162 0x1fbc00580248163 0x37c39a80f2804b)) (q (w 0x60c3f187f10112 0x53206fc7eb0fce 0x942e4833b002a 0x37e3f380df0fe2) (w 0x1304085c0030fd1 0x11c000411f8972 0x1f8c06f83fb0aca 0x1cb44cc87c4808f))) (q (q (w 0x1fc03d811b0a0e 0x2d444b886d0e76 0xc3f4889d0086 0x1fac3d180110866) (w 0x10e0c183fb0aca 0x10fc3e081070f41 0x225c01e8749021e 0xa43f4889d08d2)) (q (w 0xc0442487eb0022 0x1faa014c1830fc6 0xa4045889d01fe 0x1f743f880430142) (w 0x37c01280470b96 0xe5c12a40298fc6 0xce40cf403d8006 0x2662021c7e302d2)))) (q (q (q (w 0x23343e285130236 0x1bcc35e872d007e 0x21d403f807b0de2 0x1f043f4833906da) (w 0x1e8c00a82bf007a 0x10c2e5818307f6 0x106440687e8807f 0x198c39a80790122)) (q (w 0x682021c18301aa 0x2443f4804788d2 0x10c2e587dd0142 0x943f8803f0886) (w 0x2c01487e301be 0x146c2a440258fca 0xaf449d40298842 0xa601483030d1a))) (q (q (w 0x58a01fcae704bd 0x60c07940438672 0xa5203fc0d50e6a 0xc401d84c9099a) (w 0x22e45b87810a12 0x1cb445087d90ca5 0xcec37886f30dce 0x3ac18586d88123)) (q (w 0x244072804504d2 0x1424401812911d2 0xa4419d860d0306 0x1fac3f88025108a) (w 0x1a2403d80c4816b 0x19b408a811102fe 0x37e11286850582 0x132a079c04505e1))))) (q (q (q (q (w 0x354362804302ea 0x34172803e81ff 0x23c1478269008a 0x1b1402188530996) (w 0xfe068869501aa 0xa44196826901bd 0x1a5406a86c50306 0x23ac120833b01a2)) (q (w 0x22dc378883d08e2 0xfc3e6898d0f76 0x165a022c5d311d6 0x11c407a864d0482) (w 0x1834075833b11d6 0x22dc3788781008a 0x2d42e98025108a 0x9e01380c8808b))) (q (q (w 0x60c13a408f8b72 0x204c31c83af140a 0x1bd424083e50dce 0x11c407280270de2) (w 0x174c422882501da 0x2c2064c33b0c1a 0x5ec0a840df8ebe 0xf9428180df0882)) (q (w 0x1bcc450864d0c9e 0xcec30685d314ee 0xcb207ac30b060a 0x209c0b880c501e6) (w 0x9642d040f3835e 0x14bc358810f092a 0x19343c5883b119a 0x17e425c85b90b82)))) (q (q (q (w 0x183405885f701be 0x41e15483010676 0x3ce41d869501e5 0x1e2c32685970c9d) (w 0x3d4083844101e6 0xcec30685d3035e 0x9405a80450192 0x3ce3f8830b060a)) (q (w 0x9d417185830131 0x5c4195863908a6 0x1af4373881301be 0x1bd428183e5122a) (w 0x9c25c84810de2 0x3cc076847101ca 0x183419d80c9131a 0x21140d780450fe2))) (q (q (w 0x67a013c0b5004a 0x2d442288eb007e 0x9401387c3004a 0x96c47440258fca) (w 0x11605687dc804f 0x43204cc10f0185 0x2b6284803b0972 0x1cec27e89431269)) (q (w 0x142435f86bd1176 0x14dc52f8708816b 0x2c01240c98a12 0x19416f8292804b) (w 0x25f44ef85c114ce 0x4449840658092 0x189c3f4806508b6 0x23aa032c0250b22)))))) (q (q (q (q (q (w 0xe0c1f880df8552 0x882072c3bd08b6 0xd42788acf05fe 0xccc02b86470c5e) (w 0x170408c80f70602 0x1244be89df0552 0x16440d7806501ca 0x299c0c44035804a)) (q (w 0x277c04b85c1045a 0x1bc25940578092 0x107c22884d5028a 0x6bc31387e900ae) (w 0x37c4be4057804a 0x12cc08788cc80cb 0x35436284d5028a 0x1812037c02508a2))) (q (q (w 0x1db44e2860b08d2 0x3bc3d3409781a6 0x25c25c84f10296 0x1bc3f4893d0abe) (w 0x15c032841f0896 0xd60128591006a 0x1cec259872d1211 0x1fa42a4810f0022)) (q (w 0x60c03585090a6e 0xd601a87eb150e 0xd44b88183031d 0x137c53740358fd6) (w 0x1960478b2480af 0x10419d83010c16 0x1060088293138a 0x1ae00a81a30f81)))) (q (q (q (w 0x1ec428a85ff0941 0x74259845f00df 0x189c3f480150f82 0x22ec194408f80d6) (w 0x43c46686bf0dd2 0x23e00a87c1011e 0xa2204bc0b70f65 0x1f8c03f40b78a32)) (q (w 0x2da03fc7e70fd6 0x14c331808d141e 0x1fba029c1830fce 0x440a285090d5e) (w 0x443f384b308be 0x164451e87a2816f 0x1f9c20f8a870856 0x2dc087806701a7))) (q (q (w 0x11fc02986270fd2 0x1fac0c1801100fe 0x2e2029c08f035e 0x1fa431380d50e6a) (w 0x4400183fb0aca 0xc7c034405380a6 0x48c10a8a5480cf 0x1fc444e819480d3)) (q (w 0x3e41fd87e90a86 0x2243f3408f80a6 0x1fac047854300a6 0x12cc41d80988113) (w 0x19d4081845f0f16 0x543e080470fd2 0x14c01787f10306 0x7c1d940478112))))) (q (q (q (q (w 0x1fa447d81970e5a 0x1fac0c180030a12 0x11c02581af005e 0x18c41d9401f80a6) (w 0x14543d884130c16 0x6bc00a84690f82 0x11c00f807d0fd2 0x1faa00fc0530fee)) (q (w 0x1fec1d98089832e 0x1d40d787e90be2 0x11c00f85910ef2 0x2b9403b87dc80eb) (w 0x11c029801f00ea 0x1c943b1401f8016 0x2b43f44047883a 0x14e00f89710fd6))) (q (q (w 0x14c08d80cf0331 0x31400687ed0fd6 0x25c406a80d90d8a 0x7c3e18183003e) (w 0x2842f740538016 0x25c03f4075888a 0x1f9c2e6809502c2 0x7c4b887ed035e)) (q (w 0x22cc2448a7c80ef 0x444f986450966 0x39c268812080ff 0x5f43cf800d00f6) (w 0x12cc05a845f018a 0x36284810f092e 0x23e39f81090809 0x1fc3f880110019)))) (q (q (q (w 0x1804198400d821e 0x1ba4450804d052a 0x10bc35f84670e26 0x30c20987090862) (w 0x1e8c00685090a6e 0x174c03b83fb00ea 0x60c0668053059e 0x5c3c4400d803e)) (q (w 0x4040b387e7078e 0x23e41a9851f05f6 0x22cc01687c1059e 0xecc38189930f46) (w 0x1fa404481af021e 0x3340298011001a 0x1062006c183003e 0x1e8c03c84450a02))) (q (q (w 0x23404180c50fce 0x35436287350306 0x5e3f685cf12e2 0x7c029800d0fba) (w 0x1aa006c00b0fd6 0x7c4b8800d0f86 0x257c10e8642805b 0x1b42026c01d0cc6)) (q (w 0x110416787650b4a 0xb3c03c85ee80a7 0x136220804d0cc6 0x1d940a380270da1) (w 0xb3c066807f0686 0x140c02685cf0fba 0x15421387ed0f82 0x6bc08783b30306)))))))) (q (q (q (q (q (q (q (w 0x110410d801f12e2 0x1baa013c00d005a 0x140c47d404d80aa 0x13400e87e9122a) (w 0x1afc37488bb1142 0x60c00680270186 0x174132401d805a 0x14c2fb8a2505aa)) (q (w 0x7c00e85c107a6 0x76016800d0882 0xd0c013c515027d 0x60c3f387c10b9a) (w 0x25c400687ed002a 0x36005801d003e 0x24a00ec2cf0dc1 0xb3415282c50496))) (q (q (w 0x22a00fc28d0142 0x28c004402d8c1a 0x564071404d939e 0x23641f488a70a4e) (w 0x62c07e80231376 0x7c051804d038e 0x1f8443080af139e 0x20c42d8891c803f)) (q (w 0xdc2d9858e8047 0xa340118013026a 0x71c43c89cf10c2 0x98c1414013815e) (w 0x124c0c5893907aa 0x4c1aa822d127e 0x218405789cf10f2 0x7e00f804b0027)))) (q (q (q (w 0x13416789bb038d 0x2040c84023815e 0xde05782cf10f2 0x12e00886270215) (w 0x107c43d815b1515 0x1f3c2848031009e 0x35443787eb001a 0x19c3e0404d8f86)) (q (w 0x130c35683550f66 0x35401c8735113a 0x7c23485650fd6 0xfec00880030fd2) (w 0x7e026800d0f9e 0x7e00f804b12e1 0x1f043f888c30aa1 0x1cd434a878d005a))) (q (q (w 0x5ac06a80d10f02 0x174c00687cf12e2 0xe63f687dd0b9e 0x343e787eb0046) (w 0x1fec3d94023803e 0x227426185910be2 0x1fac1fd850910da 0xc3f48565003e)) (q (w 0x1fa200fc0230022 0xb3c3ba4023913e 0x8ac3b0404d819a 0x614254404f8302) (w 0x1560b680c680a7 0x8b202ec2cf11d9 0x15342c8896b067e 0xb3c14f837480d7))))) (q (q (q (q (w 0x24fc400837280ef 0x2203fc2cf00ee 0x124c03382ef000e 0x1cb4450878d0f82) (w 0x1cec39e80530d2a 0x2aac3ce87e90e8e 0xc428486270fc6 0x343e787e70022)) (q (w 0x1fac54387f70fde 0x1fc01c4007803e 0xc43f8854d01a6 0x174c00687cf005a) (w 0x1c427483e68073 0xeac3d981c3038e 0x23c18084d115d6 0x1743f8814706ea))) (q (q (w 0x1fb43ee806b059e 0x1f9c01c85cd0ba2 0x1424008800d0f9e 0x25c403587e28073) (w 0x7c00387eb0072 0x7e261886c800f 0x35443787210a8d 0x1f7405782228073)) (q (w 0x19e16788a880a7 0xdd412b85ad12f5 0x824167807700fe 0x1fe146823880ef) (w 0x1f72040c2630fb9 0x2743ee408384c2 0x23605387dc8117 0x1f72047c0af0fb9)))) (q (q (q (w 0x22c43ee409395fe 0x25e07d87dc812b 0x1f7204cc29b0fb9 0xff43ee409d8292) (w 0x29e36887dc8143 0x1f72056c3bf0fb9 0x22d43ee40af9182 0x2de2b087dc816b)) (q (w 0x1f7205cc5bb0fb9 0xac3ee405b80b6 0x17e02f87dc8057 0x1f72061c1570fb9) (w 0x2a43ee40a38146 0x2ee05d87dc8153 0x1f72062c1770fb9 0x27343ee401d803a))) (q (q (w 0xde01b87dc818f 0x1f72027c28d009d 0x19c3ee407580ea 0x11e02387dc80cf) (w 0x1f72026c04d0fb9 0x4c3ee40418082 0x17602e87dc8027 0xe8a03bc0770fb9)) (q (w 0x4fa00cc0dd0032 0xd0c285817912e2 0x1c0fd87c10fd6 0x33600687cf0016) (w 0x5e4066804b027d 0x1f043f583430a16 0x1f3c005800703f6 0x18c2fa40cd801a)))))) (q (q (q (q (q (w 0x262402f841d0b5a 0x173c433805300ce 0x8040fd87ed0f86 0x7c3f4405387f6) (w 0xbc02985650006 0x8043d983fb019a 0x7ec3e087eb0a16 0x343e7800b000e)) (q (w 0x10ac1f18548803f 0x1fac285801f0fce 0x8143d181fb0f82 0x343e7800b000e) (w 0x12e4261810a800f 0x23242e0856c803f 0x2c8c4c189a71242 0x11044e8855910b6))) (q (q (w 0x243c1c98578805f 0xbc27b85930dba 0x236c3fc804f00fe 0x82401e8441006e) (w 0x170c21a402f800e 0x239405080b90106 0xdcc1ba898d00e2 0x1c1048989127e)) (q (w 0x1a41cf80ae806f 0x113401b801d064e 0x1741ba893f0612 0xbc00382091312) (w 0x153c2818154803b 0x1f0c00a87c1022e 0x1fc4003800d0f9e 0x140c2e78154806f)))) (q (q (q (w 0x1f0408b854f00ee 0x1c00687cf002a 0xde3f880370fda 0x543e086250345) (w 0x1f0c3f68007009f 0xd0c0bc813e80a7 0x13428185cf0c4a 0x543e080530dee)) (q (w 0x1c00687cf0412 0x4a01bc0370fda 0x1fbc0aa87f70b96 0x153c28182090f82) (w 0x1f3c00a8037022e 0x552026c007001a 0xbc3f3801d0ba2 0x45c2a78503009a))) (q (q (w 0x343e780150f82 0x763f88037000e 0x4c02585cb027d 0x5e4104806b0fde) (w 0xdc00e83430a2a 0x543e0800d0f9e 0x17f40374013800e 0x4c3fb813f005f)) (q (w 0x1f040bc85150686 0x82400e806b002a 0xdc003800d0f9e 0x360fb80c4800f) (w 0xaa409c84530611 0xcec475847106ae 0x1424042803a8027 0x7645b87810de2))))) (q (q (q (q (w 0xf540468081008d 0xf4c04c85f6806f 0x112023c5c1086e 0x1164278009024e) (w 0x1d2026c1930151 0x840554053830e 0x7fc05a402191e6 0x17e284889480bb)) (q (w 0x138c09581450965 0x19e00387e480c7 0x23c1cb83e900e5 0x248c2eb871880d3) (w 0x1ae19d851f0bb2 0x101c22280191351 0x943e74019813e 0x14240a0406f800e))) (q (q (w 0x1f943f787eb0f86 0x1ce4228071800e 0x44001819d0fd1 0x1d61fd87eb0fe2) (w 0x25c4038407380e6 0x17640488a7680e3 0xc000833b0a12 0x1fbc3f580110f9e)) (q (w 0x15941fd80070fca 0x343d9400180e2 0x1ac43687c1003e 0x15941fd8509003a) (w 0x1f943f787eb0c4e 0x403487e9000e 0x6005807100e6 0xce4312803f02c9)))) (q (q (q (w 0x3fa006c0070fca 0x4cc13482bb05d2 0xce402180f708ca 0x5e4013401f82de) (w 0x543e0833912e2 0x400387e50f86 0x11a40bc8058804f 0x9c01e87e90022)) (q (w 0x543e080070fca 0x11c2000c00b0002 0x24406187b30286 0xe0c0648509008a) (w 0x9419d80570306 0x1c3f280010f9e 0x1e0409b40278fd6 0xe44048867d0e5a))) (q (q (w 0x142408d811d00f6 0x1fa4044880308d2 0xcec02987a3004e 0x1f9400087cf008e) (w 0x9e01b87eb000e 0xcec01380791005 0x1fac00387e50f9e 0x18b445189c6804f)) (q (w 0x1ac429783190c36 0x4ec3f2804d045a 0x156c10f87c10aaa 0x14c023892d0882) (w 0x400387cf004a 0x252013c027002a 0x1e04575872d00aa 0x67454a873f0fd2))))))) (q (q (q (q (q (q (w 0xcec00883fb0fe2 0xde28480070fca 0xdc08980ad0055 0x4404780010a12) (w 0xae00387e50676 0x235c01085b50035 0xac3f58441002a 0x4013808f009a)) (q (w 0x1f9402080008037 0x2c2010c01b000e 0x9e22086a702e6 0x1f3c00880750006) (w 0x6c01080250fe2 0x2c00387e50002 0x1fbc42287668003 0x400387e50016))) (q (q (w 0x1e8c41285848037 0x220c0e081f903ee 0x151a010c0070fca 0x142c0bc814f04e2) (w 0x1ae419c88cb1126 0x22dc37880d510de 0x84575803a804b 0x1c3f280250f82)) (q (w 0x43f685cf108a 0x4c3f5402180de 0x1bc00d80210027 0x22dc37880070fca) (w 0x43f685cf108a 0x2fc12e82308043 0xcd419b80e10182 0x1e8c1ab8009055e)))) (q (q (q (w 0x8403c809f014a 0x22dc06886f10dbe 0x211400387e500de 0x8600087ed0b9e) (w 0x7e447582a90031 0x1e8a00cc845031a 0x227401c4025931e 0x4c42285430032)) (q (w 0x1bc401284450136 0x1fb42e78845116e 0x400387e50042 0x4e005806f0036) (w 0x6600387670fc9 0x4400181950fd1 0x1fc4009811f07f6 0x9c3f7401b8fd6))) (q (q (w 0x1bc00080110032 0x6c01e80070fca 0x1fc430f87f10026 0x25c43b340138016) (w 0x1c3f287ef0016 0x12c3b340198002 0x400587e50032 0x1fa200cc7ef000e)) (q (w 0x4400b8003017a 0x2c00387e50002 0x1fb42e7800c8007 0x4c00580010ef2) (w 0xc3f580150f82 0x1c3a001c7cf0032 0x1d9c3f7400d8672 0x1c3f2804b002f))))) (q (q (q (q (w 0x7200cc0710002 0x1c3f2801312e2 0x17c00087ed0b9e 0x1fac00387e50026) (w 0x25c400b40198032 0x1e6200bc00100ce 0x216c19c80f7040e 0x25c400887c10b9e)) (q (w 0x400387e50fda 0x5c00c8003002a 0x5400687c08007 0x3600387e50fde) (w 0x1fa431380190002 0x4c00c800300fa 0xc3bc80188003 0x600580010026))) (q (q (w 0x1f943e787f70069 0x1f02001c001000e 0xbc3d187e9031a 0x21c401882bf0c4e) (w 0x1fbc00087f7150e 0xe3f5800300ce 0xc00087df009d 0x7c3e040138fda)) (q (w 0x1fbc00a87f70f9e 0xc00080070fca 0x3c40308008802f 0x1e8c04b80b7013a) (w 0xce407b82a9057e 0x1fbc00a87f70f82 0xc00080070fca 0xa009c0170026)))) (q (q (q (w 0x1f02006c013001a 0xc0068015005e 0x15dc57e40038016 0x23ac075833b152a) (w 0x40038034801b 0x5e000819a8027 0xb0200cc0670026 0x9a412082e901b6)) (q (w 0x4cc07b84651076 0x5bc19c80d10086 0x1f9c3f687c10c4a 0x5400185d30002) (w 0x6600b80670032 0x212c36280010ef5 0x640008827000e 0xaac014401992e2))) (q (q (w 0x1f3a00dc8eb08e2 0x10403340198032 0x2b94009401f8006 0x1bc000801f00ce) (w 0xc0400740138032 0xce426582930d7a 0x5441f87c10022 0xc00080070fca)) (q (w 0x4c00c806f003e 0x2ea007c00b0f9e 0x5c01640139106 0x21142e987eb0fe2) (w 0x162c00640198006 0x142c0bc80c2801b 0x1ecc3e084d10672 0x27400987eb0fe2)))))) (q (q (q (q (q (w 0xc045805d030e 0x1272009c067001e 0x51c19d850902a6 0x1fac3f387a30856) (w 0x6403380130002 0x212c437800c8027 0x1f8c45b87810de2 0x4c00087e70ba2)) (q (w 0x1fc400387e50fd6 0x8c412400d802a 0x19d4082845f08d2 0x443e081470a2a) (w 0x340078067000e 0x26c2006c00b0fe2 0x22009c1f700b6 0x1fa4457812f0146))) (q (q (w 0x10ac00987b30166 0x1f9c44180bb0f46 0x22dc39d80110002 0x264b880d70e3a) (w 0x3a2009c1f70125 0x406387e90986 0x14200cc0130f66 0x1fa44d684750602)) (q (w 0x7e43d1842b0166 0x1400987b30032 0x4445b873b0012 0x1f943f587e712e2) (w 0x2c00f8001000e 0x5c006800f002a 0x16006800b003e 0x12d4043842b0645)))) (q (q (q (w 0x1fa40c6812b0f46 0x43f385d10fd6 0x7dc32c81c28013 0x1fac00485330f46) (w 0x3c4418011002a 0x25c406b871d0fda 0x1400087e70ba2 0x1ecc09e801a8027)) (q (w 0x22dc378873b0026 0x1c3f2800b12e2 0x1f9c2e880150fd6 0xe7a009c0050002) (w 0x1242bd896f00c6 0x4190822d00fe 0xa4c4e282f90b22 0x32c00cc0030022))) (q (q (w 0x174c00380130aca 0x543f580050016 0x44001800d001e 0x8654b800e8027) (w 0x298438e897101ad 0x174400887e90012 0x23aa004c0010fce 0x1e8c15780090c4e)) (q (w 0x1c3f2800b0042 0x1f9c2e8800f002a 0x2600980050002 0xe14043842b00d9) (w 0x4c425a87a312e2 0x1fac3f4818d14c2 0x43f385d10022 0x1bc439d801a8043))))) (q (q (q (w 0x8431388b7027a 0x174400980090f66 0x1c3f287eb0fce 0x3c00a800b0002) (w 0x96c45e4005800a 0xaa41808647014e 0x5c4b880f70266 0x443e0801f0672)) (q (w 0x3400387e50016 0x740064009800a 0x2441389710016 0x4e00387e50002) (w 0x4c3f582070065 0xce407b82af0f46 0x2c00887c112e2 0xc00780070fca))) (q (q (w 0x40048827000a 0xc7412880648027 0x189c3f48a610032 0x2714180860b0266) (w 0x1f0419c85d10526 0x1c3f287e70022 0x3c00185910002 0x4c0048005001a)) (w 0x16 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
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
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3193 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  intro h27 h91 h95 h117 h125 h126 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u53 := (R u117 Z2700 117)
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3983 u27 27) u91 91)
  have u81 := (R (R Z3984 u27 27) u91 91)
  have u33 := (R (R Z4036 u27 27) u91 91)
  have u97 := (R (R Z4037 u27 27) u91 91)
  have u50 := (R (R Z4042 u27 27) u91 91)
  have u114 := (R (R Z4043 u27 27) u91 91)
  have u62 := (R (R (R Z4049 u27 27) u91 91) u126 126)
  have u121 := (R u127 (R u125 (R u117 Z3161 117) 125) 127)
  have u109 := (R u127 (R u125 (R u117 Z3164 117) 125) 127)
  have u93 := (R u127 (R u125 (R u117 Z3165 117) 125) 127)
  have u29 := (R (R (R Z4034 u27 27) u91 91) u93 93)
  have u45 := (R (R (R Z4040 u27 27) u91 91) u109 109)
  have u57 := (R (R (R Z4047 u27 27) u91 91) u121 121)
  have good : Claims4 f s2394469 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4110,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z809,Z1962,(R u57 Z2922 57)⟩,⟨Z307,(R u82 Z1114 82),(R u34 Z2128 34),Z3319⟩,⟨Z486,Z1394,(R (R u45 Z2302 45) u61 61),Z3633⟩,⟨(R u45 Z633 45),(R u98 Z1739 98),Z2652,Z3873⟩⟩,⟨⟨(R u65 Z128 65),Z828,Z2013,(R u63 Z3023 63)⟩,⟨Z336,(R (R Z1177 u95 95) u119 119),Z2186,Z3397⟩,⟨(R Z536 u27 27),Z1440,(R u62 Z2348 62),Z3688⟩,⟨Z716,(R Z1795 u97 97),(R Z2697 u114 114),Z3900⟩⟩,⟨⟨(R u1 Z201 1),(R u18 Z981 18),Z2045,(R (R Z3118 u123 123) u128 128)⟩,⟨Z380,Z1205,Z2229,Z3463⟩,⟨Z573,(R u62 (R u29 Z1509 29) 62),(R u63 Z2402 63),Z3761⟩,⟨(R Z772 u111 111),(R u98 Z1838 98),(R u117 Z2782 117),(R (R Z3944 u27 27) u91 91)⟩⟩,⟨⟨Z249,(R u117 Z1053 117),(R u45 Z2065 45),(R u63 Z3244 63)⟩,⟨Z406,Z1230,Z2258,Z3546⟩,⟨Z612,Z1628,(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3829⟩,⟨Z788,(R u34 Z1917 34),Z2871,Z4028⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z813,Z1971,(R (R u57 Z2935 57) u61 61)⟩,⟨Z315,(R u82 Z1121 82),(R u98 Z2151 98),Z3325⟩,⟨Z504,Z1411,(R u62 (R u45 Z2332 45) 62),Z3642⟩,⟨Z646,Z1763,Z2665,Z3878⟩⟩,⟨⟨Z146,(R u82 Z907 82),Z2019,(R u63 Z3035 63)⟩,⟨Z343,Z1182,Z2196,Z3424⟩,⟨Z543,(R (R u29 Z1469 29) u61 61),(R Z2377 u109 109),Z3722⟩,⟨Z720,(R u34 Z1802 34),(R u117 Z2733 117),Z3909⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z997 82),Z2052,(R u62 Z3193 62)⟩,⟨Z385,Z1213,Z2235,Z3475⟩,⟨Z589,(R u62 Z1519 62),Z2459,Z3765⟩,⟨(R (R Z776 u95 95) u111 111),Z1850,(R u63 Z2814 63),Z3955⟩⟩,⟨⟨Z275,(R u18 Z1077 18),(R u57 (R u45 Z2076 45) 57),(R u63 (R u62 Z3265 62) 63)⟩,⟨(R u1 Z421 1),(R u18 Z1290 18),Z2265,Z3591⟩,⟨Z616,Z1643,Z2603,Z3833⟩,⟨Z792,(R u98 Z1932 98),Z2880,(R (R Z4039 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z817,Z1984,(R u57 Z2969 57)⟩,⟨Z328,Z1133,(R u98 Z2158 98),Z3335⟩,⟨Z513,(R Z1415 u27 27),(R u62 (R u45 Z2337 45) 62),Z3658⟩,⟨Z693,Z1777,Z2678,Z3882⟩⟩,⟨⟨Z172,Z924,Z2029,Z3075⟩,⟨Z347,Z1191,(R (R Z2217 u111 111) u123 123),Z3437⟩,⟨Z556,(R (R u29 Z1473 29) u61 61),(R u63 (R u45 Z2385 45) 63),Z3737⟩,⟨Z735,(R u34 Z1815 34),(R u125 (R u117 Z2743 117) 125),Z3919⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1007 82),Z2056,(R u62 (R Z3201 u61 61) 62)⟩,⟨Z395,Z1218,Z2242,Z3493⟩,⟨Z595,(R (R Z1548 u93 93) u126 126),Z2476,Z3800⟩,⟨Z780,(R (R Z1875 u33 33) u53 53),(R u63 Z2826 63),Z3966⟩⟩,⟨⟨Z288,(R u18 Z1088 18),Z2094,(R u63 Z3269 63)⟩,⟨(R u65 Z443 65),(R u18 Z1303 18),Z2269,Z3614⟩,⟨(R u45 Z622 45),(R (R Z1655 u95 95) u128 128),Z2630,Z3858⟩,⟨Z796,(R u98 Z1943 98),Z2904,(R (R Z4048 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z821,(R (R Z2008 u111 111) u119 119),(R u62 Z2978 62)⟩,⟨Z332,Z1154,Z2173,Z3373⟩,⟨Z521,Z1436,Z2342,Z3682⟩,⟨Z703,Z1790,Z2682,Z3886⟩⟩,⟨⟨(R Z190 u66 66),(R (R Z964 u81 81) u91 91),Z2041,Z3093⟩,⟨Z354,Z1199,Z2223,Z3456⟩,⟨Z568,(R u29 Z1503 29),(R u63 (R u45 Z2394 45) 63),Z3756⟩,⟨Z750,(R u98 Z1828 98),Z2753,Z3936⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1012 82),Z2061,(R u63 Z3236 63)⟩,⟨Z401,Z1226,Z2254,Z3521⟩,⟨Z605,(R u63 Z1563 63),(R (R Z2485 u111 111) u128 128),Z3817⟩,⟨Z784,Z1905,Z2863,Z3977⟩⟩,⟨⟨Z300,(R u82 Z1103 82),Z2117,(R u63 Z3273 63)⟩,⟨Z460,(R u82 Z1329 82),Z2275,Z3618⟩,⟨(R u45 (R u29 Z628 29) 45),(R u34 Z1719 34),(R Z2643 u119 119),Z3863⟩,⟨Z805,(R u98 Z1950 98),(R (R Z2910 u119 119) u128 128),Z4077⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4137,(R u65 Z24 65),(R u65 Z24 65)⟩,Z810,Z1964,(R u57 Z2928 57)⟩,⟨Z308,(R u82 Z1115 82),(R u34 Z2132 34),Z3321⟩,⟨Z491,Z1406,Z2329,Z3637⟩,⟨(R u45 (R u29 Z634 29) 45),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2655,Z3874⟩⟩,⟨⟨(R u65 Z129 65),Z829,Z2014,(R u63 Z3024 63)⟩,⟨Z340,(R (R Z1179 u95 95) u119 119),Z2191,Z3399⟩,⟨(R Z538 u27 27),(R Z1441 u91 91),Z2368,Z3716⟩,⟨Z717,(R Z1796 u97 97),(R Z2699 u114 114),(R (R Z3901 u27 27) u91 91)⟩⟩,⟨⟨(R u1 Z205 1),(R u18 Z983 18),Z2046,(R (R Z3119 u123 123) u128 128)⟩,⟨Z382,Z1210,Z2230,Z3464⟩,⟨Z575,(R u62 (R u29 Z1510 29) 62),Z2435,Z3762⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 Z1839 98),(R u117 Z2783 117),Z3946⟩⟩,⟨⟨Z261,(R u117 Z1065 117),(R u57 Z2067 57),(R u63 Z3245 63)⟩,⟨(R u1 Z415 1),(R u57 (R u29 Z1242 29) 57),Z2259,Z3581⟩,⟨Z613,Z1629,(R (R (R (R Z2538 u81 81) u97 97) u114 114) u121 121),Z3830⟩,⟨Z789,(R u34 Z1918 34),Z2872,Z4030⟩⟩⟩,⟨⟨⟨Z88,Z814,Z1974,Z2965⟩,⟨Z318,Z1126,(R u98 Z2152 98),Z3327⟩,⟨(R Z509 u66 66),Z1412,(R u45 Z2333 45),Z3644⟩,⟨(R (R Z669 u93 93) u109 109),Z1764,Z2666,Z3879⟩⟩,⟨⟨Z158,(R u82 Z910 82),Z2020,Z3071⟩,⟨Z344,Z1184,Z2200,Z3427⟩,⟨Z545,(R (R u29 Z1470 29) u61 61),(R (R Z2378 u109 109) u126 126),Z3724⟩,⟨Z721,(R u34 Z1810 34),(R u125 (R u117 Z2734 117) 125),Z3912⟩⟩,⟨⟨(R u1 Z212 1),(R u82 Z998 82),Z2053,(R u62 (R Z3198 u61 61) 62)⟩,⟨Z386,Z1215,Z2236,Z3488⟩,⟨Z590,(R u62 Z1520 62),Z2460,Z3773⟩,⟨Z777,Z1852,(R u63 Z2815 63),Z3957⟩⟩,⟨⟨Z276,(R u18 Z1081 18),(R u45 Z2077 45),(R u63 (R u62 Z3266 62) 63)⟩,⟨(R u1 Z423 1),(R u18 Z1293 18),Z2266,Z3595⟩,⟨Z617,Z1644,Z2606,Z3835⟩,⟨Z793,(R u98 Z1936 98),Z2883,(R (R Z4041 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z818,Z1985,(R u62 (R u57 Z2971 57) 62)⟩,⟨Z329,Z1139,(R u98 Z2160 98),Z3337⟩,⟨Z516,(R Z1416 u27 27),(R u45 Z2338 45),Z3661⟩,⟨Z694,Z1778,Z2679,Z3883⟩⟩,⟨⟨Z184,Z936,Z2031,Z3081⟩,⟨Z350,Z1192,(R (R Z2219 u111 111) u123 123),Z3439⟩,⟨(R Z559 u91 91),Z1500,(R u63 Z2388 63),Z3738⟩,⟨Z747,Z1824,(R u125 (R u117 Z2744 117) 125),(R (R Z3923 u27 27) u91 91)⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1008 82),Z2057,(R u63 Z3233 63)⟩,⟨Z398,Z1222,Z2250,Z3495⟩,⟨Z597,(R (R Z1551 u93 93) u126 126),Z2479,Z3810⟩,⟨Z781,(R u117 Z1881 117),Z2859,Z3969⟩⟩,⟨⟨Z289,(R u18 Z1089 18),(R (R Z2112 u97 97) u109 109),(R u63 Z3270 63)⟩,⟨(R u65 Z447 65),(R u82 Z1319 82),Z2270,Z3615⟩,⟨(R u29 Z624 29),(R (R Z1656 u95 95) u128 128),Z2636,Z3859⟩,⟨Z797,(R u98 Z1944 98),(R (R Z2906 u119 119) u128 128),Z4067⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z822,(R (R Z2009 u111 111) u119 119),Z3007⟩,⟨Z333,Z1158,Z2174,Z3385⟩,⟨Z525,Z1437,(R u62 Z2343 62),Z3683⟩,⟨Z704,Z1791,Z2690,Z3895⟩⟩,⟨⟨(R Z191 u66 66),(R (R Z967 u81 81) u91 91),Z2042,Z3094⟩,⟨Z377,Z1200,Z2224,Z3458⟩,⟨Z569,(R u62 (R u29 Z1504 29) 62),(R u63 (R u45 Z2396 45) 63),Z3758⟩,⟨Z751,(R u98 Z1829 98),(R u62 Z2767 62),Z3938⟩⟩,⟨⟨(R u65 Z238 65),Z1023,Z2062,(R u63 Z3241 63)⟩,⟨Z403,Z1227,Z2255,Z3524⟩,⟨Z607,(R u63 (R u29 Z1568 29) 63),(R (R Z2486 u111 111) u128 128),Z3823⟩,⟨Z785,(R u34 Z1906 34),Z2865,Z3979⟩⟩,⟨⟨Z302,(R u82 Z1107 82),(R u34 Z2119 34),(R u63 Z3274 63)⟩,⟨Z472,(R u82 Z1331 82),(R (R u45 Z2297 45) u61 61),Z3619⟩,⟨(R u29 Z630 29),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2645 u119 119) u123 123),Z3864⟩,⟨Z806,Z1958,(R Z2911 u128 128),Z4103⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4154,(R u65 Z25 65),(R u65 Z25 65)⟩,Z811,Z1968,(R (R u57 Z2933 57) u61 61)⟩,⟨Z309,(R u82 Z1119 82),(R u98 Z2145 98),Z3323⟩,⟨Z497,Z1407,(R u45 Z2330 45),Z3639⟩,⟨(R u45 (R u29 Z638 29) 45),Z1746,Z2656,Z3875⟩⟩,⟨⟨(R u65 Z130 65),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2016,(R u63 (R u57 Z3029 57) 63)⟩,⟨Z341,(R (R Z1180 u95 95) u119 119),Z2193,Z3415⟩,⟨Z539,(R Z1442 u91 91),Z2370,Z3718⟩,⟨Z718,Z1799,(R u125 (R u117 Z2731 117) 125),Z3903⟩⟩,⟨⟨(R u1 Z206 1),(R u18 Z985 18),Z2047,(R (R Z3120 u123 123) u128 128)⟩,⟨Z383,Z1211,Z2231,Z3465⟩,⟨Z587,(R u62 Z1513 62),Z2456,Z3763⟩,⟨(R (R Z774 u95 95) u111 111),(R u98 Z1840 98),(R (R Z2805 u114 114) u126 126),Z3949⟩⟩,⟨⟨Z262,(R (R Z1070 u81 81) u93 93),Z2068,(R u63 Z3246 63)⟩,⟨(R u1 Z417 1),(R u57 (R u29 Z1254 29) 57),Z2261,Z3582⟩,⟨Z614,Z1630,Z2594,Z3831⟩,⟨Z790,(R u34 Z1922 34),Z2875,(R (R Z4035 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z815,Z1982,(R u62 (R u57 Z2966 57) 62)⟩,⟨Z320,Z1129,(R u98 Z2154 98),Z3328⟩,⟨(R Z510 u66 66),Z1413,(R u62 (R u45 Z2335 45) 62),Z3651⟩,⟨Z671,(R Z1769 u33 33),(R Z2670 u50 50),Z3880⟩⟩,⟨⟨Z159,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2021,Z3073⟩,⟨Z345,Z1187,Z2205,Z3433⟩,⟨Z547,(R (R u29 Z1471 29) u61 61),(R (R Z2379 u109 109) u126 126),Z3733⟩,⟨Z723,(R u34 Z1811 34),(R u125 (R u117 Z2735 117) 125),Z3914⟩⟩,⟨⟨(R u1 Z213 1),(R u82 Z999 82),Z2054,(R u62 (R Z3199 u61 61) 62)⟩,⟨Z389,Z1216,Z2240,Z3489⟩,⟨Z593,Z1538,Z2472,Z3793⟩,⟨Z778,(R u45 Z1854 45),(R u63 Z2823 63),Z3959⟩⟩,⟨⟨Z282,(R u18 Z1082 18),(R u57 Z2080 57),(R u63 (R u62 Z3267 62) 63)⟩,⟨(R u65 Z434 65),(R u18 Z1299 18),Z2267,Z3596⟩,⟨Z618,Z1649,Z2623,Z3837⟩,⟨Z794,(R u98 Z1937 98),Z2884,(R (R Z4044 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z819,Z1991,(R u62 (R u57 Z2972 57) 62)⟩,⟨Z330,Z1145,(R u98 Z2161 98),Z3339⟩,⟨Z517,Z1432,(R u62 (R u45 Z2339 45) 62),Z3670⟩,⟨Z695,Z1780,Z2680,Z3884⟩⟩,⟨⟨Z185,Z950,Z2039,Z3086⟩,⟨Z351,Z1196,(R (R Z2221 u111 111) u123 123),Z3451⟩,⟨(R Z562 u91 91),(R u29 Z1501 29),(R u63 Z2390 63),Z3739⟩,⟨Z748,(R u98 Z1826 98),(R u125 (R u117 Z2746 117) 125),Z3925⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1009 82),Z2059,(R u63 Z3234 63)⟩,⟨Z399,Z1223,Z2252,Z3496⟩,⟨Z599,(R u63 (R u29 Z1557 29) 63),(R (R Z2482 u111 111) u128 128),Z3813⟩,⟨Z782,(R u117 Z1894 117),Z2860,Z3972⟩⟩,⟨⟨Z293,(R u18 Z1094 18),(R (R (R Z2115 u97 97) u109 109) u121 121),(R u63 Z3271 63)⟩,⟨(R u65 Z450 65),(R u82 Z1325 82),Z2271,Z3616⟩,⟨(R u29 Z626 29),(R (R Z1657 u95 95) u128 128),(R (R Z2641 u119 119) u123 123),Z3860⟩,⟨Z802,(R u98 Z1948 98),(R (R Z2907 u119 119) u128 128),Z4073⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z823,(R (R Z2010 u111 111) u119 119),(R (R (R Z3016 u114 114) u121 121) u126 126)⟩,⟨Z334,Z1161,Z2180,Z3392⟩,⟨Z530,Z1438,Z2344,Z3684⟩,⟨Z714,Z1792,Z2691,Z3896⟩⟩,⟨⟨Z194,(R u18 Z972 18),Z2043,Z3096⟩,⟨Z378,Z1201,Z2226,Z3460⟩,⟨Z571,(R u62 (R u29 Z1507 29) 62),(R u63 (R u45 Z2398 45) 63),Z3759⟩,⟨Z755,(R u98 Z1836 98),(R u62 Z2768 62),Z3940⟩⟩,⟨⟨(R u65 Z239 65),(R u29 Z1037 29),Z2063,(R u63 Z3242 63)⟩,⟨Z404,Z1228,Z2256,Z3525⟩,⟨Z608,(R u63 (R u29 Z1569 29) 63),(R Z2487 u128 128),Z3826⟩,⟨Z786,(R u34 Z1911 34),Z2866,(R (R Z4017 u27 27) u91 91)⟩⟩,⟨⟨Z304,(R u82 Z1109 82),(R u34 Z2122 34),Z3317⟩,⟨(R Z483 u2 2),(R u82 Z1332 82),(R (R u45 Z2299 45) u61 61),Z3620⟩,⟨(R u45 Z631 45),(R u98 Z1735 98),(R (R Z2646 u119 119) u123 123),Z3866⟩,⟨Z807,Z1959,(R u57 Z2915 57),Z4105⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z812,Z1970,(R (R u57 Z2934 57) u61 61)⟩,⟨Z310,(R u82 Z1120 82),(R u98 Z2148 98),Z3324⟩,⟨Z498,Z1410,(R u45 Z2331 45),Z3641⟩,⟨Z645,Z1751,Z2664,Z3876⟩⟩,⟨⟨Z139,(R u82 Z906 82),Z2017,(R u63 (R u57 Z3030 57) 63)⟩,⟨Z342,(R (R Z1181 u95 95) u119 119),Z2195,Z3417⟩,⟨Z542,(R Z1444 u91 91),(R (R Z2376 u109 109) u126 126),Z3719⟩,⟨Z719,(R u34 Z1800 34),(R u117 Z2732 117),Z3906⟩⟩,⟨⟨(R u1 Z207 1),(R u18 Z986 18),Z2051,(R (R Z3122 u123 123) u128 128)⟩,⟨Z384,Z1212,Z2233,Z3467⟩,⟨Z588,(R u62 Z1516 62),Z2458,Z3764⟩,⟨(R (R Z775 u95 95) u111 111),(R u98 Z1841 98),(R u63 Z2811 63),Z3952⟩⟩,⟨⟨(R Z272 u2 2),Z1076,(R u57 (R u45 Z2070 45) 57),(R u63 (R Z3247 u61 61) 63)⟩,⟨(R u1 Z420 1),Z1288,Z2262,Z3589⟩,⟨Z615,Z1631,Z2597,Z3832⟩,⟨Z791,(R u34 Z1924 34),Z2878,(R (R Z4038 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z816,Z1983,(R u57 Z2968 57)⟩,⟨Z323,Z1132,(R u98 Z2157 98),Z3333⟩,⟨Z512,Z1414,(R u45 Z2336 45),Z3654⟩,⟨Z692,(R Z1770 u33 33),(R Z2671 u50 50),Z3881⟩⟩,⟨⟨Z161,Z917,Z2026,Z3074⟩,⟨Z346,Z1190,Z2211,Z3436⟩,⟨Z551,(R (R u29 Z1472 29) u61 61),(R (R Z2380 u109 109) u126 126),Z3735⟩,⟨Z724,(R u34 Z1813 34),(R u117 Z2736 117),Z3918⟩⟩,⟨⟨(R u65 Z221 65),(R u82 Z1000 82),Z2055,(R u62 (R Z3200 u61 61) 62)⟩,⟨Z391,Z1217,Z2241,Z3491⟩,⟨Z594,Z1540,Z2474,Z3794⟩,⟨Z779,(R u45 Z1867 45),(R u63 Z2824 63),(R (R Z3964 u27 27) u91 91)⟩⟩,⟨⟨Z287,(R u18 Z1083 18),(R u57 (R u45 Z2083 45) 57),(R u63 (R u62 Z3268 62) 63)⟩,⟨(R u65 Z437 65),(R u18 Z1302 18),Z2268,Z3613⟩,⟨(R u29 Z621 29),(R (R Z1654 u95 95) u128 128),Z2624,Z3854⟩,⟨Z795,(R u98 Z1942 98),Z2901,(R (R Z4046 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z820,(R (R Z2005 u111 111) u119 119),(R u62 Z2977 62)⟩,⟨Z331,Z1153,Z2170,Z3341⟩,⟨Z519,Z1433,(R u62 Z2341 62),Z3680⟩,⟨Z702,Z1789,Z2681,Z3885⟩⟩,⟨⟨(R Z188 u66 66),Z962,Z2040,Z3092⟩,⟨Z353,Z1197,(R (R Z2222 u111 111) u123 123),Z3452⟩,⟨Z565,(R u29 Z1502 29),(R u63 Z2392 63),Z3741⟩,⟨Z749,(R u98 Z1827 98),(R (R u117 Z2749 117) u119 119),Z3931⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1011 82),Z2060,(R u63 Z3235 63)⟩,⟨Z400,Z1225,Z2253,Z3517⟩,⟨Z601,(R u63 Z1562 63),(R (R Z2484 u111 111) u128 128),Z3816⟩,⟨Z783,(R (R Z1900 u97 97) u109 109),Z2862,Z3975⟩⟩,⟨⟨(R Z296 u66 66),(R u18 Z1095 18),(R (R (R Z2116 u97 97) u109 109) u121 121),(R u63 Z3272 63)⟩,⟨Z455,(R u82 Z1328 82),Z2273,Z3617⟩,⟨(R u45 Z627 45),(R Z1658 u128 128),(R (R Z2642 u119 119) u123 123),Z3861⟩,⟨Z804,(R u98 Z1949 98),(R (R Z2909 u119 119) u128 128),Z4075⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z824,Z2011,(R u63 (R u57 Z3019 57) 63)⟩,⟨Z335,(R Z1176 u95 95),Z2185,Z3395⟩,⟨(R Z533 u27 27),Z1439,(R u62 Z2345 62),Z3686⟩,⟨Z715,(R Z1794 u97 97),(R Z2696 u114 114),Z3897⟩⟩,⟨⟨(R u1 Z200 1),(R u18 Z974 18),Z2044,Z3117⟩,⟨Z379,Z1202,Z2228,Z3462⟩,⟨Z572,(R u29 Z1508 29),(R u63 Z2399 63),Z3760⟩,⟨(R Z771 u95 95),(R u98 Z1837 98),(R (R Z2776 u50 50) u53 53),Z3943⟩⟩,⟨⟨Z244,(R (R Z1046 u17 17) u53 53),Z2064,(R u63 Z3243 63)⟩,⟨Z405,Z1229,Z2257,Z3543⟩,⟨Z611,Z1606,Z2488,Z3827⟩,⟨Z787,(R u34 Z1916 34),Z2869,Z4019⟩⟩,⟨⟨Z305,(R u82 Z1113 82),(R u34 Z2125 34),Z3318⟩,⟨(R Z484 u2 2),(R u82 Z1334 82),(R (R u45 Z2300 45) u61 61),Z3632⟩,⟨(R u29 Z632 29),(R u98 Z1736 98),Z2647,Z3868⟩,⟨Z808,Z1961,(R u57 Z2916 57),Z4108⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
