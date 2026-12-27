import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s2577932 : Store4 := (node (node (node (node (node (lf 155655) (lf 31339772715033) (lf 8121147479) (lf 155655)) (node (lf 7969714099905612644488) (lf 1581121) (lf 3178789) (lf 7969714099905612644488)) (node (lf 1368103) (lf 4353854988144777674774) (lf 1277980) (lf 1368103)) (node (lf 96218744414351) (lf 131957033582760) (lf 1753174) (lf 96218744414351))) (node (node (lf 11543904397) (lf 136902151184565) (lf 136905641107641) (lf 11543904397)) (node (lf 1286173) (lf 56630687948871) (lf 3342663) (lf 1286173)) (node (lf 11342766217) (lf 423388948615282714) (lf 117658348077086) (lf 11342766217)) (node (lf 132504104607917) (lf 131957302050988) (lf 119861129461846) (lf 132504104607917))) (node (node (lf 2951695242168969052168) (lf 846779546229620890) (lf 1135040162709586106) (lf 2951695242168969052168)) (node (lf 87421510402190) (lf 4058707078566841499662) (lf 85771570872336) (lf 87421510402190)) (node (lf 102816082665643) (lf 6376087631) (lf 136351119769646) (lf 102816082665643)) (node (lf 133053122248883) (lf 4722875450107657584688) (lf 136354877866086) (lf 133053122248883))) (node (node (lf 30238650343447) (lf 106115557138589) (lf 974943) (lf 30238650343447)) (node (lf 10805829785) (lf 132505178595473) (lf 95667712540696) (lf 10805829785)) (node (lf 12685025453) (lf 4353927054535982596166) (lf 113262180548666) (lf 12685025453)) (node (lf 4353710855362368127014) (lf 531487984525656114) (lf 4353710855362368127014) (lf 4353710855362368127014)))) (node (node (node (lf 13745036271623) (lf 66524816023577) (lf 7986896951) (lf 13745036271623)) (node (lf 17044376608787) (lf 106115557171377) (lf 3326245) (lf 17044376608787)) (node (lf 10847144912192706764806) (lf 14497276054) (lf 126454307012636) (lf 10847144912192706764806)) (node (lf 1450033) (lf 59930564976683) (lf 1966192) (lf 1450033))) (node (node (lf 43433863553039) (lf 9150418326558640242840) (lf 136905573990584) (lf 43433863553039)) (node (lf 103914386186389) (lf 7047028807) (lf 3318163) (lf 103914386186389)) (node (lf 15637815465) (lf 14765744282) (lf 131951999451166) (lf 15637815465)) (node (lf 8855234388183685070992) (lf 7584211023) (lf 133055269191766) (lf 8855234388183685070992))) (node (node (lf 114910844690577) (lf 35738222026781) (lf 576529479565541436) (lf 114910844690577)) (node (lf 35736342749213) (lf 13960339598) (lf 1179664) (lf 35736342749213)) (node (lf 102266259734699) (lf 6375989279) (lf 1490998) (lf 102266259734699)) (node (lf 7852171315) (lf 132506789224625) (lf 136355146301546) (lf 7852171315))) (node (node (lf 100615985504407) (lf 139101174472861) (lf 778303) (lf 100615985504407)) (node (lf 106113677893785) (lf 63228026200147) (lf 117657945423896) (lf 106113677893785)) (node (lf 15906349229) (lf 1900775) (lf 128655343566906) (lf 15906349229)) (node (lf 101717107957911) (lf 68727597867123) (lf 101717107957911) (lf 101717107957911)))) (node (node (node (lf 11275468937) (lf 136901614297269) (lf 2039929) (lf 11275468937)) (node (lf 50031738724379) (lf 869298094524989600) (lf 3277107) (lf 50031738724379)) (node (lf 127005875364007) (lf 16711885015) (lf 136349911810076) (lf 127005875364007)) (node (lf 62126769446929) (lf 495454789460115498) (lf 117661569302606) (lf 62126769446929))) (node (node (lf 113811198713999) (lf 279256166205571098) (lf 2072795) (lf 113811198713999)) (node (lf 8117414157133615939724) (lf 50033081278475) (lf 3342697) (lf 8117414157133615939724)) (node (lf 1400875) (lf 68725718605901) (lf 102266258800686) (lf 1400875)) (node (lf 63225878470707) (lf 7449960495) (lf 128657491050586) (lf 63225878470707))) (node (node (lf 5570207763) (lf 68723570860077) (lf 16980484317) (lf 5570207763)) (node (lf 18143888220177) (lf 1712209) (lf 126453501706256) (lf 18143888220177)) (node (lf 1417261) (lf 14564335777) (lf 126456051843126) (lf 1417261)) (node (lf 16443154611) (lf 132506722107568) (lf 138554572243056) (lf 16443154611))) (node (node (lf 100066162573463) (lf 4362592303) (lf 8658067521) (lf 100066162573463)) (node (lf 106113677861009) (lf 12470512451469814947858) (lf 131951596797976) (lf 106113677861009)) (node (lf 61026184060971) (lf 1908841) (lf 138550948364346) (lf 61026184060971)) (node (lf 101167352135846) (lf 139104933028083) (lf 101167352135846) (lf 101167352135846)))) (node (node (node (lf 15944059559947) (lf 101717107875993) (lf 4722911483303528431672) (lf 15944059559947)) (node (lf 120409073901723) (lf 106115221553312) (lf 3178821) (lf 120409073901723)) (node (lf 3288670247) (lf 136354006220952) (lf 102265185058846) (lf 3288670247)) (node (lf 106114751783057) (lf 68727060930667) (lf 131955220676686) (lf 106114751783057))) (node (node (lf 113261375783055) (lf 103916399583387) (lf 1990843) (lf 113261375783055)) (node (lf 88521357582479) (lf 1695823) (lf 3187075) (lf 88521357582479)) (node (lf 58827831894059) (lf 14832853149) (lf 126455514972206) (lf 58827831894059)) (node (lf 102816619602099) (lf 1974385) (lf 138553095848026) (lf 102816619602099))) (node (node (lf 12080840853) (lf 106115557187757) (lf 1056879) (lf 12080840853)) (node (lf 88521357631633) (lf 62127843418129) (lf 136349106503696) (lf 88521357631633)) (node (lf 4094042157) (lf 14497218720) (lf 136351656640566) (lf 4094042157)) (node (lf 12685058197) (lf 65428660052019) (lf 12685058197) (lf 12685058197))) (node (node (lf 3246771085906328846344) (lf 4228341791) (lf 14167680481138641338432) (lf 3246771085906328846344)) (node (lf 1417385) (lf 6241853525) (lf 86871887822876) (lf 1417385)) (node (lf 4058562945234340462606) (lf 132506789404841) (lf 128655746220096) (lf 4058562945234340462606)) (node (lf 31339772813337) (lf 138554908754100) (lf 31339772813337) (lf 31339772813337))))) (node (node (node (node (lf 141838208024582) (lf 66524279136297) (lf 8121147447) (lf 141838208024582)) (node (lf 7969822190145161576584) (lf 4722659250934311747616) (lf 3195173) (lf 7969822190145161576584)) (node (lf 30239724216359) (lf 4353854987594686316566) (lf 113260167282716) (lf 30239724216359)) (node (lf 96768768688294) (lf 136355080093864) (lf 1785946) (lf 96768768688294))) (node (node (lf 1171471) (lf 106115288604825) (lf 136904835801273) (lf 1171471)) (node (lf 2213753419977885646860) (lf 47834057990151) (lf 3342667) (lf 2213753419977885646860)) (node (lf 15637749927) (lf 423388948615217178) (lf 119857371365406) (lf 15637749927)) (node (lf 106114751733905) (lf 138554371817644) (lf 126458199326806) (lf 106114751733905))) (node (node (lf 97316511015049) (lf 1548349) (lf 2072701) (lf 97316511015049)) (node (lf 1318945) (lf 4058707078566841466894) (lf 86871082516496) (lf 1318945)) (node (lf 129204361732267) (lf 6376087583) (lf 138550143057966) (lf 129204361732267)) (node (lf 133053390684339) (lf 132507057856721) (lf 138553901154406) (lf 133053390684339))) (node (node (lf 47830836387863) (lf 139101174472885) (lf 974911) (lf 47830836387863)) (node (lf 106113677910161) (lf 16174948497) (lf 100065759117336) (lf 106113677910161)) (node (lf 11879686285) (lf 4353927054535982596134) (lf 117660227125306) (lf 11879686285)) (node (lf 4353710855362368126998) (lf 16443662515) (lf 4353710855362368126998) (lf 4353710855362368126998)))) (node (node (node (lf 22541666230281) (lf 66524279021593) (lf 7986798679) (lf 22541666230281)) (node (lf 32437673631771) (lf 106115557171361) (lf 3211559) (lf 32437673631771)) (node (lf 100617059377319) (lf 1761430) (lf 128653330300956) (lf 100617059377319)) (node (lf 26941189333009) (lf 58830516477995) (lf 1982578) (lf 26941189333009))) (node (node (lf 43433863667727) (lf 1531963) (lf 136904768684216) (lf 43433863667727)) (node (lf 121508719730843) (lf 4899528713) (lf 3162467) (lf 121508719730843)) (node (lf 15637881001) (lf 1810525) (lf 133051511095326) (lf 15637881001)) (node (lf 1466419) (lf 7584210991) (lf 136353804124246) (lf 1466419))) (node (node (lf 7674638256168252850316) (lf 68723839311931) (lf 576529479028670524) (lf 7674638256168252850316)) (node (lf 18144022437905) (lf 13960339598) (lf 113259361976336) (lf 18144022437905)) (node (lf 128654538801323) (lf 14832836817) (lf 113261912113206) (lf 128654538801323)) (node (lf 7852171285) (lf 132506990739664) (lf 138554169589866) (lf 7852171285))) (node (node (lf 118208171548823) (lf 9298010295745849426076) (lf 576525630872207422) (lf 118208171548823)) (node (lf 106113677893777) (lf 63228026216531) (lf 119856968712216) (lf 106113677893777)) (node (lf 15906218125) (lf 15571148966) (lf 131953878499386) (lf 15906218125)) (node (lf 101717107859607) (lf 68727597867093) (lf 101717107859607) (lf 101717107859607)))) (node (node (node (lf 11275534473) (lf 106115288719529) (lf 66528305946681) (lf 11275534473)) (node (lf 50031738740763) (lf 106115490054320) (lf 3326259) (lf 50031738740763)) (node (lf 100067236446375) (lf 14564384921) (lf 138548935098396) (lf 100067236446375)) (node (lf 106114751783085) (lf 15906726059) (lf 119860592590926) (lf 106114751783085))) (node (node (lf 113811198828687) (lf 279255615845777434) (lf 2072763) (lf 113811198828687)) (node (lf 8117414157133615890572) (lf 12175328513094859710474) (lf 3260781) (lf 8117414157133615890572)) (node (lf 32438747504683) (lf 51133398229021) (lf 105564793733166) (lf 32438747504683)) (node (lf 63225610002451) (lf 7449927759) (lf 131956025983066) (lf 63225610002451))) (node (node (lf 5570224147) (lf 68723570860061) (lf 16980484285) (lf 5570224147)) (node (lf 35736342732825) (lf 44535523155985) (lf 128652524994576) (lf 35736342732825)) (node (lf 3288703019) (lf 14765719760) (lf 128655075131446) (lf 3288703019)) (node (lf 12685090997) (lf 1085497268139327664) (lf 136355683172466) (lf 12685090997))) (node (node (lf 117658348617879) (lf 4362592287) (lf 8658034801) (lf 117658348617879)) (node (lf 12953329817) (lf 6241820755) (lf 133051108442136) (lf 12953329817)) (node (lf 4058562945784431853606) (lf 66528037642343) (lf 1572928) (lf 4058562945784431853606)) (node (lf 101167352135830) (lf 136905641320629) (lf 101167352135830) (lf 101167352135830)))) (node (node (node (lf 24740957921293) (lf 136901614297257) (lf 4722911483302723125304) (lf 24740957921293)) (node (lf 119857371906203) (lf 178126521466952) (lf 3260741) (lf 119857371906203)) (node (lf 3825541159) (lf 1794139) (lf 105563719991326) (lf 3825541159)) (node (lf 132504104607919) (lf 13429734148749316948012) (lf 133054732320846) (lf 132504104607919))) (node (node (lf 1187857) (lf 12685107371) (lf 1925339) (lf 1187857)) (node (lf 87971601793174) (lf 44535523139655) (lf 3219847) (lf 87971601793174)) (node (lf 58827026554891) (lf 16980353181) (lf 128654538260526) (lf 58827026554891)) (node (lf 133602945179827) (lf 4722875450107926216784) (lf 128658296356966) (lf 133602945179827))) (node (node (lf 12080873621) (lf 106115557187741) (lf 1056863) (lf 12080873621)) (node (lf 106113677910173) (lf 62127843385361) (lf 138548129792016) (lf 106113677910173)) (node (lf 12684992683) (lf 63229100089443) (lf 138550679928886) (lf 12684992683)) (node (lf 16443220149) (lf 531488535422451794) (lf 16443220149) (lf 16443220149))) (node (node (lf 3246879176145877778452) (lf 4228309039) (lf 3162371) (lf 3246879176145877778452)) (node (lf 1482921) (lf 1761367) (lf 95667980976156) (lf 1482921)) (node (lf 97318524510375) (lf 136904835915945) (lf 131954281152576) (lf 97318524510375)) (node (lf 66524279136309) (lf 138555110105268) (lf 66524279136309) (lf 66524279136309))))) (node (node (node (node (lf 4764803079) (lf 66524279136281) (lf 7986896999) (lf 4764803079)) (node (lf 7969822190145161560200) (lf 4722659250934311682080) (lf 3260709) (lf 7969822190145161560200)) (node (lf 30239724199943) (lf 1769687) (lf 117658213859356) (lf 30239724199943)) (node (lf 96768768688270) (lf 136355549880488) (lf 1884262) (lf 96768768688270))) (node (node (lf 25840603766799) (lf 136902151184553) (lf 136905574121688) (lf 25840603766799)) (node (lf 3394471143134332141588) (lf 12027736550504451858438) (lf 3162451) (lf 3394471143134332141588)) (node (lf 12416589993) (lf 423388398255423514) (lf 126454441230366) (lf 12416589993)) (node (lf 132504104607913) (lf 7584211051) (lf 128657222615126) (lf 132504104607913))) (node (node (lf 97317584773263) (lf 35738222026805) (lf 576529479565672540) (lf 97317584773263)) (node (lf 18144022470681) (lf 4058707078016750108686) (lf 95667175669776) (lf 18144022470681)) (node (lf 129205167038635) (lf 6376054863) (lf 102266795671606) (lf 129205167038635)) (node (lf 1482805) (lf 132507057856689) (lf 131957099724906) (lf 1482805))) (node (node (lf 47832447000599) (lf 106115557073053) (lf 909407) (lf 47832447000599)) (node (lf 10805829777) (lf 131955422773392) (lf 102264782405656) (lf 10805829777)) (node (lf 15906250925) (lf 4353927054535982366758) (lf 119859250413626) (lf 15906250925)) (node (lf 4353710855362368028694) (lf 16376553650) (lf 4353710855362368028694) (lf 4353710855362368028694)))) (node (node (node (lf 40133852274697) (lf 106115288719541) (lf 7986798647) (lf 40133852274697)) (node (lf 50029859676187) (lf 106115557105825) (lf 3326251) (lf 50029859676187)) (node (lf 127005338443943) (lf 1777753) (lf 131951865233436) (lf 127005338443943)) (node (lf 62126769446959) (lf 495455339820105770) (lf 2031736) (lf 62126769446959))) (node (node (lf 96217938927759) (lf 279256166205636650) (lf 2072819) (lf 96217938927759)) (node (lf 121508719730837) (lf 50033081294923) (lf 3309923) (lf 121508719730837)) (node (lf 15637749897) (lf 68725718605909) (lf 136350046027806) (lf 15637749897)) (node (lf 63225610018867) (lf 7449960551) (lf 138552827412566) (lf 63225610018867))) (node (node (lf 7674638256168252833928) (lf 33539064504349) (lf 16980549853) (lf 7674638256168252833928)) (node (lf 35736342749209) (lf 13960339598) (lf 117657408552976) (lf 35736342749209)) (node (lf 128655344107691) (lf 14832836769) (lf 117659958689846) (lf 128655344107691)) (node (lf 12416622771) (lf 132506990739632) (lf 133057014022256) (lf 12416622771))) (node (node (lf 118209782161559) (lf 4362592315) (lf 8658067577) (lf 118209782161559)) (node (lf 10805813393) (lf 50033618214931) (lf 126454038577176) (lf 10805813393)) (node (lf 8707709976289488486540) (lf 15571148966) (lf 133053390143546) (lf 8707709976289488486540)) (node (lf 100617327796375) (lf 13724918087124272185396) (lf 100617327796375) (lf 100617327796375)))) (node (node (node (lf 2885787659) (lf 106115288719513) (lf 4722911483303528562776) (lf 2885787659)) (node (lf 102815008792731) (lf 106115490054304) (lf 3277117) (lf 102815008792731)) (node (lf 126455515512999) (lf 136903762043033) (lf 95668115193886) (lf 126455515512999)) (node (lf 132503030849709) (lf 15839617194) (lf 126457662455886) (lf 132503030849709))) (node (node (lf 95668115996815) (lf 103916399648939) (lf 1990891) (lf 95668115996815)) (node (lf 1302559) (lf 6241755211) (lf 3285391) (lf 1302559)) (node (lf 58827026571307) (lf 68725718605853) (lf 1425454) (lf 58827026571307)) (node (lf 63225878437907) (lf 7449927727) (lf 133055537627226) (lf 63225878437907))) (node (node (lf 3025491222364862709779) (lf 95509714830349899919687724) (lf 1139544861982818492) (lf 3025491222364862709779)) (node (lf 35736342700049) (lf 44535523123217) (lf 131951059927056) (lf 35736342700049)) (node (lf 3020251149) (lf 14765719712) (lf 131953610063926) (lf 3020251149)) (node (lf 12416622741) (lf 1990771) (lf 138554706460786) (lf 12416622741))) (node (node (lf 117659959230615) (lf 4228341815) (lf 8658034753) (lf 117659959230615)) (node (lf 12953329809) (lf 7852433491) (lf 136349643374616) (lf 12953329809)) (node (lf 4058562945784431853582) (lf 13282196226605859799080) (lf 119859653066816) (lf 4058562945784431853582)) (node (lf 101167352037526) (lf 139104933028021) (lf 101167352037526) (lf 101167352037526)))) (node (node (node (lf 42333143965709) (lf 136901614297241) (lf 136905641238745) (lf 42333143965709)) (node (lf 119859250954395) (lf 47834058006599) (lf 3293509) (lf 119859250954395)) (node (lf 11879653543) (lf 50033349713947) (lf 1294366) (lf 11879653543)) (node (lf 132503030849681) (lf 132507057873069) (lf 136353267253326) (lf 132503030849681))) (node (node (lf 44531361882121) (lf 12685107355) (lf 1925307) (lf 44531361882121)) (node (lf 87971601793166) (lf 61028197556295) (lf 3309953) (lf 87971601793166)) (node (lf 58827831861259) (lf 138553297944732) (lf 131953073193006) (lf 58827831861259)) (node (lf 133603213631667) (lf 4722875450107926216752) (lf 131956831289446) (lf 133603213631667))) (node (node (lf 1237015) (lf 139101174472891) (lf 1056831) (lf 1237015)) (node (lf 10805829789) (lf 16174948559) (lf 85772107743256) (lf 10805829789)) (node (lf 11611234445) (lf 194620672491619) (lf 105565599039546) (lf 11611234445)) (node (lf 1499191) (lf 531488535422451762) (lf 1499191) (lf 1499191))) (node (node (lf 3246879176145877778440) (lf 4228309023) (lf 3293443) (lf 3246879176145877778440)) (node (lf 1482925) (lf 4353854988144777773126) (lf 100066027552796) (lf 1482925)) (node (lf 97318524510351) (lf 136905372803241) (lf 138551351017536) (lf 97318524510351)) (node (lf 35737953558569) (lf 8121147507) (lf 35737953558569) (lf 35737953558569))))) (node (node (node (node (lf 2582715319200744800263) (lf 66524279119897) (lf 7986896983) (lf 2582715319200744800263)) (node (lf 1269787) (lf 4722659250934043246624) (lf 3309861) (lf 1269787)) (node (lf 56628540203047) (lf 14497276054) (lf 119857237147676) (lf 56628540203047)) (node (lf 96768768655502) (lf 1925227) (lf 1917034) (lf 96768768655502))) (node (node (lf 43432789811215) (lf 136902151184537) (lf 136905574121656) (lf 43432789811215)) (node (lf 3394471143134332141580) (lf 5973286983) (lf 3277139) (lf 3394471143134332141580)) (node (lf 11879653513) (lf 14832853147) (lf 128653464518686) (lf 11879653513)) (node (lf 132504104607889) (lf 7584211047) (lf 131955757547606) (lf 132504104607889))) (node (node (lf 114910844559503) (lf 35738222026797) (lf 576529479565672508) (lf 114910844559503)) (node (lf 18144022470673) (lf 1704143) (lf 102264245534736) (lf 18144022470673)) (node (lf 129205167055019) (lf 6376054815) (lf 105565330604086) (lf 129205167055019)) (node (lf 4094074931) (lf 132507057660081) (lf 133056611369066) (lf 4094074931))) (node (node (lf 47832447049751) (lf 139101174472877) (lf 909375) (lf 47832447049751)) (node (lf 12953329823) (lf 50033618231379) (lf 1245208) (lf 12953329823)) (node (lf 12684992653) (lf 4353927053985891008550) (lf 126456320278586) (lf 12684992653)) (node (lf 4353710854812276670486) (lf 2007157) (lf 4353710854812276670486) (lf 4353710854812276670486)))) (node (node (node (lf 10201727113) (lf 101717107974297) (lf 7986667575) (lf 10201727113)) (node (lf 50029725442067) (lf 106115288670369) (lf 3162419) (lf 50029725442067)) (node (lf 127005875314855) (lf 66526426882073) (lf 133051376877596) (lf 127005875314855)) (node (lf 62125695688721) (lf 495455339819909162) (lf 2064508) (lf 62125695688721))) (node (node (lf 113810124972175) (lf 279256166205636634) (lf 2072811) (lf 113810124972175)) (node (lf 6936696433977169445004) (lf 58829979639883) (lf 3342691) (lf 6936696433977169445004)) (node (lf 8560118009301034123400) (lf 51133398294557) (lf 138549069316126) (lf 8560118009301034123400)) (node (lf 63225878454323) (lf 7449960527) (lf 126458467762266) (lf 63225878454323))) (node (node (lf 3422724115) (lf 33539064438813) (lf 16980549821) (lf 3422724115)) (node (lf 35736342749201) (lf 1695886) (lf 119856431841296) (lf 35736342749201)) (node (lf 128655344124075) (lf 14832771233) (lf 119858981978166) (lf 128655344124075)) (node (lf 12685058227) (lf 132506990543024) (lf 136355548954736) (lf 12685058227))) (node (node (lf 118209782210711) (lf 4362592311) (lf 8658067569) (lf 118209782210711)) (node (lf 12953329821) (lf 63228026183699) (lf 128653061865496) (lf 12953329821)) (node (lf 1433647) (lf 1892518) (lf 136351925076026) (lf 1433647)) (node (lf 828762948696850582) (lf 13724936103172250435636) (lf 828762948696850582) (lf 828762948696850582)))) (node (node (node (lf 2730307288387953983499) (lf 136902151184567) (lf 4722911483303528562744) (lf 2730307288387953983499)) (node (lf 120407194837147) (lf 106115489988768) (lf 3350935) (lf 120407194837147)) (node (lf 126456052383911) (lf 16711884953) (lf 100066161770526) (lf 126456052383911)) (node (lf 106114751783081) (lf 1941613) (lf 128656685744206) (lf 106114751783081))) (node (node (lf 113260302041231) (lf 12685107379) (lf 1990875) (lf 113260302041231)) (node (lf 88521357615247) (lf 7315496973) (lf 3342709) (lf 88521357615247)) (node (lf 32438747488267) (lf 16980353243) (lf 117659421818926) (lf 32438747488267)) (node (lf 11289920813158069854226) (lf 7449731119) (lf 136354072559706) (lf 11289920813158069854226))) (node (node (lf 15944596496403) (lf 106115557187765) (lf 1056887) (lf 15944596496403)) (node (lf 88521357631641) (lf 62127843434513) (lf 133050571571216) (lf 88521357631641)) (node (lf 7315234859) (lf 14765654176) (lf 133053121708086) (lf 7315234859)) (node (lf 16443187381) (lf 64329148424243) (lf 138555109113976) (lf 16443187381))) (node (node (lf 1253401) (lf 4228341807) (lf 8657969217) (lf 1253401)) (node (lf 160532187676712) (lf 5704933397) (lf 138548666662936) (lf 160532187676712)) (node (lf 4058562945784431820814) (lf 136905372803303) (lf 126456722931776) (lf 4058562945784431820814)) (node (lf 1515577) (lf 136355885498548) (lf 1515577) (lf 1515577)))) (node (node (node (lf 10470162573) (lf 106115288703129) (lf 136905641238713) (lf 10470162573)) (node (lf 119859250970779) (lf 43435608825863) (lf 3342661) (lf 119859250970779)) (node (lf 12416524455) (lf 423388948615282762) (lf 113260301500446) (lf 12416524455)) (node (lf 106114751766673) (lf 139104396091565) (lf 138552290541646) (lf 106114751766673))) (node (node (lf 2951695242168969052172) (lf 12550758555) (lf 1794235) (lf 2951695242168969052172)) (node (lf 87971601760398) (lf 4058707078566841499718) (lf 83572547584016) (lf 87971601760398)) (node (lf 10994736874783114616842) (lf 6376087639) (lf 133052584837166) (lf 10994736874783114616842)) (node (lf 102266796671155) (lf 4722875450107926020144) (lf 133056342933606) (lf 102266796671155))) (node (node (lf 17044108140563) (lf 139100906021021) (lf 974959) (lf 17044108140563)) (node (lf 88521357598865) (lf 14027448465) (lf 86871619387416) (lf 88521357598865)) (node (lf 15906218155) (lf 1892455) (lf 1523770) (lf 15906218155)) (node (lf 31339772796967) (lf 531488535422320690) (lf 31339772796967) (lf 31339772796967))) (node (node (lf 6789122479188201341064) (lf 4228243487) (lf 3350935) (lf 6789122479188201341064)) (node (lf 12081004712) (lf 4353854988144777773078) (lf 102265050841116) (lf 12081004712)) (node (lf 97318524477583) (lf 136355549880550) (lf 1687630) (lf 97318524477583)) (node (lf 66524816023607) (lf 8121147495) (lf 66524816023607) (lf 66524816023607))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x17661d383a90b29 0x176e2de83ab0a71 0x176c1d383b50a79 0x177601281748bb7) (w 0x13422efc10706cd 0xe9c23545e1804a 0xe122f2c3ff0bc7 0x41c0b945e78246)) (q (w 0x17ae13b85328bd3 0x17b6136826f0a89 0x17be1ff84010b45 0x17c61d283ad0b79) (w 0x17bc2e0840b0b55 0xffc20185508bdf 0x156420685c08be7 0x4e40ba45f38be6))) (q (q (w 0x9c413685308beb 0x120425c848e8bef 0xfea247c0f7036e 0xdcc20d45f983ae) (w 0x17f60e681be8bf7 0xf322ffc0e7017d 0x96c2b8460186ee 0x87c07f46038afa)) (q (w 0x9a412f855c8c0b 0xb741ac425f8c06 0x181e01980bc8c07 0xa62304c26d0509) (w 0x9d428c460b834a 0xa640b0826a8c1b 0x88c302460f852a 0x184619f85808c0b)))) (q (q (q (w 0x184e2d684010bad 0x185610a806900fd 0x99c30bc193052d 0x186e09484268c33) (w 0x3fa30ec19701fd 0x18862a1861f8326 0x150a311c0330309 0x15ba310c621032e)) (q (w 0x1222312c5630802 0x187a23fc0f708fe 0x2642c14489832e 0x189e13785488c3f) (w 0x66c14946298ae6 0x18b6236852e8c57 0xdb2317c2eb0641 0x14f2318c10d06f2))) (q (q (w 0x3fa319c53906ee 0x10a421581db0252 0x68414b463582c2 0x18d231cc2670c6f) (w 0x3cc14a8299062e 0x16a31dc2150c6b 0x1622056c1d9015a 0x18fe2c2863d874e)) (q (w 0x190628a82790a61 0x190413f82770a31 0x764054805a8c83 0xa5403486150176) (w 0x149a054c21501e6 0x160230ac529074a 0x16ba321c51d068e 0x1452322c5bf05d6))))) (q (q (q (q (w 0x14ca28ac51b04e2 0x145628a827304fe 0x6541e7815f0305 0xd242ce453385ba) (w 0xd6c29346478a5a 0x9fc0bb46498a56 0x19361c183cc8c97 0x193e1d683a70b89)) (q (w 0x19460e883e30385 0x194e0858197030d 0x195620584050b51 0x159c292808b0a11) (w 0x17141d8853c8caf 0xeac1d2853a8cb3 0xfa420c46598cb2 0x94c09c82308cb7))) (q (q (w 0x3e407e82288cbb 0x106618784188cbf 0x4ac330c3a30799 0x153c08385ae8cc7) (w 0x11161cc84448ccb 0x5d2333c1d304d5 0x63c1df46698312 0x11ee25c847a8cd7)) (q (w 0x4ec07b80030902 0xfa4296413b826a 0x19be03081e48cdb 0x1122336c66d0a5d) (w 0xfa4224467184a6 0x19d608081e48ce7 0x19de0d2826b0525 0x150233cc0f901f6)))) (q (q (q (w 0x79233dc56f0272 0x41c0bc467d820e 0x7860d881e08cff 0x1a062b981ff0b19) (w 0x78a341c18f02e9 0x6c40f1468580c2 0x5840c24687840a 0x84c149468982b6)) (q (w 0xf1e1e383a08d17 0x129624c84b90949 0x14d2346c2dd06a5 0xc3c20d468f8066) (w 0x118422d85fa8d23 0xefe1cc83be8d27 0xe0a34ac373082d 0x1a5e1e583cf0252))) (q (q (w 0xf3a34cc0dd06ad 0x75c1fc469b85ba 0xd8a34ec4250856 0x6c41ef469f820e) (w 0x1a861b983bc87bf 0x1094214812b0701 0x1a96094842a8d47 0x19aa353c3990775)) (q (w 0x163c2c3868f0732 0x1624218843b059e 0xb4416f82dd0992 0x19ae232845b058e) (w 0xb2616f802f0591 0xb1a347c033059d 0x48c08946a985ba 0x1614355c36f06d2)))))) (q (q (q (q (q (w 0x139c2c682050d26 0x1ac18683110a92 0x1624185830500de 0xcfc2c0868f0d52) (w 0x18442c146938b06 0xa640e982968c23 0x3ec07e81a90d5b 0xc23d84988d5f)) (q (w 0x73c14a447b8536 0x15fa24cc5fd037e 0x8a2358c5830682 0x1ace14b8295024a) (w 0x1ad62bf83450b01 0xa5235bc2130529 0x1a4a35cc29902c2 0xcd4225466b8cd6))) (q (q (w 0x9e4125822e8d27 0x1af6088836e8d77 0x1f235fc3fd08d5 0x8c203ec00b0416) (w 0xc4418346c18116 0x1b1623a82828d87 0xf32363c47708d5 0x24c19146c9834a)) (q (w 0xbb4173847a8d97 0xabc046832285cf 0xf2c0b283a285db 0x31c26e447b87a2) (w 0x4c02644bf897e 0x1b361db846a8027 0xd8206fc0df017d 0x47408a46cf86e2)))) (q (q (q (w 0x1b4e13482948da3 0x1a1224fc49f0535 0xa8415f468584fa 0x94c048822e857f) (w 0x1b5e16883ba8dab 0xa6235dc0930d75 0x38405d46d983ee 0x1b7607982948db7)) (q (w 0x7c236fc1a50525 0x18c18046e1822a 0x1b9604983208dc7 0x1b9e1bd810f06d5) (w 0x179e1b485e706dd 0xd4a374c0930461 0x24c11946d78dae 0x1bb609183808dd7))) (q (q (w 0x105224ec49d0535 0x1bbe1b983ff08e6 0xb0a378c0270581 0x129414d46f3804e) (w 0x1bd61508360894b 0xf2a37bc2430525 0x3d428a46f986ee 0x1b1610486c48a2b)) (q (w 0x79a37dc2170851 0x9f40f146fd84ea 0x1b0613c86c08dff 0x11aa379c3490de5) (w 0x11f40014701881e 0x11f624080f68007 0x3da240c48301ed 0x121c07b4483890a))))) (q (q (q (q (w 0xa6e24d829a81ef 0x12aa23cc4bd08f1 0x12ec24044858972 0x121e25a84b28903) (w 0xa6a241c4b50905 0x12a4001429b896a 0x126e254849c8007 0x124a246c4970919)) (q (w 0x9dc32e4493892e 0x12761a186ca892f 0xafa254c33f0c5d 0xf4215fc3ad055e) (w 0x59407c84ab8706 0xc7a259c6970746 0x1b440f844b5855e 0x12ee12586088973))) (q (q (w 0x1bfa25ec2af0649 0xebc235462f80ce 0x1a5e32c846a8cbb 0x1a4a28ac0e50a29) (w 0xcd4176469384a6 0x1bc616b86f08d97 0xd5a37bc1f70ded 0xd6c1ed470385ba)) (q (w 0xf5e1eb832087b7 0x1bd2382c0910641 0xf5c36a46f5875a 0xf5e04882530892) (w 0x1c1e187806305fd 0x1bba384c3fd0cb5 0xcd4338470b87d2 0xa540b081a88ce3)))) (q (q (q (w 0x96414b470d8532 0xf2414c470f8342 0xf661ec86d48e23 0xf5a389c40708d5) (w 0xf9c33843d7866a 0x1c5e10b842a8e2b 0x1c6604683350641 0xa640b081270351)) (q (w 0x49e0548215052a 0xc1a252c4a505e1 0x69c14b471b80d6 0x1c7e1ae83dc8e3b) (w 0x1112036c06d0611 0x76c1fd444587d2 0xa5405680848e43 0x1c8e0de81f0815b))) (q (q (w 0xa62392c2af0581 0x85c1494727834e 0x1cae11382988e53 0x1cb61fa8211084d) (w 0x1b3e150835b0d9d 0x10aa397c1db07f1 0xea431947318436 0x3ec1fc46338766)) (q (w 0xb441e747338702 0x1cde12c82928e6b 0x2f239cc1bd0dc1 0xe0206cc02f01b2) (w 0x1cbc14a473b8252 0xbf617582fc8e5f 0xa5239ec35b06c1 0x5a414b473f842e))))))) (q (q (q (q (q (q (w 0x1d0e0d083cf0e83 0xbfa3a2c11d0225 0x101c031874785d6 0x1d2e0d581f08e93) (w 0x12a23a6c3f50851 0xbac18f474f8122 0x1bf60d886fc8ea3 0x10aa3a9c37706d1)) (q (w 0x1cbc2144755844a 0x1d5e1fc84268e5f 0x2fa3acc1db084d 0x1174339475b80d2) (w 0x1d7e18983088ebb 0xa121dfc3a5077d 0x5fc3a24761831a 0x6760ce81848e8b))) (q (q (w 0x60a3b1c1950309 0xe4c1e74765829a 0x98410f82948ecf 0x1dae13082948ed3) (w 0x136026812d0025 0x60a096c123022d 0x101c3a3476d821a 0x1dbe04884968e8f)) (q (w 0xe323b8c2af0645 0x4040bb438d8272 0x1a7439986a28ee7 0x19d633a836e8d47) (w 0x65607c81950c99 0x7d2399c35b06cd 0x63c26347758222 0xd9608383648eef)))) (q (q (q (w 0x8b23bcc1a10e6d 0xc3c377477b8272 0x1d2e080874a8efb 0x23e04780570149) (w 0xe023bfc2d70de5 0xac261478186de 0x9426547838052 0xf023c1c7830a3e)) (q (w 0x1940f3478585ae 0x1e2604a80ba8f0f 0x158428f808b0a05 0x14a4045850c8f17) (w 0x11bc1dd478d8ad6 0x60c0ad814c8f1f 0x1e4e13e85488f23 0x1e562a482750abd))) (q (q (w 0x19c2306c60d0a2d 0x9643ca479787d2 0x18140798297042a 0x152413d85348f33) (w 0x9f413c85448f37 0x1e7e13a85488f3b 0x18163cc81930c09 0x70612084390381)) (q (w 0x181610a86050f35 0xefa306c79d0c19 0x117434a479985ae 0x11743cc469588c6) (w 0x147413985728f33 0x15ca3d0c6050f3b 0x45c0c146058c0a 0x1e9607080be8f47))))) (q (q (q (q (w 0x4523d3c11f022d 0x157208ac0bf0066 0x1b6c3d045eb8bd6 0x49408f81828db7) (w 0x1ea61cf8194823f 0x1e8436d80690a91 0x181236dc60504de 0x1a43d246278c4e)) (q (w 0x19323d5c7a10c4e 0x10cc2c747ad873a 0x162c18687090f5f 0x4421c805b0102) (w 0x2dc2c6855f012a 0x7dc22e87ab005a 0x83c36d860504da 0x189c0348219043a))) (q (q (w 0x9c429a405b8f42 0xc2a02dc05b0c0a 0x11a4190408180de 0x8662fb85ea841f) (w 0x151a2f5c2d70585 0x9d62f6855d04ea 0xa5a2aec0810f29 0x1e9c0c145ed81ce)) (q (w 0x61411c82968bef 0x132413785730332 0x18162ae80bd0a92 0x181236dc02d0991) (w 0x181636d80bf00de 0x132413780e30ae5 0xc2c302806f0a92 0x1e8604085488c0b)))) (q (q (q (w 0x39c3d5c57304de 0x5f411d82968f63 0x2f20bec0810c52 0x15743d8817d047e) (w 0xd5c219833c82fb 0x6140cd868f05ca 0xec05e8099012a 0xee2ae817d0c0a)) (q (w 0x1db40e9825901fd 0x162204cc5f7052e 0x2640c4819b0f32 0x10cc21e858f0b0e) (w 0xcc2bf817d0c0a 0x1eac2ae803b0102 0x9040e681c08077 0xa2c0408185016e))) (q (q (w 0x5f401d87ab051e 0xfa42da403b8aba 0x2de040879a8133 0x2da0bec33d06a9) (w 0x10f40a540b78076 0x119c22e83c08297 0x3600680408383 0xb9a11dc2570529)) (q (w 0x3fa11fc2b1055a 0x65c0c982ad84ae 0x1e6c2b98299052a 0x161a2aec6270563) (w 0x9742c7843d0f32 0x6240cd8589052a 0xa64019857f0db6 0x9bc2ae84e68c0b)))))) (q (q (q (q (q (w 0x9f428e455d8a92 0x181236dc5490c4f 0x1e6c05d80750076 0x18a405e855d00ee) (w 0x1db6219855a8c0b 0x161a3d5c26f0ae5 0xec15847b1887a 0x157403b879b00ea)) (q (w 0x1eba01dc6290502 0x17fc019857f0f32 0x6640cd84c90b12 0x1ec4314879b0312) (w 0x47c07f403b8076 0xa5c11c825904ae 0x1814314803b0532 0x89414c403b8f36))) (q (q (w 0xee01d86da80ef 0xfe411cc6ed084d 0x3e40a6811e8563 0x157612e8292823f) (w 0x11221b0c40506c1 0xdec1b546058656 0x1ece1d5846a8f37 0xb2a1dec18f0779)) (q (w 0x1cda018c2df0062 0x85c0f847b5842e 0x15bc18784e48f6f 0x1eee04085808f73) (w 0x2f405583270139 0x1632055c30d06aa 0x1932193c4e7061e 0x85c19347bd82d2)))) (q (q (q (w 0xb940cd8299064f 0xd640558033005a 0xc9c14a40ab861a 0x1e7c11587bb0156) (w 0xa62055c2790a3a 0x1efe0cb83278426 0x2ae13680ab0ae5 0x7c23e0c26d0ae5)) (q (w 0x9e428e47c383a2 0x1f0405580e70f8b 0x64c13382928157 0xf3c0b480fe8f8f) (w 0x1f2e0e181f08f93 0x5a40c181110c99 0xda3e6c0f902b6 0x14d2299c1870a66))) (q (q (w 0x42055c2770156 0xa6405681970332 0x38402d857306aa 0x9dc136830d0a6a) (w 0x1e0a055c7c50156 0x7c2056c2dd05c6 0x1982070c7cb046e 0x89c36e47cf86fa)) (q (w 0x1ec423484bc8fa3 0x15fc21c858b05d6 0x187c18585810d1e 0x1a3c2bf44bd810e) (w 0x123624684a28fa7 0x128e129808b045d 0x17d23eac3b108d5 0x5941e347d78762))))) (q (q (q (q (w 0x18ce1db8632878f 0x1da23ecc06f0b01 0x11c425d40e981d2 0xefe23783be8977) (w 0x1d1a339c46d0ce5 0xd041764747867e 0xafe1a082be85db 0x1b2a38cc3430e31)) (q (w 0xea43c246cb8682 0x1c2623687088ed3 0x1f3a3c2c0f90f59 0x11b435f47ad81f2) (w 0x1bc61a486f08f9f 0xc92383c3470e0d 0xcfc18f47db867e 0x1d261a187488fbb))) (q (q (w 0x1b8a3efc27102e9 0xeb43994347868e 0x19d620186748dc7 0x11121c6c3b10719) (w 0xd0432e444588e6 0x1bc61d486f08e67 0xbf2383c4010e0d 0x101437142fd867e)) (q (w 0xcfe19f87508dc7 0x1d462b1840b0acd 0xa4a3f0c3350ce5 0x5323f1c20d04c6) (w 0xa4a3f2c18302be 0x83407f47e7841a 0x19ca3f5c2130fd3 0x39c14c467384a6)))) (q (q (q (w 0x1fbe0e781f28fdb 0x1fc63f580ff0526 0x2fa3f9c0e70179 0x61c073829903d6) (w 0x9dc29a87c10f3e 0x1fde0e781c28feb 0x1ab414980b90fdd 0x1f043fa879f041a)) (q (w 0x1fb610b87ec8fdf 0x60c1e681110706 0x3fc3cf815b02d2 0x170a3f7c7c10fde) (w 0x17b23fcc59f0542 0x7d23f7c7c10fde 0x84c08582990172 0x1f043fa879f0fde))) (q (q (w 0x1fd613b85348fdf 0x19323f7c7c50fde 0xda3fdc1110216 0x44437647fd85ba) (w 0x15ca3ffc42703e2 0x1f143cf826d0fda 0x200608882388fdb 0x7d22f5c2a10bd5)) (q (w 0xe141b548039002 0x4bc0ad80fe900b 0x2e41bf800f0522 0x6ec28e802d00d2) (w 0x60c0c381f503e2 0x14b42fd8524801f 0x17ec2c2412f8a52 0x11741bfc58d0b12)))))))) (q (q (q (q (q (q (q (w 0x1fb43f780ab08c6 0x1fbc13c800f03ee 0x1e7c3e0836f0fda 0x118c22e812e801f) (w 0x1fb43f780ab04f2 0x11742fd412f83ee 0x7dc055c0ab08c6 0x17ac26c48078b0a)) (q (w 0x201c2ce85c10b56 0x8c3f6846908ce 0xb40198589016e 0x61c1b787ef025e) (w 0x147405c8290825f 0x7d40f887cb039e 0x9e4115800f025e 0x3e0c387c10f3e))) (q (q (w 0x130a097c6710a45 0x2ac296422b81ea 0x14943f785290fda 0x9e43cf800f0222) (w 0x175a055c7c10db2 0x1f022f5c5c306e6 0xc641ac46d98532 0x2fc01682e5100f)) (q (w 0x44402d80b7022a 0x7ac3f787ed0216 0x2ac3cf800f0db2 0x3c07387c0801f) (w 0x2ea007c2790a3a 0x3c29a405b80d2 0x36c369400f84ee 0x2de21687ca8157)))) (q (q (q (w 0x47407040bf823a 0x9de06d876a822b 0x70600781890381 0x1fd426482d70fa5) (w 0x1b4c0cc85728da7 0x1b4e3fa800f04da 0x147236cc2eb0fb5 0x201213cc2790da6)) (q (w 0xfcc3ff46d38222 0xdcc2e947d38376 0x9e40e047db8b7e 0x15cc10b858c8383) (w 0x161a136c79f04da 0x10c421d858f077e 0x1fb600782790312 0x83c19580e706ad))) (q (q (w 0x140404887bb05d6 0xb943e982770b16 0x163434780ff0b06 0x9b43e283b90f3e) (w 0x1f040cb81930332 0x83e3f6800f0fea 0xf04136c3730b09 0x9e40c4846708ba)) (q (w 0x1fd40078111041e 0xfa42d642798f3e 0x9b40e0479f8b52 0x65c13c8805041e) (w 0xee410784110f82 0x16220e0c7f5001e 0x3c3fa87c10336 0xa8417e400f8382))))) (q (q (q (q (w 0x83e157838e8383 0x1e4c3f582170f99 0x9e60cd8299052e 0x7ac0c181410abd) (w 0xbf60cd800f0fd6 0x18ac00782590abd 0x3c2af438f85fa 0x60c11a81f08f83)) (q (w 0x1f0412b80ff0216 0x66c17e862b071e 0xbf4079807085fb 0x153a17ec51d04f2) (w 0x10cc21f855b0d96 0x9f42a5860d04fa 0x147413e84fd0a3a 0x14740778278871f))) (q (q (w 0x13f4354838e89fb 0x10f428e827d0aa6 0x95c3e4438f8c1a 0x1ca41c144fd8336) (w 0x444085819b09fa 0x18363da87f089fb 0xf4227ec3c309f9 0x18343fd84fd0ffa)) (q (w 0x60c0c282fd0216 0xab227ec19b071e 0x3d427e460d84b2 0x7ba13cc51d04f2) (w 0x18ac11a860d0216 0xbf413c81410fd6 0xb7425941ef871e 0x7be0f787c0846b)))) (q (q (q (w 0x14d213cc1a10f69 0x7be0f7851d04fe 0x1a2a17ec27f0a39 0x9fc2a1438f834a) (w 0x1c8c3ab44fd8a5e 0x1a2e07d811d0252 0x12a23e2c12301c1 0x1f4e04684a9866a)) (q (w 0x1c8e39c811d0e45 0x16342c783e90b15 0x7e00f816c8e73 0x5b610b84390e71) (w 0x16223f6c0370309 0x7bc2c685850d2a 0x1b4c0b6821703ee 0x84c10b853503de))) (q (q (w 0x1a560dc80fe82db 0x173239bc1930e6d 0x16da3f7c5d107d2 0xa4a3f8c511066a) (w 0x14ba3fac225032e 0xc5c03947fd8866 0x6e41fc47ff8622 0x63c2614805837a)) (q (w 0x20261c186608987 0x7cc0fa810f0d29 0x20361be87569017 0x1d5a407c2a10a3d) (w 0xa62408c22506f6 0xef2409c22301e6 0x41c2a543bd8732 0x3c11848158b2a)))))) (q (q (q (q (q (w 0x20661e28426902f 0x206e22a834d0851 0x20761da83b10b75 0x1bd240fc08b0a0d) (w 0xa52410c40506b6 0x3c3eb481b9036 0xa4c40c881a9047 0xe361ad838c9033)) (q (w 0xfd440dc1a101fd 0x1b7e14986df1032 0x3fa3bdc00f0ef5 0x2096131881984ce) (w 0x9432548278dbe 0x20ae22784269053 0x1b7e41386df06fa 0xf32413c3f1084d))) (q (q (w 0x9ec2a2482d88a6 0x24c40f482f801e 0x8941108818903f 0x1bd42bf48198dbe) (w 0x16141ad84090b02 0x162c2a483050d52 0xddc211842f0b0e 0xf2a37ac42d06e2)) (q (w 0x20c621284550696 0x11341e6828f06a9 0x206437a88310842 0x3fa37ac6df042e) (w 0x89411086f5073e 0xabc24e46df8dbe 0x1bd6219855e893b 0x13a240cc14f003d)))) (q (q (q (w 0x78a418c06700c2 0x154a419c1b10812 0x20de2a288358272 0x1b7c22a81d707ed) (w 0xe342d74839885a 0x20ee2d885b50aca 0x20f614783c706ad 0x786007840903c1)) (q (w 0x20fe048809309f1 0x21061a083430a3d 0x20d60f2883502f1 0xe36295838d0a49) (w 0x151241ac81d1069 0x158a41ac83503ca 0x210e272851900c6 0x20c427180630a99))) (q (q (w 0x138c1c6852689c7 0xc2602e83091086 0x1462271c5f3106a 0x152a1c6c527071a) (w 0x16fa2a6c5530e4a 0x41c37f85670362 0x138c1c683090a9a 0x2b440e883b1082)) (q (w 0x17cc3d387e50a6a 0xb441cb81f706d2 0x4e4107430985ba 0x1fac184438d8762) (w 0x3cc073835103de 0xe7c41e83d1052e 0x10cc21786df1072 0x20b2184c42d0862))))) (q (q (q (q (w 0x3c0ba42898512 0x68436487e889c7 0xa241848451079a 0x5cc08385848a9b) (w 0x14d43ca83b10272 0x10bc2a485870abe 0x1d3c2af45f38866 0x15341b485f28d93)) (q (w 0x11441e681890336 0xa4a144c2890612 0xa52184c289105a 0x4e42af454d84c6) (w 0x161408381730be7 0x192a392c81d0b0e 0x159c28c8025020e 0x1c9429a474f898e))) (q (q (w 0x10cc18481890336 0x14d44178549085e 0xc240cd843306d2 0x4e441f82328e4b) (w 0x66c29a842f0b0e 0x39c077855f0612 0x1b840d587f7052a 0xc240d2819b085a)) (q (w 0x149a3cac4330512 0x1e9e09c84d3004a 0x1d223cac3690f29 0xec42c347eb861e) (w 0x1fde3fb86e0905b 0x10cc0738369052a 0x66c0d28289085a 0x943eb42898612)))) (q (q (q (w 0x159426782890a46 0x14d43e087950b62 0x62421784310866 0xa26184819b034e) (w 0x1c92184c02509c5 0x41c2e042898512 0x4e418444e38ab2 0x38c14b43098762)) (q (w 0x8be007822e81c7 0x1c961db802b0c95 0x12da1efc2eb07bd 0x7240db83ed0926) (w 0x154c08385ba8393 0x165a1f6c1770fae 0x1582249c3b70762 0x6723cac00f0076))) (q (q (w 0x67c14b419d805a 0xa841d982c28faf 0x20d601285209063 0x7ee10181fb08fd) (w 0x2f206cc09501b1 0x12841524203805a 0x128600786e8854b 0x109a374c00f08d5)) (q (w 0xc5c214483986ee 0x436086879a9077 0x92c238800f0505 0x1e6e04585048507) (w 0xa0a41ec2e3079d 0xe2419141ff83fe 0x99407f43898896 0x21160d8822e9083))))))) (q (q (q (q (q (q (w 0xa6408f82611081 0x211e0778841852e 0x21261f982210851 0x18aa251c00f0945) (w 0x1fa0e6c1cf039a 0x1fe0e981d90022 0x1b7217ac2f507dd 0x10bc1e3421f843e)) (q (w 0x3fa1e3c35708aa 0x63425d43ef8442 0xe361cc838c8977 0xd8c1b382a906e9) (w 0xd8e30283568553 0x8b2026c04d07a5 0xd9e0d8822d801e 0xdd607f82210529))) (q (q (w 0x169a302c00f0fa9 0xb441df46dd8f66 0xf7417a83e08fab 0x121425b835d05eb) (w 0xd5a1eec47d08fe 0x8ba072c0e505c6 0x94341447d8486 0x1a0e0e882b0890b)) (q (w 0x3c35f484b8472 0x213e1fe85a8909b 0x1cb239dc73b104d 0x1afc2d448518702) (w 0x214e00785e28b53 0x21560e781d303e1 0x1f2a42bc10b0f95 0x1fa42cc1770202)))) (q (q (q (w 0x66c370407f81f6 0x144a42dc21706ee 0x16ea42ec50f07d2 0x174a2f8c5f10c9e) (w 0x177a327c401080e 0x103c31745df8542 0x5a40b086008c5f 0x21861d285b290bf)) (q (w 0x1662431c60d0c55 0x1652432c3af074a 0xdba433c3b7076a 0x201441c41138226) (w 0x21ae033874690d3 0x1b8e08382a10dc5 0x21b61db83ab0b31 0x16ca437c3b70afd))) (q (q (w 0x1822438c50d011a 0x5c6049823102e2 0x8ba118c2a106c9 0x101c28743658356) (w 0x21ce08787ca8c13 0x5c6235824b02e1 0x1b8243ac77303e9 0x16a42d548778d2a)) (q (w 0x48609081f48b53 0x1d1a33dc67b0b91 0x11c40b84879861a 0x1d2c0bb417184e6) (w 0x193c42785aa84e7 0x1d2e08385248c9f 0x16fa2efc40f0bbd 0x195632a85a3080e))))) (q (q (q (q (w 0x1492304c6090a09 0x1982427c52d07fe 0x20a43dc3cd02d2 0xfcc21341218242) (w 0x1bae09c86ea90fb 0xf32392c1890e49 0x10142a8487f82d2 0x1e0c0bb48818812)) (q (w 0xe4418e83e09107 0x90c3348292863b 0xabc3784391902e 0x130e26185288de3) (w 0x175c288876f0b6d 0x1712442c56f0b92 0x11aa443c56b0272 0x3f40d448898c9e))) (q (q (w 0x3c4393488b81f6 0x1dde3bb856a81e3 0x132e2cc818f0995 0x20be01d882f0a69) (w 0x63c263808b0981 0x1e6c2b1488d8f1a 0x223e1d585888f37 0x722448c2590fad)) (q (w 0xf5c224804f05ee 0x31c05286d50e32 0x67c071404f84a6 0x7260d3858881c7) (w 0x182a17bc2130d15 0x10042d0460b8426 0x1dbc2d2468b8b6e 0x189444284010a0a)))) (q (q (q (w 0x173a312c68b0c26 0x1f2a345c5a70802 0x1e7c22446d590aa 0x2ba442c5ad0b56) (w 0x1cc0f9405980b2 0x224e21d8492815f 0x3ac148c19f0521 0x225e17e846a912b)) (q (w 0x172a44cc43b0cb1 0x1c7244dc3b10876 0x10b4327489d81d6 0x22862178658913f) (w 0x16e2451c2a1068d 0x10f434b48a58e92 0xefe0c783be8d2f 0xa4a44ac2651129))) (q (q (w 0x16e2453c1a110fe 0x3fa454c5710126 0x3ac14a88ab84c2 0xffc2df40eb912a) (w 0x10142e9489587fa 0x17443e785cc915b 0x15c409c85ca915f 0x21ce07d88729163)) (q (w 0x21de10b827910ed 0x225644a88ad0b81 0x1d5a456c8af0b9d 0x1b840dc88af8702) (w 0x225423548b3842e 0x3ec08780e0916b 0x22de10981a50526 0x22e610980fb1019)))))) (q (q (q (q (q (w 0xa4a1f8c3f10471 0x22ee0f886e1023a 0x3e40d283790cc1 0x22fe45c8876917b) (w 0x128a460c3e3084d 0x5940d448c38356 0x231e3278896918b 0x23262c586bf0b19)) (q (w 0x13a465c3770e2d 0x136428885b70116 0x1ca2466c5d70ade 0x169a467c88b03b6) (w 0x173a2d4c5a90756 0x9ac39448d18f66 0x1f2a469c0f90252 0x70c37048d58562))) (q (q (w 0x23661cc86a091af 0xdae087812906d5 0x1692148c2590521 0x19da46dc5bb0816) (w 0x1ba42af467781f2 0x1d5c467842691bb 0x20c090801091bf 0x68443f82968107)) (q (w 0x163c00787ce8243 0x21fe2c5858d0abe 0x14442e983d70b6d 0x18da470c56f0bae) (w 0x223c43f463784ca 0x223e03584e690ff 0x8ca471c06909cd 0xd144184233801e)))) (q (q (q (w 0xf6600783d8868b 0x204220cc4010831 0xdf442d481181f6 0x1a8623986a09063) (w 0x22e22efc3b30bbd 0xbf40b6485b8dbe 0x8c61d9823082db 0xfb2446c88d0985)) (q (w 0x11b420b43ed801e 0x1b361a486cc9173 0xf5a472c2170ead 0x3c41943d7801e) (w 0x1a861d386a09067 0xf7a1a0c3410ee1 0x102c11843df881e 0x1bae00786ea8463))) (q (q (w 0x1b321f6c81d07d9 0x1fbc20c46cd84fe 0x106627885cf0b4e 0xa6438682570229) (w 0x1dc60b78115852a 0x16414b81630351 0x834109809504b6 0x9640714163842a)) (q (w 0x239e0af80fe81c7 0x23a6131888b0fcd 0x1532193c1a3064d 0x55c116454d841a) (w 0x23ae3a485b282af 0x13c429485cd1132 0x16a40b788c70756 0xbf446845a985fa))))) (q (q (q (q (w 0x1ecc27848d18c9e 0x16a436e82fd061e 0x16a632782fd11a2 0x10f421d812f0a31) (w 0x14bc27c866d0a4e 0x13dc44d88a4825f 0x1aa4249466d87d2 0x170c25485088dbb)) (q (w 0x164a254c6570b5e 0x13da3d9c7470d52 0x210c26e84eb0ce2 0x10f421d87b300c6) (w 0x4bc33683b70dba 0x193c44b85a90762 0x1b34354859a825f 0x16a4327812f0a56))) (q (q (w 0x1ee433884ea825f 0xec4277843d0876 0x13cc27b83e908d6 0xbf4097830f09ba) (w 0xcd4442412f8c9e 0x10ec2b185a104a6 0x14141d885a5087a 0x4bc23584eb8b5a)) (q (w 0x2382097c64f05fa 0xec42e4843d0876 0x3bc079812f08d6 0x4be07382fd0c9e) (w 0x148a2d4c80f0a49 0x10e421b85190ede 0x1dbe07388968cdb 0x10d42cb86a90b89)))) (q (q (q (w 0x1dbc1db83b10756 0x10dc31247b3825e 0x1ecc21a84390c4b 0x20b2097c12f01de) (w 0x227c097876f085e 0x94c360412f825e 0x13e19a804e8d83 0x10ec32b85670b5e)) (q (w 0x142429285c3117e 0x5bc2ed881d09a2 0xed417e841103ba 0x143402785b28caf) (w 0x1e342e884d50ad6 0x74405747b385fa 0x1ecc41c837711ca 0x20b421e843b0a3a))) (q (q (w 0x7743b783ab0cae 0x3d407782170822 0x195e073812f0c76 0x195c36f88a10edd) (w 0x13a32bc12f02de 0x15a42d887b38116 0x172c293850b09a6 0x1dbc1d88435086e)) (q (w 0x3d4077841103ba 0x39c32b843905fa 0x195e32b842d025e 0x203e29084070a55) (w 0x135c2e383bd0b99 0x171e22f84070baa 0x13342d283bd0b4d 0x237c1b885c70b5a))))))))) (q (q (q (q (q (q (q (q (w 0xef622f821702de 0x10f41de8869015d 0x39c31d80f5042e 0x171e09786570caa) (w 0x4bc07a87530779 0x16d21dec6570caa 0x175426b856d0f66 0x1e6c02785a08b6b)) (q (w 0x101c2d684cd0ac6 0x171c1de843b0b6a 0x3d4097841103ba 0x203c077860905fa) (w 0x192a027c0e70cae 0x173401283bd831e 0x135e22f840709ae 0x158c012818f0be9))) (q (q (w 0x135c26685a50b4e 0x23a421987cb0202 0x203c02786df085e 0x4bc07a821702de) (w 0x195c22f80e705fa 0x135e03981f4809f 0x131c012864b0202 0x13022dac439042e)) (q (w 0x4e441180250d82 0x4041b287b68b8f 0x22c12980250c96 0xd962e3850b09a6) (w 0xd9426d83090b95 0x63c26943658b6a 0x205c2dac139110e 0x22343bb87290486)))) (q (q (q (w 0x117c21c83650312 0x90c3bd875086cb 0x6ec07f81a10e52 0x5bc46d86e10356) (w 0xf8c05745c7842e 0xd9433c85c71072 0x147421a8439042e 0x13c32b80f501de)) (q (w 0x10b4097863b01ce 0xe64350404f809e 0x1dc21b2c4ef025f 0xd9427645c7809e) (w 0x193c20c865b061e 0x7dc14b81890b1a 0x1f3a1b2c5c7009e 0x16342c183350eba))) (q (q (w 0xd922fac2430a02 0x176c21f85f5087a 0x5bc02785c702c6 0x17442f5869082c7) (w 0x106a1b2c5d709ee 0x174c2e6830f0fb6 0x7dc1b2816309e6 0x16920b1c64f0b8e)) (q (w 0x169c0c7812f087a 0x16b42d584cd0b46 0xe141b4416382c6 0x49c0b181150426) (w 0x158a08ac04f02de 0x45443f41278f72 0x58e1eb85b2822b 0xa521b2c2530fc1))))) (q (q (q (q (w 0x1fa414883d7855a 0x454071804f064e 0x1e94021829881c7 0x10e03482150152) (w 0x2372071c0e310fd 0x1fa41eb41158c9e 0x2a402180108523 0x1c3c14840438c16)) (q (w 0x83440d40a98c16 0x3fa148c295052e 0x19c428143d78c16 0x15fc18c86028b8f) (w 0x10c08a83b70beb 0x10e02780e30152 0x17aa054c43b0b0d 0x1962071c41b0f9e))) (q (q (w 0x32c26045eb887a 0x193c0b786968c13 0x231a32bc04305fa 0x1fac2d9465b8086) (w 0x14a42d385cd09e2 0x10c32d83ab0b9e 0x1c340e482988ce3 0x196c1d585db10e6)) (q (w 0x5bc32b8671042a 0x12fc26f41c9809e 0x72444c865a897f 0x31430441c982de) (w 0x13c2fa44bf897e 0x137e32d83b70392 0x164a1b1c2dd06c5 0xfa41b185610b8e)))) (q (q (q (w 0x171c3a385b88b8f 0xfa41b188928b8f 0x17412185c71136 0x1fc0088085061a) (w 0x5843d8826b03b2 0xec414a84eb0532 0x3c4027860b076e 0x72432d84df042a)) (q (w 0x3a407f40118b16 0x10ec19588cc80ff 0x16742e482dd06ae 0x5843d8807f0022) (w 0x3c414a82990a3a 0xedc1d884df042a 0xbf40e4860b0cb6 0x4602781dd0086))) (q (q (w 0x58412b82f701fd 0x3ec09488e48087 0x216075826a80ff 0x157c00787130b01) (w 0x13c14c873f0086 0x2ba075c011042e 0x21b2078c2170c76 0x3c42c580eb0592)) (q (w 0x5bc3868085039e 0x1fc39f804302c2 0x4402782170532 0x76c4188426810b) (w 0x235a075c217039e 0x21407588e506ee 0x1cfc14c804300fe 0x13c0b78011042e)))))) (q (q (q (q (q (w 0x21601c85fe8023 0x16342c5884d0abd 0x7261fb83c681e3 0x2284008843301e1) (w 0xf5a078c01102de 0x442a680f10c72 0x47407f40f1809e 0xa6412e82670f96)) (q (w 0x153407882170e7e 0x1ada008c04f0022 0x1f5440340f1809e 0xbde16b834483b3) (w 0xd8e008843911b9 0x10d42d281d90c25 0x10d40ec85c8878f 0x1a2c30983c70802))) (q (q (w 0xa5c0c4821506c6 0x766008804f052a 0x5bc0ec84350cb1 0x13c07882910022) (w 0x7661b585ee81e3 0x76407f82610c49 0x3c421c816106c6 0x10d400841d98022)) (q (w 0x99431241d983b2 0x84c356836301fe 0x13c0ec82990872 0x159a027c01101e2) (w 0x13a078c7b90bf6 0x10d44168011086a 0x46008842d0022 0x382027c1970a69)))) (q (q (q (w 0x42c26b41d98216 0x13c40980e70a6a 0x1662027c2130022 0xd8e2ec85bd0766) (w 0x15bc2e788530b81 0xf1e1f4877c86d7 0x150c29b853909c2 0xf5e29f853d0a82)) (q (w 0x1cdc057c695015d 0x135e00883d702da 0x1f6a26fc5f11111 0x13b2071c41b01c6) (w 0x13da20dc5a3061e 0x1e7c18784f307d2 0x38c20d8373082e 0x135c26f44198832))) (q (q (w 0x135e07980e7009e 0x15c42b5812f0acd 0x137e2f886e90ad2 0x15ac2b387b90e15) (w 0x13ae2b185710ada 0x7dc20c84ed801e 0x193c26f81890526 0x1ba42b744198be2)) (q (w 0x193c2f884d70832 0xf1c2b3441981e6 0x158c2b8856d0ad6 0x12a21e3c56f09ca) (w 0x12a62df85a30876 0x10ec0b144d78bc6 0x135c2e685d10a1a 0x19cc27b4163801e))))) (q (q (q (q (w 0x58a26bc4dd09e6 0x12a20b1c3c70c9e 0x3c32780e3074e 0x10f40b143c7878e) (w 0x3cc077841902c7 0x1b4c29a441981ce 0x106602780110832 0x386088885501c1)) (q (w 0x193c30686e909d5 0x58e0b1858d0be2 0x58c254c6bd0a69 0x106407780f301ce) (w 0x170a027c011009e 0x167a0b1c5cb075a 0x1aa401b44198766 0x3fc0a0818509bf))) (q (q (w 0x3d4073838f0fce 0x137c32944eb8336 0x3d407384eb0c1a 0x61411a803689bf) (w 0x1fec088815f073a 0xe3c3f380ff0a66 0x39c29a819b01ea 0x12aa0afc04f0022)) (q (w 0xcd442e423585ba 0x111c04c844b088e 0xe4e1c987ec8133 0x19340b48809046a) (w 0x57c14580e10cf2 0x3d429a819b09be 0x4402780ef01ce 0x161431e8114809f)))) (q (q (q (w 0x4560cb86d281c3 0xa520afc01107ad 0x18340c981970fd2 0x12a4027815f032e) (w 0x4429a415f8022 0x10f4097858687af 0x4be2c481890b0a 0x18841eb858d0d7a)) (q (w 0x57c10a829504ae 0x18320afc04f0022 0xf5e14b82990426 0x3820afc04f02be) (w 0x57c0088535022a 0x38e07188ac81c3 0x13c401988eb0a51 0x1a2421d85cd0b4e))) (q (q (w 0x38c2f88363074e 0xc3c26b40e38c9e 0xd5419588850f72 0x90c27680e3061a) (w 0x1a2401983c681c7 0x106c3e785f106c6 0x38c2e185bf0b7a 0x3fa071c26b09da)) (q (w 0x38c1b543c78426 0x14d432783c704ca 0xa5c356801102be 0x38414c821503ee) (w 0xa6410986d3009e 0x13c008853501c2 0x38e35680fe81c3 0x57e30585350336))))))) (q (q (q (q (q (q (w 0x68414b87cd0a69 0x4402780e102be 0x10d42f8846a809f 0x17c2070c7c10bde) (w 0x10e4070436b886a 0x14d40cb86d3009e 0x3c42b540e18022 0x17bc007856f0ac6)) (q (w 0x7dc10a846b01e3 0x17bc07084390526 0x127a070c04f06d6 0x1bbc16d82d907d6) (w 0xe640a8847f0776 0x5461b984350ad2 0x9ac0ed81bb07c9 0x131c103820b02a2))) (q (q (w 0x49c07780f501e2 0x15c42b5856709ca 0x10e41b5800f0ade 0x126a070c0e1009e) (w 0x38423540f185b6 0x3cc027836b0bde 0x38600885350d7a 0x11ac02784390f81)) (q (w 0x99430b41518bde 0x4443c882968417 0xdac0a84115822a 0x14d421a80e1022a) (w 0x38602780110872 0x18ac33c87bd1011 0x39c0f741158336 0x19343a085ef08d6)))) (q (q (q (w 0x454106821301fe 0x48c3b241518336 0xb6e3308809042b 0x36c1b5c1ef08d5) (w 0xb6c2f781510c6e 0xeb42b340db8336 0xeb428541518ad2 0xeb42d843bb8a12)) (q (w 0x1a4c1dd43c78b5e 0x54407783c702c6 0xe5c06d8169052e 0x66c21b82db032a) (w 0x10d400884390a6a 0x44254804f01c2 0x45413282da8023 0x10e429a819b0c56))) (q (q (w 0x22543b7404f886a 0x14e446c853a81b7 0x38629e85410a86 0x17ac44a8081112d) (w 0x17ac0c480e10022 0xf5c2f580da81c3 0x4206dc53501c2 0x10f406d40e18102)) (q (w 0x26c12040db8872 0x10fc34a81f102f6 0x1cdc0708197051a 0x3fa04dc0ef01b6) (w 0x26c149825703b2 0x163204dc0db0e6e 0xa6412b8621025e 0x36c0b7809b052a))))) (q (q (q (q (w 0x105a04dc0e102da 0x22542c4873904da 0x17c404d846a81b7 0x26e21e8439112a) (w 0x1a52036c31300d9 0x235a070c7370216 0x1f02097c7cb023a 0x5462f8846b0136)) (q (w 0x3c20b1c3ff0b09 0x26c2af40f185b2 0x5460b1815082db 0x16320bdc3ff0dd1) (w 0x3c45a415182a2 0xcd422441d982da 0x14243cb85ae8483 0x7641d3843b0b7e))) (q (q (w 0x16ca0ecc16d02a2 0x906129843b0482 0x5b40ec87ef0a1a 0x5b60a8843502a2) (w 0x3c2e885e50b85 0x5b604d816d0ae2 0x36a0ecc0fb10ad 0x187409740db83ee)) (q (w 0xa5414c826504c2 0x5b404d80db01de 0x22d206dc151086a 0x3c2e785c1074e) (w 0x10d406d809b0ade 0x21ca04dc5e702a2 0x7ac18540db8426 0x5461ec8718825f)))) (q (q (q (w 0x1e0a0b6c20d0ed5 0x8c0568261859a 0xa361fe836a84db 0x4c1e7816b0ccd) (w 0x1c740d382e30532 0x5ae354857e8027 0x2042c5828d076e 0x14d42c680110136)) (q (w 0x3ec1098676851b 0x16340bd858485b3 0x14d40bdc81d0abe 0xdae14684350872) (w 0x13e4297866d0a4d 0x1b2c35485608777 0x15c42b284ff0ad2 0x122c0008108878f))) (q (q (w 0x71c08c8481091e 0x1bac40b817902b2 0x1242000c1391046 0x72c0db839b090e) (w 0x112c2248133056e 0x205c05380a5011e 0x13bc12984a3066a 0x2047c5cb0a16)) (q (w 0x23e04780018762 0x16e42d884970a0d 0x23e1e3881f011e 0x3cc07a826d0776) (w 0xd7c1ea83b903ba 0x39c0f780c30a6a 0x23a084c0ef086a 0x4c13683bb097e)))))) (q (q (q (q (q (w 0xf541dc81dd00da 0x14d421a88bd06be 0x4e0f784370212 0x3fa000c0930001) (w 0x204009863702da 0x10e445e84370212 0x44146843506d6 0x26c26f80138136)) (q (w 0x23c387815e811f 0x23e009816f0136 0x454084c12f0fc9 0x4560cd82d90c9a) (w 0x238404c84190b85 0x1f9c11a824308d6 0x45421d878501fe 0x19341cb80e703de))) (q (q (w 0x26c009819b05b2 0x26604788950022 0x26208ac21303b1 0x1d040af409981de) (w 0x23c08a864d0132 0x26c009819b02de 0xb6c0848194811f 0x23c21a8439009e)) (q (w 0x4c0cd816f0022 0x4600986bd0136 0xd416740138866 0x15ac1d38566809f) (w 0x2662f888dc811f 0x26204dc1970531 0x4c008842f112a 0x20fc40f85228133)))) (q (q (q (w 0x4421680988213 0x46604883408133 0x4429a842f02f5 0x45407f412f8026) (w 0x66c3d487e3085a 0x440098099025e 0xac00780008027 0x4562f380128133)) (q (w 0xcec13481c9052d 0x4ce13387d6825f 0x2322000c02b0001 0x10b407386dd03de) (w 0x4408a8535085e 0x153431c80fe82b3 0x4421688b702b2 0x4c35e8013022a))) (q (q (w 0x4e01680de8023 0x17e206fc0950a01 0x16a08ac3e5085a 0xeb42c3405b81ae) (w 0x73c22a41598b0a 0x15820bdc1c303a2 0x16520cac5670766 0x16620dbc5250692)) (q (w 0x1f7a0e1c5290692 0xd242bf41c78046 0xd242cf41c98a3a 0xd0c2c141cb8a5e) (w 0x184403782358a3a 0x10dc308830b086e 0xa361a4859a84db 0xade29383490b2d))))) (q (q (q (q (w 0x1c2a146c28d0a55 0x1a9c2c742db861a 0xdcc16382d10b0e 0x10c421d846508b6) (w 0xd0e2c285890b1a 0xe6419582db0dad 0x72c3238373088a 0x6dc0e182b7051a)) (q (w 0x9b4232845b0686 0xc120dbc4310876 0x6dc32181c38622 0x1ad433581b7846a) (w 0x6de35481b70102 0x1ad20e5c2090e11 0x1e2c24b4235836e 0x722136c5030ac2))) (q (q (w 0x8d417d87bb036e 0x20416386b4836f 0x140c2518560846b 0x8d40e4428d8a3e) (w 0xb740e44235858e 0x70c2f341c9846a 0x6de32181b70392 0xade35a81c98102)) (q (w 0x14d42c383bf0991 0xb44347858f0b12 0x10c411a82df05ba 0x184421d82b7036e) (w 0x1c418541b78392 0xc143218313036e 0x8d6188858c8393 0x19ac0e4c1c90c85)))) (q (q (q (w 0xb6e06a84c8856f 0xc121a1c44d0849 0x39c1aa4349869a 0xdce15b86b086d7) (w 0x152402e8687111d 0x1634185858b0abe 0x7240db846108d2 0x70c1b98437087e)) (q (w 0x10dc2c541b78d6a 0x6de15b81b68393 0x154a15bc3130e35 0x6dc23543738806) (w 0x11cc23685d08737 0x21941d485c4875b 0xefe3f283ce8777 0x15842b482ed09fd))) (q (q (w 0x12742c143c78aca 0xf5e28e85870afe 0xf66236846f0b9d 0x136a1f5c1b70dc9) (w 0x6dc25a4417804e 0x9de11082768833 0x19d21b9c3730b91 0x3342b9441b840a)) (q (w 0xf5e03783d6888b 0x81420d84b306fd 0x139c1eb85490806 0xd2c188831308da) (w 0x8d4186805d001e 0x163c182830b0abe 0xcac21684350872 0xf5e0db86e886ff)))))))) (q (q (q (q (q (q (q (w 0x164a224c1a500ed 0x16ba225c5b1075e 0x165a22dc5930766 0x1da1ddc8650776) (w 0x175a03bc2250d4a 0x88c04d43ad875a 0x88e0db83208137 0xc860db883f0641)) (q (w 0x11862e484730b89 0x11962db84730b65 0x11a629684730a51 0x11ae2e084730b79) (w 0x14ba240c83f045d 0x167c28985cb05da 0x140406984e6890f 0x123e13887608917))) (q (q (w 0x147a1d6c3d90759 0x149a1ecc5030e32 0xf64157850b0e32 0x19ba18fc1b7063e) (w 0x149c2dd84ef020e 0x125e35786b28923 0x174a24ec1250e75 0x156224fc4030812)) (q (w 0x127e24f855707fa 0x12ae2cf83af0b95 0xc02191c1b70645 0x6dc1814301836e) (w 0xbfe0db82fe8607 0xb02192c1b70649 0x6dc16142c1836e 0xb160db82c48587)))) (q (q (q (w 0x1c02259c1b70f9d 0x6dc35f44b5836e 0x135e0db8704897f 0x18121c4c1b70711) (w 0x6dc32e44df836e 0x5c60db817089d7 0x42276c1b70d8d 0xdf43aa4011836e)) (q (w 0xdf41128756836f 0x1cba279c6df01f6 0x141e0798227062e 0x73c07f8259037d) (w 0x5a41e7452b8526 0x68414c872906a2 0x6ec07f4533842e 0xdf429983e50a73))) (q (q (w 0xf422a1c217084e 0xd5a2b6c351051e 0x1f2431545958e22 0x15120e6c19b039a) (w 0x8c130459b8e9e 0x14ac0c4859b07da 0x3d407381cd0a6a 0x109c1be859506a2)) (q (w 0x11642a183e50bfa 0x3fa0e6c439086a 0x22f42b682210242 0x10b40e683771072) (w 0x11c42b94121886a 0x19418041cd8b1e 0x4840e6426188ae 0x69407f4121885a))))) (q (q (q (q (w 0xfb633081cd0603 0x10d41f688a70399 0x108420e83f3085a 0x1bcc28e41218242) (w 0x39c16882a10992 0xd4c2c2858101ea 0x15fc3a9830506aa 0x486090868d08b2)) (q (w 0x162c090842d0399 0x4941d183d28243 0x9b42cb43d381f2 0xfb6077863684db) (w 0x5f62c5842d02f9 0x10b40e680ef0679 0x5f219ec1210b16 0x10b40e6833d0c6e))) (q (q (w 0x21240db80ff0b16 0x10dc2c5842d039a 0x73c1f2417d8b16 0x68445582950c1e) (w 0x10742118299052a 0x10d421c844908f6 0xd342c5842d039a 0x486090817d0696)) (q (w 0x20520bec8770fed 0x117422c81790582 0x2054325851e836f 0x9b6136859e867b) (w 0x1524130c2a104c1 0x11c6273857f0b0a 0x1aa41ad85df0afd 0x16042c385850a92)))) (q (q (q (w 0x15222a1c3050a57 0x145a2b6c5850dc6 0xc4429545958462 0x48421d87530a86) (w 0x208c2dd452b8a6a 0x228c27245438ace 0x166e22b85630a32 0x169427788a30a4d)) (q (w 0x9b422b859b1046 0x39c07787830a86 0x1ca414a8189034e 0x10fc186875302fa) (w 0x10ec36f850709e6 0x85c29a812107aa 0x74446b417d8a56 0x85c46586fb0dc2))) (q (q (w 0xc44354817c84db 0x13cc21f852b04da 0x1a720bec12107aa 0x161c2bf85850d9e) (w 0x116422b83050b02 0x4841ea843b0dbe 0xe8c1e7426d8d52 0x85c299829906a2)) (q (w 0x13be0cd86df0876 0xf341a884230531 0x45c0cd87e5077e 0x10ec21f826d09de) (w 0x5f409083d509e6 0x504220417d8ea6 0x1d4c08b41418dbe 0x218a136c6df0f5a)))))) (q (q (q (q (q (w 0x50407f814d0442 0x1b7c3d6826d0306 0x1d9c1a884288283 0xefe40f881684db) (w 0x3bc13581db04d9 0x51c36f862b0532 0x4841ea817d0282 0xfbe11283ee84db)) (q (w 0x9b40c184f3022d 0x4841ea875307de 0xf340968182822f 0x50408b839d0286) (w 0x5f409083d50ea6 0x4b61ce8394822f 0xb8c2208259003d 0xfb40be86df079e))) (q (q (w 0x7e09083d5025a 0x167c2c982eb07b1 0xd4434e41418b22 0x1b7c09083d50786) (w 0x1684118854e8287 0x1b2c2d241838b5e 0x121c18f82eb0a0a 0x8c419583528463)) (q (w 0x14842ca852484db 0xc140a0818304da 0x5f436f8121058e 0xf441b884230a6a) (w 0xa4c14b80e70286 0x4b43a9801f02d2 0xc0a00fc11707da 0x135a096c2a105d6)))) (q (q (q (w 0x14bc28c82eb066a 0x50e36f852309f2 0x1422136c17d0b05 0x5043fc82a10e32) (w 0x1aa40a0c2eb05f6 0x115c17587530606 0x4840be81430dbe 0x13da18fc0e701de)) (q (w 0xc7c03184dd0e32 0x39c0a1826d05d6 0x1b7c09080f301de 0xb0c40a414382fa) (w 0x9b622e845902f2 0x50c161c3050b01 0xc7c1888580863f 0xcd420c41438286))) (q (q (w 0xabc2488552863f 0x115c0bc81b7102a 0x2ba0dbc45d08b2 0x2be10b827910b6) (w 0xd820c1c2310305 0x148429285a90c92 0xb1c23841838306 0x1d4c1a8830d0b02)) (q (w 0x3cc0a181c3015e 0x8c609083d501ce 0x10f43c181830679 0x11641a982c70656) (w 0xdc41e4853507aa 0x3bc3a982310856 0x2bc0be86df01ea 0xf540e180f301ce))))) (q (q (q (q (w 0x50c14981890242 0x8c641a84cc8307 0xf5427982ad0305 0x60e0a187790242) (w 0x9b41a281410b5d 0x117422c8179102a 0x145c33f85248283 0x50622e84590282)) (q (w 0x1cd40a081b70b41 0x514300869b0f06 0x48409880ff11ce 0x7c07f414183ee) (w 0x894110828f0282 0x3d407785350306 0x70c057817d0dbe 0x3cc09083d50286))) (q (q (w 0x66c08b401f81ce 0x50c0e180af003e 0x3cc073812107aa 0x2be237858e803f) (w 0xdb208bc5890866 0x192a0a0c3710202 0x1f0c21441438202 0x1f0c41c417d8422)) (q (w 0x9c427641838422 0x8c16241b78756 0x9b606e87888423 0x1dfa162c05d0605) (w 0x21c119433d88b2 0xdb622c86f286c3 0x15cc1e1c4770b11 0x15cc35483c2879b)))) (q (q (q (w 0x163423a85728787 0x116422b869e87b3 0x10661e1857e87db 0x1d4c2c181c10b09) (w 0xc442c0857f0862 0x73422b83d90242 0x21120e0c30d0786 0x7041e642498492)) (q (w 0xbfc11f82c08383 0x115c1b682a3053a 0xb0211fc02708b2 0x10c42c1429d804e) (w 0xf0e217858685ff 0xb0c2188583057e 0x11341a982d10b0a 0x70421281cd0382))) (q (q (w 0x1cf42c342bf86d2 0x161416182a1085e 0xafc1bb837108ae 0x7340e083cd0242) (w 0xf3a0e0c3d908b2 0x9c26441cd88a2 0xa841b642bf8a3a 0xbb6176850086ef)) (q (w 0xb061a982d10581 0xb021e6c0930649 0xb0615783410656 0x14920e0c1c10831) (w 0x123409f43d98bc2 0x11bc2cf413f8566 0x106643c84288567 0x5b2176c2ed0b0d))))))) (q (q (q (q (q (q (w 0x74c3ac416d81de 0x11c6110887c884b 0x83a23ac3a70735 0xed42f4420f875e) (w 0x1236316852c890f 0x1246007803b0a89 0x5dc0bc85b50eed 0x14c028807a89af)) (q (w 0xecc1cd405385e2 0xbc635c81c080f7 0x15ac1298389102d 0x137621a84390b8a) (w 0x13b600884330759 0x13be2e583350a15 0x13ce2d980930ad5 0x141e07c839f0c99))) (q (q (w 0xa62291c40907ad 0x10e10b873f0086 0x162a23ac46f08e9 0x3ec1c04527880a) (w 0xc0a213c8d5084e 0x4842e9430380ce 0x14ae237846d0b9a 0x14ce188883b00e5)) (q (w 0x22ca11bc2370525 0x1cdc3bc843306de 0x7b40dc81bd01fe 0x1fc11b454383d2) (w 0x6f42a181e90866 0x1614293839a846f 0x6e40de88ae8a87 0x150c21e81588a9f)))) (q (q (q (w 0xdbc2c2454386be 0x8dc3ce81c10a86 0x160a11bc1ed037a 0x10cc21f88050832) (w 0x6f42c581e900ba 0x1ca0f4c2370fb2 0xb0a039c63b0386 0x10662c08237846a)) (q (w 0xe6c2a1c4070b15 0x14ce29984288b23 0xb32138c2710ae5 0x10cc02142cd86a2) (w 0x165610d880c8087 0x16540fa880b1095 0x6e40de80ff0436 0x12743e541b983d2))) (q (q (w 0x1e0c32541bd823a 0x127616f857e8437 0xf922cac2c70afd 0x10aa2cdc1bb07e6) (w 0xa622d0c21d062e 0x16122d4c0f50332 0x1d4c2c445bf8816 0x2d4313839a8b8b)) (q (w 0x1736073803a8b8f 0x1e522e9c68f0a39 0x9bc2b981dd01ce 0x14c22ecc51d0ba6) (w 0x15cc0ee800f0b9a 0x14742ec827b04de 0x157c07380428a63 0x9c422e8011001e))))) (q (q (q (q (w 0x155e21c85568bb3 0x14c413880e70921 0x174c28e85350bb2 0xb3435144918afe) (w 0xb36008811102fe 0xa4c16685151115 0x117412b8439052a 0x1e7421981eb03de)) (q (w 0xac40888534859b 0xb3421984390022 0x1e740f7827f08ba 0x7ac2bf8491016a) (w 0x11743db801083d7 0xb3624880b50f3a 0x1e7422e81e90021 0xb3228ac491016a))) (q (q (w 0x1b6c3e0851503d6 0x12420f5c491016a 0x1a0c0f942cd8f26 0x85c401877503ea) (w 0x145621984390022 0x3860fa80e103e5 0xb340f581ef0a29 0x117424880b50f3a)) (q (w 0x157c248827f0a6a 0xf8c42541eb801e 0x42c0e880ff0f8e 0x7d40f988030eea) (w 0x9aa166c011042e 0x42c3b243e381de 0x1cc008449181fe 0x174419a84dc80e7)))) (q (q (q (w 0x14a42d988710a1a 0x188c03944dd886e 0x10d42cd849102b6 0x1ce00882170526) (w 0x200422781db11a9 0x1af414980730daa 0xb3a039c011042e 0xdbc213451582fe)) (q (w 0x14543db87cb03a2 0x1cb20e8c011042e 0x85c3e584278f02 0xfd424445158022) (w 0x85c0e885151002 0x12220e8c1970022 0x14e43db880107e6 0x1cc0cb819303a2))) (q (q (w 0x4410b82cd0afe 0x8c4325852080e7 0x9042e841978b22 0xeac32c850d0ad6) (w 0xa6407c83e283a3 0x1b443708239089e 0x8c60f682171176 0x43c38680b90069)) (q (w 0x76c1184241842e 0x85c12088bb0472 0x11439f423183da 0x11c16340458e52) (w 0xb3c11880f50d5a 0x58407f42418022 0xf8e1938299059b 0x8c4022824101ea)))))) (q (q (q (q (q (w 0x1160088217059e 0xa6436a81610a71 0x1edc10b83270e7e 0x90600880f50463) (w 0x85c07386510a65 0xfce02280110f6e 0x1c3436a81291181 0x9041f9873f0532)) (q (w 0x4410b80450f6e 0x1ddc2da822c808b 0x5cc3d384d68253 0x131c4148518845b) (w 0x4a4116c22d0483 0xb32094c0f501ce 0x90c0948299023a 0x42094c1ab0202))) (q (q (w 0x39c11642cd8d86 0x1cfc0c480f5045b 0x73c09443f38e52 0x7d4080853507e6) (w 0x114008821703e6 0x9a439f41298cb2 0x153407f43f381de 0x4ce07a83270266)) (q (w 0x145614c811d0e19 0x15ac3bb83ab0481 0x4040cb85348483 0x223423e8292832f) (w 0xf9c0e881970312 0x3bc1a882410df6 0x40429a8515058e 0x7cc21a82cd0356)))) (q (q (q (w 0x1140fa8129085e 0xb1a094c011042e 0x39c094419785be 0x1140fa81970a2a) (w 0x1cc2bf8011042e 0x86c28f404583d6 0xf8c39f407381ce 0x167c07a81298a9a)) (q (w 0x74610b859908de 0x8e2094c2170251 0x65c0e8421b889e 0x11cc2c64197808a) (w 0x1140cb81d18b12 0x43c10d8292832f 0x132c039421b823a 0x2dc109821a80e7))) (q (q (w 0x1ffa10dc21301f6 0xacc2cc424181ce 0xb3605785888567 0xa6210dc0450436) (w 0xeb410980fb017e 0x84c21681d8817f 0x14d433d848483b3 0x39c296842f03b2)) (q (w 0x116423984d9017e 0x145405b40bf875a 0x19a414c43e381ce 0x3bc3c68390889f) (w 0xf8c2348025089e 0x76423085350272 0x2fc2b584d5085e 0x3ec109821b075a))))) (q (q (q (q (w 0x65c022845903d6 0xbd41268480817f 0x74402241d988ae 0x1cb440087808427) (w 0x86e10b88e907ea 0x115217ac8c30f6d 0x624116434d869a 0x40407f82670e52)) (q (w 0x14d4217842d0f96 0x7ac10b870d11d2 0x84c05f819708b2 0x86c3e5422d808a) (w 0x86e21682170222 0x1f1c10d885101fd 0x85c05f8197045a 0x1bb43db40bf8426))) (q (q (w 0x163a0cbc1bb08e2 0x1142c4846f017e 0x83442a8294808b 0x11416e8594817f) (w 0x6ee29585d4808b 0xe3c07d87c50511 0x133418485a48427 0xbac190421b8a42)) (q (w 0x49c3a4421b8436 0x86c27285190ac6 0x7424d41278a6a 0x44236859c8437) (w 0x116022857e845b 0x11205cc0b903e5 0x1fc2a743098866 0x85c39488bb0e46)))) (q (q (q (w 0xfd412086a280ff 0x200408880ff032e 0x3840f481f10216 0x38610b80430e6e) (w 0x112190c04509da 0x233c1fc439189da 0x1ca1f1c04301ea 0xf8c37d8351058e)) (q (w 0x10c07a85350202 0xc8421e86590866 0x7d2039c0450722 0x85c3db832183d2) (w 0x1141c8807307c7 0x112039c0450872 0x90446543918872 0x95c3f3862b0972))) (q (q (w 0x7cc1c8885b01fe 0x10c36f82790372 0x1160398045042e 0x167a1c8c7eb0b59) (w 0x1cc18486a9045a 0xc840f84045808a 0x7be0f7879c80e7 0x123a00fc01f0381)) (q (w 0xcec34c422d88ee 0x9ee13d84868613 0x7aa118c0430461 0x12f43ce43218f32) (w 0x113e13f817887f3 0xf4a13ec27d03c9 0x101c1cd43d38256 0x9fe13f85dc88e3)))))))))) (q (q (q (q (w 0x4ba03dc40b00f5 0xebc160412f81de 0xa040e082848583 0x11de15681c0850b) (w 0xeb223ec0ef06a9 0x11b42c742918522 0x44243c58d090b 0x136423984d4891f)) (q (w 0x132e218848e897b 0x66c3d487e30921 0x13b6073851c8923 0x14442e486cb0b6d) (w 0x121624285158bae 0x13b407784cb008a 0xe4427b451f8022 0xbac1f543918bae))) (q (q (w 0x16ac3f8856f0a57 0x16e2296c39108da 0x14b2298c5b708da 0xf3c21e8351060a) (w 0x147c21a839d0376 0x13b407780f30342 0x132c0088531075a 0xccc197849a873b)) (q (w 0x29c174821a8a3f 0x1c14f851f0446 0x3dc0da80030012 0x15c40c581370902) (w 0x13dc28984db1152 0x11b42c6400382a6 0x1164325844f0006 0xe4c3fd40038a62)))) (q (w 0x40402e80030a6a 0x90c0e7885503e6 0x30c02282b90fce 0x13b407a80e701e6) (w 0x3fc10681c50996 0xeb41ce80ef05b2 0x38022 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,18943669410329915909093241120251830303),(1,41875712486696711608673247297008459790),(6,24181209833117721066348558),(7,516155),(8,136352395354240),(9,788217356233130129),(15,136905372213377),(24,13892968593),(29,102816552321087),(33,1121502422638190752),(34,12953509966),(38,596758433233548811791408177292),(39,113811131711632),(41,6855736722962762919847370011443225),(44,56826155070416369027842188),(45,824246153520562329),(54,14429905049),(57,1121499123901980838),(59,1121515067424448672),(61,576517382991372350),(62,36573252854964684002082833),(63,5111783786803820614661358690427054),(64,14429905055),(65,65288783485255803557036176),(66,7600927848764600926352),(71,1080990366889271354),(76,2312459644815663563120083932143647),(77,869290946692645017),(84,1794154),(85,1139516820946149533),(86,1085482419764977679),(87,16912490609),(91,9334890271995076182182),(92,6789226075724264497295),(95,869295345544511648),(108,932347937874485393),(109,8929264569304701395113),(111,102815008776220),(112,9187559518733348561071),(113,869291496649851040),(114,132505916399761),(116,106115020071065),(117,75264524470952838343073969),(120,1824019977129828369),(123,222104838832168),(132,981871590654828571),(134,136904701239465),(137,127005808246952),(138,136355750813874),(139,16107659393),(140,3948017612972643278877),(143,1053944579802652841),(144,136905371951218),(147,22655884857129837479820505846354221822918060105776),(148,9335174003719402684561),(150,35667554893689309088047126),(151,9335169527058481447069),(153,139101174423697),(157,32340684347767820887670790),(159,262466865186225998015146319882),(160,15503007783),(161,6161707942969434431502),(165,102816015548587),(168,37783322706010693469200413),(171,490925348692049965),(172,15705358447),(175,8892199938872944361518),(177,15436030071),(181,1974350),(182,106115154485405),(184,309520676490623888115099762719),(189,9335142502163994329267),(190,1121515066753458342),(193,9187564043223428407462),(202,1035941176476033082),(203,75264598469620856327168181),(206,1085463728873529489),(219,64878769872943),(220,9298280512273448853676),(221,138554706501746),(222,42041886280970012701146392644845707433),(224,1572993),(225,2040023),(227,5276264236777292029994),(228,1794162),(229,4612231017210124443673),(230,1139543211708645552),(232,16644964481),(236,4148153691305152593124684799128705787146682397),(240,517946396499173414),(244,1121499123834839191),(245,639039),(247,16174530623),(253,1842038771873669164),(255,4612230989720387510304),(257,788217906391629969),(261,869290946961080477),(263,486447589735653418),(264,644075225155715142),(265,76473487400230596141047977),(266,70730757467960454830981289),(268,105565599940671),(271,106115490029721),(277,869283249371987984),(278,508942496047685664),(279,32989308665882),(280,9187347844051894534289),(281,32438948806682),(282,14564384888),(283,14429388886),(284,9187577558973266985127),(285,869297544769216672),(287,2616656170557793549221297341513745),(288,1121515617180197015),(292,4243043903368260198426),(303,851266649557827642),(304,38991658108215576318369817),(310,102815008792726),(312,12885418031),(313,455617246871830257881386967054),(314,105565600006207),(315,1121502422235340957),(316,9187564022332975931565),(317,463901001410535466),(318,4353683833213707083798),(319,4058499894839557218321),(321,562985691509096480),(322,292768064666468384),(324,139104396050625),(326,62266542610603333871321138),(328,623996740321937755356412510337),(333,220457719136328),(334,4058644027621966602257),(338,15053002578592818323462),(340,7301964598591474088643648282755110),(342,869298644482097320),(344,623997044361407791257462669479),(345,1135039061318180942),(347,14429708441),(351,86871082917903),(352,7969475375035735818254),(353,1769558),(354,680108420758126662),(356,13892837521),(358,16913399937),(364,76171218835662160956563612),(365,79169199546393),(371,27506272503542194532073478),(374,8633778838621582385183),(376,101166680899713),(378,616552476987171779996719243293),(379,4169428079254035374094),(382,10603716655),(383,2072666),(384,1085473625149415596),(385,4353823459647710224415),(388,139102180860061),(398,2393609092689340831525873215946779),(399,4612167953620799184925),(400,4612194984013381107729),(401,50583642390554),(402,50033282596890),(403,869295344739156113),(414,4759768921210364354577),(415,517964540790104138),(416,481935743771074586),(417,1139547610493460696),(418,463918595744325646),(419,4353827965996116467737),(420,14832820385),(422,9335151509363047760033),(432,85216110985258),(433,131956832059503),(434,4612231017210325721117),(435,517946946456313898),(437,120960776151199),(438,4759620302422661128209),(441,1117021362663121002),(442,9187347846801076322464),(443,38991658103708128400105489),(447,1094496220117393614),(452,316950432936937920507253448730),(454,37783101309053013278023727),(455,1085473625686335657),(456,623996741096538844426477985823),(461,70376663924798),(462,9298276011972356317345),(470,138555110064257),(477,131957100494959),(478,34156212899499565574660110),(479,8043483010668542902303),(481,2072682),(483,579421832443623279609919258655),(486,409872651033993247),(489,9298244509316630913193),(491,70376663924795),(492,8486213921819200970767),(493,4353954082181329248338),(494,20605468116007244030292687948540641320),(495,4280162589091381600311),(497,1121502422638190758),(501,414381199000559647),(502,4759728402009736798255),(503,136902151184556),(504,76473745663680668939780263),(505,1139547607875903645),(508,7084391993652456636479),(523,9297807599670978142223),(524,983126),(525,8522940731697276330006),(530,136904768463029),(531,76473745650138530687811750),(546,105555331112985),(548,1121528811319795872),(549,1053962173397459034),(551,4058495388490882342926),(557,1035947774887977050),(560,1117024664687747178),(562,1117024663614005338),(564,1117024659587473438),(565,1117024664419311718),(568,576523981604708414),(570,563014832191496254),(571,851283145454321793),(572,14905550244087023403072),(573,1135039612953886928),(574,120960776151197),(575,224853617901608),(577,220455571390504),(578,623996741834705862543391973407),(579,16913465473),(580,106114953126063),(581,85772108046369),(582,1135043456143466526),(583,138555109679287),(584,5132063720829772909816938038223023),(585,128656685785135),(587,5030631851262078839599242801250448),(588,869296994879168672),(589,222656742391880),(590,14026940494),(591,136355683680375),(592,409860555399315487),(593,562982392370028573),(594,34457559077345613054541842),(596,15503646766),(597,1135035762783256687),(601,563016481593212990),(602,576521231281930295),(604,8486331036855090684078),(605,4612194960923368480800),(606,1117024658647949328),(607,576527280475324478),(609,8855148803289835233310),(613,136354140266679),(619,4868357717035150229519525099126798),(622,76171292834292243306119280),(623,576525630670594095),(625,9150620988537844391975),(629,576525630670757950),(630,12953329694),(631,9298212941231439978587),(633,8855419042361449373723),(638,1135002774213197887),(643,9335169526511208628397),(650,623996741834705862542787993631),(655,1824008982483238941),(657,576523981604479031),(659,16241320039),(661,4243165518152532975647),(664,1135043460169998426),(665,1121530459983167639),(668,1094475326778867880),(673,16241320023),(678,1139516820879220896),(683,102816551944246),(686,1139516821147680944),(694,69519949760656794681204783),(712,1089941485950525502),(714,1704014),(717,136905506611381),(720,136904768413849),(724,106115221545105),(735,15436013655),(738,16711999600),(739,576525630871887903),(742,869297544634818623),(749,131956831797359),(755,16644964583),(758,106115489988767),(759,136354878636151),(760,131957100691567),(761,102261762416683),(763,8486335539904828006570),(769,132505648357536),(771,932341340871843994),(773,1085473625350676640),(775,76169447916704787734986908),(778,1080992564033478686),(780,1139516820342284448),(781,1121530459983323305),(783,102815008776282),(788,12886392895),(791,391843957598208031),(792,132506654728361),(793,1121524411997741135),(794,136902151176345),(796,1139543209829310624),(797,136902151168153),(799,16108011631),(800,102266259619903),(802,8929260079443331440723),(805,4058499894839288782862),(809,869295345141883022),(810,133056343752823),(812,131957100232815),(815,1116994424628682904),(817,76171219020309195453202601),(818,8486484158686758821927),(819,9298010295746184970396),(829,9150639005139001606187),(830,35667111987164711735386134),(832,136352327213111),(834,4353683833214512390169),(836,103915594293390),(839,13892968607),(849,9298280542513844240600),(852,1974479),(853,15503638702),(854,106115020226720),(857,74960522106096258303393944),(861,4612095881731566354463),(862,15503646895),(866,4464404833902377828377),(868,6862706759960743305245),(869,4612167953620597465117),(870,576525628791447583),(876,517963990765748250),(877,12215107647),(879,139104932995265),(880,8486331036855090659496),(883,136904701305001),(888,4169446095851568226321),(890,2072634),(891,106114683740217),(892,1121528814205984976),(893,1121530462130938039),(894,4353949547791886106646),(895,4353683833214512390166),(897,132505916792992),(899,544983389170819097),(902,72542670448848202592682128),(903,1085473625619144864),(906,9039481125595567841309),(907,1121523865061171383),(910,1085473625686147217),(911,106994288989976863223627826),(912,138555110105277),(914,797180567908302879),(915,1085473625417711761),(916,1121502422705299632),(917,1121502421899804825),(919,76171514204260215396171936),(920,1121523865061089449),(921,4722897966455654572094),(925,76473745663680668939780273),(927,1121502422705299616),(929,1085481872359006368),(930,100067437764751),(931,517963990832963606),(933,8486213872887242481694),(934,1139547609419415733),(937,16712081639),(941,824246703410585742),(943,14429659286),(945,1085463729074946190),(948,4722875446807444717585),(950,102816552026166),(953,6161707950666083065870),(955,8855274904080005603375),(956,1085473625619234989),(961,927828394320977935),(963,35666521691353802938302489),(966,8855274911783164182555),(967,4612194985665668907088),(973,7896044218846057586715),(974,12886196287),(976,14429708342),(977,8486322025807343861928),(981,12885418039),(983,1532028),(984,1532010),(986,9187347846252058771629),(989,12282224726),(990,74962293182682366792278184),(991,869295345141883040),(992,1523775),(995,1139516820946280621),(1000,136902151209113),(1001,4612203982418153299997),(1004,100615985487958),(1006,414381199336292426),(1009,1139516820879220912),(1010,8744810635517526139046),(1012,869296445190406312),(1017,106113543651470),(1018,1121502422705234089),(1022,102814941413406),(1024,75264635363083714307678375),(1032,9298280542513239957673),(1033,106114684625049),(1035,32989308600346),(1036,4787228079226556281432398797963408),(1039,981870484633411611),(1040,4243233079294843084879),(1041,481917598943272974),(1042,139101174472872),(1043,1139547611231748280),(1045,1139547610493198520),(1047,100067236380735),(1048,75264524651099022461124785),(1049,517946396499173398),(1051,8633913996085943459883),(1054,132506990280849),(1055,711654509138894875),(1056,70729281728434558066753693),(1058,517946946456313882),(1059,8633945523490546639005),(1063,1117019162029252638),(1064,76473745650164369345388712),(1068,40212919856297233820629624792371552270),(1071,1121528813870096557),(1072,1080983764786307162),(1075,126457662529583),(1077,4243161012903638130719),(1078,131955220668463),(1079,13825335343),(1082,455617248347785962607578832910),(1085,9298244509318241558704),(1088,126456051982451),(1089,510079054068609174386283765798),(1091,8855491099955487432747),(1095,118208171532312),(1096,869297544030847121),(1102,1085473625686122641),(1112,9298212957725321977899),(1116,4612231018861271253048),(1118,9298244509318174482601),(1122,8855504605810728960144),(1129,5111783784686835339746356487331996),(1131,599232499111769452597506064552),(1137,100615985487896),(1140,76473413397076021429518480)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577932,get4 s2577932 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577932 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14442b782730945 0x66c29a858f08da 0x117422c84ed0312 0xeb416c80ff041a) (w 0x1e1ce801101de 0x132c00380030881 0x10f4242400387aa 0x13b407780450006)) (q (w 0x15c2001c4cb0022 0x3dc0518439049e 0x1f403c8207007a 0x129c02f805100a6) (w 0xc9414d851f094a 0xccc197830d05aa 0xabc1a082c1053a 0x144c26d85cb011a))) (q (q (w 0x10d428a846d09ee 0x30c02280030376 0x13b407a80ef01e6 0x132c008853108b2) (w 0x11b426c400385f6 0x1f4c0dd400789b6 0x14442d58515086a 0x132c29880ef08da)) (q (w 0x4400380270006 0x26276804501ea 0xb9c00c813d002d 0xaec15185cb0ae2) (w 0x10d421c82d305aa 0x1c1c0dd823f068e 0xe44046830f00c6 0x175c27b85130b5a)))) (q (q (q (w 0x1c01380030012 0x11400884570a62 0x3d407780f30996 0x26217800389da) (w 0xc00bc42d0b15 0x49c41185b08033 0xd4a01ec535078e 0xf601e832b0632)) (q (w 0x5ea028c14303e1 0xae401e80510692 0x39c07984cb008a 0x116427680f501de) (w 0x10cc004801907aa 0xf141e481890a6a 0xf600182890526 0xa3c3f4839f1031))) (q (q (w 0x2407a80ef007a 0xf61c780030866 0x2401e86bd0921 0x3fa004c0030866) (w 0x98c133828b0426 0x641ea80030012 0x1182004c4730b12 0x1142e786f1085e)) (q (w 0x13b400180f509b2 0x6626580090b6e 0x147a01ec3bd0a69 0xabc1a0829d05aa) (w 0x10bc2e44051811a 0x641dc847900a2 0x2428884d90b6e 0x132c022828108b2))))) (q (q (q (q (w 0x110c27680f501de 0x141a004c0110006 0x1f8c07f81870222 0x4425e819b0ca6) (w 0x8c0158027098a 0x3d427680030012 0x59c07f4003808a 0x69c38e804b0d5a)) (q (w 0xc0e8832705c6 0x57c01484c88013 0xc0118009008a 0x56c3b185348033) (w 0x18e400382910052 0xc022860b0032 0x260e880230012 0x660c98689052d))) (q (q (w 0x132004c0090021 0x15c2025c16702d2 0x123a026c56f08da 0x2fa028c0030c72) (w 0x1141db80090ee6 0x57c00186ad0312 0xc30580ff08ba 0x1432001c01100a2)) (q (w 0x15ba004c51108e6 0x42028c56b08e6 0x1ca001c00303a2 0x1cec0bb88d70202) (w 0x1f1c14985350312 0x1164001821704ce 0x4607c80fd08ba 0x14bc26d82d706ed)))) (q (q (q (w 0x11bc02280e701ea 0x85c178801100a7 0x1322008c35f0006 0x17e07a804505ae) (w 0x3ec00182170379 0x11402f834480c7 0x153403180fe80bf 0x85c02f80430532)) (q (w 0x2fa02fc35f0006 0x1cfc30781db0472 0x4402f80530086 0x284001821706be) (w 0x14e10b80b68023 0x42c29a40798006 0x40407f817700fb 0x10cc05b845d08b2))) (q (q (w 0x36a093c003042e 0xc10b837b104e 0x1e40c7807c81b7 0x10cc06d84d1024e) (w 0xdba03cc0f501fe 0x214407a88e91002 0x85c03c80fb07ea 0x36c03140798006)) (q (w 0x1f62a680ff00c7 0x1e402181278532 0x440018217015e 0x85c3b980728023) (w 0x216422e84590006 0xa4c29a8189085a 0x117422c82670f8e 0xc10b801101fa)))))) (q (q (q (q (q (w 0xf2008c46f0b1e 0x1cc080845901c2 0x11bc3fe8003042e 0x3d421984da807b) (w 0xf6073846f007a 0x2162057c1c30005 0x3f43e38535085a 0x117422c8003042e)) (q (w 0xd7c15241378312 0x3fc0e2885108fe 0x2c00d813700c6 0x10401f80050556) (w 0x13a426682d7067a 0x1140c480af0a42 0x18ec008803d0186 0x1607a80e70006))) (q (q (w 0x2e00187e300a5 0xc4426683bd0a41 0x42c09185350e62 0x99c07f800b0202) (w 0x116400287290fc6 0x39c0018011007a 0x16237858f01ea 0x183c18881db0df5)) (q (w 0x1cfc02182170b5a 0xa64178807d0006 0x85c00880050086 0x1623780a10006) (w 0x39c07a84170a5d 0x39c07a82be8023 0x85c093401b808a 0xbc42c7803d8006)))) (q (q (q (w 0x11bc00182170036 0x10c2198010807f 0x1142378005007e 0x1432002c5890006) (w 0x5b4008c51308de 0xbc408e803d01fe 0xc10b80430532 0x2004474403f800a)) (q (w 0x106001821707ea 0x1cc402f83110a09 0x3fc08781230a12 0x11426080270006) (w 0x144c02080e709f2 0x3d4237800501de 0x1c9429a4041807e 0x10413387c70526))) (q (q (w 0x39c07784f90a26 0x140018217008a 0x106237803f0202 0xfc02080ef0a19) (w 0x3f405b403f800a 0x10600183e3042e 0x14e00180fb084d 0xdb428282a100f1)) (q (w 0xb5c07384f9015e 0x1434260803d0036 0x1141f980410266 0xc01f83e3000a) (w 0xf601482f68037 0x11bc26d85ad0b86 0xc44373858900bf 0x1143df80770a6a))))) (q (q (q (q (w 0x6c00880ef0462 0xfe001803f000a 0x5b401f82f101fd 0x1400d801101de) (w 0x1602002c003042e 0x11431980050b22 0x2fc2cd88010622 0x3fc0ed86fb084a)) (q (w 0x1cfc10b829902c2 0x10c3e040118006 0x1ea008c0110006 0x15ac2d385bd001e) (w 0x11403d85848037 0x1dc18886e70b02 0xfe00280030022 0x131c2b3803d0ac5))) (q (q (w 0xf4007803e807b 0x14d418886e70036 0x4419387bf00ee 0x1400180450086) (w 0x170c25185248023 0x128c290401b8a12 0x6c03d85050b5a 0x6ac12081f2807b)) (q (w 0x39c0028217007a 0xc188804501de 0x65c469403f8022 0x85c21586a30702) (w 0x44077803f0006 0x150a01fc7c10abe 0x10e00285a709ba 0x10ec37d87150b65)))) (q (q (q (w 0x221c1cd80430622 0x44429a8817076e 0x1e3412982f5001e 0x14342b585d10a52) (w 0x39c0018005008a 0x3e01f801101de 0x192a021c4ed0021 0x14d40c787690282)) (q (w 0x1402180270d7a 0x11400783a9007e 0x133c0a8858a801f 0x1e0c26b843b086a) (w 0xe6c08081110a6a 0x136c11583a905ea 0x3c26a84c1098e 0x11415c803f0f82))) (q (q (w 0x3d40738003000a 0x133a007c01101de 0x11426986cb087e 0x1304115843d09b6) (w 0x4407780f501ce 0x10f40074027801e 0x1e0c1db8772807f 0x3c03981110a6a)) (q (w 0x39c07a8003042e 0x10e02282b90022 0xc3da82ad0e51 0x14f4190853a80ef) (w 0x62402182fd09fa 0x444013803f00ee 0x1cc00880e7021e 0x460018217001e))))))) (q (q (q (q (q (q (w 0x3c00180e100fd 0x10e415840278022 0x1cc008802704ae 0x3e0018217001e) (w 0x19041b180050735 0xfc4188865501ce 0x3fc08581230e62 0x2c3f1872904ce)) (q (w 0x85c007855d0532 0x2e02282b90006 0x214407f87c711ad 0xc10b873b00c6) (w 0x2e007800b0866 0x220a008c433001d 0xae407380f50f82 0x4429a83b70312))) (q (q (w 0x4a43864027808a 0xc10b8101004e 0x9e007801100c6 0x9c02081330351) (w 0x9e007801100c6 0x1f1c088805301fd 0x85c0088063004e 0x46005800f0006)) (q (w 0x157413380db01fd 0x2c00887290fc6 0x2e0018217001e 0xda2007c4370a4d) (w 0xc10b84b91062 0x69429c40118016 0xda013c00b0342 0x66c2d4829901ce)))) (q (q (q (w 0x85c00580450572 0x3d439340378006 0x58407580fe807f 0x85c39f84490532) (w 0x42020c00b0006 0x1462008c00b0336 0xc4401e86550d9a 0x7a40f6818302fa)) (q (w 0xc00f86df008a 0x6940d080ff01de 0x39c0f7819b0a6a 0x9c0d5800b0082) (w 0xedc3c188750022 0xae40c4819b0a6a 0xc10b803f008a 0x2c02080e703de))) (q (q (w 0x2c01b87628023 0xc008872902b6 0xedc0f7839a804f 0x14942058520806f) (w 0x158c3cd822e807b 0x102c00d8566807f 0x14d401b803d007e 0x1b7c022826b004e)) (q (w 0x10407380ef003e 0x73c0d582430016 0x6e00180110e52 0x2c36f82790371) (w 0x70c00d40378006 0x9ac42f8003006e 0x2c36f81cf006e 0x44394804101de))))) (q (q (q (q (w 0xd441e8401b8006 0x44020800b0e2e 0x76c29940378006 0x2c01b837d01fe) (w 0x44394804101ce 0xc10b801b03e6 0x3e401386e08023 0x2c00d87530022)) (q (w 0x1b6c001c003042e 0x42b8400b8f3a 0x167c29785cb0b72 0x46201839a8003) (w 0x6e2bd83a70aed 0x11ea013c42f0ba1 0xe0201bc3cb08a2 0xe942b4403d8792))) (q (q (w 0xf6c2c2403f8ad6 0xd2020c58706d2 0xb3c3a2817f0172 0xf2420f836f05ca) (w 0xbac2a18041007a 0x162c16183f702f6 0xd4c1aa80490b06 0xf9c216842f0862)) (q (w 0x3e407e84550866 0xf5a01ac16102ca 0x10cc147855f0382 0xb0c2a1844d0852) (w 0x16242c383a5085a 0x1aaa01ec0350ea6 0xf040e080050c32 0xe9401e835905a2)))) (q (q (q (w 0x6243a985890b0e 0x20840b5400586e2 0x161c16185850702 0x3e400283710b16) (w 0xd41a1842f085a 0x23441f84fe800b 0xf619d8500806b 0xd640f80350ac9)) (q (w 0x10626980c70a15 0x10e28080c90ae5 0x11641986f71089 0x12600182690d65) (w 0x1024029c4390b15 0x1ce110823a80c7 0x1de2b980cf0991 0x160203cc0030ae5))) (q (q (w 0x30c1ac407b8b7e 0x1fe064850080fb 0x162a057c3af0a05 0x100c2c640b7886a) (w 0x100c3a9858c8173 0x3261888358817f 0x2fc06dc40d0b09 0x160418880b8817f)) (q (w 0x38620782c3081e 0x3ae27081cb0a81 0x42e29d831f09f5 0x15cc137855704e9) (w 0x14fc21c8218821f 0x43e08786bd04e2 0x8640f5843d0215 0x1af4138853705d6)))))) (q (q (q (q (q (w 0xc4c075410b821e 0x15cc183830d0622 0x1af4085806f04e2 0x1be314810f0016) (w 0x9d4075c0dd0075 0x2ea037c06f0016 0x9c429a40dd81ba 0x1be03786bd0217)) (q (w 0x1743ec812d0b15 0x37400581eb08c6 0x1f0400580950872 0x2c07587c081bb) (w 0x3ac06e858481d7 0x191418f40dd80de 0xc6c2d185090b76 0x20406e806f03d6))) (q (q (w 0x1be21e84390016 0x3ae23382110181 0xabc3ee82eb0b15 0x161c0f583350872) (w 0x1eec005410f887a 0xabc15080ea8223 0xbac162800b03d6 0xa84087850b0a1e)) (q (w 0x10e406e81eb08c6 0x1be088806f087a 0x162c157833f0fb1 0x37c19a83f90b0e) (w 0x7ac21c843d00de 0x15cc13785490016 0x1f02037c10b0f82 0x1bc00580030b9a)))) (q (q (q (w 0x1c3c09580fe8017 0x113a037c2990d5a 0x37e08380dd804a 0xa22075c00b0e65) (w 0x7409f410b8256 0x205c1918155002a 0x3e410a4015814e 0x561298014814f)) (q (w 0x1052087c33906a9 0xd52088c3e908da 0xc24b411d8676 0x13c403285548247) (w 0x4a60d88016824f 0x1d600180750109 0x21621985f30b0d 0x4b60428311090d))) (q (q (w 0x70412b821f0631 0x6941e982988267 0xeb4387813301fe 0xfb2099c34b0382) (w 0x16141ad803706e2 0xc09085490df2 0xb1c15940378382 0xb3202fc5d100be)) (q (w 0x161c17883a3006e 0x21409681330696 0x163c23785c4806f 0x4de042812d0266) (w 0x108c1a5847b0b11 0x2140968133006e 0x3fc448805e827b 0x4dc09e83b908de))))) (q (q (q (q (w 0x70401b82250696 0x1cc042812d0266 0x4b404281c10266 0xa541108486806f) (w 0x198a02fc1c104ae 0xeb438780ff034a 0x19f42c240738382 0x139c2a4875300ca)) (q (w 0x704001845d08ae 0x7dc03982cd062e 0x214096858100be 0x984381857e8267) (w 0x152427387530b0a 0xdc1868317059a 0x214001812d0b02 0xc041d640378382))) (q (q (w 0x4cc14c82f1006e 0xde04281c100be 0x4840e080030ad9 0x161c24387530afe) (w 0xb0c01b8603010a 0x6b409d405f806e 0x78c08181050366 0x4b622e845703ca)) (q (w 0x704001846f024e 0x13dc032812c824f 0x11bc2aa4065824e 0x49e0e080030ab6) (w 0x1cbc0fb822700c9 0xb0c1d681c10b16 0xdc02f8439024e 0x110201bc0850b0e)))) (q (q (q (w 0xdc2af405f87aa 0x14a01bc5870272 0x11cc2ac4065825a 0x2160e080030aaa) (w 0xbcc078800d0935 0x95405180a5003a 0x125402b808900aa 0x7e407b84830276)) (q (w 0x70414084570d0a 0x40c23781350272 0x18422c864b020a 0x4b400b400d804a) (w 0x192c00681df003b 0x14644588061004a 0x139427f84c70eee 0x3bc07a80e708de))) (q (q (w 0x45c41b888701e6 0x4e40e0800308b2 0x3601b80c30b0e 0x19ec02682050039) (w 0x704079801f09ca 0xdc2c3813902de 0x1942c3401d801a 0x10e400e404d803a)) (q (w 0x17041ad82a880cb 0xc22c845709c6 0x10fc29840a38382 0x15c044805505de) (w 0x192c08281df0276 0x22f423b82930312 0x1444032858b0146 0x941dc845901de)))))))) (q (q (q (q (q (q (q (w 0x7dc3bc8205006e 0x12c40e0800d003a 0x161c09a81f908fe 0x74219804d0402) (w 0x1360068037003e 0x156006801f006d 0x3cc27b846d09e9 0x3cc27340578382)) (q (w 0x154219805680cb 0x13600e8037009a 0x10cc07a801f000d 0xdc0e0801d009a) (w 0x11b43b6401d801a 0x704001801f0ab2 0x1360e080030a8a 0x13400e806100c9))) (q (q (w 0x161c09c8037001a 0x10cc246401d8382 0x704073801f0a32 0x161c09c8037001a) (w 0x11b42ac400d803a 0x184273401d8ab6 0x1360458232806f 0x760e080030039)) (q (w 0x1cac35687bd01fd 0xd7c0e080f31026 0x8a432f866280ab 0x152202bc1c10006) (w 0xc02b812106ce 0x74c0e08243001a 0x15602a855f00af 0x7400380df0919)))) (q (q (q (w 0x70422c801f01ce 0x70402a8298803b 0x147202ac00d003a 0x1fca032c45901ba) (w 0x1940bc8023047a 0x11642a484c9020e 0x3402a800308ba 0x11b42e040558382)) (q (w 0x11dc45e80658b86 0x1612044c1c104b2 0x22604480a38ea6 0x1d4c2b383670aa1) (w 0x340e080030242 0x121c02a80890486 0x3fc409805680ab 0x1ab4140826504be))) (q (q (w 0x70402a80f50532 0x3e4039826a8113 0x1cc3a180fe80e7 0x12c07f40a58382) (w 0x224052872b0892 0x70407a86ad0532 0x1ab2025c05505c6 0x20f2044c1c101ea)) (q (w 0x15404480ff02d2 0xa642248072814b 0x15404481c101ea 0x15c2b74073814a) (w 0x3d414c84491026 0x294025846d00aa 0x12e0e0807304b6 0x113c02ac10106dd))))) (q (q (q (q (w 0x742468065004a 0x3d400f80e7000e 0x340e08459052e 0x18427240078096) (w 0x115c0f081e50a32 0x41c2a4401d88ba 0x5cc0e080030146 0x1c0c4845d08b2)) (q (w 0x8a2003c487001a 0xc14b829301e6 0x4642af404b8382 0x161c2c185010866) (w 0x70202bc16b000e 0x44c1c140658bda 0x1b7c0b780030512 0x15a039c0070382))) (q (q (w 0x1c134832b066e 0x8ac1ab40578382 0x7040158029015a 0xefc16085688053) (w 0x1d2c28b4035806a 0xa40bc8665006a 0xde414c80e706a2 0xa2422983cf0256)) (q (w 0x34001845d08b2 0x90c03981a502d6 0x704003826904ba 0xa6003843100ae) (w 0x694003810b0525 0x1e01481c100e6 0x9628e80250991 0x116422b831d0465)))) (q (q (q (w 0x10741a682948053 0x23140d480050846 0xd60e0836906f6 0xc4401282cb00e9) (w 0x6a422a80050696 0x1c0b781c1118a 0x89430d40258046 0xf62012c1c1004a)) (q (w 0x15e0e080e704f6 0x49421080050351 0x340128057052a 0xd40e087d10312) (w 0x11640ba816f000e 0x160c4800d08ba 0x3d40cf81a306e9 0x1aaa002c1c1000a))) (q (q (w 0x704001802582de 0x1494261827a806b 0x9ea02bc007001a 0x143428484c1031e) (w 0x6c401a8057009a 0x3d40328007001a 0x704002829701de 0x14643bb827e806b)) (q (w 0x1c0068459098e 0xa5c07a8065006a 0x10b42c581c1000a 0x70400185490866) (w 0xd60018548800b 0xd9c2af404d8382 0x13412e8243001a 0x704002842d0b16)))))) (q (q (q (q (q (w 0x2442188464800b 0x6c400680090466 0x21400b843300a2 0x3ec0978007000a) (w 0x5c1ea80050382 0x6c41ad802880af 0xda4028846508d6 0x21400684330862)) (q (w 0x141c2801708c2 0x1c1668057000e 0x117422b8786800b 0x6c408381c30b02) (w 0x1aac2af858b0b0a 0x1524273843d086a 0x140b781c10006 0x9340d7822e800f))) (q (q (w 0xa623984f0801b 0x141c383c3090d 0x13d2003c007000b 0x89c31a40298052) (w 0x160e08007000a 0x47a003c08b0089 0x14d4149804b085e 0x12e21981c1000a)) (q (w 0x115c2a4803704f9 0x145a02bc1c10006 0x162c0808057003a 0x1154217842d0fca) (w 0xc219804b03ae 0x3cc14981f700ca 0x7040028535052e 0xa5c1a781cc803b)))) (q (q (q (w 0x14200ec01d0382 0x7dc22b81e30252 0x3cc01480610526 0x2140e0845d052e) (w 0x10cc032801d08d2 0x740cd81d0803b 0x760e080050a6a 0x1b64014c1c30b01)) (q (w 0x11fc25b81d90716 0x93c00680b50822 0x46c0468233108a 0x115c05081e71066) (w 0x1602006c1b108ba 0x12e18683110e8e 0x162c221800d0de9 0x743e88037085a))) (q (q (w 0xcec23e400d8382 0x3402581c10a02 0x1f44216858b006e 0x1342c381c1003a) (w 0x13b430c400d85fe 0x3400285350382 0x36006851c8097 0x12c00680e706e9)) (q (w 0x7400285350fea 0x14d2006c42f0382 0x3413180050912 0x2094006401d8382) (w 0x29c415404b8382 0x894217800d04ba 0x1429a801d0096 0x29c144404d8382))))) (q (q (q (q (w 0x3412e80050a6a 0x70400e804b085e 0x11a401b800680a3 0x9a407380510012) (w 0x1340258813001a 0x10b42c5801d0382 0x1c08f8298800f 0x12c217800d04ba)) (q (w 0x740e080050a6a 0x157c0e080030a92 0x1e0e0800d04ba 0x2614b806f10f5) (w 0xb32006c007090d 0x70400285350336 0x1c166401d800e 0xfbc42f87a2800f))) (q (q (w 0xc14c82970892 0x1c00e800d0382 0x1c00f80050a6a 0x56c1f7401d801a) (w 0x740068299052e 0x1429a81c10336 0x160068007003e 0x1407540078736)) (q (w 0x7600284ea801b 0x147200fc00507ad 0xc4c161403780fe 0xdc2b9404b85f6) (w 0x13600284b4806f 0x171a028c7210529 0x143664057800a 0x1be002852280cb)))) (q (q (q (w 0xae28e802b0afd 0x162a008c0050021 0x14143407387ca 0x1fe002844680eb) (w 0x2042042c005097d 0x141c4408987aa 0x28600284de811b 0x127a051c1150b15)) (q (w 0xdfc2c540a587aa 0x160028470814f 0x10f4073819b0011 0xd8c00340098866) (w 0x15241dd8010815b 0x39c019858d0076 0x2421e80030fe6 0xee20480068013))) (q (q (w 0x1eba004c1c30011 0x152406ec409001a 0x10f42c3861f0006 0x14c004868f0afe) (w 0x37e44080068013 0x7206ec0dd00a5 0x1a3c2bf80090f56 0x263d080630f62)) (q (w 0xcd4129808d102d 0xe6410740638122 0xea42e2858c811b 0x15a2075c57f0836) (w 0x1a077c561075e 0xec429a40a5814a 0x3ce0c0836e81e3 0x2c207ac8610b61))))))) (q (q (q (q (q (q (w 0xe942aa409f813e 0x101400f40b18aa6 0x3e619c80a681ef 0x139a07dc48b0ae5) (w 0x3ea062c03d018a 0x20bc00341038676 0x2404e41058812 0x1b22082c1050406)) (q (w 0x41e19585810866 0x41619b80030209 0x414085c3af0785 0x1404164857f020e) (w 0xc2a4833b0186 0x40e19b85830206 0x40c01e80d10991 0xf6062851d09ce))) (q (q (w 0x161a062c18d0ae5 0xe94003400d801a 0x13bc19a80ae8207 0x3b408740af8956) (w 0x416202805281db 0x41e2d983a70b5d 0x52087c5db000d 0x5619a80630212)) (q (w 0x42628e844509cd 0x14d2087c16f021d 0x2c2c141138012 0x1f04219843f0b1e) (w 0x132003c0070017 0x2c06f404d8016 0x16005800481bf 0x1962056c00b0159)))) (q (q (q (w 0x2dc1dd4115816e 0x4660058176822f 0x1d208dc00b02f1 0x2c14240758016) (w 0x48600581e6823f 0x212092c00b0965 0x2c00e40858016 0x49e0058474803b)) (q (w 0x42000c00b0001 0x2c36240118016 0x3ae00580ea8253 0xea081c00b0205) (w 0x2c052403b8016 0x2e005810e814b 0x282087c0030931 0x3c400340a18812))) (q (q (w 0x4b630a80068257 0x142a097c0670df9 0x10140034133874a 0x1ee03d8006826b) (w 0x1a09bc401000d 0x654003413b8766 0x4fe02e8120827b 0x50627988450ad5)) (q (w 0x15ac0a0824b004d 0x15fc1d48588804f 0x50e0a386aa8283 0x1cc1fd808d0b89) (w 0x3f416781bf0afe 0x5342c385830302 0x7242c786ab06de 0x2360988017016e))))) (q (q (q (q (w 0x17403380c10a39 0x4c4080812106c2 0x2341b781b10812 0x774079855f0a92) (w 0x40409f830a8183 0x1aac060858106de 0x157c0ee84090362 0x1eec250851c8183)) (q (w 0x10c195809e81e7 0x2d40b883eb0186 0x16602d80588087 0x21c02c80910a01) (w 0xc2b9824b102e 0x35c09484e680b3 0x17142c683650a02 0x147402c80c30976))) (q (q (w 0x3cc20382eb0086 0x10bc2c1858f0496 0x3f40ae815b0876 0x15cc29a814f0292) (w 0x3042a480030d7a 0x53a021c55f0262 0x10c04686bd016e 0x1eec203812a8087)) (q (w 0x5ac2c440598d7a 0x404011844e80b7 0x1af429a836f059e 0xdbc080811a811b) (w 0x16428e808d0056 0x4c40a2858701e2 0x1af429a804300a6 0xae02186bd0296)))) (q (q (q (w 0x1661d283af00b5 0x15fa046c43f0085 0x161c0c082cf01ba 0x10c0a186ab06de) (w 0x2342c1802b0a92 0xc1418980708057 0x92c03c40438616 0x102c06d854901e6)) (q (w 0x7242c78583003e 0x1614098855f002e 0x562046c0530056 0x236015808d016e) (w 0xac048c6a90c7d 0x4d4046409f8afe 0x23604f802b0b0a 0x27e01585850276))) (q (q (w 0x1062060c1c30b19 0x161406bc40b07fe 0x1612078c00701bb 0x2341d98007001e) (w 0x27a007c02b0b0a 0x27e0158585020a 0x5c07ec24b0b1d 0x15240798079020b)) (q (w 0x16142058405081a 0x4c404f855f000e 0xac2c2808d0766 0x462007c00f0b06) (w 0x22741d0402b8202 0x2cc22a842f0042 0x12432f81d503ae 0x30c01e80ab04d2)))))) (q (q (q (q (q (w 0x2e400340218006 0x72405080a8807b 0x8d2024c5490abe 0x1bc07c836b0022) (w 0x157c164857f076e 0xc2a48049013a 0x28c02382988093 0x29c1b583570622)) (q (w 0x11e087803b005e 0xedc023803b0391 0x12405e802f0afe 0xbe06180030a92) (w 0x3200ec01d0b0d 0x15fc029843d0812 0x160c219858f0592 0xc2a4802f087e))) (q (q (w 0xedc1d5805a801b 0x1354068850c805f 0x13240688500808f 0x16e00684e70093) (w 0x84037c1250b1d 0x1cc00b80508043 0xc4411a80210146 0x86061810f060a)) (q (w 0x1522028c02f00b6 0xeac001805b8022 0x30c091825b008e 0x34028816f0822) (w 0xe405e404789ce 0x1cc04a804880e7 0x5bc27380470d52 0x8dc0618051001a)))) (q (q (q (w 0xb40c2400d85f6 0x1612016c00f0332 0x12401083b301d6 0x15fc185805d005a) (w 0x139c00185490d1e 0x3600685350012 0x8628e80cb0991 0x12c00680030085)) (q (w 0xb606d8006801b 0x1324273831301d9 0x15cc28e80cf019a 0x11e0068037001a) (w 0x3ec024c3390651 0x3406180bb00d6 0x152412481c880a3 0x2042b9855f0a02))) (q (q (w 0x340288087012e 0x3542734047808e 0x342b984c9056e 0x5040ce853480a3) (w 0x1ae2bf800f076e 0x1ce06180a706ad 0x49428083090b1d 0x15cc2c6806b01a6)) (q (w 0x3403e831100e6 0x1ae16482b709ce 0x16241d4808100b5 0xb8c1828235093a) (w 0x11e028804700d6 0x12e006804b0211 0x1dc28e4047808e 0x146028804a80b7))))) (q (q (q (q (w 0x302035c2b70095 0x21b402587a10022 0x11c02580090a6a 0x3e4037858c8023) (w 0x394064848b0676 0x1441db82e300d6 0x30c00685730afe 0x11c02580090a6a)) (q (w 0xb6c44740098022 0x242b9826d01b2 0x2600680470096 0x15cc004806b0915) (w 0xaf41814009801a 0x16dc2ce82eb079a 0x4624d84ac801b 0x3622f800d0add))) (q (q (w 0x172a023c1330a19 0x1602025c5d1074a 0x2142b7404d809a 0x1ae1fe858c80a3) (w 0x1522028c051003e 0x1b4273406f8d7a 0x5c00082830412 0x15e42e484010b02)) (q (w 0x1bc29a809906e6 0xd7c05a80bf0abe 0x1c02880b70572 0x160409b858c8003) (w 0x62c180010012 0x14600083b70951 0x2112036c10b0001 0x15cc049854901fa)))) (q (q (q (w 0x146028855f00da 0xebc02880b70b0d 0x60b585830002 0x1af416382e1009d) (w 0x42f34051816a 0x1b60d883dc8003 0x91403681fd00e9 0xd7c0c8811f048e)) (q (w 0x1be1d4857e80db 0x21ac317841307bd 0x1634201854880e7 0xe942c34075800e) (w 0x200fc01f00ef 0x4442b8407d8876 0x17241d285ce810b 0x1ae0358006811b))) (q (q (w 0x1f403584930951 0x179c02880010392 0x161c1d780a480a3 0x72403e80510afe) (w 0x62f386a90002 0x14604681ff0095 0x1ae2c283b302d5 0x163200dc01b000d)) (q (w 0x1f6000800702c6 0x2442bf83b30b09 0x1c2000c00100fa 0x1c61858305062a) (w 0xa203ac00300e9 0xa60038075081e 0x1d62cb80630a05 0xa600180290a91))))))))) (q (q (q (q (q (q (q (w 0xd422f8055025d 0x157c0e480290b02 0x6c4042856e80ab 0x10c4185805d0242) (w 0xdbc1b4810106e2 0xc142a4830d08be 0x724014800300aa 0x9440ab807e80ab)) (q (w 0x1c7a03ec6ff03f6 0xfa40d8807d095e 0x4203fc5b900fb 0xa9c1ae82b505f2) (w 0xc0c1f083cd07d6 0x6c42c182eb10d6 0x1843af84e6810b 0x186022805d80ba))) (q (q (w 0x134a046c6a90bcd 0x11c00a80630062 0x3d40b782b9016a 0x6c4039800c802b) (w 0xebc217807e80c7 0x3403185930896 0xa422f835f00ce 0x3601a808d00aa)) (q (w 0x10bc2dc805d00f9 0x164c2db844b075e 0x182031c45f06be 0x24c43785350336) (w 0xd4006858100c6 0x179c04680550052 0xbb403a400d8abe 0x5c2558847015e)))) (q (q (q (w 0x3bc24985350336 0x3408b80b70896 0x360148055011a 0x10ec02ac0770b11) (w 0x441ae40618052 0xeac2e24011854e 0x18e00680290a6a 0x7dc0c9874d01fd)) (q (w 0x21ac3178045061a 0x6c4086809300ce 0xc07a80b100be 0x160403180610052) (w 0xd202fc00d0386 0xd7c02f8387010a 0x1604030802908be 0xd62af800d0386))) (q (q (w 0xcac2cf847d0519 0xf341f5830d057a 0x2d4175886b0606 0xd202fc1b108be) (w 0x45401ac00d0ea6 0x1d141b740618052 0x72400a8847059e 0x2dc0258003007e)) (q (w 0xa401a8061002e 0x1d4c01a8029022e 0x1964014400d801a 0x3a404d80fe802b) (w 0x84273403f8416 0x1352010c0c3007e 0x11c02080c7074a 0x2d401880290042))))) (q (q (q (q (w 0x15a00ac015001a 0x152420780150776 0x3400485810006 0x1aaa00ac035016e) (w 0xebc03a40218006 0xa4020844b0956 0x199c3a182dd05c6 0x66c4208299052e)) (q (w 0x30c01081c9002e 0x2dc00a8035001a 0x37a006c55f006a 0x152a00ac00d0006) (w 0x18fc00340218276 0x2dc00680031102 0x8601085508053 0x4f201ac6a90051))) (q (q (w 0xd400680031102 0x3402f845a807f 0x112020c581000e 0x116c29a80930336) (w 0x3402e801510ce 0x3400188810082 0xc440803f0042 0xd421d800d085e)) (q (w 0x140200ac0b70052 0x24c04585830092 0x5640164021810e 0x3400a85490053) (w 0x9dc04e400d8006 0x642f3808901fe 0xa6200ac6070066 0x66001819b0bee)))) (q (q (q (w 0x14d2019c16f0071 0x5bc32c40358336 0xfe31885348073 0x14d2020c68f0a69) (w 0x82c29a40318062 0x4e0098534808b 0x14d2023c16f009d 0x5429a40198032)) (q (w 0x260048580802b 0xf420880c10099 0x18fc1da80188097 0x38a00cc00f0b0a) (w 0x179c01a803f008a 0x160c1b28501004a 0x10bc05b843b0b1e 0x50201ac58d0006))) (q (q (w 0x10bc3a98025002a 0x161c01a80b70876 0x1474073801900b2 0x34001804b0abe) (w 0x6a001c0030a92 0xda006c00301b6 0x15ca00ac0c3023a 0x1ac01640198006)) (q (w 0x14941d385288037 0x5418b8108805b 0x10bc0938570802b 0xd62b580db0ace) (w 0x9c1d386bb0b85 0xb408381b1085e 0x3406d843b000e 0x36c0568041006a)))))) (q (q (q (q (q (w 0x3605b80db0016 0x9e28d852b0ae9 0x22e2006c01b0019 0x163c1b483e906e2) (w 0x2e4340858d085e 0x6e05b8003001a 0x15aa007c00f0729 0x44181402d836e)) (q (w 0x21ac1f0832d0662 0x15d428d802705d6 0xd7c1c380030afa 0x70c2c0842f0812) (w 0x6c4006801b0876 0x1b401884da8023 0x102420883870ba2 0x44006801b085e))) (q (q (w 0x1aec2c140278abe 0x10ec00880270a3a 0x94020855f0362 0x16a008c1dd001a) (w 0x162401d83ab0062 0x9402040278006 0x7740068011004e 0x4600d800d0ea6)) (q (w 0x442c4806f0075 0x2dc006801b0ea6 0x3402a803a801b 0x6e01c80068023) (w 0x15a2008c011002d 0x3842b5800d0206 0x9c028803c804f 0x4600680110032)))) (q (q (q (w 0x1c018c0590b0d 0x103c20c4035801a 0x460088411006a 0x103c013801f0b11) (w 0x4600680110012 0xf200fc00d0051 0x4400f83b90b8a 0x4400680308023)) (q (w 0x159c0478134801b 0x161431f80f68023 0x1522008c0b70022 0x213c096401f801a) (w 0x9e00880030002 0x17c401381c300f5 0x7a008c0410022 0x4635480110952))) (q (q (w 0x14a428d884f036d 0x7e00880030002 0x17ba005c00b0021 0x7c006800b0f42) (w 0xae40b585e70d52 0x101c01680108017 0x7e00581c30b02 0xae402382df0b29)) (q (w 0x1552014c011004f 0x340018547036e 0x160420380790022 0x7c016c00b0386) (w 0x162425d858e803f 0xb4008842f003e 0x160400884070036 0x6a00fc00b0386))))) (q (q (q (q (w 0x6e00f8011016e 0xb3c0c68139038d 0x642af85890b0e 0x7c00d845f016e) (w 0x4615c816b0022 0x238c18b821d0105 0xb2426480d509ce 0x342a480c30032)) (q (w 0x2e008800b0052 0x2b2008c0690025 0x179c009c0dd0016 0x101c082822c8033) (w 0x10440608581000e 0x162425481410032 0x4c2a485730abe 0x4e005800d0006))) (q (q (w 0x1e3c2c38397001d 0x160c168832b0682 0xd641aa83710b1e 0xc5c2d0801501da) (w 0x42402d80010042 0x30c001851d006e 0x157c00680130a92 0x2c0a0857f0b12)) (q (w 0xbdc2548584801f 0x139c3ad80230066 0x2406184c901aa 0x8c01540158afe) (w 0x443ad80c503ea 0x122008c21d00d2 0xe342c3401b812e 0x1400b80b70b1e)))) (q (q (q (w 0x6c2c180f10952 0x2c0a0800f0afe 0x342a4855f0b12 0x4407d80130012) (w 0x50400780150032 0x30c2a485730b12 0x2c00680030026 0x16141d980f08013)) (q (w 0x1eea007c00b0afe 0x16341db851d026e 0x3c3a984a90002 0x2c00485490afe) (w 0x10f4000c003001a 0x2602980008007 0x179a000c1130001 0x22005c4a900e2))) (q (q (w 0x362c08005800a 0x72007c4070011 0x15fa008c57f0006 0x22009c51d00ca) (w 0x1604060801307fa 0xc2c383af000a 0x12a402140098afe 0x242c0801101ba)) (q (w 0xc2c383af000a 0x942c240058afe 0x1406b800f0f76 0x161c2bf83af000e) (w 0x400640098006 0x161c1d780050012 0xae4000c57f0006 0x260138000800b))))))) (q (q (w 0x16141da80d7000d 0x242c08081004a 0x3c01780068013 0x10400040098012) (w 0x140b540018012 0xe0018030800b 0x42c0800b01e1 0x3c00280090006)) (w 0x400180068003 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.H4 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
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
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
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
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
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
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h95 h97 h112 h125 h128 h143
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := posOk (f:=f) (i:=97) ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mpr h97)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u97 (R u65 Z27 65) 97)
  have u69 := (R u97 (R u65 Z30 65) 97)
  have u73 := (R u97 (R u65 Z32 65) 97)
  have u18 := Z883
  have u82 := Z884
  have u33 := (R u97 Z1659 97)
  have u34 := Z1712
  have u98 := Z1713
  have u100 := (R u98 (R u97 Z1730 97) 98)
  have u102 := (R u98 (R u97 Z1731 97) 98)
  have u106 := (R u98 (R u97 Z1732 97) 98)
  have u48 := (R u112 Z2435 112)
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R u97 Z3990 97)
  have u81 := (R u97 Z3992 97)
  have u50 := (R u97 Z4089 97)
  have u114 := (R u97 Z4090 97)
  have u99 := (R u98 (R u97 (R u65 Z1689 65) 97) 98)
  have u101 := (R u98 (R u97 (R u65 Z1692 65) 97) 98)
  have u105 := (R u98 (R u97 (R u65 Z1694 65) 97) 98)
  have u113 := (R u98 (R u97 (R u65 Z1695 65) 97) 98)
  have u131 := (R Z3343 u209 209)
  have u133 := (R Z3363 u207 207)
  have u136 := (R Z3392 u206 206)
  have u137 := (R Z3403 u207 207)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2577932 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1402,(R u63 Z3024 63),(R u1 Z9 1)⟩,⟨Z613,Z1606,Z3488,Z613⟩,⟨Z917,(R Z2195 u171 171),(R u97 Z3948 97),Z917⟩,⟨Z1167,(R (R Z2696 u100 100) u114 114),(R u97 Z4082 97),Z1167⟩⟩,⟨⟨(R (R (R Z296 u66 66) u69 69) u102 102),Z1433,Z3113,(R (R (R Z296 u66 66) u69 69) u102 102)⟩,⟨Z671,Z1763,Z3651,Z671⟩,⟨(R u82 Z999 82),(R (R Z2299 u61 61) u173 173),Z3970,(R u82 Z999 82)⟩,⟨Z1223,(R (R Z2802 u102 102) u114 114),Z4114,Z1223⟩⟩,⟨⟨(R Z378 u136 136),(R Z1494 u95 95),(R u125 Z3175 125),(R Z378 u136 136)⟩,⟨(R (R Z776 u95 95) u111 111),(R Z1982 u167 167),Z3896,(R (R Z776 u95 95) u111 111)⟩,⟨Z1051,(R u63 Z2396 63),Z4032,Z1051⟩,⟨(R (R Z1285 u73 73) u81 81),(R Z2884 u184 184),Z4156,(R (R Z1285 u73 73) u81 81)⟩⟩,⟨⟨Z518,Z1538,(R u63 Z3242 63),Z518⟩,⟨(R u112 Z810 112),Z2047,Z3922,(R u112 Z810 112)⟩,⟨(R u82 Z1113 82),(R Z2615 u179 179),Z4053,(R u82 Z1113 82)⟩,⟨(R Z1363 u155 155),(R (R Z2938 u61 61) u185 185),(R Z1363 u155 155),(R Z1363 u155 155)⟩⟩⟩,⟨⟨⟨Z146,Z1413,(R u63 Z3031 63),Z146⟩,⟨Z619,Z1643,Z3496,Z619⟩,⟨(R Z941 u17 17),(R (R (R Z2221 u99 99) u111 111) u123 123),Z3955,(R Z941 u17 17)⟩,⟨Z1182,Z2710,(R u97 Z4096 97),Z1182⟩⟩,⟨⟨Z310,Z1444,(R (R Z3120 u123 123) u128 128),Z310⟩,⟨Z703,(R u34 Z1802 34),Z3756,Z703⟩,⟨(R u82 Z1009 82),(R (R (R Z2324 u101 101) u105 105) u111 111),Z3977,(R u82 Z1009 82)⟩,⟨Z1231,(R u63 Z2814 63),Z4121,Z1231⟩⟩,⟨⟨Z399,Z1503,(R (R Z3200 u61 61) u190 190),Z399⟩,⟨Z780,(R (R (R Z2006 u99 99) u101 101) u111 111),(R u97 Z3905 97),Z780⟩,⟨(R (R Z1070 u69 69) u81 81),(R u63 Z2402 63),(R u97 Z4037 97),(R (R Z1070 u69 69) u81 81)⟩,⟨(R u18 Z1297 18),Z2904,Z4160,(R u18 Z1297 18)⟩⟩,⟨⟨Z544,Z1542,(R u63 Z3246 63),Z544⟩,⟨Z815,Z2070,Z3929,Z815⟩,⟨(R u82 Z1120 82),(R (R (R (R Z2641 u99 99) u113 113) u119 119) u123 123),Z4060,(R u82 Z1120 82)⟩,⟨Z1370,Z2966,Z1370,Z1370⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u100 100),Z1424,Z3071,(R (R (R Z190 u66 66) u67 67) u100 100)⟩,⟨Z628,(R Z1653 u95 95),Z3559,Z628⟩,⟨Z961,(R u112 Z2255 112),Z3959,Z961⟩,⟨Z1202,(R (R Z2726 u61 61) u181 181),Z4103,Z1202⟩⟩,⟨⟨Z336,(R (R Z1471 u61 61) u157 157),(R u127 (R u125 Z3153 125) 127),Z336⟩,⟨Z721,Z1867,Z3800,Z721⟩,⟨Z1023,Z2337,Z4018,Z1023⟩,⟨Z1248,(R u63 Z2821 63),Z4128,Z1248⟩⟩,⟨⟨(R u1 Z415 1),Z1509,(R u125 Z3211 125),(R u1 Z415 1)⟩,⟨Z788,Z2011,Z3912,Z788⟩,⟨Z1076,(R u112 Z2479 112),Z4044,Z1076⟩,⟨(R u82 Z1323 82),(R (R Z2910 u119 119) u128 128),Z4164,(R u82 Z1323 82)⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),(R u63 Z1562 63),(R u63 Z3268 63),(R (R Z559 u67 67) u73 73)⟩,⟨Z820,(R Z2088 u33 33),Z3936,Z820⟩,⟨Z1133,Z2647,Z4064,Z1133⟩,⟨(R (R Z1389 u95 95) u123 123),Z2992,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨Z249,Z1428,(R Z3094 u188 188),Z249⟩,⟨Z660,(R (R Z1657 u95 95) u128 128),Z3632,Z660⟩,⟨(R u18 Z971 18),(R (R Z2273 u100 100) u106 106),Z3965,(R u18 Z971 18)⟩,⟨Z1216,Z2755,Z4110,Z1216⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z1481,(R u127 (R u125 Z3163 125) 127),(R (R Z349 u67 67) u69 69)⟩,⟨Z755,Z1958,Z3866,Z755⟩,⟨Z1038,(R u112 Z2359 112),Z4028,Z1038⟩,⟨Z1262,Z2859,Z4132,Z1262⟩⟩,⟨⟨(R (R (R Z509 u66 66) u73 73) u106 106),Z1528,(R u63 Z3234 63),(R (R (R Z509 u66 66) u73 73) u106 106)⟩,⟨Z805,Z2027,Z3916,Z805⟩,⟨(R u18 Z1087 18),(R (R u112 (R Z2486 u111 111) 112) u128 128),Z4048,(R u18 Z1087 18)⟩,⟨(R u82 Z1331 82),Z2928,(R u82 Z1331 82),(R u82 Z1331 82)⟩⟩,⟨⟨(R Z587 u140 140),(R u63 Z1569 63),(R Z3290 u48 48),(R Z587 u140 140)⟩,⟨(R u82 Z906 82),(R u34 Z2128 34),Z3940,(R u82 Z906 82)⟩,⟨(R Z1155 u151 151),Z2680,Z4074,(R Z1155 u151 151)⟩,⟨Z1397,(R (R Z3016 u106 106) u114 114),Z1397,Z1397⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1403,(R u63 Z3025 63),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z616,(R Z1629 u160 160),Z3489,Z616⟩,⟨Z922,(R Z2196 u171 171),Z3949,Z922⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2697 u100 100) u114 114),(R u97 Z4084 97),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z300,Z1437,Z3117,Z300⟩,⟨(R Z692 u142 142),Z1764,Z3670,(R Z692 u142 142)⟩,⟨(R u82 Z1000 82),(R (R Z2300 u61 61) u173 173),Z3971,(R u82 Z1000 82)⟩,⟨Z1225,(R (R Z2804 u102 102) u114 114),Z4118,Z1225⟩⟩,⟨⟨Z385,Z1500,Z3177,Z385⟩,⟨Z777,(R Z1983 u167 167),Z3897,Z777⟩,⟨Z1053,(R u63 Z2398 63),Z4033,Z1053⟩,⟨(R (R Z1286 u73 73) u81 81),Z2897,Z4157,(R (R Z1286 u73 73) u81 81)⟩⟩,⟨⟨Z519,Z1539,(R u63 Z3243 63),Z519⟩,⟨Z811,(R u112 Z2057 112),Z3923,Z811⟩,⟨(R u82 Z1114 82),(R Z2616 u179 179),Z4054,(R u82 Z1114 82)⟩,⟨(R Z1364 u155 155),(R u125 Z2945 125),(R Z1364 u155 155),(R Z1364 u155 155)⟩⟩⟩,⟨⟨⟨Z158,Z1414,(R u63 Z3035 63),Z158⟩,⟨Z621,Z1644,Z3500,Z621⟩,⟨Z948,(R (R (R (R Z2222 u99 99) u105 105) u111 111) u123 123),Z3956,Z948⟩,⟨Z1188,Z2719,(R u97 Z4098 97),Z1188⟩⟩,⟨⟨Z320,Z1447,(R (R Z3122 u123 123) u128 128),Z320⟩,⟨Z707,(R u34 Z1803 34),Z3765,Z707⟩,⟨(R u82 Z1011 82),Z2329,Z3978,(R u82 Z1011 82)⟩,⟨Z1235,(R u63 Z2815 63),Z4122,Z1235⟩⟩,⟨⟨Z403,Z1504,(R (R Z3201 u61 61) u190 190),Z403⟩,⟨Z782,(R (R (R Z2008 u101 101) u111 111) u119 119),Z3906,Z782⟩,⟨(R (R Z1072 u69 69) u81 81),(R u112 Z2472 112),Z4038,(R (R Z1072 u69 69) u81 81)⟩,⟨(R u18 Z1308 18),(R (R Z2906 u119 119) u128 128),Z4161,(R u18 Z1308 18)⟩⟩,⟨⟨Z545,Z1551,(R (R u63 (R Z3247 u61 61) 63) u191 191),Z545⟩,⟨Z817,Z2076,Z3930,Z817⟩,⟨(R u82 Z1121 82),(R (R (R Z2642 u113 113) u119 119) u123 123),Z4061,(R u82 Z1121 82)⟩,⟨Z1375,Z2977,Z1375,Z1375⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u100 100),Z1425,Z3087,(R (R (R Z191 u66 66) u67 67) u100 100)⟩,⟨Z634,(R (R Z1654 u95 95) u128 128),Z3561,Z634⟩,⟨(R (R Z964 u67 67) u81 81),(R u112 Z2256 112),Z3960,(R (R Z964 u67 67) u81 81)⟩,⟨Z1210,(R u125 Z2735 125),Z4104,Z1210⟩⟩,⟨⟨Z346,(R (R Z1473 u61 61) u157 157),(R u127 (R u125 Z3154 125) 127),Z346⟩,⟨Z723,(R Z1875 u33 33),Z3814,Z723⟩,⟨Z1025,Z2338,Z4019,Z1025⟩,⟨Z1251,(R u63 Z2823 63),Z4129,Z1251⟩⟩,⟨⟨(R u1 Z421 1),Z1510,(R u125 Z3212 125),(R u1 Z421 1)⟩,⟨Z789,Z2015,Z3913,Z789⟩,⟨(R u18 Z1077 18),(R (R u112 (R Z2482 u111 111) 112) u128 128),Z4045,(R u18 Z1077 18)⟩,⟨(R u82 Z1325 82),(R Z2911 u128 128),Z4165,(R u82 Z1325 82)⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),(R u63 Z1563 63),(R u63 Z3269 63),(R (R Z560 u67 67) u73 73)⟩,⟨(R u112 Z822 112),(R u34 Z2122 34),Z3937,(R u112 Z822 112)⟩,⟨(R Z1151 u151 151),Z2652,(R u97 Z4066 97),(R Z1151 u151 151)⟩,⟨(R (R Z1390 u95 95) u123 123),Z2995,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨Z261,Z1429,(R Z3096 u188 188),Z261⟩,⟨(R (R Z666 u69 69) u73 73),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3637,(R (R Z666 u69 69) u73 73)⟩,⟨(R u18 Z972 18),Z2276,Z3966,(R u18 Z972 18)⟩,⟨Z1217,(R Z2776 u50 50),Z4111,Z1217⟩⟩,⟨⟨Z353,(R u125 Z1482 125),(R u127 (R u125 Z3164 125) 127),Z353⟩,⟨(R (R Z773 u95 95) u111 111),Z1959,Z3868,(R (R Z773 u95 95) u111 111)⟩,⟨Z1039,(R u112 Z2371 112),Z4029,Z1039⟩,⟨Z1265,(R Z2880 u184 184),Z4153,Z1265⟩⟩,⟨⟨(R (R (R Z510 u66 66) u73 73) u106 106),Z1529,(R u63 Z3235 63),(R (R (R Z510 u66 66) u73 73) u106 106)⟩,⟨Z806,Z2030,Z3917,Z806⟩,⟨(R u82 Z1107 82),Z2499,Z4049,(R u82 Z1107 82)⟩,⟨(R u82 Z1332 82),(R (R Z2933 u61 61) u185 185),(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩,⟨⟨(R Z588 u140 140),(R u63 Z1571 63),Z3317,(R Z588 u140 140)⟩,⟨(R u82 Z907 82),Z2170,Z3943,(R u82 Z907 82)⟩,⟨Z1156,Z2682,Z4075,Z1156⟩,⟨Z1398,(R (R Z3017 u106 106) u114 114),Z1398,Z1398⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z1404,(R u63 Z3029 63),(R u1 Z92 1)⟩,⟨Z617,(R Z1630 u160 160),Z3493,Z617⟩,⟨Z934,(R (R (R (R Z2217 u99 99) u105 105) u111 111) u123 123),Z3950,Z934⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2699 u100 100) u114 114),(R u97 Z4092 97),(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z308,Z1438,(R (R Z3118 u123 123) u128 128),Z308⟩,⟨(R Z694 u142 142),(R Z1770 u33 33),Z3697,(R Z694 u142 142)⟩,⟨(R u82 Z1007 82),(R (R Z2302 u61 61) u173 173),Z3975,(R u82 Z1007 82)⟩,⟨Z1226,(R u63 Z2808 63),Z4119,Z1226⟩⟩,⟨⟨Z387,Z1501,(R (R Z3198 u61 61) u190 190),Z387⟩,⟨Z778,(R Z1984 u167 167),Z3900,Z778⟩,⟨Z1058,(R u63 Z2399 63),Z4034,Z1058⟩,⟨Z1288,Z2898,Z4158,Z1288⟩⟩,⟨⟨Z522,Z1540,(R u63 Z3244 63),Z522⟩,⟨(R u112 Z812 112),(R (R Z2060 u100 100) u102 102),Z3924,(R u112 Z812 112)⟩,⟨(R u82 Z1115 82),(R Z2619 u179 179),Z4055,(R u82 Z1115 82)⟩,⟨(R Z1366 u155 155),(R (R (R Z2962 u105 105) u113 113) u123 123),(R Z1366 u155 155),(R Z1366 u155 155)⟩⟩⟩,⟨⟨⟨Z159,Z1421,(R u63 Z3036 63),Z159⟩,⟨Z622,Z1646,Z3525,Z622⟩,⟨Z950,Z2223,Z3957,Z950⟩,⟨Z1191,(R (R Z2722 u61 61) u181 181),(R u97 Z4100 97),Z1191⟩⟩,⟨⟨Z334,(R (R Z1469 u61 61) u157 157),(R u127 (R u125 Z3151 125) 127),Z334⟩,⟨Z716,Z1854,Z3773,Z716⟩,⟨(R u82 Z1012 82),Z2335,Z3979,(R u82 Z1012 82)⟩,⟨Z1239,(R u63 Z2817 63),Z4123,Z1239⟩⟩,⟨⟨Z405,Z1506,(R u125 Z3209 125),Z405⟩,⟨Z783,(R (R (R Z2009 u99 99) u111 111) u119 119),Z3907,Z783⟩,⟨(R (R Z1074 u69 69) u81 81),(R u112 Z2474 112),Z4039,(R (R Z1074 u69 69) u81 81)⟩,⟨(R u82 Z1316 82),(R (R Z2907 u119 119) u128 128),Z4162,(R u82 Z1316 82)⟩⟩,⟨⟨Z548,(R u63 Z1557 63),(R u63 Z3265 63),Z548⟩,⟨(R u112 Z818 112),Z2077,Z3934,(R u112 Z818 112)⟩,⟨Z1126,(R (R (R Z2645 u99 99) u119 119) u123 123),Z4062,Z1126⟩,⟨Z1381,(R Z2989 u50 50),Z1381,Z1381⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z1426,(R Z3092 u188 188),(R u1 Z200 1)⟩,⟨Z647,(R (R Z1655 u95 95) u128 128),Z3602,Z647⟩,⟨(R (R Z966 u67 67) u81 81),Z2259,Z3963,(R (R Z966 u67 67) u81 81)⟩,⟨Z1212,(R (R (R Z2749 u101 101) u113 113) u119 119),Z4108,Z1212⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z1478,(R u127 (R u125 Z3161 125) 127),(R (R Z347 u67 67) u69 69)⟩,⟨Z724,(R u34 Z1910 34),Z3823,Z724⟩,⟨Z1027,Z2339,(R u97 Z4021 97),Z1027⟩,⟨Z1254,(R u63 Z2824 63),Z4130,Z1254⟩⟩,⟨⟨(R Z429 u137 137),Z1522,(R Z3229 u128 128),(R Z429 u137 137)⟩,⟨Z794,Z2018,Z3914,Z794⟩,⟨(R u18 Z1082 18),(R (R u112 (R Z2484 u111 111) 112) u128 128),Z4046,(R u18 Z1082 18)⟩,⟨(R u82 Z1328 82),Z2912,Z4166,(R u82 Z1328 82)⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),(R u63 Z1566 63),(R u63 Z3271 63),(R (R Z562 u67 67) u73 73)⟩,⟨(R u112 Z823 112),(R u34 Z2125 34),Z3938,(R u112 Z823 112)⟩,⟨(R Z1153 u151 151),(R Z2673 u50 50),Z4069,(R Z1153 u151 151)⟩,⟨(R (R Z1392 u95 95) u123 123),Z3004,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨Z262,Z1430,Z3111,Z262⟩,⟨(R (R Z669 u69 69) u73 73),Z1751,Z3639,(R (R Z669 u69 69) u73 73)⟩,⟨(R u82 Z997 82),Z2294,(R u97 Z3968 97),(R u82 Z997 82)⟩,⟨Z1218,Z2783,Z4112,Z1218⟩⟩,⟨⟨Z366,(R u125 Z1483 125),(R u127 (R u125 Z3165 125) 127),Z366⟩,⟨(R (R Z774 u95 95) u111 111),Z1970,Z3891,(R (R Z774 u95 95) u111 111)⟩,⟨Z1043,(R (R Z2380 u102 102) u106 106),Z4030,Z1043⟩,⟨Z1274,(R Z2881 u184 184),Z4154,Z1274⟩⟩,⟨⟨Z512,Z1530,(R u63 Z3236 63),Z512⟩,⟨(R u112 Z807 112),(R u112 Z2045 112),Z3918,(R u112 Z807 112)⟩,⟨(R u82 Z1108 82),(R (R (R Z2511 u17 17) u33 33) u50 50),Z4050,(R u82 Z1108 82)⟩,⟨Z1341,(R (R Z2934 u61 61) u185 185),Z1341,Z1341⟩⟩,⟨⟨(R Z590 u140 140),(R u63 Z1572 63),Z3325,(R Z590 u140 140)⟩,⟨(R u82 Z910 82),(R Z2191 u171 171),Z3944,(R u82 Z910 82)⟩,⟨Z1158,Z2691,Z4078,Z1158⟩,⟨Z1399,(R u63 Z3019 63),Z1399,Z1399⟩⟩⟩⟩,⟨⟨⟨⟨(R Z113 u131 131),Z1410,(R u63 Z3030 63),(R Z113 u131 131)⟩,⟨Z618,(R Z1631 u160 160),Z3495,Z618⟩,⟨Z935,(R (R (R Z2219 u105 105) u111 111) u123 123),Z3951,Z935⟩,⟨(R (R Z1180 u95 95) u119 119),Z2700,(R u97 Z4094 97),(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z309,Z1439,(R (R Z3119 u123 123) u128 128),Z309⟩,⟨(R Z695 u142 142),(R u34 Z1801 34),Z3703,(R Z695 u142 142)⟩,⟨(R u82 Z1008 82),(R u125 Z2312 125),Z3976,(R u82 Z1008 82)⟩,⟨Z1228,(R u63 Z2811 63),Z4120,Z1228⟩⟩,⟨⟨Z389,Z1502,(R (R Z3199 u61 61) u190 190),Z389⟩,⟨Z779,(R (R (R (R Z2005 u99 99) u101 101) u111 111) u119 119),Z3902,Z779⟩,⟨Z1064,(R u63 Z2401 63),Z4035,Z1064⟩,⟨(R u18 Z1293 18),Z2901,Z4159,(R u18 Z1293 18)⟩⟩,⟨⟨Z531,Z1541,(R u63 Z3245 63),Z531⟩,⟨(R u112 Z813 112),Z2065,(R u97 Z3927 97),(R u112 Z813 112)⟩,⟨(R u82 Z1119 82),(R Z2620 u179 179),Z4059,(R u82 Z1119 82)⟩,⟨(R Z1367 u155 155),Z2965,(R Z1367 u155 155),(R Z1367 u155 155)⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u100 100),Z1423,(R u63 Z3037 63),(R (R (R Z189 u66 66) u67 67) u100 100)⟩,⟨Z625,Z1649,Z3553,Z625⟩,⟨Z952,Z2233,Z3958,Z952⟩,⟨Z1192,(R (R Z2724 u61 61) u181 181),(R u97 Z4102 97),Z1192⟩⟩,⟨⟨Z335,(R (R Z1470 u61 61) u157 157),(R u127 (R u125 Z3152 125) 127),Z335⟩,⟨Z718,Z1866,Z3774,Z718⟩,⟨Z1021,Z2336,Z3980,Z1021⟩,⟨Z1242,(R u63 Z2820 63),Z4127,Z1242⟩⟩,⟨⟨(R u1 Z414 1),Z1508,(R u125 Z3210 125),(R u1 Z414 1)⟩,⟨Z785,(R (R (R (R Z2010 u99 99) u101 101) u111 111) u119 119),Z3908,Z785⟩,⟨(R (R Z1075 u69 69) u81 81),(R u112 Z2476 112),Z4040,(R (R Z1075 u69 69) u81 81)⟩,⟨(R u82 Z1319 82),(R (R Z2909 u119 119) u128 128),Z4163,(R u82 Z1319 82)⟩⟩,⟨⟨Z557,(R u63 Z1560 63),(R u63 Z3266 63),Z557⟩,⟨(R u112 Z819 112),Z2083,Z3935,(R u112 Z819 112)⟩,⟨Z1129,(R (R (R (R Z2646 u99 99) u113 113) u119 119) u123 123),Z4063,Z1129⟩,⟨(R Z1388 u95 95),(R Z2991 u50 50),(R Z1388 u95 95),(R Z1388 u95 95)⟩⟩⟩,⟨⟨⟨(R Z218 u133 133),Z1427,(R Z3093 u188 188),(R Z218 u133 133)⟩,⟨Z648,(R (R Z1656 u95 95) u128 128),Z3613,Z648⟩,⟨(R (R Z967 u67 67) u81 81),(R u112 Z2268 112),Z3964,(R (R Z967 u67 67) u81 81)⟩,⟨Z1213,Z2753,Z4109,Z1213⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),(R u125 Z1480 125),(R u127 (R u125 Z3162 125) 127),(R (R Z348 u67 67) u69 69)⟩,⟨Z752,(R u34 Z1924 34),Z3849,Z752⟩,⟨Z1037,(R u112 Z2358 112),Z4023,Z1037⟩,⟨(R Z1259 u17 17),(R u63 Z2826 63),Z4131,(R Z1259 u17 17)⟩⟩,⟨⟨Z460,Z1527,(R u63 Z3233 63),Z460⟩,⟨Z804,Z2021,Z3915,Z804⟩,⟨(R u18 Z1083 18),(R (R u112 (R Z2485 u111 111) 112) u128 128),Z4047,(R u18 Z1083 18)⟩,⟨(R u82 Z1329 82),Z2922,Z4167,(R u82 Z1329 82)⟩⟩,⟨⟨Z565,(R u63 Z1568 63),(R u63 Z3273 63),Z565⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u34 Z2126 34),Z3939,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R Z1154 u151 151),Z2678,Z4073,(R Z1154 u151 151)⟩,⟨Z1394,(R (R Z3015 u106 106) u114 114),Z1394,Z1394⟩⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u69 69) u102 102),Z1432,Z3112,(R (R (R Z295 u66 66) u69 69) u102 102)⟩,⟨(R (R Z670 u69 69) u73 73),Z1753,Z3641,(R (R Z670 u69 69) u73 73)⟩,⟨(R u82 Z998 82),(R (R Z2297 u61 61) u173 173),Z3969,(R u82 Z998 82)⟩,⟨Z1222,Z2794,Z4113,Z1222⟩⟩,⟨⟨(R Z377 u136 136),(R u125 Z1493 125),(R u127 (R u125 Z3166 125) 127),(R Z377 u136 136)⟩,⟨(R (R Z775 u95 95) u111 111),(R Z1979 u167 167),Z3895,(R (R Z775 u95 95) u111 111)⟩,⟨(R Z1046 u17 17),(R u63 Z2394 63),Z4031,(R Z1046 u17 17)⟩,⟨(R (R Z1282 u73 73) u81 81),(R Z2883 u184 184),Z4155,(R (R Z1282 u73 73) u81 81)⟩⟩,⟨⟨Z513,Z1536,(R u63 Z3241 63),Z513⟩,⟨Z808,(R u112 Z2046 112),Z3919,Z808⟩,⟨(R u82 Z1109 82),Z2594,(R u97 Z4052 97),(R u82 Z1109 82)⟩,⟨Z1343,(R (R Z2935 u61 61) u185 185),Z1343,Z1343⟩⟩,⟨⟨Z612,(R u63 Z1573 63),Z3328,Z612⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R Z2193 u171 171),Z3945,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1161,(R (R Z2694 u100 100) u114 114),(R u97 Z4080 97),Z1161⟩,⟨Z1401,(R u63 Z3023 63),Z1401,Z1401⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
