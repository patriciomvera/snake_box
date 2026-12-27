import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1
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
private def s2394416 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 101717107859607) (lf 647215) (lf 141838208024582)) (node (lf 10403111059) (lf 127007486189767) (lf 3326251) (lf 10403111059)) (node (lf 1302559) (lf 8855446076609772716176) (lf 3539321) (lf 1302559)) (node (lf 4094009387) (lf 6510321693) (lf 123159664394326) (lf 4094009387))) (node (node (lf 9740205152083120300038) (lf 35737953443865) (lf 203417436438578) (lf 9740205152083120300038)) (node (lf 30238650343447) (lf 15638143177) (lf 3522881) (lf 30238650343447)) (node (lf 10537345169) (lf 16443416725) (lf 136349106503696) (lf 10537345169)) (node (lf 97318524510351) (lf 23757373539) (lf 97318524510351) (lf 97318524510351))) (node (node (lf 24740957921293) (lf 136901614182553) (lf 136904768684216) (lf 24740957921293)) (node (lf 118209782145171) (lf 5436465167) (lf 3490135) (lf 118209782145171)) (node (lf 1482921) (lf 53332287348809) (lf 131951865233436) (lf 1482921)) (node (lf 106114751783085) (lf 66527500755017) (lf 106114751783085) (lf 106114751783085))) (node (node (lf 113810124972175) (lf 175926223011888) (lf 3375389) (lf 113810124972175)) (node (lf 2080612379) (lf 62128917192721) (lf 3359079) (lf 2080612379)) (node (lf 1384489) (lf 136904298930389) (lf 113261912113206) (lf 1384489)) (node (lf 450611) (lf 1941707) (lf 450611) (lf 450611)))) (node (node (node (lf 9799024774) (lf 101167352135830) (lf 7584161841) (lf 9799024774)) (node (lf 14161240211) (lf 127007486173319) (lf 3424567) (lf 14161240211)) (node (lf 157232243326990) (lf 118211795902611) (lf 3383707) (lf 157232243326990)) (node (lf 12685025453) (lf 123160135106764) (lf 1753174) (lf 12685025453))) (node (node (lf 2885804043) (lf 101717107974297) (lf 1675405039931916340) (lf 2885804043)) (node (lf 47830836371475) (lf 1486230763086635018) (lf 3227973) (lf 47830836371475)) (node (lf 15101075613) (lf 1540279456911474710) (lf 105563317338136) (lf 15101075613)) (node (lf 96768768655502) (lf 7047274535) (lf 96768768655502) (lf 96768768655502))) (node (node (lf 1171471) (lf 172627352502298) (lf 3293443) (lf 1171471)) (node (lf 118209782145159) (lf 114912858267791) (lf 3490139) (lf 118209782145159)) (node (lf 56628540153895) (lf 66526426882073) (lf 113260301500446) (lf 56628540153895)) (node (lf 132503030849705) (lf 132506789404873) (lf 132503030849705) (lf 132503030849705))) (node (node (lf 113811198697611) (lf 12953526449) (lf 3440927) (lf 113811198697611)) (node (lf 253979) (lf 114912858316945) (lf 3244399) (lf 253979)) (node (lf 12416524455) (lf 123709622395033) (lf 136351656640566) (lf 12416524455)) (node (lf 12416622771) (lf 1859755) (lf 12416622771) (lf 12416622771)))) (node (node (node (lf 9597689991) (lf 66524279136309) (lf 132506990739664) (lf 9597689991)) (node (lf 10182981059645553156114) (lf 1035945575462789254) (lf 3391803) (lf 10182981059645553156114)) (node (lf 10671595665) (lf 7852433491) (lf 95667175669776) (lf 10671595665)) (node (lf 8707709976289488486540) (lf 1843297) (lf 1835104) (lf 8707709976289488486540))) (node (node (lf 5033517067) (lf 136902151184567) (lf 2039929) (lf 5033517067)) (node (lf 84023517546404981246148614) (lf 6241755211) (lf 3162439) (lf 84023517546404981246148614)) (node (lf 15101075601) (lf 119311441649815) (lf 126454038577176) (lf 15101075601)) (node (lf 35737416622121) (lf 128108608643239) (lf 35737416622121) (lf 35737416622121))) (node (node (lf 43433863553039) (lf 4362575925) (lf 3514795) (lf 43433863553039)) (node (lf 10330573028832560988180) (lf 114363102445710) (lf 3375457) (lf 10330573028832560988180)) (node (lf 100616656707719) (lf 136903762043093) (lf 131951999451166) (lf 100616656707719)) (node (lf 132504104607917) (lf 136905372803273) (lf 132504104607917) (lf 132504104607917))) (node (node (lf 6420178585566483398790) (lf 1679561) (lf 3195173) (lf 6420178585566483398790)) (node (lf 85772310036618) (lf 132506252353743) (lf 3506547) (lf 85772310036618)) (node (lf 15637881001) (lf 9150593986187708924056) (lf 131954281152576) (lf 15637881001)) (node (lf 12685090997) (lf 16175177933) (lf 12685090997) (lf 12685090997)))) (node (node (node (lf 13355835527) (lf 66524279136297) (lf 1085497268139327664) (lf 13355835527)) (node (lf 99516339658901) (lf 15638012103) (lf 3350935) (lf 99516339658901)) (node (lf 12953313433) (lf 16443416787) (lf 117657408552976) (lf 12953313433)) (node (lf 3288719375) (lf 193520556769360) (lf 136355548954736) (lf 3288719375))) (node (node (lf 11476885643) (lf 136902151184565) (lf 1693419987324829752) (lf 11476885643)) (node (lf 118207768879239) (lf 15906513101) (lf 3244369) (lf 118207768879239)) (node (lf 1008911880117485712) (lf 118761685827734) (lf 100066027552796) (lf 1008911880117485712)) (node (lf 35737416605713) (lf 1044962122311188646) (lf 35737416605713) (lf 35737416605713))) (node (node (lf 113809185431691) (lf 106115557073053) (lf 3277077) (lf 113809185431691)) (node (lf 12416393353) (lf 62128917192783) (lf 3539297) (lf 12416393353)) (node (lf 127005875298439) (lf 123709622509721) (lf 126455514972206) (lf 127005875298439)) (node (lf 7084346957107568115856) (lf 1117024664621220008) (lf 7084346957107568115856) (lf 7084346957107568115856))) (node (node (lf 11879456911) (lf 1630279) (lf 3162407) (lf 11879456911)) (node (lf 10478164998020038606868) (lf 132505178579089) (lf 3375481) (lf 10478164998020038606868)) (node (lf 11745468587) (lf 190221015138330) (lf 126457662455886) (lf 11745468587)) (node (lf 1396146674501828646) (lf 925775) (lf 1396146674501828646) (lf 1396146674501828646))))) (node (node (node (node (lf 1138823) (lf 100617327796375) (lf 1648379043114500142) (lf 1138823)) (node (lf 12013723795) (lf 127008023060679) (lf 3211569) (lf 12013723795)) (node (lf 17044242358287) (lf 1728595) (lf 3187075) (lf 17044242358287)) (node (lf 11879686315) (lf 12839366271999003951132) (lf 126458199326806) (lf 11879686315))) (node (node (lf 756688309946753158) (lf 66524816023593) (lf 203416228479026) (lf 756688309946753158)) (node (lf 47830836387863) (lf 15638012041) (lf 3547567) (lf 47830836387863)) (node (lf 12953297049) (lf 9003002018649834406036) (lf 1179664) (lf 12953297049)) (node (lf 97318524477583) (lf 1884387) (lf 97318524477583) (lf 97318524477583))) (node (node (lf 95117487743115) (lf 7084382990303170461848) (lf 3162371) (lf 95117487743115)) (node (lf 100615985488007) (lf 5302214671) (lf 3539287) (lf 100615985488007)) (node (lf 1482925) (lf 66526963769431) (lf 1277980) (lf 1482925)) (node (lf 132503030849709) (lf 66527500754985) (lf 132503030849709) (lf 132503030849709))) (node (node (lf 113811198713999) (lf 175926222979120) (lf 3490077) (lf 113811198713999)) (node (lf 2080612379) (lf 101553901283135817486237712) (lf 3211625) (lf 2080612379)) (node (lf 3288670247) (lf 123709622493337) (lf 117659958689846) (lf 3288670247)) (node (lf 417811) (lf 1941675) (lf 417811) (lf 417811)))) (node (node (node (lf 1543626759) (lf 101167352037526) (lf 7583965233) (lf 1543626759)) (node (lf 14161436819) (lf 127008023044231) (lf 3506487) (lf 14161436819)) (node (lf 10671546511) (lf 14228807826) (lf 83572547584016) (lf 10671546511)) (node (lf 11879686285) (lf 123160135106716) (lf 126458870415456) (lf 11879686285))) (node (node (lf 5033287691) (lf 136901614297269) (lf 136905641074869) (lf 5033287691)) (node (lf 30238650327047) (lf 13893214411) (lf 3260741) (lf 30238650327047)) (node (lf 12953264273) (lf 1540279456911376406) (lf 113259898847256) (lf 12953264273)) (node (lf 96218677297294) (lf 6913024071) (lf 96218677297294) (lf 96218677297294))) (node (node (lf 17043571204107) (lf 172627352436762) (lf 3326211) (lf 17043571204107)) (node (lf 6715326495144419672198) (lf 114363102478534) (lf 3539291) (lf 6715326495144419672198)) (node (lf 10847144907794660253702) (lf 66526963769417) (lf 117658348077086) (lf 10847144907794660253702)) (node (lf 106114751783057) (lf 132506789404841) (lf 106114751783057) (lf 106114751783057))) (node (node (lf 113810124955783) (lf 106115490054320) (lf 3490079) (lf 113810124955783)) (node (lf 87421711769747) (lf 123709085573321) (lf 3285391) (lf 87421711769747)) (node (lf 15637749927) (lf 136904298930329) (lf 1490998) (lf 15637749927)) (node (lf 12685058227) (lf 15235375275) (lf 12685058227) (lf 12685058227)))) (node (node (node (lf 11208302727) (lf 35737953558569) (lf 132506990739632) (lf 11208302727)) (node (lf 99516071190675) (lf 5973286983) (lf 3440955) (lf 99516071190675)) (node (lf 12953313437) (lf 6241853525) (lf 100065222246416) (lf 12953313437)) (node (lf 1433647) (lf 53332555800657) (lf 131956831289446) (lf 1433647))) (node (node (lf 10403045515) (lf 101717107875993) (lf 66528305946681) (lf 10403045515)) (node (lf 100615582834835) (lf 14027432139) (lf 3342663) (lf 100615582834835)) (node (lf 864778000343957648) (lf 118211661586583) (lf 131951596797976) (lf 864778000343957648)) (node (lf 35737416622097) (lf 128108608413863) (lf 35737416622097) (lf 35737416622097))) (node (node (lf 43432789794827) (lf 4362575917) (lf 3547567) (lf 43432789794827)) (node (lf 10330573028832560971784) (lf 113813011087502) (lf 3440993) (lf 10330573028832560971784)) (node (lf 127005875314855) (lf 119311441764505) (lf 136350046027806) (lf 127005875314855)) (node (lf 132503030833297) (lf 136905372803241) (lf 132503030833297) (lf 132503030833297))) (node (node (lf 7600770206283894702214) (lf 1745097) (lf 3227941) (lf 7600770206283894702214)) (node (lf 86871821664394) (lf 123709085573265) (lf 3539315) (lf 86871821664394)) (node (lf 15637749897) (lf 190221686292554) (lf 136352327729216) (lf 15637749897)) (node (lf 16443187381) (lf 16175177901) (lf 16443187381) (lf 16443187381)))) (node (node (node (lf 11208417415) (lf 66524279136281) (lf 7852417075) (lf 11208417415)) (node (lf 117110136316053) (lf 13490512009) (lf 3375425) (lf 117110136316053)) (node (lf 15100797081) (lf 14832836821) (lf 123154966773776) (lf 15100797081)) (node (lf 3154468903) (lf 15101272273) (lf 1966192) (lf 3154468903))) (node (node (lf 13624369291) (lf 136901614280857) (lf 136905574121688) (lf 13624369291)) (node (lf 118209782161559) (lf 8707854109071898132620) (lf 3359063) (lf 118209782161559)) (node (lf 368681) (lf 118211594469526) (lf 113260167282716) (lf 368681)) (node (lf 35737416572945) (lf 127558852591782) (lf 35737416572945) (lf 35737416572945))) (node (node (lf 96216999387271) (lf 103915929829532) (lf 3211543) (lf 96216999387271)) (node (lf 14564139161) (lf 53331750412305) (lf 3162467) (lf 14564139161)) (node (lf 819750800968704134) (lf 136903762043081) (lf 131953073193006) (lf 819750800968704134)) (node (lf 8855234388183685070992) (lf 1941731) (lf 8855234388183685070992) (lf 8855234388183685070992))) (node (node (lf 14027202705) (lf 56630687899719) (lf 3309863) (lf 14027202705)) (node (lf 10478164998020038606860) (lf 132506252353737) (lf 3424633) (lf 10478164998020038606860)) (node (lf 11611234443) (lf 1810525) (lf 131955220676686) (lf 11611234443)) (node (lf 1396146674501828630) (lf 925743) (lf 1396146674501828630) (lf 1396146674501828630))))) (node (node (node (node (lf 1204359) (lf 828762948696850582) (lf 1974385) (lf 1204359)) (node (lf 14161207443) (lf 127008023109831) (lf 3359031) (lf 14161207443)) (node (lf 157232243359766) (lf 712787) (lf 3219847) (lf 157232243359766)) (node (lf 12684992683) (lf 123709890928797) (lf 131955757547606) (lf 12684992683))) (node (node (lf 900812294115631238) (lf 66524816023577) (lf 8121131093) (lf 900812294115631238)) (node (lf 47832447000599) (lf 8560262142083443769480) (lf 3178821) (lf 47832447000599)) (node (lf 15100780697) (lf 1761367) (lf 86871619387416) (lf 15100780697)) (node (lf 96768768688294) (lf 1892455) (lf 96768768688294) (lf 96768768688294))) (node (node (lf 112709673787531) (lf 9150449853405299277976) (lf 3187075) (lf 112709673787531)) (node (lf 118208171532423) (lf 114912858300615) (lf 3359067) (lf 118208171532423)) (node (lf 12081004712) (lf 53332287348761) (lf 100066161770526) (lf 12081004712)) (node (lf 106114751783081) (lf 13282160193960348811304) (lf 106114751783081) (lf 106114751783081))) (node (node (lf 96217938911371) (lf 12953559225) (lf 3359007) (lf 96217938911371)) (node (lf 237595) (lf 123709085573325) (lf 3162479) (lf 237595)) (node (lf 7046832169) (lf 136903762026649) (lf 123157516910646) (lf 7046832169)) (node (lf 100617462112403) (lf 15906463915) (lf 100617462112403) (lf 100617462112403)))) (node (node (node (lf 2617434119) (lf 100617260679318) (lf 132507057660081) (lf 2617434119)) (node (lf 1220629) (lf 963883583378350214) (lf 3522871) (lf 1220629)) (node (lf 87421510402190) (lf 14363025554) (lf 85771570872336) (lf 87421510402190)) (node (lf 15906250925) (lf 123160135041180) (lf 131956428636256) (lf 15906250925))) (node (node (lf 2885902347) (lf 106115288719529) (lf 16645005492) (lf 2885902347)) (node (lf 47830836371463) (lf 13893197963) (lf 3293509) (lf 47830836371463)) (node (lf 15100747921) (lf 1540278906820018198) (lf 117657945423896) (lf 15100747921)) (node (lf 1450033) (lf 13208337187768711561254) (lf 1450033) (lf 1450033))) (node (node (lf 25840603766799) (lf 172626681348122) (lf 3350935) (lf 25840603766799)) (node (lf 7895918115861830975622) (lf 936862535504150670) (lf 3244381) (lf 7895918115861830975622)) (node (lf 100617059377319) (lf 66526963769369) (lf 123155906297886) (lf 100617059377319)) (node (lf 132504104607919) (lf 136904835915977) (lf 132504104607919) (lf 132504104607919))) (node (node (lf 113811198697607) (lf 630857) (lf 3522847) (lf 113811198697607)) (node (lf 86871888846994) (lf 132505178595529) (lf 3359091) (lf 86871888846994)) (node (lf 12416589993) (lf 136903761928345) (lf 113262583201856) (lf 12416589993)) (node (lf 12148170901) (lf 1663147) (lf 12148170901) (lf 12148170901)))) (node (node (node (lf 10134610055) (lf 35737953558553) (lf 132506990543024) (lf 10134610055)) (node (lf 117108257235091) (lf 14027399367) (lf 3506491) (lf 117108257235091)) (node (lf 15100797085) (lf 14564368595) (lf 105562780467216) (lf 15100797085)) (node (lf 26941189316623) (lf 193520556802136) (lf 136354877866086) (lf 26941189316623))) (node (node (lf 11476787339) (lf 136901614297257) (lf 1693419988130267224) (lf 11476787339)) (node (lf 118207768879251) (lf 15906480331) (lf 3162443) (lf 118207768879251)) (node (lf 1008893188419813520) (lf 118761685926086) (lf 136349643374616) (lf 1008893188419813520)) (node (lf 62126769446959) (lf 127558852821190) (lf 62126769446959) (lf 62126769446959))) (node (node (lf 43433863667727) (lf 4362575901) (lf 3211529) (lf 43433863667727)) (node (lf 12416393367) (lf 1712209) (lf 3490145) (lf 12416393367)) (node (lf 100617059360903) (lf 123709622509769) (lf 1294366) (lf 100617059360903)) (node (lf 132504104607913) (lf 1080992019110232232) (lf 132504104607913) (lf 132504104607913))) (node (node (lf 1187857) (lf 1745101) (lf 3309861) (lf 1187857)) (node (lf 1286173) (lf 132505178595473) (lf 3342709) (lf 1286173)) (node (lf 1400875) (lf 190221686292506) (lf 1572928) (lf 1400875)) (node (lf 16443220149) (lf 132507057627309) (lf 16443220149) (lf 16443220149)))) (node (node (node (lf 13355901063) (lf 35737953542169) (lf 6644457523) (lf 13355901063)) (node (lf 954862087250813074) (lf 14564335817) (lf 3440961) (lf 954862087250813074)) (node (lf 12953313425) (lf 16443449557) (lf 126453501706256) (lf 12953313425)) (node (lf 3154436111) (lf 123709823844560) (lf 2031736) (lf 3154436111))) (node (node (lf 13624500363) (lf 136902151184553) (lf 136905574121656) (lf 13624500363)) (node (lf 100615985488019) (lf 1695823) (lf 3408215) (lf 100615985488019)) (node (lf 160532187676712) (lf 1777753) (lf 117658213859356) (lf 160532187676712)) (node (lf 62126769446929) (lf 127008761233574) (lf 62126769446929) (lf 62126769446929))) (node (node (lf 113809185431687) (lf 1581121) (lf 3424537) (lf 113809185431687)) (node (lf 7969822186296669536392) (lf 53331750395921) (lf 3195235) (lf 7969822186296669536392)) (node (lf 1035923583082487942) (lf 119311441666201) (lf 1425454) (lf 1035923583082487942)) (node (lf 8855301943827363070096) (lf 15906660555) (lf 8855301943827363070096) (lf 8855301943827363070096))) (node (node (lf 1204243) (lf 12027736546106405347334) (lf 3244331) (lf 1204243)) (node (lf 14832345243) (lf 132505178546321) (lf 3449251) (lf 14832345243)) (node (lf 11745452171) (lf 6510321749) (lf 136353267253326) (lf 11745452171)) (node (lf 1396146674501730326) (lf 843855) (lf 1396146674501730326) (lf 1396146674501730326))))) (node (node (node (node (lf 1204363) (lf 101167352135846) (lf 7584161873) (lf 1204363)) (node (lf 12013756563) (lf 118211393151111) (lf 3408183) (lf 12013756563)) (node (lf 157232243359758) (lf 5839151123) (lf 3416479) (lf 157232243359758)) (node (lf 15906218155) (lf 123709890863261) (lf 136353804124246) (lf 15906218155))) (node (node (lf 1138699) (lf 106115288719541) (lf 8121131061) (lf 1138699)) (node (lf 30238650327059) (lf 1663051) (lf 3195205) (lf 30238650327059)) (node (lf 12953297041) (lf 1540279456911474758) (lf 100065759117336) (lf 12953297041)) (node (lf 96768768688270) (lf 7047274595) (lf 96768768688270) (lf 96768768688270))) (node (node (lf 918828891648401546) (lf 172627352502314) (lf 3195139) (lf 918828891648401546)) (node (lf 118209782210711) (lf 114912858300559) (lf 3391835) (lf 118209782210711)) (node (lf 1368103) (lf 48934106505241) (lf 105563719991326) (lf 1368103)) (node (lf 97318524493969) (lf 136905372803303) (lf 97318524493969) (lf 97318524493969))) (node (node (lf 113810124955787) (lf 12953559217) (lf 3408159) (lf 113810124955787)) (node (lf 2080595979) (lf 132505178595533) (lf 3211631) (lf 2080595979)) (node (lf 11879653543) (lf 136904298930377) (lf 131953610063926) (lf 11879653543)) (node (lf 12081062034) (lf 1859787) (lf 12081062034) (lf 12081062034)))) (node (node (node (lf 4764917767) (lf 1515577) (lf 132506789224625) (lf 4764917767)) (node (lf 10182981059645284720658) (lf 1035941177416278150) (lf 3359035) (lf 10182981059645284720658)) (node (lf 10671595673) (lf 1744981) (lf 86871082516496) (lf 10671595673)) (node (lf 15906349229) (lf 121510263619740) (lf 136354475212896) (lf 15906349229))) (node (node (lf 5033385995) (lf 106115288719513) (lf 16443408564) (lf 5033385995)) (node (lf 47832447049751) (lf 113263389532298) (lf 3342661) (lf 47832447049751)) (node (lf 15101075609) (lf 119311441748119) (lf 123155503644696) (lf 15101075609)) (node (lf 35737416622125) (lf 128108608643271) (lf 35737416622125) (lf 35737416622125))) (node (node (lf 43432789811215) (lf 1548349) (lf 3449251) (lf 43432789811215)) (node (lf 1253401) (lf 114363102478478) (lf 3318163) (lf 1253401)) (node (lf 127005338443943) (lf 123709622509781) (lf 126454441230366) (lf 127005338443943)) (node (lf 132503030849681) (lf 136904835915945) (lf 132503030849681) (lf 132503030849681))) (node (node (lf 113811198828687) (lf 178126521466952) (lf 3178789) (lf 113811198828687)) (node (lf 86871888846986) (lf 114912858284177) (lf 3391859) (lf 86871888846986)) (node (lf 15637815465) (lf 8265118743802991411352) (lf 123158187999296) (lf 15637815465)) (node (lf 16443154611) (lf 129757540335786) (lf 16443154611) (lf 16443154611)))) (node (node (node (lf 11208351879) (lf 66524816023607) (lf 132506722107568) (lf 11208351879)) (node (lf 99516339626131) (lf 14564270279) (lf 3522875) (lf 99516339626131)) (node (lf 10671562897) (lf 14832804051) (lf 113259361976336) (lf 10671562897)) (node (lf 3288719399) (lf 193520556802128) (lf 1884262) (lf 3288719399))) (node (node (lf 13624270987) (lf 136901614297241) (lf 1693419988130136120) (lf 13624270987)) (node (lf 100615582834823) (lf 14832771277) (lf 3342667) (lf 100615582834823)) (node (lf 1008911880251703440) (lf 118761685926038) (lf 1245208) (lf 1008911880251703440)) (node (lf 62125695688721) (lf 127558852821158) (lf 62125695688721) (lf 62125695688721))) (node (node (lf 96216999387275) (lf 106115557138589) (lf 3178773) (lf 96216999387275)) (node (lf 14563877015) (lf 53331750412361) (lf 3514795) (lf 14563877015)) (node (lf 127005875364007) (lf 136904298930391) (lf 105564793733166) (lf 127005875364007)) (node (lf 132504104607889) (lf 1117020816129196200) (lf 132504104607889) (lf 132504104607889))) (node (node (lf 9731956873) (lf 14228750536) (lf 3326245) (lf 9731956873)) (node (lf 10478020865789331144716) (lf 132506252353741) (lf 3252619) (lf 10478020865789331144716)) (node (lf 1342097980676988938) (lf 190221686226970) (lf 123159127523406) (lf 1342097980676988938)) (node (lf 1499191) (lf 925799) (lf 1499191) (lf 1499191)))) (node (node (node (lf 13356032135) (lf 66524816023605) (lf 203417436569650) (lf 13356032135)) (node (lf 1237015) (lf 15638077641) (lf 3506497) (lf 1237015)) (node (lf 15101075615) (lf 16443482325) (lf 131951059927056) (lf 15101075615)) (node (lf 97318524510375) (lf 1859683) (lf 97318524510375) (lf 97318524510375))) (node (node (lf 15944059559947) (lf 136902151184537) (lf 136905573990584) (lf 15944059559947)) (node (lf 118208171532435) (lf 5436465227) (lf 3424599) (lf 118208171532435)) (node (lf 1417385) (lf 48934106603545) (lf 123155772080156) (lf 1417385)) (node (lf 91882494582086001678942224) (lf 1908841) (lf 91882494582086001678942224) (lf 91882494582086001678942224))) (node (node (lf 96217938927759) (lf 175926223011896) (lf 3522841) (lf 96217938927759)) (node (lf 1269787) (lf 53331750363153) (lf 3309923) (lf 1269787)) (node (lf 1035927981128999046) (lf 136903762043033) (lf 105565330604086) (lf 1035927981128999046)) (node (lf 1466419) (lf 15906660523) (lf 1466419) (lf 1466419))) (node (node (lf 1812127763) (lf 118211393167559) (lf 3309867) (lf 1812127763)) (node (lf 8117414155484147122316) (lf 8265082710607389065360) (lf 3506553) (lf 8117414155484147122316)) (node (lf 3288703019) (lf 6510321741) (lf 1687630) (lf 3288703019)) (node (lf 1396146124410372118) (lf 843823) (lf 1396146124410372118) (lf 1396146124410372118))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6de0db81bd0aad 0x6dc28881b50a29 0xfdc1fc8578836f 0x145614e82768a23) (w 0x155e2c983fb0ab1 0x155c1fb83ff0ab5 0x138628484e08aaf 0x126c232c50908c9)) (q (w 0x15e61a685308ab3 0x14ca2c9c55904c1 0x167e2cc858d069a 0xb3a2d0c0e90209) (w 0x12822d1c06305d2 0x15e42c544a188a6 0x114424f45798b2a 0x13ea2cac46b04c6))) (q (q (w 0x169e24e85a589fa 0x9da2d4c29d06e1 0x13f4269435d86ba 0x10dc1cc84fb89f6) (w 0x16b623284d08b57 0x16c61cc85af8212 0xe622d9c50909f1 0x142424745b58b5a)) (q (w 0x12b42678474891f 0x4122dbc26f027a 0x16cc24245b98b6a 0x16ee0b583d88b67) (w 0x14522dec01505a1 0x16fe16885158566 0xba617482ef04ed 0x11b2177c4d10731)))) (q (q (q (w 0x3a4083846d88a6 0x15061c085408b83 0xe622e1c0af0b41 0x2e419c45c585c2) (w 0x172607481068b8f 0x4322dfc5bf05a5 0x85c0fc45cb818e 0xa641d983d68b9b)) (q (w 0x105c15c84128b9f 0xa5414e83388ba3 0xa3c17382768ba7 0x123c24d45d5852a) (w 0x17661e384128baf 0x9bc26684f70951 0x135626b84d48bb7 0x113c24445dd893e))) (q (q (w 0x1312244c1fd089f 0x177e26884c58a12 0x12422f0c4510929 0x178e23384918a0e) (w 0xb2a2f0c5e10991 0xd4c1ae45e5850a 0x3bc00380ec86bb 0x3be172827681db)) (q (w 0x122a242c5090909 0x13f425f45e788a2 0x12ea2f4c469097f 0x113c23444bb8a12) (w 0x17b60ab820c8bd7 0x15942b183430ad1 0x17c625d84d08bdf 0x163a228c45108d5))))) (q (q (q (q (w 0x11ae2b2856f042e 0x69a2f9c1c10289 0x129413745f580de 0x17de1fd859a894b) (w 0x17e62a883f90a91 0x11da2b6c3f90ad9 0x982226c13d089a 0x19408644778bba)) (q (w 0x17f6037810c8bf7 0x131a2ffc1cd04d5 0x180e25e86018a0e 0x18162cb83c70b35) (w 0x181e0a783cb0775 0xb44165803700e1 0x182e0ab83ba8c13 0x1522306c1570355))) (q (q (w 0x150a307c54f07fa 0x1654084461184aa 0x183c1e385f88c27 0x185e0e185d08c2b) (w 0x9dc2ea83f50821 0x1756184833687eb 0xa7c1eb461986a6 0x79a30dc4150826)) (q (w 0x7140d4461d83de 0xa8420b461f829a 0xacc1804621853a 0x188e16882d3053a) (w 0x189613982750601 0x98a313c28905a1 0x142427646298366 0x13bc283848689db)))) (q (q (q (w 0x97c2eb8248890f 0x11bc28184428a13 0x10da315c13d0002 0x141c277462d869a) (w 0x1114221800089df 0x111614a82908887 0x10e2317c01d05a1 0x111416745b38b66)) (q (w 0x85c29a444585a6 0x175c1254631842a 0x75412d826a8c67 0x18de09f81410c6b) (w 0x125a31cc2ed04ed 0x86c316445388a6 0x18b610b8262892f 0x6aa27dc4fb0871))) (q (q (w 0x69a31dc14702ea 0x69a31ec1850312 0x784124463f82ce 0x190e116826a8c83) (w 0x12d2322c3c90821 0xbc41ce44b58a06 0xee61df83b88c8f 0x6d42ad81b30a3d)) (q (w 0x77c10441b58326 0x9fc1a782768ab7 0xce2324c33b066e 0xce2325c35504fe) (w 0xc5418b839d058a 0xb16325864904ee 0x19260ae81690411 0xb3a326c28505a5)))))) (q (q (q (q (q (w 0x7c19d464f8066 0xc6c13b46518036 0x195603782ce8ca7 0x77232bc27f0595) (w 0x5bc1eb46598286 0x9da0b7c411082a 0xcea1a7c34f06aa 0xd9c13b4355850e)) (q (w 0x197609f82448cb7 0x10ec22081f3085d 0x10fc0b883d48cbf 0x5f40d546618876) (w 0x3be17580ee8cc7 0xb2a332c06f05a5 0x1924106466785e2 0xbee17d82768c93))) (q (q (w 0xe52334c2970519 0x9d41c6447788ee 0xd742e3438b8716 0x171e2f48328871b) (w 0x19ae08285ad0729 0x822336c0a30209 0x141c233466f83ca 0xa7c14a83ba8a0f)) (q (w 0x178e2f1824a852b 0xc8e19983310645 0x131a338c3c7082d 0xd8c13b44c78a0e) (w 0xefc20b436386d2 0x8941318439035a 0x141e1b0865a86d3 0x41a17dc2f705f5)))) (q (q (q (w 0x13c16d865b8b6a 0x19d607081048ce7 0x6aa33bc2850675 0x5c304463f8c7e) (w 0xec327467985a2 0xdd42ef83948077 0x112c24c84b68bbf 0x1302327c0010552)) (q (w 0x17ac0fd45e78bce 0x42233dc1050bd7 0xeda33ec3290bd2 0xe6233fc1530796) (w 0x26c06e42d785ae 0x12be257826e8137 0x1232260c4d70981 0x7419b448d8946))) (q (q (w 0xb541654681866a 0xb3c00c82ca8d07 0x1a1e00e82d28d0b 0xcd2344c2f10d09) (w 0xa42340c681051e 0x41a342c2cb0d0a 0xe722d6c3970b5a 0x6c0ae468b86ae)) (q (w 0x412346c2070412 0x5b4105468f815e 0x1a4e25f83288d23 0xeda34ac0850411) (w 0x12a4137469782a6 0xedc00f828c8953 0xb541774699876a 0xed42dd83bc85df))))) (q (q (q (q (w 0x1a6e1e3843a8b77 0x1a1234ec01705a1 0x5ac1ea46858556 0x1a8607483768d3f) (w 0x97a256c4ad04dd 0xd5c34046a3844a 0x132626b84c88d4b 0x9aa353c04701fd)) (q (w 0xa1419a46a9849e 0x1ab61e384108d57 0x1862357c231087d 0x1943314619816a) (w 0x112622480008cc7 0x2225c44b0001 0x11bc09e4001888e 0x11be238813c888f))) (q (q (w 0x4f2238c4730279 0x129c137413d88ea 0x9be255826e88e7 0x100a23ac4e90805) (w 0x139420144a789ce 0x117627e845c8807 0x117a231c4d708c5 0x140c26d445f8946)) (q (w 0x12ae28184b08947 0x100a23cc50308f1 0x141426e44038a06 0x628280008963) (w 0x11ca237c50508dd 0x13dc23844738a0a 0x12a627b84a888e3 0x1122137c4eb04dd)))) (q (q (q (w 0x133c2564449899e 0x120624c8480895b 0x173a225c4990895 0x95412f449982d6) (w 0xf041e185b6899f 0x136e250826089af 0x10e226ec3030ced 0xefc272c2630b4e)) (q (w 0x139e20a8411035a 0x136a274c00501e1 0xd2434944db835a 0x83c35444eb88d2) (w 0x13f60b3820689ef 0x19ea281c4c706e9 0x28c275450583c2 0x169e052832889d7))) (q (q (w 0xf1623784e30789 0x11942d2849b06d1 0xc0c19b44e388d2 0x173e11884408b6f) (w 0xc2a349c0190675 0xce419a86a9810a 0x1ace26a83948d63 0x1ad612f85dd0729)) (q (w 0x1ade1de8299076d 0xce235cc25508ed 0x21c104428b8516 0x9cc14186b08d77) (w 0x11c423e81768507 0x1af6118826a88fb 0xedc1da801f02b5 0x82c0f481e68d7f))))))) (q (q (q (q (q (q (w 0x30c0ac86c1841a 0x145618a85148d87 0x2a618380a90659 0xc1e1ad835104ed) (w 0xa2a362c3cd0769 0xa5c34c428b8192 0xd9413b46c7876a 0x28c2dc436d86da)) (q (w 0x9cc1e8865e8d93 0x1b361f884108d97 0x76211fc23f0881 0x50421741d98306) (w 0xbec36646cf87aa 0x1b4605081048d9b 0x9da369c237087d 0xa141da46d587e2))) (q (q (w 0x12cc136827c8daf 0xbc03f844b0c9e 0xc9c1b98375001e 0x2fc2ea402f8652) (w 0x12ce215843e84db 0x6fe0df846f0905 0x11be14385bd0671 0x9da241c05905a5)) (q (w 0x16400445bd8632 0x12d415446d980ba 0xf1c0ae44b5894a 0xd142d346db87a6) (w 0xc9c007827c8b4f 0xc14017400f8652 0x9cc13f86b0805f 0x10e4204826284fb)))) (q (q (q (w 0x156e2ad841e8813 0x104236ec2ad059d 0xb9c1e385e5056a 0x1b8615582ca8dbf) (w 0x195a31cc2e70c71 0x9c4342465785da 0x1b8e0b684168d0b 0x134425d84c5005d)) (q (w 0xa241dd402f872a 0xc5418546e582b2 0x1ba61a8830a8dcf 0xa1419c80850d55) (w 0xed415085ba8dd7 0xf3c12084408ddb 0x1b1614086c48483 0xc9a377c3050651))) (q (q (w 0xc1433e46f1860a 0x9e4333467d8146 0x1bd615582ce8de7 0xed237bc31f04ed) (w 0xb9428346f9878e 0x1bf611e84408df7 0x10f437fc31d085d 0x1c0e0fa843c8e03)) (q (w 0x22382c0e506e9 0xce2383c01b010a 0xd6419c4709850e 0x1c3611285688e17) (w 0x1ad2387c25504c1 0x111a388c34d044a 0x9da0d7c1af0362 0x6c61ce8387070a))))) (q (q (q (q (w 0x97a1c2c3810d71 0x168a10ec251043a 0xe042ef43878556 0x19ce07486728b47) (w 0x69a35cc1cf034d 0x170426c471387da 0xb5438bc3990e2b 0x10340d347198092)) (q (w 0x1c6e0e181a6881b 0x6aa38ec06905a5 0x5f438fc63f02be 0x17062e084c28e43) (w 0x141a391c01f0355 0x6a2392c3610d9a 0xf8c20a4727839e 0x1cae03782d08e53))) (q (q (w 0x180e1bc8603064d 0x692396c16b02bd 0x174168472f829e 0x1b3c3304731850e) (w 0xbb416546cf8cbe 0xcd438383388e67 0x4fc0e1861a8e0f 0x1cde20781a68e6b)) (q (w 0x98239cc2b305fd 0x1b9c19c46338c66 0x1cf614383550e77 0xce239fc0830011) (w 0x199428ac2d10a2a 0x188a3a0c28706aa 0xa5c1474743850a 0x82a3a2c33b066e)))) (q (q (q (w 0x3143a0474782ae 0x73409c474180de 0xef40b5815a8e93 0xf0c315415b876a) (w 0xd5418a83388e97 0x2fc0044355850e 0x1d3e14283bc8e9b 0x8220adc28502b5)) (q (w 0x5740a0816903ce 0x78421047518d82 0x1d4e1d183ee8843 0x19da3aac1e103f1) (w 0x1456142864d0a2a 0xce23abc2850775 0x1b023acc2a10532 0xef23adc751002e))) (q (q (w 0x223aec0170032 0x1cfa3afc0c3017a 0x1d8610582070186 0xa423b1c6210da9) (w 0xa5c14847658532 0xfc020862a8ecf 0x18ae1e884108083 0x14602880550a1d)) (q (w 0x1442a4804d0a2d 0x1524070853a80a3 0xe7407e838e8a77 0x17ce0e285f281fb) (w 0xa323b4c3050bbd 0x5e40d5476b8d6e 0xb6c170857a8edb 0x1dbe1c0854285c3)))))) (q (q (q (q (q (w 0xf5a3b8c1550355 0xbec20b47598eb2 0x1dd60aa820c8ee7 0x165a15dc38b0575) (w 0xe3a1c5c42709ae 0x16421c7c27104e6 0x6c0d447778ede 0x70c0a24779802a)) (q (w 0xa8434f477b8392 0x11023bec43d087e 0x10bc18e82730d3e 0x9d417f477f8efa) (w 0x1e0e1e986e28f03 0xa3a17dc2fb0739 0x1e1618586b1000a 0xeda3c3c2a107b1))) (q (q (w 0x18c1674789879e 0x8c4103478b85e6 0x1c1e00f87068f1b 0x1e3e1a183490a5d) (w 0x1e3c29a83450b1d 0x16041a6852c8a6b 0x7bc04581e68f1f 0xa7c39b83d48f23)) (q (w 0x14d43c785868e6f 0x1e3e0f782068b0f 0x6923c9c0c10011 0x20c0f34795806a) (w 0x1e6610582070f2f 0x1d8a3cac7950351 0x1d8e220843d063a 0x1e6e3b2873705a1)))) (q (q (q (w 0x92240c481096d 0xbb4315429b8536 0x12de0bc871a85db 0x1b0a315c0c90ee9) (w 0x10941c546c3800a 0x1dd61ad827c8717 0x1a4a31fc63f0f35 0x5543604693802a)) (q (w 0x13a600184e88f37 0x1e7600f83b30e59 0xb6e2bf82db0a45 0x1aba3cfc22704d5) (w 0xe3c17d47a18a0e 0x1e8e066820885f7 0x5723d2c1eb0411 0x1e9e3cc81e7000a))) (q (q (w 0xa3c19c47a983d6 0x1eae00a820a851f 0x180a3d6c1570ef9 0x1ebe1678279054e) (w 0xede1db86b707b1 0x10f21ecc06305a1 0x55400446b7878e 0x1a400447618ec2)) (q (w 0x18ba3d9c06d0f63 0x79410347b580da 0x10f40f782088f6f 0x1dae3b583bc8f73) (w 0x111235dc0bd0d75 0x17f23ddc003055a 0x1aee3b0875f0d76 0xdba2c0c6ef0b01))))) (q (q (q (q (w 0x5e40d247bd8c4a 0x1f061a886ae8f7f 0x1f0e17a82f10269 0x8220eac1d50c85) (w 0x9e41dc46438176 0x1f160ab83b68773 0xb423e3c319085d 0xcc406647c9803e)) (q (w 0xcec14b86528f97 0xd243774653866e 0x18ae31587928f9b 0x11023c9c0170f55) (w 0x33214fc29f053a 0x14923d5c35706d6 0x30410447cf8176 0x1f4e0ab82068fa3))) (q (q (w 0xd601a803d059d 0x1cba3eac7010b9d 0x1bfc220472f838a 0x8f41e786ff887a) (w 0x1f660f081fa8faf 0x14b23edc3c70d7d 0x1c1a296c0af0142 0x28c2b147078006)) (q (w 0x1722296c52d0a4e 0xbd420b4563809a 0x1f7e05781fc8fbb 0x91c124802d02ed) (w 0x6cc02686128fc3 0x108618284208fc7 0x6d60da81b70ae1 0x34a0dbc1430cb9)))) (q (q (q (w 0x13408340918122 0xb5e1a582d681a7 0x52a32ec0b70415 0x174313414b801a) (w 0x189e0be81a680bb 0x1f9603681550351 0x1e221b5c36b087d 0x38429e4789829e)) (q (w 0x110e05584428a7b 0x1f9e0f581e90bfd 0x1c123f4c3f70b05 0xc4421447eb8702) (w 0x10a623c84468623 0x190223cc3d10ee5 0x1d523b9c49b091e 0x16ce0a383bf0b66))) (q (q (w 0x110a3eec1d70fb9 0x128c1d04443814e 0x107c18884228fdb 0x113425184f50742) (w 0x14b42a54311888e 0x13d61788416883f 0x16823f7c3fb0b09 0x1de439f47f1813e)) (q (w 0x55c3a382070f2a 0x1df40f7877e8ef3 0x1fce05980088efb 0x105a0b8c1710d2d) (w 0x81a17ec3c905fa 0x1e621e4c1eb03e2 0x1d8c2094697829a 0x18b60d9862c8ec7)))))))) (q (q (q (q (q (q (q (w 0x6543fac1a90ab9 0x6560d68049028e 0x1fde05785eb0d1d 0x6260c781890bb1) (w 0x923fcc06d0355 0xb6428f42a38546 0x1da2170c2e10a2e 0x1484286834301c6)) (q (w 0x38e071866a8a43 0x149a335c3fb0aa1 0x1492318c6310e1a 0x1c36192852d014a) (w 0x15743fdc4010afd 0x71c0a681a88ffb 0x200611d843e8fff 0x200e058800108b5))) (q (q (w 0x38a402c2790de1 0xfec2bd40e38702 0x66c12648078802 0x54c3cc480983fe) (w 0x20361e384409017 0x122623481970911 0x3ce001800501e5 0x10e20b5c16b0f31)) (q (w 0x1ab2407c2170686 0xc14211481187e2 0x9ec054481383c2 0xdf41bf84b50c9e) (w 0x2a6182837506f2 0xd941b686391021 0x9ee11b83c70882 0x5121b2c18f0825)))) (q (q (q (w 0x158c28b41838306 0x17242aa44b58a92 0x5040a181da8a2f 0x124422788088c9f) (w 0x15f2404c46708d2 0x16722bec52b069a 0x205629b8811869a 0x3a42b1866d0a15)) (q (w 0x205e16d83988a17 0x206629b83450b11 0x152a40dc815102d 0x167a069c51901a6) (w 0xe541cb857d05b2 0xf243cc45198722 0x167e215836e8a97 0x16c602882e10b61))) (q (q (w 0x9e416882f50a15 0x12ec084832b0092 0x142e26c84d108da 0x49c291804d0cf9) (w 0xe4428583950eee 0x1fec1a280a3019e 0x17a42d0450b8bee 0x7c3a2481d8dde)) (q (w 0x14ea40fc20b0676 0x14ee084810500aa 0x1abc21e835b07a9 0x11b429d48218462) (w 0x62c07f482389b2 0x14620c5c25904d6 0x208e1c887771046 0x208c09388150b61))))) (q (q (q (q (w 0x119426888168b63 0x1442d7881a9047 0x20961d9833a8b5f 0xd960e8836504d5) (w 0x22413c27506e1 0x1e7a414c0c10192 0x76c09a882b84ae 0xc1c2e741db8286)) (q (w 0x62a416c3c70dbe 0x4d40a2809d056e 0xcc0ed83010c4a 0xab42f2864d00b2) (w 0x1fec3ba882d0012 0x33c1c885890fa2 0x8c40c9868d0a16 0xaea04ec78d0036))) (q (q (w 0x76c022807b024e 0x2418383e707b6 0x1abc11883bd0d6e 0x1444118108808b) (w 0x20840eb840f0c12 0x16240648331008a 0x10f404f83910326 0x1af4357833d0462)) (q (w 0x80c0f381eb03de 0x142c067809d0106 0x134440a8394808b 0x1543bb810908ca) (w 0xe442d7857f024e 0x20542da4055819e 0x179402482d50212 0x24156809d8c9a)))) (q (q (q (w 0x3040c9868d00aa 0x27c02285890192 0x2720c5c0cf0a16 0x51204ec74f07ce) (w 0x9fc19183d707ea 0x23416a837b0c12 0x13440688399072a 0x27c234846508ba)) (q (w 0x34604f81930b42 0x186c1eb83e10cad 0x204406881d70fba 0x27c0678055013a) (w 0x10042be40d1885a 0x2742ab42b7819e 0x89c10080d10b62 0x1624064818b041e))) (q (q (w 0x27c28580cf0326 0x1b540b740d1808a 0xb54304827f0646 0x5be1ca839906f6) (w 0x5bc0c5c3ff0af1 0x168404e846509a2 0xe440c981d700aa 0x150204ec09f019e)) (q (w 0xadc2bf839905b2 0x14ec23284d10a32 0xab4004416f819e 0x49c0b782cf0403) (w 0x2740ed807b00f2 0xe440c985890192 0x11404f850b019e 0xf243cf81ed03de)))))) (q (q (q (q (q (w 0x34404181e70406 0x1ea41e387d4808b 0x207a04ec23103d6 0x7c2c486790dd2) (w 0x1abc35b8751081e 0x5140f781e50f72 0x27435e81d103ae 0x8c4104820b0326)) (q (w 0xd44185833a813b 0x1ee435783b30b12 0x82410581ef03ca 0xcec2c440d18462) (w 0x1f540f383b30116 0x82c04e877d01a2 0x1f5204ec2310412 0x12d2068c2310f72))) (q (q (w 0x206c26c846d0802 0x1cea0edc0cf02df 0x16240f6c677050a 0x19da15bc20903ca) (w 0xadc0f385890116 0xd5431c42b78412 0x57400f86790b12 0x2740c981db056e)) (q (w 0x76e022820b0a16 0xd9404584990675 0x7ac0a281e70b12 0x2740ed81d704d6) (w 0x114104820b0a16 0x1724081824c83b7 0x13640ba846d08a6 0x154157839907de)))) (q (q (q (w 0x104c33b82d5075e 0x7441f9861b082a 0xcf41b88275028a 0x77c19d8337052e) (w 0x1b0410680070116 0x76c11385890722 0x142c0678045013a 0xce418a863880ab)) (q (w 0x40e33b82850cf2 0x1432883550615 0x64c0b7810302ba 0xfcc132819082df) (w 0x75c0a2804302f6 0x9dc184833a8087 0x105420982f90932 0x10c004814507e6))) (q (q (w 0x75c113815905fa 0x186c1f981448087 0x5bc0eb804302f7 0x11404e858900aa) (w 0x76c11380cf0a16 0x162433b88068087 0x1b04106808b0aae 0x10c28580450326)) (q (w 0x5be021880680ab 0xc541f385a90bc9 0x19dc14283390dda 0x2741c887ef02de) (w 0x10c067850b008a 0x5be3f48584813b 0x7c0b7873b0ca1 0x15404e815d000a))))) (q (q (q (q (w 0x10c28580450326 0x11615684828087 0xa1437682830b75 0x1d6c3e4875080ab) (w 0x504405409d8d82 0x6461ff859682df 0x10e021822d02de 0x5ba0edc1930aad)) (q (w 0xa1419c42b7845a 0xcec14b83708577 0x1f0418542d9866e 0x153a17ec08b0f22) (w 0x10c2aa430987fe 0x7419886688087 0x34406b85368647 0x14ca1aac3c70b9e))) (q (q (w 0x34a1b2c04307f6 0xd542fb40d38a7a 0x1442e443558086 0x34c2b1852080a3) (w 0x27c10580510206 0xe5426c846d0b42 0xe440c981230eee 0x4ac021853706aa)) (q (w 0x1462fb80430a6e 0x173a069c0b30cdd 0x40c2bf4355878e 0xd0c2c480bb0416) (w 0x14dc09584010b3a 0xcf41aa80430326 0xd961b2810380a2 0xebe32781f50d79)))) (q (q (q (w 0xecc3128679100d 0x64c1d78799085e 0xe4419e843f0b9e 0xd9409580510206) (w 0x9404d81e6875f 0xcdc141808b0616 0x1fbc05d86430516 0x5bc19e859d0686)) (q (w 0xebc028810306ca 0x1e62012c3650256 0x940c840518efe 0x26e00f815c804b) (w 0x1552081c7a70d19 0x8bc29b4025804a 0x44c012c043004a 0x4ae09f86348087))) (q (q (w 0xa5c32283db0df1 0xc74063836f053e 0xd541e386b701a2 0x100401785888507) (w 0x1ddc1d285870517 0xa0e1c880250506 0xce418a808b0615 0x1fec14bc2850cee)) (q (w 0x44c14180c70412 0x1612141c191004a 0x20921b2c533068a 0x82410580d105fa) (w 0x100401740d1818e 0xe443bb828a85fb 0xe9401280d11032 0xbf43f740d18086))))))) (q (q (q (q (q (q (w 0x82414b88068517 0xa5e1418025018e 0x34414b85870515 0xa0c1c883a50eee) (w 0xa0c0c985570086 0x1452021c0250232 0x13ec2ce40d180ce 0x20541c88777072e)) (q (w 0x105420982d5077e 0x89c107814507e6 0x9a41168231045e 0x9601281130086) (w 0x17da021c4d11035 0x89c0bd4025804a 0x6d60c981b482f7 0x1ee2117c1f70e19))) (q (q (w 0x5043eb42838456 0xa5e0f887a48517 0x1e0217ec27308f1 0x6439d43af84e6) (w 0xe0428640198d26 0xfd607285a2877f 0x1d640a0822d02d5 0x10b61fe857682d7)) (q (w 0x164222ec3ff0b15 0x164223cc025023e 0x19f429b4483804a 0x20740518536896b) (w 0xf9c1de44fb8aaa 0x142e17886670cf2 0x162427d83490a6d 0x11e4241812f0b3a)))) (q (q (q (w 0xf1c392835488f3 0x11e41fd81910b36 0x3942a144798906 0x50434b855c89f7) (w 0x162a286c22d08f2 0xfdc2cb442d885a 0x1c542fc45198b36 0x14863bb82e1072e)) (q (w 0x14ee2c683f90aed 0x33403481230a42 0x1e4c3db810b0012 0x70413481450e8e) (w 0x18340d2804900f2 0x14640ab83b707d2 0x1e628684790aba 0x81c3c980830199))) (q (q (w 0x18340d282690e8e 0x15740ab87c507d2 0x1e4097811f0a32 0x152a03cc50d08f2) (w 0x17fc2ae41c182ae 0x17fc0e6817a876f 0x11e403c81d50aba 0xef4164876a82f7)) (q (w 0x61c1f4875d082a 0x89c0d281a9028a 0x15742ff8157039a 0x1e423c81d502f6) (w 0x165c1fe857e82f7 0xf8c0d3806f030f 0x38a0eac4790aba 0x150c2aa85370146))))) (q (q (q (q (w 0x186c0ea85910b12 0x99431b858704ce 0x512071c07902f6 0x38c12b82590d2e) (w 0x99423c855d0382 0x1e4c3f940e382f6 0x7560d48795040a 0x8160d383e50889)) (q (w 0x81403480d30011 0x96c0ea8155030e 0x1f9c0e0861b031e 0x18dc30d818f04b6) (w 0x15740e080e30246 0x11e40bd826504ce 0x1d9420b40e380f2 0x1e4c03986670f86))) (q (q (w 0x6940d4879507ca 0x9cc31082fa83ab 0x1f0c20b820587ae 0x13c1fe851c84b3) (w 0x1cc00387a284cf 0x55412c83e3034e 0x63c12d87e703aa 0x9940e086370c36)) (q (w 0x4c42ae81cd02f6 0x38c094812f023e 0x1eea03cc47900f2 0xd0c2c440e380d2) (w 0x5d4125417b8b22 0x68416741c1834e 0x50434b41a18ea6 0x9961fd855c83ab)))) (q (q (q (w 0x1a4164c3f90afd 0x1d1c10387930e7e 0xfa430681a504d2 0xadc13281570f8a) (w 0x92215bc59b0a32 0xb242cd42fb81c2 0x8b40e287788593 0xb8407485b887af)) (q (w 0xf9619e85b685c3 0x157223cc4830ab9 0x47c23c44838322 0x15fc142850a8a1b) (w 0x143423c81310802 0x157415b848300f2 0x504116812a88f3 0x1bc1f181a68257))) (q (q (w 0x105c2e885d305fe 0x31c08f811d02d6 0x15c004416b839a 0x5543e88643026a) (w 0x6940d387e7044e 0x5ac1f983e3028a 0x11e40e6812b0c36 0x61a17fc2b700f2)) (q (w 0x5ac17f812f04b2 0x11e40e6812b0c36 0x75203cc079056e 0x20ac0a2416b845a) (w 0x5ac30d807907e6 0x1e615b8479039a 0x1de411381790289 0x1e40ab81a507ae)))))) (q (q (q (q (q (w 0x1e615b8479039a 0x91a0b5c4fd0d19 0x15c313422782ea 0x1dbc30886b4845b) (w 0x434004820f01d6 0x966063806f0d76 0xade106808b0d81 0xcf41a183370b11)) (q (w 0xf5e040800885ff 0x27c05d85a10a49 0x131417782d087c7 0xa9c301837904f2) (w 0x169420442ef888a 0x102626c84d30942 0xe64205840709c9 0x114c0e044078812))) (q (q (w 0x2c015874a8383 0x17242d083770872 0x94423684c50b4a 0x136426884d304a6) (w 0x89407483950e22 0xde420e83ac8813 0x5d41538279049a 0xb540d382cf05a2)) (q (w 0x98c1cc81ad032a 0x114c26284e109aa 0x140427c84ff0942 0x2420cac0490872) (w 0x16ac26c842708be 0x12c01082e30732 0x12e422a84590896 0x12a4239826f095e)))) (q (q (q (w 0x2c0ca83c30782 0x89407485c90b42 0x86204837d06fe 0x18641ae827d04ed) (w 0x65603285ca8123 0xa3a137c0bd0bf9 0x9f61858273062a 0xf8a147c0570d71)) (q (w 0x9f43a242e3818e 0xff407480a884fb 0x17ec30780ad0b2e 0x12ec26286ef013e) (w 0xd0c071881709a2 0xfba013c0270b12 0xab403482cf081a 0x99c08440a982fa))) (q (q (w 0x183c26c857f08da 0xff42be40ad902e 0x27c05d80ad0af2 0x9c0ca80a904fa) (w 0xe8c241817d051e 0x9e00385190722 0xde41cc82a70d05 0x119c232860109a2)) (q (w 0x3a417780490b92 0x65618282790aaa 0x145c074804905dd 0x1bc4261846d0aaa) (w 0xff42bf826f032a 0x9c24183430012 0x99e2cb8589060a 0x10dc1d3820f0ab5))))) (q (q (q (q (w 0xac40143a7886a 0x1a8420485a10016 0x9bc2aa85750a2e 0xc940fb83fd0afe) (w 0x131426c846d00fa 0xae2cb839509a2 0x186404886390de9 0x145c01080490a6e)) (q (w 0x10e2010c07d080a 0x92411282530716 0xde4048841b0a6e 0x10e21d6c2a70556) (w 0x109c1c5844d0446 0x94c0dc82608783 0x148c16f84af0782 0xb541d682cf00c6))) (q (q (w 0x126c2688399074e 0x124430084ef0b4a 0x84233846908ca 0x15fc137855501d2) (w 0xdfc2cb857507fa 0x1e4015837d0702 0x9c00485190182 0x242015c2670906)) (q (w 0x8a40a2857f0c2e 0xff42cb4091902a 0x53424c85190122 0xce404582b70fa2) (w 0x304015833d05fe 0x120c01382670012 0x7240a681a4804f 0x2461f987348057)))) (q (q (q (w 0x62a133c3ff0ab9 0x1a520c5c7510176 0x18e4165408b8116 0x2ec232804284df) (w 0x61a021c27d05c6 0xce01380330f76 0x9f404f80c70159 0xcc241828f0152)) (q (w 0xe8c28c8039000e 0x62c2ae4033804e 0xd0c2c480070722 0x2a402140ad8066) (w 0xd342c480ad051e 0x1c01c80330686 0xce28c83a3004e 0x1702021c76f0ed1))) (q (q (w 0x65417783270092 0x15541fe83050afe 0x37c02180eb0b2e 0x9c01980090b12) (w 0xdfc129838a8087 0x102435184370872 0x119429b85a50936 0x514010822908d2)) (q (w 0x1554107814d01ea 0x964104820d01da 0x165c1ff855d0122 0x21c03e85190aea) (w 0x2040218745057a 0x1e401980090112 0x2240044021804e 0xcc01083d705fe))))))))) (q (q (q (q (q (q (q (q (w 0x9e2ce8021804e 0xce1ba83e50729 0x1cf2021c11501e1 0x1400c407d800a) (w 0x19e03386dc8033 0x5ba040c6eb0011 0xaac1a740a982e2 0x3ae117841e815b)) (q (w 0x11bc2f282ad0101 0x3b61e386c68103 0x166a035c06b0219 0x3a41ba40f187f2) (w 0x13e027852281eb 0x5be2d084c701e9 0x1a020b8c21f088d 0x10420c5c3170636))) (q (q (w 0x62c3c2419587a6 0xafc2d6418b8d02 0xb041cb422f8586 0x131423684d1020e) (w 0x8be11783770996 0x142212cc62b0419 0x1d1c106820f03be 0x543b8427d82ae)) (q (w 0xafe0d3855c851f 0x8f438083d30df9 0x1512160c14107a6 0xcb2075c52d01d6) (w 0x1ea434642c38bd2 0x8f411c814485c7 0x6600a8018847b 0x1a6c40681f30f8d)))) (q (q (q (w 0xc6e0f9824285df 0x10fa19cc5dd0731 0x41a1bbc22b0f1e 0xe2e070870f0ab2) (w 0x17521d3c05905a1 0x32438440c18182 0x10fc1e885bc875b 0x38408343c18882)) (q (w 0x8ac3c786b68787 0x1ab40c6867087af 0xce619c8628831b 0x1e21f1c3f30bb1) (w 0x1fe43d843e58b9e 0x12f4300837287f3 0xff60ab83bc86e7 0x1fda204c0c50e99))) (q (q (w 0xc141bc440b83c2 0x10462638378881b 0x106e1e387250d35 0x51220ec1250a6d) (w 0x1ab4342441f896e 0x10d6176863904ee 0x112e1a385db0705 0x172222ac3c70d31)) (q (w 0x1b0222cc0e90822 0x5da22fc0050186 0xc415882a90902 0x92407a83790302) (w 0x13c422984c9049a 0xc6074842309e6 0x187c0a6879500e5 0x5de17a8414829b))))) (q (q (q (q (w 0x60620783b10349 0x11020f8c1f10e05 0xf12154c43b0636 0x184168416582ca) (w 0x126c27c83688637 0xe642f886ee86d3 0x6ec0b843c5868a 0x5c6130825f0372)) (q (w 0x10ee16e82df0949 0x62e34583570315 0x1dc00880d90045 0xa941dd82d102d2) (w 0xd9c1e682810882 0x8e2db83748023 0xdca03bc30509d5 0x11aa06cc6f1060a))) (q (q (w 0x1f620b4c20f04d6 0xcae19582a58bce 0x1bc01d80390e6d 0xe42e580e28073) (w 0x504037822b0d76 0xee14e83008073 0x10f40a082a107a9 0xfc421a429d80a2)) (q (w 0xdce0d5855c86cf 0xdd61ab836b0199 0xeee168839b0c45 0xc2a1b2c3650b19) (w 0x10d6373843f0632 0x19321bac375087d 0xcc4148446f855a 0x150c1e1855488e7)))) (q (q (q (w 0x11e608984e88787 0x1d9c148827301f9 0x12060be860c81fb 0x1bc063875f01c6) (w 0x1d9c18e85be81c7 0x1bc01c83e5087a 0x1e411886bb0006 0x35c3e583ba8933)) (q (w 0x1b3c3ba863e896f 0x68c0e584b707ca 0x12e603c801b02ae 0x82c10487470ef9) (w 0x144225ec0790462 0x15da263c57b02ae 0x42c3d5854905c2 0xef41f4860d051e))) (q (q (w 0xc8c21e82a107aa 0x17cc1bb81ef067a 0x27c11881cb038a 0xa3e03c878d0106) (w 0x131c147854b04d5 0xa3e25e80790462 0x152c3d681f500a1 0x1e4118877904d6)) (q (w 0xc8e063849885c3 0x18fc1f287670b7d 0xf543e884b887ab 0x68c028842b0646) (w 0x80c0ab87ad033e 0x14603c82310036 0x12dc01a811f0f79 0xeec00e82850012)))))) (q (q (q (q (q (w 0x1ec201ac0d70356 0xa741508035002a 0x20c1bb81ef087a 0x8c4028878d0f32) (w 0xa3c17081cb00f2 0xacc1684035897a 0x17dc2ae405185a6 0x1e4c00e85be8347)) (q (w 0x1874357837506c2 0x72e04180790462 0x1eaa01ac0350345 0x11cc168428f823e) (w 0x117214ec45f0216 0x1af4207829d0396 0x10f41e887970792 0x20c30e86b70d5e))) (q (q (w 0x94118878d0416 0x272012c03500f2 0x7bc14186b7081e 0x20e118820303ca) (w 0x19c06683310c11 0x27631c80d70012 0x2f403883e1059d 0x18e4356809d000e)) (q (w 0x6c1aa86b70856 0x75c041820902d6 0x1adc34640838462 0x20c35e81eb03ea) (w 0x62417140838462 0x27611886bd028a 0x20c04e81d10289 0xd42ae802500f2)))) (q (q (q (w 0x57404d869c804b 0x9416080788107 0x1e2012c57f006a 0xf6409a409b8462) (w 0x1abc06b84730f86 0x55410483d10072 0x1f9c0f881f504ae 0x26c3bc85ff0792)) (q (w 0x1d4a01cc079039a 0x18f40c78415058e 0x17fc01c8145030a 0x7540e6809b0ef2) (w 0x1e8410240398136 0xbc420a84f507e2 0x63c095814503ea 0xe41788129082a))) (q (q (w 0x15fc04d85ff0ef2 0x9601a8025039a 0xe5201ac3b30d3d 0xe9c30440398686) (w 0x27613a86cc8137 0x34a008c2eb0021 0xc04d40d38452 0x104c1d883ee8137)) (q (w 0xfcc38d80370ea6 0x4ae0e18179034a 0x532010c4310041 0x164c083414d838a) (w 0x1d8a0aec04d0366 0x17d42ae416b878e 0x7161828704831f 0x155201ac2990069))))) (q (q (q (q (w 0xfa41de404f809e 0x796200855c8397 0x92078c0f10049 0xbe439c41ef8802) (w 0x4ac20a83ef055e 0x5141e883f302f2 0xb0401282bd0dfe 0x3c40e687790746)) (q (w 0x1e411881ef0aba 0x9415e842c8257 0x7bc2ae81cd0ef2 0x80e03c823101e2) (w 0x1622102c1430255 0x8c43c980090fa2 0x12d42aa422980f2 0x35c09a80570452))) (q (q (w 0x7d410486af067a 0x15742ff825b0fce 0x3c403c823103de 0x51202bc049040a) (w 0x15c0938257029a 0x17fc01282bd0f26 0x8c407881ef0aba 0x185202bc20500f2)) (q (w 0xe5426c846d0b42 0x1abc04f833d0eee 0x95c0f881f50412 0x15c30f81450fce) (w 0x17fc01282bd040a 0x8c407881ef0aba 0x1ca202bc20300f2 0x1abc063836f075e)))) (q (q (q (w 0x7c40fa820907a2 0x69c31e81450fce 0x4742ff8025057a 0x15c08986370232) (w 0x8c40f7855d039a 0x4aa06bc0f100f2 0x35c08582090fce 0x8c40f7855d00ae)) (q (w 0x79a02bc07901e2 0xf0206bc0f10fce 0x3340c586a505ee 0x1c06b8209051e) (w 0xbf43bc811f00e6 0x9415e81cd0262 0x1e4c02b812f01e2 0x792066c0790462))) (q (q (w 0x960788025039a 0x61407880cd0e35 0x35e03c80250d7a 0x35c11886370205) (w 0x1af40f5812904b6 0x3c402b802500f2 0x3c40f5825b0312 0x9435e80570252)) (q (w 0xe6c20b410380f2 0x9402b80f10b9e 0xe6c394412780f2 0x3340fa81a70d5e) (w 0x49c1e986db028a 0x9435e805701e2 0x40c10482070036 0x1a3200dc0790462))))))) (q (q (q (q (q (q (w 0x5ac00d813f01ae 0x8c407880250206 0x125c2b5401b80f2 0x962c8859d0a6e) (w 0x1a4202bc0e90a91 0x1c039407982ce 0x85c2cc40cd800a 0x6a206bc5670ae2)) (q (w 0xda42cd40f182be 0xfe40d541038a6e 0x55c059873f02fa 0xe72093c7470fa6) (w 0x106c39280110dee 0x461e382f1013a 0x8fa04ec1e10499 0xfc40ca412986da))) (q (q (w 0x149411285528257 0x4d606387ce8263 0x19020a6c1a10ab9 0xfdc2a841678bc2) (w 0x62611b836a830b 0x4120c2c1850a9d 0xd241b4418b8a06 0x1f6427b8640832b)) (q (w 0x11a422784670922 0x176415c86708343 0x79e13a836683cb 0x7ae2b287f70a99) (w 0x19720b9c1730545 0xab438e41ef846e 0x7d6393855c83e3 0x80e18280e906f1)))) (q (q (q (w 0x15d2102c0c300d5 0x19b429842078036 0x1572114c54f0b06 0x1db40a242318fca) (w 0x4da12bc06d02aa 0x95c0b687ff0ec2 0x6a400180050036 0x1ed212bc06d02aa)) (q (w 0x6a400d81dd00f6 0x8ac105814100da 0x1c9c09b420b82aa 0x5543b6801b0416) (w 0x95c115876100da 0x5540f78003000a 0x10fc19082768417 0x1441b680dd053e))) (q (q (w 0x82c11b80b70106 0x7c0a88159002e 0x14ca009c1ef0026 0x5e2a880e90cda) (w 0x14ca00fc3c70dc9 0x20e2a8858d0d92 0x546001882900f9 0x15441b280e90105)) (q (w 0x15741fd86048107 0x5e41bb814483df 0x1b941e781590ff2 0x1b941d286fb03de) (w 0xfec041858883df 0x7bc10580130aba 0x5440ac845f05aa 0x82c1324083803e))))) (q (q (q (q (w 0xc1405185c683df 0xd942a88533002e 0x56422f801303de 0x4e00f81510b12) (w 0x7e18f81890265 0x9dc283839d0362 0x20c00986e100ba 0xa2437283cd08be)) (q (w 0x822009c01b02b2 0xdac30e8237016e 0x155a02ec005046e 0x9e434482d300da) (w 0xc14206832d054e 0x12fc23386010b12 0x1a22041c01308d2 0xfdc2068533054e))) (q (q (w 0x180404180a30a62 0x20e009858908ce 0x99c0a8c0050f35 0x20c1148105013e) (w 0x1a1a041c01301d2 0x5543fc815107da 0x3a4336415980da 0x153a0c4c5370aaa)) (q (w 0xffc02e80130106 0xeb202ec1590aba 0x10c102408386ae 0x20c002800300ba) (w 0x17602685228087 0x120a041c0150c5d 0x4e00980430416 0x101a021c1410cb1)))) (q (q (q (w 0x18428a41418686 0x146028827682b3 0x7be1e986e30881 0x1b02028c28500a1) (w 0x72c3b58005003a 0x7a40c1401d87d2 0x67c3b0820d00f2 0x31423c810c80f3)) (q (w 0x67e085833a821b 0x284368821b0bd5 0x8941a683388397 0x8261a68406840b) (w 0x82e0d487270e91 0x82106c1e90bd9 0xb42114c15502ae 0x95e20b81a90f3a))) (q (q (w 0x1b8212dc2810e65 0xc14018426585ca 0xa3e17880808513 0xa6619e82a90a69) (w 0xa761be837f0949 0xa7e2e283bf0729 0xa8629780a50b01 0xb3a151c0a10a6d)) (q (w 0x68408242a985e2 0x5de0eb81768343 0x1efa0ebc1250545 0x5fc13042af8386) (w 0xace037851482ff 0x1c820b5c1cd02d5 0x1362032c00300ca 0x11dc1ca81ad0382)))))) (q (q (q (q (q (w 0x2401e85f48383 0x1f6201ec06f0c9a 0x7215cc49b090a 0x25c07f42cf82ae) (w 0x3fe09782a2812f 0x209a03bc0770cd9 0x17c0d4427184e2 0x97a0a7c14f038e)) (q (w 0x70c3ed41c7842e 0x7e2170c13f0bb2 0x220a5c1fb0296 0x73c0f242e38172) (w 0x1d54243881285cb 0x59e0b387ea85d7 0x203434d81f30289 0xa8217bc1c90386))) (q (q (w 0xa8626084d5072a 0x1b2a17cc3050b4d 0x15d2076c45501da 0x36c12142fd8c22) (w 0xc7e2ee82628487 0x5420a0c2170281 0xc242ae43218192 0xc32184c0850f66)) (q (w 0x1894185430d810a 0x8142a9839105de 0x179416a850f026a 0x15742a38009006e) (w 0xc2400a830d065e 0xde00d80850f66 0xfec2ae87b30901 0xc5c3238551030a)))) (q (q (q (w 0xcbc1d680090d52 0x19820c2c085061a 0xc2e02c830988de 0x8262a981310411) (w 0x82418580370611 0x153409a85470aa2 0x9cc18c80bb0036 0x2141d68009030a)) (q (w 0x4da01bc30d065e 0xc3405d801b030a 0x4d417a83a6826b 0xcbc1d680090666) (w 0xde01b8085061a 0x21419783ad0401 0xba41664185861a 0xdc0c2813500b2))) (q (q (w 0xcbc1d683330012 0xb4a01bc085061a 0x4da02cc0850db2 0x2ec00d82cb01de) (w 0x6c09b40ef80b2 0x8941ba8598826b 0x199c2b88613041e 0x27c1fd81350a6e)) (q (w 0x2142ae80bb0036 0xdc02c832f075a 0x1c7407783190092 0x6d43338136806f) (w 0x6c38e855d006e 0x21400480590176 0xde169832f075a 0x1662d080e90821))))) (q (q (q (q (w 0xcbc1d68201006d 0x1f1201bc30d010a 0xccc18640a98152 0x167201bc03701df) (w 0x27c02c413582f6 0xccc00a82d3054e 0xdc09bc0cb0aaa 0x616181830d010a)) (q (w 0xf042ba862d0b39 0x6cc309856b041e 0x424232849b0aea 0x1ddc07a404d809a) (w 0x1804291804d0246 0x13618185a108ce 0x1342ae81f10011 0xb2a026c6b104ea))) (q (q (w 0x1ac402686250402 0x27c0c280b90aaa 0xcbc1998085006e 0x214171404d861a) (w 0x21401b8137061a 0x11405cc303061a 0x1161868333009a 0x147c06b87e30ae1)) (q (w 0xbcc178866b07f6 0xccc04f809b0aba 0x2e400180cb025e 0xc340228085006e) (w 0x11406a8434808b 0xdc05c80030196 0xccc05c81f1010a 0x38c2ae4037861a)))) (q (q (q (w 0xc340628200808b 0xb4a026c037010a 0xdc02680ef0216 0xcc41a985be806f) (w 0x105415a835c809b 0xaea040c0810bca 0xf2042c6ab006e 0x21201ec2b3017e)) (q (w 0x2e636f809b860e 0x7340b583e30479 0x3161ab8084817f 0xbea065c265069d) (w 0x2b42f240d584aa 0x14c0738106815b 0x4142ac825e80a7 0x39e2ca810681c7))) (q (q (w 0x10e421b842702c9 0x3d617a873081df 0x42e1c483170ca5 0x41209bc0e90341) (w 0x5ae07481658bc6 0x6162c4809f0a29 0x126c24287df03fa 0x1240ce819904c6)) (q (w 0xe640da831e8333 0x1b842c682d505d2 0xcf41ac835d06a6 0x14cc2c482bb050a) (w 0x97404f80a1015e 0x1224309419d8ace 0x159c0cc819d0212 0x4260ed825d01ae)))))))) (q (q (q (q (q (q (q (w 0x66633883af0cbd 0x1e620cec3450731 0x17b42ae41b58f6e 0x7f615c84ce83b7) (w 0x112a04bc297012d 0x12fc1588329067e 0x28c234816f00b2 0x14cc2a88305002e)) (q (w 0x8062778420802f 0x14ca104c0e90a09 0xc94150423d825e 0x996107826284bb) (w 0x15d4291815d0aa9 0x2bc161868e82bb 0x9d60ab83d684e7 0x128411c82630ae9))) (q (q (w 0x83c3c184c3028a 0xcf418e86b70de2 0x9e433881ad031a 0x51211cc28104ee) (w 0x8e434d81ef0856 0x7be0c6828104ee 0x7bc1da83dd0595 0xe942cd86050d5a)) (q (w 0xb6c18f839883df 0x66214bc0750473 0x1c9a0ccc3c705ee 0x540a8405b80b6) (w 0x11943f88554802b 0x6a40d682630936 0x55400a81510186 0x4c00e81868187)))) (q (q (q (w 0x14dc112859c803b 0x2dc0d580c3003a 0x55400a81510192 0xb41244015840e) (w 0x1dcc130401d848e 0x8243fb8184805b 0x11f2061c0e903c2 0x12c22140c98052)) (q (w 0x8263a3855c82a3 0x1d1a150c0a10cf5 0x18ec126420d841a 0x7840e542b58b9a) (w 0x19042eb81c68397 0xb5c221829c8573 0x14e22884d500a6 0x694107814703f1))) (q (q (w 0x934127817504d6 0x78424584950c82 0x2d605a82e283f3 0x13628a804d0109) (w 0x6a40d5816d0305 0x6ae19e808482db 0x192c13f80370669 0x9ae031855c806f)) (q (w 0xe4c16882790655 0x1bf40af427f85aa 0xaee00d87070e5a 0x15720fdc48d03f5) (w 0x133c1c141c38386 0x87422684cd0442 0xac424d84af0952 0x1642d0816f08ca))))) (q (q (q (q (w 0x5fc0b5421d8146 0x87423282530936 0x1534051856f0b42 0x9cc1d580308147) (w 0x5fe25684de82d7 0x203210ec01b0ad5 0x14e2110c6b70b3e 0xa740c542c38242)) (q (w 0xd04057830501d2 0x2072166c5890bde 0x48c29c42e3815e 0x5b60b6874685d3) (w 0x5b2179c4290295 0x9f20b6c157041a 0xbee07485a1013e 0xfa40f4867f0289))) (q (q (w 0x8b43bc81a504b2 0x7a60ab82af039e 0x5ec05d82b705fd 0x1644291881b0ce6) (w 0x5ea05dc59d057a 0x94c0ef80ef04b2 0x5d412f8263049a 0x8b43bc81a5041e)) (q (w 0x164405d82d7039e 0x12442d2849b09a2 0x1684233846908ca 0x55c1038405074a) (w 0x10042ae80e90b3a 0x39c03a81be8177 0x12410780cd02c2 0x1b041298251028a)))) (q (q (q (w 0x9f4106816d0e8e 0x40415780bb013e 0x55c10382bd080a 0x1d6200855d01d2) (w 0x98c3aa816305e5 0x944029849f0916 0x85c15c867b04a6 0x1004117856b03c2)) (q (w 0x16742ba859101d2 0x922029c3a500ea 0x14dc0ef812505fa 0x1d610782250fa6) (w 0x1e5416781e900e5 0x1ce0ab81a9034a 0x39c233849100e9 0x6b40e7804f0b92))) (q (q (w 0x3a400a859d00e6 0x157415e8101040e 0x15aa027c0530802 0xae42b54073842e) (w 0x19ea03ac0e905fa 0x1d42b581e103ae 0x15d42ce80e900e6 0xa3a027c053009e)) (q (w 0x1622029c2f1015a 0x201416540758356 0x11a415382d5097e 0x3a42e484590cb6) (w 0x85c0f540ad860a 0x2ee2f7834303c2 0xb8a066c7af05a1 0x6042f240ef8686)))))) (q (q (q (q (q (w 0xff430583e707d2 0x17432d417b850a 0x145a02ec2d505ea 0xd74024853709c6) (w 0x157402e86e105a2 0xa14074810102f6 0x81c2c88085067a 0x1742ae417b80a6)) (q (w 0x12404f80cd02da 0x3a41a180ad103a 0x15640b84181860a 0x5742ae840305f6) (w 0x4b4092852305fa 0xe9408085910a6e 0x6042ba80e9080a 0x3a40bd858900ee))) (q (q (w 0x576027857f0b3a 0x1b820b8c0490309 0x14dc1a9835d0c72 0xa142b581cb02f7) (w 0x85c3fb4181810a 0x15d4074856b03c2 0x16740c081858b12 0x13c2bf815d01d2)) (q (w 0x1b5c19e85b2809f 0xb220aec0850e9e 0x10c3cc4181809e 0xfac30640438ef2) (w 0x6ae3c580a900c6 0x5b20dfc0490cb5 0x126c02484650fe2 0x73e074826301ce)))) (q (q (q (w 0xcf41a180850b11 0x146c0f4c40703af 0x10a0f5c1cf037a 0x10e0ab81eb041e) (w 0x10c03183e90c19 0x166c1fd855d0152 0x10e0c0804f0b3a 0x83c11281270a6d)) (q (w 0x167429181bd039e 0xfec2ae81ab002a 0x13c0c080430b36 0x11d40dd84708087) (w 0x18c024851f01ce 0x1574061825304a2 0x4242cc80d70572 0x13c1d2856701d2))) (q (q (w 0x2a60218181057a 0x11b42e481510b41 0x784223831109e6 0x19ec0b880e68187) (w 0x94406182130fee 0xe940de802d04a6 0xb32061c1e101d2 0xc1417180310fda)) (q (w 0x15a40f0858f0b12 0x50403a840681af 0x159203ac5130a36 0x162405d80af0b8a) (w 0x13542d0809f0a2a 0x126c24f804908ca 0x1d40de826301ce 0x1d6074810100e6))))) (q (q (q (q (w 0x17bc18283f50585 0x18c4235804d0b12 0x27c2824109842e 0x15920a0c5150ad6) (w 0x162405d82e3080e 0x1d403181090282 0xfec2ae80e90b3a 0x10c0c081010152)) (q (w 0x2a6151867a80eb 0x2ee04282850195 0x2a2039c0730b39 0x2142b5835903c2) (w 0x1624205856a8153 0x60407480730152 0x6fa021c0750086 0x136042804d067a))) (q (q (w 0x1341ae82d50dc1 0x16240428285009b 0x157c0e5852901de 0x15b4074856f040e) (w 0x119c219820080e7 0x162417185c30fee 0x81c2af81e10176 0x15c4074856d00e6)) (q (w 0x10e02780430ae6 0x572027c16d0ab9 0x22039c56b042e 0x8203ac157036a) (w 0x52406440a98642 0x121424785cd049a 0x121424782b48197 0x50602181868213)))) (q (q (q (w 0xdec173824f0d4d 0x14dc2a186330132 0x5d40a285df019a 0x7241828077070a) (w 0x1fe402d82af035a 0x1f940368589026a 0x2a4114800301e6 0x8607481010042)) (q (w 0x173404e81630191 0x11b424684530b92 0xae4129825103c2 0x132c26c803280b7) (w 0x32c24d403380b6 0x1b610b80e704c6 0x148c03180f501e1 0x12b409e81610376))) (q (q (w 0xdf426b84390696 0x16c019850106fe 0x94c04f806d035a 0x85c15c867b04a2) (w 0x840c2856b03c2 0x165c07483ff0aba 0x16440a0859d0086 0x8402185188043)) (q (w 0xce15187d88043 0x27c15482ab0589 0x6242d080490b12 0x49408084650a2e) (w 0xcf401b81b080b7 0x16c0ca81030b12 0xbc420281250a6e 0x24c1b180dc806f))))))) (q (q (q (q (q (q (w 0xab414d809f0012 0xb4433a81450556 0x124232802b0552 0x18cc1c5849b02ea) (w 0x5407082f104c2 0x27c0b2405b825a 0x23401f80dd08fa 0xfe07080f901f6)) (q (w 0xf0c125804b08f9 0xfc2308465091e 0xfc41b1864706f6 0x6e427a841502e6) (w 0x4b4291805b035a 0x87c11282230a6e 0x3841788101041e 0xfe2ae80150a86))) (q (q (w 0x116c10180cf0161 0x435c82a70266 0x78c0ba80290552 0x35412580490016) (w 0x119424784c50786 0xfc12f80e30936 0x150c07082b90ad6 0x1574048803705fa)) (q (w 0x4042cb818707fe 0x1464010859d0086 0x148a000c5750086 0x2e2c8857f0ce6) (w 0x752010c35b0d95 0xd440284029846a 0xba40754037810a 0x17bc182881d07ea)))) (q (q (q (w 0xfe1c881010036 0x35a028c0ef0b31 0x1441fd82e30686 0xe4400d8589007e) (w 0x1342994051857a 0x21407485990396 0xc0c018404d850a 0x16e1fd82bd0cee)) (q (w 0x19342f280630075 0x11442d0403b810a 0x1d5c0a381ff0916 0xec1f5872f0f0e) (w 0x16c04f80b504e2 0x1341fd855d03e2 0x1542b5839f03c2 0x6c0288085050a))) (q (q (w 0x162201dc391074a 0x73409b403f807e 0x4d4171404d815e 0xfe2c4803f0722) (w 0x1c413783dd02ed 0x1f418a800702b6 0x6c28a867703da 0x5ea003c285010a)) (q (w 0x3a433d859d0436 0xa140808007013e 0x6c042856b03c2 0xdc2003c03f0076) (w 0x19dc18a86390102 0x4da028c0850c42 0x1c0e68051013e 0xfc2b5803b0722))))) (q (q (q (q (w 0x20242d040078036 0xee080840100ae 0xb2201fc0070ff9 0xa8c0d04007800e) (w 0x1acc0fc405781d2 0x15c09180e90eee 0x8a02bc1cd0722 0x6840fc809f0992)) (q (w 0x205409180e90eee 0x1342c48057067a 0x1c0e6821d0722 0x72c11e4007807e) (w 0x16342b380e90b32 0x15741fd80070036 0xdec32385908047 0xc14171816f067a))) (q (q (w 0x1c011821d015e 0x162405d85908047 0x5fa011c0070046 0xa4c1d082b10626) (w 0x9cc018805902de 0x2bc074830505c6 0x1360f082bd007f 0xc0c29780b50ced)) (q (w 0x3a42c780310396 0x1540f8839f0176 0x7840268589050a 0x8c0c982bd074a) (w 0x4da018c007043a 0x1c2c29b404d815e 0x68404f80a100a2 0x1342c4828501d2)))) (q (q (q (w 0x8c01881cd043a 0x1642018c2c90047 0x3fc01d4007800e 0x73407f81a0809b) (w 0x784074804d0aba 0xc40118007043a 0x64c01f8588800f 0x1c5c2c8402383c2)) (q (w 0xcf4370804905aa 0xa1404d8775006e 0xe9410e8023010a 0x8e00381a3057a) (w 0xe9410e81e1007d 0x16240d18193057a 0xb240038023018a 0x13bc409856a8047))) (q (q (w 0x4a407585a108ce 0x40400d858903ce 0x2fc35f839f0172 0x8c16083c70036) (w 0xd7c11f4031800e 0x2bc05085890a56 0x10042b081e10076 0x2fc2ae403b8036)) (q (w 0x8c1e380310076 0x1c8c38f4007800e 0x1c28c402385a6 0xbd403182568063) (w 0x1ddc09185368077 0x95c16a83970142 0x13540838049030e 0x6c0d081f908a2)))))) (q (q (q (q (w 0x3a40038031039a 0x1c241801b0ad6 0x93c04780f6807f 0x8640b482110082) (w 0xaec3aa84570b1e 0xc3c1a9844f0886 0x146c31c84930096 0x51c01d8257049a)) (q (w 0x6a4216853f02ea 0x14bc0248123034e 0x2ac05081070b12 0x118c22880af014e) (w 0x1c0e681f90342 0xfc00d856503c2 0x162c13380e90062 0x15aa003c007007e))) (q (q (w 0x1c097801b0546 0x83c0cd83b68077 0xcc12681ff049e 0x113c10e81e10c82) (w 0x41423384690922 0x3a4003812f0076 0x6408640078062 0x1e00385548033)) (q (w 0xc619e80850af1 0xfdc2cb87430109 0x134426281c48067 0xcc2c48587053e) (w 0x1dbc1fd855d00de 0xda019c59b0a86 0x206401740378eea 0x1bc2cb80370b12)))) (q (q (q (w 0xaf41fd83f70aba 0x464019859b0ede 0x16440038113023a 0xee32a855c8067) (w 0x2052019c0330591 0xea43aa403f8232 0x165c2ce821b0872 0x169426c848d0a6e)) (q (w 0x1dbc1ca404189a6 0x464089803f0082 0x1bc105403f800e 0x46415d804b8906) (w 0xcc19e88190226 0x13601f80070232 0xb0400c815f0095 0x44c08c80330036))) (q (q (w 0x14da01fc03f000e 0x134425d804b85f2 0xfc2c4876f072a 0x1c0898119009a) (w 0x73401e403f830e 0x1934181819e807b 0x56c1cf83e70846 0xe5426884ed007a)) (w 0xa1401880190ede 0xe9408981190036 0x33 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,16644571167),(3,1581214),(5,1008919575893049375),(7,846849518089030855946956030024),(8,1121528813870391503),(9,136903090692231),(10,12282355847),(11,72541379032613765155315740),(12,41210956502042878041366599324945621042),(13,1581239),(14,172627352502283),(15,5050877131127955068161976721178768),(16,136905372655817),(17,69520872489714885332385934),(18,13873068559294688067700),(19,1117019163707097185),(20,136901480013993),(21,1085468127255675049),(22,292766964819296282),(23,3763572690784044638286),(25,16107962561),(26,131957033328807),(27,1121523315238363278),(28,1585333595798208599),(29,936862535503831086),(31,1035951072550330423),(32,13024518335200569786423),(33,136354945564703),(34,932345738851180590),(37,1540314641954693175),(39,1040432129304018990),(41,1085494518890553551),(44,45084943048726),(46,596750272947017100937031573530),(50,1035927981598695563),(51,114363102126219),(53,932332544376094855),(57,69823804979453883109548097),(58,8523224525002308141190),(60,453139555803097756709925568650),(65,114363102060679),(66,127008090284239),(69,116010826260627),(75,544748932320243194737175191692),(77,1121523315238363340),(81,4543735167949171802489102759690265),(86,7637388944063959654414),(92,1121528813870309583),(93,127008694264015),(95,1121528813870129327),(96,972895731307700371),(97,571990864488738264249190834193),(98,1121523315909517519),(104,8523364149783822516363),(105,100617461899411),(108,414379550068785222),(118,9187564043226314358990),(126,569520428044771573778397487238),(132,1022591368193752535319313793050),(133,1008927826995937430),(147,69823103863554299089068166),(149,1121528812326723753),(152,9150296712868308394014),(154,136354475982937),(165,767611684168065468537604784168),(166,71335109796399563205386286),(167,1040427732532715665),(172,8523364149783822516369),(179,3579037678458137452570),(181,2089303615528814951735266484936730),(185,128102769434758),(189,8892308042858536419352),(193,98967926169768),(195,1884366),(197,414376247775412246),(198,1121528813870252205),(199,932341891298746414),(200,1884207),(202,124528251687765581784162329),(204,616566985868155845438965407888),(206,1585320400987488281),(215,1747432393037717551),(216,1013428677374443677),(219,1116998273120706712),(224,433321934195562145398640836634),(225,132503030833198),(227,1441218405574606903),(231,69822218379241485211402271),(235,1040445321497026649),(236,7084346957107501006992),(237,1040432131183132718),(242,1121528813870227632),(243,1121528812729393357),(244,69823103579789034422542392),(246,1040449725315334290),(247,75264155603635255575969879),(248,113812742463627),(250,1085458779393343534),(252,15791282218592226435098),(253,1950089428668399638),(254,292764765795885078),(258,36573585072016539659739153),(259,1499200),(260,1040432681274490926),(262,1040432131384664214),(272,5050916748231932676825507436077208),(275,172634801668146),(278,96768768483467),(279,436899746691670042),(280,932345739991900206),(284,62264992809344177577328688),(288,1121523315305160857),(289,8006751720835441393832),(301,1085494517682487497),(302,129665558979611727667847223),(306,175934276116528),(309,113809185431598),(310,972895731307503763),(314,9187564043223428407471),(317,9187564043225039036569),(319,4198810392246935437665321391415318),(321,1121523862846480534),(324,3615953694498962653215),(325,136904701386921),(330,127007620407462),(331,62263258774856207245377553),(332,574471885158684338592804446295),(334,213311766110280),(336,2066283061724846440473),(338,188570002710550),(340,1085491219147604110),(343,132502896615590),(345,8523364149784896331926),(347,116010759012502),(348,544971293066715162),(351,96768432914478),(354,8302003220902328230038),(356,1966286),(364,74961665925842512922214550),(365,113259362132049),(368,75264524664630714949877933),(369,48384350543903),(370,9187564043224904753297),(373,441400595996663846),(374,1121528814205788361),(375,1121528813870317779),(377,6287799533827022899667315317899304),(379,9187564043225642967215),(382,12886179901),(387,136903762043084),(397,936862535235395729),(438,136903761952921),(441,93469629595694),(451,113813212225681),(454,968386083359498375),(455,14832705692),(471,1008923428546789520),(476,1040455769877454919),(482,436896997979660310),(497,1121528813869990061),(516,118208171532426),(525,1121530463808970977),(526,15100780568),(527,1085466477988216974),(541,1747449987371507729),(546,8486466158039661658246),(548,222652312666118),(562,3383583),(578,3383607),(582,3547447),(583,3383611),(592,3547457),(593,3187043),(595,1765472633426133038),(597,3187015),(600,3219811),(601,1121515068766748853),(605,3383639),(615,175926222979101),(618,3514721),(619,36573880323514957748928556),(621,238056146214972),(622,1040449725315334227),(627,72846488431799447537066040),(628,10470252679),(630,3383667),(637,1277979),(643,136904298930380),(651,19194429454),(652,1966310),(669,131956429406304),(707,1117015867252736089),(722,3449209),(725,4464634536726706651192),(741,968374535870169230),(742,11437526296992653131814),(748,1121528814205984944),(754,1040449725382910154),(763,1966127),(766,932341340804694166),(771,1085494517078286505),(774,1040432130981970062),(776,10469515325),(780,118211795427475),(790,11806461178466844139537),(796,132505379938511),(799,576949579437753854169768378502),(803,1085491220020134095),(804,8486326530506415587462),(815,136904768684244),(817,96218408804491),(818,932356186829086879),(827,1040449725517127830),(830,396364598044991502),(831,1085494518957400233),(859,1121530463808970936),(863,8560329705972183711912),(865,127005875232903),(866,1121523315976560841),(869,136905372664009),(873,1121530462130856089),(880,114363102503110),(888,188022394642502),(889,1085491219147604039),(895,136904768422068),(905,111612242813070),(908,941330943712100383),(914,1121528813937500377),(917,936862535235526815),(928,968387731083485319),(936,8486326528305781686406),(937,129757808771242),(938,170428060852262),(951,10469777501),(955,15033663581),(957,132503232192687),(964,1121523315976298665),(965,1013423729169260689),(985,113811198722191),(998,1540297598852866070),(1004,170428060852246),(1008,11585897383967259476012),(1018,96768164479022),(1020,932341341542989959),(1021,1687599),(1022,1687726),(1024,1121530462130839705),(1030,1121528813870317752),(1031,113643491624268673533354039),(1033,203416228519991),(1034,136349643186265),(1036,117657945514073),(1037,12987624833859011608673)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2394416,get4 s2394416 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2394416 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x642c48587005d 0xaf41d2811903c2 0x1c089803f0ede 0x8840a240198066) (w 0x96c2ec826903a2 0x2e435f83e707b6 0x641e380bf0516 0xcc01f81190036)) (q (w 0x13ec0fc4019800e 0x1354200855d039a 0x47408c881b0afe 0x1c01980190226) (w 0xc405f87fc8063 0x1644019803f0032 0xc60be855c8033 0x1572019c1790ab9))) (q (q (w 0x6942ae403d82aa 0x1360ab855c807f 0x1572028c05f0ab9 0x1bc2ae405580d2) (w 0x16e332855c80af 0x157202fc6630ab9 0xe1c2ae40638c0e 0x1b60c9875080d3)) (q (w 0x1572037c1930c91 0x1e2c2ae40718e82 0x1f63d9855c80ef 0x1572040c5fd0ab9) (w 0x18342ae408d8e56 0x24631f855c811f 0x1572049c7f90ab9 0x1c4c2ae402b8056)))) (q (q (q (w 0x276116855c8133 0x762050c7890ab9 0x107c2ae40a78326 0x2ae093855c8153) (w 0x1572058c77b0ab9 0xabc2ae407980f2 0x2fe0e0855c816b 0x1572064c2f70ab9)) (q (w 0x53c2ae40cb8566 0x33e172855c819b 0x157206ac1f10ab9 0x6642ae406580ca) (w 0x38613a855c81af 0x1572071c20d0ab9 0xa42ae4015802a 0x1d603a855c8053))) (q (q (w 0x1572011c0230ab9 0x73c2ae40e78212 0x3be1cf881281d7 0x6600d80190ad5) (w 0x1e00c811f000d 0x6600380010aa9 0x6e04f80df0101 0x135a078c0070ae9)) (q (w 0x10941cc843905ba 0x44401288150a46 0x94426884f9021e 0xae407382fd04a6) (w 0x1c204808101be 0x78402b821703ee 0x7f400d82b8804b 0x6e10b85430c22))))) (q (q (q (q (w 0x2940ce827f0071 0x6c08785370082 0x85c0128589026a 0x194078859700ae) (w 0x61c0c881f70032 0x61a012c59d0b22 0x6407881150036 0x6e2ce8191004a)) (q (w 0x8a012c2870719 0x8e15680550062 0xb9c155814d0829 0x94004403987e2) (w 0x85415040258c32 0x9407485370083 0x9dc00385750aaa 0x146401c81e10042))) (q (q (w 0x960fb80230036 0x165c074830502d5 0x942c481e10aaa 0x37e0c88025857a) (w 0x130c10a80a503f5 0x59a025c04b0a6e 0x43c17e854309f6 0x15d42c883050096)) (q (w 0x9da073c1e1000e 0x84183800904da 0x39c2c4407180e2 0x19401c807101e7) (w 0x37c00d851903ee 0x13a403540658322 0x1c4148406b8106 0x454046838f00d6)))) (q (q (q (w 0xbc40fb8023004a 0x6c01c85070c8e 0x61c0c8851900ca 0x6c02185548037) (w 0xa943e64023800e 0x52c09d87e0804b 0x10e224847b08fe 0x6e40dd848d05e5)) (q (w 0x148c40d829709b2 0x3542044065902a 0x16aa035c0cb050a 0x1ac16d8065084e) (w 0x78410b83a5102a 0x1960888591021e 0x16440f0810f0095 0x10a032c0650b12))) (q (q (w 0x1f6400e800d00fe 0x126c242848f0eaa 0xbf4006c1c70572 0x6c1d2821700ca) (w 0x3c401181e1000e 0x294012401d8b3a 0x85c0064025883a 0x6c1d282fd0aea)) (q (w 0x8c00e811503c2 0x17dc006c59d000e 0x203c0a383b8803b 0x16942e6832701de) (w 0x127424284bb09da 0x65c17540438936 0x9440d784a30742 0xc1402181c704c6)))))) (q (q (q (q (q (w 0x10e10b81e1074a 0x19c211840909b9 0x81424d82d509da 0xbd418d40658c5a) (w 0x16440bd80650a46 0x2141428073073e 0x10a032c1e103ee 0x1942c48591026a)) (q (w 0x34011801b0ff6 0x76078801d0b3a 0x9417e84fb0571 0x2ec2c48217000e) (w 0x3c4006801b0ff6 0x14ea006c59d003a 0x3400d835f010a 0x15bc07480410a5e))) (q (q (w 0x155200ec1e1000e 0x7842c480238512 0xc1402c4025873e 0x362021c555015e) (w 0x1ddc13c80350532 0x1ec088811705a2 0x15c1b9818f03ba 0xf9c1f680a10086)) (q (w 0x3404d8589054e 0x166003801b03ee 0x1642032c36d1001 0x10ac032804b8096) (w 0x2843628277028a 0x162415e80250aea 0x1252012c1e10136 0xd4123829904ba)))) (q (q (q (w 0x1ddc15f87f502ea 0x334088807b05fa 0xec1408301022e 0x1624012805b00ae) (w 0x1c0fb800d0136 0xb2400d805903c2 0x7419e8718804b 0x6c04280370bca)) (q (w 0x30c291401d801a 0x1c2aa85750b36 0x1a400684310036 0xdc0794025804a) (w 0x6c006802500ae 0x8a012c5f70592 0xe9425384b10742 0x2e42c482bd080a))) (q (q (w 0x78400d8025001a 0x3405c858901ce 0x35a01ac01b004a 0x33c005403b8242) (w 0x14dc01d833d06da 0x3a411780410eee 0x942aa85910afe 0xd407881e10036)) (q (w 0x274204400b801a 0x32417780d7066e 0x8540d682388077 0xc1c29b81e5019e) (w 0x164401d833d06be 0x13cc17e84da8077 0xf6c077810f0bb2 0xec2c480ed0096))))) (q (q (q (q (w 0xd4005857503c2 0x1c00d800d004a 0x90411d81448017 0x15d201ac36d101a) (w 0x16240f080350096 0x9400380b903ce 0x2a012c01b001a 0x1552005c0250ff6)) (q (w 0x1b8402b82c7003a 0x6c14280370136 0xd0414e401d801a 0xb8c05784a30316) (w 0x155418283a101d2 0x16241d281e10046 0x164400d801d057a 0x17dc00e858901ce))) (q (q (w 0x20342508264803b 0x12c077836d09e6 0x6b42c480f103c2 0xf8c05c81e705c2) (w 0x340fb801d07e6 0xb2400ec00b0036 0x10bc12186b68047 0xf8c0e983af0cbe)) (q (w 0x7401183c7031a 0x6c00681f7000e 0x2e005813f0286 0xa9c00ec0770a45) (w 0x166c2aa80430186 0x2c06285890862 0x8e078801b001a 0x6b40de80990039)))) (q (q (q (w 0x15d42cd84fb005a 0x8c02b811505fa 0x442fb800b000e 0x76005800d0036) (w 0xf6c05040238592 0x3241f185d9028a 0x1c9420d880d03e6 0x3401183c70016)) (q (w 0x2e00e87fb0036 0xf411880790125 0x2aa001c003000a 0x83c0988209016e) (w 0x154c2a3854d03d2 0x400585450aa2 0x15aa000c519000e 0x11402740058016))) (q (q (w 0x402b8005001b 0x8ac03a40018a32 0x23c3fa80310306 0x3aa00dc04d0052) (w 0x514019803f035a 0x8ac2aa8207009a 0x6c02a8075041e 0x146400280290026)) (q (w 0x4c00d401d8002 0x146400e8057000a 0x6f400b40018002 0x5e26782630a46) (w 0x5c24d84650a2d 0x15403a820f046e 0x6400d804904d6 0x162400a82070722))))))) (q (q (q (q (q (w 0x146400280010176 0x3602b800c8003 0x600285190002 0x8418384b304ed) (w 0xc1c0608276802f 0xc7413b401b8042 0x244176843d0882 0x5c22283ed07c2)) (q (w 0xe400980a90456 0x400d807c802f 0x25406e401d800a 0x2cc37f842f02e6) (w 0x8dc1b686d301a6 0xd1400485370043 0x16242aa8013015a 0x9ac0248039003a))) (q (q (w 0x64014801700aa 0x28a011c001000a 0xc1433e8347067e 0x7401085890a5e) (w 0x1c011854d0012 0x9ac02480390026 0x64014801700aa 0x9da00ec001000a)) (q (w 0x1b2c32381b1003e 0x9ac00e82f10a0e 0x6401c8029002e 0x760028001000e) (w 0xc00280270b21 0xe002801d008a 0x23415582c501f9 0xc17880150552)))) (q (q (q (w 0x1400080450102 0x5a001c01d00ae 0x7402b80030052 0x62001c0050002) (w 0x360018005001a 0xa40a281c307c5 0x4006801581c2 0x1b2000c0050006)) (q (w 0x31c2e5806f010e 0x360c880008007 0x25a00bc5f70001 0x4e40db8245008e) (w 0x54c37080db0216 0xadc04580890c72 0xc54068815903da 0xa1404280c70cee))) (q (q (w 0x7600c800d000e 0x126c25584bb001d 0x81413182df0876 0x148c29b81b3044a) (w 0xdf43bb8111021e 0x415e802f060a 0x742c48019074a 0x14078800d03ae)) (q (w 0x3e2ce8591002e 0x12ec1f086f30de1 0x8941a4819509ce 0x162408d85750a6e) (w 0x1c00b82f100a6 0x1674006800f0032 0x206402e81ee801f 0x1014000859101d2))))) (q (q (q (q (w 0x79c00780b90b12 0x5c00680b904f6 0x762aa800f000a 0x7400780110019) (w 0x29c3a9401d802e 0xfc4173812b082a 0x1b4030801b0556 0x1c05c80c70006)) (q (w 0x3c00e80130002 0x98c10786fe8007 0x27c0d984a10506 0xe641e2852309b2) (w 0x20640f782d505ea 0x79c1e384050a6e 0x4078800d04f6 0x5c00280030b12))) (q (q (w 0x340088591001e 0xb24000c017001e 0x3600081868007 0xc00580150ad5) (w 0x6400087fb001f 0x39405f4011801a 0x14e41a682550702 0x1342b285690a4e)) (q (w 0x14408b811103ea 0x3c400880030016 0xa5416c828c8017 0x19fc1ef8419075e) (w 0xac03183cb0466 0x38c15b81450162 0x17c03a8009017a 0x1b0c0018001016a)))) (q (q (w 0x2c002804d0022 0x43fd400b801a 0x42005c00b0027 0xaa005c00b022a) (w 0x5140ef848f044e 0x97c07181db0936 0x1d4004820f017a 0x1c05a805f05fa)) (q (w 0x3c4006804d0d86 0xc0058011000a 0x61a001c0010ff6 0x4c0018001001e) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1.H3 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h59 h62 h80 h117 h125
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u53 := (R u117 Z2700 117)
  have u119 := (R u55 Z2806 55)
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u95 := (R u127 (R u125 Z3256 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u126 := (R u127 (R u125 (R u117 Z3152 117) 125) 127)
  have u121 := (R u127 (R u125 (R u117 Z3161 117) 125) 127)
  have u109 := (R u127 (R u125 (R u117 Z3164 117) 125) 127)
  have u93 := (R u127 (R u125 (R u117 Z3165 117) 125) 127)
  have u17 := (R (R Z4015 u62 62) u126 126)
  have u81 := (R (R Z4016 u62 62) u126 126)
  have u29 := (R (R (R Z4064 u62 62) u93 93) u126 126)
  have u33 := (R (R Z4101 u62 62) u126 126)
  have u97 := (R (R Z4102 u62 62) u126 126)
  have u45 := (R (R (R Z4132 u62 62) u109 109) u126 126)
  have u50 := (R (R Z4151 u62 62) u126 126)
  have u114 := (R (R Z4152 u62 62) u126 126)
  have u57 := (R (R (R Z4166 u62 62) u121 121) u126 126)
  have good : Claims4 f s2394416 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1375,(R u63 (R u55 Z2826 55) 63),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u65 Z443 65),Z1778,Z3525,(R u65 Z443 65)⟩,⟨Z724,Z2063,Z3864,Z724⟩,⟨(R u18 Z1081 18),(R u45 Z2333 45),Z4115,(R u18 Z1081 18)⟩⟩,⟨⟨(R Z164 u2 2),Z1411,(R (R (R u57 Z2935 57) u59 59) u61 61),(R Z164 u2 2)⟩,⟨Z518,(R u98 Z1839 98),Z3619,Z518⟩,⟨(R u80 Z814 80),(R u98 Z2163 98),Z3916,(R u80 Z814 80)⟩,⟨Z1158,(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z1158,Z1158⟩⟩,⟨⟨Z261,Z1440,(R (R Z3122 u123 123) u128 128),Z261⟩,⟨Z554,(R u55 Z1968 55),Z3722,Z554⟩,⟨(R u82 Z907 82),Z2228,Z3957,(R u82 Z907 82)⟩,⟨Z1210,Z2655,Z1210,Z1210⟩⟩,⟨⟨Z335,(R (R (R Z1630 u16 16) u31 31) u64 64),Z3451,Z335⟩,⟨(R u29 Z621 29),Z2031,Z3784,(R u29 Z621 29)⟩,⟨Z970,Z2261,Z4038,Z970⟩,⟨(R u57 (R u29 Z1248 29) 57),(R u125 (R u117 Z2734 117) 125),(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R Z1390 u95 95) u123 123),(R u55 Z2866 55),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u65 Z450 65),Z1791,Z3575,(R u65 Z450 65)⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),Z2094,Z3881,(R (R (R Z749 u16 16) u31 31) u47 47)⟩,⟨(R u82 Z1113 82),(R (R Z2376 u109 109) u126 126),(R (R Z4123 u62 62) u126 126),(R u82 Z1113 82)⟩⟩,⟨⟨(R u1 Z206 1),Z1423,(R (R Z2991 u50 50) u62 62),(R u1 Z206 1)⟩,⟨Z525,(R (R Z1875 u33 33) u53 53),Z3635,Z525⟩,⟨(R u80 Z819 80),(R (R Z2193 u47 47) u59 59),Z3925,(R u80 Z819 80)⟩,⟨(R (R Z1180 u95 95) u119 119),(R u55 Z2601 55),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z300,(R (R (R u29 Z1470 29) u31 31) u61 61),Z3325,Z300⟩,⟨Z558,Z1991,Z3739,Z558⟩,⟨Z926,Z2233,Z3969,Z926⟩,⟨Z1215,Z2679,Z1215,Z1215⟩⟩,⟨⟨Z342,(R u80 Z1649 80),Z3463,Z342⟩,⟨(R u45 (R u29 Z634 29) 45),Z2041,Z3821,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u82 Z998 82),Z2267,Z4048,(R u82 Z998 82)⟩,⟨(R u82 Z1316 82),(R u125 (R u117 Z2744 117) 125),(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1398,(R (R Z2906 u119 119) u128 128),(R u65 Z115 65)⟩,⟨(R Z484 u2 2),(R Z1796 u97 97),Z3591,(R Z484 u2 2)⟩,⟨(R u80 Z805 80),(R u34 Z2125 34),Z3900,(R u80 Z805 80)⟩,⟨Z1126,Z2435,(R (R Z4140 u62 62) u126 126),Z1126⟩⟩,⟨⟨(R u1 Z213 1),Z1427,Z3071,(R u1 Z213 1)⟩,⟨Z536,(R u34 Z1910 34),Z3642,Z536⟩,⟨(R u80 Z823 80),Z2205,Z3934,(R u80 Z823 80)⟩,⟨Z1187,Z2624,Z1187,Z1187⟩⟩,⟨⟨Z310,(R u29 Z1501 29),Z3337,Z310⟩,⟨(R Z588 u16 16),(R (R Z2009 u111 111) u119 119),Z3758,(R Z588 u16 16)⟩,⟨Z951,Z2252,Z3977,Z951⟩,⟨Z1223,Z2690,Z1223,Z1223⟩⟩,⟨⟨Z347,(R u98 Z1735 98),Z3489,Z347⟩,⟨(R (R Z669 u93 93) u109 109),Z2045,Z3840,(R (R Z669 u93 93) u109 109)⟩,⟨(R u82 Z1011 82),Z2275,Z4075,(R u82 Z1011 82)⟩,⟨(R u82 Z1325 82),(R u117 Z2782 117),(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1403,(R Z2911 u128 128),(R u65 Z127 65)⟩,⟨Z497,(R u98 Z1828 98),Z3613,Z497⟩,⟨(R u80 Z809 80),(R u98 Z2151 98),Z3907,(R u80 Z809 80)⟩,⟨(R u55 Z1139 55),(R (R (R Z2460 u16 16) u47 47) u64 64),Z4163,(R u55 Z1139 55)⟩⟩,⟨⟨(R u65 Z237 65),Z1433,(R (R Z3096 u59 59) u64 64),(R u65 Z237 65)⟩,⟨Z547,(R u98 Z1943 98),Z3691,Z547⟩,⟨(R u80 Z829 80),(R (R Z2221 u111 111) u123 123),Z3944,(R u80 Z829 80)⟩,⟨Z1196,(R Z2643 u119 119),Z1196,Z1196⟩⟩,⟨⟨Z330,Z1540,Z3417,Z330⟩,⟨(R u80 Z608 80),Z2019,Z3764,(R u80 Z608 80)⟩,⟨Z963,Z2256,Z4028,Z963⟩,⟨Z1229,(R Z2699 u114 114),Z1229,Z1229⟩⟩,⟨⟨(R u80 Z387 80),Z1746,Z3498,(R u80 Z387 80)⟩,⟨(R Z694 u16 16),Z2053,Z3858,(R Z694 u16 16)⟩,⟨(R u117 Z1053 117),(R (R (R u45 Z2302 45) u47 47) u61 61),Z4108,(R u117 Z1053 117)⟩,⟨(R (R Z1363 u31 31) u59 59),(R u63 (R u55 Z2814 55) 63),(R (R Z1363 u31 31) u59 59),(R (R Z1363 u31 31) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1381,(R u55 (R Z2829 u53 53) 55),(R u65 Z24 65)⟩,⟨(R u65 Z446 65),Z1780,Z3546,(R u65 Z446 65)⟩,⟨Z735,Z2064,Z3866,Z735⟩,⟨(R u82 Z1103 82),(R Z2355 u62 62),Z4118,(R u82 Z1103 82)⟩⟩,⟨⟨(R Z188 u66 66),Z1412,(R (R (R u57 Z2938 57) u59 59) u61 61),(R Z188 u66 66)⟩,⟨Z519,(R u98 Z1841 98),Z3620,Z519⟩,⟨(R u80 Z815 80),Z2166,(R (R Z3917 u62 62) u126 126),(R u80 Z815 80)⟩,⟨Z1161,(R (R (R (R Z2538 u81 81) u97 97) u114 114) u121 121),Z1161,Z1161⟩⟩,⟨⟨Z276,Z1441,Z3317,Z276⟩,⟨Z555,(R u55 Z1974 55),Z3724,Z555⟩,⟨(R u82 Z910 82),Z2229,(R (R Z3960 u62 62) u126 126),(R u82 Z910 82)⟩,⟨Z1212,Z2656,Z1212,Z1212⟩⟩,⟨⟨Z336,(R (R (R Z1631 u16 16) u31 31) u64 64),Z3456,Z336⟩,⟨(R u45 Z622 45),Z2034,Z3794,(R u45 Z622 45)⟩,⟨(R u18 Z971 18),Z2262,Z4039,(R u18 Z971 18)⟩,⟨(R u57 (R u29 Z1254 29) 57),(R u125 (R u117 Z2735 117) 125),(R u57 (R u29 Z1254 29) 57),(R u57 (R u29 Z1254 29) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z1392 u95 95) u123 123),(R u55 Z2869 55),(R u1 Z99 1)⟩,⟨(R u65 Z452 65),Z1792,Z3578,(R u65 Z452 65)⟩,⟨(R u80 Z755 80),(R (R (R Z2115 u97 97) u109 109) u121 121),Z3895,(R u80 Z755 80)⟩,⟨(R u82 Z1114 82),(R (R Z2378 u109 109) u126 126),Z4135,(R u82 Z1114 82)⟩⟩,⟨⟨(R u1 Z207 1),Z1424,Z3007,(R u1 Z207 1)⟩,⟨Z529,(R u117 Z1881 117),Z3637,Z529⟩,⟨(R u80 Z820 80),(R (R Z2195 u47 47) u59 59),Z3928,(R u80 Z820 80)⟩,⟨(R (R Z1181 u95 95) u119 119),(R u55 Z2606 55),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z302,(R (R (R u29 Z1471 29) u31 31) u61 61),Z3327,Z302⟩,⟨Z559,(R (R Z2005 u111 111) u119 119),Z3741,Z559⟩,⟨(R Z940 u17 17),Z2240,Z3970,(R Z940 u17 17)⟩,⟨Z1216,Z2680,Z1216,Z1216⟩⟩,⟨⟨Z344,(R (R Z1654 u95 95) u128 128),Z3465,Z344⟩,⟨Z645,Z2042,Z3823,Z645⟩,⟨(R u82 Z1000 82),Z2268,(R (R Z4049 u62 62) u126 126),(R u82 Z1000 82)⟩,⟨(R u82 Z1319 82),(R u117 Z2745 117),(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1399,(R (R Z2907 u119 119) u128 128),(R u65 Z117 65)⟩,⟨Z488,(R u34 Z1801 34),Z3593,Z488⟩,⟨(R u80 Z806 80),(R u34 Z2128 34),Z3901,(R u80 Z806 80)⟩,⟨Z1129,Z2446,Z4154,Z1129⟩⟩,⟨⟨(R u65 Z231 65),Z1428,Z3087,(R u65 Z231 65)⟩,⟨Z541,(R u98 Z1932 98),Z3651,Z541⟩,⟨(R u80 Z824 80),Z2211,Z3936,(R u80 Z824 80)⟩,⟨Z1190,Z2630,Z1190,Z1190⟩⟩,⟨⟨Z315,(R u29 Z1502 29),Z3339,Z315⟩,⟨(R Z591 u16 16),(R (R Z2010 u111 111) u119 119),Z3760,(R Z591 u16 16)⟩,⟨Z952,Z2253,Z3979,Z952⟩,⟨Z1224,Z2691,Z1224,Z1224⟩⟩,⟨⟨Z348,(R u98 Z1736 98),Z3491,Z348⟩,⟨(R (R Z670 u93 93) u109 109),Z2046,Z3841,(R (R Z670 u93 93) u109 109)⟩,⟨(R u82 Z1012 82),(R (R (R u45 Z2297 45) u47 47) u61 61),Z4077,(R u82 Z1012 82)⟩,⟨(R u82 Z1329 82),(R u117 Z2783 117),(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1404,(R u57 Z2922 57),(R u65 Z128 65)⟩,⟨Z501,(R u98 Z1829 98),Z3614,Z501⟩,⟨(R u80 Z810 80),(R u98 Z2154 98),Z3909,(R u80 Z810 80)⟩,⟨(R u55 Z1142 55),(R u80 Z2479 80),(R (R Z4164 u62 62) u126 126),(R u55 Z1142 55)⟩⟩,⟨⟨(R u65 Z238 65),Z1436,(R (R Z3118 u123 123) u128 128),(R u65 Z238 65)⟩,⟨Z548,Z1955,Z3716,Z548⟩,⟨(R u18 Z890 18),(R (R Z2222 u111 111) u123 123),Z3949,(R u18 Z890 18)⟩,⟨Z1199,(R (R Z2645 u119 119) u123 123),Z1199,Z1199⟩⟩,⟨⟨Z332,(R (R Z1551 u93 93) u126 126),Z3424,Z332⟩,⟨(R u80 Z610 80),Z2020,Z3765,(R u80 Z610 80)⟩,⟨(R Z964 u81 81),Z2257,Z4030,(R Z964 u81 81)⟩,⟨Z1231,(R u125 (R u117 Z2731 117) 125),Z1231,Z1231⟩⟩,⟨⟨(R u80 Z399 80),Z1754,Z3505,(R u80 Z399 80)⟩,⟨(R Z695 u16 16),Z2054,Z3860,(R Z695 u16 16)⟩,⟨(R u117 Z1059 117),Z2329,Z4110,(R u117 Z1059 117)⟩,⟨(R (R Z1364 u31 31) u59 59),(R u63 (R u55 Z2815 55) 63),(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1388 u95 95),Z2859,(R u65 Z25 65)⟩,⟨(R u65 Z447 65),Z1789,Z3572,(R u65 Z447 65)⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R u57 (R u45 Z2076 45) 57),Z3868,(R (R (R Z747 u16 16) u31 31) u47 47)⟩,⟨(R u82 Z1107 82),Z2368,Z4120,(R u82 Z1107 82)⟩⟩,⟨⟨(R Z190 u66 66),Z1413,(R u57 Z2968 57),(R Z190 u66 66)⟩,⟨Z522,Z1850,Z3632,Z522⟩,⟨(R u80 Z816 80),Z2170,Z3919,(R u80 Z816 80)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2594,(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z277,Z1446,Z3318,Z277⟩,⟨Z556,Z1985,Z3733,Z556⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2230,Z3964,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1213,(R Z2670 u50 50),Z1213,Z1213⟩⟩,⟨⟨Z340,(R u80 Z1644 80),Z3460,Z340⟩,⟨(R u45 (R u29 Z628 29) 45),Z2039,Z3818,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u18 Z983 18),Z2265,Z4041,(R u18 Z983 18)⟩,⟨Z1264,(R u117 Z2736 117),Z1264,Z1264⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z1393 u95 95) u123 123),Z2901,(R u1 Z102 1)⟩,⟨Z459,(R Z1794 u97 97),Z3579,Z459⟩,⟨(R (R Z776 u95 95) u111 111),(R (R (R Z2116 u97 97) u109 109) u121 121),Z3896,(R (R Z776 u95 95) u111 111)⟩,⟨(R u82 Z1115 82),(R (R Z2379 u109 109) u126 126),Z4137,(R u82 Z1115 82)⟩⟩,⟨⟨(R u1 Z211 1),Z1425,(R (R (R Z3013 u114 114) u121 121) u126 126),(R u1 Z211 1)⟩,⟨Z530,(R u117 Z1894 117),Z3639,Z530⟩,⟨(R u80 Z821 80),(R (R Z2196 u47 47) u59 59),Z3929,(R u80 Z821 80)⟩,⟨Z1182,(R Z2618 u59 59),Z1182,Z1182⟩⟩,⟨⟨Z308,(R (R (R u29 Z1473 29) u31 31) u61 61),Z3328,Z308⟩,⟨Z560,(R Z2006 u111 111),Z3745,Z560⟩,⟨Z948,Z2242,Z3972,Z948⟩,⟨Z1217,Z2681,Z1217,Z1217⟩⟩,⟨⟨Z345,(R u34 Z1719 34),Z3467,Z345⟩,⟨(R (R Z667 u93 93) u109 109),Z2043,Z3833,(R (R Z667 u93 93) u109 109)⟩,⟨(R u82 Z1007 82),Z2269,Z4067,(R u82 Z1007 82)⟩,⟨(R u82 Z1322 82),(R u125 (R u117 Z2746 117) 125),(R u82 Z1322 82),(R u82 Z1322 82)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1400,(R (R Z2909 u119 119) u128 128),(R u65 Z125 65)⟩,⟨Z489,(R u98 Z1826 98),Z3595,Z489⟩,⟨(R u80 Z807 80),(R u98 Z2145 98),Z3903,(R u80 Z807 80)⟩,⟨Z1135,(R (R (R Z2458 u16 16) u47 47) u64 64),Z4156,Z1135⟩⟩,⟨⟨(R u65 Z232 65),Z1429,(R (R Z3092 u59 59) u64 64),(R u65 Z232 65)⟩,⟨Z542,(R u98 Z1937 98),Z3661,Z542⟩,⟨(R u80 Z825 80),(R (R Z2217 u111 111) u123 123),Z3938,(R u80 Z825 80)⟩,⟨Z1191,(R (R Z2641 u119 119) u123 123),Z1191,Z1191⟩⟩,⟨⟨Z320,(R u29 Z1503 29),Z3352,Z320⟩,⟨(R u80 Z597 80),Z2011,Z3762,(R u80 Z597 80)⟩,⟨Z960,Z2254,(R (R Z3980 u62 62) u126 126),Z960⟩,⟨Z1226,(R Z2696 u114 114),Z1226,Z1226⟩⟩,⟨⟨Z353,(R u98 Z1739 98),Z3495,Z353⟩,⟨Z671,Z2047,Z3849,Z671⟩,⟨Z1023,(R (R (R u45 Z2299 45) u47 47) u61 61),(R (R Z4078 u62 62) u126 126),Z1023⟩,⟨(R u82 Z1332 82),Z2795,(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1406,(R u57 Z2932 57),(R u65 Z129 65)⟩,⟨(R Z509 u66 66),(R u98 Z1836 98),Z3616,(R Z509 u66 66)⟩,⟨(R u80 Z811 80),(R u98 Z2157 98),Z3912,(R u80 Z811 80)⟩,⟨(R u55 Z1148 55),(R (R Z2482 u111 111) u128 128),(R (R Z4167 u62 62) u126 126),(R u55 Z1148 55)⟩⟩,⟨⟨(R u65 Z239 65),Z1438,(R (R Z3119 u123 123) u128 128),(R u65 Z239 65)⟩,⟨Z550,Z1958,Z3718,Z550⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2223,Z3950,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1202,(R (R Z2646 u119 119) u123 123),Z1202,Z1202⟩⟩,⟨⟨Z333,Z1606,Z3434,Z333⟩,⟨Z615,Z2026,Z3767,Z615⟩,⟨(R Z966 u81 81),Z2258,(R (R Z4033 u62 62) u126 126),(R Z966 u81 81)⟩,⟨Z1234,(R u117 Z2732 117),Z1234,Z1234⟩⟩,⟨⟨Z406,(R Z1769 u33 33),Z3521,Z406⟩,⟨(R u80 Z701 80),Z2056,Z3861,(R u80 Z701 80)⟩,⟨(R u117 Z1065 117),(R u45 Z2330 45),Z4112,(R u117 Z1065 117)⟩,⟨(R (R Z1366 u31 31) u59 59),(R u63 (R u55 Z2823 55) 63),(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z1389 u95 95) u123 123),(R u55 Z2865 55),(R u65 Z28 65)⟩,⟨(R u65 Z449 65),Z1790,Z3574,(R u65 Z449 65)⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),(R u57 Z2080 57),Z3875,(R (R (R Z748 u16 16) u31 31) u47 47)⟩,⟨(R u82 Z1109 82),Z2370,Z4122,(R u82 Z1109 82)⟩⟩,⟨⟨Z194,Z1421,(R u57 Z2969 57),Z194⟩,⟨Z524,Z1852,Z3633,Z524⟩,⟨(R u80 Z817 80),(R (R Z2191 u47 47) u59 59),Z3923,(R u80 Z817 80)⟩,⟨(R (R Z1179 u95 95) u119 119),(R u55 Z2595 55),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R Z296 u66 66),(R (R (R u29 Z1469 29) u31 31) u61 61),Z3319,(R Z296 u66 66)⟩,⟨Z557,Z1988,Z3735,Z557⟩,⟨Z917,Z2232,Z3966,Z917⟩,⟨Z1214,Z2678,Z1214,Z1214⟩⟩,⟨⟨Z341,(R u80 Z1646 80),Z3462,Z341⟩,⟨(R u45 Z633 45),Z2040,Z3820,(R u45 Z633 45)⟩,⟨(R u82 Z997 82),Z2266,Z4046,(R u82 Z997 82)⟩,⟨(R (R (R Z1286 u81 81) u93 93) u121 121),(R u125 (R u117 Z2743 117) 125),(R (R (R Z1286 u81 81) u93 93) u121 121),(R (R (R Z1286 u81 81) u93 93) u121 121)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1394,Z2904,(R u1 Z103 1)⟩,⟨(R Z483 u2 2),(R Z1795 u97 97),Z3589,(R Z483 u2 2)⟩,⟨(R u80 Z804 80),Z2117,Z3897,(R u80 Z804 80)⟩,⟨(R u82 Z1120 82),(R (R Z2380 u109 109) u126 126),Z4139,(R u82 Z1120 82)⟩⟩,⟨⟨(R u1 Z212 1),Z1426,(R (R (R Z3016 u114 114) u121 121) u126 126),(R u1 Z212 1)⟩,⟨Z531,(R (R Z1900 u97 97) u109 109),Z3641,Z531⟩,⟨(R u80 Z822 80),Z2200,Z3931,(R u80 Z822 80)⟩,⟨Z1184,Z2623,Z1184,Z1184⟩⟩,⟨⟨Z309,Z1500,Z3333,Z309⟩,⟨Z565,(R (R Z2008 u111 111) u119 119),Z3756,Z565⟩,⟨Z950,Z2250,Z3975,Z950⟩,⟨Z1218,Z2682,Z1218,Z1218⟩⟩,⟨⟨Z346,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3488,Z346⟩,⟨(R (R Z668 u93 93) u109 109),Z2044,Z3835,(R (R Z668 u93 93) u109 109)⟩,⟨(R u82 Z1009 82),Z2271,Z4070,(R u82 Z1009 82)⟩,⟨(R u82 Z1323 82),(R (R u117 Z2749 117) u119 119),(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1401,(R (R Z2910 u119 119) u128 128),(R u65 Z126 65)⟩,⟨Z491,(R u98 Z1827 98),Z3596,Z491⟩,⟨(R u80 Z808 80),(R u98 Z2148 98),Z3906,(R u80 Z808 80)⟩,⟨(R u55 Z1136 55),(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R Z4157 u62 62) u126 126),(R u55 Z1136 55)⟩⟩,⟨⟨(R u65 Z233 65),Z1430,(R (R Z3094 u59 59) u64 64),(R u65 Z233 65)⟩,⟨Z546,(R u98 Z1942 98),Z3670,Z546⟩,⟨(R u80 Z828 80),(R (R Z2219 u111 111) u123 123),(R (R Z3939 u62 62) u126 126),(R u80 Z828 80)⟩,⟨Z1192,(R (R Z2642 u119 119) u123 123),Z1192,Z1192⟩⟩,⟨⟨Z329,Z1538,Z3412,Z329⟩,⟨(R u80 Z598 80),Z2016,Z3763,(R u80 Z598 80)⟩,⟨Z961,Z2255,Z4019,Z961⟩,⟨Z1228,(R Z2697 u114 114),Z1228,Z1228⟩⟩,⟨⟨(R u80 Z384 80),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3496,(R u80 Z384 80)⟩,⟨(R Z692 u16 16),Z2051,Z3854,(R Z692 u16 16)⟩,⟨(R (R Z1046 u17 17) u53 53),(R (R (R u45 Z2300 45) u47 47) u61 61),Z4105,(R (R Z1046 u17 17) u53 53)⟩,⟨Z1341,(R u63 (R u55 Z2811 55) 63),Z1341,Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1407,(R (R (R u57 Z2934 57) u59 59) u61 61),(R u65 Z130 65)⟩,⟨Z512,(R u98 Z1837 98),Z3618,Z512⟩,⟨(R u80 Z813 80),(R u98 Z2160 98),Z3914,(R u80 Z813 80)⟩,⟨Z1156,Z2488,Z1156,Z1156⟩⟩,⟨⟨Z249,Z1439,(R (R Z3120 u123 123) u128 128),Z249⟩,⟨Z551,(R u55 Z1961 55),Z3719,Z551⟩,⟨(R u82 Z906 82),Z2227,Z3952,(R u82 Z906 82)⟩,⟨Z1205,Z2647,Z1205,Z1205⟩⟩,⟨⟨Z334,(R (R (R Z1629 u16 16) u31 31) u64 64),Z3439,Z334⟩,⟨Z618,Z2029,Z3773,Z618⟩,⟨(R Z967 u81 81),Z2259,Z4035,(R Z967 u81 81)⟩,⟨Z1235,(R u117 Z2733 117),Z1235,Z1235⟩⟩,⟨⟨(R u1 Z417 1),Z1777,Z3524,(R u1 Z417 1)⟩,⟨Z722,Z2059,Z3863,Z722⟩,⟨(R u18 Z1077 18),(R u45 Z2331 45),(R (R Z4113 u62 62) u126 126),(R u18 Z1077 18)⟩,⟨(R (R Z1367 u31 31) u59 59),(R u63 (R u55 Z2824 55) 63),(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
