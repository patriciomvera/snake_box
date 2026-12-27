import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H4_R1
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
private def s2536394 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 35737416605713) (lf 136903761928345) (lf 3514795)) (node (lf 7600842271574581174406) (lf 1548349) (lf 6913024071) (lf 128653464518686)) (node (lf 50031738740763) (lf 14564270279) (lf 16175177961) (lf 138553901154406)) (node (lf 106113677861009) (lf 63228026216531) (lf 3326211) (lf 106113677861009))) (node (node (lf 84122371432583) (lf 7084346957107568115856) (lf 68725987057755) (lf 3449251)) (node (lf 10403111059) (lf 106115557138589) (lf 136904835915977) (lf 1884262)) (node (lf 103914654638235) (lf 129207314800843) (lf 2007157) (lf 103914654638235)) (node (lf 3825606697) (lf 1089990970954113170) (lf 3195173) (lf 3825606697))) (node (node (lf 13624270987) (lf 12685058227) (lf 139103053766861) (lf 113259361976336)) (node (lf 118207768879251) (lf 1581121) (lf 1062978719843958954) (lf 113262583201856)) (node (lf 87421577519247) (lf 1679501) (lf 2039929) (lf 87421577519247)) (node (lf 129205167038635) (lf 12617969311018801217558) (lf 3408193) (lf 129205167038635))) (node (node (lf 43432789811215) (lf 136902151184553) (lf 1843297) (lf 1277980)) (node (lf 119307280507017) (lf 56630687948871) (lf 1135037413930401964) (lf 131955757547606)) (node (lf 53328528777233) (lf 13893181585) (lf 1711436585126035516) (lf 53328528777233)) (node (lf 12685025453) (lf 66526426882073) (lf 3424599) (lf 12685025453)))) (node (node (node (lf 9799024774) (lf 91882494582086001678942224) (lf 1558296054712647706) (lf 3178861)) (node (lf 9731956877) (lf 68723839311931) (lf 127558852821190) (lf 1425454)) (node (lf 120407060603027) (lf 1646729) (lf 1990771) (lf 136355548954736)) (node (lf 7084274890716363292816) (lf 133605092925651) (lf 3383707) (lf 7084274890716363292816))) (node (node (lf 2885787659) (lf 1466419) (lf 68725718605853) (lf 3391869)) (node (lf 14161240211) (lf 139101174472861) (lf 1080992019110232232) (lf 2031736)) (node (lf 121508719730837) (lf 1053962173398221003) (lf 136905641320661) (lf 121508719730837)) (node (lf 12416524455) (lf 14832804051) (lf 3244331) (lf 12416524455))) (node (node (lf 7453250302387237781643) (lf 16443187381) (lf 123709890928797) (lf 136349106503696)) (node (lf 118208171532435) (lf 12953559217) (lf 1941613) (lf 128655746220096)) (node (lf 18144022470681) (lf 5302214671) (lf 1693419987324829752) (lf 18144022470681)) (node (lf 837765199746654346) (lf 119311441748119) (lf 3547567) (lf 837765199746654346))) (node (node (lf 81605370723237347941498886) (lf 1116998273120764072) (lf 193520556769312) (lf 119857237147676)) (node (lf 7969714099905612644488) (lf 127008023060679) (lf 925775) (lf 128657491050586)) (node (lf 53330676293657) (lf 16175079629) (lf 139104127525053) (lf 53330676293657)) (node (lf 15906349229) (lf 136903762043093) (lf 3359067) (lf 15906349229)))) (node (node (node (lf 10134560903) (lf 132504104607919) (lf 121510733439131) (lf 3482023)) (node (lf 11879456905) (lf 68723839311901) (lf 1908841) (lf 128654538260526)) (node (lf 120407194820747) (lf 1663051) (lf 1666395090623021106) (lf 120407194820747)) (node (lf 1482921) (lf 133604958691475) (lf 3211543) (lf 1482921))) (node (node (lf 5033385995) (lf 133603213615283) (lf 105180088500219139439820828) (lf 3539325)) (node (lf 117108525703317) (lf 9298023808194401697964) (lf 7315742795) (lf 117660227125306)) (node (lf 8117414157133615939724) (lf 6241755211) (lf 134706483601589) (lf 8117414157133615939724)) (node (lf 15637815465) (lf 16443449557) (lf 3277107) (lf 15637815465))) (node (node (lf 95118293082253) (lf 66524816023605) (lf 139103053717661) (lf 102264782405656)) (node (lf 963853893275631750) (lf 869298094524989600) (lf 132507057873101) (lf 119860592590926)) (node (lf 18144022437905) (lf 13893197967) (lf 136905574121656) (lf 18144022437905)) (node (lf 3020251149) (lf 118761685926038) (lf 3342661) (lf 3020251149))) (node (node (lf 87420906365063) (lf 1414163272302936090) (lf 123709823844512) (lf 136349911810076)) (node (lf 7969822190145161560200) (lf 127008023044231) (lf 876591) (lf 126458870415456)) (node (lf 123705863954589) (lf 15101141137) (lf 139104060407996) (lf 123705863954589)) (node (lf 3288719375) (lf 123709622509721) (lf 3539291) (lf 3288719375)))) (node (node (node (lf 13355835527) (lf 106114751733905) (lf 120960977551514) (lf 3277173)) (node (lf 1812127763) (lf 139100906021045) (lf 13282160193960348811304) (lf 1687630)) (node (lf 6862900449933387776138) (lf 129206509478091) (lf 134156727894226) (lf 6862900449933387776138)) (node (lf 127005338427527) (lf 133605361344659) (lf 3440927) (lf 127005338427527))) (node (node (lf 11476770955) (lf 3825639475) (lf 139103322218715) (lf 86871082516496)) (node (lf 47830836371475) (lf 1532079) (lf 130307900137643) (lf 128655343566906)) (node (lf 1288047087694594070) (lf 14832738507) (lf 1135043461982863540) (lf 1288047087694594070)) (node (lf 1400875) (lf 16443416725) (lf 3506491) (lf 1400875))) (node (node (lf 1171471) (lf 106115288703129) (lf 9298167940976811344028) (lf 126454038577176)) (node (lf 101715094462613) (lf 1745097) (lf 130307900154029) (lf 131955220676686)) (node (lf 53328528793617) (lf 16174932173) (lf 2072701) (lf 53328528793617)) (node (lf 7315234829) (lf 53332287348821) (lf 3457359) (lf 7315234829))) (node (node (lf 113811198697611) (lf 103916399648923) (lf 15705358563) (lf 113260301500446)) (node (lf 50031738724379) (lf 1646665) (lf 1974385) (lf 138553498501216)) (node (lf 106113677893785) (lf 1008919579920498832) (lf 3227907) (lf 106113677893785)) (node (lf 792729753094504590) (lf 123709622493337) (lf 3375457) (lf 792729753094504590))))) (node (node (node (node (lf 1138823) (lf 62126769446957) (lf 9150593986187843240136) (lf 3539297)) (node (lf 1187857) (lf 35738222026805) (lf 128108608643271) (lf 131951999451166)) (node (lf 87421711769747) (lf 15638012103) (lf 16175177905) (lf 131957099724906)) (node (lf 123705863905425) (lf 63228026183699) (lf 3350935) (lf 123705863905425))) (node (node (lf 92919001391241) (lf 8855301943827497320616) (lf 53332555816989) (lf 3187075)) (node (lf 12013723795) (lf 139101174472885) (lf 136904835915945) (lf 1917034)) (node (lf 86322065875085) (lf 120410416439435) (lf 68727597867123) (lf 86322065875085)) (node (lf 3825541129) (lf 1744981) (lf 3227941) (lf 3825541129))) (node (node (lf 11476885643) (lf 12148170901) (lf 121510733389981) (lf 119856431841296)) (node (lf 87421443301511) (lf 1441187618913452064) (lf 129758144315562) (lf 119859653066816)) (node (lf 10671579287) (lf 15906611405) (lf 1693419988130267224) (lf 10671579287)) (node (lf 129205167055019) (lf 1540279456911474710) (lf 3440961) (lf 129205167055019))) (node (node (lf 43432789794827) (lf 136902151184537) (lf 193520556802136) (lf 102265050841116)) (node (lf 101715094446217) (lf 12027736546106405347334) (lf 1135039063399170220) (lf 136353804124246)) (node (lf 53330676293661) (lf 16175079631) (lf 139104664527069) (lf 53330676293661)) (node (lf 11879686285) (lf 66526963769417) (lf 3473751) (lf 11879686285)))) (node (node (node (lf 1543577607) (lf 97318524526737) (lf 1558296054712582170) (lf 3244397)) (node (lf 9731956873) (lf 68723570860061) (lf 127558852821158) (lf 113261375242286)) (node (lf 102814874558603) (lf 15638143177) (lf 64329148424243) (lf 138554572243056)) (node (lf 8265006124671624773776) (lf 118211795902611) (lf 3244303) (lf 8265006124671624773776))) (node (node (lf 2885804043) (lf 63225878454323) (lf 68725987057749) (lf 3416479)) (node (lf 14161436819) (lf 139100905971869) (lf 1117020816129196200) (lf 2064508)) (node (lf 6936696433977169445004) (lf 981897982156300426) (lf 136905641320629) (lf 6936696433977169445004)) (node (lf 15637749927) (lf 16443416787) (lf 3326251) (lf 15637749927))) (node (node (lf 1155085) (lf 16443220149) (lf 139103322218701) (lf 138548129792016)) (node (lf 118208171532423) (lf 12953559201) (lf 68727060930667) (lf 131954281152576)) (node (lf 18144022470673) (lf 5302181903) (lf 136905641238745) (lf 18144022470673)) (node (lf 1053944579064430763) (lf 119311441649815) (lf 3227973) (lf 1053944579064430763))) (node (node (lf 87420906365067) (lf 1531963) (lf 1585320401323098144) (lf 123155772080156)) (node (lf 7969822190145161576596) (lf 127008023109831) (lf 925743) (lf 131956025983066)) (node (lf 53330676293649) (lf 15101173905) (lf 139104597410012) (lf 53330676293649)) (node (lf 15906218125) (lf 119311441764505) (lf 3391835) (lf 15906218125)))) (node (node (node (lf 13355786375) (lf 132503030849681) (lf 120410684874907) (lf 3359091)) (node (lf 11879587985) (lf 68723570810909) (lf 66528037642343) (lf 131953073193006)) (node (lf 120409073901723) (lf 58829979639883) (lf 134706483716307) (lf 120409073901723)) (node (lf 1482925) (lf 133605361377491) (lf 3391773) (lf 1482925))) (node (node (lf 5033517067) (lf 133602810945683) (lf 105181121531399715324264476) (lf 3383707)) (node (lf 954862087519248530) (lf 1581243) (lf 7315742763) (lf 119859250413626)) (node (lf 8117414155484147122316) (lf 7315497035) (lf 139104933028053) (lf 8117414155484147122316)) (node (lf 12416524425) (lf 14564368533) (lf 3211577) (lf 12416524425))) (node (node (lf 112710479126669) (lf 66524816023593) (lf 139103053652125) (lf 105563317338136)) (node (lf 963857191877664902) (lf 630857) (lf 132507057873069) (lf 123159127523406)) (node (lf 35736342749209) (lf 13893165199) (lf 136905573990584) (lf 35736342749209)) (node (lf 7315234859) (lf 118761685827734) (lf 3342663) (lf 7315234859))) (node (node (lf 113809185431687) (lf 1414162721943142426) (lf 1859683) (lf 138548935098396)) (node (lf 1269787) (lf 963883583378350214) (lf 843855) (lf 128657893703776)) (node (lf 88521357598865) (lf 16174882961) (lf 3162371) (lf 88521357598865)) (node (lf 3154468879) (lf 136903762043081) (lf 3244381) (lf 3154468879)))) (node (node (node (lf 11208417415) (lf 132504104607913) (lf 120410617757850) (lf 3252619)) (node (lf 5570224147) (lf 103916399599773) (lf 136905372803303) (lf 1753174)) (node (lf 8043618172539877081226) (lf 129207314784459) (lf 134156727894194) (lf 8043618172539877081226)) (node (lf 95668787273862) (lf 981902380739747986) (lf 3490079) (lf 95668787273862))) (node (node (lf 13624254603) (lf 7852171315) (lf 123709890977949) (lf 1179664)) (node (lf 47830836371463) (lf 1532063) (lf 129207851638955) (lf 131953878499386)) (node (lf 1288047087694594062) (lf 15906480331) (lf 1117027414004367540) (lf 1288047087694594062)) (node (lf 58827831894059) (lf 9003002018649834406036) (lf 3522875) (lf 58827831894059))) (node (node (lf 17043571204107) (lf 136902151184565) (lf 9298167940976811278492) (lf 131951596797976)) (node (lf 119307280507029) (lf 1745101) (lf 139104396091597) (lf 136353267253326)) (node (lf 53330676293663) (lf 13893214353) (lf 1711436585663037532) (lf 53330676293663)) (node (lf 11879686315) (lf 53332287348809) (lf 3277139) (lf 11879686315))) (node (node (lf 113810124955783) (lf 12550824107) (lf 16242229475) (lf 119857371365406)) (node (lf 32437673615379) (lf 7047028807) (lf 7584194665) (lf 128658296356966)) (node (lf 123705863938201) (lf 1080977173958426768) (lf 3260675) (lf 123705863938201)) (node (lf 1450033) (lf 136903762026649) (lf 3408225) (lf 1450033))))) (node (node (node (node (lf 1204359) (lf 35737416572945) (lf 1794139) (lf 3309923)) (node (lf 10035244966473436872716) (lf 35738222026797) (lf 128108608643239) (lf 136350046027806)) (node (lf 87421711769739) (lf 1777865) (lf 16175145137) (lf 136355146301546)) (node (lf 123708011454617) (lf 12470404365078758055954) (lf 3514795) (lf 123708011454617))) (node (node (lf 110511187435657) (lf 8855234388183685070992) (lf 68725718605901) (lf 3219847)) (node (lf 14161207443) (lf 106115557073053) (lf 136905372803273) (lf 1966192)) (node (lf 103914386186381) (lf 129206509461643) (lf 13724936103172250435636) (lf 103914386186381)) (node (lf 7046897705) (lf 6241853525) (lf 3309861) (lf 7046897705))) (node (node (lf 13624369291) (lf 16443154611) (lf 139103053766813) (lf 123154966773776)) (node (lf 118208171548823) (lf 1441187618913386528) (lf 1062978719843958954) (lf 123158187999296)) (node (lf 720663361889681550) (lf 1695823) (lf 1693419988130267192) (lf 720663361889681550)) (node (lf 129204361715851) (lf 1540279456911376406) (lf 3506497) (lf 129204361715851))) (node (node (lf 43432789794823) (lf 136901614182553) (lf 1585320401323098144) (lf 105563585773596)) (node (lf 119309428007061) (lf 118211393167559) (lf 925803) (lf 123159932829786)) (node (lf 35736342700049) (lf 15101190289) (lf 139104664527037) (lf 35736342700049)) (node (lf 15906250925) (lf 66526963769369) (lf 3490135) (lf 15906250925)))) (node (node (node (lf 1543626759) (lf 132503030849709) (lf 1558295504352788506) (lf 3309933)) (node (lf 97316510998665) (lf 68723839311925) (lf 127558852591782) (lf 123156980039726)) (node (lf 120407060603019) (lf 14564270217) (lf 1666395641519816786) (lf 138555109113976)) (node (lf 160532187676712) (lf 133605361361107) (lf 3490065) (lf 160532187676712))) (node (node (lf 5033287691) (lf 63225878437907) (lf 68725987057741) (lf 3441021)) (node (lf 86321931657363) (lf 139100905906333) (lf 1117024664621220008) (lf 105565599039546)) (node (lf 8117288054694580748428) (lf 1053955576194228362) (lf 139104664576213) (lf 8117288054694580748428)) (node (lf 12416589993) (lf 14295916693) (lf 3211569) (lf 12416589993))) (node (node (lf 42333143965709) (lf 9002857885867424759956) (lf 123709890863261) (lf 86871619387416)) (node (lf 711652314142883974) (lf 12953526449) (lf 13429734148749316948012) (lf 136352327729216)) (node (lf 35736342749213) (lf 1504245711217672206) (lf 136905641238713) (lf 35736342749213)) (node (lf 1053944578930204810) (lf 118211661586583) (lf 3260741) (lf 1053944578930204810))) (node (node (lf 96216999387275) (lf 1414163272303001642) (lf 15101305049) (lf 126454307012636)) (node (lf 7969822186296669536392) (lf 118211393151111) (lf 876647) (lf 136354072559706)) (node (lf 88521357631641) (lf 16174915729) (lf 139104597409980) (lf 88521357631641)) (node (lf 1433647) (lf 123709622509769) (lf 3440987) (lf 1433647)))) (node (node (node (lf 10134610055) (lf 106114751766673) (lf 120960977617098) (lf 3391859)) (node (lf 6493974569610265067656) (lf 68723570745373) (lf 66527500755017) (lf 1523770)) (node (lf 120409073868947) (lf 12175328513094859710474) (lf 134706483585203) (lf 120409073868947)) (node (lf 12081004712) (lf 120410953375891) (lf 3359007) (lf 12081004712))) (node (node (lf 9597722763) (lf 133603213598867) (lf 123709890978005) (lf 83572547584016)) (node (lf 1237015) (lf 1581231) (lf 7181262891) (lf 123157785346106)) (node (lf 8117414157133615890572) (lf 7315628109) (lf 139104933028021) (lf 8117414157133615890572)) (node (lf 15637881001) (lf 16443482325) (lf 3359035) (lf 15637881001))) (node (node (lf 918828891648401546) (lf 66524816023577) (lf 9298167940976811344076) (lf 117657945423896)) (node (lf 963857191810515078) (lf 178126521466952) (lf 139104127639757) (lf 126457662455886)) (node (lf 53328528793625) (lf 113813011087502) (lf 136904768684216) (lf 53328528793625)) (node (lf 7315267629) (lf 118211594469526) (lf 3260747) (lf 7315267629))) (node (node (lf 113811198713999) (lf 12685107379) (lf 194620672491619) (lf 1294366)) (node (lf 32437673631771) (lf 1035941177416278150) (lf 843823) (lf 131956428636256)) (node (lf 106113677910161) (lf 16175079569) (lf 3187075) (lf 106113677910161)) (node (lf 11879702699) (lf 119311441666201) (lf 3277149) (lf 11879702699)))) (node (node (node (lf 13355901063) (lf 132503030800529) (lf 1810525) (lf 3375481)) (node (lf 3422773267) (lf 139100906021037) (lf 132506789404873) (lf 1785946)) (node (lf 1286173) (lf 120410282221707) (lf 134156727763122) (lf 1286173)) (node (lf 126455112851590) (lf 1089988771796639890) (lf 3522847) (lf 126455112851590))) (node (node (lf 10403045515) (lf 7852204085) (lf 139103053766869) (lf 102264245534736)) (node (lf 10256777027746147745798) (lf 1433759) (lf 129758144512202) (lf 136351925076026)) (node (lf 1288047087694561294) (lf 1810637) (lf 1135041812513849524) (lf 1288047087694561294)) (node (lf 10994736874783114616842) (lf 1761367) (lf 3350935) (lf 10994736874783114616842))) (node (node (lf 17043571204103) (lf 136901614280857) (lf 9298154428528259072156) (lf 136349643374616)) (node (lf 101715631349911) (lf 14228750536) (lf 139104396091565) (lf 123159664394326)) (node (lf 35736342732825) (lf 15101190345) (lf 1711436585663037500) (lf 35736342732825)) (node (lf 12684992683) (lf 66526963769431) (lf 3359063) (lf 12684992683))) (node (node (lf 113811198697607) (lf 12550824091) (lf 16242262243) (lf 123155906297886)) (node (lf 32437673615371) (lf 7047159881) (lf 7584194609) (lf 131956831289446)) (node (lf 123705863938193) (lf 1080987069563076752) (lf 3285391) (lf 123705863938193)) (node (lf 35737416622125) (lf 136904298930377) (lf 3440993) (lf 35737416622125))))) (node (node (node (node (lf 1204363) (lf 62126769446929) (lf 1558296054712647754) (lf 3309929)) (node (lf 10035244966473436872712) (lf 35738222026781) (lf 127008828350631) (lf 138549069316126)) (node (lf 102814874558611) (lf 1908937) (lf 132506990739632) (lf 138554169589866)) (node (lf 123708011454609) (lf 120410953392339) (lf 3547567) (lf 123708011454609))) (node (node (lf 900812294115631238) (lf 8855301943827363070096) (lf 51133398229021) (lf 3375485)) (node (lf 12013756563) (lf 139101174472877) (lf 136905372803241) (lf 1982578)) (node (lf 103914386137229) (lf 129207314768011) (lf 139104933028083) (lf 103914386137229)) (node (lf 11879653543) (lf 14564368595) (lf 3326245) (lf 11879653543))) (node (node (lf 13624500363) (lf 12685090997) (lf 139103322218709) (lf 126453501706256)) (node (lf 118207768879239) (lf 1441187618644951072) (lf 129207784521898) (lf 126456722931776)) (node (lf 1318945) (lf 5302214727) (lf 1693419988130136120) (lf 1318945)) (node (lf 129205167022219) (lf 119311441748167) (lf 3522881) (lf 129205167022219))) (node (node (lf 43433863667727) (lf 864792845361676440) (lf 193520556802080) (lf 113260167282716)) (node (lf 6789122479188201341064) (lf 127007486189767) (lf 925799) (lf 126458467762266)) (node (lf 53328528744465) (lf 16174932113) (lf 139104664395965) (lf 53328528744465)) (node (lf 12684992653) (lf 123709622509781) (lf 3539287) (lf 12684992653)))) (node (node (node (lf 4764917767) (lf 132503030849705) (lf 121510733439179) (lf 3285391)) (node (lf 11879456909) (lf 68723839311917) (lf 127008761233574) (lf 126455514972206)) (node (lf 120409073885339) (lf 15638012041) (lf 1666395641519816754) (lf 120409073885339)) (node (lf 1417385) (lf 120410819158163) (lf 3522833) (lf 1417385))) (node (node (lf 2885902347) (lf 1378164161628233746) (lf 68725987057693) (lf 3506557)) (node (lf 99516339658901) (lf 7084401006900703232156) (lf 1925227) (lf 113262180548666)) (node (lf 8117414157133615939732) (lf 1053962173263995018) (lf 139104664576181) (lf 8117414157133615939732)) (node (lf 11879653513) (lf 14832836821) (lf 3162419) (lf 11879653513))) (node (node (lf 86321394720907) (lf 1515577) (lf 139103322218653) (lf 1245208)) (node (lf 963857191877664914) (lf 12953460897) (lf 139104396091627) (lf 138551351017536)) (node (lf 53328528793629) (lf 13893198023) (lf 136905574121688) (lf 53328528793629)) (node (lf 3288703019) (lf 118761685926086) (lf 3293509) (lf 3288703019))) (node (node (lf 113809185431691) (lf 1414163272303001626) (lf 15101304993) (lf 128653330300956)) (node (lf 7969822190145161576584) (lf 127007486173319) (lf 876623) (lf 138553095848026)) (node (lf 88521357631633) (lf 16175079625) (lf 139104597278908) (lf 88521357631633)) (node (lf 3288719403) (lf 136904298930391) (lf 3490139) (lf 3288719403)))) (node (node (node (lf 11208351879) (lf 132504104607917) (lf 120960977617050) (lf 3506547)) (node (lf 1204243) (lf 103916399665309) (lf 66527500754985) (lf 1572928)) (node (lf 120409073868939) (lf 120410416455883) (lf 133605898215603) (lf 120409073868939)) (node (lf 127005338443943) (lf 133605092909203) (lf 3408159) (lf 127005338443943))) (node (node (lf 10403029131) (lf 102266662445202) (lf 123709890977997) (lf 85771570872336)) (node (lf 47830836387863) (lf 1581215) (lf 130307900334283) (lf 126456320278586)) (node (lf 1302559) (lf 1679563) (lf 139104664330421) (lf 1302559)) (node (lf 15637749897) (lf 14832803989) (lf 3391803) (lf 15637749897))) (node (node (lf 918828892453732493) (lf 11511056563710483300376) (lf 8265136760400524181660) (lf 123155503644696)) (node (lf 84122774184073) (lf 1679561) (lf 139104127639725) (lf 128656685744206)) (node (lf 35736342749201) (lf 15101190349) (lf 1121530463204868280) (lf 35736342749201)) (node (lf 7315365933) (lf 1777753) (lf 3342667) (lf 7315365933))) (node (node (lf 113810124955787) (lf 103916399648939) (lf 133606435250403) (lf 105563719991326)) (node (lf 50029859676187) (lf 1035945575462789254) (lf 647215) (lf 136354475212896)) (node (lf 88521223381137) (lf 1080987069697327304) (lf 3195139) (lf 88521223381137)) (node (lf 11745452199) (lf 136904298930389) (lf 3318163) (lf 11745452199)))) (node (node (node (lf 13356032135) (lf 132504104607889) (lf 53332555817037) (lf 3424633)) (node (lf 5570453523) (lf 139100906021021) (lf 132506789404841) (lf 1835104)) (node (lf 85837127663781805736280076) (lf 129206375243915) (lf 133605831098546) (lf 85837127663781805736280076)) (node (lf 126455515504774) (lf 1089990970819895442) (lf 3178789) (lf 126455515504774))) (node (node (lf 11476787339) (lf 12416622771) (lf 121510733455517) (lf 105562780467216)) (node (lf 87421443301523) (lf 105565599940766) (lf 129758144512170) (lf 138550948364346)) (node (lf 10805829783) (lf 1941709) (lf 1135043461982617780) (lf 10805829783)) (node (lf 129204361732267) (lf 1540279456911474758) (lf 3375425) (lf 129204361732267))) (node (node (lf 25840603766799) (lf 106115288604825) (lf 9298167940976408625308) (lf 86871887822876)) (node (lf 101715094462601) (lf 1630279) (lf 1080994218401956012) (lf 126458199326806)) (node (lf 35736342732817) (lf 16174932169) (lf 1711436585662906428) (lf 35736342732817)) (node (lf 15906218155) (lf 53332287348761) (lf 3408215) (lf 15906218155))) (node (node (lf 7600842271574581174410) (lf 846779546229620890) (lf 1892455) (lf 126454441230366)) (node (lf 50029859659787) (lf 1646791) (lf 7584161841) (lf 136354877866086)) (node (lf 123708011454621) (lf 1728595) (lf 3293443) (lf 123708011454621)) (node (lf 35737416622097) (lf 123709622395033) (lf 3490145) (lf 35737416622097))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1c3e27384e90da9 0xd52388c30505b9 0x31c004471385fe 0x1bf4275868e8e2b) (w 0x139c27a86928d1f 0x18cc2ca468f8d1e 0x196238bc5bf0b2b 0xf9432d465987ca)) (q (w 0x4e232dc7090dea 0x1af40ad87198202 0x171a38dc6ed0d0a 0x196437845c78b0e) (w 0x16142e246598dfe 0x187a38ec59b058e 0x1c862e1871f8c42 0xb72391c4770911))) (q (q (w 0x18842fe43f587ea 0x11a230fc61f0e4b 0x54004472782b6 0x1cae2ca85f88e53) (w 0x17e42dac6330b69 0x1cbe00b819a8e5b 0x12b2398c3210829 0xcdc38847338356)) (q (w 0xd6c1b082dc8e6b 0x16762c3859c8e6f 0x1bf22c6c6010b19 0x4ea39cc4e509da) (w 0x1cf60ad873b8202 0x191239fc73506a9 0x223a0c15b02ae 0x188c2d74743846a)))) (q (q (q (w 0x16be0c6822f0b3e 0x1d1617f830507a5 0x16fa3a3c23f046d 0xaa409847498b6a) (w 0x1d361d387348e97 0xb542f9861b0b95 0x133c25e44318862 0xb1438b813c8b97)) (q (w 0x15f42e682d48be7 0x173612c81948afb 0x1d3e314862b0bf5 0x3c23a8c4a50a9d) (w 0x18042ff4753849e 0x119c3aac5c50bff 0x176630885d88eaf 0x119a151c2a30329))) (q (q (w 0x18ac2e046118e56 0x43400447598c52 0x42c004475b8212 0x18cc2f44107820e) (w 0x16e23afc5f90ebb 0x18ac2db47618b0a 0x1d863b085ee8b6f 0x189a3b1c4670d3d)) (q (w 0x1d5c16247658eba 0x40c08280088ecf 0xb542c185d08207 0xd7416e45838b4e) (w 0x1da622584470b4f 0xb722d3c4370b4d 0xffc1fc835786ae 0x112c22382dc8ed7))))) (q (q (q (q (w 0x173612f85cc8edb 0xf3a1fac3eb07e9 0x1dc004476f8726 0x1dae3b584708ee3) (w 0x9ba390c7210a8d 0x18842f047738452 0xf143bac5990c43 0x177631985dc8eef)) (q (w 0x110416e47798c3a 0x1a6c1ee86a88ef7 0x17742fc477d8d3e 0x18a631586288eff) (w 0x6522c2c5850b35 0x149c2a9459b8356 0x16862d0818c8f03 0x130a3c1c7550589))) (q (q (w 0x11dc25f41c38386 0x1e1e1b7876c8f0b 0x177c3c4c62b0bd5 0x149c2a7478b8812) (w 0x65c24f848c8f1b 0x1e463bb813c8f1f 0x19e23c9c3230829 0x19ca3cac67f09e6)) (q (w 0x4f23cbc289050e 0x1364260471d8e3a 0x12aa26cc319037e 0x1c0a255c507060e) (w 0x19b23ccc4ed09ce 0x1e6e35b867f01ea 0x1a4e38184f10d25 0x1a4c27584e50d21)))) (q (q (q (w 0x1a3427886f28d23 0x7740f484c28d1b 0x1e7619f84e28d27 0x1e7e16c82db06f9) (w 0xb1a3d0c01d0011 0xcdc19747a383fe 0x184e31986128f4b 0xcfc27046338b7e)) (q (w 0x64c13444e18a0e 0x1d6416147a7831e 0x1dc603d87708f53 0x42cf86230ae5) (w 0x18ac30a4623831a 0x2ce1d980b28c2b 0x23d5c30d004d 0xbda2b9c5750ae6))) (q (q (w 0xf94235457585fe 0x15d62ba835488d7 0x9c23d6c3a908bd 0xd7c16e47498e92) (w 0x1ec605080088f5f 0x189a2c3c5870b75 0xc841aa45bb8b6a 0x141c18383788f67)) (q (w 0xfc02084c68f6b 0x1ee626784be8f6f 0x1dea3ddc4cf0ad5 0x1ef620a877b887a) (w 0x1efe2b8824b0ad5 0x15c42b5824b0a75 0x1f0e12082368f83 0x137a3e2c3ab0739)))))) (q (q (q (q (q (w 0x2fc00447c78a06 0xed42b847c98186 0x169e21a85a68f97 0x14cc2b747cd88e2) (w 0x1f4626585608f9f 0xd523e9c3930835 0x10dc16e47d585d6 0x1f6614586648faf)) (q (w 0xf443edc3af05b9 0x1f7e19e87dd8e8a 0xb72113c193044d 0xfb416e47e18762) (w 0x78415743ed87ce 0x1f9617683d48fc7 0xb723f3c2ff05b9 0xc0416e43fd87fa))) (q (q (w 0x1fae1d482dc8fd3 0x153c2aa82490a79 0x1f5e21a87d68fdb 0x12a23f7c13f08e1) (w 0x12a62a78553036a 0x15ac2b781e909bd 0xd5e1ae835689bf 0x16262c486270ac1)) (q (w 0x1fc62b3824b0a7d 0xb723f9c36f05b9 0xcf423847f5860e 0x1fe61b882dc8fef) (w 0x15aa2c1c5830319 0xe9c20a47fb8762 0x1e0e3c184648ffb 0x116622c82db08b5)))) (q (q (q (w 0x146222dc39307a1 0xe3420b87ff876a 0x153c0da85529003 0xf5418083d0836b) (w 0x1a2402f863a9007 0x201e3ba83c2900b 0x105a404c72b08c9 0x4e2405c41b0672)) (q (w 0x121c23d480d816e 0x20463158596901f 0x204e18382ff0919 0x15aa40ac4770a31) (w 0x114196481783d2 0xb0a196c417082a 0x5f41bd47218e42 0x206616d82d908e2))) (q (q (w 0x17a240dc3750c75 0x1a6a2c4c4070b12 0x1dfc23445e98702 0x4f240fc3c5103b) (w 0xa243554821900a 0x17ae40885ea9047 0xffe1ff83f905b9 0x1fca1fec3f707f9)) (q (w 0x3dc205481186d2 0xcfc26048258626 0x1306182873505ba 0x4ec413c72b08d1) (w 0x4e2415c0611053 0xf7c3bb482d81ea 0xf52417c80d016e 0x1d7c232483185d6))))) (q (q (q (q (w 0x185a41ac4091067 0x20de2f7850d0c02 0x175a0d9c1b3004d 0x418a85810b7a) (w 0xc6426a84bc9073 0x123c0d5819a9077 0x8a428e483d8912 0x17843928464907f)) (q (w 0xf0c3ba813c8bc3 0x1dd641381388e4b 0x7223bbc7770271 0x174416a482783be) (w 0x2106280854e8ba3 0x7222f2c6010bc9 0x22421c237000e 0x741e84845864a))) (q (q (w 0x541aa4847879e 0x212e13e82369093 0xbd642382f5079d 0x2136233872b0275) (w 0x119a427c3ef0951 0x18841e148518ebe 0x6a42aa48538bfa 0x65242ac4a30916)) (q (w 0x7c179485784ba 0x216e24488598916 0x123a42ec2ef091d 0x8da399c4890e66) (w 0x126c2a7427784ee 0x2186293856a90bf 0x102a431c5210abd 0x173c16a48658202)))) (q (q (q (w 0x147c122853e85ab 0x187c2a145cf8a32 0x21a61fd855290cf 0x106a2f7c6010bdd) (w 0x10f42b54601822e 0x1cb6396826e887b 0x21ae0ad810108ca 0x12fc25e80470655)) (q (w 0x14b4223856a90db 0x21c6051800890df 0xf42439c2eb079d 0x16ec2af487590e2) (w 0x21de030813a8b77 0x1fc243cc1491019 0x112440c47f1876a 0x15fe2bf80009033))) (q (q (w 0x22c0c5810001 0x15e400045778aee 0x62bd80008af3 0x6322bdc59f0319) (w 0x16940c6459f8b46 0x164e3158592831b 0x15da2c7c5c90b1d 0x18942d045778c4a)) (q (w 0x15e630d85788b43 0x17522cfc61b0b3d 0x183c00045a38c1e 0x15fe2fb857e8003) (w 0x16aa16ac5f705a9 0x16f42c045a58b7a 0x16ae19f87c68b03 0x20ba2dec1591055))))))) (q (q (q (q (q (q (w 0xa1c16145c982aa 0x125424b85828bab 0x85c10d8194892b 0x160e1d487fe892f) (w 0x17de28d83ab0a3d 0x15ba307c4dd0329 0x2e42c0461b8f86 0x217a312c13d0176)) (q (w 0x2941cd462b8a52 0x1ffe055839a8f8f 0x2032415c37f0a39 0xfdc315482f81ee) (w 0x21f63b2840890f7 0x96e12d82610329 0xa2c07c887d0abd 0x21f60ef84e284c3))) (q (q (w 0x220625e887f898e 0xf8405b81510e49 0x2216267886c9107 0x183626682d50c19) (w 0x1062240c4810a19 0x54440648878642 0x9862148260901b 0x784150c2a10329)) (q (w 0x91c0ca48898432 0x223629984de9117 0xf42440c3211101 0xe1c1e8488f86fe) (w 0x3dc21484089123 0x225612585709127 0x1e0a41bc837080d 0x17ec231489782c6)))) (q (q (q (w 0x1dfc1df48998f12 0x2264203834708c6 0x12660d28498868f 0xf421a3c381068d) (w 0x114c16e4899818a 0x22762b8889b88a2 0xe7a3fdc3af0ff5 0x227e1e983cf014a)) (q (w 0x1222305c60b0999 0x228e17488a1893a 0x1222452c01b0335 0x11dc45148a785d2) (w 0x22a618385069147 0x12f2455c4770b9d 0xe2428c48ad88ee 0x14bc28d48af8a5a))) (q (q (w 0x150c24c85469163 0x22ce05280088933 0xe1245ac2ab0329 0x27e287850d013e) (w 0xc6e268831b0979 0x11921c2c2e9079d 0x1192287c55f0e9e 0x65245bc2c30eaa)) (q (w 0x91411b48b9848a 0x123c181848a9177 0x214e4298464917b 0x21b244bc287112d) (w 0x22fe23b88ad0672 0xf3a460c2f107a5 0x184409c48c385fe 0x231618288c28c23))))) (q (q (q (q (w 0x231e43685130ad9 0x232620c80a90739 0xf12465c01f0335 0xba444f43c5816e) (w 0x2d444748cd85b2 0x54459488f8812 0x110c21f82dc919f 0x131c1a1887c887f)) (q (w 0x14842a84443897a 0x18a4161855f049e 0x119c30185fb0b8e 0x167c2d481bc90fb) (w 0x234606588c08b53 0x158243ec49b10f9 0x234e233874f8e9e 0x122246ac42f0516))) (q (q (w 0x2154465c48b1196 0x236626884bc91af 0xfce1f983e905b9 0x229a46dc4a10911) (w 0xc0442d48a78942 0xfec16e48dd8912 0xed43f643fb8802 0x1c42200c49b10be)) (q (w 0x1fb246fc3af067a 0xbd23f6c2d9094a 0x232420a48e18fd6 0x238e13185549193) (w 0xb0a472c49b11ad 0x42420b48e78512 0x23ae14482c491d3 0x8e4032822d0c45)))) (q (q (q (w 0x161c161813b04de 0x207a116c5c70b3a 0x4e2311c155016e 0x92c29e488f911e) (w 0x134c42a81948497 0x23be156857091db 0x6b42aa48f189ae 0x23ce26784a70a0e)) (q (w 0x1e0a47ac4830979 0xa142bd48f78512 0x1ea63d4855e91f3 0x218247dc3990a3d) (w 0xa2443e48fd8ef6 0x8fc053884a90fb 0xd0c19d84149097 0xa8615282a091ff))) (q (q (w 0x8da152c33d05b9 0x14404a49018322 0x241626e856c9207 0x1dec16e84db10c1) (w 0x1ffc28d4907871a 0x11dc45347ff8a32 0x242623b88d6914f 0x1cc2485c2eb0911)) (q (w 0xc5c464490d874e 0x174c16982e2921f 0xc404c85811072 0xefc2038409001e) (w 0x16842d640318786 0x14cc25442098412 0x1bc1aa42d385b2 0x24461d582dc8b5b)))))) (q (q (q (q (q (w 0x1ce039806f0011 0x1434288823b0a49 0x144629982dc8477 0x1cc2292c4d70ad9) (w 0xb72489c3b50756 0xb6c487488d911a 0x24564898840921f 0x8ea48bc43f0831)) (q (w 0x3c171423b8c32 0x156a007c3c3077e 0xb8e291854309f6 0x13ee16e84d50f81) (w 0x227a018c3810061 0x24322adc2d905ca 0x1c7c1714619875e 0x118c2fd85fd0c52))) (q (q (w 0x152427f82c685c7 0x236618c88d889ff 0x1192486c5230abd 0xa9c15149198c3e) (w 0x246e16c84568547 0x65211cc2390b5d 0x14a428c491d8a56 0xe6408a841a923f)) (q (w 0x1ebe1ac87ae9243 0x2422491c39707a1 0x28c3a349098936 0xc143fd82dc924b) (w 0xce43f54927899e 0x17743ae80309253 0xd52018c4650bf2 0x126c465492b85de)))) (q (q (q (w 0x23a61cc88e8925b 0x12241e981ab1149 0x219e4338468925f 0x1f02498c2490329) (w 0x1552499c2db09b6 0x236a49ac4a304ca 0xcfc16e48db85ce 0x24e61c083c2926f)) (q (w 0x2249dc381077d 0x148c390493d8646 0x2dc1c087248e43 0x24fe3b082708e4b) (w 0xb961c982e5079d 0x15b24a0c5350aa5 0x152c16e82a30686 0x250e1d7830b094e))) (q (q (w 0x15c42b784db0a21 0x144625284a70546 0x96a4a2c0610e49 0x46420b494789ba) (w 0x14464a185109293 0x85610c82150329 0x22ca399c4770e65 0x146435349438036)) (q (w 0x25361c986a69297 0x108c355829f0cc1 0x13bc34c494f8842 0x13dc34c49518d46) (w 0x23de21088f692a7 0x1aa24aac51d0d4d 0x314327495784aa 0x10843ab88ea92b3))))) (q (q (q (q (w 0x1df41f2895892b7 0x131a4acc4610d52 0xa44355495d88ee 0x25861d3873e92bf) (w 0x25524b1c50b0b5d 0x22da4b2c5210a46 0x65245bc3e504aa 0x160214bc29b052e)) (q (w 0xb0a2c0c0fb01fa 0x157a4b3c251051a 0x8f614682c3047a 0xa36144874911d5) (w 0x25a6226844905b9 0x198244bc423112d 0x108c41a495f92be 0x25b6279869892d7))) (q (q (w 0x19d434a815711d5 0x14624b7c2bd0572 0xb744b8c3b1074e 0xc24b9c4770636) (w 0xaf433a49758842 0x106407985bd12ef 0x25e627b868907ae 0x1a744bb81010b79)) (q (w 0x18ec46f83d712f2 0x1a941b4869f06da 0xcdc0e1869509d2 0x25e627b8689067e) (w 0x1a6c39183470d4d 0x1a841eb83e90936 0xb7427486a509e6 0x24324bdc30512f2)))) (q (q (q (w 0x1a5c34a86a70512 0x1aa415a82b9102a 0x118c2fd862912f6 0x13cc35083d70842) (w 0x1aac1d384f70d12 0xec427486a50f76 0x237c182897905ba 0x1a9c0ab894492f7)) (q (w 0xaf440a86970cea 0x1a2427986a1056a 0x1a6c327863b09ee 0x25161f683ff06ea) (w 0x1a7c34d8421068d 0xd1e1eb83ff07ea 0x68403181cf0459 0x23ac161813b04e2))) (q (q (w 0x180c2e3859d0b0e 0x1a540ad87270512 0xaf415c86970cea 0x1a2420b80f3056a) (w 0xe9c1eb869f09ee 0x13cc35089730d4e 0x13a435287bb0d56 0xc144bc82dd0762)) (q (w 0xad434b422d91be 0x1c7c4bec54704aa 0xaf433a880d0b32 0x193c31d80f30a46) (w 0xdd420b86a90d36 0x8b41fb83ed07fe 0x25cc3dd86a70d56 0x13cc35088df07ae)))))))) (q (q (q (q (q (q (q (w 0x13dc34484e90d4a 0x25e416e83a70762 0xf5c4a2422d860a 0xe9c1d884e90d4a) (w 0x1a7a406c30505ba 0x8b434e880d12f6 0x7fc4ad422d92f2 0x1a5434b86ab02d6)) (q (w 0xaec15b87bb0d12 0xec430c869d057a 0xd6434f863b05ba 0x237c182836306ce) (w 0x1a22406c22d0d32 0x1a942758945857a 0x25d4355480d901a 0x2d441887bb0d36))) (q (q (w 0x11a4301859d027a 0x12bc1b3863b02b2 0x1a224adc47f0d32 0x11dc4b8497380ea) (w 0x1cec02c873e92f3 0x180c0e1859d0d2a 0x13ac0ac84690d12 0xcfc1ad86a50c76)) (q (w 0xf5c16e873506b2 0x19d41168699060a 0x13ac344497b901a 0x24352807d12ff) (w 0xb7401e80a906b2 0xc8439884190e7e 0x1a6446f83050c32 0x25ec34f4981845a)))) (q (q (q (w 0x1a74116869906ae 0x201c38c497b9302 0x260e34a88078702 0x1a244bc82b90d4e) (w 0x13ac0a880b70d42 0x18ec34d864f09ce 0xd941f383f90d4a 0x17a24c2c3d706c6)) (q (w 0x1d7405a840d1062 0xc4408085f90eea 0xd5434a815b0e4e 0x1d415c86a70d2e) (w 0x1a843448979056a 0x1a941be84e709d6 0xe9c16d830507ae 0x1a744bd89850d3e))) (q (q (w 0x1a6440686751302 0x26c4b145e9845a 0x81441a886b0abe 0x40414487190402) (w 0x1a5c34a88eb047a 0x10840ac82b50572 0x25e44ad86a692c7 0x1a2440284f50d42)) (q (w 0x171c2ce862912c6 0x56423486030bf6 0xd9c3dd863b0d56 0xe9c4c2869f0bd2) (w 0x260434e897b0762 0x8b434c880d0cea 0x11f2116c8df07ae 0xa04244826f107e))))) (q (q (q (q (w 0x4043fd856f0a02 0xae44b186950d56 0x1a84278868911be 0xb741d383b109da) (w 0x16742e3830506b2 0x17ec31486030b0e 0xd9c31d815908d2 0x1a941b1869f07ae)) (q (w 0x1a8c277869909ca 0x148c2a145e9845a 0x1224248849b0d52 0x139435286a708fa) (w 0x203635184ed0d42 0x20fe03c807d0011 0x13c434485e912ed 0x25122f4c22d0d46))) (q (q (w 0x8b44adc6a309e2 0x6e4139869492f7 0x123428281f90572 0x29c11480090332) (w 0x105c28e835101e6 0x14043fd4273882a 0x11f440684890d56 0x161c278868904e6)) (q (w 0x11a42fe871f0c06 0x18ec4bd867502b2 0xd8c34f83d706ce 0xec41d385e90d3a) (w 0x13bc34c835905ba 0x1a9427686a1060a 0x237c11686a309ca 0x203603c835484e7)))) (q (q (q (w 0x17a434e82730646 0x13c427786890d32 0x1e4a116c22d0d46 0xc141ac82dd074e) (w 0x11dc260427391be 0x71430c8731073a 0x139435086a305d6 0x237c13986a509ce)) (q (w 0xe6a139c007045a 0xcfc26145e9874e 0x17e4393497b85ba 0x1a5c2ee869f1303) (w 0xad449d8675130a 0xf5c23b86a7057a 0x8b4175869b05be 0x1a8c0e2897b098e))) (q (q (w 0x1a9427384e50d42 0x25ee139869d060a 0x1a9c355861b0a39 0x1674314893b12c6) (w 0x17ec2fe86210b8e 0x19d434b87270c06 0x1a6c15e82b50572 0x8b416f83d705d6)) (q (w 0x1a7c46f869d000e 0xec41b3863b06c6 0xc141ac82dd074e 0x19d44b186aa8c37) (w 0x167431482bd0f76 0x11a430185fb0b8e 0xfd4351864f02ce 0x186c35082f709da)))))) (q (q (q (q (q (w 0x1a7c31d82dd0762 0x25ec1b1836706b2 0x8b418283d711be 0x9ce139869d0006) (w 0x15ba30dc9710d4d 0xd3c13949638482 0xadc34b4273845a 0x5640b5897b8cea)) (q (w 0x17742fc8469130b 0x25e44c3c6a71276 0x1a8411682df07ae 0x18ec16e86190d3a) (w 0xd8c1b383590d3e 0x1a8435282eb0d36 0x13c427a84eb0d46 0x8b418282730d12))) (q (q (w 0x2626210846284e7 0x1a8427383590d49 0x24ec1c0878a9317 0x263621486608f17) (w 0x24ec4c7c77f0e4d 0xad434e86750d2e 0x22b435388c9057a 0x237c1ab833f0d3e)) (q (w 0xd6435284eb0d12 0xc644c582eb0d36 0x8b416f83d705b6 0x193c291897c8633) (w 0x1a7c1fe83ff0d52 0x177430e85f91312 0xf5c30c869d1276 0x1fec355822d05be)))) (q (q (q (w 0x1876182831905ba 0x25f61b189890d3d 0x187434484eb0d4a 0x1a7449d85dd0bf2) (w 0x8b416f83d70c32 0xc6416e87fb0d56 0x262e353861d860a 0x24ec2ee85f912f9)) (q (w 0xb7430c869d0d36 0x1a9c1eb83050632 0x20e24bec22d05be 0x25c21280bb005a) (w 0x1e2c20681390276 0xbbc07981470012 0x7a43508133026a 0x1a9427184e703d6))) (q (q (w 0x1564449866112fa 0xebc2578273068a 0x179c2ce83810766 0x1a7449d85df0f12) (w 0xc1418c82dd0c32 0x8b416f86a707ae 0x10ca212c69b1316 0x2ec2fa871902b6)) (q (w 0xcc18a88390b46 0x1e2c20682710662 0xaa434a86970202 0x16741c0811d053e) (w 0x177c3c485e70b0e 0xce14086ab1276 0x1a7c1ff88790c9d 0x198407b878b0846))))) (q (q (q (q (w 0xbbc00480970066 0x15bc35284e70d42 0x167421286ab124e 0xf5c34d893b0bce) (w 0x9cc1a2822d05be 0xec41d783a3095e 0xc6416e86190d3a 0x22da019c6a7060a)) (q (w 0x1a5c34a84210512 0x249c15a82b90d56 0x13d40aa86a50d12 0x1a7c32786a909ce) (w 0xfb41fa83f30d42 0x1a74116803305d6 0xc1418c82dd0c32 0x1a8427a89448067))) (q (q (w 0x25da1d1c22d05d6 0xff435444258066 0x157421085230d3e 0xa2430e84c90ac2) (w 0xaec15b86950d2e 0x13ac35289270d56 0x177c31484250d12 0x19d41d1869b1276)) (q (w 0xb7c1eb86a70066 0xb7430c869d045a 0x193a019c3050632 0xfb41ff869b078a) (w 0xe8e11682df07ae 0xe8c34f842110d5 0x40413785b90bca 0x1a5c34a82290512)))) (q (q (q (w 0xad415c851d0cea 0xe9c1d883d7057a 0x1aac1e2c30505ba 0x13d43528689124e) (w 0xcc4bc86a109ce 0xc6416e86190d3a 0x14244074033860a 0x1096103863a8633)) (q (w 0x1a8c27283630d49 0x168e1a7822c8867 0x179e20c80a90829 0x1a8417780090b46) (w 0x8b401986a309da 0x1aaa2d1c8df04e6 0x8cc35345f58ae2 0x1a241ac83c48467))) (q (q (w 0x177449d86a709e2 0xd8c34f89890bf2 0xbac34d84e50d4a 0xb7c2d1869d07ae) (w 0x1a8c27686a1045a 0x7e21e2c6ab0066 0x25c415c8487039a 0xec42b5850309ba)) (q (w 0x187615b8674890f 0x18ec1e28487130d 0xd8c1b382dd0d3e 0xc141eb835306b2) (w 0x13c4344827305be 0xbac34d84e50d4a 0xcc35184ed0d42 0x237c2d1869d045a))))))) (q (q (q (q (q (q (w 0x9ce05b87908067 0x17d21e2c3f71021 0x171c16288eb0502 0x1a540b584690c06) (w 0x8440e1863b0d2e 0x237c19b836d03f6 0x1a241eb84d10a0e 0x126c1e2869f09ee)) (q (w 0x13a435284f30d42 0xcc34c84ef0d46 0x1a7c31189768387 0xfec1f9864f0d36) (w 0xb7c1eb83c50386 0x1a2427486a5045a 0x70e019869909ee 0x11a430185c712dd))) (q (q (w 0x84c34b863b02d6 0x25221e2c1fb0422 0x4c07381770572 0x1a740018005003a) (w 0x193c1fa834705e6 0x148c2a3824f04aa 0x8b41eb89790d4e 0x13cc35084ef0d46)) (q (w 0xecc1d781c30d52 0x1a2418282dd074e 0x187c019869909ee 0x1eec35583d70e4e) (w 0x1a9416e83af0762 0x1a6427786a309d2 0xcc230830506f2 0x65c2454013826e)))) (q (q (q (w 0x19d40098696868f 0x13dc34482bd056a 0x1c82009c0330d32 0x22b427d43b38512) (w 0x141a1e2c3c50d56 0x237c19b83c511ea 0x4c16d84d1045a 0x1a9427b86890386)) (q (w 0x1a8c27986a109d2 0xc14019869909de 0x7d4283401387ae 0x7d625e84c30906) (w 0x178c03085d90699 0xcdc1ba83a30c76 0x8b416f82bd0cea 0x4c34f84f70d12))) (q (q (w 0xcc34c84e90d4a 0x13dc34481f50622 0x13cc35084e90d4a 0xcc34c84ef0d46) (w 0x9541d941f5845a 0x19d434b869502a6 0x1a9c15e82b50572 0xffc35589790c9e)) (q (w 0x7d426884cf05ba 0x70c35480130d3e 0x1a8c35086a50d12 0x13bc27984e909ee) (w 0xf5c18280330d32 0xce1d387c68027 0x11940e1c75f080d 0x8b61b583fe83eb))))) (q (q (q (q (w 0xd360f081e50ae1 0xe8e456847710fd 0x23741e2c30b05b9 0x23ea243c47712f2) (w 0x15227dc0090e86 0x168e096812f03ce 0xb722ecc0f70275 0xf400445e385ce)) (q (w 0x5860b0865e8beb 0x7e2311c77b082d 0xabc0c781e1033a 0xf3c4a183d28e4f) (w 0x63c10684aa8ebf 0x17d600a85f48f17 0x1e4616e83af082d 0xa923e3c7490589))) (q (q (w 0x203e20d84190752 0x21ae28f88bb0a31 0x147a3a6c74d07a5 0x91428f48798726) (w 0x147a43fc3930a32 0x21fe1c9887f046e 0xb123c8c80b0f21 0x3aa45bc28702be)) (q (w 0xe9c1e948dd815a 0x20f247ac2ed0fca 0x209c25e48fb85d2 0x200c3c84827898e) (w 0xbac247479187a2 0xd5417f880e9007 0x25be17482dc9293 0x115a4bec2eb1079)))) (q (q (q (w 0x261e2b7856d0686 0x20c24c5c33d06f9 0x1d3617587d50e9a 0x123a125c5670495) (w 0xf4a00bc0170032 0xe9c16e401985d2 0x264e1d4839c9323 0x265616e838d0c45)) (q (w 0x235c0d483b10aa1 0xd5a4cbc48b1196 0x266e23889998892 0x9ec25f84d70329) (w 0x154c0da8747047e 0x103c1f987fe933b 0x9ec13a84c70ade 0x267e29385190a36))) (q (q (w 0xf163a383c50aa1 0x1464055899d133e 0x13124cec5270a36 0x15b419c824104ee) (w 0x15b213bc4d50ad6 0x8fc0ca84d7053a 0x13162a981b50e8e 0x9dc26289711339)) (q (w 0x149c28d85190156 0xf1413d84c084ef 0x25c428d85190156 0x12fc19d84c6878b) (w 0xcfc19b84bc8983 0x1d0433a43c5878a 0x3d433344c58d2e 0x12fa333c6af0cf2)))))) (q (q (q (q (q (w 0x13ac352467989a6 0xae44cec6890e83 0x1d1c0e08679133f 0x6d42a9823f032a) (w 0x146c28c80ab078a 0x10441d4839e878b 0x246648c85469343 0x6a60d4823f04d1)) (q (w 0x122a11fc477091d 0xea41cd426988ee 0x14ee3e5853a9347 0x12fa3e5c4dd0f15) (w 0x14e24d2c1bf09ae 0x133c28345398a76 0x11341a081348a77 0x26a621086aa934f))) (q (q (w 0x26ae23887f708b9 0x39a2f0c5e11271 0x1a9a059c0ef0166 0x148441549ad8a3e) (w 0xb5c16c845c9057 0x26c611a86a6935f 0x6523fcc36b0ff1 0x1dec22b49b383be)) (q (w 0xed444d833d0eda 0x26de26984c2936b 0x10624dcc1bf0cf1 0xde24ddc327021a) (w 0x6b4283437985b6 0x122617f8488937b 0x225626788950f75 0x26d62b689b50ae1)))) (q (q (q (w 0x4624dfc49b0a0d 0xa642b649c1808a 0x133c2b642998a6a 0x270e189840a8adb) (w 0x177a4e2c37305b9 0x108433d45df8c52 0xc2c1808722938f 0xc2e251848a8603)) (q (w 0x193a13bc47704ed 0x12b24e4c6a907c2 0xf8432b49cb860e 0xf7c37b43e187ba) (w 0x19521f0c3e10cba 0xf8437186dd07ca 0xf3c18182f487cb 0x146405188ba8607))) (q (q (w 0x17dc4b8838907a2 0x197625384e08cab 0x1a9a2d2c5a50bad 0x14144ce45d78f0a) (w 0xb340098555056a 0x1b8e09886608dbb 0x1a74330843f025d 0x4ec39d80f301ea)) (q (w 0x3d420e86e28def 0x4ec233804b01e6 0x16342c285ff010a 0xad424b899c8097) (w 0x125e1f38356810b 0x3ac0488011004d 0x11741db809181e2 0x8922c6c33d135e))))) (q (q (q (q (w 0x1a6a371c8110ff2 0x16142f7888f105e 0x9bc32785b90292 0xa2c34e858d01ea) (w 0x1aac21a86610452 0xedc2238449049a 0xad446f86e3076a 0xacc34a82c9059a)) (q (w 0x19d404281930322 0x8a620e82cf056e 0x201410fc21f0e81 0x180c2ce86f70b0b) (w 0x1636344815508d6 0xedc2c680910c9d 0x24646f841d05b2 0x1a6a2c6c0af01e1))) (q (q (w 0x1bde05a80b70e8a 0x4f41b080670d31 0x180c2ce86f71042 0x1634327815508d6) (w 0x24416e845f0612 0xad434482c9059a 0x64435482b30d2a 0xb3c15b8675010a)) (q (w 0x1b74114869f083a 0x1982048c33d11be 0x3d434e8361888a 0x3bc327446b8202) (w 0x3be18480b50dee 0x53c327858d0cc1 0xc24077861102aa 0x26d4281874081df)))) (q (q (q (w 0x237c048846b01de 0xad434482c9059a 0x19d404282b30d2a 0x1a7c20e82cf056e) (w 0x14dc16e40918452 0x1e7419f856f01df 0xfe437142298326 0x54434f864f08e2)) (q (w 0x64c0c882b502b2 0xb3c15b8675010a 0x1c8c35342cd8122 0x11ae27b86888613) (w 0x1df44ba4537856a 0x1cc4439869d0d36 0x1a9c291850d06fe 0x1a84465847308ee))) (q (q (w 0x13c435184f50026 0x15c402586ab0c2e 0xd8c28285030d3e 0x7ec31d8225059a) (w 0x1a5415a86890592 0x64436e86a90566 0xadc33a80850326 0x14dc34c8091059e)) (q (w 0x21639986a68097 0xad4344821f0095 0xadc34486750b0a 0xcfc3f0404b856a) (w 0xc1446f89b50ade 0xa1c0b187668123 0x91c0a1812a843f 0x896057858d01d2))))))))) (q (q (q (q (q (q (q (q (w 0xca164c1e50b55 0xed412540338792 0xb3605489a08497 0x10f2167c2b50d11) (w 0x63c32e443d8a5a 0x5b60b682248a6f 0x1fe03f80030101 0x206067800501a5)) (q (w 0x1a2067c1750302 0x146a034c5790b16 0x462069c5f70a7e 0x21620bac003000a) (w 0x2522112c72308ee 0x77c0e6453f8642 0x15d22bcc4b9008e 0x22f42564585808e))) (q (q (w 0x16cc12b458b8916 0x1d9448642578b42 0x12f402381c88b43 0xa2c48641c9897e) (w 0x137429c89048b57 0x185e22683ec8b67 0x1aa229ec3ab0a79 0x272434d465d8a46)) (q (w 0x1b8e00b80088dbb 0x146237bc07d1255 0xe4c42347338726 0x1d9619284c68e8b) (w 0x154a300c3270c01 0x20ac2af476790c6 0x265c3f447858812 0x15ba3f0c49b11ae)))) (q (q (q (w 0x159428347e9902e 0x2442aa45518aa2 0xb7426d89b48acb 0x14442a948058a66) (w 0x14462b284a5100a 0x159627a84f10df5 0x1442402c0f50cd1 0x40440242a38546)) (q (w 0x86c2538550900b 0x251c10dc5110546 0x14463b684708547 0x211a12dc25b0435) (w 0x153448245518fd6 0xa9c10b821b0a0e 0x15210bc2a304b6 0xde09a812f006e))) (q (q (w 0x86e07c81010cbd 0x1a6a12dc0f70cc5 0x19d4151c64f016e 0x5440aa86448a9b) (w 0x1e461c987908fd7 0x205e17f83050edd 0x1a8a3d8c7b107a1 0x13c436b482189e2)) (q (w 0x6b4111482b89ee 0x20be22683fe8447 0x4ea42cc93f0815 0xb52431c10100be) (w 0x10ac2e8488f8856 0xf8c23448bb885a 0x223e216888e87c7 0x4aa42ec19910b9))))) (q (q (q (q (w 0x43c44348d7809e 0xc2e0cb830a910f 0x167c305490588ee 0x11c422487f88b3f) (w 0x24ae1b583ff0c17 0x24fe28f85f70735 0x1e1243dc87b1021 0x18423c2c6290f12)) (q (w 0x14ea4a3c1010842 0x2442384975893e 0x8b61168470932f 0x15ba4d0c895055d) (w 0x1c4c4c549cd8a4e 0x1c8c46c87e09317 0x14cc3d747e188ee 0x2746296856e939f))) (q (q (w 0x1e1621081010f09 0x131c3db80431291 0x4043b9878493a7 0x76c0f284c28ee7) (w 0xdb61b689c483cb 0x9c4136809d0471 0x1e161b9889c813b 0x1db21fec3fd08e1)) (q (w 0x60c116489d86e2 0x8b602881348307 0x2026210880910c5 0x1ce639c87990df5) (w 0x1c3638684210dd9 0x18ea3a1c7430d4d 0x814163479983fe 0x2716210855e90c7)))) (q (q (q (w 0xf122f9c05f0be5 0x26fa28bc5150a2e 0x17ca4eac1e903c2 0x139436c45f383fe) (w 0xc3c01349d789de 0x27661c08892861f 0x276e27b84f50da9 0x1a9a251c4a30919)) (q (w 0x255c32742318462 0x1f8624d87e092af 0x2f605e85770b21 0x13c434184cf0d01) (w 0xb7c49d457789d6 0x1a0e26786f48b23 0x277627b84eb0db1 0x190a3ccc7990589))) (q (q (w 0x1a1a325c64b0842 0x15cc3044687938e 0x16742ec44cd899a 0x9c40f782c48bb3) (w 0x165c2ca85b70b7e 0x7c40f9828c8c13 0xa2408086090e76 0x7ce24d855483e3)) (q (w 0x68e2b981a30af5 0x1a42098c0510261 0x1a52146c68f08ee 0x14cc2a946098202) (w 0x4c61568130938f 0x277e16e84a50aa9 0x278605782ab025d 0x3a24f1c9530d11)))))) (q (q (q (q (q (w 0x3c24f2c3af076e 0x79c09649e78162 0x2ac3a341e78562 0x1992055c5190a36) (w 0xf5c2c849e9829e 0x209621188248b23 0x17c24f5c2a70b65 0x1766412814f0bb2)) (q (w 0x20960a781590c6d 0x18e24f6c19b0b15 0x20b20b0c82502c2 0x52c3354825829e) (w 0x20260ac880893df 0x27c60ad81550ca5 0x27ce0ad81690c99 0x19360ac81670c99))) (q (q (w 0x193431c81550c69 0x27ae0c989ea8c9b 0x11520e4c4cf0391 0x40431e49f5867a) (w 0x4f409c805f0c86 0x1afc0dd87068c7b 0x16b619285ac8c87 0xf4a4fbc9cb1215)) (q (w 0x71c26349f985d6 0xa9e153852493f7 0x1382292c2eb0e7d 0x69412b44e1893e) (w 0x20b438c8668834b 0x19441ef86b084af 0x19a610b89ea8ca3 0x24aa2d9c1930b65)))) (q (q (q (w 0x55c2f9492b82ee 0x17d605085f48be7 0x25aa1bcc2d906f1 0x3e4339496b81f2) (w 0x11c41fc88108ce7 0x1ac41ee86b487f3 0x1bf427986d88d63 0x13b438046d98e1e)) (q (w 0x13cc36946fd8e0e 0x27bc33e470f8de2 0x1ada0b0c1610c8a 0x27da4f5c6b909da) (w 0x242e48588030356 0x9ba4f7c3930829 0xb724fbc28b01ea 0x1fdc4b74385870a))) (q (q (w 0x10a42d547f787a6 0x10d421b87f28b57 0x1fce27786d4886b 0x27f635d84e70d6d) (w 0x27fe37a84e70de1 0x1c2437083dd0de9 0x1ac635886bc8dc3 0x1af610d88050cf5)) (q (w 0x1c264f889f30ced 0x14720b3c1670c7d 0xc842f349f1876a 0x28060bb88d693e7) (w 0x10641bf841d10a5 0x59c32948538836 0x280e190882682cf 0x226c09888b5025d))))) (q (q (q (q (w 0x28160568023004a 0x1b624f4c9e90ced 0x4aa3b2c7390eca 0x1c7c27f4a0782ee) (w 0x11a430185fd0b8e 0x58c0ad865e89ff 0x111420b49e993d2 0x3ac3d580e69413)) (q (w 0x4ce12181328f57 0x1b22338c4450ce1 0x218a364c6c709da 0x7742d9486384a6) (w 0x1e2a505c1c90f72 0x7740e44a0d89a6 0x148c2874a0f8f72 0x1adc27986ae8a1f))) (q (q (w 0x28460bb80ea8d6f 0x1bea4b1c24512c5 0x13cc36b46fb8fe6 0x1a0237dc6fb09da) (w 0x147a340c67f09da 0x18d23f9c0a70152 0x1152509c16b02d2 0xa243b94a158b06)) (q (w 0xabc2b74a178b6e 0xbbc23d47e98fd2 0xc19087b3104e 0x23d41cf87e4904f) (w 0xc7420a47e5800a 0xe1c1ab431d865a 0x28661c4887291eb 0x110a3d8c7b1082d)))) (q (q (q (w 0x286e2c185cf1252 0x287635284e50d45 0x1a92064c0c91245 0x25bc3b747d18fa2) (w 0x122c0d385368edf 0x25f2245c92d0936 0xcbc1aa4537857a 0x24b619f84bc9247)) (q (w 0x1abe35784ef0d71 0xca2339c6730ddd 0x13a438143298672 0x18431d433993ae) (w 0x53431b47038d32 0x404204463782ae 0x287e38c85eb12df 0x27d2510c4491021))) (q (q (w 0x1fac33e437986f2 0x1902326c64d0cae 0x1fae36986c102d6 0x270c3ae86270fa1) (w 0x3e414588588fa3 0xd0c2c1845c9447 0x1982512c8bf08ee 0x1a8c18981bb1446)) (q (w 0x1a7420e82bd0d12 0x1e5c42c41bb8d32 0x1b3c33986430626 0x10740dd87070dde) (w 0x9ac15e86890d32 0x26aa0ddc2b71442 0x289417a83a908de 0x6ec51089af0c87))))))) (q (q (q (q (q (q (w 0x53443b881a8377 0x17c433a86610b3a 0x1a64351821b1386 0x1a7434b81bb083a) (w 0x19ce41586888377 0x190c0dd86ef856a 0x11520ddca21135e 0xde2321c2d705b2)) (q (w 0x1c1e0dd845902de 0x50c11b824111ad 0xed41e8851d0012 0x11542a883a9076e) (w 0x3243218459067a 0x1c1c13581bb06f2 0x195c0b286448193 0xd0c50a41439426))) (q (q (w 0x1a7a120c8bf08ee 0x93c3b3437982b6 0x195e2fd846688ab 0x1b1a383c41d142e) (w 0x1c1a3b3c6c109e6 0x13cc373470782b6 0x1c3c3b387070da2 0x3244a882410f2a)) (q (w 0xde433a40c98376 0x9044ed82ce86f3 0x1aac0dd80c90dde 0x275c19c86d68193) (w 0x1a8a19cc0c90377 0xc442c446d189de 0x160c2e7844306fe 0x1b6445f84770992)))) (q (q (q (w 0x1b0414486d7883a 0x13a414486ca8ddf 0x32419c86ef0dae 0x1bbe12086d88daf) (w 0xce40648a250db1 0x1fdc0c788a48e0f 0x138c50d88bd056a 0x113422488bf08ee)) (q (w 0xce438386d902fe 0xce437780c90dae 0x90236bc69d0192 0xce44538a2512d2) (w 0x32606486d90dae 0x146219cc5b70ee5 0x1a2236bc54f0906 0x1c1e15a86ef9042))) (q (q (w 0x1aaa3b9c6d7079d 0x214443240c98192 0x11b4064479582b6 0x3241d789f488db) (w 0x20cc43240c988da 0x1e1c064446d82b6 0xaf433947f78376 0x20ce27486a49037)) (q (w 0x147a432c9e90d3d 0x22961e8886b0146 0x1a5c35183130f29 0x1a6434f841d0cea) (w 0x226a189c7f71036 0xc4c34e47f786e6 0xaf447d82dc8627 0x11dc4688343115e))))) (q (q (q (q (w 0x276c344481b917e 0x324189881b057a 0xf4c05a8a1e914f 0x19d41c282e906fe) (w 0xe1440886d8870b 0x1074225844705ba 0x1a0c45f44478192 0x111c369870f09d2)) (q (w 0x111e45383130192 0xd0c457838505b9 0x32420e88bf08ee 0x1a0e26788a8870b) (w 0x115a387c44f0d3d 0x22fc23b8343115e 0x111e223869c8687 0x115a454c2d71235))) (q (q (w 0x23461d48457867a 0xd0c45488d785ea 0x111c23083130192 0xe161c2869c888f) (w 0x283410788b5118d 0x1a2426788c50d06 0x15ea45ac9db0db2 0x22d444d457b84a2)) (q (w 0x229c1c280c908a6 0x235a1c2c313088e 0xdbc45444478eda 0x111e26788bf088e) (w 0x1db418382ff0e45 0x32422386d90686 0x32438788a78626 0x3c40a181668e1f)))) (q (q (q (w 0x6540d681af043a 0x231c1558129055a 0x133c16e88c50d06 0x11442298461028e) (w 0x654012858c8253 0x1c2439181ab0352 0x135c2b1851b098a 0x11dc40d82e9091e)) (q (w 0x1b642308147117e 0x1c3c45381291136 0x4a60648313070a 0x149c2a783070ed9) (w 0x149c46887728287 0x59e06481290286 0x6a628d83970e8d 0x1e040b3847905ea))) (q (q (w 0x4a40a188a90a4e 0xc0a0b3c26b0192 0x226c25084790352 0x153c3c0826b02ce) (w 0x59e06481290a4e 0x24a41238693055d 0x9ac0a188a9130e 0x50e1d487810a4e)) (q (w 0x226c25282770db1 0x59c13b83030286 0x32409485270a9e 0x1a620a1c7070253) (w 0x24bc45e41679066 0x27720d4c47705d2 0x50c15a8689088e 0xb720d7c0c90252)))))) (q (q (q (q (q (w 0x87626788c7118a 0xaa410e89dd0d11 0xad40d7845308a2 0x3260a180c90252) (w 0x4a611b87470b19 0xb1a064c8df0191 0x3dc330414392ae 0x9ae19e845c835f)) (q (w 0x141a181c95b0199 0x12402b81eb03c6 0xae413e827b00fe 0xdd418188990d5e) (w 0xbd443880a30906 0x154428e87dd079e 0xb6c1d483b50b06 0xca44d780c904d6))) (q (q (w 0xebc135404988b2 0x139435d40498092 0x1f4435140578d72 0x19d40d786990d56) (w 0x107415d869712be 0x126064804900ae 0x15e19e83ed11c1 0x15a0d7c0c90d29)) (q (w 0x26bc22c8049144a 0xacc0d740498d3a 0xae434440498092 0x78e0c784e080af) (w 0x3240f5c2b90d29 0x9ae1d489f08193 0x128a181c0c90ce5 0x28840244313832e)))) (q (q (q (w 0x286c30b81a88653 0xc0c19486d908ee 0xbd2064c0c90092 0x27d4194c3a9075e) (w 0x324120c2410c86 0xa6c13f40c98606 0xcac27181df0216 0xf3c289844310da)) (q (w 0x113418382ff0a9e 0x11241f789691022 0x77e0248303035e 0x25a40ef85171185) (w 0x12418180c907de 0x3260ab88768093 0x12618180490481 0x1220d4c3010351))) (q (q (w 0x81c38e41df8f0e 0x77c0dd424180c2 0x176403380568377 0x1a7c33082bb0cea) (w 0x6bc34c86a30d3a 0x6a416e40678376 0xd0c457844b0572 0x6a60d7804908ee)) (q (w 0x19c0d481df0db1 0x197c0af86388377 0x6a4194845683bf 0x19e0dd88a900ce) (w 0x114c181821d02cd 0x19c0d7829f08a2 0x133c4da40498092 0x6a631b81de80cf))))) (q (q (q (q (w 0x6be4b486171199 0x102a0ddc3491099 0x1ffa0ddc1bb10a2 0x3e442c41df923a) (w 0xda4280886c81f3 0x165c3c48408843b 0x4e438c825a84ff 0xa6e030813c84b7)) (q (w 0x14f214fc1f90d11 0xc0e42f81f30492 0x6ba183c04f0259 0x92413341af8876) (w 0x1cec38b88e68493 0xd0e38b813a8653 0x23721a4c0f5116e 0x1294488438582ee))) (q (q (w 0x4ea1d7c5550aa6 0x2c0d1444381ea 0x68e299885e8017 0x3c2223c5cd05a1) (w 0x4d2226c12d11be 0x113c4cb4453811e 0x13c082812c88af 0x11760a8865288b3)) (q (w 0xd52251c7890819 0xe0420644a58f4a 0x154c123856e89c3 0x17ac20645138a6a) (w 0x14f63df81948a37 0x91c0da81dd0329 0x1e42c245518aa6 0x72e0e581cd0006)))) (q (q (q (w 0x9c22c2c88b0aa5 0x1a5a0ebc1d703a6 0x112c499458d92ae 0x113c0be84708897) (w 0x113c0b884708bb3 0x14461b785108c2f 0x1eea31bc8410ad5 0x23ba31cc3cf0756)) (q (w 0x23cc23e464389ba 0x194e253878d10aa 0x197e080851b0e75 0x15c2339c1a31021) (w 0x17142ff8467083a 0x1fac106868b0f46 0x19cc4df86410da6 0x65426e836d13aa))) (q (q (w 0x14d432981a30d82 0x1ebc0f9824f10be 0xe0420446418346 0x1a2e3bd856e8ce7) (w 0xb0c2e285ff0ec5 0xd9c1b184c50d2e 0x271c3d746af8502 0x26d2357c6af049e)) (q (w 0x1ae60ca835f09ba 0xd7c3d7889b0f9d 0x1abe35786b88d77 0x1abc3d785330369) (w 0x96e12d86b28d5f 0x1ae629a82470aa5 0xa6212bc25704b5 0x167429a82571082)))))))) (q (q (q (q (q (q (q (w 0x153212bc4670c06 0x1a7a12dc0b50fbe 0xea412e825b04ae 0x1aec345856f0aa6) (w 0x14d433a87af0d72 0xd8c262835f0d5e 0x13742b5425786ce 0x91c0da841d032a)) (q (w 0x10744e7856f0aa6 0x155a12bc25704b7 0x159c2c284a7137a 0x13b437942998ad2) (w 0xb0c27a86c6894f 0x51c23386030b8e 0x24942618351028a 0x147423c8237014e))) (q (q (w 0x1ebc34483a90b06 0x15a43c0824f057a 0xa740ee869f0326 0xd8c14085670532) (w 0xd462b28688853b 0xa7423d87b9057a 0x26d214cc29903ba 0xa641af89cf1082)) (q (w 0xa644e786368533 0x96e320825704b6 0xa6625e833710d9 0x216a12dc25b0d31) (w 0x16940de429d8912 0xc8420d41bd862a 0xdbc4b483f8862b 0x14d621084648913)))) (q (q (q (w 0x155e00480ad0259 0x9262a782490aa9 0xd5a2b3c89d0305 0x5ec24445698a66) (w 0x161621f88868913 0x9f628a827d082d 0xea420880a90735 0x1584258840a8823)) (q (w 0x98629182608963 0xb0c10082050af5 0x270420b4515858a 0x5342ea457b882a) (w 0x175619a859e8b4b 0x12ae0c784dd0955 0x63226ec92704b5 0x71426342838506))) (q (q (w 0x7542ea4637864a 0x1dec48987ba8c83 0xb12345c35f0f5e 0xc844e943438686) (w 0x1ae619087128d5f 0x39c075830d0fb5 0xdb43d7807e861b 0x114e049845280ff)) (q (w 0x1aee20c87ad0835 0x1b0616287591389 0x25a41b5817d07f9 0x191c14885f286d7) (w 0xff636387010cda 0x271a1cfc3ab073d 0x1cac09e43f787ee 0x82e10586888be7))))) (q (q (q (q (w 0xd522f9c0590be5 0x13ac37a466d866e 0x25bc28589c48deb 0x1e24314826f0a17) (w 0x1cec08085970b6e 0xdfc1df47098842 0x1c8e220890e8e1f 0x11a23acc3dd08c9)) (q (w 0xe1c311477387ba 0xe3428e462385b2 0x97c168478d8a5a 0x52c31f42198432) (w 0x6a60d486650cee 0x19e212dc21704b5 0x60410c46658382 0x19de22089328433))) (q (q (w 0xc720b7c16f08b1 0x5341a4431d8f26 0xd2610b84dc829b 0x90222cc2d90e6d) (w 0xd8c10e424182ae 0x17c0ff8342843b 0x13761ee89188687 0xbac00185250ebd)) (q (w 0x1e4e4be8803002e 0x11c23d2c713126d 0x249c19647ad82fe 0x1f3e4088369074e) (w 0x203a265c4cb11a9 0x14723e8c03d0082 0x14a436b47db924a 0x65424f83468daf)))) (q (q (q (w 0x10242f5813a8fd7 0x17ae26882988813 0x9a097c1e7025d 0x60607680eb0302) (w 0x79e1cb82350a3d 0x218211ac5eb1109 0x2ca28fc9cd03d2 0xa4435f40b38316)) (q (w 0x106a3cbc7970cc6 0x131a40dc4191326 0x1b3a420c4bd1366 0x213620e84210f76) (w 0x1b1e36584e70d8d 0x1b2e35084e70d49 0x117a428c3fb11c5 0x29c3a34859867a))) (q (q (w 0x11dc42a884090b7 0x14ae29583c490ab 0xe4c42383270f61 0x5cc074432793de) (w 0x14ac42041738042 0x258c4c8851c8727 0x16a23d8c1950a5e 0x9b40178847839e)) (q (w 0xcd4218402f84de 0xdae1b8836a84db 0x1b62218c8df0801 0x198a3b4c7870ed2) (w 0x201435980f70436 0x86e13f813881ef 0x204213fc5270369 0x1a72331c4cf10de)))))) (q (q (q (q (q (w 0x83c4ba46098c12 0x20162ca89808f0f 0x1eba3f6c5090fd9 0x212c2a9486185b6) (w 0x14a41c686190a3a 0xc841af87af101e 0x1b140a686b49097 0x222a335c66b0cfa)) (q (w 0x9fe4e6878104fe 0x16923c0c4770fe5 0xf423a4c2870e92 0x22f2442c38907d6) (w 0x11dc17483010ebe 0x17dc4b88874910f 0x11444e848758712 0x226618d85ea9117))) (q (q (w 0x249a055c0ab0aa5 0x1864388489d8cee 0x16ee2dd82708e23 0x9fa453c3710fad) (w 0x6dc187427f8a3e 0x18ec0ab8674836f 0x122422e430f8d2e 0x122431a445d8c7e)) (q (w 0x55e22e815302ae 0xb7222ec3251019 0x512180c9790602 0x103228fc0710186) (w 0x3a2206c3810202 0x1dcc3784635874e 0x1c6231fc6df0dfe 0x18d236fc8e70e2e)))) (q (q (q (w 0x28418a4635875a 0xeac3d74717814a 0x64411348a9879e 0x6a41b28864844f) (w 0x13f627e88d2916b 0x1fc63e187f10a39 0x1243d788df1431 0xf443ed8552917b)) (q (w 0xbd23edc3890a52 0x1f0c09942f59186 0x120c4524133846e 0x28c1ea48a5879e) (w 0x146628c851d0906 0xf3c452848303cd 0xfe228cc5190a96 0x280a1fcc36f0fae))) (q (q (w 0x3fc005451d8d5e 0x21c11e828f0132 0x1e8c162813d0276 0x171c2ce858f0c52) (w 0x108423386030bf6 0x6f2005c05f03fe 0x102c0e88029009a 0x16dc3c4811f04e2)) (q (w 0x97412640298b26 0x21e0c2876a809b 0xa7204cc68300cd 0x1f41aa41bd8936) (w 0x220e8c32105da 0x7fe21f83951376 0x69e0d881a70919 0x239a0d8c2790ae1))))) (q (q (q (q (w 0x137a11ec28908aa 0xc6c243424d8756 0x8fc353427988ee 0xa3e222874a847f) (w 0xc9a14ec8790d4d 0xce435342ed8602 0x192403086da8673 0xd8c3e78510872b)) (q (w 0xaa422b44558872 0x1e2431484b088af 0x11dc10e8224890f 0xde05880368963) (w 0x137e080828904dd 0x14c645585311029 0x14aa265c14f0995 0x14bc353458f88ee))) (q (q (w 0x11de23b86a68a5f 0x1a9a23ec50908f9 0x14b435345278a4e 0xe261c486a68a5b) (w 0x1a9a1c6c38d0d4d 0x14241ce43918722 0xe8628483a0873b 0x1a9a1ccc3990d4d)) (q (w 0x14a43534397872e 0x1b6e3e986a68a53 0x11ea3a5c5090f89 0x2004353447b8a12) (w 0x173e2e786a68f13 0x1a9a3e2c86f0d4d 0x14243e047cf9156 0x1f4e284889e8f83)))) (q (q (q (w 0x1a9a315c62b0d4d 0x228c3534801915e 0x160e2c186a690df 0x1a9a2fbc5f70d4d) (w 0x1424200443d887a 0x21e648486a68803 0x232244fc8ad0d4d 0x241c35348a38a12)) (q (w 0x1ffe3ff86a6914b 0x156a455c9210d4d 0xb94353455b8a12 0x22b64bc86a685cb) (w 0x1a9a457c8e90d4d 0xf14353487f90fe 0xe8e1d186a6878b 0x1a9a45fc9950d4d))) (q (q (w 0x142412544fb89f6 0x14e628485388497 0x1a9a166c5090599 0x89435340d381a6) (w 0x1d163a286a6844b 0x16ca399c7330d4d 0x195435345b38a12 0x22c645886a68cab)) (q (w 0x1a9a435c86b0d4d 0x205c35348c391fa 0x1e463c886a6902f 0x1a9a462c93f0d4d) (w 0x1f84353427784ee 0x231e4ae86a68fc3 0x1a9a464c9050d4d 0x2054353428d851a))))))) (q (q (q (q (q (q (w 0x19a62848668902b 0x19da466c5091415 0x14243f246778a12 0x209e28488268fcb) (w 0x1a9a3f9c7f30d4d 0x27bc35340498092 0x1dbe3b786a691a3 0xc0a28bc5170d4d)) (q (w 0x142422543038a12 0x77e0ef86a68897 0x1a9a134c2690d4d 0x21ec353427d84fa) (w 0x1c8e284872290f7 0xe7a3c6c78d0d4d 0x1b5c353439f8a12 0x234e48f86a68daf))) (q (q (w 0x1a9a40dc5091035 0x198c3534327864e 0x215642a86a68cc7 0x1a9a295c52b0d4d) (w 0x79c353484b9096 0x1ec63d886a683cf 0x1a9a1c9c3930d4d 0x222c35348bd917a)) (q (w 0x221e44386a69117 0x1a9a218c5090861 0xc0435347818f02 0x1fc63f886a68603) (w 0x1a9a13fc27f0d4d 0x21d435347db8fb6 0x116e22d86a690eb 0x1a9a442c8850d4d)))) (q (q (q (w 0x142444e40ab8156 0x146628c86a6913b 0x1a9a0d7c509035d 0x9e4353426b84d6) (w 0xbb617686a684f3 0x1a9a258c4b10d4d 0x163c35345098a62 0x60e45381828a63)) (q (w 0x15c42b784db01dd 0x136e278868881df 0x8b6154822d0b99 0x228a2c7c14f0c39) (w 0x159c31d46a78ffa 0x2434136855c8ffb 0x12c168426d8a46 0x193c34b82630097))) (q (q (w 0xdda451c15502b6 0xb7419383e7124e 0x205c4a68337065a 0x5a44bd432791a2) (w 0x5244bd432d82aa 0x113c0a4c66102ba 0x576327832d0d3e 0x57c1bbc7fd0d3d)) (q (w 0x52c1bb43e782c6 0xf9c34b861d029e 0x1a7a1bbc15d029f 0xddc330844f130a) (w 0x1a243fb874087cf 0x139c35047f7857a 0x1fc39786a51026 0x9642e682151206))))) (q (q (q (q (w 0xaa415a82190096 0x943fb83790d2e 0x226c22783e70c76 0x5741bb866108a2) (w 0x1cc415407f828e 0x38c05688f11206 0x96411685cd042a 0xaa415a804b0d12)) (q (w 0x1fc0a383790d2e 0x40c2ab40738ace 0x1c6044806b00e2 0x1cdc34c836d1065) (w 0x6b407340898162 0xaac15687c9032a 0x254044813502de 0x2440b9415d80e2))) (q (q (w 0x5140818123024a 0x1c40ae804f0f92 0x4c44f0819480e3 0x1c401080230206) (w 0x1c603f814700e6 0x1c6038814f0cc1 0x1ce03881490c9d 0x5a434f80130bb1)) (q (w 0x1c432782b70d2e 0x115c34b412580e6 0x19d40aa81530d3e 0x1c43278073024a) (w 0x3944d34071828e 0x1a7c238804b07fe 0x5440ac82a90c9e 0x1fc0a38675061e)))) (q (q (q (w 0xadc039c0710c76 0x1a7c009861680ff 0x1cc03f869702d6 0x25ea039c0710c76) (w 0x1cc330814b02be 0x1a7a038c0710c76 0x59a039c6610b1e 0x1fe31d836506ea)) (q (w 0x198415b86750296 0x57c03f407380e6 0x1cc34b81630d3e 0xedc18640738cc2) (w 0x147c1bc407f85b6 0x2b416880090d2e 0x13c0a381270246 0x4c07840e580e6))) (q (q (w 0x23e047814701ca 0x23c1ff89e70ff1 0x23e03981470682 0x1a5c1bc816f0f91) (w 0x39c46f84531112 0x224039814701e2 0x51c04780951256 0x22403940e580e6)) (q (w 0x11342fa80e6824b 0x1cc0a3808f024a 0x24ac1bc408f81ca 0x2541b6822281cb) (w 0x48c28f800881cf 0x51c3e480e9015a 0x394039804f0026 0x1cc02885cd0d2e)))))) (q (q (q (q (q (w 0x1ca404a404f811e 0x65415881ad0216 0x4b409a80a1048e 0x51c1b584490f4e) (w 0xac2072c07300e2 0xaec0b68a0703c2 0x1f240358105012a 0x51c16080e506f2)) (q (w 0x13c009807300e2 0x4aa035c08f01b2 0x85415080950bea 0x1cc0a3825904be) (w 0x1fe41bc40e581b2 0x39434b806b0f92 0x278a082c08f009e 0x1b6082806f00da))) (q (q (w 0xaf450381e101cd 0x1fe41bc80c30206 0x1a5c035806d012a 0x1cc0a380d901ca) (w 0x3a2027c04f011e 0x4c0a3804f0112 0x1ae045804f80e6 0xa92036c92b00e5)) (q (w 0x1f0c4aa87f10a52 0x24342ef89388113 0x92c2a986a912b2 0x10fc34e89a30112) (w 0x2fc34d816f083a 0x37c06b80c50f92 0x40c0a280b501c2 0xa8414b869706f2)))) (q (q (q (w 0x1c435581470502 0x8c010802500e6 0x1b434f806b009e 0x35c50087c88113) (w 0x1cc0a38103028a 0x224035804f0042 0x1a5c06f804a80d7 0x51c036806b06f2)) (q (w 0x151a025c04f0112 0xf443be84630c3e 0xb3432e80eb049e 0x1aa403886ab11be) (w 0x1a7c03586751146 0x4ac025841d00da 0x1c60a3808900e6 0xed44aa810710b5))) (q (q (w 0x22e039833d05ba 0x22c0c0807f0805 0x51c039812b0822 0x124442873680ff) (w 0x8c010807100fe 0x51c34f86751146 0x1ac1bc86970112 0x94039843f00da)) (q (w 0xc32011c04b009e 0x8c02980510b9a 0xde434b8073028e 0x8e025806d00d6) (w 0x2bc071821505a1 0x111a012c073028e 0x8c09a8051011a 0x1ac1bc8697004a))))) (q (q (q (q (w 0x51c027806d0112 0x13a434c402380e6 0x12240438166804b 0xadc33a81590d3e) (w 0x12e011863b00e6 0x1a7c244876b02cd 0x51c025869702d6 0x12e011863b00e6)) (q (w 0x13e352835d0049 0x5ac34f848912d2 0x8c31d80730d2e 0x56430e40518096) (w 0x59c24480538d3e 0x144011863b00e6 0x2664029863a80d7 0x12c011807300d6))) (q (q (w 0x1224419402380a2 0x5440b2897a8097 0x11c44b483710c76 0x8c3278073028e) (w 0xcb434f40518026 0x8e011864f00a2 0x146009817d0c15 0x8c34b858d11cd)) (q (w 0x2d44fc854c80a7 0xae429f860880d7 0x1c74036c0f300b2 0x16fc2ca806b0272) (w 0x139c34481430d42 0x287433a84eb040e 0x1a5c2c681710d4a 0x8c3d6847106c6)))) (q (q (q (w 0x266400980510c76 0x8c139867480e3 0x25dc34440738d36 0x1124408804e80ff) (w 0x4c0b8847112d2 0x226028863a809f 0x1b2c350836312d9 0x93c47386aa8117)) (q (w 0x23601181f30346 0xb0c35582810131 0x50c2c6805303f6 0x23634b8023011a) (w 0x1cec05a88910d39 0x2342df85950536 0xae43d688110d2a 0x22c0098023035e))) (q (q (w 0x13dc34484ef0d46 0x19d402887030c76 0x13a43528489009e 0x2340f5408f8d32) (w 0x22c00987ad1022 0x13dc34484ef0d46 0x25627486a50912 0x100434e86dd0e49)) (q (w 0x16fc04a844f0876 0x1a6c2a6829b0b2a 0x8c244864f011e 0x1c0c31d808b0026) (w 0x1a6427486a500a2 0xd8c047c04f0cea 0x4f40368138812b 0x8c4cd817b00d6)))))))))) (q (q (q (q (w 0x22c009804f0cea 0x13ac3448a1d011e 0x1b62ca80950d4a 0x93c34a83f71045) (w 0x81c16282c70572 0x5fc0bd869700e2 0x1444cd863b06ae 0x13ac344806d0b7e)) (q (w 0x4c04780950d4a 0x14a41ab406d8046 0x1a8423b83c50d32 0x1b42738a1d09d2) (w 0x18a42ae408b8d4a 0x21ec350408f8b82 0x2fe21d8048812b 0x1b434c84f30129))) (q (q (w 0x25604583630116 0x5ec3b5882f1335 0x35e04a807180e2 0x1cec06fc0510e05) (w 0x1a5402786750046 0x21dc04440e181ae 0x1a6c4a6841701e6 0x10ec02786750046)) (q (w 0x37c33a408980da 0x153206fc0d7009e 0xef406f813d0096 0x8c070869d0112) (w 0x35c34c804f0cea 0x35c02586988113 0x37e1f884708097 0x16542df804b00a5)))) (q (q (q (w 0x12e34a80950112 0x1b405f80130f59 0x1f3c350405381ae 0x13cc1bf84490d46) (w 0x4c441847109de 0x13a435284890c9e 0x18ec38180530d36 0x1564025817f00a2)) (q (w 0x1aa4036804f0cea 0x12e06b8699012a 0x11c2029c17f08ad 0x12c355844f0026) (w 0x204404686a28113 0x1a9435085bf09de 0xa6c12082e10b2a 0x16342a686dd00e6))) (q (w 0x2240bd864f0026 0x1a6434a8023077a 0x35c02887030c76 0x14c34b804f0cea) (w 0x1ce04a804b0d56 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(5,309514329630070904713856147473),(7,846849518089030855946956030024),(9,217),(11,127008760782983),(12,1040450275608436886),(17,33),(18,1687665),(20,4649849668905177246855952763819621033412083729),(23,6368939076971017257972522568499240),(24,19109802627395240610011181250073182240),(25,119861331779735),(27,4462657536922256616090412386558096),(36,995415378846400626),(37,123707541659773),(38,75264635128894884081246356),(39,15100797085),(40,15100780689),(41,139103321989277),(43,1531950),(51,1139543212648104124),(52,23575750664013640577925126),(53,8523368653383382794263),(54,15100780659),(56,136354543034525),(57,123707541659735),(63,376862),(64,117658348617879),(66,74962256311735308865028210),(67,1013430876330533017),(69,136905305628829),(71,1445724207648178236),(72,16980320444),(74,16711950493),(76,1139543212648005808),(78,777460801270952862130324717608),(79,916177787583101432530488442964),(85,9187577551275746082930),(89,304924905965468774488509382595634906923144),(94,3172948079714691530758),(100,10551893430268634284049),(103,963876433935130769),(105,9298276030114096889970),(107,15101190301),(111,1013430876867133593),(119,9335137989766931775669),(123,8043618172539943247899),(124,27808651491857247890653213),(148,534846318626551399663375892616),(151,5111711971772808855189187672096916),(153,66497783073830679860101260),(161,11807033183448947097632),(166,19647221500728248306376718),(171,72846082531392026856136735),(176,1008893188419747873),(179,1966286),(186,837756402579759239),(193,123709756219537),(198,222104838832168),(210,3874104517194728964120),(211,127006882013353),(212,864778000343892001),(216,9335115471767922434203),(217,900821639964467334),(218,136905573990569),(219,128102769434758),(221,29319845736435318991872026),(222,9187564043226314358990),(225,1589821252104241226),(228,76473450479738993033724076),(229,70730646913613845308473515),(232,8670956121173276352647),(235,1414190210337841178),(239,616562451916671906465533198450),(241,9298244509318174343337),(242,129206173704365),(243,1017931725836279922),(248,37782289463144991374442527),(249,1121528813870317752),(250,29319845736440270149992480),(255,71032472544653680582041734),(260,33851841631294956146851856),(261,97318390079534),(267,139104932995265),(269,27808651527870649867649046),(270,8892389117548709028058),(271,3579082717203458818077),(274,71032952232058840738758770),(275,1080969475833340048),(276,8855504629451973951669),(280,102816485367922),(281,99517816004722),(282,9335137998015014060238),(284,4206114382025037512722),(285,990463861641951598581708914770),(286,7708108006276379231926934898696224),(287,1058472919313989746),(292,9187523502581048737944),(294,76473413581743949264609484),(299,76473745654660274002067614),(301,1139547611097399374),(304,37783396492986989851140125),(308,1058473471284396146),(309,121510330515570),(310,63140865400600210088290008187105935388),(315,1139547610694869106),(316,596758131850837821648973447282),(318,9039895508444775866482),(319,1139547609688113266),(321,14905261979072161218600),(326,131956630470770),(327,76472638633812279633854604),(332,1062978719844090062),(333,10551893412126692392977),(334,1017933926738837618),(335,792727004046802990),(337,117657944973335),(339,1139544861915488429),(356,15906717873),(359,1581102),(361,9335174029561080512725),(362,222656742391880),(369,37783396492999085485949016),(370,8080646800015688802418),(374,71032915289033846801662066),(378,1035946675981140174),(384,1058472920589369458),(385,76171514199764863649734771),(387,66496823744058005491163275),(388,1058473471284658290),(389,1121523315976298665),(393,1121523314097250473),(394,1058466323049865370),(396,124807925784691),(397,1085496717980950733),(398,1053963273782313099),(403,9335043413626007961714),(404,309512515282083774287235506190),(412,1032479775902164654429017956383),(417,19647258389713345988214801),(419,1044962122311000233),(420,9335174030111171772494),(422,139102986313901),(424,15705358510),(427,15101231311),(432,139103053766684),(450,65288783368158364753354897),(452,118211795902578),(454,120410819158130),(456,117112149532786),(457,9187537018878160076914),(458,9150512881256066441231),(459,118211661160562),(460,120410684416114),(462,963886882650996851),(463,1103501769634365555),(464,981902380672106611),(465,76171182131349938308202610),(471,9187564034978970435768),(473,309521584070535900715809177632),(482,1121530463406276722),(496,1117015863091470423),(497,1585333595798052896),(498,1117015867252736089),(502,123709622509772),(505,136903762043084),(506,119311441690777),(508,1085491219952566425),(509,136903761952921),(510,5111736730572487595988783275958294),(516,27808651527870649867649038),(518,104576326557677776622018591),(530,79172421034033),(536,9298280541963484373107),(537,15705317583),(538,132506252452059),(542,1139540462795399282),(543,121510733349021),(545,10551803340134145040398),(549,9335169526510873321587),(554,1139543211977171104),(556,13893181585),(557,986407080079573106),(558,1058459725174530187),(565,1425487),(566,240188176272918688670088126495),(571,129208120270962),(573,15436898419),(574,15705333875),(576,13651113095330674655303),(579,126035128862779262621941786),(580,132506251927705),(581,76171514199766513923932334),(586,36573880323514957748928556),(587,123709622509775),(588,931039717331005828323848421448),(593,1878051077896093722),(594,8634058125027579117706),(595,128657893679200),(596,9187577558973267247304),(597,9335169526511208628397),(600,4888642616122284800380874622828658),(608,129207784546474),(610,1008911880251637793),(613,37783101309056310470500381),(614,277331515939561721610983522310),(620,8670987641972487217325),(621,1425515),(622,36574286124867380379582496),(623,94905288935630121780789279),(624,12765664862997775466522),(637,8338914712448710787186),(638,37783101264017565484982304),(639,36574175444400737622622240),(644,76171477279255118063509618),(645,517286689366230118061172669833153459150879),(647,309521584070576447957808676896),(648,1139543211977146528),(649,1139547609688113333),(650,117277610963797497126060049),(651,1121525513992953970),(652,75264229494198740293148786),(653,1292583126337929242),(654,8670987648569691291822),(658,8523373161384681005198),(659,139104933027954),(660,136905641074802),(661,1121525514999603314),(662,139104664330354),(663,139104664068210),(664,1121525515335147634),(666,12987070831177367224352),(667,8523413693780991402118),(668,9150688572223633391731),(669,1139543212648366256),(670,1139540462862172328),(671,1058466322848104590),(678,117658348617751),(680,1121530462130905259),(685,8043753311868269699187),(690,15705358383),(692,1139547611365908687),(694,1139544862318485692),(697,213856219643910),(698,8486466158039661658246),(699,1139541008456212510),(700,130305752514731),(701,66499000698567076326113426),(702,220457719136328),(703,222652312666118),(704,1842004685268148230),(705,124259646742642),(706,8670956116774760177821),(707,3547451),(708,37782916774058281973399612),(709,9150666051479267508390),(710,136352327991353),(712,12618550336945597931607),(713,3416349),(714,3383583),(717,128105185640615),(718,3547423),(719,33853944816841031007174696),(720,12802603403636021887036),(721,544755278406032920444406988938),(722,11806208973589243486237),(723,123709890977999),(724,32038452888361113923944458),(725,114852565094406981922807837),(726,1058459725174284427),(727,4206091864026900660242),(729,9335169526508390031475),(730,3383611),(731,3416379),(733,37783211921946417352228890),(734,3579064710499651502097),(739,3547457),(740,3579060201952221806617),(741,1139543212648317130),(742,106115288629401),(743,9298276030116244635762),(744,224306009833544),(746,33853944816850376856010792),(747,1062978720179241074),(748,1139534415279661201),(750,3383639),(752,284755528881373903497283764246),(753,1040448076048335047),(754,3514711),(755,120960977551507),(756,981904030141407378),(757,8892389113699881304269),(759,3514715),(761,1589849285690908694),(763,124259109585010),(767,3514721),(768,1058466323049701515),(772,119859249930267),(774,33853944816845430664527916),(775,1139543212782157992),(776,3579082699059637731350),(777,3383667),(778,3416435),(780,1058466323519676623),(781,124259378307186),(782,1581086),(784,3449175),(785,1139531116678127770),(786,123623216985036756824997898),(788,3416445),(789,9187564043225643262066),(793,3039553),(794,7859263322892843270280),(795,1058470171138973835),(796,626470506329994825829929623750),(798,708167595791243854139286085654),(799,106394622747099001271402528),(800,33853944816850376856051752),(801,1139543211641249949),(805,9298140877039728304144),(806,1008893188151312417),(808,7896044216647773003834),(809,9335174030110903435433),(810,1017931727581429874),(811,228704928890912),(812,9150621011629736509529),(813,9150666047626010296409),(814,136347831410803),(815,27506087995559712257204238),(817,1139543212648308850),(818,1085496717980688557),(819,7600896314770914394139),(820,1139543209829310579),(821,4543735176413940246811616043212814),(822,113813212414094),(824,9335169515515353694236),(825,12765664863547799822362),(827,9335169526510470668403),(828,1085496717980573866),(832,128658296782878),(833,1139543212648112304),(835,9298140884736309698590),(837,1139543212648259791),(838,128657894260832),(839,16108011694),(840,16108044462),(841,129206173802669),(851,8117553800061971415155),(855,1058470171944542347),(856,9150593984536695742522),(859,126457663143994),(860,1058466322848489614),(861,76170591763467142023053466),(862,981871590654828571),(864,309520072249192106574746091552),(867,131956831944768),(868,128658297061440),(869,1966310),(872,1917007),(875,75264155639667351533183090),(876,16108011726),(877,986406529451376754),(879,309512515282083774287235506198),(880,9150666047630171045977),(881,1040455768535589002),(887,1917102),(890,131956428505135),(891,1040445326933483655),(893,15705358542),(894,138554170458236),(897,113259361591311),(899,1917121),(900,2535585955985303143781221217329166),(902,9298276025712023183453),(903,1540347076943732806),(904,1058466323519627468),(905,113813011112078),(906,968358042658816138),(907,1058466322848080019),(908,10551947470165694996502),(909,5801383230797183359292692140400662),(911,3449209),(912,309521584070535900715876286496),(913,9335038907277064642675),(915,38219199569457789008807764962986541190),(916,83022926962826),(917,2892063),(918,1589803657770450970),(920,1058466873409683663),(921,1099002568590942322),(922,14564360395),(923,14228775057),(924,16108044518),(925,10551947470165694996494),(926,86441775180659589822799886),(927,977397681265098894),(928,1966127),(929,842271545871089778),(930,986407080079450226),(931,102266997989522),(932,19647221536763092773609498),(933,1103499570611110003),(934,1040449725315334286),(935,1589839395187032124),(936,1121530463808848073),(937,7969714099905478328377),(938,2892097),(939,176478126571552),(940,12987052816778924843040),(941,120407060603014),(942,3383643),(943,972895730300936330),(944,2842939),(945,193529079627808),(946,1080990369574109323),(947,126457663193152),(948,139103657795805),(950,139103322218696),(951,69823546729544850863652978),(952,113810124980367),(953,1585333595798167584),(954,3579064684661128249366),(955,26599578080260235488083990),(956,3088727),(957,139103053766856),(958,136354475982937),(959,2892119),(960,1058472916428152946),(961,29319845722916825407553568),(962,9335137998562219237521),(963,9335137998015349252265),(964,1017933926604423282),(965,9150670557827942441133),(966,1139531116543623282),(967,1085494517078286505),(968,986406526230118514),(969,8523413693781327339694),(970,29319845736432572427624479),(971,1135009371148263485),(972,11806564761258609205280),(973,8486340030308973068315),(974,138554573168812),(975,131956429463696),(976,109411541598346),(977,11806208971939372072977),(978,1067469673812541582),(979,136352328261805),(980,37783211921949166198521888),(981,455612715245090992391564951686),(983,16174973135),(984,626464158805286995980201558130),(985,1058466322848465038),(986,72846488503903778604712080),(987,129207784038539),(988,1139543212648317098),(989,1139544862318485724),(990,1139531116342493384),(991,139104060407989),(992,9335169523761758765171),(993,103916332540050),(994,1139540463198052466),(995,19647258443765338347929626),(996,87421443301514),(997,9335169526511208620205),(998,1013430327178813600),(999,76171477279255118197964914),(1000,120409946185867),(1001,8043753311868605218931),(1002,1040449725315760270),(1003,123709890977992),(1004,7084252354570109820987),(1005,9187451444438664429682),(1006,995413729243398294),(1007,121510464995478),(1008,75264524660127114047373426),(1009,7084401006900703273116),(1010,8043748803866770071667),(1011,14228750535),(1012,76473561092630749182853276),(1013,8892371099298821431468),(1014,9298280541962477576307),(1015,1013430876934234263),(1017,124255217016946),(1018,15638102220),(1021,139104060383445),(1023,9003029041347177382002),(1024,1139534964968824946),(1025,1040455773166624934),(1026,1292586425275392031),(1027,284753715345052498618726211606),(1028,309514329630174494103362068497),(1029,120410617782426),(1030,932356186829086859),(1031,120410080870554),(1032,16175079636),(1033,15503794342),(1034,1099007517198532722),(1035,120410953293938),(1036,8855450584058294812829),(1037,8080637785666051260531),(1038,188572754444320),(1039,3579064714900315308054),(1040,1916975),(1041,138542827675707),(1042,10551974491763392094230),(1043,581898014790542441863391010931),(1044,3579064684661128249358),(1045,15705161775),(1046,10551803340134145040406),(1048,1040449725517127830),(1049,1966159),(1050,29319845736440270149648410),(1051,35063091961364546388115530),(1052,32039412254177976394006534),(1053,1139539913509298381),(1054,1040455772025503878),(1055,113811198722191),(1056,1058470170803470504),(1057,6862999541770848927915),(1058,1058459725509836934),(1059,32038452901873012317683722),(1060,932356186828890247),(1061,9187564045424867795058),(1062,604187585622731814663048880192),(1063,75264635363109005894017224),(1064,1121523864255864985),(1065,542278793642921171429886263318),(1066,75264303281175584350568562),(1067,1121498023584923801),(1068,1135030266232471708),(1070,1040455772629491847),(1071,1121530463808970968),(1072,16174932173),(1073,11806461178465904492561),(1074,1008911880251736097),(1075,4464634540575601393696),(1076,1121530461929537689),(1077,1017928976990093426),(1078,8707921672962785788108),(1079,8892389116448459006066),(1080,98416425255046),(1081,1040450275608510671),(1082,8338896712343852466290),(1083,10551893412126692425745),(1084,75264524660127114651353202),(1086,5050916748228279694518374927654944),(1087,8338914727845094899826),(1088,76171182131347190535807180),(1091,8671010164368401842290),(1093,1139527816330846322),(1094,76473745650166570851860680),(1095,1824026575072108616),(1097,12765709898993713274909),(1098,1139543212648267957),(1099,29319808829428677921341469),(1100,1085496717980844237),(1101,139103053611165),(1102,76473708761182572748939379),(1103,1062978720179503218),(1104,1085494518957547718),(1106,76473745654661923538010226),(1108,9039990082389562482886),(1109,986399381619105906),(1110,1058472920589443186),(1111,990912325082046578),(1112,1139534962686836850),(1113,116008611299462),(1114,932350686586437665),(1115,11806208973588706598929),(1116,134702188298408),(1117,1837537373954220104),(1118,8892371096552592826482),(1119,9335038901779036323954),(1120,1040450275608019079),(1121,9335174027361318928498),(1122,8338910223695174844530),(1123,1058472919582457970),(1124,9187537021625127215218),(1125,1044962122310992040),(1126,626472622171607639805522198643),(1127,116008611340426),(1128,990912328974811250),(1129,1121520566325100658),(1130,4612172460517417549853),(1132,1085496717980852429),(1133,1121523315976560841),(1135,1810649),(1138,9187564043226314375342),(1139,11806479192865622130720),(1141,11806479192865622065184),(1142,616566986089566322167060824244),(1144,1139539913106366621),(1146,1013430327111737551),(1147,309514329630174497402702397472),(1148,14314966168713455632424),(1151,130306826453197),(1152,102266595254418),(1157,9150666051479267893455),(1158,14020088512500852293692),(1161,1103511116020621519),(1162,616566986089566315569319944399),(1163,986399382491603098),(1169,70730204160229230425260170),(1171,1139543212648243404),(1172,121510196502728),(1174,129207784546506),(1176,134702590951592),(1178,1121523315305160857),(1179,15906537672),(1181,12618090910408166268998),(1182,986402131471908998),(1184,1139547609419415733),(1185,116009685147786),(1186,1302574),(1187,37782510941167465194053654),(1188,986402131404865678),(1189,134155586912370),(1190,120410953375858),(1191,851283140420542555),(1192,1917134),(1193,1687599),(1194,134154512908402),(1195,136349642924089),(1196,1116980128896524377),(1200,977397131509285006),(1201,139102986346675),(1202,945853786672275573),(1203,11806479223652350337056),(1205,29319808829438023770046493),(1206,1687655),(1209,113809185431598),(1210,9335137998015349260457),(1214,8523413693780991524998),(1215,1425521),(1217,460548454589179168864497557526),(1220,1585335794821455960),(1221,72543814313632103021019278),(1222,85770296336475),(1223,1544788004408139807),(1230,1966254),(1231,1966267),(1232,5132046387855317505098096957554844),(1233,995415378779332754),(1234,1139539913509036205),(1236,138544975421531),(1238,124258908258418),(1240,102816350888050),(1243,1085496716369961130),(1244,1085496717980590253),(1247,1121528814205984944),(1252,136349643120727),(1253,136355549880488),(1260,104576695600647841765384221),(1261,15436726319),(1263,9187564034979037544632),(1265,1687726),(1266,8154420235271450837128),(1269,128658297012282),(1270,74962256293718159831400582),(1273,1058466873409659027),(1275,11585118260681968443421),(1276,1040450275608486038),(1277,1058470170803527819),(1278,131956831895610),(1279,131956832206944),(1282,626446022704158281875865084041),(1284,1139531116342124698),(1287,76473450479738993235148974),(1288,65288783368158364753363089),(1294,1966314),(1295,27808651527885493341773846)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2536394,get4 s2536394 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2536394 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7ec10380990d49 0x16fc16181430502 0x1cec27785950d46 0x8c2c683270d3a) (w 0x1c0c31d86990d2a 0x13c33a80d700a2 0x1b422780530d2e 0x1a6c04a804b0d56)) (q (w 0x5ec06f404f80e6 0x113c039869b009e 0x92025c04b0d56 0x96352808b00e2) (w 0x11aa027c2b91195 0xd8c02586990572 0x9d411b4025804a 0x2282025c9630ade))) (q (q (w 0x6dc076405185fe 0x3ac0d989e480a7 0x840784073876e 0x15e41aa40218b9a) (w 0x1dea044c07d03f2 0x28c3c8408b902e 0x23643f829d0fe6 0x1e24405881705b9)) (q (w 0x202a04ac479129a 0x173c21b88ff0362 0xa744a683ef07da 0x9f439940a38c36) (w 0x25205fc08d053a 0x1d143b780090c02 0x26c44a6880b07e6 0x216204ac08d053a)))) (q (q (q (w 0x25342e78095021e 0x35e2c18461011a 0x1f742ce80b50271 0x35c23284410c06) (w 0x1d141eb80a30d3e 0x45c08984fb0cea 0x1074046894d0046 0x25404585ce8147)) (q (w 0x28a045c94d0b06 0x22e05f808b01e6 0x1cd204ac0130e89 0x29c22d89550762) (w 0x11404a80090142 0x2564a688d1082e 0x184433a40a391be 0x1c5c07980090222))) (q (q (w 0x1f5c23c869f062a 0x253401182e510e6 0x1d1404a841d0116 0x256051845b016a) (w 0x254045847705e9 0x1a64368894d0146 0x8c234408b812a 0x10f402882dc812b)) (q (w 0x14623b831b099e 0x173c24882d90449 0x205429080510a86 0x177438f83bf06fe) (w 0x1df404a85f90bfa 0x1a6c23b81bd0d52 0x25623083450116 0x1a9404a84f30d41))))) (q (q (q (q (w 0xc143a8409589d2 0x28e26788c30a4e 0x14405184ab1341 0x14626784390ae2) (w 0x144355823913ed 0x8142db85bf0b4a 0x165c2ca81fb0402 0x1c0c34b8877029a)) (q (w 0xfe40c181850c76 0x4dc2a683450046 0x3d4045869b0172 0x20cc34a80250cc2) (w 0x20f2028c0950d3e 0x21ac45c80051372 0xb741c685f7102a 0x6ac419831b093a))) (q (q (w 0x1a8423b823f0612 0x1a6c02882df05c2 0x181c24c40518116 0x256354888f0cba) (w 0x3cc41440a38e3e 0x7cc498885e817f 0x1b3a06bc20f041a 0x8f206fc7970fb2)) (q (w 0x1ca2070c5c70c4e 0x1de42a4407780ee 0x70c23340e38786 0x51c09681a881cb) (w 0x1c64080851a81cf 0x40e25386f081d3 0x11f4409838d05b9 0x5424787b30cda)))) (q (q (q (w 0xf401a80e6820b 0xec022812c81cf 0x1b9407486b48077 0x42e0bd803a820f) (w 0x1ce2087c177060d 0x5400e87b306c6 0x6c08280a501aa 0x44e05280d5003a)) (q (w 0x4bc33080f50e91 0x27ac026824f01ba 0x15442a986c90e8e 0x7e415a82b90372) (w 0x1594344854f0a0a 0xd141be825b0d02 0x104c08987b30036 0x2041fd8355081e))) (q (q (w 0x35400e80150cda 0xe741d682d90e96 0xd9c254404d814a 0xe743a582d9009a) (w 0x54336808107f6 0x13605280d5003a 0x48e1c687af0e71 0x5400e87b3009a)) (q (w 0x48a026c0a501aa 0x35400a801d0f66 0xae40444123814a 0x4962b582c909b6) (w 0x27ac47587550c7d 0x7ec37e86c909da 0x49e3c581cb03f2 0x1ab2044c2c90111)))))) (q (q (q (q (q (w 0x49a06fc0df0f2e 0x7400d82b90112 0x1e7c09284db002a 0x6c091839d0e96) (w 0x741aa840f0f66 0x13405280d5002a 0xf0a044c113098a 0x4961ee8123903a)) (q (w 0x224093c7050de6 0x1a6c1bf80b5098a 0x44c00a801d0f66 0x22602680a501aa) (w 0x4ae09e805f059d 0x44c044867d0c8a 0x4be301859d016a 0xf74342812b0c91))) (q (q (w 0x16742ee83c3025e 0x13404486030bf2 0x4ae05a837f0d36 0x49c09584ed0c7d) (w 0x1ecc34d837f016a 0x35400a801d0226 0xb42095c04d014a 0xa3c1548055069a)) (q (w 0xacc09480d280ab 0x36406d839d00aa 0x5842d180af0162 0x204044812b028e) (w 0x19b408980110006 0x11e41aa840f0826 0x35400a801d0f66 0x1ce2026c04d014a)))) (q (q (q (w 0x743d9804d06ce 0x13605280d5002a 0x13202ac5a302c1 0x35400e801b020a) (w 0x139c373404d814a 0x51c044c0e90dd6 0x1a3c15c89fd08e2 0x8fc188837f0cea)) (q (w 0x17a44d18355065e 0xe6c16d8015016a 0x1341d0801b0006 0xdf405280d5003a) (w 0x1341cd82db05b2 0xf7438640af814a 0x18842fc83c308ce 0x1b3206cc5990b2a))) (q (q (w 0x36409280db8e36 0x141425d81f8820b 0x41c082854f0156 0xad41aa84c50622) (w 0x7400d80b50572 0x98c15f4105802a 0x3640834113875e 0x51c02a40d98c7a)) (q (w 0x15408980d880ab 0xb6c34d837f0236 0xe6c1d587bb075a 0xd8c1aa83110d12) (w 0xff206cc5e91346 0x128c373410789ea 0x3cc09c84f50b2e 0x37426281070b46))))) (q (q (q (q (w 0xeb416d83af0566 0x3641aa83110d12 0x268c1b187bb020a 0x1a6c2f4839b0756) (w 0xe8400d823f06fe 0x7400a804d015e 0x29404080d50006 0xf740fa40dd816a)) (q (w 0x1bc43808421020f 0x44e27a86e70dfe 0x37408982b30989 0x1a241aa831101b2) (w 0x1a6c1bf80b5020a 0xd8c00a80030102 0xeac05787bb0bd2 0x6c11f89a30736))) (q (q (w 0x35400e804d0742 0xc49140d9814a 0x1a2206ec015003a 0xc44072410589ea) (w 0x39600a801d06aa 0x41415c811b00aa 0x19fc33e86870cf6 0x37411f87bb01b2)) (q (w 0xc1bf80af06c6 0x268c06a801d0036 0xeac1d682db0742 0x156052804d0736) (w 0xf74057c98f0785 0x1a3c15a86c681b3 0x2bc07486b081bb 0x1a3c06e82b902b6)))) (q (q (q (w 0x6c11f8675016a 0xc1cd82db065e 0x5400e83550622 0x1a6c02a836506ce) (w 0xe8413f837f01aa 0x29402685e91346 0x33c1538020815f 0x1b9406c86c28043)) (q (w 0x2bc34f40d98dda 0x2d413f802101b2 0xcbc33a83ab075a 0xd54001839b05b6) (w 0x1541b28015003a 0x17a44d183a10102 0x29406a869b009a 0x1dfc4c4402186fe))) (q (q (w 0x1c041ee80af8786 0x38a06ec4e70dfe 0xf7424980cf0ea6 0x37437386ed01b2) (w 0x1c2a067c69b016a 0x33c37586e1015e 0x12a434d80b513fe 0xcbc11f86750042)) (q (w 0x6c001837f06aa 0xe8400a8011003a 0xeac1d682db05b2 0x17a41b283670736) (w 0x354040804d00aa 0xe2439b4011814a 0x1e414640218022 0xe2400487b70f5e))))))) (q (q (q (q (q (q (w 0x156052883e809b 0x4406380a50099 0x1344228354809b 0x441e680a5018e) (w 0x1aac21080e4809b 0x1a3a040c69f0d3a 0xf343d7801b047e 0x29402680cd0712)) (q (w 0x2244fe40af8022 0xc4405782b90cea 0x5411f83550f5e 0x134066864d0036) (w 0xdfc05a83890042 0x8600883cd014a 0x19343cf87bb0101 0x2941cf837f019a))) (q (q (w 0xf3401087d30752 0x119a026c0110792 0x1aaa044c6c5109a 0x17e4044869f0016) (w 0x2e02f813d0b2a 0xc9423385f306a9 0x2c00486450c96 0xe7c15982b90d12)) (q (w 0x17e0bc812c8017 0x2262338a1f0d69 0x17e404489a90d3d 0x2261bf863d0b2a) (w 0x224344845d0011 0x1f4c3cf869d0016 0xd402f400b8cea 0x241928355007a)))) (q (q (q (w 0x1e7a01ac4c502c2 0x31c01a800b0f76 0x2941cf80b5009a 0x843e983a9075a) (w 0x2e00883c9079a 0xd600880a50e29 0xd4066837f0101 0x12dc2b5404d814a)) (q (w 0x206169805f9006 0x163406d84ff0d2d 0x13ac34482b9056a 0x180c2ce86a5016a) (w 0x17c32c408988d2 0x22432d835509ce 0x134040869f002a 0x33400a836706aa))) (q (q (w 0xea4052839f006a 0xf241e680210fa6 0x8c4a1800b0022 0x441e6800b0b5a) (w 0x167409e85768017 0x58437a84670c06 0x66c0c7879d088a 0x10642618813083a)) (q (w 0xfc3e8847b0d12 0xc84357845d007a 0x1cdc00487b300b2 0xe1c3d980150f5e) (w 0x29405a800b129a 0x1ce2005c011079a 0x11f4010c9431006 0xe1c3d7800b129a))))) (q (q (q (q (w 0x203434840358022 0xe1c1e687af006a 0x8201ac00b0022 0x2c23e80350646) (w 0xe1c3d78011129a 0x3a434a40218022 0xad426280358d3a 0xf640682b90622)) (q (w 0x1361b3847d12fa 0xd9c026803d033d 0x25f40cf403d8ebe 0x17e00d82b9009b) (w 0x17c01a82b510c9 0xc44022810f009a 0xf43cf806f06aa 0x2d43af801b019a))) (q (q (w 0x11f4052867506fe 0x1f4c1d483ad0016 0x8400883c9079a 0x51c01d8864807b) (w 0x203415a8311006a 0x19d41bf80b506a2 0xf343e983a9075a 0xf440180210792)) (q (w 0x116005847d0022 0x11419788490011 0xf343e982db014a 0x2c00880210792) (w 0x11415c8350808b 0x4423e803d1006 0xae4348403d8016 0x441c487af0016)))) (q (q (q (w 0xc4401a4045807a 0x114348837f101a 0x19d40058021016a 0xf3401e83890f5e) (w 0x129201ec0230022 0xf340528009002a 0x4401e800b0042 0x15447a84a48017)) (q (w 0x560058011079a 0x2c00a83630d21 0xad40388188802b 0xd8c1b2884f08e2) (w 0xd5c1d5835d1252 0x99c2a989ca8043 0xad40fc8227034e 0x8424688030976))) (q (q (w 0xeac1b1836506aa 0xd8c3a0402186ae 0x84022c689007b 0x5446788b3018e) (w 0x441e683c91286 0x11400540158016 0x6a408583548043 0xae401a404d81ce)) (q (w 0xeb4043804d0cea 0xd741b283571252 0x8440688f50622 0x2c00a8003019a) (w 0xdfc05a8011079a 0xe9c3f7400b814a 0x4600583570752 0x56234877f0781)))))) (q (q (q (q (q (w 0x1a7a010c40f1345 0xf94091404d8022 0x441bf80b50d36 0x256412d86aa80ab) (w 0x17fc20384690842 0x1e8c4a2405f8bde 0xd9c31d805f0b8a 0xf2400483230d3a)) (q (w 0x2941bf83450196 0x48a02fc3110016 0x193c02f869b07be 0x17e026837f016a) (w 0x1ebc33683a7075d 0x294068807b003a 0x22a42a9406f8016 0x163403783c9079a))) (q (q (w 0x17e34b805f049e 0x1be00580cb1165 0x14dc23e82bd0519 0xc9400580cb0e72) (w 0x2872037c05f00de 0xc5c1cd408180be 0x12a402a408785b6 0xe6c11f82d90756)) (q (w 0x20419089610742 0x34400d807b003a 0x294026805f00de 0x6e00582b70016) (w 0x2c00d83250f91 0x1c142118106809b 0x1a3426d86e90cde 0x11e442f869080ab)))) (q (q (q (w 0x4fc01d80550156 0xeb41d582bb057a 0xcc1d0839b065e 0x1a6c188801106fe) (w 0x6c06280870042 0x24f402680a50016 0x2c052801b0186 0x2943b889490037)) (q (w 0x1dc1aa40218016 0x50400d83548077 0x4443d080210016 0x8600580a50042) (w 0x1a4426d862b024d 0x2c1bf80b5057a 0xe8434d80330022 0x841cd82d905ee))) (q (q (w 0x4600e83cd014a 0x64446585010451 0x17dc4fd82370f86 0x11dc44f8009038a) (w 0x44019c2d9118e 0xe841cd82d905ee 0x2941e6801d1346 0xea008c0210036)) (q (w 0x2c00d8011014a 0xfac39f400b8046 0x236444c40118796 0x21cc00589f88037) (w 0x861ac83f3003b 0xee23b88d90601 0xbb2026c6190f5d 0xc6c39982dd076a))))) (q (q (q (q (w 0x7202ac47710de 0x2d4308404d809a 0x11dc28e405f8fbe 0x7430d879280df) (w 0x107402f407788ee 0x21e401d827880bf 0x21e46f801c8103 0xcac1ab85291395)) (q (w 0x21042eb84c109a6 0x21ac122827b032a 0xc240d5894b135a 0x8fc23b80050006) (w 0x145c10e80848113 0xc2423b82d90bee 0xb741b48084814b 0x224052839b110e))) (q (q (w 0xb72044c003000a 0x12841c98529066e 0x6ac23b8089078a 0x1fd2044c23f0612) (w 0xae40fb86550982 0x11dc41e8309047e 0xe4446940ab8112 0xd5c10e89cb015f)) (q (w 0x30e0d580090656 0x1c43580a50735 0x7dc46384c10186 0x20f4184823f0572) (w 0x226055808908ee 0x22423b84c10fcd 0x17dc28b88d2814b 0x892055c477014a)))) (q (q (q (w 0x12b400f8009064a 0x11dc271818f0b16 0xcac00182f2803f 0xe441c4801f06c6) (w 0x22426088c70bae 0x2ac23b80a505b2 0x127c1a389e2803f 0x17dc33c83631172)) (q (w 0x7c23b894b014a 0x12b4027886a8187 0x175c06184e3031e 0x11dc05282d90982) (w 0xcaa00fc01f0156 0x231c00f8007069e 0x7e23b80890982 0x9d41a78819055d))) (q (q (w 0x15bc4b184710596 0x7c3dc84d70a5a 0xc0405285f70b06 0x11dc2eb88c70982) (w 0x14b43f4401f8112 0xdec16e85d9030e 0x13e238896305fe 0x160c2b180490ffd)) (q (w 0xe440194049809e 0xb743b6852d102a 0x9ec02482ef05ce 0x133c00f84b908ee) (w 0xce04484d50602 0x135401985f70fcd 0xa62019c08908ee 0xcc3e2804986ae)))))))) (q (q (q (q (q (q (q (w 0x11dc024403388ee 0xb6c1a7886c8093 0x22423b889f0092 0x12c413d86548093) (w 0xb6c2fb83a306c6 0x12e4019847705b2 0x232a027c01f0092 0x22611b84770322)) (q (w 0x22604489010959 0x29602789370091 0xcc16b88110745 0x13c00f80490972) (w 0x3fc09d401f814a 0x324323403380c6 0xc8449640498daa 0x179c08c404f9102))) (q (q (w 0x232434440638832 0xb741808018814b 0x11dc2f580848033 0x2ac2a583c48157) (w 0x149418483d5129a 0x5c44388ad0602 0x11dc00188c105e2 0x135419b889e802f)) (q (w 0x2ae23b88010032 0x1c1cb88750f9d 0x6444f640c388ee 0x13040e2808901a6) (w 0x21ac1c4801905ae 0x5c061800908ee 0x641c483d08113 0x27ec04440198602)))) (q (q (q (w 0x11dc26880090676 0x227c00b80c30032 0x5c0618009008e 0x11e23b80190982) (w 0x21ac1e3852b10a9 0xc7c0e281c7107a 0x642608017000e 0x226055804708ee)) (q (w 0x7dc0cd818f1085 0x14644d682690466 0x224004839703ce 0x642608017008e) (w 0x205200bc0ab08ee 0x143a00cc5090a5e 0x1332023c42f0516 0x34199802d03b2))) (q (q (w 0x102c08f85610136 0x164c31481391126 0x16fc2e085950eba 0x68404e400d8852) (w 0x171c2c382c50586 0x10843ab88e6805b 0x26e09b80f68113 0x27626281570351)) (q (w 0x1e943df87270ae1 0x1c4c3de877b070e 0x10c15a810d0572 0x1e400183230faa) (w 0x40c02f831c8157 0x1a043d78363070e 0x3cc23d86af0eca 0x1f5402182b5116a))))) (q (q (q (q (w 0x43408880790646 0x138c28181f880bf 0x8dc0c88193033a 0x11e422f84c304d6) (w 0x234404687d7067a 0x10c08680ab00be 0xae438980070006 0x252403c83230faa)) (q (w 0x1dda02fc0790646 0x2cc15180ab87c2 0xc7446f86d68167 0x1a9c18140c3871a) (w 0x1ebc0618431082a 0x17c2ba880d143a 0x30e191800300f2 0x31645286a704ad))) (q (q (w 0x223419f87231185 0x30c3de877b018a 0x17c19180790e26 0x2aa061c2b50222) (w 0x9c05940ab8a9a 0x19d4157818f0f4e 0x1e9439b87bf0ae2 0x2ce34d80d50e26)) (q (w 0x2ce05982db0499 0x54062c7770cf9 0x6443d5854d07c2 0xeb42b787e9048e) (w 0xd9c3d7818b0756 0x1ef43bd837f0166 0x1e440682df0e26 0x35408b80f30646)))) (q (q (q (w 0xad445a8003000e 0x30c219810d0222 0x3aa00ac05f0d36 0xe9c1d686350366) (w 0x62c34d86750156 0xf8440f869e8157 0xc7446f80730a9a 0xd9c3d7818b0156)) (q (w 0x1e440682df0e26 0x1c06a80f30646 0x10cc08888b50006 0x43402f869b0186) (w 0x207c0624073856a 0x1aac265869e8157 0x1a9435186950cc2 0x10cc00a80730cea))) (q (q (w 0x560868111022e 0x3ac2a683e10155 0x91c11383650126 0x1dec2b787e9075a) (w 0x7942a784e30f7a 0x7e438889130a06 0x120c18c833f0f4a 0x5435784c3118e)) (q (w 0xb7c38982b5116a 0x1e42ba869b101a 0x43402180f30646 0x1c08880d5022e) (w 0x1e44a4805f0006 0xc8c4a440038646 0x11ec3578564802b 0xc8c36d8419010e)))))) (q (q (q (q (q (w 0x1bba02fc0030d12 0xea43d740738006 0x1a3c191841b0832 0x206c039803f118e) (w 0xc00a805f000e 0x1a2c3a040158646 0x11434f88d50d56 0x130c26486610d2a)) (q (w 0x43408b802300e6 0xc34480150086 0x27cc00440038646 0x13cc33340158006) (w 0x1adc3e3803f8f36 0x11dc43540458ece 0x1ce21085e080bf 0x1e613887610ce5))) (q (q (w 0x3ba049c1d50059 0x2f2055c2ab1136 0xcc39d871900ca 0x2ce1f487da8067) (w 0x7205ec1d30b3d 0x22008c74d0022 0x6942a140c38716 0x31e1898688818b)) (q (w 0x148c01884811275 0x184c2ee84210702 0x1afa064c5350bf2 0x287a039c6b300e6) (w 0x1a82065c3810842 0x33e34480cd89ea 0x1a8a068c9830ce9 0x1452069c4db0fc2)))) (q (q (q (w 0x15fc2b9818d050a 0x1674431813d0176 0x3ec07e86030b8e 0x1c0c31d85bd08d2) (w 0xd2c40f40d58d32 0x1aaa06cc805027a 0x23ac35540db808e 0x38e20e821a81bb)) (q (w 0x322072c96d0d41 0x13b435140e787ba 0x276433040e98d42 0x19ca077c0250d3a) (w 0x26c06f898d0b42 0x94330409b8d52 0xaac2b640f784c2 0x35435440fb8a5e))) (q (q (w 0x1a6c34b86950efa 0x3fe3a7875881ab 0xb12028c0510d31 0x15cc28a4103884a) (w 0x14e40c88220820b 0x16cc04c856d0f0a 0x190c29e4107899e 0x4364ba84cf0217)) (q (w 0x198204ec3750139 0x6ec20e84230216 0x1a243c3869f099e 0xd144a8810109ee) (w 0x26a40dd410b8d2a 0x42c34f8101021f 0x446011810b8d2a 0xcac020848503f1))))) (q (q (q (q (w 0x1f8c0ee86930a76 0x11bc44a8571032a 0x112c4938511004a 0x254426782350f0e) (w 0x10627b8689068a 0xe0c318859d0065 0x198404d80f70b56 0xce12a80250d56)) (q (w 0x1aac330800d0651 0x9408080df0586 0x1aa427784f90066 0x44434a80410d2e) (w 0x3609b8111013a 0x2542019c10f0d3d 0x341a2810b003e 0x72006c69d0046))) (q (q (w 0x40441440418026 0x3600686988137 0x145443182850505 0x16c2e385730afe) (w 0xd9c3b9863b0c06 0x1a7c05c80bb0136 0x1a5c04ec77d100e 0x10434d83630d52)) (q (w 0x1eba07bc00d0d2a 0x7a43fd410b88a2 0xd643d780910f62 0xbac45e83050f1e) (w 0x8cc4584091803a 0x18dc42e81950012 0x43e23b87871372 0x12d430182010059)))) (q (q (q (w 0xa1c44b875908da 0x1df431d86610846 0x1a8c34d869f0d52 0x17943be870e8223) (w 0x1c09985b912aa 0x734021803904e2 0xb7c1a981f90372 0xa0416481970f1e)) (q (w 0x190c445856b032a 0x14b4088810b0156 0x4041b1835f0f5e 0x24434d83670d2a) (w 0x3409b82bf021e 0x1be2003c69701ee 0x20c405a87750dbe 0x1ebc1fa83890b1a))) (q (q (w 0x40400e83d706b2 0x3dc34a869706c6 0x1faa01cc00d000e 0x243d783910032) (w 0x11dc4dc863710ba 0x14d424385fa8033 0x4043be869f0842 0x1a5c35186ab0512)) (q (w 0xe434a801906c6 0x36006800701ee 0x1a5434b81f10d55 0x1a74003800d0d12) (w 0x3635280078046 0x1a6a00cc69909d2 0xf5c1ee8039803a 0x1d7441c84e08087))))))) (q (q (q (q (q (q (w 0x17402d80b9083e 0x26c40380310bf2 0x7434d877d0ee6 0x11fc34f863b0026) (w 0x24634a8101068a 0x1cdc33080b11421 0xe04403896b016a 0x4c008869b0efa)) (q (w 0x4612789570d3e 0x2ae3be84ff0d3d 0x24403a80110082 0x139434486950d52) (w 0x1a7400c800d09d6 0x1d624b801c8023 0x138421380b91071 0x16543ae80290e32))) (q (q (w 0x17402d85bf0b82 0x1a6c143814d116e 0x1b410380750cc2 0x13ac08083450c76) (w 0x3434a836509ca 0x8c34e80110032 0x30400b40118d2e 0x5dc50280f080bb)) (q (w 0xa1c3558661015a 0x255c12787810512 0x2c608087748123 0x171c2b988f90205) (w 0x11a4414860300b6 0x16bc396405b8c76 0x1982060c2030ee6 0x2440608897070a)))) (q (q (q (w 0x2c405a80bb00b6 0x25c34d877d0026 0x944129800900ba 0x7c12789570d3e) (w 0x1aa400686950202 0x11dc00c863710ba 0x242c055897f0022 0x7c23b800d0d52)) (q (w 0x3600c8011000e 0x1a7400680071439 0x119a003c0230d2e 0x188c3e0400d885a) (w 0x6623a809e8023 0x15742af89670ba9 0x165c2ca86290b7e 0x534338889480b7))) (q (q (w 0x1763248395032a 0xa0414383610ae1 0x4434d4091899e 0x3cc2338773083a) (w 0x16542ff87030276 0x24416285bf0b8a 0x2252008c05d099e 0x654030866b088a)) (q (w 0x83400886d30c8a 0x7ec34a81370f0e 0x1c33b84cf0f6a 0x62008c137057e) (w 0xb542ed86250c0a 0x3f4215857d0ba2 0x4ec486800d07c6 0x165430986290bfe))))) (q (q (q (q (w 0x23ac2df85c10b8a 0x1c0c35582890a46 0x1c202847f0d52 0xf4417481fe80bb) (w 0x1c82030c3d31182 0x18406a877d04a2 0xa6c22180b50cc2 0x18ec100820500b6)) (q (w 0x13e425780070026 0x1aac29186950512 0x1a54008805d0d52 0x1a7c34c8703095e) (w 0x17645d84668023 0xf3c34f877d10cd 0x65424889a50906 0x1a2410987870a76))) (q (q (w 0xeac354869909ee 0xb743dd88950a42 0x19dc44e83730ef6 0x18142ed80188123) (w 0x254447857d07ba 0x243400683e30856 0x184c314871f0bfe 0x16fc2e085c30b8a)) (q (w 0x160402e400d8a46 0x2543ac401980ca 0x2d4030869b0efa 0x3d43308019027a) (w 0x17fc38f827107c6 0x18bc316859d0b0e 0x7540e7855d0c62 0x23ac47381a10412)))) (q (q (q (w 0xa24291800d12ce 0x101423f80130d56 0x24435484f7095e 0x13e400880830d2a) (w 0x20cc34f8699000e 0xf7406c400d8d32 0x23434d80510d52 0x1a7c0068477000e)) (q (w 0x16405f400d8d32 0x143c3554011904e 0x146411801987ba 0x1bdc00a841d0ef6) (w 0xc841af804d0d36 0x54008841880bb 0x1a6c02883dd083a 0x1a5402e804d0d16))) (q (q (w 0x1aa400680070642 0x16435c40118d3e 0x111433084430ef6 0x1a5435282e30d56) (w 0xf743ac86030b3a 0x13620e80870d36 0x13400a86f71339 0x44354869f0642)) (q (w 0xc52008c007001a 0x217400483990f02 0xc00884770a3a 0x1f02006c007001a) (w 0x3434b4011899e 0x1e9c0508052801b 0xabc2bd81750a0e 0x105c09087e30312)))))) (q (q (q (q (q (w 0x15c41d583b906ea 0x227400887bb112a 0x16a026c455099e 0x4ec0a68201040a) (w 0x148c1ba87030c76 0x37c33080f50d56 0x1a54026806d09f2 0x3425786a9086a)) (q (w 0x1a644198137000e 0xe343c0805e809b 0x20cc40884770f12 0x1a640068007009a) (w 0xd8c0368084809b 0x54031835d05de 0x13419080030b4e 0x1a5c09b8007001a))) (q (q (w 0x10fc00a400d8046 0x1460068950809b 0x424504838f0f5d 0x14c42e800880a7) (w 0xc23e82870cc2 0xac082806880b7 0x209422182710176 0x180c2e3859d0b0e)) (q (w 0x14c33080f50ee6 0xc1a28009012e 0x13c426d805b10ba 0x10434d869f0d46) (w 0x11f402886a90d2a 0x28a029c007001a 0x207c43385fd05f6 0xf7429184f90ee6)))) (q (q (q (w 0x9c10781e280b7 0x3b4075817706be 0x24056805b016a 0x64009800308fe) (w 0x1aac02386610512 0x1a8c26d885d07ba 0x1a6c12789570d3e 0x1aa400386950082)) (q (w 0x14c006847d00a2 0xf741d986aa8033 0x1a6c02980190d3e 0x14435486950082) (w 0x1a5c011800d143a 0x14b4053804a8033 0xd643d788bf0f1a 0x9e003835f0ef6))) (q (q (w 0x1e0c30184b30125 0x11e144875901fe 0x14841dd8243046d 0x12441c6886712ca) (w 0xd7c336848d05ba 0x2403e82ef0332 0x10742178661115e 0x4c34d84db008e)) (q (w 0x1a54351877d0d56 0x3401380030116 0x1c00c86a900a2 0x3450e40078d3e) (w 0x1e34b8023000e 0x2874003836300a1 0x360728007801a 0x66211828701f1))))) (q (q (q (q (w 0xb7444d834f0c71 0x249c2e583210ab6 0x1a6a013c47b11b2 0x643308027013a) (w 0x6e434f86a90d3a 0x172c19083110f72 0x34003869508f6 0x6400380e88033)) (q (w 0x6400386ca8033 0x18a428584de8033 0x16fc2e085b50eba 0x6435540278512) (w 0x259c12985a8808f 0x9c3d4802b039e 0x108438486c10b76 0x7c414485230202))) (q (q (w 0x12bc023804b8d3a 0x245a023c6950d52 0x9c407986bb06be 0xa242ae86310b0e) (w 0x13240dc86ab0cba 0xc6c19084bd098e 0x1c23d8695008e 0x11e34f800d0032)) (q (w 0x1b62025c04b0d51 0x27f4355804b009e 0x12bc00c800708f6 0x1c074869f008e) (w 0x11e1b780668033 0xeac14c81211411 0x22540088363055e 0x144402387690f76)))) (q (q (q (w 0x233422589b9124e 0x64003847b099e 0xae01588468023 0x1bea008c0110d55) (w 0x64003804786c6 0x4600386cb0022 0x1324025c08f0585 0x75c080826c80a3)) (q (w 0xbf40c4860d023a 0x18a438f854506ea 0xe9419a84710b6a 0x16fc2e085c3083a) (w 0x239c3d4804b07ae 0x118409b858d0766 0xa2429184af09f2 0xd8c05e804480a7))) (q (q (w 0x18a42ae855f066a 0x148c27c88eb0b82 0x11612982510512 0xfc09d802b04e1) (w 0x16742c3813713b6 0x1574320855e8057 0x1141b1802b0c62 0x148c25784f9026e)) (q (w 0x6400886950512 0x1aa41298251000e 0x8ac24a80488057 0x9bc2a2837503ae) (w 0x16542da871f007e 0x16fc2e1833506c6 0x239c3d4804b074a 0x14c244802b0766))))))))) (q (q (q (q (q (q (q (w 0x1aa429186950512 0x4400c8007026e 0x1c365800701d2 0xd9c31d40118d2e) (w 0x226c29687ba8033 0x65410786830f5e 0xa432b402b81f6 0x18ec33082870846)) (q (w 0x1a7c34e802b0053 0xd9c25781ed068a 0x4434a80e50c12 0x1c07480070f96) (w 0x11a015c007019e 0x44003802b0cc6 0xae35580070d96 0x1c006868b01d1))) (q (q (w 0x1aac00386cb0056 0x108419c86568057 0xac34f82890d3a 0x341b180110d2a) (w 0x214a01fc0070d96 0x9c2022c13901e6 0x16c40e7800101fa 0x2e405d822f0b5e)) (q (w 0x161c475802f008a 0x1dcc30185c70b3a 0x94c128869f0efa 0x619084af0512) (w 0x17142ff87730d3d 0x22c34d800111ce 0xfc35481ed001a 0x600886950056)))) (q (q (q (w 0x191c40780f30685 0x13d4190836706be 0xa24000868913b6 0x1c34a802b007e) (w 0x32000c00701d2 0x1c365800106c6 0x21b2000c0230d2e 0x11dc00d830111da)) (q (w 0x76c04c40078a62 0x3650787b90392 0x92412e860f137d 0x4c32981f301ae) (w 0x1444df40118936 0x35c144824f0a42 0x4c35581f310be 0xae39580448037))) (q (q (w 0x1ba017c1850f99 0x14a4434403f856a 0xbe41bf800e808b 0x198448b83150ba6) (w 0x110c05d80f30b02 0x16742ee813d0276 0xc843b986030bf2 0x1a6c1a2847f0e0e)) (q (w 0x3e230877d0d52 0x2a433087bd01b5 0x1ae4177875b0232 0x1c1c19087b30a7e) (w 0x1aa43be800f00b2 0x3e2308003026e 0xdfc21985a70e61 0x20b42cc86210786))))) (q (q (q (q (w 0x1c403589c90cc2 0x4dc009869f005e 0x1c1a007c69b001e 0xaa007c00f007e) (w 0xae190877307ba 0x3e020800f0d29 0x3c017c953059d 0x1a9427582ce801f)) (q (w 0x2c43889ac807f 0x19a415480368017 0x5e43d7835906ce 0x107421086610d56) (w 0xe042a6883512d6 0x1df434e860901a2 0x1a6c23081370d2a 0xde020803f001e))) (q (q (w 0x3435588090031 0x1a2426d86a308ee 0x11843be8037007e 0x1a5415a800f0d3a) (w 0x136c03b86a28033 0x6601b8019056a 0x434330403793c6 0x844019841d0846)) (q (w 0x59c34e86090376 0xdc23089510d32 0x1a7a007c019001e 0xad4007899d06c6) (w 0xc0c398400f805e 0x6643084310e22 0x85c23e82b50915 0x1a7406586aa805f)))) (q (q (q (w 0x2184428854d0d3e 0xce10b81370d36 0x1ad4328854d00e5 0x1a6c430803310a2) (w 0xbc1b180190042 0xfc24d8217026e 0x8615a89e3001e 0xfc01082b501a5)) (q (w 0x154040402f801e 0xad4344882b000e 0x3c010803f005e 0xad406740078046) (w 0x18a003c61d000e 0x3e2d383210006 0x1a22010c1bf0d11 0x7b443c402f89b2))) (q (q (w 0xde0f688e48067 0x209a01fc1ed1079 0x7b4006404783da 0x1261858688801b) (w 0x1a22025c9a50d11 0x74434440518c6e 0x15642e868880a7 0x41a02dc1ed00dd)) (q (w 0x1bdc344405d83da 0x46008868880bf 0xe200dc01b0d11 0xd2201cc3d707be) (w 0x1eba030c3451076 0x245416e40638166 0xc8438884bd0fda 0xf42030c47b00c2)))))) (q (q (q (q (q (w 0x14c1c380090e2e 0x13242c440538006 0x19626384bf0622 0x1161fd804513bd) (w 0x116022824f0111 0x24d2023c07b008d 0x652033c0c70b22 0x108443e40698a26)) (q (w 0x7cc49a885680db 0x1c34b406f87f6 0x77c01782dc80e3 0x240058017015e) (w 0x13c052805500a2 0x87a005c47711b6 0x5e144842f09fa 0xbe00380010ce9))) (q (q (w 0x5c355404f928a 0x1ae4026877b0cc2 0x111406e4017802a 0x53430186610b8e) (w 0x25cc31d8763040e 0x5420e801700b2 0x1a7c352832100be 0x1ac0714017943a)) (q (w 0xa7a026c25d0a26 0x84025820b090a 0x153c0da804d032a 0x116416e85330aa6) (w 0x1a2010c67506b6 0x12446d804b1136 0x23c403381948093 0x17b420e806b0c42)))) (q (q (q (w 0x1a5c2068795006a 0xe0433a8695000e 0x4c00e869b0d3a 0x654132864e806b) (w 0x120c47885c90aaa 0xc441aa898b05be 0x840148049006a 0x1a7c304869b0702)) (q (w 0x1a7450e86a509ca 0x19d400b801d068a 0x4c00386970d2a 0x2502010c04f0d96) (w 0x11cc11d4035809a 0xcc402486150afa 0xa42cb83db07b2 0x1cf404d84090cbe))) (q (q (w 0xd4010805912e6 0x182434f85410ab2 0x139450e869b0702 0x4c00e83450d3a) (w 0x1a5c34a8675002e 0x1a94365804f000e 0x13f401388ea8043 0x8435582890842)) (q (w 0x1a7c33a80170d3a 0x1c34b86950d4a 0x2a00bc9450d96 0x1b2c00b8a1d04ee) (w 0x1fa2005c023009e 0x1af43b680350ad2 0x4009835d0d2a 0x1a741c080070cea))))) (q (q (q (q (w 0x1a6c012800f003e 0x5e00586cb00ea 0x10a42f8875d01c1 0x4c00b86ab01de) (w 0x3c000801f0d3a 0x1a5400386970cea 0x1d434d80250cc2 0x28744a2800b0d96)) (q (w 0xd64030400b8046 0x1f9406183d0801f 0x14c34e8947016a 0x6e403240178026) (w 0x18241c0842100f2 0x5c34d800f0d3a 0x1a5c34a86ab0512 0x1fb416e847b00a2))) (q (q (w 0xd641a283490026 0x19d400580070002 0x15344a3400f8d3e 0x18c425869d008a) (w 0x1a5434b869f001e 0xd141ac83490d56 0x2c00386750002 0x3e4a2800b06c6)) (q (w 0xd1443083490035 0x1a5400386970016 0x403f400f801e 0x3a4003800f0003) (w 0x4c12d801a801f 0x1a5c00583450002 0x8c0078695000e 0x143a005c0cd0003)))) (q (q (q (w 0x13ac000400f8512 0x107400740178d4a 0x11c34580150d56 0x1a5400386970002) (w 0x1aa40058043005e 0x14343198798801f 0x11cc29083670502 0x198400687bb00ba)) (q (w 0xe0421186ab083a 0x3c34e80c90062 0xd14009801d0d36 0x1a5c257847f0002) (w 0x1aa40058043000e 0x7bc0168602801f 0xa2447b853503fa 0x16c006869d0d56))) (q (q (w 0x1a5c000800f08ee 0x2c0218695000e 0x2e00b869f0d52 0x3635184f10001) (w 0xf4000400b8016 0x2e011800b001f 0x561a288610691 0x2a00fc03b0065)) (q (w 0x6434e4015802a 0x334355801f00da 0x1a5c0058001002a 0x1a7c0068695000e) (w 0x6011800f002e 0x4072400b82ce 0x2c0038010801b 0x2c34a80710036))))))) (q (q (q (q (w 0x34017800112a6 0x44a989450046 0x2003c2b30003 0x8c4000400b80ae) (w 0x3e0e08000801b 0x2008c7430001 0xaec0004015822a 0x6e4558000802f)) (q (w 0x200fc94f0001 0x1614000402193f6 0x9e3328000804b 0x143a000c99f0001) (w 0x19843be869f085e 0x22014c6a90d56 0x3340054009802a 0xb6410800a802b))) (q (q (w 0x1d02017c9530015 0x4c005802f04ae 0x13ac0054007800e 0x107400f85708067) (w 0x1a6c34f877d0062 0x133c345869d06c6 0x12bc23f80330d4a 0x741a28007005a)) (q (w 0x1e0098015005e 0x1ecc29f82ef0011 0xc444db40098006 0x11cc290800f106e) (w 0x31426e400f80de 0xa4414a82930e3e 0xa405b85fd085e 0x9401587730cc2)))) (q (q (q (w 0xd7c354865d0efa 0x7434d86ab0032 0x193a00cc69f0026 0x218401b885f001e) (w 0xe0401886a90072 0x6434e842101ce 0x1aac23f800b0d3e 0x4c00e869b068a)) (q (w 0x44108363095e 0x540038675005e 0xc9401040018016 0x5c0118000800f) (w 0x2400d86e28003 0xc00084770642 0xfc2fb85e28007 0x26000800b0022))) (q (w 0xc2411f800d0b35 0x2400282ef118a 0xc003802711b2 0x1a94020882108ee) (w 0x4017800b09d6 0x2a 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H4_R1.H3 := by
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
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
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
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
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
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
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h55 h91 h95 h104 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u40 := (R u104 Z2011 104)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u61 := (R u63 (R u55 Z3238 55) 63)
  have u59 := (R u63 (R u55 Z3241 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3983 u27 27) u91 91)
  have u81 := (R (R Z3984 u27 27) u91 91)
  have u33 := (R (R Z4036 u27 27) u91 91)
  have u97 := (R (R Z4037 u27 27) u91 91)
  have u50 := (R (R Z4042 u27 27) u91 91)
  have u114 := (R (R Z4043 u27 27) u91 91)
  have good : Claims4 f s2536394 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1196,Z2269,Z3763⟩,⟨Z351,Z1500,(R u55 Z2606 55),Z3976⟩,⟨Z634,(R u98 Z1827 98),(R u104 Z2897 104),Z4157⟩,⟨Z820,Z2076,Z3327,Z820⟩⟩,⟨⟨Z172,Z1229,Z2332,Z3861⟩,⟨(R u65 Z443 65),Z1538,Z2681,(R (R Z4044 u27 27) u91 91)⟩,⟨Z700,Z1892,Z2965,Z700⟩,⟨(R u18 Z981 18),(R Z2116 u97 97),Z3489,(R u18 Z981 18)⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1319 82),Z2363,Z3906⟩,⟨Z542,Z1606,(R Z2749 u119 119),Z4067⟩,⟨Z761,(R u104 (R u98 Z1944 98) 104),Z3071,Z761⟩,⟨Z1058,(R Z2192 u47 47),Z3615,Z1058⟩⟩,⟨⟨Z309,Z1438,Z2435,(R (R Z3944 u27 27) u91 91)⟩,⟨Z600,Z1763,(R Z2804 u114 114),Z4120⟩,⟨Z792,(R u104 Z2044 104),(R (R Z3201 u61 61) u64 64),Z792⟩,⟨(R u82 Z1113 82),Z2233,Z3719,(R u82 Z1113 82)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1205,(R (R Z2299 u47 47) u61 61),Z3810⟩,⟨(R u104 Z383 104),Z1504,(R (R Z2641 u119 119) u123 123),(R (R Z4017 u27 27) u91 91)⟩,⟨Z651,(R u104 (R u98 Z1838 98) 104),Z2912,Z4163⟩,⟨Z824,Z2093,Z3341,Z824⟩⟩,⟨⟨(R u1 Z200 1),Z1235,Z2339,Z3874⟩,⟨(R u65 Z450 65),Z1542,(R Z2696 u114 114),(R (R Z4048 u27 27) u91 91)⟩,⟨Z716,(R Z1899 u97 97),Z2994,Z716⟩,⟨(R u82 Z998 82),(R u98 Z2148 98),Z3521,(R u82 Z998 82)⟩⟩,⟨⟨Z244,(R u82 Z1329 82),Z2368,Z3916⟩,⟨Z551,(R u95 Z1634 95),Z2753,Z4074⟩,⟨Z778,(R u55 Z1974 55),(R (R Z3096 u59 59) u64 64),Z778⟩,⟨(R Z1070 u81 81),Z2200,Z3620,(R Z1070 u81 81)⟩⟩,⟨⟨Z323,(R Z1442 u91 91),(R (R (R Z2460 u40 40) u47 47) u64 64),Z3951⟩,⟨Z613,Z1780,(R u63 (R u55 Z2814 55) 63),Z4128⟩,⟨Z796,(R u104 Z2051 104),Z3223,Z796⟩,⟨(R u82 Z1120 82),Z2252,Z3733,(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1217,Z2309,Z3830⟩,⟨(R u104 Z398 104),Z1516,Z2647,Z4029⟩,⟨Z659,Z1852,(R (R Z2938 u59 59) u61 61),Z659⟩,⟨(R u82 Z907 82),Z2100,Z3424,(R u82 Z907 82)⟩⟩,⟨⟨(R u1 Z212 1),Z1268,Z2351,Z3879⟩,⟨Z498,Z1548,(R u55 Z2703 55),Z4054⟩,⟨Z721,(R u34 Z1910 34),Z3001,Z721⟩,⟨(R u82 Z1009 82),(R u98 Z2157 98),Z3559,(R u82 Z1009 82)⟩⟩,⟨⟨Z287,Z1407,Z2374,Z3924⟩,⟨(R Z562 u91 91),(R Z1658 u128 128),Z2782,Z4104⟩,⟨Z782,(R u104 Z1988 104),(R (R Z3119 u123 123) u128 128),Z782⟩,⟨(R u18 Z1082 18),(R (R Z2219 u111 111) u123 123),Z3641,(R u18 Z1082 18)⟩⟩,⟨⟨Z331,(R (R Z1471 u31 31) u61 61),(R (R Z2484 u111 111) u128 128),Z3959⟩,⟨Z617,Z1792,(R u63 (R u55 Z2821 55) 63),Z4135⟩,⟨Z807,(R u104 Z2055 104),(R (R Z3227 u125 125) u128 128),Z807⟩,⟨(R u55 Z1139 55),Z2256,Z3741,(R u55 Z1139 55)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1225,(R (R Z2326 u111 111) u125 125),Z3847⟩,⟨(R u1 Z417 1),Z1533,(R Z2670 u50 50),(R (R Z4038 u27 27) u91 91)⟩,⟨Z665,Z1881,(R (R Z2959 u123 123) u125 125),Z665⟩,⟨Z962,Z2109,Z3463,Z962⟩⟩,⟨⟨(R u65 Z226 65),(R u18 Z1290 18),Z2358,Z3897⟩,⟨Z525,(R u127 (R u95 Z1594 95) 127),Z2736,Z4060⟩,⟨(R (R Z747 u31 31) u47 47),(R u98 Z1936 98),(R Z3013 u114 114),(R (R Z747 u31 31) u47 47)⟩,⟨Z1023,(R u98 Z2163 98),Z3595,Z1023⟩⟩,⟨⟨Z300,Z1432,Z2378,Z3934⟩,⟨Z594,(R u98 Z1736 98),Z2789,Z4110⟩,⟨Z786,(R u104 Z2040 104),Z3177,Z786⟩,⟨(R u18 Z1095 18),Z2224,Z3684,(R u18 Z1095 18)⟩⟩,⟨⟨Z342,Z1479,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3969⟩,⟨Z628,Z1799,Z2859,Z4140⟩,⟨Z815,(R u104 Z2059 104),Z3321,Z815⟩,⟨(R Z1178 u119 119),Z2262,Z3758,(R Z1178 u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1197,Z2270,Z3764⟩,⟨Z353,Z1501,Z2623,Z3977⟩,⟨Z645,(R u98 Z1828 98),(R u104 Z2901 104),Z4158⟩,⟨Z821,Z2083,Z3328,Z821⟩⟩,⟨⟨Z184,Z1230,Z2333,Z3866⟩,⟨(R u65 Z446 65),Z1539,Z2682,(R (R Z4045 u27 27) u91 91)⟩,⟨Z702,Z1893,Z2966,Z702⟩,⟨(R u18 Z984 18),Z2117,Z3491,(R u18 Z984 18)⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1322 82),Z2364,Z3908⟩,⟨Z543,(R (R Z1629 u31 31) u64 64),(R (R Z2750 u119 119) u125 125),Z4069⟩,⟨(R u95 Z762 95),(R u98 Z1948 98),(R (R Z3092 u59 59) u64 64),(R u95 Z762 95)⟩,⟨Z1064,(R (R Z2193 u47 47) u59 59),Z3616,Z1064⟩⟩,⟨⟨Z315,Z1439,(R (R (R Z2456 u40 40) u47 47) u64 64),Z3945⟩,⟨Z605,(R Z1769 u33 33),(R Z2805 u114 114),Z4122⟩,⟨Z793,(R u104 Z2045 104),Z3220,Z793⟩,⟨(R u82 Z1114 82),Z2240,Z3721,(R u82 Z1114 82)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z1211,(R (R Z2300 u47 47) u61 61),Z3813⟩,⟨(R u104 Z386 104),Z1510,(R (R Z2642 u119 119) u123 123),Z4022⟩,⟨Z652,(R u98 Z1839 98),Z2922,Z4164⟩,⟨Z827,Z2094,Z3385,Z827⟩⟩,⟨⟨(R u1 Z206 1),Z1242,Z2341,Z3875⟩,⟨(R u65 Z452 65),Z1545,(R Z2697 u114 114),(R (R Z4049 u27 27) u91 91)⟩,⟨Z718,(R Z1900 u97 97),Z2995,Z718⟩,⟨(R u82 Z1000 82),(R u98 Z2151 98),Z3525,(R u82 Z1000 82)⟩⟩,⟨⟨Z247,(R u82 Z1332 82),Z2369,Z3917⟩,⟨Z556,(R u95 Z1635 95),Z2755,Z4075⟩,⟨Z779,(R u55 Z1977 55),Z3111,Z779⟩,⟨(R Z1071 u81 81),Z2205,Z3635,(R Z1071 u81 81)⟩⟩,⟨⟨Z328,Z1447,(R (R Z2461 u40 40) u64 64),Z3952⟩,⟨Z614,Z1789,(R u63 (R u55 Z2815 55) 63),Z4129⟩,⟨Z797,(R u104 Z2052 104),(R (R Z3224 u125 125) u128 128),Z797⟩,⟨(R u82 Z1121 82),Z2253,Z3735,(R u82 Z1121 82)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1218,Z2320,Z3833⟩,⟨(R u104 Z399 104),Z1519,Z2652,Z4030⟩,⟨Z660,Z1866,Z2946,Z660⟩,⟨(R u82 Z910 82),Z2102,Z3452,(R u82 Z910 82)⟩⟩,⟨⟨(R u1 Z213 1),Z1271,Z2355,Z3881⟩,⟨(R Z510 u66 66),(R u127 (R u95 Z1583 95) 127),(R u55 Z2704 55),Z4055⟩,⟨Z722,(R u34 Z1911 34),Z3003,Z722⟩,⟨(R u82 Z1010 82),(R u98 Z2158 98),Z3582,(R u82 Z1010 82)⟩⟩,⟨⟨Z288,Z1412,Z2375,Z3925⟩,⟨(R Z563 u91 91),(R u34 Z1719 34),Z2783,Z4105⟩,⟨Z783,(R u104 Z1991 104),(R (R Z3120 u123 123) u128 128),Z783⟩,⟨(R u18 Z1083 18),(R (R Z2221 u111 111) u123 123),Z3651,(R u18 Z1083 18)⟩⟩,⟨⟨Z333,(R (R Z1473 u31 31) u61 61),Z2488,Z3960⟩,⟨Z618,(R Z1794 u97 97),(R u63 (R u55 Z2823 55) 63),Z4136⟩,⟨Z808,(R u104 Z2056 104),Z3317,Z808⟩,⟨(R u55 Z1145 55),Z2257,Z3745,(R u55 Z1145 55)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1226,(R (R Z2328 u111 111) u125 125),Z3854⟩,⟨(R u1 Z421 1),Z1534,Z2678,(R (R Z4039 u27 27) u91 91)⟩,⟨Z670,Z1886,(R (R Z2960 u123 123) u125 125),Z670⟩,⟨(R (R Z964 u81 81) u91 91),(R Z2112 u97 97),Z3465,(R (R Z964 u81 81) u91 91)⟩⟩,⟨⟨(R u65 Z227 65),(R u18 Z1297 18),Z2359,(R (R Z3901 u27 27) u91 91)⟩,⟨Z530,(R u127 (R u95 Z1595 95) 127),Z2745,Z4061⟩,⟨(R (R Z748 u31 31) u47 47),(R u98 Z1937 98),(R Z3015 u114 114),(R (R Z748 u31 31) u47 47)⟩,⟨Z1038,Z2166,Z3596,Z1038⟩⟩,⟨⟨Z302,Z1433,Z2379,Z3936⟩,⟨Z595,(R u98 Z1739 98),Z2793,Z4112⟩,⟨Z787,(R u104 Z2041 104),(R (R Z3198 u61 61) u64 64),Z787⟩,⟨(R u82 Z1103 82),Z2228,Z3703,(R u82 Z1103 82)⟩⟩,⟨⟨Z344,(R u95 Z1484 95),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3971⟩,⟨Z630,(R u34 Z1802 34),(R u55 Z2860 55),Z4153⟩,⟨Z816,(R u104 Z2060 104),Z3323,Z816⟩,⟨Z1182,Z2265,Z3759,Z1182⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1199,Z2276,Z3773⟩,⟨(R Z377 u40 40),Z1502,Z2624,Z3979⟩,⟨Z646,(R u104 (R u98 Z1836 98) 104),(R u104 Z2904 104),Z4160⟩,⟨Z822,(R Z2086 u33 33),Z3337,Z822⟩⟩,⟨⟨Z185,Z1231,Z2337,Z3868⟩,⟨(R u65 Z447 65),Z1540,Z2690,(R (R Z4046 u27 27) u91 91)⟩,⟨Z705,Z1894,(R Z2991 u50 50),Z705⟩,⟨(R u18 Z985 18),(R u34 Z2128 34),Z3495,(R u18 Z985 18)⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1323 82),Z2365,Z3909⟩,⟨Z545,(R (R Z1630 u31 31) u64 64),(R Z2751 u125 125),Z4070⟩,⟨(R Z772 u111 111),Z1958,(R (R Z3093 u59 59) u64 64),(R Z772 u111 111)⟩,⟨Z1065,(R (R Z2195 u47 47) u59 59),Z3618,Z1065⟩⟩,⟨⟨Z318,Z1440,(R (R Z2458 u47 47) u64 64),Z3946⟩,⟨Z607,Z1777,(R u63 (R u55 Z2808 55) 63),Z4124⟩,⟨Z794,(R u104 Z2046 104),Z3221,Z794⟩,⟨(R u82 Z1115 82),Z2242,Z3722,(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1212,(R (R Z2302 u47 47) u61 61),Z3816⟩,⟨Z391,Z1513,(R (R Z2645 u119 119) u123 123),Z4025⟩,⟨Z653,(R u98 Z1840 98),(R (R Z2933 u59 59) u61 61),Z4167⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2096,Z3397,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩⟩,⟨⟨(R u1 Z207 1),Z1254,Z2343,Z3876⟩,⟨Z486,Z1546,(R Z2699 u114 114),Z4050⟩,⟨Z719,(R Z1901 u97 97),Z2997,Z719⟩,⟨(R u82 Z1007 82),(R u98 Z2152 98),Z3546,(R u82 Z1007 82)⟩⟩,⟨⟨Z262,Z1337,Z2370,Z3919⟩,⟨(R Z559 u91 91),(R u95 Z1637 95),(R Z2776 u50 50),Z4077⟩,⟨Z780,(R (R Z1980 u40 40) u47 47),Z3112,Z780⟩,⟨(R Z1074 u81 81),Z2211,Z3637,(R Z1074 u81 81)⟩⟩,⟨⟨Z329,(R (R Z1469 u31 31) u61 61),(R u104 Z2472 104),Z3955⟩,⟨Z615,Z1790,(R u63 (R u55 Z2817 55) 63),Z4131⟩,⟨Z804,(R u104 Z2053 104),(R (R Z3225 u125 125) u128 128),Z804⟩,⟨Z1129,Z2254,Z3737,Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1222,(R (R Z2323 u111 111) u125 125),Z3835⟩,⟨Z400,Z1520,Z2655,(R (R Z4034 u27 27) u91 91)⟩,⟨Z663,(R Z1875 u33 33),Z2948,Z663⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2103,Z3460,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩⟩,⟨⟨(R u65 Z221 65),Z1280,Z2356,Z3895⟩,⟨Z512,(R u127 (R u95 Z1588 95) 127),(R u55 Z2716 55),Z4056⟩,⟨Z723,(R u34 Z1922 34),Z3004,Z723⟩,⟨(R u82 Z1011 82),(R u98 Z2160 98),Z3589,(R u82 Z1011 82)⟩⟩,⟨⟨(R Z296 u66 66),Z1413,Z2376,Z3929⟩,⟨(R Z564 u91 91),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2787,Z4108⟩,⟨Z784,(R (R Z2010 u111 111) u119 119),(R (R Z3122 u123 123) u128 128),Z784⟩,⟨(R u18 Z1089 18),(R (R Z2222 u111 111) u123 123),Z3666,(R u18 Z1089 18)⟩⟩,⟨⟨Z336,(R u95 Z1474 95),(R (R (R Z2511 u17 17) u33 33) u50 50),(R (R Z3964 u27 27) u91 91)⟩,⟨Z621,(R Z1795 u97 97),(R u63 (R u55 Z2824 55) 63),Z4137⟩,⟨Z811,(R u104 Z2057 104),Z3318,Z811⟩,⟨(R u95 Z1157 95),Z2258,Z3746,(R u95 Z1157 95)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1227,Z2329,Z3858⟩,⟨(R u1 Z423 1),Z1535,Z2679,(R (R Z4040 u27 27) u91 91)⟩,⟨Z671,Z1887,(R (R Z2961 u123 123) u125 125),Z671⟩,⟨(R (R Z967 u81 81) u91 91),(R Z2114 u97 97),Z3467,(R (R Z967 u81 81) u91 91)⟩⟩,⟨⟨(R u65 Z231 65),(R u18 Z1303 18),Z2361,Z3902⟩,⟨(R Z536 u27 27),(R u127 (R u95 Z1599 95) 127),(R (R Z2747 u119 119) u125 125),Z4063⟩,⟨(R (R Z749 u31 31) u47 47),(R u104 (R u98 Z1942 98) 104),(R Z3016 u114 114),(R (R Z749 u31 31) u47 47)⟩,⟨(R Z1046 u17 17),Z2170,Z3613,(R Z1046 u17 17)⟩⟩,⟨⟨Z305,Z1436,Z2380,Z3938⟩,⟨Z597,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2794,Z4115⟩,⟨Z789,(R u104 Z2042 104),(R (R Z3199 u61 61) u64 64),Z789⟩,⟨(R u82 Z1107 82),Z2229,Z3716,(R u82 Z1107 82)⟩⟩,⟨⟨Z345,(R u95 Z1485 95),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3972⟩,⟨Z632,(R u34 Z1813 34),(R u55 Z2863 55),Z4154⟩,⟨Z818,(R u104 Z2063 104),Z3324,Z818⟩,⟨Z1184,Z2266,Z3760,Z1184⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1202,(R (R Z2297 u47 47) u61 61),Z3799⟩,⟨(R Z378 u40 40),Z1503,Z2636,Z3980⟩,⟨Z650,(R u104 (R u98 Z1837 98) 104),(R (R Z2907 u119 119) u128 128),Z4161⟩,⟨Z823,Z2091,Z3339,Z823⟩⟩,⟨⟨(R Z190 u66 66),Z1234,Z2338,Z3873⟩,⟨(R u65 Z449 65),Z1541,Z2691,(R (R Z4047 u27 27) u91 91)⟩,⟨Z714,Z1898,Z2992,Z714⟩,⟨(R u82 Z997 82),(R u98 Z2145 98),Z3496,(R u82 Z997 82)⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1325 82),Z2367,Z3912⟩,⟨Z547,(R (R Z1631 u31 31) u64 64),(R (R Z2752 u119 119) u125 125),Z4073⟩,⟨Z777,(R u55 Z1970 55),(R (R Z3094 u59 59) u64 64),Z777⟩,⟨Z1069,Z2198,Z3619,Z1069⟩⟩,⟨⟨Z320,(R Z1441 u91 91),(R (R (R Z2459 u40 40) u47 47) u64 64),Z3949⟩,⟨Z612,Z1778,(R u63 (R u55 Z2811 55) 63),Z4127⟩,⟨Z795,(R u104 Z2047 104),Z3222,Z795⟩,⟨(R u82 Z1119 82),Z2250,Z3724,(R u82 Z1119 82)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1215,Z2307,Z3823⟩,⟨(R u104 Z395 104),Z1515,(R (R Z2646 u119 119) u123 123),Z4028⟩,⟨Z654,(R u98 Z1841 98),(R (R Z2934 u59 59) u61 61),Z654⟩,⟨(R u82 Z906 82),Z2097,Z3399,(R u82 Z906 82)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1259 u17 17) u27 27),Z2345,Z3878⟩,⟨Z497,Z1547,Z2700,Z4053⟩,⟨Z720,(R Z1903 u97 97),Z2998,Z720⟩,⟨(R u82 Z1008 82),(R u98 Z2154 98),Z3553,(R u82 Z1008 82)⟩⟩,⟨⟨Z275,Z1394,Z2371,(R (R Z3923 u27 27) u91 91)⟩,⟨(R Z561 u91 91),(R u95 Z1640 95),Z2781,Z4078⟩,⟨Z781,(R u104 Z1985 104),(R (R Z3118 u123 123) u128 128),Z781⟩,⟨(R u18 Z1077 18),(R (R Z2217 u111 111) u123 123),Z3639,(R u18 Z1077 18)⟩⟩,⟨⟨Z330,(R (R Z1470 u31 31) u61 61),(R u104 Z2476 104),Z3956⟩,⟨Z616,Z1791,(R u63 (R u55 Z2820 55) 63),Z4132⟩,⟨Z805,(R u104 Z2054 104),(R (R Z3226 u125 125) u128 128),Z805⟩,⟨(R u55 Z1133 55),Z2255,Z3739,(R u55 Z1133 55)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1223,(R (R Z2325 u111 111) u125 125),Z3840⟩,⟨Z406,Z1532,Z2656,(R (R Z4035 u27 27) u91 91)⟩,⟨Z664,Z1880,Z2958,Z664⟩,⟨Z950,Z2106,Z3462,Z950⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1282 u81 81) u91 91),Z2357,Z3896⟩,⟨Z519,(R u127 (R u95 Z1589 95) 127),Z2732,Z4059⟩,⟨Z724,(R u104 (R u98 Z1932 98) 104),Z3010,Z724⟩,⟨(R u82 Z1012 82),(R u98 Z2161 98),Z3591,(R u82 Z1012 82)⟩⟩,⟨⟨(R Z299 u66 66),(R Z1415 u27 27),Z2377,Z3931⟩,⟨Z593,(R u98 Z1735 98),Z2788,Z4109⟩,⟨Z785,(R u104 Z2039 104),(R Z3123 u128 128),Z785⟩,⟨(R u18 Z1094 18),Z2223,Z3670,(R u18 Z1094 18)⟩⟩,⟨⟨Z341,Z1478,Z2525,Z3966⟩,⟨Z622,(R Z1796 u97 97),(R u63 (R u55 Z2826 55) 63),Z4139⟩,⟨Z814,(R u104 Z2058 104),Z3319,Z814⟩,⟨(R u95 Z1166 95),Z2261,Z3756,(R u95 Z1166 95)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1228,Z2331,Z3860⟩,⟨(R u1 Z426 1),Z1536,Z2680,(R (R Z4041 u27 27) u91 91)⟩,⟨Z695,Z1888,(R (R Z2964 u123 123) u125 125),Z695⟩,⟨(R (R Z969 u81 81) u91 91),(R Z2115 u97 97),Z3488,(R (R Z969 u81 81) u91 91)⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1316 82),Z2362,Z3903⟩,⟨Z539,(R u95 (R Z1600 u91 91) 95),(R (R Z2748 u119 119) u125 125),Z4064⟩,⟨(R u95 Z756 95),(R u104 (R u98 Z1943 98) 104),(R Z3017 u114 114),(R u95 Z756 95)⟩,⟨Z1053,(R (R Z2191 u47 47) u59 59),Z3614,Z1053⟩⟩,⟨⟨Z308,Z1437,Z2381,Z3940⟩,⟨Z599,Z1746,(R Z2802 u114 114),Z4118⟩,⟨Z791,(R u104 Z2043 104),(R (R Z3200 u61 61) u64 64),Z791⟩,⟨(R u82 Z1109 82),Z2230,Z3718,(R u82 Z1109 82)⟩⟩,⟨⟨Z350,(R Z1498 u125 125),Z2594,Z3975⟩,⟨Z633,(R u104 (R u98 Z1826 98) 104),(R u55 Z2866 55),Z4156⟩,⟨Z819,Z2064,Z3325,Z819⟩,⟨Z1190,Z2267,Z3762,Z1190⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
