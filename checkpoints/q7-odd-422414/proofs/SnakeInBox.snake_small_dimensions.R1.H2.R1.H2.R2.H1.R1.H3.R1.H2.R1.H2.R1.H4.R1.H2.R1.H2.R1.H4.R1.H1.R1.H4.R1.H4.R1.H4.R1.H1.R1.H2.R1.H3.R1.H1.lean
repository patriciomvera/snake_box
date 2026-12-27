import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1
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
private def s2574720 : Store4 := (node (node (node (node (node (lf 155655) (lf 3825541159) (lf 120410953375891) (lf 3162451)) (node (lf 783713206245908618) (lf 132503030849705) (lf 139103322218653) (lf 138548666662936)) (node (lf 101715094446217) (lf 1548349) (lf 110016382146554406048989228) (lf 105565599039546)) (node (lf 53328528793629) (lf 5973286983) (lf 139104664527069) (lf 53328528793629))) (node (node (lf 13355786375) (lf 58827026571307) (lf 1098999269653364884) (lf 3359083)) (node (lf 7674638256168252850316) (lf 133603213615283) (lf 15101296800) (lf 10940039198)) (node (lf 85231410240267290920763402) (lf 139101174472877) (lf 1657386792259289136) (lf 12885729344)) (node (lf 53330676293649) (lf 129206375243915) (lf 3383707) (lf 53330676293649))) (node (node (lf 2885902347) (lf 12685025453) (lf 1558296054712647706) (lf 3391869)) (node (lf 14161436819) (lf 12685058197) (lf 1892455) (lf 1335350)) (node (lf 8043618171440365453450) (lf 1441187618913452064) (lf 2007157) (lf 16913031292)) (node (lf 123708011454609) (lf 15906611405) (lf 3162407) (lf 123708011454609))) (node (node (lf 112710479126669) (lf 11745419407) (lf 68725987057749) (lf 123154966773776)) (node (lf 30238650327047) (lf 66524816023577) (lf 1049465172316979368) (lf 11677925422)) (node (lf 8117288054694580748428) (lf 1646787) (lf 942135) (lf 15436914790)) (node (lf 1482921) (lf 132505178579089) (lf 3350935) (lf 1482921)))) (node (node (node (lf 1335431) (lf 7046766601) (lf 8929206032956583854226) (lf 3391835)) (node (lf 82209907429036952849072140) (lf 132504104607917) (lf 8265136760400524181660) (lf 102265050841116)) (node (lf 828746454143238280) (lf 68723839311931) (lf 139104127639757) (lf 123157785346106)) (node (lf 35736342749201) (lf 5973286921) (lf 139104597278908) (lf 35736342749201))) (node (node (lf 11208417415) (lf 58827831861259) (lf 14430126278) (lf 3539307)) (node (lf 1543675923) (lf 4094074931) (lf 106994141352965631956762658) (lf 10603749406)) (node (lf 102814874558611) (lf 7084401006900703232156) (lf 132506990739664) (lf 131954281152576)) (node (lf 88521357598865) (lf 1053954476615417994) (lf 3244315) (lf 88521357598865))) (node (node (lf 10403045515) (lf 15906349229) (lf 121510733439131) (lf 3539325)) (node (lf 99516339658901) (lf 3825655859) (lf 128108608413863) (lf 1597603)) (node (lf 85837127663781805736280076) (lf 12953559201) (lf 139104664576213) (lf 15369715802)) (node (lf 417827) (lf 183623811121166) (lf 3408175) (lf 417827))) (node (node (lf 1171471) (lf 35737416622121) (lf 123709890977997) (lf 9664659472)) (node (lf 118207768879251) (lf 105565532881064) (lf 1630362445917470794) (lf 1597494)) (node (lf 1302559) (lf 1876169) (lf 8121131097) (lf 16242221170)) (node (lf 1876149) (lf 132506252353681) (lf 3506497) (lf 1876149)))) (node (node (node (lf 1597579) (lf 15637749927) (lf 5973385237) (lf 3318163)) (node (lf 97316511015049) (lf 132503030800529) (lf 1843297) (lf 123155772080156)) (node (lf 32437673631771) (lf 68723839311925) (lf 8855504637150434525356) (lf 131953878499386)) (node (lf 35736342732825) (lf 13490512009) (lf 3195139) (lf 35736342732825))) (node (node (lf 110511187370119) (lf 8633913991695816810658) (lf 118211594469526) (lf 3482023)) (node (lf 5570256915) (lf 7852236853) (lf 827491) (lf 123155906297886)) (node (lf 120409073885339) (lf 1581215) (lf 1085497268139327664) (lf 14631329882)) (node (lf 106113677893785) (lf 6241755149) (lf 3408159) (lf 106113677893785))) (node (node (lf 13624369291) (lf 1360113478899417126) (lf 120960977551514) (lf 86871082516496)) (node (lf 954862087519248530) (lf 3691405335) (lf 127008761233574) (lf 15436374118)) (node (lf 121506572230805) (lf 581699) (lf 1103514964915290292) (lf 14630715482)) (node (lf 1466531) (lf 6510223433) (lf 3162419) (lf 1466531))) (node (node (lf 2080514063) (lf 35737416605713) (lf 121510733455517) (lf 10200989720)) (node (lf 118208171532435) (lf 1414163272303001626) (lf 130307900334251) (lf 827446)) (node (lf 1288046537603203086) (lf 1026937276964864194) (lf 8120901689) (lf 15436021862)) (node (lf 56628540203047) (lf 1080987069898621072) (lf 3195205) (lf 56628540203047)))) (node (node (node (lf 1543626759) (lf 12416524425) (lf 14295916693) (lf 3514795)) (node (lf 114910844559497) (lf 8855234388183685070992) (lf 1585320401054597152) (lf 131951865233436)) (node (lf 50029859659795) (lf 139100906021021) (lf 62129722499121) (lf 13087801408)) (node (lf 53330676293661) (lf 1044949476249747592) (lf 3350935) (lf 53330676293661))) (node (node (lf 900812294115631238) (lf 7315234829) (lf 53332287234073) (lf 3252619)) (node (lf 12013723795) (lf 16443154611) (lf 1876195) (lf 133051511095326)) (node (lf 120409073868939) (lf 105565599940766) (lf 134156727894226) (lf 15704342595)) (node (lf 123708011454621) (lf 13758980237) (lf 3178789) (lf 123708011454621))) (node (node (lf 86321394720907) (lf 97318524510375) (lf 53332555817037) (lf 102264245534736)) (node (lf 30238650343447) (lf 66524816023607) (lf 108807751456828358694338600) (lf 16912769148)) (node (lf 103914386137229) (lf 1663171) (lf 991319) (lf 128657893703776)) (node (lf 1384611) (lf 62128917192781) (lf 3359035) (lf 1384611))) (node (node (lf 3154370575) (lf 62126769446929) (lf 139103322218709) (lf 117657945423896)) (node (lf 1253401) (lf 12685107355) (lf 129758144315562) (lf 16107044918)) (node (lf 1318945) (lf 118210990497927) (lf 1711436585663037532) (lf 138554572243056)) (node (lf 127005338427527) (lf 133605092925651) (lf 3359055) (lf 127005338427527))))) (node (node (node (node (lf 9518817198302440800262) (lf 3825606697) (lf 133605092909203) (lf 3342675)) (node (lf 783713206245908614) (lf 132504104607919) (lf 139103053717661) (lf 86871887822876)) (node (lf 6789122479188201341064) (lf 35738222026805) (lf 139104396091627) (lf 12482797626)) (node (lf 18144022437905) (lf 7047028807) (lf 139104664395965) (lf 18144022437905))) (node (node (lf 10134610055) (lf 58827831877675) (lf 1761367) (lf 3391851)) (node (lf 7674638256168252850312) (lf 133603213598867) (lf 123709823778976) (lf 10603642910)) (node (lf 87421711769747) (lf 139101174472861) (lf 132507057856721) (lf 15369502784)) (node (lf 88521357631641) (lf 129207314768011) (lf 3490065) (lf 88521357631641))) (node (node (lf 10403029131) (lf 11879686285) (lf 1558296054712582170) (lf 3416479)) (node (lf 7748434236364146507923) (lf 16443220149) (lf 6913024071) (lf 12482723875)) (node (lf 8043618172539877081226) (lf 1441187618913386528) (lf 68727597867123) (lf 126458199326806)) (node (lf 8265006124671624741008) (lf 8707854109071898132620) (lf 3211559) (lf 8265006124671624741008))) (node (node (lf 112711552966797) (lf 792729753094504590) (lf 68725987057741) (lf 15369109520)) (node (lf 47832447049751) (lf 94300641405253634983526424) (lf 1080992018976014504) (lf 12482723894)) (node (lf 8117414157133615939732) (lf 1745091) (lf 843863) (lf 15704342629)) (node (lf 1876137) (lf 132506252353737) (lf 3375425) (lf 1876137)))) (node (node (node (lf 1597575) (lf 11879653543) (lf 5973385299) (lf 3473755)) (node (lf 82209907429036952849072136) (lf 132503030833297) (lf 9298167940976811344028) (lf 105563585773596)) (node (lf 828750302635278472) (lf 68723570860085) (lf 139104127639725) (lf 12483076154)) (node (lf 53328528793617) (lf 7047028745) (lf 139104060407996) (lf 53328528793617))) (node (node (lf 13355901063) (lf 129204361715851) (lf 118211594469526) (lf 3309933)) (node (lf 1812127763) (lf 7852171315) (lf 133606435250403) (lf 13087522846)) (node (lf 120407060603027) (lf 9298023808194401697964) (lf 132506990739632) (lf 12885884992)) (node (lf 123705863954585) (lf 7315529805) (lf 3391773) (lf 123705863954585))) (node (node (lf 11476787339) (lf 15906218125) (lf 120960977617098) (lf 3383707)) (node (lf 117108525703317) (lf 3825655847) (lf 127558852821190) (lf 14631067738)) (node (lf 121506840682651) (lf 12953526449) (lf 139104664576181) (lf 126458467762266)) (node (lf 811043) (lf 183623408467982) (lf 3457327) (lf 811043))) (node (node (lf 17043571204103) (lf 35737416622097) (lf 139103322218715) (lf 138548129792016)) (node (lf 87421443301511) (lf 1531963) (lf 1630362445917470762) (lf 14362001462)) (node (lf 1288047087694594070) (lf 1745101) (lf 8121131065) (lf 983141)) (node (lf 1026919682631073954) (lf 1008921229187940496) (lf 3522881) (lf 1026919682631073954)))) (node (node (node (lf 1335443) (lf 12416589993) (lf 7852433429) (lf 3375457)) (node (lf 114910844559503) (lf 132504104607889) (lf 1585320401323098192) (lf 10469810204)) (node (lf 50029859676187) (lf 68723839311917) (lf 9298226494919463764140) (lf 12483231802)) (node (lf 53328528777241) (lf 15638077641) (lf 3227907) (lf 53328528777241))) (node (node (lf 92919001391241) (lf 4094009387) (lf 66526963769431) (lf 3506545)) (node (lf 5570453523) (lf 93091568025198314593337364) (lf 860261) (lf 15369224222)) (node (lf 120407194820755) (lf 1532079) (lf 1990771) (lf 15033983072)) (node (lf 123705863938201) (lf 14027432139) (lf 3473695) (lf 123705863938201))) (node (node (lf 13624500363) (lf 1360113478899417102) (lf 120410617757850) (lf 10939924496)) (node (lf 1237015) (lf 3691307031) (lf 1908841) (lf 15704809578)) (node (lf 121508719730843) (lf 680003) (lf 1135041811574325428) (lf 138553095848026)) (node (lf 1859747) (lf 7584096337) (lf 3309875) (lf 1859747))) (node (node (lf 3154255887) (lf 62126769446957) (lf 139103053766861) (lf 102264782405656)) (node (lf 118208171532423) (lf 1414163272302936090) (lf 130307900137643) (lf 1876022)) (node (lf 10805829783) (lf 1630279) (lf 66528306077785) (lf 15704457322)) (node (lf 88859811120682653817520134) (lf 1728595) (lf 3293509) (lf 88859811120682653817520134)))) (node (node (node (lf 2617434119) (lf 15637881001) (lf 16443482325) (lf 3539297)) (node (lf 6493974569610265067656) (lf 1466419) (lf 123709890896033) (lf 10469965852)) (node (lf 32437673615371) (lf 106115557138589) (lf 1657386792527921232) (lf 117660629778496)) (node (lf 35736342700049) (lf 1663051) (lf 3482023) (lf 35736342700049))) (node (node (lf 900812294652502150) (lf 11879686315) (lf 66526963769369) (lf 3187075)) (node (lf 14161207443) (lf 12685090997) (lf 1908965) (lf 10604183582)) (node (lf 6862900449933387776138) (lf 1581121) (lf 134156727894194) (lf 15705071722)) (node (lf 106113677861009) (lf 14832771277) (lf 3195173) (lf 106113677861009))) (node (node (lf 95118293049483) (lf 11879702699) (lf 68725987057755) (lf 105562780467216)) (node (lf 47830836387863) (lf 66524279136281) (lf 132506789404873) (lf 11677384750)) (node (lf 121506572181645) (lf 1728707) (lf 991287) (lf 131956428636256)) (node (lf 1417379) (lf 62128917192721) (lf 3391803) (lf 1417379))) (node (node (lf 87420906365067) (lf 106114751783085) (lf 123709890928797) (lf 119856968712216)) (node (lf 84122774184073) (lf 12550824107) (lf 129207784521898) (lf 16241279030)) (node (lf 18144022470681) (lf 127008023044231) (lf 1711436585663037500) (lf 16241328242)) (node (lf 783718705347707014) (lf 118211795902611) (lf 3408207) (lf 783718705347707014))))) (node (node (node (node (lf 1138823) (lf 7046832169) (lf 133605361344659) (lf 3211609)) (node (lf 783713206178758790) (lf 132503030849681) (lf 139103053652125) (lf 10940022812)) (node (lf 720660063086346376) (lf 35738222026797) (lf 132507057873101) (lf 13087752250)) (node (lf 35736342749209) (lf 5973352521) (lf 139104597410012) (lf 35736342749209))) (node (node (lf 11208351879) (lf 58827831894059) (lf 5973401683) (lf 3457387)) (node (lf 7674638256168252833928) (lf 837768498751226002) (lf 15101198496) (lf 102265185058846)) (node (lf 87421711769739) (lf 139100905971869) (lf 132507057856689) (lf 126456722931776)) (node (lf 88521357631633) (lf 1053962173263995074) (lf 3522833) (lf 88521357631633))) (node (node (lf 11476770955) (lf 15906250925) (lf 1558295504352788506) (lf 3473789)) (node (lf 1220629) (lf 16443154581) (lf 56631493189671) (lf 12483584058)) (node (lf 1286173) (lf 1441187618644951072) (lf 68727597867061) (lf 14362280022)) (node (lf 319523) (lf 183623811153990) (lf 3326247) (lf 319523))) (node (node (lf 918828891648401546) (lf 1450033) (lf 68725987057693) (lf 128652524994576)) (node (lf 84023517546404981246148614) (lf 106115288703129) (lf 1925227) (lf 12885426230)) (node (lf 8117414157133615939724) (lf 1679561) (lf 843831) (lf 15705350250)) (node (lf 1482925) (lf 123709085524113) (lf 3408193) (lf 1482925)))) (node (node (node (lf 1204363) (lf 12416524455) (lf 6241853525) (lf 3490139)) (node (lf 79724190736521) (lf 106114751733905) (lf 9298167940976811278492) (lf 13087506460)) (node (lf 828750302635262088) (lf 68723570860077) (lf 139104396091597) (lf 15369453626)) (node (lf 53330676293663) (lf 14027399367) (lf 3162371) (lf 53330676293663))) (node (node (lf 13356032135) (lf 129205167022219) (lf 14430126230) (lf 3375473)) (node (lf 3422740499) (lf 4094107701) (lf 8634112179769926238370) (lf 117658348077086)) (node (lf 102814874558603) (lf 1581243) (lf 132506990543024) (lf 138551351017536)) (node (lf 123705863954577) (lf 5436448781) (lf 3490077) (lf 123705863954577))) (node (node (lf 13624270987) (lf 8707709976289488486540) (lf 990912328639266970) (lf 83572547584016)) (node (lf 117110136348821) (lf 3825655831) (lf 127558852821158) (lf 15033720928)) (node (lf 86322065875085) (lf 12953460897) (lf 134706483601589) (lf 128657491050586)) (node (lf 1368227) (lf 1712209) (lf 3506479) (lf 1368227))) (node (node (lf 1140973575) (lf 62126769446959) (lf 123709890977949) (lf 85772107743256)) (node (lf 118208171548823) (lf 33539064422427) (lf 1630362445917274154) (lf 14630469686)) (node (lf 1288047087694594062) (lf 1876173) (lf 8121032793) (lf 1876088)) (node (lf 1368103) (lf 1080978823225868432) (lf 3547567) (lf 1368103)))) (node (node (node (lf 1597587) (lf 11879653513) (lf 14832804051) (lf 3408225)) (node (lf 97316510998665) (lf 7084346957107568115856) (lf 1585320401323098144) (lf 15369207836)) (node (lf 50031738724379) (lf 68723839311901) (lf 9298240007367613317292) (lf 138550948364346)) (node (lf 35736342732817) (lf 14027399305) (lf 3293443) (lf 35736342732817))) (node (node (lf 110511187435657) (lf 4094042157) (lf 53332287332377) (lf 3539313)) (node (lf 10403094675) (lf 12416622771) (lf 893029) (lf 126454441230366)) (node (lf 120407194820747) (lf 1532063) (lf 134706483716307) (lf 1876163)) (node (lf 106113677893777) (lf 14832738507) (lf 3490079) (lf 106113677893777))) (node (node (lf 7453250302387237781643) (lf 1360113478899384334) (lf 1810525) (lf 95667175669776)) (node (lf 17044108140563) (lf 1515577) (lf 66528037642343) (lf 983075)) (node (lf 121506840682637) (lf 811075) (lf 991347) (lf 15369764960)) (node (lf 434221) (lf 6510223377) (lf 3473717) (lf 434221))) (node (node (lf 2080497675) (lf 35737416572945) (lf 121510733389981) (lf 105563317338136)) (node (lf 711652314142883974) (lf 1414162721943142426) (lf 129758144512202) (lf 15435874358)) (node (lf 10671579287) (lf 98531217821732469624815622) (lf 66527500640313) (lf 138554169589866)) (node (lf 127005338443943) (lf 102158438002440724053245970) (lf 3342661) (lf 127005338443943)))) (node (node (node (lf 10134560903) (lf 15637749897) (lf 14832803989) (lf 3342691)) (node (lf 7674566190327676371080) (lf 63225878470707) (lf 15101296848) (lf 138548935098396)) (node (lf 50029859659787) (lf 139101174472885) (lf 1657386792527921200) (lf 119859653066816)) (node (lf 53328528744465) (lf 7181393995) (lf 3514795) (lf 53328528744465))) (node (node (lf 1006739467) (lf 12684992683) (lf 103972048106303450790821912) (lf 3219847)) (node (lf 12013756563) (lf 12416622741) (lf 1941733) (lf 138549069316126)) (node (lf 8043618172539944263826) (lf 11806208974138999439392) (lf 134156727763122) (lf 983107)) (node (lf 123705863905425) (lf 15906513101) (lf 3309861) (lf 123705863905425))) (node (node (lf 112710479093899) (lf 11879702695) (lf 53332555816989) (lf 13087408144)) (node (lf 47832447000599) (lf 35737953542169) (lf 132506789404841) (lf 105564793733166)) (node (lf 121508719730837) (lf 1859779) (lf 942183) (lf 15033368672)) (node (lf 1482915) (lf 132506252353741) (lf 3506491) (lf 1482915))) (node (node (lf 87420906365063) (lf 132503030849709) (lf 139103322218701) (lf 123155503644696)) (node (lf 101715094462613) (lf 12550824091) (lf 1941613) (lf 983094)) (node (lf 18144022470673) (lf 963880284776317062) (lf 1711436585662906428) (lf 16912449656)) (node (lf 1035920284480454790) (lf 133605361361107) (lf 3457359) (lf 1035920284480454790))))) (node (node (node (node (lf 1204359) (lf 7046897705) (lf 8043744303020015894674) (lf 3359067)) (node (lf 1187857) (lf 106114751766673) (lf 9298167940976811344076) (lf 10469425180)) (node (lf 828750302635278484) (lf 35738222026781) (lf 132507057873069) (lf 119859250413626)) (node (lf 53328528793625) (lf 7047159881) (lf 139104597409980) (lf 53328528793625))) (node (node (lf 13355835527) (lf 58827026554891) (lf 118211661586583) (lf 3506539)) (node (lf 1204243) (lf 3825639475) (lf 1859683) (lf 105563719991326)) (node (lf 120407194837147) (lf 139100905906333) (lf 132506789224625) (lf 128655746220096)) (node (lf 123705863954589) (lf 981896882577490058) (lf 3211543) (lf 123705863954589))) (node (node (lf 13624254603) (lf 12684992653) (lf 121510733439179) (lf 3506557)) (node (lf 86321931657363) (lf 9002857885867424759956) (lf 128108608643271) (lf 12886237248)) (node (lf 85837127663781805736280084) (lf 12953559217) (lf 112434528969722038816768052) (lf 123159932829786)) (node (lf 352291) (lf 183623811153934) (lf 3359023) (lf 352291))) (node (node (lf 918828892453732493) (lf 35737416622125) (lf 123709890978005) (lf 131951059927056)) (node (lf 87421443301523) (lf 106115288604825) (lf 59930564976683) (lf 548918)) (node (lf 8117414157133615890572) (lf 1745097) (lf 712759) (lf 16108003440)) (node (lf 1876141) (lf 132505178546321) (lf 3473729) (lf 1876141)))) (node (node (node (lf 1335435) (lf 11342766217) (lf 7852466261) (lf 3539291)) (node (lf 114908697059469) (lf 132504104607913) (lf 9298154428528259072156) (lf 119857237147676)) (node (lf 1269787) (lf 68723570860061) (lf 139104396091565) (lf 128655343566906)) (node (lf 18143888220177) (lf 15638012103) (lf 3187075) (lf 18143888220177))) (node (node (lf 84122371432583) (lf 6862972516324592599178) (lf 14430027926) (lf 3457393)) (node (lf 5570224147) (lf 3825639445) (lf 8929278099347788546210) (lf 119857371365406)) (node (lf 120407060603019) (lf 1581231) (lf 132506722107568) (lf 14362894422)) (node (lf 88521223381137) (lf 7315628109) (lf 3359007) (lf 88521223381137))) (node (node (lf 11476885643) (lf 1433647) (lf 120960977617050) (lf 85771570872336)) (node (lf 954862087250813074) (lf 3691405351) (lf 127558852591782) (lf 1876131)) (node (lf 103914386186389) (lf 869298094524989600) (lf 139104664330421) (lf 131956025983066)) (node (lf 1400995) (lf 6510223437) (lf 3522863) (lf 1400995))) (node (node (lf 25840603766799) (lf 62125695688721) (lf 139103053766869) (lf 86871619387416)) (node (lf 118207768879239) (lf 1414163272303001642) (lf 1630361895557480490) (lf 15033172022)) (node (lf 1288047087694561294) (lf 1876181) (lf 8121032761) (lf 16913309820)) (node (lf 30239724216359) (lf 1080987069898653840) (lf 3178821) (lf 30239724216359)))) (node (node (node (lf 873787397950750854) (lf 15637815465) (lf 16443416787) (lf 3490145)) (node (lf 114910844559501) (lf 8855301943827497320616) (lf 1585320401323032608) (lf 128653330300956)) (node (lf 32437673615379) (lf 106115557187741) (lf 1974385) (lf 12885450816)) (node (lf 53328528777233) (lf 15638012041) (lf 3326211) (lf 53328528777233))) (node (node (lf 110512261243017) (lf 3288702989) (lf 66526963769417) (lf 3309941)) (node (lf 10403111059) (lf 12685058227) (lf 958565) (lf 128653464518686)) (node (lf 120409073868947) (lf 1433759) (lf 134706483585203) (lf 15436636262)) (node (lf 123705863938193) (lf 15906480331) (lf 3522847) (lf 123705863938193))) (node (node (lf 1155085) (lf 1360112928808026126) (lf 53332555817045) (lf 9664118800)) (node (lf 17044108140551) (lf 35737953558553) (lf 66528037642281) (lf 1335416)) (node (lf 121508719763613) (lf 1630403) (lf 991335) (lf 126458870415456)) (node (lf 10773348927599370633250) (lf 7583965201) (lf 3211577) (lf 10773348927599370633250))) (node (node (lf 2080497671) (lf 62126769446953) (lf 139103053766813) (lf 13087473688)) (node (lf 963857191810515078) (lf 12685107379) (lf 129758144512170) (lf 15704342582)) (node (lf 720663361889681550) (lf 127008023060679) (lf 2072701) (lf 16107110512)) (node (lf 127004935774343) (lf 120410953392339) (lf 3162439) (lf 127004935774343)))) (node (node (node (lf 11208302727) (lf 1400875) (lf 16443416725) (lf 3342697)) (node (lf 7674638247921714299016) (lf 92487031301390908245950482) (lf 123709823778976) (lf 10603487262)) (node (lf 50031738740763) (lf 106115557073053) (lf 1657386792527724592) (lf 123158187999296)) (node (lf 53330676293657) (lf 120410282221707) (lf 3547567) (lf 53330676293657))) (node (node (lf 1812062219) (lf 15906218155) (lf 1558296054712647754) (lf 3375485)) (node (lf 14161240211) (lf 16443187381) (lf 2007269) (lf 442403)) (node (lf 8043618172539944263818) (lf 1441187618913452080) (lf 133605831098546) (lf 1597560)) (node (lf 123708011454617) (lf 14027432077) (lf 3326245) (lf 123708011454617))) (node (node (lf 95118293082253) (lf 11745452199) (lf 68725718605853) (lf 119856431841296)) (node (lf 30238650327059) (lf 35737953443865) (lf 128108608430249) (lf 131953073193006)) (node (lf 6936696433977169445004) (lf 11953940565911115726914) (lf 942167) (lf 138553498501216)) (node (lf 1417385) (lf 123709085556881) (lf 3522875) (lf 1417385))) (node (node (lf 783705509597364358) (lf 106114751783081) (lf 123709890863261) (lf 10201530392)) (node (lf 101715094462601) (lf 846779546229620890) (lf 68727060930667) (lf 16912449590)) (node (lf 35736342749213) (lf 1035937878814244998) (lf 1711436585126035516) (lf 35736342749213)) (node (lf 3288670247) (lf 133605361377491) (lf 3490127) (lf 3288670247))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b723bfc3ff0851 0x196a36ec26f04f2 0x195636e865504da 0x16ba36ec3d30789) (w 0x1e062f185af8c96 0x192c2f1478382d6 0x1e1e3c083428f0b 0x17aa3c4c11f02d5)) (q (w 0x16742f445eb8b3e 0x132a3c5c5b5068a 0x192c2e3478d8956 0x1e462d786128f1f) (w 0x192c2ec479382de 0x1e163c285c68bb3 0x18b23cac21109c5 0x167c2db47978c96))) (q (q (w 0x168e30c85a28b6f 0xd123ccc78f0c59 0x18c42d9479b84da 0xd7427a479d8b96) (w 0x3bc217479f86b2 0x1e8e08f816c8f43 0x159c37e47a5831a 0x156c37545598ab2)) (q (w 0x1bd23a2c5590e8a 0x1dc23d3c5570ab6 0x1dc63d386fd0aca 0x19823d3c22504a5) (w 0x14823d4c18d0312 0x18b41a284990aea 0x5a2bac5e30c26 0x17423d5c1d10546)))) (q (q (q (w 0xa7c2dc85d18c76 0xc2419f47ad83ae 0xafe15f85528f5f 0x5ba3d8c38d085d) (w 0xa923d9c18701b2 0x17642f147b5856a 0x190432186148f6f 0x1eee07681048f73)) (q (w 0x17a43dec6190c2d 0xd0c3e0c4970f7f 0x17f631885fc8f87 0x17fa3e2c3e30949) (w 0x125a2ffc5cd0c32 0x190c2f247c78f22 0x192c30347c98c82 0x17723e6c6130f97))) (q (q (w 0x190c2ed47cf8b3a 0x18323e9c5b10fa3 0x1b2c00b47cf8f9e 0x1f2c31f46cb8e62) (w 0x1b643a080168e63 0x1c6436380168fab 0x1b3439980168d8f 0x1c1436280168d9b)) (q (w 0xd7c2cc85f48d8b 0x11e41b847058b7e 0x1efc1a1473388fa 0x172e2cd85ca8faf) (w 0x161a3ecc5e704aa 0x7a425e84bf0652 0x171c12a47db83ce 0x3409e45c78b42))))) (q (q (q (q (w 0x1b3c00b413d827e 0xd6c225413f86e2 0xa6c17846cf86b2 0x14842cf86348fbb) (w 0x1f8605b80f68fbf 0x1c6e38d85670dc9 0x1f8e35185670d59 0x1b0637486c1002d)) (q (w 0xdc23f2c59f0b9d 0x10cc37e47e788e6 0x1902219c6ef0dd6 0x16742da47e98c86) (w 0x1c7c16c875c8b6b 0x17bc1af47eb8dde 0x12f425f85868fdb 0x1dbc36c81ea8fdf))) (q (q (w 0x1a8c2ad86ba8db3 0x75c2cc85be8fe3 0xd7c15785f50b33 0x12e425f853a855f) (w 0xd5c1ad84308b7f 0x1b942ad872a8fe7 0x1fde2ad875c8feb 0x185c24b87f98dde)) (q (w 0x12ac27b459d8b3a 0x1ff632585f88ff7 0x190c30447ff8c26 0x200e2fe85b29003) (w 0x143429648058792 0x7d426e84ce900f 0xc24183869c9013 0x20363c5816e9017)))) (q (q (q (w 0x14e2407c47502c1 0x5ba408c4b9097e 0x10b2409c2550f3a 0x84429743fb87f6) (w 0x166c31748158416 0x1d7c22f8746902f 0xef428a48198d22 0x192c310481b897a)) (q (w 0xc3c11282f28c43 0x207613583448c97 0x26a3ecc7d90689 0xd02022c0450096) (w 0x188431f47c98f92 0x86e10d8398903f 0xbc2410c4bd0a25 0x20961a088238f6e))) (q (q (w 0x16e4413c63b0b19 0x89c414c1d70006 0x1e141a142218442 0x1634001478584a6) (w 0x4cc366458d8b1e 0x176c32185c88267 0xb5c16c867e8b1f 0x1ede3db82f28bb7)) (q (w 0x20ae38982250dc1 0x15fa2cfc59f0bbd 0x14427d45df89fa 0x13427d482d809e) (w 0x140c27b482f8096 0x17e63cb85f89063 0x166e317859b0bcd 0x1f9a2f3c5030b09)))))) (q (q (q (q (q (w 0x18c4312446f88de 0x162c16185848c5f 0xa7614e82f08f2f 0x188a3f3c22509d9) (w 0x13f42c546238c86 0x136c29448338602 0x1e663cc8252906b 0x20de1ac835b08a5)) (q (w 0x18062f7863b0c01 0x9b436f826b0ccd 0x13fc2bf46df849e 0x20ee40f857e9073) (w 0x114a16dc2db0e55 0x13fc28f483d87fe 0x21062348370907f 0x113a421c30f0d15))) (q (q (w 0xe4c24e4845876a 0x14b410b84e0908f 0x10541b844e18a52 0x210623388409093) (w 0x15fa2e7c7df0b9d 0x17ba2d0c5a10c7e 0x17be1af8003104e 0x1f7e2c182c30aa5)) (q (w 0x209e02d831f02bd 0xdc20ecc1d9002d 0xeec250484b87c6 0x1c140eb484d894a) (w 0x12b625c84ac8e0b 0x12323ebc7d70929 0x1262245c48b06d6 0x1864319448d87b6)))) (q (q (q (w 0x21461ff842c909f 0x113c429c41b0a71 0x11b4227485587fa 0x2166037865690af) (w 0x8e4382485b8db6 0x1c1642284528473 0x16c2422c0db02d5 0x1f4c0b6485d8c86)) (q (w 0x217e184818905e2 0x21861c9838d099d 0xea2431c4ab0a71 0x2196227844b00a2) (w 0xfb2433c3150681 0xd9c24e84a1036e 0xf04289486986d6 0x10fc2d086068a27))) (q (q (w 0x181e147852a8b43 0xea435c4ff09d1 0x5ba010c0210722 0x2174304486d90b6) (w 0x47c22187890c13 0x212e1ee884a90bb 0x21be1ce81130885 0x14bc29482450a25)) (q (w 0x1894318860a8a27 0xe74277843f0c4b 0x1e463c884988c63 0x1c41ea887182da) (w 0x21d6088816a90e7 0x21de326817d0cd9 0x147230bc84f0c2d 0x125a26bc4d704ee))))) (q (q (q (q (w 0x1ffc1e2451d87a6 0x5aa43cc499109f 0x137426647918f22 0x21f61e8849890f7) (w 0x40a2fac5f506bd 0x7dc43d487f805e 0x13320fbc1eb0a2a 0x6f4252487b805a)) (q (w 0xdfe1bf84289103 0xae214802b0859 0x220e370855b0db5 0x154a1bfc02b06fd) (w 0x221629c853f0572 0x1f3424b48878956 0xf041de849c9113 0x22361cd85a09117))) (q (q (w 0x190c30a83d30925 0x1e5426846418c82 0x47c17a47958996 0x223e017809c85eb) (w 0xd7a448c11f0885 0x1ffc24b45f38be6 0x22560388893878e 0x1832300c60106bd)) (q (w 0x4e4229460d8c32 0x10860658420912f 0x13dc27a8053074d 0x226e23c85849133) (w 0xd1244ec07102d9 0x20140b6489f85ae 0x74c256480580e2 0x7ee0e681fa895b)))) (q (q (q (w 0x1542203c35b080d 0x74c2574551897e 0xdf61ab837c895f 0x8ba204c35b0811) (w 0x73c118422f839e 0xe9e1ac83a68463 0xa920fec1cd03f9 0x12fc15f42a583a2)) (q (w 0x154e25f8552857f 0xea2288c4bd0a21 0xd641d243a986b2 0x138e25d84e2874b) (w 0x1ed228ac4bd0a29 0x106c3ef47b583a2 0xd461a883748fbf 0x151a1bac4b309b1))) (q (q (w 0x72414f44d9896e 0x140625a8500853f 0x7ca1fac35307e9 0x72c25441f3838a) (w 0xfee07483fa8953 0x21a22a3c1c90f59 0x71c11047ad88f6 0x7de00481f68443)) (q (w 0xa2cac5950005 0x164400145978b2e 0xe2c980028b23 0x75a2c9c5b903ad) (w 0x16f40eb45b98b76 0xace2ea82b283af 0x16aa1afc5f106bd 0x18642d645ab8c86))))))) (q (q (q (q (q (q (w 0x16962f685a48b5b 0x17022ddc63b0bed 0x18f42c845bd8c76 0x16e631e85b88b23) (w 0xa1afc63d06bd 0x18442ca40038c72 0x170630885f28b2b 0x165a2e2c5e10b89)) (q (w 0x73400b45978bc2 0x7760ee8016839b 0x5a0e9c1d3002d 0x74400b41cf839e) (w 0x76e0ed801683a3 0x5a2eac6a1002d 0x1a1400b45e18da2 0x17c636b80168bdb))) (q (q (w 0x5a2f9c6d3002d 0x240f540178ca6 0x3e00781ea8013 0x7aa009c01303d5) (w 0xd5425441eb8d92 0xd7425643558962 0x12b625c84ae8953 0x74a257c4bf0fbd)) (q (w 0x1cd40f541d386ba 0x175635585d483d7 0x17b22f0c7370bc1 0x1cfc2f845ed8d1a) (w 0x17ce39d85f28be3 0x21ca00bc65d002d 0x12f40fb45f78316 0x8bc0f282a483ef)))) (q (q (q (w 0x17ea308c0c105f6 0x240e845fb9002 0xe742224619801e 0x18ee18383408c73) (w 0x18f620380c10a75 0x2172321c3c10a59 0xbb42764653873a 0x13b6304816c85db)) (q (w 0x14fa342c41510a5 0x5b220bc53b082e 0x91441046a19006 0x1112364c5290a5e) (w 0x92428846d18c12 0x1662288c89b0b12 0x1cc422146d38626 0xc3c22f81150afe))) (q (q (w 0x1cd622f886e8daf 0x14f239bc4a70a7d 0x1f7e14d873b87e6 0x1c4350c6a1078d) (w 0x506003814090a7 0x217603883d70d41 0x1cde14d83f30e6d 0x1682422c1131089)) (q (w 0x14b22d0c4ff073a 0x9942bf886989fa 0x226e2fe83ca90e7 0x1622450c7810681) (w 0x8fc28a48a38632 0x10ba453c4fb114b 0x170431548a981a6 0x13fc28d45018a02))))) (q (q (q (q (w 0x22ae1f9842c8c57 0x22b61a2859b0a41 0x22be089845f0881 0x10c2458c2c30b15) (w 0xfcc21448b3804e 0x1b7421f88b586e6 0x184c45bc7fd0f96 0x22ee1da84f49173)) (q (w 0x10b2300c60107e9 0x12141b848bd81da 0xfe421048bf8906 0x2ec20444218a92) (w 0xddc460c42f0852 0xddc26d84ca9187 0x230e1b388c2918b 0x2312463c377085d))) (q (q (w 0xe4c29548c98956 0x3b421748cb8a5a 0x233e1bd87a0919b 0x14e2468c4ab09e9) (w 0x133a469c54907f2 0xe8c22848d586ee 0x3a46cc12f11af 0x166430f48db8636)) (q (w 0x237601481fa8c3f 0x125246fc3770851 0x1252470c57d0f72 0x11ba471c3410f7e) (w 0x4bc41e48e586ee 0x13441c784cc91cf 0xb0e161855291d3 0x12ac46883b51131)))) (q (q (q (w 0xdcc06984309133 0x23b61bd842e91d7 0x23023e3c7c702d5 0x1b22460c367071a) (w 0x22aa477c36509b6 0xdc2478c44101a6 0x23d623a88f388e2 0x13d427d83c11149)) (q (w 0x23de07988ec914b 0xc3c24b87b90afd 0xb40fd47b988ca 0x23ee286858491f3) (w 0x23e626688f90995 0x113a47ec3090681 0xc241a148ff8256 0x23c6478816a9203))) (q (q (w 0xa52481c3270b15 0xc243eb49058476 0x1f263e4857c8faf 0x1622483c4050a7d) (w 0x185c24b42498492 0x18ae1e9862a9213 0x14e2485c05f0135 0x142c2c3463d8c7a)) (q (w 0x243e2a1857c921b 0x1662488c3670911 0x7ea139c27304ee 0x18dc26c4277804a) (w 0xac420784d98b82 0x10b2158c57f0af2 0xadc15245c18806 0x181e26e86068c6f)))))) (q (q (q (q (q (w 0x47c221860902e1 0x24561da88489227 0x23fa30bc6170931 0x1f3c1794405880a) (w 0x245e2a585888f9f 0x1e5248cc1150881 0x2ec0e647958956 0x116c3eb491b8052)) (q (w 0xeb420882ae8faf 0x5240a38203046e 0x8de09186c08407 0x1bf2157c4ff0ded) (w 0x3b4338441185c2 0x247e1838342923b 0x1f0622d87c11201 0x1bf4219843b1239))) (q (q (w 0x12ac27d44338922 0x248618a86fe923b 0x8da491c39d0885 0x46c2cb4237824a) (w 0xc441a04117822e 0x99c13485928237 0xc243db8900924b 0x46408e8594924f)) (q (w 0x11fc23d83709253 0x201a496c49d1257 0x9a40eb480787c2 0x3c360492f84ce) (w 0x1a1a498c6f30026 0x248623f847d1242 0x17da498c0091261 0x7d42664933823e)))) (q (q (q (w 0x24d61ce84ee83eb 0x24de24a87cd087d 0x24e627b83b7074d 0x24c23ffc7ff078d) (w 0x85401049318de6 0x24c249dc09d0142 0x59a49ec31f0636 0x162a05ac165016a)) (q (w 0x7f249fc241048a 0x12ac45341fd8422 0x1eac48348a791a2 0x15e2483c6e90d82) (w 0x45432545738ae6 0xb9417389309283 0x2516089816c9287 0x10ba4a3c46f089d))) (q (q (w 0x9524a4c4291236 0x8943cc45cf8b9e 0x8fc4104799907e 0x1ede3db83429297) (w 0xa924a6c0b903a1 0x14fc29c894f8572 0x254e1ff853e92a3 0xffc29c82b90a7d)) (q (w 0x8ce119882892ab 0xffc4aa82a50a7d 0x134410881fa9053 0x4d409949578996) (w 0x25661bb89568267 0xdc22c7c58f05dd 0x9b444f495b86ee 0x25761c7842e913f))))) (q (q (q (q (w 0x96012802709a1 0x257e27b83b709f5 0x194242fc07110bd 0x14824b0c07300f2) (w 0xf5c330496387ae 0xf4c3ff849892cb 0x1a9c0c5865a8fff 0x119424a49678e3e)) (q (w 0x25ae06c880c92d3 0x1ad2283c50709ed 0xf1a4b6c6a30aca 0x24362496f87a6) (w 0xf1a362c70d001e 0x4c36249718bf6 0x2400785d48d8b 0x17e41e349738d66))) (q (q (w 0x1acc00989728bf3 0x14ec20b82be92e7 0x14bc1de8820857f 0xad417449758a56) (w 0x12ac268420d841a 0x25de25584cc856b 0xea24bcc415080d 0x4121d4c4530e0a)) (q (w 0x9242c240318062 0x116c22e869c8493 0x25ee1e984988b0b 0x19ea4bec36b07d5) (w 0x14ba4bfc7510876 0x117434449819096 0x1ff41e349838e12 0x166430e8354930b)))) (q (q (q (w 0xf161ce83c4930f 0x182a4c4c39d078d 0x226e21f83731136 0x1d4a4c5c3d50931) (w 0x16162c2868f08ca 0x2636250884d091d 0x1cea2efc7e90bbd 0xd9c247473b8a82)) (q (w 0x161440c498f86ca 0x10b401580f48b0b 0xf7c1f283709033 0x1ccc237848887bf) (w 0x264620d88bf0776 0x25f24c9c12f08a1 0xd941f8497d86ce 0x1a1424e43ef87de))) (q (q (w 0x265601a810487e3 0x70425249978376 0xd8442588ee9333 0x22c42f3436186ce) (w 0x26442c545e78a06 0x14409d48b18b0e 0x23be425849c8277 0x1ae635c85610d45)) (q (w 0x16224c8c3e706e1 0x894275499b864a 0x267619988f889d7 0xa924cfc2a50a75) (w 0x136c1b840c18182 0x1440a149a18a0a 0x26961c984e29347 0x269e214838f06fd)))))))) (q (q (q (q (q (q (q (w 0x25ca4d4c3950071 0x25ca4d5c31f0636 0x25824b9c28f0512 0x2e44a749ad87d2) (w 0x105c1fc842d0a72 0x19440d086b0929f 0x25408647a98f52 0x266e2a5899a935f)) (q (w 0x26c614782891261 0x1a8c19780790db5 0xf4c37c49b38662 0x26de3fd86fa936b) (w 0x13e22b1c5630de9 0x1a1a4dcc6f7043e 0x43c08889bb82ca 0x18d42db816d137b))) (q (q (w 0x62c1ed82430a42 0x99442d86570532 0x242429049bf8df2 0x5c2484c3db08aa) (w 0x24244df49c180f2 0x99449882870cae 0x17d2484c9b10df2 0x45c1d88389081a)) (q (w 0x22c24684970036 0x954436816d0112 0x1f942db85a50f7a 0xf6c29086350c66) (w 0x2424146885b0cae 0x99437886bf0dce 0x45e36d89b10df2 0x43c08884551375)))) (q (q (q (w 0x2240b6849700ae 0x15e2d185b50f7a 0x1fec1c4c5550df5 0x87c11284fd0dee) (w 0x173431982530a3e 0x216c32b83db00ae 0xa3449843b18db6 0x135437a45a5850e)) (q (w 0x1be413281170762 0x128208bc5a51362 0x444376868708da 0x26da1d8c16d0f46) (w 0x15fc487877109fa 0x11b437f8687061e 0x135622a86fd08d6 0x1bec1cd891d0ee1))) (q (q (w 0x1bb408f85550886 0x128437e845509aa 0x94c10f82250dee 0x16cc40087e90b96) (w 0x45c37783b10b62 0x1b8c1a3834d04ca 0x216c37e86db065a 0x169419783310d46)) (q (w 0x12944308770822f 0x128423f847b06e2 0x1ba42e6825503da 0x34c08544d58de6) (w 0x47c2528171072a 0x11fc23d86ed06e2 0x128437986e908da 0x19c434384d50b6a))))) (q (q (q (q (w 0x62c0c1817d0dde 0xd2c1a68265022e 0x216c36d832d0dc6 0x195c19783310d46) (w 0xd3425241178b4a 0x7600e803889ab 0x107408681070132 0x18ce1dd898f091e)) (q (w 0x216e42583df0531 0x183447888450dd5 0x19c42ee817b0b6a 0x1bb4319811105e2) (w 0x119c343829b061e 0x11e423d82c70dfe 0x135442d841b083a 0xd2c19786f30dd2))) (q (q (w 0x78419686e3068e 0xcc4351811703ca 0x43226ac455069a 0x1ec4375460d8192) (w 0x5ba319c0d301b6 0x42c338484580f2 0x18ce1ca80d30c66 0x186c2db807902d9)) (q (w 0x1be4149865690b7 0x21b624b851d07aa 0x1a8c19786db10b6 0x135437784550662) (w 0xa6c2a082c690b7 0x51c178857d018a 0xc3c2d587d10fd2 0x1bec1bb877e818b)))) (q (q (q (w 0x23d42aa87710e8a 0x47c08886ed0d0e 0x1b8c37986e910b6 0xcc435186fd065a) (w 0x216e01a860c858f 0x13ec37d84ab0ee1 0x13c478c6f70aaa 0x244c4d18143073a)) (q (w 0x1bb408380d3016e 0x57c03c885b11ea 0x19c434380c9135e 0x62c0c381810cae) (w 0x115426a86ef058e 0xd1c1a586f30dd2 0xcb4371832f0db6 0xcc435181170dfa))) (q (q (w 0x26bc00e42c7869a 0x3243068167020e 0x17dc32b401d83c2 0x128c37783310d46) (w 0x12ac37b44d5821e 0x1bec47c82251213 0x172c2aa877104a6 0x9944d9816d0b66)) (q (w 0x43c0c3832d0dc6 0x135414981e109c6 0x1bf437786710876 0x1a8c08b82c70946) (w 0xcbc36d834d0662 0xd2c1a38117003a 0x1bb226ac34d058e 0x18422886571266)))))) (q (q (q (q (q (w 0x59406683710772 0x19c421d84d502c6 0xd2c37986e9003a 0x1bf419686e3068e) (w 0x1bbc19886a3022e 0x761a682c70946 0x1194062861510d9 0xd2c16285890dfe)) (q (w 0x1b8c0888117068e 0xcc43518181065a 0xd3416384a30dde 0x10ec0838670858b) (w 0x18540b5849501a6 0x44423280c50b62 0x152c1c440c58302 0x31606286ff0b12))) (q (q (w 0xd2c00e8687058a 0x1bf419686e3068e 0x1bbc19886a3022e 0x761a682c70946) (w 0x1b8c1a3834b0189 0x1a8c08b86fd065a 0xb1c25186ef0662 0xf4c43840c5869a)) (q (w 0x19c421d818700f2 0x19414989af0df2 0x58c0b3810f0086 0xd1c1a580c50d0e) (w 0x79437e832f0db6 0x1bbc19886a3022e 0xd941a682c70946 0x25ec37c40c5803a)))) (q (q (q (w 0x195c2d782930c26 0x1b6c03c85f702da 0x61c37e843b065e 0xb1434380c90ce2) (w 0x128c37780c5022e 0xcc4351834d058e 0xee603c87fe8713 0x11c03282930df2)) (q (w 0x59437684510736 0x61c1c4810f023e 0x1a1c06486710876 0x741b280c5058a) (w 0x1b6c1a384a30dde 0x1bf419686e3065e 0xcc4351811703ca 0x26e200ec2c7069a))) (q (q (w 0xf1c27e82250736 0x172c2fe851f04a6 0x153c1b840c5902e 0x79440d83bd0b12) (w 0x1bec48488f8858b 0x1bfc2aa87710f32 0x5c431982c50b16 0x26944de80c50b66)) (q (w 0x1ba414980970df2 0xd1c1a582650de6 0x78437e832d0dc6 0xf34163834d022e) (w 0xcbc36d8079003a 0x1bba062c3310d46 0xb16351818b0942 0xb1c1a6834b8662))))) (q (q (q (q (w 0x1dc43c686fa8713 0x1bf440283730aaa 0xefc46b806489ab 0x43c08f89bd0dda) (w 0x19632b83cd09aa 0x16d402b83b10ddd 0x1bdc11282530b9a 0xa64293838900ca)) (q (w 0x99403c80c50cae 0x1b8c19786db068e 0x45c0f281e1065a 0xb1c1a683310d46) (w 0x1f0a00ec01d079a 0x57a02bc3070332 0x183408282bb02ea 0x3ac36040658192))) (q (q (w 0xd7425640c581ce 0xb1e1ad891a822f 0x24521a3c7a912cd 0x4c30c438986b6) (w 0xefe25e89a08763 0x2212256c6cf10c9 0xd4c30044d59022 0x136625b84d886a7)) (q (w 0x20a032c1a300c9 0xe9a040c081000a 0x20e27a84f700a6 0x10821d8c1eb0761) (w 0x60434e44218906 0x1c3436245278ebe 0x105c2a9853a8a9f 0x180601188b28bef)))) (q (q (q (w 0xdf230cc0bf0859 0x18ce3c684ab10f6 0x7f20a0c0050281 0x1252016c02d0992) (w 0xf5433541fd8f7a 0x1b161d983a68993 0x14aa367c4bd0105 0x20e23ccc4bb097a)) (q (w 0x64c34547a98fd2 0x133447484e28f87 0x1ffe1ce86b6899b 0x2344029823b045d) (w 0x187c1ba422f8ff6 0x13dc4af851486eb 0x219619485888c3f 0x2400780130be1))) (q (q (w 0x1cc42be486d8eda 0xe5c01d4871915e 0xe5e31284ee8077 0x24007801303a5) (w 0x4c0e646258972 0x1a6c22f875090f7 0x22be1ff8538910b 0x165a459c3ff0055)) (q (w 0xe8c44b48d781ae 0x110439d857c9213 0x3c00485f28e77 0x73a2f9c7650026) (w 0x1a3a487c0130012 0x5b43d189138222 0x246e1ce8746922b 0xaa489c11f1225))))))) (q (q (q (q (q (q (w 0x19e2424c00b1092 0x1bda071c0e301b2 0x1b3233cc6e3044a 0x24ce00780130012) (w 0x259e08a811f0d05 0x38c33880db0dd5 0x60c0c3866081b7 0x94c3ce87a281c7)) (q (w 0x268e21d84929343 0x17823aac7551265 0x1d8400780130012 0x94c2ff83c68bc3) (w 0x1d8603789a08bff 0xe3c3bf49338316 0x26961c6877e9343 0x1a143bf84c7134d))) (q (q (w 0x1c1441b89a106e2 0x1e4a41bc3ff089e 0x10b23c9c51d00f2 0x6141a049a1929a) (w 0x1e440949a785ae 0x57c03084869027 0x1bc40649af82c6 0x195439449b184d6)) (q (w 0x84c14b46558dbe 0xc5422f8870852f 0x1ca605c842c8dbf 0x110a438c1ab0949) (w 0x91405047cf8f9e 0x1bc0b649b38496 0xc4436949b7823e 0x118c23085f48da7)))) (q (q (q (w 0x21f621b887c88c3 0x261a2c7c58f04a1 0x124a2a1c5430a8a 0x1640af45458ae6) (w 0x191c2b881fc8ae7 0x238a0fec57d0f92 0x7f60fe856b0ad2 0x1282323c5650e85)) (q (w 0x11ec1ef47438366 0x1baa471c4a50942 0x9e44b146478c8e 0x1fa4400873a8dd7) (w 0x258e0dc84a08e77 0xd0a2c6c0e10b19 0xe142f7498784ca 0xf420980a90032))) (q (q (w 0x125424b857d075a 0x5240a3816d02d6 0x16b42da87bd0c7e 0x119417885dd0bb2) (w 0x1f1a00cc30f0222 0x21ba01ec11f08b6 0x16bc44e41478c12 0x117448c41498bc6)) (q (w 0xadc15c8588875b 0xd0416482f08827 0x186c2db889c8b5b 0xb3c17745ef892e) (w 0x26e63c785d904a2 0x1ebc16482cb0b1d 0xb2618489b90bc6 0x16322c7c3e90949))))) (q (q (q (q (w 0x218441a458d81be 0x20d62a485888f5f 0x128a4dcc5030a59 0x12824ddc1ad07d2) (w 0x36c35649bd82f2 0x116c08f873a8d5b 0x270e1ce87ce937f 0x26fe08f87dd137d)) (q (w 0xd7e1af86050879 0x91611d824509f1 0xbba21ec3e11321 0xaac28082ef844a) (w 0xeac20784d903aa 0x17643f4857f0afa 0x1f5c2f185e5070a 0x116c18483430f82))) (q (q (w 0x136c1f3852e83ab 0xeae03c87a28557 0xeaa207c62309d5 0xe743f344d98b5e) (w 0x18160de84a08a03 0x1d423ebc05f02cd 0x95a3f3c77d08b6 0x15f23cec16f0f3a)) (q (w 0xf4c333499188b6 0x159c2b1466787aa 0x271603c86a28ac7 0x10462ed84110ce1) (w 0xb6e2ed82db0ce9 0x108c06d80dd0cdd 0x7ac007890e81bb 0xa2c14883b08bb7)))) (q (q (q (w 0x1da64088768921f 0x271e13580730f09 0x272633482d90cad 0x272e335845b0cbd) (w 0x1a6634c83150ef1 0x1de628e87bf0f35 0x25120a3c1471289 0x156c34d47bf8b6e)) (q (w 0x17c0b249cd8d0e 0x274615c83b0939f 0x274e34d83150ef9 0x5824eac327139d) (w 0x40a4ebc4710196 0xc940b149d98192 0x20ac3b949db8192 0xb2c16688129057))) (q (q (w 0x178c16985c69027 0x27762d380e48b8f 0x16bc3e885e30b59 0x32408345ad8b62) (w 0x246e48d875893bf 0x2c400185a90241 0x6640d0864e8007 0x24c416c886c8163)) (q (w 0x16a6065810c8243 0x17b22b1c5630c8d 0x191e00780090026 0x2786195824702c1) (w 0x1a2a4f1c95f06e1 0x89417a49e58302 0x279e22e868a85eb 0x22424f4c45d10dd)))))) (q (q (q (q (q (w 0x176a1cbc225072e 0x1bd24f5c2170476 0x183a2aec5610aba 0x27a40c087bf8f7e) (w 0x19924f6c07913d3 0x26de38786b7136e 0x250c4f7c55b10d9 0x1bb24f8c2e505ce)) (q (w 0x21b24f9c7510ab6 0x13324fac321063a 0x25043a849f783f6 0x1c4c3b9877d0d36) (w 0x1aec088864a93f3 0x27ee389877d0d36 0x1df2293c5270d79 0x1cd24fec6ff0ab6))) (q (q (w 0x1e435247358f7e 0x27fe0c088748f7f 0x1c4a2efc5df0a59 0x762500c6e30ab6) (w 0x19d2501c3590746 0x19ba502c18d030e 0x1dda503c18d033e 0x1b2a504c6f90ab6)) (q (w 0x1b2e009800f0012 0x282e0c381810cd9 0x282c33781930d05 0x1d4408f87128327) (w 0x1b2e3a486ca9417 0x1932506c43b0e25 0x125c1ea86690876 0x10ec3be4a0f892a)))) (q (q (q (w 0x28343394a118d02 0x1196232869a941b 0x126424a845b0991 0x283c22d8a108993) (w 0x1196232877c9423 0x19ba264ca110991 0x19320cec18b033a 0x6760ce8651030e)) (q (w 0x28460da8287069d 0x284e18f831b0d95 0x13244e5897f1315 0xc7c50844c9941e) (w 0x262e1dd848692ff 0x1dca46dc31f11b5 0x8943ba49cb93f6 0x6d41a749fb8e2a))) (q (q (w 0xf544c24a0f862e 0x8b427d49858c26 0x7ac004887a9423 0xc8448641eb801e) (w 0x21ee4c187068643 0x25d20dac1b502c5 0x24360ef828f09ba 0x260e0d888db069d)) (q (w 0x285634481130e0d 0xd3a323c6950c8d 0x1d3a50bc3170362 0x155c3a84a199072) (w 0x1cc3344a1b8e96 0xee10e803a943b 0x20da32ac24f0ca9 0xda41b048378976))))) (q (q (q (q (w 0x144623c851086c3 0x150a1bac4b306e9 0x6bc47144b38396 0x26c60c489b08a87) (w 0x144200cc1810031 0x12dc25945118a92 0x287e1ea83c68967 0x1a7211fc23f0bb5)) (q (w 0x60c32745db822a 0x1bc0be89449443 0x1af433587530d3a 0x21de43b866e928b) (w 0x288e35e817b0d39 0x2882512c31b0ea9 0x1a42510c87702f6 0xdcc4544a2782f6))) (q (q (w 0x28a608a89229153 0x1f2c17887df1231 0xffc22547df8bb2 0x237e46f83709233) (w 0x1fcc217884d12b5 0x28b634284d49457 0x151c2e1800103e5 0x13aa000c1c90b72)) (q (w 0x7fc00084b1096a 0xbcc12b82350552 0x72611287a705ea 0x16cc3e886230b96) (w 0xbd211ac11f0b62 0xec429d42a98536 0xc842c38625097a 0x1a0c0c786508643)))) (q (q (q (w 0x1d4225aca2110ee 0x1f3449144eb88ba 0x170e08a845d0a3a 0x8d603c82350755) (w 0x1a9a30fc1cf0c3d 0x14f23e6ca05140e 0x6bc2b948778836 0x28be2f5879a9443)) (q (w 0x28ba30bc6170a41 0x126430b861b0ade 0x166c3cd461784da 0x9b42b685710a42) (w 0x31c0d781028a43 0x27964f286a6945f 0x131612b84c50795 0x57a518c3f90a79))) (q (q (w 0x279c38e4a33835e 0x6640c6868293cf 0x11dc22749e593ca 0x1b1c0c685d4946b) (w 0x17ee2fd83c4946f 0x28e622d830903f9 0x7740e888310bed 0x240251dc1d3039e)) (q (w 0xcdc4414a3d84ca 0x2f405f853e947f 0x6840cf864c9483 0x29160cc85ec9487) (w 0x196a523c685090d 0x2c6058868b032e 0x65e359818d0e45 0x26fe3e88309137d))))))))) (q (q (q (q (q (q (q (q (w 0x28c2124c24910c9 0x109c22948658a92 0x29261cf844a9463 0x10a220cc4190209) (w 0x14a2525c35b06ae 0x12b2526c4bb097a 0xe8c2254a499492 0x3743564a4f895a)) (q (w 0x97400f81fa81bb 0x14bc2678399102a 0xe24452401f89b6 0x193a1c4c68509aa) (w 0x1702356c1910336 0x76c30f45c181e2 0x7340ec84cc8c3f 0x133611289c6839b))) (q (q (w 0x187a215c3790855 0xc5441c461f83a6 0x1dfc525895a902b 0x195c37586f8914b) (w 0x1c4440a871494a3 0x1282529c6890e1e 0x24ac2504a558356 0x29661c6842894af)) (q (w 0x25422cdc59b067d 0xd6e1ae835b002a 0xd761bf84ab12a1 0x34252dc2a50bed) (w 0x346082810b057a 0x1bda52ec5030105 0x17ec4914a5f8ab6 0x2986383870f0bf7)))) (q (q (q (w 0x1d4a16dc2db0dc9 0xed41d245db8bb6 0x1e9c52f89f8874b 0xcf42f1878f0bb2) (w 0x1d3219eca011016 0x65433649f99432 0x1044135833d0d5a 0x1ab603c87f0867b)) (q (w 0x9e0138023085d 0x193e0c4817f0c9d 0x1c1c344811314c1 0x47c2204a198d4a) (w 0x29863c4860914bf 0x34c1f9896d1436 0xe3c4ae84db0852 0x126c52685131256))) (q (q (w 0x248a4aec45502f2 0x47c1ce807112e2 0x1d2435987650cc6 0x1d261e6884b07d2) (w 0x11543a4895d0949 0x13243fc495d88f6 0x132648085e90f7a 0xd0413285df0bc9)) (q (w 0x1fd418484110992 0x1b942b287248993 0x19941ea87c08bd3 0x262a392c7590e4e) (w 0x156c32b497192fa 0x1e9c0398a1d12fb 0xe7421f860f0fca 0x1bdc2ad87729317))))) (q (q (q (q (w 0x19f407186b094c7 0x63439340e3833a 0x63438e419d8eb2 0x17ee08f85fa94cb) (w 0x299e32f81a10e39 0x1aba534c1a10cc9 0x1f2c4914a6594ca 0x220c142865a94d7)) (q (w 0x1a2c3538941113a 0x25064b382651202 0x29b61ce89670f9d 0x1a2c33a817b0d4d) (w 0x29c60c2866c94df 0x29ce08a830f0f9d 0x27e638e830913f1 0x248a320c74f0c82))) (q (q (w 0x18843e5839d05da 0x29d60c2871885db 0x29de49581a70f89 0x12ac1e08685091d) (w 0x29cc4e64a799132 0x220c531839d044a 0x197a53dc455066e 0x27ca53ec4a507d2)) (q (w 0x202c3e74a7b94f6 0x1cb42ed89fb073a 0x115453d87750ea6 0x27ee17583371106) (w 0x12ec1f4829512e9 0x29dc25281e303ce 0xcc419b89fb034e 0xdb444584e092eb)))) (q (q (q (w 0x10544c6848f0936 0x27ee4c78a7906fe 0x29dc0f484b914b5 0xbac2e0897513f6) (w 0x178c2a087de92eb 0x1f2618788fd0f92 0x13f429683e91391 0x1b5c4a0889d0f92)) (q (w 0x17ac2db859f02fe 0x248c30787f1139a 0x1f224a0c967073a 0x1dcc37b817f05b2) (w 0x259c4a086b70d2e 0x1f261128a6c85b3 0x1fd44ba845505b1 0x192c3e9891485b3))) (q (q (w 0x27ca325c91300f2 0xb4c00042d985b2 0xf2c12b84c303fe 0x13bc03c87a702e2) (w 0x18bc349868305ea 0x1f942db859f0bfa 0x182c539830b061a 0x248c11287c90c1e)) (q (w 0x14cc5318967073a 0xb64197888308aa 0x5f453e400192ea 0x1d34347864b02f2) (w 0xcbc44180010d5e 0x98a000c97505b2 0xfa41428513005a 0x1a4069866b085e)))))) (q (q (q (q (q (w 0x194c44e821f1106 0x5fc53687c90f46 0x1a7435e876f1016 0x1dd4491860f0b6e) (w 0xfa44cc402d88aa 0x1cb41978883128a 0x248c30785b7005a 0x43ba87530bb6)) (q (w 0xce2000c97508aa 0x13e4296834d04b6 0x123c24d888b076a 0x29e41bf8415131a) (w 0x25d4175898f0002 0x269c06c87828003 0x24ac4648770805b 0x96e25c86ce83ff))) (q (q (w 0x1cea0ffc47f03fe 0x7fc4ae42d38fba 0x76a000c00112ea 0x208442489b300f6) (w 0x7520ffc52d0782 0xd9c24341d59472 0x115426442d986ca 0x122c0d289710346)) (q (w 0x1d34266865e85eb 0xbd600082f48987 0x8944e382c90cad 0x1402266c3090e4a) (w 0x14b433284fd1076 0xc24266826504d6 0xc2422a89710986 0x13bc39b843e8987)))) (q (q (q (w 0x17641ce822505de 0x752266c6210f96 0x12dc26687590e72 0x178c2f287e90afa) (w 0x75618485331202 0x5d415282b70ae5 0x1a14216853d03a6 0x212420a841d0836)) (q (w 0x1e640ff83bb090e 0x5d62e082d90916 0x1bb40ffc2250591 0x5d413281d50e9a) (w 0x428b84550986 0xbd417583371106 0x27240d087ea83ab 0x1d6217ac5e3067e))) (q (q (w 0x21cc17a44b794d2 0x25c425b84cd0c7e 0x277a17ac30908aa 0xb54208812101da) (w 0x298a090c5e3067e 0xa441458121099a 0x115417a817504ca 0xcdc44180010916)) (q (w 0x7540bc830905d6 0x5d413282c88243 0x1d3453382250dda 0x7540bc81210e8e) (w 0xbac19b88830002 0x1cc4c284968243 0x4843fa417587aa 0x19f40cd86608243))))) (q (q (q (q (w 0x17041ae41d59486 0xf0444c84e085eb 0x1054243836d0776 0x416c82eb05ea) (w 0x4864fe83310242 0x10b426380e912a1 0x28f43fa42f58852 0x183c1e085eb0a5a)) (q (w 0xfcc20a8a5f090e 0xbd41bf433f88aa 0x11543f884c9067e 0xd1c4b882d905d6) (w 0x293428981210002 0xbd64f9800112e2 0x1f2c4df891b1121 0x24042f185e50fe2))) (q (q (w 0xd763048922867f 0x7f431f8a6b0ee5 0x47c27e857f0ff2 0xcfc3f882650a5a) (w 0x177219fc30908aa 0xa6c08f82f10b3a 0x105420d853d0fe2 0xcfc1e683bb090e)) (q (w 0x4090830908aa 0x1d1c0fe8750867f 0x422a8309067e 0x15e42b482b0867f) (w 0xf44142852d09fa 0x125444183cd079e 0x184c31f83ab092e 0x248c30787cb0b6e)))) (q (q (q (w 0x1c7c3538727023e 0xcfc390871d0e2e 0x4090853308aa 0x4843f8433f85ea) (w 0xeec20a84868757 0x150427e852d0a7a 0x15f42bf82850536 0x167c31f888305e2)) (q (w 0x1f3c30787cb044a 0x67408f839d1246 0xcfc17a83ab08aa 0x6763fa83090002) (w 0xcfc0ce8a650e8d 0x291a0cec1210002 0xbd644c84ab0782 0x125c13285df0c29))) (q (q (w 0x1ac432883d50f82 0x1f7429e433f8612 0x192420a841b0b3e 0x13f41e0857f090e) (w 0x176416944b788aa 0x99448085e30bca 0xcfc08f84b70a5a 0xb4e184845512e2)) (q (w 0x240444184d90bc5 0xdfa19fc265050a 0x14b41dd8487082a 0x12dc00082d9067e) (w 0x48416987f1023e 0xc24000819d05ea 0x1d5c2b286ee8243 0x4841d5818d05a7))))))) (q (q (q (q (q (q (w 0x486000819d05ea 0x17a219fc3d50bdd 0x484000819d05ea 0x12de1dd86428243) (w 0x67417a81211435 0x129c51641218002 0x130e1978882833b 0x95c0e481ef0b31)) (q (w 0x18bc185830d0c3a 0x12c41aa87e50b3e 0x183c30587cf0396 0x248c03c8225072e) (w 0xcbc5318883073a 0x14cc22a84c1023e 0xeec1e084e08397 0x12a4342848706da))) (q (q (w 0x41d582d90396 0xbd43b841218242 0x27cc00081210397 0x204446f400193fa) (w 0x11ec23f895a8243 0x27340f7c8110852 0x13fc2d086d707e6 0x28241848a63073a)) (q (w 0x1dc400084550fea 0xdcc1e242f593e6 0xfcc31f84290ffa 0x298c1e985a11072) (w 0x11541aac7f91412 0x18aa1b6c7f50612 0x190432288170ada 0x1d3c4fc87510e9a)))) (q (q (q (w 0x115417a836d0e8e 0x140426142f58002 0xfcc21f860b0c5e 0x273423d847f0242) (w 0x282427f839d0dae 0x422a8a630ee2 0x1b541ba42f585ea 0x20fc1c382050a8a)) (q (w 0x18b431f84930a36 0x130427f82ed0c26 0x298c185830d07a6 0xd543fc87711412) (w 0x27cc000845505ea 0xbb61f9888c840b 0x1dc217ac3e50949 0xc36102830b94f2))) (q (q (w 0x48445384fd05d9 0x11fc3b884551132 0x4102830d08f6 0xbb418487f485db) (w 0x2372176c2050396 0x23a41978a2b03be 0x12ac12d85150712 0x6e423f847b1132)) (q (w 0xd5620182a4861b 0x43b8830d14f1 0x8140e582ed040a 0xf441a9400193e6) (w 0x248a102c40b079e 0x14ea176c8390e62 0x183c253859f0552 0x47c1ce8923072e))))) (q (q (q (q (w 0xc363ff843e8553 0xcbc1b6c0791105 0xe26013888e870f 0x27f21cbc1791319) (w 0x222444840018002 0xe1c4b743ab831a 0x12c60bf8a70890f 0x1cca264c39d10d5)) (q (w 0x5cc526842f06ee 0xc1c4e344cd894a 0x4266877089b3 0x12043ed84791096) (w 0x298a266c00105d6 0x145e32a89f31316 0x15ce19b83f31106 0x15fe0d687710242))) (q (q (w 0xf7c1c685730851 0xbac3ed857f094a 0x11e423e8455099a 0xbac24087db0e66) (w 0xddc00f44cd8002 0x11543a487710ae7 0x12043ed873308f2 0x15fe266800105d6)) (q (w 0x27cc53186530fe1 0xddc21780d30b3b 0xbd425a45db8ee2 0x22022efc5db02f2) (w 0x91c2c343e587ca 0x14d402a80670496 0x132c163825f04c2 0x1ec41c6839310c2)))) (q (q (q (w 0xfcc28b88830ee2 0x5e4252838d0852 0x15fc2ef83e50bb6 0xe9422a84cd027a) (w 0x12043ed873308fa 0x1e82123c00105d6 0x28a4531426186f2 0xb1e3e589f3139a)) (q (w 0x132e3fa891f1399 0x2732266c2c70bc6 0x145e3fc87f50332 0x115425b8265099a) (w 0x1a441e689a2899b 0xc1c297869b0cda 0x10441a2834104ca 0x22f426387f50a2e))) (q (q (w 0x122420a86850852 0xb1c2f18613099a 0x1e62266c77108aa 0x17ac1b8834504ca) (w 0x10fc253860f118a 0x298c112839d0c62 0x15fe4f987f50822 0x12e40f184bb11f1)) (q (w 0x894318871c8bb7 0xf9c2bf8a6303aa 0x23142b988cd094e 0xfcc2ed88bf06ee) (w 0xcdc44184550242 0x91c2668483090a 0x1fe20eac7710002 0x28244e68a630b86)))))) (q (q (q (q (q (w 0x45418387ce899b 0x15c1368a3e8aff 0x1a3c3a3874f07a6 0x115428b84cd0e3a) (w 0x147228bc1d5048e 0x298c3fc839d1172 0x177e22a85c39412 0x10cc2f2c55b0cfd)) (q (w 0x1b741b9842f01da 0x182c30985fd0926 0xe740cf843f116e 0x1fd453187f907a6) (w 0xfcc22a85df1412 0x27cc24284830242 0x428b81d5048e 0x201c24441d58ee2))) (q (q (w 0xd0420a82651392 0x34c2f1842d0996 0x1674163833f060e 0x11543f889cd0fea) (w 0x1fe44f287f912ce 0x754123800113e6 0x1a440bf86b0858f 0x1334249c9e50e3e)) (q (w 0x75412382c713e6 0x15cc52688be858f 0x254405c853e8997 0xf341d544cd885a) (w 0x1fd453184cb073a 0x1fe422a87f10ee2 0x412381d5058e 0x297c18642c793e6)))) (q (q (q (w 0x1fc40c687f4861b 0x177c2cec7f90a2f 0x27cc16381d5048e 0x91e14282aa83ab) (w 0xb1e06380e90209 0xcdc2efc95906e1 0x23dc25e83c111a6 0x29822f7c8990956)) (q (w 0xddc1f9842f01a6 0x1dc2304c7f10242 0x18760ea80010bde 0xf04469860906e1) (w 0x115444c84ab097a 0x75430e87710002 0x190628188ca8c13 0x12ac1e088d30911))) (q (q (w 0x18244f944899132 0x190e1b289108c13 0x267a322c4890ee1 0x22fc0f484b9097e) (w 0xe4c1c6878c8c97 0x122425e84a50e66 0x75400087711132 0x1fe2329c60902f2)) (q (w 0x197e00086530902 0x22fc0cb85c10c95 0x83442d83b0832f 0xd1c3e6878d0422) (w 0x134428585810a76 0x226425585ef06ee 0x8361b4849102f2 0xda62f4818d12d9))))) (q (q (q (q (w 0xbac0cb820d0c3a 0x754304865f0ca6 0xaa43f841978002 0x220c22a89f314c6) (w 0x7560cb8331065e 0x12e440883550a75 0x18c2106c73303d2 0x48425442a9844a)) (q (w 0x1246462877086ab 0x1d52268c331032d 0x191c36585f313d2 0xa4c144897312c2) (w 0x1ccc2708607096e 0x152425f83711162 0x7542a584af0b02 0x65c000832f1106))) (q (q (w 0x131435a44e189a2 0x5b4112839d0552 0x1f942db85fd136e 0x259c220860f0c16) (w 0x1e72262c96105d6 0x19ec11281f101b2 0x1d343a586af0dda 0x258426683f3098a)) (q (w 0x5e40e081bf0952 0x190c42587c50ae6 0x12fc22a84d109c2 0xcbc44181d50a92) (w 0x7c617581970002 0x170c4e681810fe1 0x115439989f30ff2 0x7c40ea84bf0002)))) (q (q (q (w 0xd5426644c589a2 0x94c28c83c686ab 0x220c112850100f2 0x1fc4504839d065e) (w 0x1f942fe862f14c6 0x259c220860f0c16 0x5f400b44e193e6 0xd541f984e08a33)) (q (w 0x1344262836505d6 0x15240cb845503e2 0x121a0f8c00103aa 0x298c3f88a09073a) (w 0xc3430585fd0ff2 0x14d4198849113e6 0x65c22a835507e6 0x1214240854905d6))) (q (q (w 0x12fc00081f1117e 0x12fc1b841d583aa 0x7c623c847d041a 0x23a4217802912ad) (w 0xc36255820d86ee 0x1dc217ac1c105e9 0xcbc0f88355861a 0x40cb81d505d6)) (q (w 0x7c600081d50c8a 0x7a40f184bf0641 0xa943da860c8643 0xc841aa8370890f) (w 0x7c424284830646 0x40cb81d5065e 0x27344f687f08003 0xd120cbc7f914c6)))))))) (q (q (q (q (q (q (q (w 0x4543ef41d58822 0xbac1ad800083e3 0x178c5358a628003 0x27343f883430226) (w 0x12dc13287f50643 0x5e45008455066a 0x4245848f131a 0x1dcc43786ba890b)) (q (w 0x178c2ad87cb0d36 0x115420883451242 0x12dc13287f50923 0x45008485066a) (w 0x122c4c68179091e 0x24842ad89d2890b 0x994262c7f50642 0x12140d58455096e))) (q (q (w 0x122c247898d02f2 0x1964039833c890b 0xcdc19a88830e02 0x90c295433d81ea) (w 0x20402a80670496 0x286419982fd05f6 0xf341f4833d117a 0x2e41b984c70d92)) (q (w 0x10b4214837f129a 0x106c34288490a7a 0x12141b7836b082a 0xe944c7800108aa) (w 0x129c26440678916 0x18fc1f9862109aa 0x1c4418a8a530b42 0x1c3c38a86890e02)))) (q (q (q (w 0xc841368a088487 0x1a6413684908497 0x115419a87f50496 0x90c1998883091e) (w 0x122c03384550002 0x19bc0c886828497 0x1fd425883350643 0x29bc2588320867b)) (q (w 0x90c19e824a8643 0x92e22a800100ce 0x131219ec31513f9 0xccc441865508aa) (w 0x92c24781bd066a 0x122c03380010486 0xbb4504424388aa 0x2732125c9fd14c6))) (q (q (w 0x92e3f8824b0226 0xe5c24582431319 0x207c40a42438916 0x1a2438087110992) (w 0x27321b7c70f0e2a 0xcd43fa824b067a 0x90c34284a706de 0xc2c000845500ce)) (q (w 0x4500406793e6 0x19c125c32d0487 0x126c526837080cf 0xc2e23d847f06c2) (w 0x1964384839d02e9 0xcd419ec70f1106 0xcd4383436f866e 0x422a81a506de))))) (q (q (q (q (w 0xdbe033830b02f2 0x20621cbc3d51129 0xccc50044858e52 0x252c296448b8002) (w 0x1eaa247c905096e 0x123c17f8055119e 0xcf4526851309ba 0x11544b881c30102)) (q (w 0x55c0bc83a50002 0x19c18581550296 0x35c494415586de 0xd14422816d125e) (w 0x125430d85eb0b6e 0x7f450682e10622 0x1efc38486730e26 0x1c2c38187010d4a))) (q (q (w 0x1ab412941c38d86 0x9940ea85e30f1e 0x105443b42e182f2 0x87c17084b706e2) (w 0x105424242e185fe 0xa8448784b706e2 0x55c2ed87f505c2 0x70c0d788830296)) (q (w 0x422a8155035e 0x19c18582d902f2 0x27cc245836f1106 0x1b4001414b93fa) (w 0xf1c21f8923007e 0x125c30987fd0f96 0x1a7c328839d07aa 0x298a001c6b70d52)))) (q (q (q (w 0x19a201fc397073a 0x1fe4001803f12fa 0xcf41b0892a8007 0xdc201fc4550e1a) (w 0x11ec23f83610bb6 0x51419a800280db 0x422a803f00da 0x5b2001c48b00ce)) (q (w 0x16ec1a8403f86ba 0xf2c49280d707a2 0x1ff40ea8845078e 0x186c30985eb0b6e) (w 0x1e4338843b092a 0x26ba0a2c6f10d7e 0x34c064842d082a 0xa2c148880d1262))) (q (q (w 0x1640e9415584ca 0x107434283fb02be 0x55425b83711092 0x5562ad82d90ae2) (w 0x1ff442288eb0795 0x186c30983f30b6e 0x5140aa8495126e 0x7f42ad83010622)) (q (w 0xfc087839d0846 0x1154441807914c6 0xf1c1028494828b 0x20042fe8613087e) (w 0x5562d885b30b5e 0x10b421783f31135 0x5540abc84501a6 0xfc08c81450ed6)))))) (q (q (q (q (q (w 0x1fc403c8a63073a 0x176c26085330846 0xc19a88830ff2 0x122c121806d0296) (w 0x27f43fa845500ce 0x1b43fc400393e6 0x5160c687f080db 0x280403683350a2d)) (q (w 0x19c24580030002 0xda416940038ee2 0xe125800280db 0x13242bc84d70965) (w 0x1f2c40b862f0c7e 0x168421f83130c16 0x18aa0a5c4ff073a 0x1ef4316863f0a8a))) (q (q (w 0xf4c27f86270c42 0x70c0ce84c88387 0x52c1f981ef0e12 0x1c5438087110e26) (w 0x67626084550e1e 0x2824305862f0991 0x1db20e1c39d087e 0x1d9439187670296)) (q (w 0x27f40e18a628297 0x7bc1f984a708aa 0xccc106892a8387 0x11544fe814b0386) (w 0x70c26a83f30982 0x4a40e9414b88f6 0x1fd40a285c28253 0x52c22a83350ff2)))) (q (q (q (w 0x40338003033a 0xe09681288003 0x27ca094c0d91089 0x156c3b640018002) (w 0x61258000828b 0x1dc20a5c18b072d 0xd5449540018002 0x11fc245800104b6)) (q (w 0x72c000406780ce 0x212c2b9400180ce 0x19e23c85db0e66 0x67634581470e4d) (w 0x90c19980670ee1 0x204c40640678002 0xcd435d807902fe 0x1a6c395877704da))) (q (q (w 0xddc21780d30ab6 0x220c03381450e66 0x19e00082430666 0xcd4351817f1089) (w 0x34c21f860f0b6e 0xddc090842f07e6 0x1bdc372839d0e66 0x19c37686f30d0e)) (q (w 0x90c22a83331106 0x1dc4000847908fa 0x156c19986e080cf 0x19c1218335032e) (w 0xccc36d412193e6 0x1a8c4f48079028b 0x1bb43778687066a 0x19c12181210dee))))) (q (q (q (q (w 0xccc186837080cf 0x2264469847d097a 0x90c00084ab0912 0x1942033c0670ee2) (w 0x19fa090c683032a 0x5540fd87b304c2 0x19a408c82ab0522 0xe7403c8175007e)) (q (w 0x1dac3a887730d76 0x136c26787f90ab6 0xddc2998423066a 0x46622a83331106) (w 0x1aec13688130ef1 0xcd43fb855b0eee 0x22fc24084550232 0x403383190fde))) (q (q (w 0x46612183331106 0x1fbc45f83e70995 0x220c0ba86570632 0x115424086ef0666) (w 0xf4c29083b882ab 0x55419a86f90d46 0x1bf437786f7073a 0xccc44181190dda)) (q (w 0x403382430902 0xccc1aa41198ee2 0xc643f788bf0232 0x46600080670486) (w 0x5563ae818d0d75 0x5d6377818d0d45 0x46419a81550ab6 0x403384810486)))) (q (q (q (w 0x292c121832d0fea 0x19e32781208003 0x4662ad85610ef5 0x1bec090c5550df9) (w 0x16d444e41978232 0x37435141c38bba 0x51c34440db81b6 0x20a06ec7070e1e)) (q (w 0x5ba0a3c3dd0a46 0x171c40641cb80e2 0x9b4409826d0f36 0xb3441241ef80f2) (w 0x171c1a241fb85a2 0x22a41e44205901a 0x90e02c8160841b 0x17d2125c3331105))) (q (q (w 0x128212dc4350872 0x8942ff42a18382 0x1e040b64225873a 0x102c212835285a7) (w 0x125c1d7851e85c3 0xbfe1ec86130c5a 0x22a185c0790791 0x804119408b87b6)) (q (w 0x94c05580410036 0x1f940b7816d04aa 0x185a00dc2ad0b6e 0x81c1ba40418a42) (w 0xd1400d83428403 0x46437d401b8bd6 0x8ce24084a0840f 0xab602c812502c1))))))) (q (q (q (q (q (q (w 0x19d2186c1e109c5 0x2ec1d443118306 0x104416d40bb826e 0x6b41ef84a2826f) (w 0x12040db84a0835b 0x12040d384a085b7 0xcf6525872e8627 0x12b21a8c00d074d)) (q (w 0x21a9c50d0a06 0x143c481435588d6 0x47c36887a286bb 0x12741e683c686d3) (w 0xfc2d984550bfa 0x22c21b7c39d02da 0x20a1bac5030f3e 0x125a041c4f50766))) (q (q (w 0x614016439788aa 0xe963e28a56805b 0x52a1d4c45b0929 0xebe22d814b873a) (w 0x5821dcc4dd0a5d 0x21ec06e43c9818e 0x816409820481bb 0x8241c5840d0471)) (q (w 0x173c28f84970112 0xf6c17f808b091a 0x18b42e687bd0b46 0x22613782550f1e) (w 0x22e30283e50e65 0x113a104c1b30749 0x101a11cc53705fa 0x95620a8449017e)))) (q (q (q (w 0x128217fca510dc9 0xf8c420438b9082 0x112c09d844e874b 0xf660bf863a8277) (w 0x9ca1edca050e3d 0x8f427b43e38606 0x6e4119423d8b16 0xb4e169834287cf)) (q (w 0x2652206c5f90a3d 0xb5c4b54411835e 0x10d626f8398884b 0x2921e5c0790795) (w 0x1e1c44e44398376 0x6141ed444984f2 0xf6e3e6867d0d62 0x21141e5c8030795))) (q (q (w 0x199c4b2875a88f3 0x11f6038865688f7 0x19a211fc4bd047d 0xff429e447f80e2) (w 0x28d424943fd8a92 0xa34173834e8913 0x1a9c0be865a8917 0x122a033c0670d16)) (q (w 0xdac288448b8376 0xab60d282ac891b 0x2ea247ca4b1291 0x61421240bb801a) (w 0xdfe525837e884b 0x162a19fc18b067d 0x47c0e444918a1a 0x1bc13582d28393))))) (q (q (q (q (w 0xb9c172800885a7 0x14d400085888937 0xbe42c1844e8947 0xc7618e891685f3) (w 0x672258c4ff0f71 0x67638e871f13ce 0x12ce0c98a270cf9 0x11021d8c4130761)) (q (w 0x27ac294444189da 0x257c28280830a5a 0x4f40218166896f 0x27840b140438286) (w 0x41c0dd8038827b 0x47c31c40398212 0x245450a816c8213 0x12f641681428377))) (q (q (w 0x131620182a30a7d 0x1402264c0490285 0x1caa177c2ef1066 0x12dc52e415582aa) (w 0x10f41c683ea896f 0xd5c295852f0a1a 0x298c1ce84e887d7 0x20ac49a44cb93e6)) (q (w 0x135e0748a2e89a3 0x1fd226dc1af058d 0xd1630d85eb068a 0x137e3be89f50b11) (w 0x1c52061c0e90185 0x13864058689062a 0x1622021c04302c5 0xe341b8854905ee)))) (q (q (q (w 0x13ea274c49d0852 0x198211fc4f5047e 0x2c4348871f032a 0x13b61d188e68163) (w 0x253405b81d30a7d 0xac1d1842d089e 0x41227ac91907fe 0x118227bc02f0352)) (q (w 0x118624a849907a2 0xdc2101c3850405 0x242a1c2c8bf0922 0x43f14491805e) (w 0x1ae435986ab1082 0x1aac28c85ec8933 0x13ee0058011002a 0xaf608582bd0209))) (q (q (w 0x1c1c08989670d11 0xa3c1dc45019226 0x143e1b9830a8773 0x195a224c1890891) (w 0x147a288c6e50312 0x80c24a45138b36 0x184c1a18341092e 0x16c42d785ab0bc6)) (q (w 0x20f40004517860e 0x1a6c0d286688a33 0x8f6285823c8a3f 0xb4a290c4ab1481) (w 0xfe421645238312 0xddc24788e88a53 0x268420b448f8956 0x10a21b1c3f906c6)))))) (q (q (q (q (q (w 0xddc46288a50946 0x20d2251c38506ca 0x1df425184838906 0x1cfc18383090d36) (w 0x14de39583010eda 0x21022a2c1910d21 0x22ec52e457387ca 0x144435145798a06)) (q (w 0x196c10483108a23 0x822188c7230e32 0x624326865d0cc6 0x19a2188c311030a) (w 0x1fd428881890ab6 0x1f407581768b07 0x33c160816481d7 0x6a067c00d00b2))) (q (q (w 0x59200dc26b00de 0x18e031824d0782 0x1c8c359817f0d29 0x1b1c0bf85ec849b) (w 0xe2e1f2838a8583 0xb8a1e0c82311f9 0x16542eb855501ae 0xa9c0eb85b90a8e)) (q (w 0x8a442f81d7815a 0x9d437386bf0de2 0x70c179427184e2 0x3920e1c30904e2) (w 0x174c2d3829f0abe 0x75c2ca859105be 0xbc403580ad054e 0x88c2d785d902da)))) (q (q (q (w 0xd0c49385e30452 0x1afc37883090386 0xc240a483410dce 0x396299819680d7) (w 0x1b040fc860104c5 0x111437683ff1492 0x15ec2be84e708aa 0x1bf43a287710ad6)) (q (w 0x81c14f80a70166 0x9d42c985d101ca 0x87c11182a704ca 0xbcc17889010682) (w 0x1f4440087e90bc6 0x1ac0b585b10b5e 0x220c27286f10d7e 0x5aa035c30905a6))) (q (q (w 0xc2403585ad03f6 0x3cc07885f080d7 0xffc19a8950814f 0x18dc257853c8167) (w 0x227c29b8a088293 0x158410387450682 0x65e2ad872b0ee2 0x1fe434d88e30cd1)) (q (w 0x70e0cf81910336 0x13bc31485eb032e 0x220c415872b026e 0x1c4c0b983370662) (w 0x1dcc05984a7066a 0x4d4229839b0746 0x3b407880a70cfe 0x81c3a283ff10a2))))) (q (q (q (q (w 0x156c3b6873f0ac2 0x1db439f81c2814f 0x1282059c1790ab6 0x158410387450002) (w 0x49403d817682e7 0x75e2e085f08387 0x7ee07681c301d6 0x48c111c8f70be1)) (q (w 0x19a40e181fb0247 0x1fe40cc869b0342 0x3b43b880a702e6 0xcc439580b30cfe) (w 0x81c3a281790ab6 0x1ec0eb40b38ac2 0x81c3a2855b00fa 0x20ac4e141d78ac2))) (q (q (w 0x17c20fdc7130ee6 0x7ec29084ab105a 0x27340a0845d060e 0x27cc3b88561040e) (w 0x506087855b0e26 0x5dc0a081c30245 0x1cac19b833503ae 0x5cc3fc855b0662)) (q (w 0x1dc4053874501da 0x504092812283af 0xcd405387710e8a 0x156c198872b066e) (w 0x2242518a088247 0x178c34d881d0596 0x1e3c18083070606 0x7fc3d3878513fa)))) (q (q (w 0x81c3a287731056 0x1db439f87710ac2 0x1c4c36a873d0ed6 0x226441826b0ab6) (w 0x12ac417802500fd 0x48c0bb80690112 0x5cc3fc81d70cd2 0xcdc19a80a70ee2)) (q (w 0x2cc2ad83310e56 0x3b42b082070a52 0xf5402b40258e8a 0x19a44e6826b08ba) (w 0x6ac0d481a30ff2 0x1c4c05389f3004a 0x1cac19b8883066a 0x12c55b0662)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,133605495619799),(1,1022419930287661190),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(12,2535548817783202240660741470543901),(13,8782530966338704681682979587874833),(14,12953460790),(15,1085494517749588166),(16,109412682498185),(18,10671562807),(19,14429577351),(21,14430126215),(22,2398346975798534291481),(24,7416311777694326096007),(28,495234353174107023802549567622),(29,128103306305670),(30,309514329630138465305336471574),(31,32342160285446053338234894),(32,36574175444396339576037408),(33,4462669911486872350414054800654482),(34,6494024117452704669832),(49,507612242114560930430376452250),(50,6678437513345541177480),(51,864778000343892001),(53,309517350985362219609727647761),(54,1035951072483721249),(64,95668115996815),(65,1062978719844090065),(69,9335079445720152088721),(83,14698143799),(88,1008911880117420065),(89,10670759969),(90,8117414157133615882380),(93,1053962721878532243),(96,116010960453811),(97,64987511238522682488291475),(98,716156463526002742),(103,4462655047742850250367179798225035),(104,64078972100324597892792456),(109,117658348617751),(110,4746638510285410789952951438008334),(113,1008893188151312417),(114,115),(117,5903674260600472608903),(132,12765628834200420835359),(139,16242262243),(140,1982519),(141,11806479192865420779552),(144,942134),(148,10551785333982039891993),(153,8265127720761850642528),(155,12886147129),(157,66499000698567076326113426),(158,5111711971772808855189187672096916),(159,64080595611984007657504902),(162,12549799982),(163,72846451650959024357851345),(164,8966113030801896980626),(165,3948040131521341022225),(170,1008911880251441185),(171,5801301488669921946617219744260110),(186,1008893182312103969),(201,711654513232846881),(203,792339655758952910652409380889),(206,4746638510285632150885134487511054),(214,68917073743775511530954897),(218,66498041368780108440174737),(221,86446239720617418101612558),(225,5903674262249538723979),(228,4036862325767564787853464871448049601174822926),(229,1288047087694561297),(230,72544072590559982507868294),(231,873792345753075846),(232,873796743799586950),(233,124804368777350),(234,1441235448004739104),(236,873791246241448070),(237,873793445264703622),(238,873797843311214726),(245,1026919682631073959),(247,4169256924873861890079),(248,1022612225890252600466699935773),(249,10847144912192706764806),(250,1044962122311000233),(251,623993417178057513059625566343),(254,37783396411922745173442592),(255,37782879758955350617096239),(256,297137347494716231541116469282),(257,25942769225122153660669548427196984680334556897306),(258,19647073926784454924427278),(259,1982578),(260,8892357587951122882713),(262,1504320478410629134),(269,7674750867052342616200),(272,2170465435547780508135207559380998),(273,8523364123394670936184),(274,32342123342433154566053902),(279,73450951463264431780536494),(280,1053944579064430763),(281,139103321718941),(282,2312459644815663473045342135779359),(283,716158662817660982),(284,9039999091788108751027),(286,1139539913509404845),(287,1058470170803470504),(289,66496823744058005491163275),(290,129206173704365),(291,1085494517279613073),(292,76473561092630749182853276),(293,1531950),(294,1031429878388588577),(298,121510397894811),(301,123314123386405014953541657),(304,118210990121095),(313,123616834470152191827386402),(315,95668787273871),(331,8855301948225745174700),(334,11585073225236054728730),(336,123709823656081),(338,102266662445202),(340,32342381650910976496066607),(341,1085494517279621265),(342,8117283551094550700171),(343,1053911039865626678),(344,517249969341432039186687935647780430217282),(345,128150416794022560659816468),(346,1094503917571063974),(350,815239503753166984),(351,1135040711928258738),(352,58034195383254618657267743),(353,138554908508349),(354,8117288055237624733713),(355,7932820613957418115208),(356,37781330205429361757511722),(364,1135030266232520905),(365,139103321694353),(368,34458075608697675058839570),(374,37783101309053563839152154),(375,7343009779339251052234460985966639),(378,123708548587665),(380,9335156003616356540603),(383,13577884607723579703350),(389,1504246260704862239),(390,131957033337013),(392,72846082531392026856136735),(393,139103321710749),(398,1139544311153041589),(400,864778000343957537),(414,1597526),(415,436899743470403601),(418,1589876225336541216),(419,1008911880251637793),(421,8117436675124839587857),(424,119860459298963),(425,9335137999114123043026),(426,1139544311488815319),(429,16309051578),(430,1139543211641249949),(431,2434136767347830231678982132613144),(432,9298244509318174744777),(433,8966135551550423122054),(436,27506087995559712257204238),(438,11677196303),(439,68006025366399825278615566),(442,76473450479740094089068732),(446,117661167575174),(447,126458267320520),(450,626470506071704371203474423965),(451,12952264719),(452,64987437370481044064665735),(453,68917073739262014017183889),(459,1585388571379499040),(466,72846193360510446223368386),(467,119860459298954),(468,12987070831177367224352),(469,240188176272882659873069162527),(470,12765583798204147130397),(471,4612167956919937654801),(472,9335079442970366541992),(476,1085494517749522601),(479,72846525446946367144100034),(480,309504657079788838461712367642),(482,1504261105521393734),(484,66496823744058005826723980),(485,1292573779683565599),(492,11806208973589243486237),(493,1008911880251703329),(495,8412728724089973784721),(497,1012669107979486760398422941730),(499,139103321989277),(501,626470506219350394582536347824),(503,131956429430928),(504,1094498969366208720),(506,12470512451469814947858),(509,118211795427475),(510,1139544311086096562),(514,1094495670428213395),(515,981902380739747986),(516,1089990970819895442),(518,4169450593403546238990),(519,15385071005063971299375),(520,7416298266895443984529),(521,139102986346675),(523,133605831123122),(524,7859263322892843270280),(528,9335146994218279608473),(530,2398324453952106733582),(533,968389382095683719),(537,716155360390094902),(538,8523332621290513440904),(540,62871263855890825760309384),(542,8892357580805304238225),(544,27808651527870649867649038),(548,4169256927621567168529),(560,1010265462141132823407404531744),(562,1134992876058189917),(567,9335079443522806939842),(572,2730433400723600564246),(573,131956428898385),(574,79168461332495),(575,79172890517519),(577,1139544310683238557),(578,968389380619354264),(579,56221655267120906954227848),(580,626465367804920604102992543777),(581,869298093518168209),(582,9335147007963584798933),(583,8966176092743297212554),(584,435807185773817442327222927495),(585,1008911880251736097),(588,1013431425616298014),(589,8412584594056007590023),(596,15705358563),(598,1053963273782313164),(600,309519165923789306921090285597),(601,8264852999535111446559),(602,711654513233231905),(603,76473450479740095230066868),(606,71032730812567764683939986),(609,1581102),(610,1094498968694907027),(612,8043618172539877081231),(613,1630431722599186530),(614,1094498968695095482),(616,896339317466035262566681034843),(618,1135040711928479954),(619,64986551913254707258335368),(620,19647221496230696194383889),(621,7932807100959110078600),(623,9003002006002430083192),(624,1135009371148263485),(625,131957033337000),(628,344406135249308220993686958268468015095987),(629,981850695974756381),(630,8966176086146227085451),(634,8966176086696251809986),(635,5866753748655930482823),(637,878288799226003489),(640,8043618172539943247899),(643,1085496717980573866),(647,1504311682317803551),(648,864777999537848353),(649,34156139261156903793131568),(650,1135039063399170220),(651,390660774542806199975480254115423709274138),(652,1094496219915960474),(654,1585329197751697440),(655,725166959234351120),(657,2398346971400487780369),(659,9298167906338033598497),(660,133605092925590),(673,8412728714190879137937),(674,8264843959344669401113),(679,837768498281513018),(680,134706416484532),(681,138554908508340),(684,87),(686,1884275),(689,1884374),(697,68917073748282959448973457),(698,1020099166546597742856454406176),(700,9335137998015014084826),(703,27808651491859996669722653),(705,864777999537676319),(706,1135030266030686301),(710,117570471175457090184601610),(711,132506251952273),(712,14499438098204019736582),(715,15089733908562725388294),(716,15089887040847405711394),(718,123158188507169),(719,3547451),(720,37783101309053563839332412),(722,869293696008462390),(724,7859141725703172726920),(725,3416349),(726,86742825904327642453377050),(727,3383583),(731,3547423),(734,3186983),(735,16309330098),(738,3350823),(741,3481903),(746,711649014735487006),(748,3383611),(751,4685801187413691864390696734933126),(752,1035926881885814886),(754,10200997912),(755,1139543212648267957),(757,3547457),(760,80273610948728),(762,15052993570294320398402),(763,1135040711928217778),(765,32342160285472444234817567),(766,3481935),(770,123709823328401),(771,1085497268072095913),(776,950357939344203914),(780,118207903088787),(783,76171182131329593450250374),(784,3383659),(785,3416427),(786,124806650757288),(791,3481963),(793,8966176093294126874824),(795,103916332540050),(798,9003105606939157643476),(800,1139543212648112304),(810,1080969473349263407),(828,1053944571010342955),(834,133605831188693),(848,2951812335760220307470),(864,80273610948662),(866,119860794843274),(867,864771402066083904),(869,981883686357368922),(870,1008886590141939808),(872,1292583126337929242),(873,123617277192009961460531234),(875,4612172457219889520669),(876,1135006073687965820),(878,1504264404458881094),(879,37783211917454912755327005),(885,1657386792259166225),(898,120410617782426),(909,14362869824),(922,37782879876034095910985742),(925,1032515441575152628765896966170),(929,123709823361177),(930,214),(938,1008905284121591904),(944,225322920576877649162462814225),(948,15369650290),(952,230),(959,133605361377478),(960,2629919),(964,10551947470165694996502),(965,1292568830941724704),(966,1094503917638443206),(967,3383599),(968,29319698112917294823981078),(969,34155733486820580227538966),(970,73451099037217024275710150),(971,139104060407989),(977,10551947470165694996494),(978,86441775180659589822799886),(979,11142315338119512449038),(980,15385147569556775731260),(981,8965991420966902775942),(982,131956496572573),(983,1085497268072161446),(984,118211527385238),(985,10551974489564368805902),(986,102266997989522),(987,19647258443765338347929626),(989,7932820615056929751176),(993,7084252339176946802713),(995,29319845686869884500394006),(997,3383643),(1000,3416379),(1002,1134987379708313724),(1003,66497856833787026402869393),(1004,19647110820272602746191886),(1008,963857192078991494),(1009,14362591262),(1011,1135026960918650973),(1012,3416445),(1014,14315123807345938333762),(1016,1294366),(1017,14430003350),(1018,1572928),(1020,1835104),(1021,1094504467595583658),(1022,3383631),(1024,3416411),(1026,2951794321361710825489),(1027,1139543210634641553),(1028,1085494517078286505),(1031,66196252509633430609363084),(1035,3481969),(1037,1135039063399211180),(1038,11806208971939372072977),(1040,1135037413930401964),(1043,58337054090517623562469515),(1044,8966135553749580988562),(1045,1053944579064004651),(1047,129207784038539),(1048,1139543212648317098),(1051,1094502817254269082),(1054,1094495120404332698),(1056,8412728729038447247554),(1057,7084252354570109820987),(1058,1288055334098952214),(1059,128108205932745),(1062,15101173920),(1063,194069171617862),(1064,133605361377430),(1065,2951812335760220307473),(1066,1094498968963555482),(1067,1013430326775750810),(1068,648548036309671951),(1070,4169297444625050714129),(1072,127007620407462),(1073,1099011915513651410),(1074,1139544310817661106),(1075,11806479192865420607517),(1076,132505111232621),(1078,98967590600824),(1080,123709018071193),(1082,10551803340134145040406),(1084,3579064711052293357600),(1086,1585333595798052896),(1087,55616491349509745386070151),(1089,1425454),(1090,981870489063325789),(1091,76171292811814382176207058),(1093,15906644173),(1097,3579082725450802528270),(1099,986403780672577675),(1100,73450951463264434129682626),(1102,1288047087694594065),(1104,1292568831210225696),(1105,1139544860908806301),(1106,73450766964291902170104012),(1107,76171292834334579537576138),(1109,14429634643),(1110,34155991687204313848217632),(1111,1099011914909573335),(1113,133605361377415),(1114,14429085767),(1118,118211594150041),(1119,9335079443521531822237),(1120,1089990971021205705),(1121,1089998118048161993),(1122,1085494518957662409),(1123,127008023060630),(1127,127008022667399),(1128,1094504467595583690),(1129,1139544311555875029),(1130,1044962121573015718),(1131,1012654900665982928595003260938),(1132,1058466873409249419),(1133,8412584596254762442891),(1136,37783211944482009621430304),(1137,8412728714191080497297),(1138,626467483757195877473953833154),(1140,127008761258150),(1142,127008022642823),(1143,8892357587952868163778),(1144,909820591338242102),(1145,68916926165314924583600285),(1146,8412710713539151020189),(1147,127008022716551),(1148,1044962122310992040),(1149,1139544862318362829),(1150,11806479192865622130720),(1151,990912328638898323),(1155,73450582456301171074187318),(1156,1058466323049701515),(1157,53199119357155448965939336),(1158,9298244509318174482601),(1159,8892357563211104788625),(1164,1094495670428688586),(1166,1094503917571096746),(1170,117269494144196338226946082),(1173,8412728729037172129949),(1174,8412728721890346549405),(1176,98967590600758),(1177,240187872860692005465337618449),(1178,1630361895557619754),(1180,8670987648019666911370),(1181,62871485144761566481203340),(1182,869298643206905910),(1183,139102986313901),(1185,869296444452053046),(1187,76472970792326687394119834),(1191,1094498968695120058),(1192,1094498968359354514),(1193,1094498968963571890),(1194,1094498968963571893),(1195,1040455772025503878),(1199,129207784546474),(1200,86871082655759),(1201,123709823656093),(1204,12987070831177165439005),(1211,1094503917638443174),(1212,995415378779332754),(1213,1585329197751664672),(1215,869295894763380881),(1216,72846340947976033335263408),(1217,564558995374124356240726499467),(1219,1441249191900184608),(1220,1504261105521393678),(1222,9298172442926768193692),(1224,14020088509750865256508),(1225,990912328102027403),(1227,7416460396482029322385),(1229,1139544311152943261),(1230,1044962122311098536),(1234,1094495120404390089),(1235,11806208974138932191257),(1236,941344690761965702),(1237,7121294485151041167390),(1238,8892344068353730928655),(1240,2398328957001978265617),(1242,131947905556534),(1244,1139543212648169648),(1245,1085491220019667089),(1246,15101296673),(1248,1288055334031802390),(1250,86865042857999),(1253,777502515631768517173306130479),(1254,1277980),(1255,66497856833787026402918545),(1256,1103507265045233832),(1258,76472675437228434505547921),(1259,66196547657538609962229900),(1260,55617266144289887205113992),(1261,76472675473257231524511897),(1262,118477903405421912725274630),(1265,71032804635587153011163306),(1268,3948040130967558660110),(1271,98967590600759),(1272,106115288629401),(1273,1785946),(1274,1139516821281767544),(1275,8855477611150999617670),(1278,2064508),(1279,10551974491763392094230),(1280,1523770),(1281,8670956114573656211590),(1283,711652310518341665),(1284,1966192),(1285,981886981401468955),(1287,7121285486749087408273),(1288,1058470170803527819),(1289,8043649714780571410522),(1291,7121285486749087408281),(1294,79172890648591),(1295,1504255606821888014),(1296,56825306493165181198278795),(1297,9297870667660967288857),(1298,67706967192906584519057504),(1302,1135040711928553682),(1304,8080642289268698595479),(1305,56825306493165181198278796),(1306,1139531116342124698),(1307,58034269170230913495998497),(1309,73451135930684825226264710),(1311,1302574),(1312,133605830647955),(1314,47153494035810483368894497),(1316,1053963273782313099),(1317,1761475),(1319,990912328639283339),(1322,123709823377561),(1324,118211594559689),(1327,12765561280206010277919),(1329,1917034),(1338,878307482668359705)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574720,get4 s2574720 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574720 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe6c3b9821f1239 0x9ac50f87a704a6 0x15841038669143a 0x88a02bc55b0ee2) (w 0xeb434d851f0386 0x1c4c21683f30806 0xbba034c087066a 0x7fc12889fd059e)) (q (w 0x1dc4034805680ff 0x1ff43c7872b13e6 0x4dc0cb85e30f96 0xcc419b88830166) (w 0x9433f83350e26 0x81c3a280a70ab6 0x6b433440578ac2 0x1fc253826b129e))) (q (q (w 0x1d143b9882b126a 0x1db439f8561040e 0x1e3c39580a713e6 0x65c2f186210bb2) (w 0xcdc44180b3026e 0x19fc19a87130662 0x278a034c55b004a 0x94c0f6821f11d2)) (q (w 0x19a450e826b0fb2 0x1a4255894f035a 0x1d1400080570ff2 0x1cfc3b88561040e) (w 0x1e3c39580a70eda 0x2cc09b81970bc6 0x1c4c19883371106 0x156c012867f066a)))) (q (q (q (w 0x255c213895080af 0x12ac268877280d3 0x3cc0788069094e 0x1584103874500ae) (w 0x188405389f30ee2 0x2cc09b81970bc6 0x1c4c19883371106 0x156c012867f066a)) (q (w 0x15e2ad86bb004b 0x23ec29288d506e1 0x21b4432854b0f2e 0x1cfc140825d0762) (w 0x21b203fc93f0eda 0x1fc19c828f063a 0x13f42074087927e 0x152c3d385870b92))) (q (q (w 0x220c334886d00de 0xa4c147828913ea 0x2044c265065e 0x29e29284cf11ca) (w 0x27344f981f10bc5 0xc04192846f0686 0x152c05385870f5e 0x9f412e858310da)) (q (w 0x1cac19c82850502 0x1d1404384550112 0x1cfc01286bb05d6 0x1dcc25382650eda) (w 0x156c2b082070956 0x113c1bb88f28113 0x27cc1ff877f0e0a 0x43c088811f0d36))))) (q (q (q (q (w 0x19a4395818900d6 0x1aec3a282850506 0x1dcc3b6873f004a 0x156c2b082070956) (w 0x27ca053c08913fa 0x23d4059c7f91266 0x229416c40f39256 0x3cc1b2836706c2)) (q (w 0x1cfc2b082070e8a 0x17243e889cb0eda 0x1dcc35d806f0f4e 0x3ce17580250ab6) (w 0x3cc4b189190165 0x188c4e584ef0736 0x1bc3d385c90fa2 0x7fc3fa82930cd2))) (q (q (w 0x27f405388831056 0x129c25587730112 0xbac2b082070e8a 0x994012855b0d76) (w 0x62c25087f88113 0x253c1b840a782f2 0x1cfc10f882b12be 0x27ca059c8c50eda)) (q (w 0x21b4053876112aa 0xa4c14782890cd2 0x27f405982c90fea 0x15841038745010e) (w 0x942ad86bb05d6 0x21e441808904ca 0x41ff846f1459 0x1cfc2b08207010e)))) (q (q (q (w 0x224462855b0eda 0xc244fe40878e8a 0x444e807f0b5a 0x25540c489f3023e) (w 0xa0c334886d0e56 0x21c142828104fa 0x158410387450112 0x1fe012855b0d76)) (q (w 0xf02043c3090b59 0x21c3c482d1059a 0x47c197872b0612 0x942ad86bb13e6) (w 0xcbc0aa408993fa 0x2ce2ad81790942 0x19a418085ad1139 0x1cac28688070b16))) (q (q (w 0x224469832f06e2 0x1cfc2b082070166 0x1d14462807f0eda 0x156c35d89f3023e) (w 0x181c4fa4089804a 0xce41b8850d0b16 0x23143b6873f11a6 0xb0c31b853a81e7)) (q (w 0x22140dc87f88247 0x156c0bc84410fce 0xafa0a0c9fd13e6 0x48c0a0834f0f6a) (w 0x253c26a83f30806 0xbac2b082070e8a 0x1e44f9811f00fe 0x156c01286bb1106)))))) (q (q (q (q (q (w 0x55404387a48247 0x1cac35d811f0ff2 0x19a433f86050ab6 0x1cac1848523005a) (w 0x1e407989fd0246 0x81c3a280891106 0x27cc08f82eb0ac2 0x226012855b0d76)) (q (w 0xffc4148a41089d 0x158410387450112 0x2dc428408985d6 0x17c2079c3ff089e) (w 0xffc52480f31166 0x81c255855b0e8a 0x29c42940f38ac2 0x162405c86368247))) (q (q (w 0x17ec3f3854910ca 0x1fe4214842d06e6 0x48c334843d07d2 0x1cfc1758745079a) (w 0xe7435d811f0eda 0x158410384ab0ee6 0x22407989f30ab6 0x1fc2974123804a)) (q (w 0x5c4059836c8283 0x3cc4f9811f0f12 0x942ad86bb0112 0x188c43484ca82e3) (w 0x10c406981710b62 0x1d140918141098e 0x158410384ab094e 0x48e03f808901e6)))) (q (q (q (w 0xee426f845b0551 0x220c3fc8155087a 0x29c05984a10cd2 0x1db439f86bb02f2) (w 0x156c2558773094e 0xfcc01280f313e6 0x48c29a874507f2 0x29e0448561040e)) (q (w 0x19a4265843d10d1 0xda430580710c5e 0x1cfc35d839d0212 0x12ac3b984a70eda) (w 0x22407989f30ab6 0xfe41f9802500fe 0x158410387450246 0x131c2974089814e))) (q (q (w 0x1fc175877f099a 0x1d14044800107fe 0x1f1a053c561040e 0x1fe406989cd0222) (w 0x26941d2842d11ea 0x9435d80a7079a 0x22400083ff08aa 0x1d142ad873f0eda)) (q (w 0x2732053c561040e 0xe9447a87f90302 0x15841038745134a 0x2ce2ad876d0e7e) (w 0x1a6c33482ab11e9 0x12943fc81810316 0x405381790166 0x1cfc3b6807f0112))))) (q (q (q (q (w 0x1d142ad80250d76 0x1fe3b88561040e 0x1e22044ca5906fd 0x6940e140a781b2) (w 0xc6c18f80128167 0x48e0db88e281e7 0x224a0a0c15b0219 0x114c227839b08aa)) (q (w 0x184c1cb844a82e3 0x5b435085af0736 0xdd20b8c171021e 0x12920b9c9b90c82) (w 0x156c3384197837e 0x6a62aa82068347 0x6a20d1c1a30cfd 0x17ac4c341a98002))) (q (q (w 0x110c27e860f0a5a 0xc2422f86d7022a 0x13a405c82a48357 0x21941fc8413085a) (w 0xd5424e88ef07ba 0x6fe4d28840835b 0x8340e541d78002 0xad4103407180e2)) (q (w 0x115c22c87ec8397 0x33e06782ac83db 0x281a08cc0010231 0x7c633e8671004a) (w 0x1d720fdc953040d 0x7fe35d86690316 0x68a106c4bf13a1 0x11ac22740d981b2)))) (q (q (q (w 0x88e29f8206843f 0x81a114c3310d45 0x430242519132 0x97638d82538716) (w 0x5e435582530fc5 0x1a34129874484c7 0x19c0bf824d0642 0x93413181790926)) (q (w 0x98e249832100ce 0x972138c33d04a5 0x9340bc82630e32 0x936249832100ce) (w 0x19d212ec42304e1 0x61432641f183e2 0x62433742638ca2 0x18ca131c2630336))) (q (q (w 0x218a138c4ab028e 0x81a13ac8870a9a 0xffc103427d8ff6 0xa2629d82068507) (w 0x81a149c539040d 0x12ac103429f8a7a 0xaa62998550854f 0x45a15ac7ab040d)) (q (w 0x14d410341178a66 0xb0e2998408857f 0x81a164c549040d 0x100c10342cb87f2) (w 0xa8e1518206859b 0x81a167c83d040d 0x135410342d190aa 0xb66246820685a7))))))) (q (q (q (q (q (q (w 0x81a16fc887040d 0x1e3410342e391a6 0xbbe210820685d7 0x81a178c685040d) (w 0x234410342f3882e 0xd5629988c28687 0x23021b0c77f040d 0x18f410343698a66)) (q (w 0xdd63ca820686db 0x81a1bfc405040d 0x2554103438b9052 0xe964538206872f) (w 0x81a1d6c907040d 0x17dc10343b187e2 0xf0645982068773 0x81a1f2c8af040d))) (q (q (w 0x254410343f1929e 0xffe41b820687f3 0x81a201c9a5040d 0x8bc103440590a2) (w 0x102639d8206845f 0x81a207c91d040d 0x28ec103441790ca 0x600082068843)) (q (w 0x81a213c4cd040d 0x229410344419232 0xd6e1ad82068887 0x81a222c977040d) (w 0xff410342398472 0x114e2df820687fb 0x81a22fc4f5040d 0xc74103448d8a32)))) (q (q (q (w 0x128e4cd8206863b 0x81a253c4ed040d 0x120c10344ab898a 0x123e24782068907) (w 0x81a0a4c149040d 0xd8c103406980d2 0x12be294820686c7 0x81a0d6c1ad040d)) (q (w 0x75c10341bf837e 0x94e129820683af 0x81a126c24d040d 0x9c4103425d84ba) (w 0x81e13a820684e3 0x1d7213ac5730c09 0x100421644bf89d6 0x131e1f98108898b))) (q (q (w 0x50e05a814302c9 0x250a265c3d310f1 0x1b92266c3230fae 0x8a2267c6a30662) (w 0x22c32b44d18302 0x7600e834e89ab 0xa0c1d9845f0959 0x3f43d843b38882)) (q (w 0xd3c1de84cd06e2 0xc7417785a50b16 0xc7619186e90de6 0xb94266841f0551) (w 0xc8c18e801d0b12 0x1b9434386710cae 0x5d40c081870316 0x5e435189bd0dde))))) (q (q (q (q (w 0x61c0cf84ce8553 0x6440bd84ce863b 0x1bbc24083bd8d0e 0x1bba20fc671063a) (w 0x6640ca845f89aa 0x117a256c6e90de6 0x1ba4379818102fa 0x117e25686e50452)) (q (w 0x68426744ad883e 0x1a1c24086ef0316 0x98436044d5895a 0xd407684db0386) (w 0x1ba437988bf0e8a 0x27402c80c489b7 0x155c37a44df82ee 0x242c21c827710c2))) (q (q (w 0xb944a185a500be 0xcbc245801d0dfa 0x136c0ba86e50646 0x120426a8657006a) (w 0x107c2568687117e 0x9de0bc86e90de6 0x17c21c82a90e89 0x13344a185a50202)) (q (w 0x1b94191801d05ca 0x22c13b817902ea 0x1b02154c6e90de6 0x1ec03e82370792) (w 0x3b43a2408f811e 0x107e04783c982ee 0xcdc49f82970215 0x10f420f8125018a)))) (q (q (q (w 0xcc437486f30196 0x24c41098102852f 0xab41928327018a 0x23c04d829702ce) (w 0x8dc0a684f68207 0x40c02c80c502ee 0x31427b408f811e 0x137c02c8237029a)) (q (w 0x412047c08f013a 0x1f406286c1018e 0x24c2047c08f00f6 0xcc11b89d513b6) (w 0x5e4154808f005e 0x117c343408f84ee 0xef4338408f811e 0xb6c3774103811e))) (q (q (w 0x19c419886e5033e 0x1bba14bc103011e 0xa5c35181870466 0x5e404786710206) (w 0x9dc0bc82c4811f 0xcc4081c08f0cae 0x68418986ee84ef 0x195c08182770dca)) (q (w 0x6542674103811e 0x195c081868702fa 0x1344377408f811e 0x48412941038d0e) (w 0x1d140bc86e90de6 0x19c40be86570243 0x1a8c343810302f6 0x22f43a241038662)))))) (q (q (q (q (q (w 0x9d4302898d082a 0x1a8c0c886710dd2 0x195c0bc808f02fe 0x1b940cc86ef032a) (w 0x40e37986870206 0x4320a0c141093d 0x5d4372417d82f2 0x3240a685a509be)) (q (w 0x274051814102fa 0x5d20bfc10302f2 0xd3c36086e501d6 0x5e40ac814d018e) (w 0x4340cac10300b2 0xf7a04bc09702f2 0x1ba437980970b52 0xf2204bc10302f2))) (q (q (w 0x314085419982f2 0x1b940ba8199024a 0x150c0be80c90b4a 0x1bcc0bf80970136) (w 0x25e08181790dd2 0x1f603d807d0d81 0x5fe0bc80230215 0x116c08f82ed11e1)) (q (w 0x12c02684510dda 0x1b8c37e817f0d82 0x283c180815d029e 0x1a8c0ba86e5069e) (w 0x31c21e86f900fa 0x24c04786ff0196 0x40c2a186ef012e 0x24e37986e902f2)))) (q (q (q (w 0x12405b80230d81 0x5e4049810c8047 0x5fe2a181748127 0x1ba437985a50dca) (w 0x5040ca41998206 0x24c0818179014a 0x3240cc409382fa 0x31c03e80930206)) (q (w 0x24e081809702fa 0x31c0a680eb0d81 0x1640bc80c5020a 0x250c372817f0206) (w 0x40c37486f300be 0x1bcc47140978126 0x3ae08181790dd2 0x28cc0a0c2410655))) (q (q (w 0x49404d833500ca 0x3ac0ba80c500f6 0x40c04781790676 0x19604980fd012e) (w 0x24f404d802302bd 0x5e417282e70b4a 0x5d2011c0fd0206 0x194372414d91c6)) (q (w 0x8e04b80930046 0x1b142898245055d 0x5dc37181270612 0x1be40ba83350386) (w 0xf3421e83df1262 0x26c04e82650426 0x23c37f86e90de6 0xaf404b809305aa))))) (q (q (q (q (w 0x5e401181050196 0x1f40a640658206 0x31c37486f300ca 0x40c0bc8023020a) (w 0x26c013874480cb 0xaf403286e50b4a 0x5360bc8023012e 0x18c1b887b10e89)) (q (w 0x534360804b0092 0x169449e80a50136 0x19437282e71286 0x41415e80cb018e) (w 0x1bcc04980970046 0x8e08181790dd2 0xdc4360804b00c5 0x1bcc0af80cb018e))) (q (q (w 0x12e08181790dd2 0x1f407380c7020d 0x24f437282e902ea 0x40c0bc81e50096) (w 0x1f407381068097 0xaec18d86e502ea 0x12c49880c91466 0x1d12025c10302f2)) (q (w 0x1b0405b80bf085a 0xbc01a804b0092 0x8c04680910066 0x40c37486f30a86) (w 0x5d411b83c88097 0x40c0bc893d0dca 0x12c0118033005e 0x288406240638242)))) (q (q (q (w 0x5e411b817701f6 0x12c011802f0206 0x6a43f0406580c6 0x3ec1a7809502be) (w 0x5d4372802f01fe 0x5e409080650dfa 0x1bcc08188f500c6 0x1f63748023006a)) (q (w 0xa7c00180bd0f69 0xeec1b8841b05e2 0x1bcc4a182870142 0xe408181790dd2) (w 0x5e4081815f04aa 0xcc01780e50002 0x5d437280630096 0x40c47a812100ca))) (q (q (w 0x1ba401180350de6 0x250c083400380fa 0x40c0bc800300be 0x48403281750dca) (w 0x16941a7400380fa 0x40c0bc80c90202 0x2544a1834e8073 0xe4001816700be)) (q (w 0x18c03281750dca 0x40c0bc80230242 0x195c0bc834a8007 0x295437740238006) (w 0x8c37285110342 0x1032011c0030cae 0x1d1201cc4ff073a 0x24ac43883950f76)))))))) (q (q (q (q (q (q (q (w 0x1b9428881a10dde 0x40c0bc86e90de6 0x12e01180030cae 0x1bd437b80e505d5) (w 0x1cc13785570072 0x1bb437e832f0db6 0xfb42368393071a 0x23c37f86f907de)) (q (w 0xc32b804b0206 0x8e01183bb079a 0xe6377818b0451 0x195c08180230412) (w 0x1bcc374804b0006 0x8c0cb80388047 0x8e00186570096 0x24aa01cc42f0e89))) (q (q (w 0x3b425084a50f62 0x1b940d086ef0e8a 0x5e437486f30662 0x12e00186570206) (w 0x741c680fd0071 0x1284252815d1256 0x1bbc288802302f2 0x195c02586a30316)) (q (w 0x1bcc37481030006 0x60c0cd84ce8007 0xc33880eb0cae 0x8c18e86ee8047) (w 0x48a001c0030ce2 0x23f2011c6f30dd2 0xe600186e5026e 0x2025c0730449)))) (q (q (q (w 0x11b4031c74501ca 0x1ce0d380658942 0x1c203ec0230cad 0x2038c5af0ffa) (w 0x8c23e408d88da 0x1cc35180030f46 0x227403e408f8dc6 0x1d14141844f021e)) (q (w 0x11b403986a30006 0x1f604786ed01ca 0x6cc3a2808d0941 0x1f42d785e30072) (w 0x258a01cc6e301ca 0xe43a280e5011a 0x9e40b986f88073 0xd040ea830104ca))) (q (q (w 0xdbc2d786f70bc6 0xecc376811f0f46 0x1b8c0018137093a 0x1a8c011847d0cae) (w 0x12041f386e500e6 0x1ba401c86ff01ca 0x12043a187450de6 0x51201cc0390dfe)) (q (w 0x23403ec0db1362 0x1b9432b803901ca 0x1940d981b9026e 0x23e03986a30046) (w 0x178a03ec07d0d45 0x1b6c1e6881d00e2 0x1f40018333093a 0x1cc3518137011e))))) (q (q (q (q (w 0x1b9401186570072 0x8e03281b30372 0x19da01cc07f1401 0x19638c868d0322) (w 0x1c617282e7001d 0x1ce00280110bbd 0xa03ec93b0851 0x67c2a2408f8ac2)) (q (w 0x2443e1871e8123 0x64c358409183e2 0x25610f84888127 0x25e0fd80b90809) (w 0x243c04f40a18716 0xf4c1ea86f90cae 0x213c24b409f8de6 0xb4a04fc003013e))) (q (q (w 0x11c04f86ef08d6 0x1b041b98391009a 0xe6c20183c106c2 0xb3c382837108aa) (w 0xa0c37482d1089e 0x2840fd82a3072e 0xf9204fc6f30952 0x2e605081fb0472)) (q (w 0x110c3608909013d 0xa8c14187050782 0x27e37980a103f6 0x28409c83c10759) (w 0x2f4178809e817b 0x2dc202409f8172 0x113c02883c10d82 0x1dc205bc2830882)))) (q (q (q (w 0x1a8a05cc09f054e 0x19242db88750866 0x1154001857d11c2 0x2104377840501a6) (w 0x1bfc47a8687061e 0x27c254837708de 0x1ba405b86f306c2 0xcc40fe86e4817b)) (q (w 0xa6c37e80190d46 0xc3c05e8541053e 0x1b9c35f86f10dc6 0x1a1c22a82830006) (w 0x1bfc42086ef11ea 0x27c254837708de 0x1ba405b86f306c2 0x11e40a240198172))) (q (q (w 0x1a8c36088970736 0x2e400c83350176 0xdcc1e082830006 0x6620280d306c2) (w 0x2914363409f8e8a 0x2e63f3875c816f 0x2ee27088430e59 0x178205ec5610de5)) (q (w 0x12e419988f90aca 0x79c0f481e30976 0x3043b440bf8de6 0x2fc05e81e908a6) (w 0x2fe51b86cc817b 0x3063c4811f0da1 0x1c02062c1af0485 0x58205dc0bb09c2)))))) (q (q (q (q (q (w 0x10437e40db8362 0x57a075c7f501cf 0x6c406d81038292 0x154c243829e8243) (w 0x57c20e80fb0192 0x32c090414582ca 0xa7c191831b0aa6 0xf437f41218c6e)) (q (w 0xc37786ed0dc6 0x11ec2b081498d46 0x1c4007810d0066 0xc8c18f80011256) (w 0x57c06d831b062e 0x441b2805d101e 0x52206dc0bd0362 0x7fc01e414d8046))) (q (q (w 0x27f450087f913e6 0x424f87f10ab6 0xfb40d8814d0ac2 0x3d406980f701b6) (w 0x2f4496403d800a 0xfdc47a8a4e829b 0xc8c0a6847b007a 0xdc41f68a17069e)) (q (w 0x4401b8033042a 0x34c07b80db0362 0x2f400280f501fe 0xf605e88da806f) (w 0xa6206dc2c30001 0x57c02d8059065e 0x3fc01b8983007a 0x2f400280f50362)))) (q (q (q (w 0x4344138070806f 0x1407a81b1006e 0xd542ae4037817a 0x1cc2ae40ff8002) (w 0x12a2039c0bd022e 0xcb4039838b0886 0xed41b880ff0746 0x25fc040816500aa)) (q (w 0x4413d805b0476 0x3fe05e81b1069e 0xcb451a80470289 0x11e0d88283059e) (w 0x141cf8a0300e5 0x45e0ad845080e7 0x23d41f78a310731 0x1cc08b816508da))) (q (q (w 0x32c07d8011008e 0x3c13f82170916 0x6c407e834f0192 0xddc3b84047817a) (w 0x1741f783710732 0x39400081650942 0x3c2458217008e 0x3dc008834f01fe)) (q (w 0x32407d80fd0362 0x1407a80370196 0xddc21a4047817a 0x12841f7803d0ee2) (w 0x8c402a405d8362 0x52a039c8d9073e 0x1fe44f986690fce 0x3fe3f8855b14c6))))) (q (q (q (q (w 0xf0c27885610771 0x20407f83a100aa 0x1cc23d814907de 0x204250805d06e2) (w 0xc8c0d8801101a6 0xcbc05e8317063e 0x32c06480fb01ee 0xc5c31b800501ea)) (q (w 0xdc023815902ba 0x27f43f385a080bb 0x298c3fc89f31412 0xc0409083f30ab6) (w 0x39418b83230292 0x206c22884f9079a 0x26c21c84a1009a 0x56402e828d008a))) (q (q (w 0xc8c18f803d02ba 0x34c01b80fb008e 0xde00280f50362 0x11623d80ff0291) (w 0x1142b084450ee1 0x83c250847b0292 0x1c40868033043a 0xc7c0a9803d029e)) (q (w 0x4b409781b10646 0x8945314045817a 0x1dc44f98a01081e 0x220c4b0847b01ca) (w 0x1284023c34f04ca 0x85413f810d02a2 0x6c4173848b069e 0x1ce05e812280bb)))) (q (q (q (w 0x324007897f008d 0xcbc00080430942 0x2f40d8801d0ac2 0x3f40318042808f) (w 0x114096812f0362 0x34c00280f5006e 0x13c022805d008e 0xdc028812f025a)) (q (w 0x1407a80f701a6 0xcb401c801c806f 0x200ec03d0362 0x16c01c81670032) (w 0x3f403880e5065a 0x2f40d8803d003a 0xee4153890c803b 0xc8c0f0877101ca))) (q (q (w 0xa3c19682a5069e 0x6c400e81e105ce 0x1407b80f5006e 0xde05e8370803b) (w 0xb7a01ec0bd08dd 0x2f40094045817a 0x3e05e800e8027 0x23d2004c0bd0011)) (q (w 0x2f41ba4047817a 0x14605e8946809f 0x260202dc0bd07bd 0x2f4221405d817a) (w 0x3de05e892a8103 0x82207dc0bd0879 0x2f404540ff817a 0x43605e81ea8117))))))) (q (q (q (q (q (q (w 0xe1208bc0bd0935 0x2f41f54121817a 0x4b605e88e28247 0x3ca0a2c0bd096d) (w 0x2f413a40f3817a 0x52e05e81ac8293 0x75a0a6c0bd04b9 0x2f40df414f817a)) (q (w 0x54e05e820682a3 0xd02038c0bd00e1 0x156c39e40bd8da6 0x11c095816282b3) (w 0x58622d81fc82bb 0x8fa0acc1590dcd 0xfe415c82fb1272 0xbac10882930446))) (q (q (w 0x72c1538007000a 0xec40a3804e82e7 0x51e17582a706ce 0x27f44f986df1399) (w 0x6dc2a087f10fea 0x8bc14a8289066a 0x14b4308823b069a 0x257c1ee84a1077e)) (q (w 0x42478037009e 0x5cc1f98147080e 0xa9c00582eb0422 0x72c0fc8005000e) (w 0x13c2f3810c82eb 0x101c000848f047a 0x1c0ba8173028e 0xbac10882a7000a)))) (q (q (q (w 0x4423404f8396 0xfc41ad895f006e 0xbac0e5833304be 0x43602782a712ae) (w 0x341fc8147080d 0x97c207895f074e 0xa9c4ab81cb0666 0x1272027c10d009e)) (q (w 0x101c022810d8b02 0xddc1d3836d001a 0x103c13e8037071a 0x13c1ab82a712be) (w 0xe9c002837c828f 0x13c4af840f0596 0x5ce153814706ce 0x1fc44d683cb02dd))) (q (q (w 0xcd424e80d302f2 0xfe4441842d0942 0x7dc26e81f506fa 0x9f41b98507041a) (w 0x13c4af840f0736 0x51c17982f106ce 0x5cc0a982a70526 0x138c4ce83f882a7)) (q (w 0x9f40a9851503be 0xa9c0a3836712be 0x257c207835102e6 0x1eb41944153854e) (w 0x104c250834905ee 0x20c428582c90b12 0x51c17982f102a6 0x9220a3c2a704fa))))) (q (q (q (q (w 0xdc16d81c10592 0x1284209838d07da 0xdb20a9c357093a 0x54c17885810002) (w 0x140c0a382a705f6 0xda0a9c04f0a12 0xa24179810d071a 0xd5c153850902a6)) (q (w 0x94424e410d809e 0xd5c08680838106 0x20a086c2a7009e 0x20e0278357054e) (w 0xfc20a9c2a70761 0xe940a9827105f6 0xa9c1b3836b05e6 0x51c04184f3021a))) (q (q (w 0xa9c0f088f882a7 0x222c01b416f854a 0x54c041804f06ae 0x82c12c88f882e7) (w 0x23a41c783a500ba 0x13c1ab82a706ca 0x51c04184f3021a 0x5b2027c17302a6)) (q (w 0x235a02ec075023a 0x1272041c15901aa 0x22840b540d580b6 0x4763c5816c821b) (w 0x269a0a3c05b093d 0x4a60c281290f02 0x1a9a0a9c2cd039d 0x98c33a865b0306)))) (q (q (q (w 0x5d602c808482e7 0x5f63558a750ced 0x60c3af80730cd5 0x1d0435e8a23030e) (w 0x1fcc463803682ff 0x10b44768152830b 0x14241a183a10fe6 0xa9c171818512be)) (q (w 0xb341b1804482a7 0x5ba022c2a7001a 0x27da0b7c2a5061a 0x8ac0b783b903c2) (w 0xb2c0c2836512be 0x11430f82a707f2 0x6120b7c8ed0fe6 0x28440b74185895e))) (q (q (w 0x1fcc282861f076e 0x23b40228185054e 0x1140e780530686 0x6144af88ed0fe6) (w 0x179a029c153054e 0x150414441538af2 0x5160a9814482df 0x23b4014837b0395)) (q (w 0xb1c10c81068053 0x10b20a9c0c70366 0x3c4029418581d2 0x12940a784a08323) (w 0x656166842c8327 0x564110419781d2 0x66e0ac85968333 0x16420cfc1590be9)))))) (q (q (q (q (q (w 0x56415841a182b2 0x6a60ac858c834f 0xd7a0d6c15904b5 0x56410141b182b2) (w 0x6e60ac8460836f 0x6a0dfc1590a2d 0x5640f6401b82b2 0x7060b484b282b3)) (q (w 0x720e1c1690a01 0x704049401d801a 0x36e06d89788127 0x7061a3831100cd) (w 0x27620e5c283089d 0xa3414386d9022e 0x1cb401780610136 0x149c0c5818d0cd6))) (q (q (w 0x213435e81790ebe 0x1d043ea8261006e 0x5fc34084af02f2 0x9c3ea417f832a) (w 0x1df20bfc17f032a 0x220a0bfc17f0aaa 0xa9c1fc418b9382 0x1af40c6872c832b)) (q (w 0x17c1938166831b 0x73e1e9817082cf 0x27720eac0f10989 0x1e8c3c480770342) (w 0xbc15e405d80ba 0x61c02b407781de 0x179400141878006 0x63c3344187830e)))) (q (q (q (w 0x60c32e418f8d36 0x25fc51241838d56 0x61c3fc41a1869e 0x61c5258072830f) (w 0x128417a8498830f 0x12942b0814e83af 0x5ec001868d0942 0x61c049817903ae)) (q (w 0x1292049c3310346 0x23407b846d06d2 0x68c0c18179011b 0xcc404980e3096a) (w 0xcc404980e30942 0x234250409382f2 0x64a071ca4b011b 0x5e407184fb011e))) (q (q (w 0x38c2b0814c81c7 0x38e00181790126 0x42c077801d03b1 0x292c01982e709ae) (w 0x4fa019c1790126 0x1c408b80610f62 0x3f4485809b0146 0xd3c02180cb0202)) (q (w 0x31c0b3801280e3 0x13240ba8164827f 0xb9409f8071004e 0x4fe191832f069e) (w 0x594172805f0db1 0xc7c36c414d869e 0x3a40bf414f8636 0x1c20b3c4c90092))))) (q (q (q (q (w 0x1b640b3805f016a 0x53c1a7814d05ca 0x24c5258033027e 0x124038414d82f2) (w 0x17c0b28143016a 0xd3c17286cb0093 0xc7c02440b59426 0x116c0d082e50eaa)) (q (w 0x38c525814d016a 0x115401981790126 0x9e01381da8093 0x4bc095834f13e2) (w 0x50e2b080a0816b 0xb94001814d8c4a 0x12440ed41678126 0x4ac09780b502ce))) (q (q (w 0xd3c02480331496 0x21205ac09302f2 0x10bc1c680a3065e 0x40407e8117006e) (w 0x18402f80590196 0xd3c05a8165036a 0x11540bc80931496 0xc6c18f814c810b)) (q (w 0xc02480850147 0x28c00140498066 0x27c41a740858066 0x28e0498179010a) (w 0x76c01780271215 0x4043d880a4804f 0x4bc0b2815f008e 0x28c02f8027003a)))) (q (q (q (w 0x2141a780931496 0x265c0ae402782f2 0x21401380e9018e 0x9e0bc80931496) (w 0x4c02f86191465 0x36a009c0e9018e 0x10e021842d082a 0xee426489cf0c49)) (q (w 0xb0c06d813f00e2 0x1ed402180cb085a 0x10e1a782e50026 0x3bc00e81db13e1) (w 0xd3c17280130086 0xcc0bc80931496 0x16c40c54013804e 0x34c2b08409065e))) (q (q (w 0x2642021c54f023e 0x167c31f829d02de 0x189452f860f0f96 0x10c455854f023e) (w 0x284c31b814f0eaa 0xc6c18f89ab01e6 0x9c00983010646 0xcc07180030092)) (q (w 0x3bc43f4013865a 0x3240748106804f 0x77400e81068087 0xb9406480270086) (w 0x9e0a18002803b 0x24c525801d13dd 0xa1c01981790006 0x106421640138026))))))))) (q (q (q (q (q (q (q (w 0x6043fc401d81a2 0x4c4e6403381c6 0xf409d40138066 0xd84202837701d2) (w 0x4c02b40338506 0x156c0ff40138006 0xc607780308087 0x38c00980430005)) (q (w 0x74c0e883b88027 0x4e19880128087 0x86a024c8f70ee1 0x17c01b800906f2) (w 0xe22004c00b00c2 0x12941a3405f82f2 0x124009817900be 0x18625283da80bf))) (q (q (w 0x124009817900be 0x4c0bc806080bf 0x56c01840618092 0xc6005849f01ee) (w 0x42c08280cb0011 0xc41a3802f00ee 0x5e402f806101de 0x124a004c0490026)) (q (w 0x4c0bc8009094a 0x3dc25040098092 0x4c0bc834700ce 0x241ca80490016) (w 0xf6c03983208013 0x2c0098009005e 0x1cc0b940098092 0x2c009802f8642)))) (q (q (q (w 0x36c21540318092 0x32c250846d01ee 0x3bc082800b000e 0x7400481790062) (w 0x1c0bc803101de 0x23b403640078012 0x1c00983db01de 0x4ac22640078092)) (q (w 0x264c05f40098802 0x4c24980070012 0x4bc047848c8013 0x4c2498007017e) (w 0x1044023400b8012 0x2c00a80e9018e 0xd1c24983db0012 0x2540bf40098026))) (q (q (w 0x3407484010256 0x2e009849307b6 0x72a00ec18d0ebd 0x2fc23b812f011e) (w 0x124c003800b003a 0x3240a0400b8026 0x7602c80c502ca 0xe3400e84470851)) (q (w 0xdc01a809d0136 0x164026839f13ae 0xd1c24983db02f2 0x762bb83590026) (w 0xc60238035058d 0xc40b182b70279 0x2fc06384010186 0xf6c0038179003a))))) (q (q (q (q (w 0xd6400983470926 0x4ac05f401d8aee 0x24005801d025e 0x2600380130926) (w 0x2e004846d1379 0xc8403380110291 0xb042ea401d8026 0x1c009800b003a)) (q (w 0x524033400b8012 0x5600a80130642 0x100400a846d11fd 0x63a004c0090016) (w 0x119c0a8805b0aaa 0x68c0bc84a1094a 0x3b442b801300ca 0x74c013400b885a))) (q (q (w 0x1c0058135002b 0x23c141400b83aa 0x1c00a400b8016 0x12a200ac00903aa) (w 0x129c23884750102 0xc2b081cb0142 0x2dc3664015802a 0x2c4076817700f6)) (q (w 0x1c00980150122 0x24005817903aa 0x49c05b8132802b 0x7540058015026a) (w 0x2600380130012 0x33a005c0250005 0x4642504015824a 0x26001800902f2)))) (q (q (q (w 0x4b200ec08f0499 0x26a2013ca4b02f2 0x5e407482c702a6 0x6243634031800e) (w 0x167200bc5d5002e 0x5f401740358026 0x2c0048034805f 0xfec02d84a48013)) (q (w 0x2e211833d02f2 0x2c2ea80730581 0x1c0098423067a 0xc4252400b806a) (w 0x5e40058067002e 0xbc01a80070026 0xd2003c0350026 0x2e009801d004e))) (q (q (w 0xd4005808d00cd 0x4c0bc80070022 0x1b02003c009066a 0xb32004c049004a) (w 0x24078842d01ca 0x65420b88208013 0x77c072852b054a 0x8401d809903c2)) (q (w 0x2e214808907c2 0x33407281030559 0x26c148828b001e 0x3ec092800d0016) (w 0x16405980ed00fa 0x440d2800500f6 0x1fe401280ea800b 0x1f41e680051412)))))) (q (q (q (q (q (w 0xcc419a81a5000e 0x16403d83371106 0x1600480b301da 0x6416580630029) (w 0x694002802501ca 0x1600480b301da 0x95a004c2a70289 0xda005c1c7038a)) (q (w 0xa141238807095e 0xcfc4ff865701a6 0x1bc435f845d037e 0x1fe43fa89cd1402) (w 0xe40b4849306b6 0x1bfc0fe86fc801b 0x161405d87f90fea 0x3e01c81690926))) (q (q (w 0x70c007800d0dd9 0x3601c874501ca 0x1a5c3ac845d037d 0x3740ce81c90ec6) (w 0x16c431187d10386 0x6ec2d985cb0016 0x1a2005c1690926 0x14c0148009008a)) (q (w 0x220c260800b054e 0x3444180790dda 0x2e07287450072 0xb2c1778485082d) (w 0xa0426e88090246 0x18c251835d1262 0x5843fc400d8e8a 0x1fd437e89fd0612)))) (q (q (q (w 0x5a40068a01001f 0x2e01c80e50016 0x167400581690671 0x52a005c9f302d2) (w 0x6aa006c7450dd2 0xe7432b89cd07d2 0x27f4531806b0046 0x47c027800d0fea)) (q (w 0x2c07280391402 0x5e42c781c0801b 0x27cc0058169001a 0x34c02987448017) (w 0x1bac1c18200801b 0x4741828303102e 0xf5c40284490b66 0x11fc33487a304f2))) (q (q (w 0x2822008c6d5023e 0x20bc02a40138016 0x12f41cd80590456 0xfcc16680c10be2) (w 0x5a41538029084e 0x42445a83c4802b 0x17f44e680150ee6 0x16c42d9845d1002)) (q (w 0x1d143fc87890f8e 0x25ea00aca01023e 0x17f430983c50702 0xfd4084860b0f96) (w 0x6a40cd81590c06 0xeac350845700ea 0x38406f8773073a 0x7bc4418015001a))))) (q (q (q (q (w 0x1dac36a86fd0022 0x1fe41e985590982 0x67a00aca01023e 0x10dc2ba810d07c6) (w 0x16bc22b84590ae2 0x47c3c487c70f22 0x21f405782e0802f 0x2004309810912f6)) (q (w 0xaca00ec5b10b5e 0x9cc36e83030bfa 0x67c1b980ad0152 0x10dc21788ad00ba) (w 0x15b42b485710876 0x115c00b80d30ab6 0x861e983ab08b2 0xdcc3e584c70861))) (q (q (w 0x844bd84cb0c26 0xe741d58459003a 0x5c06980530dee 0x542ad86f10d7e) (w 0x1d142ac8a0107a6 0x4c07289f30ff2 0x4dc1ec869a802b 0x178c4fe808b00e6)) (q (w 0x1bf439f85af010e 0x6f42578146802f 0x29c3c4867f01a6 0x1cfc37e8011002e) (w 0x352008c11f0e8a 0x1b5a00ec6e905b2 0x1a1c00e86ff09fe 0x442ad80230cae)))) (q (q (q (w 0x28041ce811f10ba 0x13c53189f300c6 0x2c2608013002a 0x1d12005c7f501ca) (w 0x2e0058007800e 0x461e78463092d 0x1664009c1ad0371 0x1d1200ac01105ba)) (q (w 0x2c07282a70142 0x8601c86fc803b 0xb44fe80330cfd 0x1a6c08883070962) (w 0x1bf4389873f02d2 0x17c2012c74507a6 0xa0c1bf8a490056 0x185418487a8804f))) (q (q (w 0x115423b851d0efa 0x1c4c3a28025004e 0x843bb87730eba 0x5a40aa80e50016) (w 0x74c0fd401d803a 0x100c00f402183a2 0x156c00c401f86ee 0x39400e80258e8a)) (q (w 0xe404f401d8016 0x7600e87f4804f 0xb623384690101 0xbe00580e5004d) (w 0x5c0b580d30809 0xe6c087885d0cd2 0x282401684410396 0x743a28a01004a))))))) (q (q (q (q (q (q (w 0x1fd4017800b01ca 0x11742bf400b800e 0x1ddc0e7875c802f 0x2e0058770803b) (w 0xbe42e82a10cd1 0x28244f9839d1416 0x401c8a630ab6 0xc63a280e5009e)) (q (w 0x1bdc019c2350985 0xc437686e3006b 0xc626080e5009e 0x112c087839b005d) (w 0x2824141802d089e 0x39401c80250e8a 0xc4072809f0062 0x298c26982ea805f))) (q (q (w 0x13f44c483730a36 0x220c2c580790616 0x17f44e6832f0646 0x16cc05c84bf102e) (w 0xf4c4f9816b0f8e 0xe1c35040318ff2 0xc40068773073a 0x27cc5048a0b07a6)) (q (w 0x1fe401c855b00c6 0x1304019400d805e 0x11419780688063 0xce153802900a6) (w 0x26d4441850f12ad 0xa9c0198009065e 0x1d140188a630052 0x1bbc3c485b30bfa)))) (q (q (q (w 0xd2018c6e30dda 0xc4069874500a6 0x1b8c376802f0982 0x72006c0e5001a) (w 0x280403f87450506 0xcbc4418079004a 0x760068561005e 0x27a017c4050e89)) (q (w 0x1c006801d01ca 0x34c017400d8ee2 0xbe2008184803b 0x15a018c5670679) (w 0x74c0e64033801a 0xe61278956806b 0x128201dc24f00d1 0xcc11440458002))) (q (q (w 0x64401d400d801a 0xce153802900a6 0xee006800b00ad 0x340058a3f0fe1) (w 0x1260d38494808f 0xec006800b0d45 0xec00686e48017 0x1564da80e6809b)) (q (w 0x1be4023804d0076 0x13601d86ef0076 0x1bb433c81150f6d 0x1a1c00c8033060e) (w 0x8c072874504da 0xec00686e50dc6 0x2c0238771009a 0x1362019c03b0df2))))) (q (q (q (q (w 0x8c32b86870cf2 0xec00686e50dc6 0xec0014047947e 0x4400940338066) (w 0xf54135804a8027 0x5c34380050cae 0x28fc37b8679073a 0x1d14376800f0012)) (q (w 0x1b9437186ef004e 0x394005803b001a 0xca002c0330ee2 0x11a004c0e5004e) (w 0x2402780631376 0x1dc4072800b0066 0xe01d8003000a 0x8b40014005865a))) (q (q (w 0x2e15a80028013 0xa006c1390005 0xc64001400f8262 0x9e1258002802f) (w 0xa019c3350005 0x2424001403b85fa 0x12e5088002808f 0xa026c2f90005)) (q (w 0x228c00140578956 0xe5c01580428007 0x2922015c283012e 0xa0c015855305e2) (w 0x1a1a015c39707ca 0x95a021c6ed0e6a 0x5405e405b8332 0x184c009826704d2)))) (q (q (q (w 0x89c12b40158bc6 0x35c2e2808303e6 0x16f40f9805a80bb 0x46a02dc269124a) (w 0x186c2f5805b05ba 0x35c134805d0026 0x16bc0b688450156 0x543c78079002a)) (q (w 0x16e1e881b08027 0x1d743a883a90ef9 0xa9c1bb803880bb 0x3d202fc0e5004e) (w 0x1dc4153805300ae 0xa43b8406181ca 0x1863a280e500c2 0x1fe2020c9b50081))) (q (q (w 0x282401381ef00aa 0xaac01e835280ab 0xf54132852d0cd2 0x19fc0b88425079a) (w 0x1e400c80250506 0x10a201ec02701ca 0x4841bb88c5057e 0x5c24180038006)) (q (w 0x44f989e9139a 0x1fe45318079007a 0x1d14072802700aa 0xf63fa83db00c2) (w 0x1eca02ac0790409 0x19fc36a80150b5e 0x1e42ad80550ed6 0x10ec1a283a8802b)))))) (q (q (q (q (q (w 0x6437e80130dda 0x5435f86f10ce2 0x4dc3fc8a6313fa 0x184260802701ca) (w 0x1d1401e87f507b6 0x2822009c7f10ee2 0x39401381ef0296 0xf6089836e802b)) (q (w 0x6401186ed0d0e 0x39403c80150dee 0x4c03087f5004e 0xc5403989cc802b) (w 0x4a44d889fd0cd2 0x9c06c82d70ab6 0x64011804280c7 0x1e403186f70dfe))) (q (q (w 0x543fa80e5004e 0x1d1400980610346 0x4e01987f1000e 0x56072802d0395) (w 0x2a009c0050025 0xa0c0fd8029008e 0x2e3a280e5054e 0xa0c01780470041)) (q (w 0x158c07280130782 0x244af400b8016 0xb8c02f8035006e 0x394153802900ae) (w 0xdcc1cd84788013 0x116c3c940198096 0x14c00480d313fa 0x1d143fc8a0913e6)))) (q (q (q (w 0x2c07280270fe2 0x6421040098ee2 0xa402b80d30072 0x24013874500a6) (w 0x1fc43b880e5054e 0x2c02787708013 0x4a004c00901ca 0x22005c0e5032e)) (q (w 0x7bc5044009800e 0x1be200cc0270fea 0x1b9437786fd0082 0x14200cc0270032) (w 0x394141803b003e 0x1434239858a803f 0xff414f804d0102 0x1d140728283003e))) (q (q (w 0xaac090401f8032 0x1a6c334801705de 0x1544f4826504d6 0x298c4f9855b00f2) (w 0x4c07280270ff2 0x7c3fa80190012 0xbbc00140218e8a 0x27144f48687002e)) (q (w 0x39400980270002 0x1d1437680090dee 0x6401086ef003e 0x115427e80488007) (w 0x1fa41ff81cb0a62 0x5e2d786130b62 0xc544b481b710cd 0x43c00789cd08ca))))) (q (q (q (q (w 0x16ac2f18613002e 0x1dac4fe85b10b5e 0xf3413280250daa 0x3c00e8844801f) (w 0x1e40b883cf07a2 0x9c3fa87f900aa 0x39414180190006 0x3e072809f0e8a)) (q (w 0x174008840b00b5 0x17f4309843f078e 0x16c42d985af1002 0xe740ab876b08b6) (w 0x4c07c802700f2 0x27f422d855b0846 0x3c3fc8a6313e6 0x463a280090006))) (q (q (w 0x16406388cf0d81 0x43c0d7816502c6 0x27141d7803f0cae 0x422d8013004e) (w 0x1a1c3a286ed01ca 0x116c0fe8301062a 0x1bdc37e86ff0dda 0x3c00886e50dde)) (q (w 0x1fc43b880090006 0xecc24e4001800e 0x8ca001c46b01ca 0x1d12007c0130366) (w 0xf2001c0010006 0x196c345871d00de 0x22c00480270e4e 0xc000800f0026)))) (q (q (q (w 0x5e32a82048023 0x394013814b12c2 0x4400080130116 0x52c17f40198e8a) (w 0x18d408e87450ade 0x1bb4135801b0226 0x195c42c86870dfa 0x4400c86bf0de2)) (q (w 0x22c07280270006 0x1fc4000800f0026 0x5400681d28007 0x39401588cf0016) (w 0x400487450026 0x6f4022400b8006 0x39400580010026 0x8c07f8016801b))) (q (q (w 0x27cc4fe8735139a 0x9c006896114c6 0xc00080090026 0x1dc43a287f50016) (w 0x1401980070fe2 0x437480310003 0x0 0x0)) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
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
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h39 h59 h91 h95 h108 h124
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2574720 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u18 Z972 18),Z2103,Z3697⟩,⟨(R Z350 u103 103),Z1215,Z2371,Z3939⟩,⟨Z605,Z1500,Z2776,Z4050⟩,⟨Z781,(R u34 Z1801 34),Z3220,Z781⟩⟩,⟨⟨(R u65 Z118 65),Z1027,(R Z2166 u108 108),Z3801⟩,⟨Z403,Z1268,(R (R (R Z2484 u108 108) u111 111) u128 128),Z3962⟩,⟨Z639,Z1541,(R (R Z2884 u55 55) u64 64),Z4071⟩,⟨Z797,Z1888,Z3341,Z797⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z1113 82),(R (R Z2299 u47 47) u61 61),Z3874⟩,⟨(R u65 Z452 65),(R u82 Z1331 82),Z2594,(R Z3984 u91 91)⟩,⟨Z669,(R (R Z1629 u31 31) u64 64),Z2965,Z4102⟩,⟨Z823,(R u98 Z1948 98),Z3498,Z823⟩⟩,⟨⟨Z288,(R u95 Z1172 95),Z2341,Z3909⟩,⟨Z529,Z1413,(R Z2697 u124 124),(R Z4032 u124 124)⟩,⟨Z719,(R u98 Z1730 98),(R u63 (R u59 Z3031 59) 63),Z4142⟩,⟨(R u82 Z907 82),Z2053,Z3613,(R u82 Z907 82)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u18 Z986 18),Z2115,Z3735⟩,⟨Z377,Z1223,Z2377,Z3945⟩,⟨(R Z615 u108 108),Z1504,Z2787,Z4056⟩,⟨Z785,(R u34 Z1814 34),(R (R Z3226 u125 125) u128 128),Z785⟩⟩,⟨⟨(R u65 Z128 65),Z1043,(R (R (R Z2217 u108 108) u111 111) u123 123),Z3809⟩,⟨(R u1 Z408 1),(R u18 Z1293 18),Z2512,Z3967⟩,⟨Z650,Z1547,(R (R Z2906 u119 119) u128 128),Z4075⟩,⟨Z808,(R Z1901 u103 103),Z3445,Z808⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1120 82),Z2309,Z3879⟩,⟨Z497,(R u59 Z1345 59),Z2630,Z3992⟩,⟨Z695,(R u95 Z1635 95),Z2997,Z4126⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R (R u39 Z1983 39) u47 47) u55 55),Z3538,(R u18 (R u1 Z838 1) 18)⟩⟩,⟨⟨Z300,Z1187,Z2357,(R Z3916 u124 124)⟩,⟨Z542,(R (R Z1442 u91 91) u124 124),(R (R Z2721 u55 55) u61 61),(R Z4037 u91 91)⟩,⟨Z724,(R u98 Z1737 98),(R u59 Z3074 59),Z4148⟩,⟨(R u82 Z914 82),Z2057,Z3618,(R u82 Z914 82)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u82 Z1000 82),(R u34 Z2132 34),Z3756⟩,⟨Z385,Z1227,Z2435,Z3952⟩,⟨Z621,Z1513,Z2802,Z4061⟩,⟨Z789,(R u98 Z1829 98),Z3319,Z789⟩⟩,⟨⟨Z176,Z1071,(R (R Z2222 u111 111) u123 123),Z3830⟩,⟨(R u1 Z424 1),(R u18 Z1306 18),(R u34 (R u18 Z2551 18) 34),Z3972⟩,⟨Z654,(R u127 (R u95 Z1589 95) 127),(R Z2911 u128 128),Z4084⟩,⟨Z815,(R u34 Z1923 34),Z3462,Z815⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1151 u31 31) u55 55),(R (R Z2326 u111 111) u125 125),Z3897⟩,⟨(R Z510 u66 66),(R u59 Z1357 59),(R (R Z2646 u119 119) u123 123),Z4006⟩,⟨Z704,(R u34 (R u1 Z1663 1) 34),(R Z3015 u124 124),(R Z4131 u124 124)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u39 Z2016 39),Z3553,(R u82 (R u65 Z864 65) 82)⟩⟩,⟨⟨(R u39 Z309 39),Z1196,Z2362,(R Z3923 u91 91)⟩,⟨Z551,(R (R Z1470 u31 31) u61 61),Z2733,(R Z4042 u91 91)⟩,⟨(R (R Z750 u31 31) u47 47),(R u98 (R Z1745 u66 66) 98),(R u59 Z3081 59),(R Z4156 u124 124)⟩,⟨Z935,(R Z2062 u103 103),Z3633,Z935⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u82 Z1010 82),(R u98 Z2152 98),Z3763⟩,⟨Z398,Z1231,(R (R Z2460 u47 47) u64 64),Z3957⟩,⟨Z631,Z1536,Z2875,Z4066⟩,⟨Z793,(R Z1850 u108 108),Z3328,Z793⟩⟩,⟨⟨(R Z190 u66 66),(R u18 Z1095 18),Z2241,Z3854⟩,⟨(R u65 Z446 65),(R u82 Z1323 82),(R u98 (R u82 Z2577 82) 98),Z3978⟩,⟨Z664,(R u95 (R Z1600 u91 91) 95),(R (R Z2959 u123 123) u125 125),Z4093⟩,⟨Z819,(R u98 Z1938 98),Z3488,Z819⟩⟩,⟨⟨Z275,Z1156,Z2331,Z3902⟩,⟨Z518,Z1401,Z2671,Z4016⟩,⟨Z714,(R u98 (R u65 Z1692 65) 98),(R u63 (R u59 Z3024 59) 63),Z4136⟩,⟨(R u82 Z901 82),Z2025,Z3589,(R u82 Z901 82)⟩⟩,⟨⟨(R u39 Z320 39),Z1202,Z2367,Z3929⟩,⟨Z565,(R u95 Z1476 95),(R (R Z2750 u119 119) u125 125),(R Z4046 u91 91)⟩,⟨Z777,Z1781,(R (R Z3198 u61 61) u64 64),Z4164⟩,⟨Z962,Z2093,Z3680,Z962⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u18 Z981 18),Z2106,Z3706⟩,⟨(R Z351 u103 103),Z1217,Z2374,Z3940⟩,⟨Z612,Z1501,Z2781,Z4051⟩,⟨Z782,(R u34 Z1802 34),Z3222,Z782⟩⟩,⟨⟨(R u65 Z125 65),Z1032,Z2170,Z3803⟩,⟨Z404,Z1280,(R (R Z2485 u111 111) u128 128),(R Z3964 u91 91)⟩,⟨Z645,Z1542,Z2897,Z4072⟩,⟨Z804,Z1898,Z3397,Z804⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1114 82),(R (R Z2300 u47 47) u61 61),Z3875⟩,⟨Z455,(R u82 Z1332 82),(R u59 Z2608 59),Z3985⟩,⟨Z670,(R (R Z1630 u31 31) u64 64),Z2966,Z4118⟩,⟨Z828,Z1955,Z3500,Z828⟩⟩,⟨⟨Z293,(R Z1178 u119 119),Z2343,Z3911⟩,⟨Z531,Z1418,(R Z2699 u124 124),(R Z4034 u91 91)⟩,⟨Z720,(R u98 Z1732 98),(R u63 (R u59 Z3035 59) 63),Z4143⟩,⟨(R u82 Z909 82),Z2054,Z3614,(R u82 Z909 82)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u82 Z997 82),(R u34 Z2119 34),Z3738⟩,⟨Z378,Z1224,Z2378,Z3946⟩,⟨(R Z616 u108 108),Z1507,Z2788,Z4057⟩,⟨Z786,(R u34 Z1815 34),(R (R Z3227 u125 125) u128 128),Z786⟩⟩,⟨⟨(R u65 Z129 65),Z1065,(R (R Z2218 u108 108) u111 111),Z3816⟩,⟨(R u1 Z417 1),(R u18 Z1297 18),Z2525,Z3968⟩,⟨Z651,Z1548,(R (R Z2907 u119 119) u128 128),(R Z4077 u124 124)⟩,⟨Z810,(R u34 Z1917 34),Z3452,Z810⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1121 82),(R (R Z2323 u111 111) u125 125),Z3881⟩,⟨Z498,(R u59 Z1350 59),(R (R Z2641 u119 119) u123 123),Z3998⟩,⟨Z701,(R u95 Z1637 95),Z2998,Z4127⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R (R u39 Z1984 39) u47 47) u55 55),Z3540,(R u18 (R u1 Z840 1) 18)⟩⟩,⟨⟨Z305,Z1190,Z2358,Z3917⟩,⟨Z543,Z1447,(R (R Z2722 u55 55) u61 61),(R Z4039 u91 91)⟩,⟨(R (R Z747 u31 31) u47 47),(R u98 Z1739 98),(R u59 Z3075 59),(R Z4149 u124 124)⟩,⟨(R u82 (R Z916 u66 66) 82),(R Z2059 u103 103),Z3619,(R u82 (R Z916 u66 66) 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u82 Z1007 82),(R u34 Z2137 34),Z3758⟩,⟨Z389,Z1228,(R (R Z2456 u47 47) u64 64),Z3953⟩,⟨Z622,Z1515,Z2804,(R Z4063 u124 124)⟩,⟨Z790,(R u98 Z1837 98),Z3321,Z790⟩⟩,⟨⟨Z184,(R u18 Z1081 18),Z2229,Z3831⟩,⟨(R u1 Z426 1),Z1311,(R u34 (R u18 Z2557 18) 34),Z3974⟩,⟨Z657,(R u127 (R u95 Z1594 95) 127),Z2912,Z4086⟩,⟨Z816,(R u98 Z1932 98),Z3464,Z816⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1153 u31 31) u55 55),(R (R Z2328 u111 111) u125 125),Z3899⟩,⟨Z512,(R u59 Z1361 59),Z2647,Z4008⟩,⟨Z707,(R u34 (R u1 Z1668 1) 34),(R Z3017 u124 124),Z4132⟩,⟨(R u82 (R u65 Z866 65) 82),(R u39 Z2019 39),Z3560,(R u82 (R u65 Z866 65) 82)⟩⟩,⟨⟨(R u39 Z310 39),Z1197,Z2363,Z3924⟩,⟨Z556,(R (R Z1471 u31 31) u61 61),Z2736,(R Z4043 u91 91)⟩,⟨(R u95 Z756 95),Z1746,Z3085,(R Z4160 u124 124)⟩,⟨Z941,Z2064,Z3639,Z941⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u82 Z1011 82),(R u98 Z2160 98),Z3764⟩,⟨Z400,Z1235,Z2476,(R Z3959 u124 124)⟩,⟨Z632,Z1538,(R (R Z2880 u55 55) u64 64),Z4068⟩,⟨Z794,Z1852,Z3335,Z794⟩⟩,⟨⟨(R Z191 u66 66),(R u82 Z1103 82),Z2242,Z3866⟩,⟨(R u65 Z447 65),(R u82 Z1325 82),(R u98 (R u82 Z2583 82) 98),(R Z3979 u124 124)⟩,⟨Z665,Z1606,(R (R Z2960 u123 123) u125 125),Z4094⟩,⟨Z820,(R u98 Z1942 98),Z3489,Z820⟩⟩,⟨⟨Z281,(R u95 Z1157 95),Z2332,Z3903⟩,⟨Z519,Z1404,Z2679,(R Z4017 u91 91)⟩,⟨Z715,(R u98 (R u65 Z1694 65) 98),(R u63 (R u59 Z3025 59) 63),Z4137⟩,⟨(R u82 Z902 82),Z2031,Z3591,(R u82 Z902 82)⟩⟩,⟨⟨Z328,Z1210,Z2368,Z3930⟩,⟨Z593,(R u95 Z1484 95),(R (R Z2752 u119 119) u125 125),(R Z4047 u91 91)⟩,⟨Z778,Z1792,(R (R Z3199 u61 61) u64 64),(R Z4165 u124 124)⟩,⟨(R Z964 u91 91),Z2094,Z3682,(R Z964 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u18 Z983 18),Z2109,Z3726⟩,⟨(R Z352 u103 103),Z1218,Z2375,Z3942⟩,⟨(R Z613 u108 108),Z1502,Z2782,Z4052⟩,⟨Z783,(R u34 Z1810 34),(R (R Z3224 u125 125) u128 128),Z783⟩⟩,⟨⟨(R u65 Z126 65),Z1038,(R u59 Z2173 59),Z3806⟩,⟨Z405,(R Z1282 u91 91),(R (R (R Z2486 u108 108) u111 111) u128 128),Z3965⟩,⟨Z646,Z1545,Z2898,Z4073⟩,⟨Z805,(R Z1899 u103 103),Z3399,Z805⟩⟩,⟨⟨(R u65 Z226 65),(R u82 Z1115 82),(R (R Z2302 u47 47) u61 61),Z3877⟩,⟨Z459,(R u82 Z1334 82),Z2610,Z3986⟩,⟨Z671,(R (R Z1631 u31 31) u64 64),Z2978,(R Z4122 u124 124)⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R (R u39 Z1979 39) u47 47) u55 55),Z3506,(R u18 (R u1 Z833 1) 18)⟩⟩,⟨⟨(R Z296 u66 66),Z1182,Z2345,Z3913⟩,⟨Z536,Z1432,Z2700,(R Z4035 u91 91)⟩,⟨Z721,(R u98 Z1735 98),(R u63 (R u59 Z3036 59) 63),Z4144⟩,⟨(R u82 Z910 82),Z2055,Z3615,(R u82 Z910 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z998 82),(R u34 Z2128 34),Z3739⟩,⟨Z380,Z1225,Z2379,Z3948⟩,⟨(R Z617 u108 108),Z1509,Z2793,Z4058⟩,⟨Z787,(R u98 Z1826 98),Z3317,Z787⟩⟩,⟨⟨(R u65 Z130 65),Z1069,(R (R (R Z2219 u108 108) u111 111) u123 123),Z3826⟩,⟨(R u1 Z420 1),(R u18 Z1299 18),Z2537,Z3970⟩,⟨Z652,(R u127 (R u95 Z1583 95) 127),(R (R Z2909 u119 119) u128 128),Z4078⟩,⟨Z812,(R u34 Z1918 34),Z3456,Z812⟩⟩,⟨⟨(R u65 Z233 65),Z1126,(R Z2324 u111 111),Z3895⟩,⟨Z504,(R u59 Z1351 59),(R (R Z2642 u119 119) u123 123),Z4000⟩,⟨Z702,(R u95 Z1640 95),Z3001,Z4128⟩,⟨(R u82 (R u65 Z859 65) 82),Z2011,Z3542,(R u82 (R u65 Z859 65) 82)⟩⟩,⟨⟨(R u39 Z307 39),Z1191,Z2359,Z3918⟩,⟨Z545,Z1455,(R (R Z2724 u55 55) u61 61),(R Z4040 u91 91)⟩,⟨(R (R Z748 u31 31) u47 47),(R u98 Z1740 98),(R u59 Z3079 59),(R Z4150 u124 124)⟩,⟨Z917,(R Z2060 u103 103),Z3620,Z917⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u82 Z1008 82),(R u98 Z2148 98),Z3759⟩,⟨Z391,Z1229,(R (R Z2458 u47 47) u64 64),Z3954⟩,⟨Z628,Z1516,Z2805,Z4064⟩,⟨Z791,(R u98 Z1838 98),Z3325,Z791⟩⟩,⟨⟨Z185,(R u18 Z1087 18),Z2236,Z3832⟩,⟨(R u65 Z437 65),(R u82 Z1316 82),(R u34 (R u18 Z2560 18) 34),Z3975⟩,⟨Z659,(R u127 (R u95 Z1595 95) 127),Z2946,Z4090⟩,⟨Z817,(R u98 Z1936 98),Z3465,Z817⟩⟩,⟨⟨Z244,(R (R Z1154 u31 31) u55 55),Z2329,Z3900⟩,⟨Z513,Z1394,Z2652,(R Z4013 u124 124)⟩,⟨Z712,(R u34 (R u1 Z1669 1) 34),(R u63 (R u59 Z3019 59) 63),Z4134⟩,⟨(R u18 Z894 18),(R u39 Z2020 39),Z3568,(R u18 Z894 18)⟩⟩,⟨⟨(R u39 Z315 39),Z1199,Z2364,Z3925⟩,⟨(R Z559 u91 91),(R (R Z1473 u31 31) u61 61),(R (R Z2747 u119 119) u125 125),(R Z4044 u91 91)⟩,⟨(R u95 Z762 95),Z1770,Z3091,Z4161⟩,⟨Z950,Z2088,Z3641,Z950⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u82 Z1012 82),(R u98 Z2161 98),Z3774⟩,⟨Z401,Z1248,(R (R (R Z2482 u108 108) u111 111) u128 128),Z3960⟩,⟨Z633,Z1539,(R (R Z2881 u55 55) u64 64),Z4069⟩,⟨Z795,(R u39 Z1866 39),Z3337,Z795⟩⟩,⟨⟨(R u1 Z195 1),(R u82 Z1107 82),Z2247,Z3868⟩,⟨(R u65 Z449 65),(R u82 Z1328 82),(R u98 (R u82 Z2586 82) 98),Z3980⟩,⟨Z667,(R Z1627 u31 31),(R (R Z2961 u123 123) u125 125),(R Z4099 u124 124)⟩,⟨Z821,(R u98 Z1943 98),Z3495,Z821⟩⟩,⟨⟨Z282,(R u95 Z1160 95),Z2333,Z3905⟩,⟨Z522,Z1406,Z2680,Z4019⟩,⟨Z716,(R u98 (R u65 Z1695 65) 98),(R u63 (R u59 Z3029 59) 63),(R Z4139 u124 124)⟩,⟨(R u82 Z903 82),Z2051,Z3595,(R u82 Z903 82)⟩⟩,⟨⟨Z331,Z1212,Z2369,Z3931⟩,⟨Z594,(R u95 Z1485 95),Z2753,(R (R Z4048 u91 91) u124 124)⟩,⟨Z779,(R Z1794 u103 103),(R (R Z3200 u61 61) u64 64),(R Z4167 u124 124)⟩,⟨(R Z967 u91 91),Z2096,Z3684,(R Z967 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u18 Z985 18),Z2112,Z3733⟩,⟨Z353,Z1222,Z2376,(R Z3944 u91 91)⟩,⟨(R Z614 u108 108),Z1503,Z2783,Z4055⟩,⟨Z784,(R u34 Z1813 34),(R (R Z3225 u125 125) u128 128),Z784⟩⟩,⟨⟨(R u65 Z127 65),Z1039,Z2211,Z3808⟩,⟨Z406,(R u18 Z1290 18),Z2488,Z3966⟩,⟨Z648,Z1546,Z2904,Z4074⟩,⟨Z807,(R Z1900 u103 103),Z3424,Z807⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z1119 82),Z2307,Z3878⟩,⟨Z486,Z1337,Z2623,Z3988⟩,⟨Z694,(R u95 Z1634 95),Z2989,Z4124⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R (R u39 Z1982 39) u47 47) u55 55),Z3536,(R u18 (R u1 Z836 1) 18)⟩⟩,⟨⟨(R Z299 u66 66),Z1184,Z2356,Z3914⟩,⟨Z539,Z1437,Z2710,(R Z4036 u91 91)⟩,⟨Z723,(R u98 Z1736 98),(R u63 (R u59 Z3037 59) 63),Z4146⟩,⟨(R u82 Z912 82),Z2056,Z3617,(R u82 Z912 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u82 Z999 82),(R u34 Z2131 34),Z3741⟩,⟨Z383,Z1226,Z2380,Z3951⟩,⟨Z618,Z1510,Z2794,Z4060⟩,⟨Z788,(R u98 Z1828 98),Z3318,Z788⟩⟩,⟨⟨Z172,Z1070,(R (R (R Z2221 u108 108) u111 111) u123 123),Z3829⟩,⟨(R u1 Z421 1),(R u18 Z1302 18),Z2539,Z3971⟩,⟨Z653,(R u127 (R u95 Z1588 95) 127),(R (R Z2910 u119 119) u128 128),Z4082⟩,⟨Z814,(R u34 Z1922 34),Z3460,Z814⟩⟩,⟨⟨(R u65 Z237 65),Z1129,(R (R Z2325 u111 111) u125 125),Z3896⟩,⟨(R Z509 u66 66),(R u59 Z1356 59),(R (R Z2645 u119 119) u123 123),Z4004⟩,⟨Z703,(R Z1658 u128 128),Z3010,Z4129⟩,⟨(R u82 (R u65 Z862 65) 82),(R u39 Z2013 39),Z3543,(R u82 (R u65 Z862 65) 82)⟩⟩,⟨⟨Z308,Z1192,Z2361,Z3919⟩,⟨Z547,(R (R Z1469 u31 31) u61 61),(R (R Z2726 u55 55) u61 61),(R Z4041 u91 91)⟩,⟨(R (R Z749 u31 31) u47 47),(R u98 Z1742 98),(R u59 Z3080 59),Z4152⟩,⟨Z922,(R Z2061 u103 103),Z3632,Z922⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u82 Z1009 82),(R u98 Z2151 98),Z3762⟩,⟨Z395,Z1230,(R (R Z2459 u47 47) u64 64),Z3956⟩,⟨Z630,Z1529,Z2859,Z4065⟩,⟨Z792,(R u98 Z1841 98),Z3327,Z792⟩⟩,⟨⟨Z187,(R u18 Z1088 18),Z2240,Z3848⟩,⟨(R u65 Z443 65),(R u82 Z1319 82),(R u34 (R u18 Z2561 18) 34),Z3976⟩,⟨Z663,(R u127 (R u95 Z1599 95) 127),Z2948,Z4092⟩,⟨Z818,(R u98 Z1937 98),Z3467,Z818⟩⟩,⟨⟨Z247,(R (R Z1155 u31 31) u55 55),Z2330,(R Z3901 u91 91)⟩,⟨Z517,Z1400,Z2665,(R Z4014 u124 124)⟩,⟨Z713,(R u98 (R u65 Z1689 65) 98),(R u63 (R u59 Z3023 59) 63),Z4135⟩,⟨(R u18 (R Z900 u2 2) 18),(R u39 Z2021 39),Z3582,(R u18 (R Z900 u2 2) 18)⟩⟩,⟨⟨(R u39 Z318 39),Z1200,Z2365,Z3927⟩,⟨(R Z564 u91 91),(R u95 Z1474 95),(R (R Z2748 u119 119) u125 125),(R Z4045 u91 91)⟩,⟨(R Z772 u111 111),Z1780,Z3177,(R Z4163 u124 124)⟩,⟨Z953,Z2091,Z3642,Z953⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1023,(R u98 Z2163 98),Z3800⟩,⟨Z402,Z1259,(R (R Z2483 u108 108) u111 111),Z3961⟩,⟨Z634,Z1540,(R (R Z2883 u55 55) u64 64),Z4070⟩,⟨Z796,Z1887,Z3339,Z796⟩⟩,⟨⟨(R u1 Z205 1),(R u82 Z1109 82),(R (R Z2297 u47 47) u61 61),Z3873⟩,⟨(R u65 Z450 65),(R u82 Z1329 82),(R u98 (R u82 Z2587 82) 98),(R Z3983 u91 91)⟩,⟨Z668,(R (R Z1628 u31 31) u64 64),(R (R Z2964 u123 123) u125 125),(R Z4100 u124 124)⟩,⟨Z822,(R u98 Z1944 98),Z3496,Z822⟩⟩,⟨⟨Z287,(R u95 Z1166 95),Z2339,Z3908⟩,⟨Z524,Z1411,Z2683,Z4030⟩,⟨Z718,(R u34 (R Z1729 u2 2) 34),(R u63 (R u59 Z3030 59) 63),Z4140⟩,⟨(R u82 Z906 82),Z2052,Z3596,(R u82 Z906 82)⟩⟩,⟨⟨(R Z349 u103 103),Z1213,Z2370,(R Z3938 u124 124)⟩,⟨Z599,(R Z1498 u125 125),Z2755,(R Z4049 u91 91)⟩,⟨Z780,(R Z1795 u103 103),(R (R Z3201 u61 61) u64 64),Z780⟩,⟨(R u18 Z971 18),Z2102,Z3686,(R u18 Z971 18)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
