import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def s2577796 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 3178789) (lf 141838208024582) (lf 141838208024582)) (node (lf 7315234859) (lf 3449251) (lf 7315234859) (lf 7315234859)) (node (lf 5436465223) (lf 138550679928886) (lf 5436465223) (lf 5436465223)) (lf 136905372803303)) (node (node (lf 113811198828687) (lf 3440955) (lf 113811198828687) (lf 113811198828687)) (node (lf 62126769446929) (lf 128652524994576) (lf 62126769446929) (lf 62126769446929)) (node (lf 63228026216531) (lf 131954281152576) (lf 63228026216531) (lf 63228026216531)) (lf 843855)) (node (node (lf 50031738724379) (lf 3342675) (lf 50031738724379) (lf 50031738724379)) (node (lf 66524816023577) (lf 126454307012636) (lf 66524816023577) (lf 66524816023577)) (node (lf 66526963769417) (lf 128656685744206) (lf 66526963769417) (lf 66526963769417)) (lf 1666395641519685682)) (node (node (lf 864778000343957648) (lf 3342691) (lf 864778000343957648) (lf 864778000343957648)) (node (lf 1532079) (lf 1425454) (lf 1532079) (lf 1532079)) (node (lf 105180088500219139439820828) (lf 136354877866086) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (lf 3162371))) (node (node (node (lf 5033287691) (lf 3326245) (lf 5033287691) (lf 5033287691)) (node (lf 15906218155) (lf 3219847) (lf 15906218155) (lf 15906218155)) (node (lf 1704143) (lf 117660227125306) (lf 1704143) (lf 1704143)) (lf 1933547)) (node (node (lf 5570224147) (lf 3375425) (lf 5570224147) (lf 5570224147)) (node (lf 102266796671155) (lf 100065759117336) (lf 102266796671155) (lf 102266796671155)) (node (lf 7852466261) (lf 1753174) (lf 7852466261) (lf 7852466261)) (lf 1974385)) (node (node (lf 50031738740763) (lf 3391835) (lf 50031738740763) (lf 50031738740763)) (node (lf 1414162721943142426) (lf 138548935098396) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1558296054712582170) (lf 138552290541646) (lf 1558296054712582170) (lf 1558296054712582170)) (lf 68727597867123)) (node (node (lf 127005875364007) (lf 3309933) (lf 127005875364007) (lf 127005875364007)) (node (lf 35738222010417) (lf 131953073193006) (lf 35738222010417) (lf 35738222010417)) (node (lf 193520556802136) (lf 136355548954736) (lf 193520556802136) (lf 193520556802136)) (lf 3350935))) (node (node (node (lf 17043571204107) (lf 3309867) (lf 17043571204107) (lf 17043571204107)) (node (lf 3154468879) (lf 3441021) (lf 3154468879) (lf 3154468879)) (node (lf 1712209) (lf 131953878499386) (lf 1712209) (lf 1712209)) (lf 139104396091627)) (node (node (lf 30238650327059) (lf 3506497) (lf 30238650327059) (lf 30238650327059)) (node (lf 1396146674501828630) (lf 126454038577176) (lf 1396146674501828630) (lf 1396146674501828630)) (node (lf 14497276054) (lf 1917034) (lf 14497276054) (lf 14497276054)) (lf 7583965233)) (node (node (lf 1302559) (lf 3318163) (lf 1302559) (lf 1302559)) (node (lf 68723839311931) (lf 1294366) (lf 68723839311931) (lf 68723839311931)) (node (lf 1794202) (lf 136354072559706) (lf 1794202) (lf 1794202)) (lf 1693419988130267224)) (node (node (lf 7046832169) (lf 3359091) (lf 7046832169) (lf 7046832169)) (node (lf 178126521466952) (lf 113261912113206) (lf 178126521466952) (lf 178126521466952)) (lf 194620672491619) (lf 3178765))) (node (node (node (lf 43432789794827) (lf 3424567) (lf 43432789794827) (lf 43432789794827)) (node (lf 1450033) (lf 102264245534736) (lf 1450033) (lf 1450033)) (node (lf 62128917192721) (lf 113262583201856) (lf 62128917192721) (lf 62128917192721)) (lf 925743)) (node (node (lf 47832447049751) (lf 3260741) (lf 47832447049751) (lf 47832447049751)) (node (lf 66524816023607) (lf 100066027552796) (lf 66524816023607) (lf 66524816023607)) (node (lf 53332287348821) (lf 2064508) (lf 53332287348821) (lf 53332287348821)) (lf 1990771)) (node (node (lf 157232243326990) (lf 3514795) (lf 157232243326990) (lf 157232243326990)) (node (lf 68723839311901) (lf 128653464518686) (lf 68723839311901) (lf 68723839311901)) (node (lf 68725987057755) (lf 136354475212896) (lf 68725987057755) (lf 68725987057755)) (lf 2072701)) (node (node (lf 102266259734699) (lf 3342709) (lf 102266259734699) (lf 102266259734699)) (node (lf 7315628109) (lf 126456051843126) (lf 7315628109) (lf 7315628109)) (lf 1908841) (lf 3408159)))) (node (node (node (node (lf 1543626759) (lf 3195173) (lf 1543626759) (lf 1543626759)) (node (lf 7315267629) (lf 3506553) (lf 7315267629) (lf 7315267629)) (node (lf 5436465167) (lf 105565599039546) (lf 5436465167) (lf 5436465167)) (lf 136355549880488)) (node (node (lf 95668115996815) (lf 3506491) (lf 95668115996815) (lf 95668115996815)) (node (lf 91882494582086001678942224) (lf 131951059927056) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 12470404365078758055954) (lf 136352327729216) (lf 12470404365078758055954) (lf 12470404365078758055954)) (lf 843823)) (node (node (lf 32437673615379) (lf 3359063) (lf 32437673615379) (lf 32437673615379)) (node (lf 1414163272303001642) (lf 128653330300956) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 123709622509721) (lf 131955220676686) (lf 123709622509721) (lf 123709622509721)) (lf 1666395090623021106)) (node (node (lf 160532187676712) (lf 3211625) (lf 160532187676712) (lf 160532187676712)) (node (lf 1499311) (lf 123156980039726) (lf 1499311) (lf 1499311)) (node (lf 123709890977949) (lf 131957099724906) (lf 123709890977949) (lf 123709890977949)) (lf 3187075))) (node (node (node (lf 2885902347) (lf 3162407) (lf 2885902347) (lf 2885902347)) (node (lf 1433647) (lf 3375485) (lf 1433647) (lf 1433647)) (node (lf 13960339598) (lf 123157785346106) (lf 13960339598) (lf 13960339598)) (lf 1925290)) (node (node (lf 5570453523) (lf 3408193) (lf 5570453523) (lf 5570453523)) (node (lf 16443154611) (lf 105563317338136) (lf 16443154611) (lf 16443154611)) (node (lf 1540279456911474710) (lf 1785946) (lf 1540279456911474710) (lf 1540279456911474710)) (lf 7584194665)) (node (node (lf 102265185861787) (lf 3490139) (lf 102265185861787) (lf 102265185861787)) (node (lf 35738222026805) (lf 100066161770526) (lf 35738222026805) (lf 35738222026805)) (node (lf 1558295504352788506) (lf 123159932829786) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 66528306159669)) (node (node (lf 100067236446375) (lf 3285391) (lf 100067236446375) (lf 100067236446375)) (node (lf 175926223011896) (lf 102266795671606) (lf 175926223011896) (lf 175926223011896)) (node (lf 193520556802128) (lf 138555109113976) (lf 193520556802128) (lf 193520556802128)) (lf 3449251))) (node (node (node (lf 17043571204103) (lf 3211569) (lf 17043571204103) (lf 17043571204103)) (node (lf 11745452199) (lf 3539325) (lf 11745452199) (lf 11745452199)) (node (lf 53331750412365) (lf 136351925076026) (lf 53331750412365) (lf 53331750412365)) (lf 925803)) (node (node (lf 47830836371475) (lf 3522881) (lf 47830836371475) (lf 47830836371475)) (node (lf 35737953558581) (lf 128653061865496) (lf 35737953558581) (lf 35737953558581)) (node (lf 14497276054) (lf 1966192) (lf 14497276054) (lf 14497276054)) (lf 132506990739664)) (node (node (lf 17044242358287) (lf 3375457) (lf 17044242358287) (lf 17044242358287)) (node (lf 68723570860061) (lf 113260301500446) (lf 68723570860061) (lf 68723570860061)) (node (lf 1810525) (lf 126458870415456) (lf 1810525) (lf 1810525)) (lf 1693419988130267192)) (node (node (lf 15637749927) (lf 3391859) (lf 15637749927) (lf 15637749927)) (node (lf 5436416071) (lf 117659958689846) (lf 5436416071) (lf 5436416071)) (lf 1892455) (lf 3457297))) (node (node (node (lf 25840603750407) (lf 3506487) (lf 25840603750407) (lf 25840603750407)) (node (lf 35737416622097) (lf 113259361976336) (lf 35737416622097) (lf 35737416622097)) (node (lf 132506252353743) (lf 123158187999296) (lf 132506252353743) (lf 132506252353743)) (lf 876647)) (node (node (lf 1269787) (lf 3293509) (lf 1269787) (lf 1269787)) (node (lf 66524279136281) (lf 102265050841116) (lf 66524279136281) (lf 66524279136281)) (node (lf 53332287348809) (lf 119860592590926) (lf 53332287348809) (lf 53332287348809)) (lf 64329148424243)) (node (node (lf 10537345169) (lf 3539297) (lf 10537345169) (lf 10537345169)) (node (lf 1581239) (lf 136350046027806) (lf 1581239) (lf 1581239)) (node (lf 68725718605853) (lf 138553498501216) (lf 68725718605853) (lf 68725718605853)) (lf 1711436585663037500)) (node (node (lf 128655344124075) (lf 3252619) (lf 128655344124075) (lf 128655344124075)) (node (lf 6241755149) (lf 128655075131446) (lf 6241755149) (lf 6241755149)) (lf 66527500755017) (lf 3440927)))) (node (node (node (node (lf 2617434119) (lf 3227941) (lf 2617434119) (lf 2617434119)) (node (lf 7315365933) (lf 3539321) (lf 7315365933) (lf 7315365933)) (node (lf 5302214671) (lf 1523770) (lf 5302214671) (lf 5302214671)) (lf 1925227)) (node (node (lf 1187857) (lf 3522875) (lf 1187857) (lf 1187857)) (node (lf 63225878454323) (lf 136349106503696) (lf 63225878454323) (lf 63225878454323)) (node (lf 7852433491) (lf 138551351017536) (lf 7852433491) (lf 7852433491)) (lf 647215)) (node (node (lf 32437673615371) (lf 3424599) (lf 32437673615371) (lf 32437673615371)) (node (lf 1414163272303001626) (lf 131951865233436) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 1794139) (lf 133054732320846) (lf 1794139) (lf 1794139)) (lf 1999091)) (node (node (lf 1368103) (lf 3309929) (lf 1368103) (lf 1368103)) (node (lf 1499295) (lf 126455514972206) (lf 1499295) (lf 1499295)) (node (lf 139103053766813) (lf 136355146301546) (lf 139103053766813) (lf 139103053766813)) (lf 3293443))) (node (node (node (lf 9887797121271134789642) (lf 3309863) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 3288719403) (lf 3391869) (lf 3288719403) (lf 3288719403)) (node (lf 13960339598) (lf 126456320278586) (lf 13960339598) (lf 13960339598)) (lf 1941613)) (node (node (lf 1237015) (lf 3440961) (lf 1237015) (lf 1237015)) (node (lf 1499191) (lf 1245208) (lf 1499191) (lf 1499191)) (node (lf 1540279456911376406) (lf 1835104) (lf 1540279456911376406) (lf 1540279456911376406)) (lf 7584161873)) (node (node (lf 1286173) (lf 3539291) (lf 1286173) (lf 1286173)) (node (lf 35738222026797) (lf 102265185058846) (lf 35738222026797) (lf 35738222026797)) (node (lf 1802459) (lf 128657491050586) (lf 1802459) (lf 1802459)) (lf 13724936103172250435636)) (node (node (lf 3288670247) (lf 3309935) (lf 3288670247) (lf 3288670247)) (node (lf 175926223011888) (lf 105565330604086) (lf 175926223011888) (lf 175926223011888)) (lf 193520556769360) (lf 3514795))) (node (node (node (lf 25840603766799) (lf 3359031) (lf 25840603766799) (lf 25840603766799)) (node (lf 96218744414351) (lf 3383707) (lf 96218744414351) (lf 96218744414351)) (node (lf 53331750412361) (lf 138550948364346) (lf 53331750412361) (lf 53331750412361)) (lf 925799)) (node (node (lf 30238650327047) (lf 3178821) (lf 30238650327047) (lf 30238650327047)) (node (lf 35737953558569) (lf 131951596797976) (lf 35737953558569) (lf 35737953558569)) (node (lf 1761430) (lf 1982578) (lf 1761430) (lf 1761430)) (lf 132506990543024)) (node (node (lf 157232243359766) (lf 3440993) (lf 157232243359766) (lf 157232243359766)) (node (lf 68723839311925) (lf 123155906297886) (lf 68723839311925) (lf 68723839311925)) (node (lf 53332555817045) (lf 128657893703776) (lf 53332555817045) (lf 53332555817045)) (lf 1693419988130136120)) (node (node (lf 10994736874783114616842) (lf 3424627) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 7047159881) (lf 119858981978166) (lf 7047159881) (lf 7047159881)) (lf 1900775) (lf 3391773))) (node (node (node (lf 43432789794823) (lf 3359035) (lf 43432789794823) (lf 43432789794823)) (node (lf 35737416605713) (lf 123154966773776) (lf 35737416605713) (lf 35737416605713)) (node (lf 132505178595473) (lf 126456722931776) (lf 132505178595473) (lf 132505178595473)) (lf 876623)) (node (node (lf 32437673631771) (lf 3342661) (lf 32437673631771) (lf 32437673631771)) (node (lf 66524816023605) (lf 105563585773596) (lf 66524816023605) (lf 66524816023605)) (node (lf 66526963769431) (lf 123159127523406) (lf 66526963769431) (lf 66526963769431)) (lf 1666395641519816786)) (node (node (lf 15100780697) (lf 3162467) (lf 15100780697) (lf 15100780697)) (node (lf 1581231) (lf 138549069316126) (lf 1581231) (lf 1581231)) (node (lf 68725987057749) (lf 128658296356966) (lf 68725987057749) (lf 68725987057749)) (lf 1711436585662906428)) (node (node (lf 3288703019) (lf 3375481) (lf 3288703019) (lf 3288703019)) (node (lf 1695823) (lf 131953610063926) (lf 1695823) (lf 1695823)) (lf 66527500754985) (lf 3490079)))) (node (node (node (node (lf 2885804043) (lf 3309861) (lf 2885804043) (lf 2885804043)) (node (lf 7315234829) (lf 3187075) (lf 7315234829) (lf 7315234829)) (node (lf 5302181903) (lf 113262180548666) (lf 5302181903) (lf 5302181903)) (lf 7181262891)) (node (node (lf 10035389090457605750796) (lf 3350935) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 63225878470707) (lf 138548129792016) (lf 63225878470707) (lf 63225878470707)) (node (lf 6241853525) (lf 1687630) (lf 6241853525) (lf 6241853525)) (lf 13503521123394619293742)) (node (node (lf 50029859659787) (lf 3359067) (lf 50029859659787) (lf 50029859659787)) (node (lf 1414163272302936090) (lf 136349911810076) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 1558296054712647706) (lf 136353267253326) (lf 1558296054712647706) (lf 1558296054712647706)) (lf 1990834)) (node (node (lf 10847144907794660253702) (lf 3244397) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1433759) (lf 128654538260526) (lf 1433759) (lf 1433759)) (node (lf 1843297) (lf 138554169589866) (lf 1843297) (lf 1843297)) (lf 3326211))) (node (node (node (lf 1171471) (lf 3244331) (lf 1171471) (lf 1171471)) (node (lf 3288719375) (lf 3416479) (lf 3288719375) (lf 3288719375)) (node (lf 1695886) (lf 128655343566906) (lf 1695886) (lf 1695886)) (lf 13429734148749316948012)) (node (node (lf 30238650343447) (lf 3473729) (lf 30238650343447) (lf 30238650343447)) (node (lf 1396146674501828646) (lf 113259898847256) (lf 1396146674501828646) (lf 1396146674501828646)) (node (lf 1769687) (lf 1884262) (lf 1769687) (lf 1769687)) (lf 7584161841)) (node (node (lf 10478164998020038606860) (lf 3244381) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 35738222026781) (lf 105563719991326) (lf 35738222026781) (lf 35738222026781)) (node (lf 14765744282) (lf 131956025983066) (lf 14765744282) (lf 14765744282)) (lf 138555110105268)) (node (node (lf 3825606697) (lf 3482023) (lf 3825606697) (lf 3825606697)) (node (lf 175926222979120) (lf 1490998) (lf 175926222979120) (lf 175926222979120)) (lf 123709823844560) (lf 3547567))) (node (node (node (lf 43432789811215) (lf 3408183) (lf 43432789811215) (lf 43432789811215)) (node (lf 11745452175) (lf 100065222246416) (lf 11745452175) (lf 11745452175)) (node (lf 53331750412305) (lf 1572928) (lf 53331750412305) (lf 53331750412305)) (lf 925775)) (node (node (lf 47830836371463) (lf 3227973) (lf 47830836371463) (lf 47830836371463)) (node (lf 35737953558553) (lf 136349643374616) (lf 35737953558553) (lf 35737953558553)) (node (lf 1777753) (lf 2031736) (lf 1777753) (lf 1777753)) (lf 132506722107568)) (node (node (lf 157232243359758) (lf 3490145) (lf 157232243359758) (lf 157232243359758)) (node (lf 68723839311917) (lf 126454441230366) (lf 68723839311917) (lf 68723839311917)) (node (lf 53332555817037) (lf 131956428636256) (lf 53332555817037) (lf 53332555817037)) (lf 1693419987324829752)) (node (node (lf 129205167055019) (lf 3539315) (lf 129205167055019) (lf 129205167055019)) (node (lf 7315497035) (lf 123157516910646) (lf 7315497035) (lf 7315497035)) (lf 1892518) (lf 3359007))) (node (node (node (lf 113811198713999) (lf 3391803) (lf 113811198713999) (lf 113811198713999)) (node (lf 35737416572945) (lf 126453501706256) (lf 35737416572945) (lf 35737416572945)) (node (lf 132506252353681) (lf 128655746220096) (lf 132506252353681) (lf 132506252353681)) (lf 876591)) (node (node (lf 50029859676187) (lf 3277139) (lf 50029859676187) (lf 50029859676187)) (node (lf 66524816023593) (lf 113260167282716) (lf 66524816023593) (lf 66524816023593)) (node (lf 66526963769429) (lf 126457662455886) (lf 66526963769429) (lf 66526963769429)) (lf 1666395641519816754)) (node (node (lf 15100747921) (lf 3309923) (lf 15100747921) (lf 15100747921)) (node (lf 1532087) (lf 105564793733166) (lf 1532087) (lf 1532087)) (node (lf 68725987057741) (lf 131956831289446) (lf 68725987057741) (lf 68725987057741)) (lf 1711436585126035516)) (node (node (lf 3020251149) (lf 3424633) (lf 3020251149) (lf 3020251149)) (node (lf 5436465227) (lf 136351656640566) (lf 5436465227) (lf 5436465227)) (lf 13282160193960348811304) (lf 3522847)))))
set_option maxRecDepth 65536 in
private def p2577796 : Prog := (q (q (q (q (q (q (q (q (w 0xb961af819905c9 0xb940ca81a305d1 0x7de14a81f685cb 0x12402a436d8452) (w 0x8ce0f7823286df 0x7b4118437181de 0x9fa1b9c1fd01de 0xdde11683758502)) (q (w 0x9fe13f828104a9 0x94a1bcc1d502da 0xa5413e437b83ee 0xdfe1bd816c86fb) (w 0x81a10ec2950439 0x3c4031823b04a2 0xe0e1bf80548703 0x60a1bec37d0429))) (q (q (w 0x6541b0418380e6 0x7bc0ff438586d2 0xe1e024805703ff 0xb121c4c03906dd) (w 0x65418842c5819e 0x66c1af438b861a 0x12402b435f8326 0xe3e05c80ae871b)) (q (w 0x30c1c8c21d0451 0x1621c9c0d101d6 0x9ec11b439583f6 0xe5e0b080f1049e) (w 0x1620c8c1910311 0x95a1ccc0ed06da 0xe6e118825784b2 0x7ac10c439d82d6)))) (q (q (q (w 0xa34147822a83d7 0x91e14a8246873f 0x7e410fc28f043d 0xe6e1cd80ec8743) (w 0x75210ac2950429 0x85411443a386ee 0x9161408244874b 0xa5412143a783f6)) (q (w 0xea60f581fa8487 0xbdc179813d05fd 0xa36147828c85e7 0xd620f6c1ed03f9) (w 0x7f617b831b0172 0x82211ac23501e1 0xe520f4c06303d2 0xcca104c2190502))) (q (q (w 0xb6210cc32f032a 0xb2216cc2d3033a 0xc62164c0d1019e 0x16216fc2df034a) (w 0xf4160439586e6 0xba2160c30d05ae 0xb9a16bc363033e 0xb5e16b81990326)) (q (w 0xb8e171819f06a9 0x9c213ac28104e9 0xe7c0754271852a 0x9cc14782168503) (w 0x9ce088810c842f 0xa561b280b9063d 0x7860f181e10001 0x78e05b80b9056d))))) (q (q (q (q (w 0x892173c391018d 0x87414541ef83de 0xba605c82ce844b 0xd221b1c0a70189) (w 0x46c0b743ab8392 0xebe05d8322875b 0x4221d8c0d30579 0xe6c0b443b38236)) (q (w 0xe9e1d3812a8737 0x15a1dac28f03f1 0xede06880c50742 0x3aa104c2090161) (w 0xed412443a38746 0x2640bc81b68493 0xdfe1bf8056836f 0x2c21dac017022e))) (q (q (w 0xee602a83a98752 0x3c21ddc11502d9 0xe7c0ef423d847a 0xef606980c4873f) (w 0xdee0b5837b00ad 0x3c21dfc03900a9 0x60c0bb4237846e 0x4dc0b7418382ea)) (q (w 0x8ee11d80f08783 0x7140e380ab039d 0x92e12c824a839f 0x15a12cc37701d5) (w 0x79400043c3802e 0x60f3800083cb 0x18a0f3c20100c5 0x81403142018406)))) (q (q (q (w 0x18e10380628407 0x69a078c23901e1 0xa3c0fa41a784da 0x7ce13781f283eb) (w 0x82a102c28704b9 0xa241004207850e 0x80e13d82028403 0x3c2105c27b046d)) (q (w 0x9440f240f184d6 0x8de128823a83cb 0xef2000c2270001 0x33c07542278082) (w 0x5ec0be83808473 0x52e124814a82f7 0x16401b80330001 0x8ee06b81e882fb))) (q (q (w 0x926077837703ad 0x9a2128c0a70771 0x5fa12ec18f046e 0x752131c20104c6) (w 0x53a0ddc0b10376 0x56c0a3426b8076 0x99c0c7403f807e 0x6f40158122828f)) (q (w 0x83c03a402b837e 0x34407541bd8406 0x99e06880ec841f 0x152136c28103b9) (w 0x22403c426f805e 0x28c100821280f3 0x28e007810e8113 0x6be0eb81af01dd)))))) (q (q (q (q (q (w 0x5a2100c1c903b9 0xe402c416984fe 0x9ee1b8825a8427 0xe8a143c13d02d9) (w 0x65417c42898392 0xbec0ce82f0832b 0x9ee13d816c851f 0x3b21b8c0c105fd)) (q (w 0xe7c13343a3819e 0x10c0228000873f 0x3441738266877b 0xbec0cd82f8878b) (w 0x4841d3836e85f3 0x3260c380c885f7 0x3b20c3c0d10511 0x2ac05442e785ce))) (q (q (w 0x1aa054c1c7038a 0x1ae0ba817700e6 0x1ce0c580790311 0x2ba03cc0a70381) (w 0xf415f40ab814e 0xcf20c4c30705a6 0x8220e0c357032e 0x5a40ea41c58072)) (q (w 0x71e1d5834482d3 0xa9a0a7c153029d 0x8020eac349022e 0x56c1a8434581a6) (w 0x29c05842c7858e 0xe9e0cf833086af 0xeae0d1819f06b9 0xb820c0c18102e9)))) (q (q (q (w 0x9d40fd43c781ba 0xf2e0ce833e8793 0xcba1e6c19b0619 0x67c1e343cf8336) (w 0x68c19743c78662 0x1e6090807887a3 0xf4e0d2819f0681 0x8da0c7c269031d)) (q (w 0x35411d426982ba 0x57c0ae823c8477 0xeee0a083ba87ab 0x19a134c15f04d1) (w 0xa040ed4005800a 0xa0602281e080cf 0x70a0a3c203028d 0xd40f041238246))) (q (q (w 0x4641ce80ee8407 0x49609281cc8233 0xd8a0e6c20703cd 0xa02103c229043a) (w 0xc410142818086 0x6fc09281c28407 0x7a4102827902e2 0x72c0df412583ce)) (q (w 0x6fe12f806302e2 0x70e1b2819d068d 0xc7a0e5c0b901d5 0xd420f4c319033a) (w 0xcc2102c36b02b2 0xb8213cc32f0336 0x66c1b2439d834a 0xf661b6805687af))))) (q (q (q (q (w 0xb821edc09f01dd 0xea41df419f833e 0x67419843dd8072 0x5b21f0c32707bf) (w 0x68c19f43e38206 0xdc415443e5834a 0xebc15542a983c6 0x6641a141e383c6)) (q (w 0xd821b8c2e1034a 0x234076436187ae 0x7dc10f8229018e 0x2441e2408d83f2) (w 0x124046838d011e 0x8ec1ea408d81a2 0xbc405c8346811f 0xebe01e80568477))) (q (q (w 0xb421e2c1970621 0x4f418540218042 0x38c17043098612 0xf361e6830e87af) (w 0x31200ac0150541 0xcf2069c0d3007a 0xb82150c355033a 0x56c1a243e78756)) (q (w 0x8e011810e868b 0xb92184c3090625 0xdd40d743e981c6 0x6be12d82550466) (w 0x5b40d881ad0491 0x16c15141ad835e 0x6c605f83da835f 0xc1a124c0e307cd)))) (q (q (q (w 0xf5a151c30d0342 0xf2c1ae41a38346 0x66c0d08340861b 0x474086430d861a) (w 0xd761e283068683 0xf16183819d061d 0xa9a0f1c1e305d9 0x68418e43cb802e)) (q (w 0x6741b3431d8632 0x65c19d43678692 0x39c17043db869e 0xf9e05e81e681cf) (w 0xe72162c2c50641 0x71c1a3439d81c6 0xd141128226838f 0x41407f837a844b))) (q (q (w 0x15c081816a81ff 0x93412381ff04a6 0x54207fc0ff0292 0xdb410742278096) (w 0xf641d1424d871a 0x55c0b54345807a 0x1a40bb436d8226 0xdee05383dc80d3)) (q (w 0x2160428081018d 0x9e20f1c2a903c5 0xd52154c1810322 0xb820cdc3530336) (w 0x8ec18c435387a2 0xd5602e82ae8477 0x98a070c0e105c1 0x4ec11e426380e2))))))) (q (q (q (q (q (q (w 0x65417e41398272 0x27404f83e68277 0xc0a0cac0ed01d6 0xc421d1c3130172) (w 0x83a1e8c34f0092 0x4b21abc357074a 0x32c0314107820e 0x6060c0833280c7)) (q (w 0xb72165c2e90595 0x12418342e98796 0xb6a169c2d30676 0xe8c17542cb8596) (w 0xc8405c83688747 0x65c1b4432185fa 0xe9605c820e86d3 0xb2415d80d90629))) (q (q (w 0xaee068839e81b3 0x2c0dec07d0379 0xe5a164c0c50186 0x6641eb439781f2) (w 0x8960538224873f 0xafe15f80cf0631 0x914096810102d9 0x4060fb825303f6)) (q (w 0x7ee17b83dd05a9 0xb5a03cc1c900f1 0x4f40d642d781c6 0x15400982808797) (w 0x2ec1d4401380b2 0xeba05dc02f04de 0xc5a069c0d30742 0x68c15840db81b6)))) (q (q (q (w 0x5540ab82348347 0xa5c00b82f084df 0xa9400b83468503 0xab601782ac8563) (w 0xab21d0c3b3064d 0x41c10943a980ba 0x96c12981ff0486 0x23418341078072)) (q (w 0x84e0d283490676 0xb22129c083028d 0xb2603780a70166 0xcd2054c0a90669) (w 0x6e40e341cf839e 0x71e0ce83268373 0x724100839703b5 0x8e40678206866b))) (q (q (w 0xb0c18f830f0082 0x9640e94041869a 0x8e60c883de819f 0x2ba067c0b9019d) (w 0xd62002c0b1000a 0xec419240af840a 0x2e41e540b181b2 0x12c0b1814c840b)) (q (w 0xdbc024814a8097 0x58e0cf830e8297 0x56170819f0029 0x2c605880d90605) (w 0x15a06cc0970315 0xa7a12cc019008e 0x15a14fc33f0786 0x7940c742c386e6))))) (q (q (q (q (w 0xc07b8009010e 0x52402781df0052 0x7d41468055007e 0x8a411581f7048e) (w 0x38c1b8400382b6 0x2dc01783568013 0xc441e882508053 0x13e0718162807f)) (q (w 0x21e17080730755 0x9ea07bc0b90375 0xb7a0adc02503aa 0x6840c441638426) (w 0xa8c17381898582 0x2c062418f863a 0x81c076400b8186 0x2dc017803e8377))) (q (q (w 0x52c10f80c8805f 0x44101403f83f2 0x1de03b806a816f 0x1ea049c09302ed) (w 0xcca03dc09300e6 0x37c03d40938742 0x64c0ce80928193 0x25408781c68127)) (q (w 0x1dc03581770662 0xd4c03bc0c900f6 0x1ee193810f012e 0x1ea025c04b02a1) (w 0x1de03b832f0342 0x2560a68165044d 0x9f40eb817902e9 0x29c05d4097842a)))) (q (q (q (w 0xd8c1c881ca8177 0x37e101826e8193 0x7b412b82590776 0x40c10180588297) (w 0x95c1b6816b046a 0x98c0e9414d83da 0x534118828301de 0x51e0408146829b)) (q (w 0x5b20a8c137025d 0xf5409c812d01e6 0xf2403c40f382be 0xf8c02c40798712) (w 0x4aa02cc101020e 0xdd40f5824501ee 0x4060b182e081ef 0xc1a074c0e90591))) (q (q (w 0x16601c830900b2 0x5e40eb837d0155 0x1de03b818a820f 0xbba095c03905f5) (w 0xb6a096c0d10192 0x1209cc313076e 0x3441b14163839a 0x59619182ff06d6)) (q (w 0x2be1ac80af01fd 0x6860ce8191061d 0x11c0a0813f0299 0x3fc0b480d501ae) (w 0xc540e4815904da 0xc4c17583a30342 0x6a40b9830b0606 0x35e09b8130808f)))))) (q (q (q (q (q (w 0x3bc055806d02c5 0x32c0a582310436 0x2e406483b9019a 0x3fc0ac8301014e) (w 0x322036c049034a 0xd6c17b80ab81a2 0x3fa036c04900da 0x1b418d832502b2)) (q (w 0x11c0248239015e 0xaca023c173073a 0xa5405d804100ba 0x3f419b8191051e) (w 0x4140a44041833a 0x92c02e838d058e 0xa411182b703da 0xc8c17f836b02ca))) (q (q (w 0x4b418040298092 0x932036c0490172 0x3ac18082b90006 0xe02480b10192) (w 0xbbc05383a90771 0x6740d4806d0006 0xaf2001c0290092 0x2ec11282ab00ba)) (q (w 0xa400182ed064a 0xe7418280490082 0x1641944003808e 0xf5c05440298616) (w 0xe19581a50006 0xd22020c1510651 0xc1c1a382f1074a 0xf4c1eb40478632)))) (q (q (q (w 0x1b6001832680b3 0x1241bf81110211 0x2c60978137015f 0x5600783410029) (w 0x2c603482e30162 0xd9409e8015015d 0xca407182e3033e 0x1b40c8804f0162)) (q (w 0xe0a00ac06d0766 0x46c09a832d005a 0x4bc09b81090222 0x29c01c803e809f) (w 0x12417f83650712 0x2e40fd403f8242 0x2c6179813d014e 0x6540d880cd00c5))) (q (q (w 0x4411981e103ca 0x474143829704b6 0x2bc007810d0222 0xbec17b8033006e) (w 0x12402880b10256 0xc6c09e812a8067 0xecc01f803305da 0xc14024804f0652)) (q (w 0x5600a806d0322 0x34407180c905e1 0xb4c1a383490202 0xce0288319060e) (w 0x38c170808d0671 0xde00a830501b6 0x88c0f680a30719 0xf7201fc04902ca))))) (q (q (q (q (w 0x4b418080a70172 0x1e4192404f8092 0x13e194804f05da 0x18e05c8097071d) (w 0x74400783870509 0x18c19281c9021e 0x5dc0ba806502f2 0x4bc09b82ef014e)) (q (w 0xdc182803f009e 0xe00180150066 0x56084811d0045 0x1b4011c05101c6) (w 0x52001c0030152 0xddc0e8403380d2 0x6cc04c817904ce 0x74201bc1c9036a))) (q (q (w 0x8cc1ba8267036e 0x6340ed82930522 0xde0e480d1006e 0x41a001c0030655) (w 0x5dc0ba813700ca 0xc004404f825e 0x50404f83808013 0x6bc00b83b50586)) (q (w 0x32c07f815502ae 0x32415a82c5019a 0x12417e8321005e 0x18e0cb800306d2) (w 0xb0c08c801101bd 0x50402d829b0142 0x6b41dc82af057e 0x8ec05380bb0192)))) (q (q (q (w 0x18c1a1834705e2 0xc004835d0092 0xc1ed80030382 0xad402e82c48023) (w 0x12417e802f0192 0xc008800906ba 0xbe0018369032e 0x32405d8355057d)) (q (w 0x124017834705e2 0x44001800906ba 0xc22004c00307b6 0xca2008c137025e) (w 0xbe09b813d025e 0x16e001839f0665 0xc2a031c0030665 0x4418983a3035a))) (q (q (w 0xe3405b836e8023 0x79c092827703fe 0x28c1614065814e 0x32c03280b500d3) (w 0x5cc05081bb019a 0x2e417740658092 0x10602081ac80db 0x1e614b829d040a)) (q (w 0x1b403c80a100d1 0x43a008c0110092 0xb8419b8011003e 0x16c00480630332) (w 0x81405c80408023 0xd441a7834b05ea 0xe02d80030022 0xbfc189819300c9)))))))) (q (q (q (q (q (q (w 0x7e15683b88023 0x44152805f03c6 0xfc02480a703b2 0x46036831305fe) (w 0xbbc0a180a7003d 0xdec177401f825e 0x124008801f0652 0x16c0048063060a)) (q (w 0xe18b832b0006 0xe001805b0151 0x26089815f02d5 0x1541dd83bd07a9) (w 0x740fb825702d6 0xe6411482310206 0x15a008c0d104ce 0x3b411481f704d6))) (q (q (w 0xae0b8802a803f 0xef4130824101e6 0x6c04880c700a6 0x7740a9815d003e) (w 0x90c138828d04ae 0x8a41158231043a 0x3440c2814501da 0x7e07180728037)) (q (w 0xfe1ca802d0265 0x98c0b5827f03a5 0xde40a080d5011e 0x5fc13482648083) (w 0x27c02080cf04da 0x4dc0a0803f013a 0xc540e483790052 0xe8c175831302e6)))) (q (q (q (w 0xc2c1838117002e 0x7c0d482990322 0xfe02880948053 0xa020c03503c9) (w 0x1fc006405b807e 0x30c013800903e2 0x8740f982570406 0x8a41178231008a)) (q (w 0x34413381390732 0xdac0538117068a 0x14417f82a50562 0x9c07d816a801b) (w 0xef40f98257047a 0x8bc1188141027e 0xe54077815b006a 0xa9c0ea80b90586))) (q (q (w 0x97c01540278602 0x8f411b823f02fa 0xeec022815d01e2 0x95c02b82010012) (w 0x8c40fb8271051a 0x72413382290456 0x42013c02701a2 0xa0417480ab00a6)) (q (w 0x36028800d004e 0x2c008c0430081 0xd5c06881a7043a 0xd2411480a70156) (w 0xd1c02382f10476 0xc0a28173001a 0x7b410180128017 0x3a4059822303ce))))) (q (q (q (q (w 0x842006c09f013a 0x4e01a807503ca 0x10c00683570726 0x29c04e8139008a) (w 0xbfc15282b106d6 0x85c002400d80a2 0xed2002c20d037e 0x140f2804501ae)) (q (w 0xca40168031006a 0x27404f81c50412 0xc0415380a70172 0x7c177402782e6) (w 0x1f413480048057 0xa24136807101ea 0x29c05c80cf0726 0x9c06881c90056))) (q (q (w 0x6a4005800d02e6 0x61400f802900b6 0x2ac0298356800b 0x1414082e90172) (w 0x6a4005800d00a2 0x61400f802900b6 0x69c0228010800b 0x8ec1a480ab06ae)) (q (w 0x2c006800505e2 0x7c0d4818502e6 0xcd2002c05b0052 0x8ac09380f5051a) (w 0xa2413680cf0017 0x72405383a501a6 0xbdc0fe801701a2 0xd6419e829d06b6)))) (q (q (q (w 0xd2404d801a801b 0x140d2829b0372 0x5cc014805b001a 0x1600f8003028a) (w 0x4a4040811504b9 0xe6c0ee82bb02d6 0x95c0618009029e 0x8c401d821d051a)) (q (w 0x99c0dd82290456 0x2606880a7030a 0xa2c041814f03bd 0x3a4059821d0112) (w 0xec068818500de 0xd5c03e8012801b 0x114021800d0726 0x2600480a7030a))) (q (q (w 0x9040ae81710245 0xc4000816b04c2 0xefc00c801d0206 0x95c13a805700aa) (w 0x594111822103da 0xdac0c281450012 0xd1c0d282ff014e 0x50400083d48013)) (q (w 0x9b40228043006a 0x605583570512 0xce4006c0d10392 0xfc00482ef0172) (w 0x7c0028025060a 0x160b980030352 0x33c136803d0015 0x72405583a50512)))))) (q (q (q (q (q (w 0xd6c17b81fd01a2 0xc1401f800506b2 0x160018145003e 0xc9c00281970665) (w 0x14404a81ce800b 0x1600280030013 0xcca005c0510065 0x1ec0c540118332)) (q (w 0xd5a002c00501fa 0x3da009c35b0072 0x1418b40178072 0x1600180510096) (w 0x341b3401987c2 0x16414780b9012a 0x1440e182a1078a 0x140f480050006))) (q (q (w 0xbbc05c804e801b 0x2e00582d68037 0x9540078273050d 0x3e0538017038a) (w 0x3419b800b00d9 0x3c1804017800a 0xbda007c13d030e 0x16c00b800f0026)) (q (w 0xcdc182801b0652 0x16002800d0016 0x2e19881930665 0xc0048005062d) (w 0x60c00c80fd0742 0x9e2002c3610007 0x862004c1910006 0xf5a004c0090006)))) (q (q (q (w 0x2419c400d87ca 0xc03b83608013 0xbe405c8000801f 0x34400781c90492) (w 0xc03b83cd0012 0x600180770336 0xc32004c1910671 0x2400080030766)) (q (w 0xa8a004c0030432 0x3e00080030766 0x4e06081a303c5 0x13404280490669) (w 0x47c07a806104ba 0xa341ba816f03a6 0x54c09380f9043a 0x4dc114822b045a))) (q (q (w 0x61c107826d00ce 0x6a40b380510026 0x4e06881c9030a 0x63a00bc3c1006d) (w 0x54c00b811b028e 0xa340ed81dd01f2 0x7240d482670456 0x6605f80bd01a2)) (q (w 0x15c06380070379 0x1e02883e50312 0x1c08580d9010d 0x76c14981ff03de) (w 0x7240c281b5031a 0x26405f80bd01a2 0x7fc0f780068037 0x77407c8252800f))))) (q (q (q (q (w 0x46c003829303b6 0x6a402880190036 0x3c06881c9030a 0x2f400180010012) (w 0xa7a003c337017e 0x47c04280a502f6 0x5c0c480c503a6 0xeb40fb821d06ea)) (q (w 0x8a4116815301f2 0x9b40338137024e 0x1740038187041e 0x72400780d10026) (w 0x40018051066e 0x1600280078012 0x9b405c80e305f1 0x46c170801702a6))) (q (q (w 0xf34068830d0756 0xc00380050392 0x4ea002c0090002 0xb941c280b901c6) (w 0x12401e8160800f 0x9741058085049e 0xdd40e981ab01ea 0x8a411680f9043a)) (q (w 0x83c1368067024e 0x3441af8007030e 0x141c281c90716 0xc00081670012) (w 0x8c0064001862e 0xc00080a907d2 0xf1c06e80728003 0x1601082e08007)))) (q (q (q (w 0x1aa003c08b0029 0x416840098116 0xb3a006c0e70006 0x39c166400f81ce) (w 0x2e03b800a8027 0x3a00ac0930661 0x4a007c0030002 0xe9a009c0030002)) (q (w 0x36006801780ee 0x3600682a90015 0x661e780770661 0x400680e705b9) (w 0x14086400d8006 0x8c412b816d0222 0xb5416c820f005e 0x1dc05682cb05b6))) (q (q (w 0x4c00680030002 0x2b400480e7001e 0x60403b80150032 0xbbc00581a90032) (w 0x44001c3d70003 0x140038002800b 0xa000c00101ca 0x3840008327034a)) (w 0x2e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2577796 : (runProg 5 (evenMask 217) (s2577796,get4 s2577796 0) p2577796).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1.H4 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h59 h80 h95 h97 h125
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := posOk (f:=f) (i:=97) ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mpr h97)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u97 (R u65 Z27 65) 97)
  have u69 := (R u97 (R u65 Z30 65) 97)
  have u73 := (R u97 (R u65 Z32 65) 97)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u33 := (R u97 Z1659 97)
  have u34 := Z1712
  have u98 := Z1713
  have u100 := (R u98 (R u97 Z1730 97) 98)
  have u106 := (R u98 (R u97 Z1732 97) 98)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u61 := (R u63 (R u55 Z3238 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u17 := (R u97 Z3990 97)
  have u81 := (R u97 Z3992 97)
  have u50 := (R u97 Z4089 97)
  have u114 := (R u97 Z4090 97)
  have u99 := (R u98 (R u97 (R u65 Z1689 65) 97) 98)
  have u101 := (R u98 (R u97 (R u65 Z1692 65) 97) 98)
  have u105 := (R u98 (R u97 (R u65 Z1694 65) 97) 98)
  have u113 := (R u98 (R u97 (R u65 Z1695 65) 97) 98)
  have good : Claims4 f s2577796 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3488,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u18 Z1083 18),Z3861,(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨(R u55 Z1964 55),Z4049,(R u55 Z1964 55),(R u55 Z1964 55)⟩,Z2678⟩,⟨⟨Z346,Z3593,Z346,Z346⟩,⟨Z1202,Z3913,Z1202,Z1202⟩,⟨Z2076,Z4075,Z2076,Z2076⟩,(R u63 (R u55 Z2823 55) 63)⟩,⟨⟨Z628,Z3706,Z628,Z628⟩,⟨Z1413,Z3955,Z1413,Z1413⟩,⟨Z2240,Z4109,Z2240,Z2240⟩,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R u80 Z824 80),Z3774,(R u80 Z824 80),(R u80 Z824 80)⟩,⟨(R u127 (R u95 Z1594 95) 127),(R u97 Z4021 97),(R u127 (R u95 Z1594 95) 127),(R u127 (R u95 Z1594 95) 127)⟩,⟨Z2351,Z4156,Z2351,Z2351⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3496,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u82 Z1109 82),Z3868,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R (R (R (R Z2005 u99 99) u101 101) u111 111) u119 119),Z4054,(R (R (R (R Z2005 u99 99) u101 101) u111 111) u119 119),(R (R (R (R Z2005 u99 99) u101 101) u111 111) u119 119)⟩,(R (R (R (R Z2747 u101 101) u113 113) u119 119) u125 125)⟩,⟨⟨(R u1 Z421 1),Z3614,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R (R Z1282 u73 73) u81 81),Z3923,(R (R Z1282 u73 73) u81 81),(R (R Z1282 u73 73) u81 81)⟩,⟨(R u34 Z2131 34),(R u97 Z4082 97),(R u34 Z2131 34),(R u34 Z2131 34)⟩,Z2859⟩,⟨⟨Z634,Z3735,Z634,Z634⟩,⟨(R (R Z1473 u31 31) u61 61),Z3960,(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨(R (R Z2300 u47 47) u61 61),Z4113,(R (R Z2300 u47 47) u61 61),(R (R Z2300 u47 47) u61 61)⟩,Z2966⟩,⟨⟨Z961,Z3816,Z961,Z961⟩,⟨Z1617,Z4030,Z1617,Z1617⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),Z4163,(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,Z3328⟩⟩,⟨⟨⟨Z302,Z3524,Z302,Z302⟩,⟨(R u55 Z1145 55),Z3876,(R u55 Z1145 55),(R u55 Z1145 55)⟩,⟨Z2011,Z4061,Z2011,Z2011⟩,Z2781⟩,⟨⟨Z524,Z3618,Z524,Z524⟩,⟨(R (R Z1364 u31 31) u59 59),Z3934,(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩,⟨(R (R (R Z2219 u105 105) u111 111) u123 123),(R u97 Z4094 97),(R (R (R Z2219 u105 105) u111 111) u123 123),(R (R (R Z2219 u105 105) u111 111) u123 123)⟩,(R u55 Z2869 55)⟩,⟨⟨Z724,Z3756,Z724,Z724⟩,⟨Z1504,(R u97 Z3968 97),Z1504,Z1504⟩,⟨(R (R (R (R Z2328 u101 101) u105 105) u111 111) u125 125),Z4131,(R (R (R (R Z2328 u101 101) u105 105) u111 111) u125 125),(R (R (R (R Z2328 u101 101) u105 105) u111 111) u125 125)⟩,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨(R u18 Z983 18),Z3833,(R u18 Z983 18),(R u18 Z983 18)⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z4038,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3372⟩⟩,⟨⟨⟨Z315,Z3575,Z315,Z315⟩,⟨Z1182,Z3902,Z1182,Z1182⟩,⟨Z2031,Z4067,Z2031,Z2031⟩,(R u63 (R u55 Z2815 55) 63)⟩,⟨⟨Z531,Z3637,Z531,Z531⟩,⟨Z1401,Z3944,Z1401,Z1401⟩,⟨Z2224,(R u97 Z4102 97),Z2224,Z2224⟩,Z2912⟩,⟨⟨(R (R (R Z749 u16 16) u31 31) u47 47),Z3763,(R (R (R Z749 u16 16) u31 31) u47 47),(R (R (R Z749 u16 16) u31 31) u47 47)⟩,⟨Z1516,Z3976,Z1516,Z1516⟩,⟨Z2332,Z4139,Z2332,Z2332⟩,Z3177⟩,⟨⟨(R (R Z1070 u69 69) u81 81),Z3849,(R (R Z1070 u69 69) u81 81),(R (R Z1070 u69 69) u81 81)⟩,⟨(R u34 Z1922 34),Z4044,(R u34 Z1922 34),(R u34 Z1922 34)⟩,Z2647,Z3462⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3489,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u18 Z1089 18),Z3863,(R u18 Z1089 18),(R u18 Z1089 18)⟩,⟨(R u55 Z1968 55),Z4050,(R u55 Z1968 55),(R u55 Z1968 55)⟩,(R (R Z2699 u100 100) u114 114)⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z3595,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨Z1205,Z3914,Z1205,Z1205⟩,⟨(R Z2086 u33 33),Z4077,(R Z2086 u33 33),(R Z2086 u33 33)⟩,(R u63 (R u55 Z2824 55) 63)⟩,⟨⟨Z630,Z3716,Z630,Z630⟩,⟨(R (R Z1469 u31 31) u61 61),Z3956,(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨Z2256,Z4110,Z2256,Z2256⟩,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z3794,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u127 (R u95 Z1597 95) 127),Z4025,(R u127 (R u95 Z1597 95) 127),(R u127 (R u95 Z1597 95) 127)⟩,⟨Z2359,Z4158,Z2359,Z2359⟩,Z3318⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3498,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1129,Z3873,Z1129,Z1129⟩,⟨(R (R (R Z2008 u101 101) u111 111) u119 119),Z4056,(R (R (R Z2008 u101 101) u111 111) u119 119),(R (R (R Z2008 u101 101) u111 111) u119 119)⟩,(R (R (R (R Z2752 u101 101) u113 113) u119 119) u125 125)⟩,⟨⟨(R u1 Z426 1),Z3615,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u82 Z1323 82),Z3925,(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R (R Z2193 u47 47) u59 59),(R u97 Z4084 97),(R (R Z2193 u47 47) u59 59),(R (R Z2193 u47 47) u59 59)⟩,(R u55 Z2860 55)⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z3739,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨Z1501,Z3964,Z1501,Z1501⟩,⟨(R (R Z2302 u47 47) u61 61),Z4124,(R (R Z2302 u47 47) u61 61),(R (R Z2302 u47 47) u61 61)⟩,Z2969⟩,⟨⟨(R (R Z964 u67 67) u81 81),Z3823,(R (R Z964 u67 67) u81 81),(R (R Z964 u67 67) u81 81)⟩,⟨(R (R (R Z1629 u16 16) u31 31) u64 64),Z4034,(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R (R Z1629 u16 16) u31 31) u64 64)⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),Z4167,(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,Z3333⟩⟩,⟨⟨⟨Z305,Z3546,Z305,Z305⟩,⟨(R u95 Z1166 95),Z3879,(R u95 Z1166 95),(R u95 Z1166 95)⟩,⟨Z2013,Z4063,Z2013,Z2013⟩,(R u63 (R u55 Z2808 55) 63)⟩,⟨⟨Z525,Z3619,Z525,Z525⟩,⟨Z1395,Z3935,Z1395,Z1395⟩,⟨(R (R (R Z2221 u99 99) u111 111) u123 123),(R u97 Z4096 97),(R (R (R Z2221 u99 99) u111 111) u123 123),(R (R (R Z2221 u99 99) u111 111) u123 123)⟩,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z735,Z3758,Z735,Z735⟩,⟨Z1510,Z3969,Z1510,Z1510⟩,⟨Z2329,Z4135,Z2329,Z2329⟩,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨(R u82 Z1000 82),Z3835,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u34 Z1800 34),Z4039,(R u34 Z1800 34),(R u34 Z1800 34)⟩,Z2594,Z3395⟩⟩,⟨⟨⟨Z317,Z3578,Z317,Z317⟩,⟨Z1190,Z3906,Z1190,Z1190⟩,⟨Z2045,Z4070,Z2045,Z2045⟩,(R u63 (R u55 Z2817 55) 63)⟩,⟨⟨Z618,Z3639,Z618,Z618⟩,⟨Z1404,Z3945,Z1404,Z1404⟩,⟨Z2228,Z4104,Z2228,Z2228⟩,Z2922⟩,⟨⟨(R u80 Z814 80),Z3764,(R u80 Z814 80),(R u80 Z814 80)⟩,⟨(R u127 (R u95 Z1586 95) 127),Z3979,(R u127 (R u95 Z1586 95) 127),(R u127 (R u95 Z1586 95) 127)⟩,⟨Z2339,Z4140,Z2339,Z2339⟩,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨(R (R Z1075 u69 69) u81 81),Z3854,(R (R Z1075 u69 69) u81 81),(R (R Z1075 u69 69) u81 81)⟩,⟨(R u34 Z1923 34),Z4045,(R u34 Z1923 34),(R u34 Z1923 34)⟩,Z2655,Z3463⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3491,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u18 Z1094 18),Z3864,(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨(R u55 Z1974 55),(R u97 Z4052 97),(R u55 Z1974 55),(R u55 Z1974 55)⟩,Z2700⟩,⟨⟨Z353,Z3596,Z353,Z353⟩,⟨Z1242,Z3916,Z1242,Z1242⟩,⟨(R u34 Z2125 34),Z4078,(R u34 Z2125 34),(R u34 Z2125 34)⟩,(R u63 (R u55 Z2826 55) 63)⟩,⟨⟨Z632,Z3719,Z632,Z632⟩,⟨(R (R Z1470 u31 31) u61 61),Z3957,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨Z2276,Z4111,Z2276,Z2276⟩,(R (R (R (R Z2959 u105 105) u113 113) u123 123) u125 125)⟩,⟨⟨Z917,Z3799,Z917,Z917⟩,⟨(R u127 (R u95 Z1598 95) 127),Z4028,(R u127 (R u95 Z1598 95) 127),(R u127 (R u95 Z1598 95) 127)⟩,⟨Z2365,Z4160,Z2365,Z2365⟩,Z3325⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3505,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨(R u55 Z1133 55),Z3874,(R u55 Z1133 55),(R u55 Z1133 55)⟩,⟨(R (R (R Z2009 u99 99) u111 111) u119 119),Z4059,(R (R (R Z2009 u99 99) u111 111) u119 119),(R (R (R Z2009 u99 99) u111 111) u119 119)⟩,Z2753⟩,⟨⟨Z512,Z3616,Z512,Z512⟩,⟨Z1341,(R u97 Z3927 97),Z1341,Z1341⟩,⟨(R (R Z2195 u47 47) u59 59),(R u97 Z4086 97),(R (R Z2195 u47 47) u59 59),(R (R Z2195 u47 47) u59 59)⟩,(R u55 Z2865 55)⟩,⟨⟨Z671,Z3741,Z671,Z671⟩,⟨Z1502,Z3965,Z1502,Z1502⟩,⟨(R (R (R (R Z2323 u101 101) u105 105) u111 111) u125 125),Z4128,(R (R (R (R Z2323 u101 101) u105 105) u111 111) u125 125),(R (R (R (R Z2323 u101 101) u105 105) u111 111) u125 125)⟩,(R Z2991 u50 50)⟩,⟨⟨(R u18 Z971 18),Z3824,(R u18 Z971 18),(R u18 Z971 18)⟩,⟨(R (R (R Z1630 u16 16) u31 31) u64 64),Z4035,(R (R (R Z1630 u16 16) u31 31) u64 64),(R (R (R Z1630 u16 16) u31 31) u64 64)⟩,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3337⟩⟩,⟨⟨⟨Z308,Z3572,Z308,Z308⟩,⟨Z1167,Z3881,Z1167,Z1167⟩,⟨Z2016,Z4064,Z2016,Z2016⟩,(R u63 (R u55 Z2811 55) 63)⟩,⟨⟨Z529,Z3632,Z529,Z529⟩,⟨Z1399,Z3936,Z1399,Z1399⟩,⟨(R (R (R (R Z2222 u99 99) u105 105) u111 111) u123 123),(R u97 Z4098 97),(R (R (R (R Z2222 u99 99) u105 105) u111 111) u123 123),(R (R (R (R Z2222 u99 99) u105 105) u111 111) u123 123)⟩,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨(R (R (R Z747 u16 16) u31 31) u47 47),Z3760,(R (R (R Z747 u16 16) u31 31) u47 47),(R (R (R Z747 u16 16) u31 31) u47 47)⟩,⟨Z1513,Z3972,Z1513,Z1513⟩,⟨Z2330,Z4136,Z2330,Z2330⟩,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨(R Z1046 u17 17),Z3837,(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨(R u34 Z1813 34),Z4040,(R u34 Z1813 34),(R u34 Z1813 34)⟩,(R (R (R (R Z2641 u99 99) u113 113) u119 119) u123 123),Z3452⟩⟩,⟨⟨⟨Z318,Z3589,Z318,Z318⟩,⟨Z1196,Z3909,Z1196,Z1196⟩,⟨Z2047,Z4073,Z2047,Z2047⟩,(R u63 (R u55 Z2820 55) 63)⟩,⟨⟨Z621,Z3641,Z621,Z621⟩,⟨Z1407,Z3946,Z1407,Z1407⟩,⟨Z2229,Z4105,Z2229,Z2229⟩,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R u80 Z816 80),Z3765,(R u80 Z816 80),(R u80 Z816 80)⟩,⟨(R u127 (R u95 Z1588 95) 127),Z3980,(R u127 (R u95 Z1588 95) 127),(R u127 (R u95 Z1588 95) 127)⟩,⟨Z2341,Z4153,Z2341,Z2341⟩,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨(R u18 Z1077 18),Z3858,(R u18 Z1077 18),(R u18 Z1077 18)⟩,⟨Z1958,Z4046,Z1958,Z1958⟩,Z2656,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u1 Z206 1),Z3495,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u18 Z1095 18),Z3866,(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨(R u55 Z1977 55),Z4053,(R u55 Z1977 55),(R u55 Z1977 55)⟩,(R u55 Z2716 55)⟩,⟨⟨(R Z377 u16 16),Z3613,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1248,Z3917,Z1248,Z1248⟩,⟨(R u34 Z2128 34),(R u97 Z4080 97),(R u34 Z2128 34),(R u34 Z2128 34)⟩,(R u55 Z2829 55)⟩,⟨⟨Z633,Z3733,Z633,Z633⟩,⟨(R (R Z1471 u31 31) u61 61),Z3959,(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨(R (R Z2299 u47 47) u61 61),Z4112,(R (R Z2299 u47 47) u61 61),(R (R Z2299 u47 47) u61 61)⟩,(R (R (R (R Z2964 u105 105) u113 113) u123 123) u125 125)⟩,⟨⟨(R Z940 u17 17),Z3813,(R Z940 u17 17),(R Z940 u17 17)⟩,⟨(R u127 (R u95 Z1599 95) 127),Z4029,(R u127 (R u95 Z1599 95) 127),(R u127 (R u95 Z1599 95) 127)⟩,⟨Z2435,Z4161,Z2435,Z2435⟩,Z3327⟩⟩,⟨⟨⟨Z300,Z3521,Z300,Z300⟩,⟨(R u55 Z1139 55),Z3875,(R u55 Z1139 55),(R u55 Z1139 55)⟩,⟨(R (R (R (R Z2010 u99 99) u101 101) u111 111) u119 119),Z4060,(R (R (R (R Z2010 u99 99) u101 101) u111 111) u119 119),(R (R (R (R Z2010 u99 99) u101 101) u111 111) u119 119)⟩,(R Z2776 u50 50)⟩,⟨⟨Z518,Z3617,Z518,Z518⟩,⟨(R (R Z1363 u31 31) u59 59),Z3928,(R (R Z1363 u31 31) u59 59),(R (R Z1363 u31 31) u59 59)⟩,⟨(R (R (R (R Z2217 u99 99) u105 105) u111 111) u123 123),(R u97 Z4092 97),(R (R (R (R Z2217 u99 99) u105 105) u111 111) u123 123),(R (R (R (R Z2217 u99 99) u105 105) u111 111) u123 123)⟩,(R u55 Z2866 55)⟩,⟨⟨(R Z695 u16 16),Z3745,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1503,Z3966,Z1503,Z1503⟩,⟨(R (R (R Z2325 u105 105) u111 111) u125 125),Z4129,(R (R (R Z2325 u105 105) u111 111) u125 125),(R (R (R Z2325 u105 105) u111 111) u125 125)⟩,(R (R Z3017 u106 106) u114 114)⟩,⟨⟨(R u18 Z981 18),Z3830,(R u18 Z981 18),(R u18 Z981 18)⟩,⟨(R (R (R Z1631 u16 16) u31 31) u64 64),(R u97 Z4037 97),(R (R (R Z1631 u16 16) u31 31) u64 64),(R (R (R Z1631 u16 16) u31 31) u64 64)⟩,(R (R Z2482 u111 111) u128 128),Z3339⟩⟩,⟨⟨⟨Z309,Z3574,Z309,Z309⟩,⟨(R u95 Z1169 95),Z3901,(R u95 Z1169 95),(R u95 Z1169 95)⟩,⟨Z2020,(R u97 Z4066 97),Z2020,Z2020⟩,(R u63 (R u55 Z2814 55) 63)⟩,⟨⟨Z530,Z3635,Z530,Z530⟩,⟨Z1400,Z3938,Z1400,Z1400⟩,⟨Z2223,(R u97 Z4100 97),Z2223,Z2223⟩,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨(R (R (R Z748 u16 16) u31 31) u47 47),Z3762,(R (R (R Z748 u16 16) u31 31) u47 47),(R (R (R Z748 u16 16) u31 31) u47 47)⟩,⟨Z1515,Z3975,Z1515,Z1515⟩,⟨Z2331,Z4137,Z2331,Z2331⟩,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z1064,Z3841,Z1064,Z1064⟩,⟨(R u34 Z1911 34),Z4041,(R u34 Z1911 34),(R u34 Z1911 34)⟩,(R (R (R (R Z2646 u99 99) u113 113) u119 119) u123 123),Z3460⟩⟩,⟨⟨⟨Z336,Z3591,Z336,Z336⟩,⟨Z1199,Z3912,Z1199,Z1199⟩,⟨Z2057,Z4074,Z2057,Z2057⟩,(R u63 (R u55 Z2821 55) 63)⟩,⟨⟨Z622,Z3703,Z622,Z622⟩,⟨Z1412,Z3949,Z1412,Z1412⟩,⟨Z2235,Z4108,Z2235,Z2235⟩,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R u80 Z821 80),Z3773,(R u80 Z821 80),(R u80 Z821 80)⟩,⟨(R u127 (R u95 Z1592 95) 127),Z4019,(R u127 (R u95 Z1592 95) 127),(R u127 (R u95 Z1592 95) 127)⟩,⟨Z2343,Z4154,Z2343,Z2343⟩,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨(R u18 Z1082 18),Z3860,(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨(R u55 Z1961 55),Z4048,(R u55 Z1961 55),(R u55 Z1961 55)⟩,(R Z2670 u50 50),Z3467⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2577796 ok2577796)
