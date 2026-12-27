import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2404288 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 855780697969049742) (lf 15101272279) (lf 3408225)) (node (lf 87420906365063) (lf 1548475) (lf 893029) (lf 14631067738)) (node (lf 14496743572) (lf 14564335817) (lf 647215) (lf 15369683030)) (node (lf 1876149) (lf 114912858284177) (lf 3187075) (lf 1876149))) (node (node (lf 13355786375) (lf 32439284424723) (lf 1558295504352788506) (lf 3539315)) (node (lf 97316511015053) (lf 12819325103) (lf 127008761233574) (lf 11677769774)) (node (lf 120407194820755) (lf 129206509461643) (lf 138005152948435) (lf 131956428636256)) (node (lf 11879653543) (lf 120410953392339) (lf 3473695) (lf 11879653543))) (node (node (lf 5033287691) (lf 7852236853) (lf 123709890977997) (lf 102264245534736)) (node (lf 10403094675) (lf 696393) (lf 138004616011979) (lf 128655075131446)) (node (lf 120958896734348) (lf 15906611405) (lf 139104664576213) (lf 133056611369066)) (node (lf 129204361715851) (lf 6241853525) (lf 3391803) (lf 129204361715851))) (node (node (lf 112709673787531) (lf 1414163272303001626) (lf 12986944727638820388896) (lf 113260301500446)) (node (lf 10671546515) (lf 127007083520135) (lf 139104127639757) (lf 15033172035)) (node (lf 352291) (lf 113813011087502) (lf 16846315707) (lf 352291)) (node (lf 15906218125) (lf 119311441748167) (lf 3195211) (lf 15906218125)))) (node (node (node (lf 1204363) (lf 11879702697) (lf 1777879) (lf 3539297)) (node (lf 113810124972175) (lf 16980091067) (lf 1941733) (lf 15704809578)) (node (lf 1269787) (lf 14564270217) (lf 132507057856721) (lf 133055269191766)) (node (lf 88859811084653856798556166) (lf 123709085556881) (lf 3326211) (lf 88859811084653856798556166))) (node (node (lf 11208417415) (lf 133602810945683) (lf 1126020867820241098) (lf 3449251)) (node (lf 114910844559503) (lf 12819226783) (lf 15638257865) (lf 131953073193006)) (node (lf 8043618172539877081226) (lf 1679437) (lf 133605898215603) (lf 15704342629)) (node (lf 15637815465) (lf 120410819158163) (lf 3227941) (lf 15637815465))) (node (node (lf 10403029131) (lf 16443220149) (lf 139103053766861) (lf 119856431841296)) (node (lf 12013723795) (lf 1876169) (lf 1126029664987136170) (lf 12482797626)) (node (lf 1288047087694594062) (lf 5436465223) (lf 9298262528114529304756) (lf 138554706460786)) (node (lf 8633913990596238000266) (lf 16443416787) (lf 3547567) (lf 8633913990596238000266))) (node (node (lf 918828891648401546) (lf 103916399648939) (lf 123709823844560) (lf 128653464518686)) (node (lf 12282224791) (lf 127008023044231) (lf 8855504637150434525356) (lf 16241279043)) (node (lf 1400995) (lf 53331750412305) (lf 2072701) (lf 1400995)) (node (lf 3154436111) (lf 118761685926086) (lf 3359063) (lf 3154436111)))) (node (node (node (lf 1105927) (lf 16174686381) (lf 15101272265) (lf 3309933)) (node (lf 113811198697611) (lf 2072765) (lf 128108608643271) (lf 16912769148)) (node (lf 50031738707979) (lf 99740291179273090748661770) (lf 132506990739664) (lf 128657491050586)) (node (lf 127005875364007) (lf 132505178546321) (lf 3547567) (lf 127005875364007))) (node (node (lf 11342520455) (lf 6863008549520194945170) (lf 1126020317460381850) (lf 3391869)) (node (lf 792713258540826760) (lf 12752224432) (lf 132506789159081) (lf 12214362166)) (node (lf 12684796045) (lf 7315529805) (lf 1126033512673722546) (lf 16241279077)) (node (lf 90068884478223274941366282) (lf 133605092909203) (lf 3244331) (lf 90068884478223274941366282))) (node (node (lf 11476787339) (lf 1396146124410372118) (lf 15101305045) (lf 128652524994576)) (node (lf 14161436819) (lf 1630279) (lf 1126029114627145898) (lf 126456320278586)) (node (lf 105014031999119) (lf 5302214671) (lf 1999064) (lf 105014031999119)) (node (lf 11879686315) (lf 14564368533) (lf 3260741) (lf 11879686315))) (node (node (lf 25840603766799) (lf 9224227824150620029098) (lf 123709823844560) (lf 11678277678)) (node (lf 118208171532435) (lf 1646665) (lf 925799) (lf 123159127523406)) (node (lf 10773348927599370633250) (lf 62128917192777) (lf 139104664527069) (lf 10773348927599370633250)) (node (lf 105015240155303) (lf 118211594469526) (lf 3539287) (lf 105015240155303)))) (node (node (node (lf 4765048839) (lf 16174686353) (lf 51133398212635) (lf 3359091)) (node (lf 113811198828687) (lf 1564855) (lf 127558852821158) (lf 113261375242286)) (node (lf 14698111123) (lf 129207314784459) (lf 1990771) (lf 15033213024)) (node (lf 8486285992611741450374) (lf 1728595) (lf 3522833) (lf 8486285992611741450374))) (node (node (lf 13490266249) (lf 1482805) (lf 68725987057755) (lf 3383707)) (node (lf 1204243) (lf 614467) (lf 7181459499) (lf 123157516910646)) (node (lf 120956615032972) (lf 13758980237) (lf 13724936101521842143284) (lf 131956831289446)) (node (lf 129205167038635) (lf 1089990970819895442) (lf 3506487) (lf 129205167038635))) (node (node (lf 13624500363) (lf 104465886920854) (lf 9298167940976811344076) (lf 95668115193886)) (node (lf 1237015) (lf 118211393167559) (lf 110016382146554406048989228) (lf 138550948364346)) (node (lf 104464276177038) (lf 114363102478534) (lf 16980599003) (lf 104464276177038)) (node (lf 12685025453) (lf 1540279456911474758) (lf 3211591) (lf 12685025453))) (node (node (lf 81605370723237347941498886) (lf 9224227823600260169882) (lf 1053968771944571042) (lf 1335363)) (node (lf 7896026205551422750854) (lf 14027399367) (lf 876623) (lf 131955220676686)) (node (lf 1417385) (lf 132505178595533) (lf 1139548160517701820) (lf 1417385)) (node (lf 96218744414351) (lf 123709622509781) (lf 3490139) (lf 96218744414351))))) (node (node (node (node (lf 1138823) (lf 855780147877691534) (lf 15101272279) (lf 3440993)) (node (lf 96216999387271) (lf 16980091067) (lf 958565) (lf 15033720928)) (node (lf 118757323341960) (lf 15638077641) (lf 13503521123394619293742) (lf 126458199326806)) (node (lf 1026919682631073954) (lf 132506252353743) (lf 3195139) (lf 1026919682631073954))) (node (node (lf 10134610055) (lf 63225878470707) (lf 121510733439179) (lf 3277173)) (node (lf 114908697059469) (lf 12819325087) (lf 16175145191) (lf 15369355310)) (node (lf 120407194820747) (lf 129207314768011) (lf 138005152948403) (lf 133055940280416)) (node (lf 11342766217) (lf 133605092925651) (lf 3490079) (lf 11342766217))) (node (node (lf 5033385995) (lf 12685058227) (lf 15101305051) (lf 9664225296)) (node (lf 12013707411) (lf 11953940565911115726914) (lf 130307900137643) (lf 131953610063926)) (node (lf 1302559) (lf 15906480269) (lf 16980549845) (lf 138554169589866)) (node (lf 129205167022219) (lf 7852466261) (lf 3506491) (lf 129205167022219))) (node (node (lf 11611021453) (lf 1414163272302936090) (lf 1585320401323098144) (lf 117658348077086)) (node (lf 12282159251) (lf 127008023109831) (lf 139104127639725) (lf 15435874371)) (node (lf 417827) (lf 1712209) (lf 16846250203) (lf 417827)) (node (lf 1433647) (lf 119311441748119) (lf 3244363) (lf 1433647)))) (node (node (node (lf 1335435) (lf 11879702673) (lf 15101272277) (lf 3195235)) (node (lf 113811198713999) (lf 1548469) (lf 2007269) (lf 16107044899)) (node (lf 32437673615379) (lf 15638012041) (lf 132507057856689) (lf 123159932829786)) (node (lf 127005338443943) (lf 132505178579089) (lf 3350935) (lf 127005338443943))) (node (node (lf 13355901063) (lf 133603213631667) (lf 990912328639266970) (lf 3187075)) (node (lf 97316510998665) (lf 12819341489) (lf 15638257833) (lf 133052584837166)) (node (lf 10403094669) (lf 5436448843) (lf 1126034063570518226) (lf 15705350250)) (node (lf 15637749897) (lf 133604958691475) (lf 3260709) (lf 15637749897))) (node (node (lf 11476770955) (lf 1098981675319574676) (lf 14832853197) (lf 123154966773776)) (node (lf 14161207443) (lf 1745101) (lf 1062978719843958954) (lf 113262180548666)) (node (lf 1288047087694561294) (lf 44535523106831) (lf 16443580633) (lf 1288047087694561294)) (node (lf 4094009387) (lf 14295916693) (lf 3178821) (lf 4094009387))) (node (node (lf 1171471) (lf 105015911276715) (lf 15101296856) (lf 131951999451166)) (node (lf 14429708439) (lf 963883583378350214) (lf 9298226494919463764140) (lf 16912449603)) (node (lf 1466531) (lf 62127843434513) (lf 1711436585663037532) (lf 1466531)) (node (lf 97318524510375) (lf 972895731106496662) (lf 3408215) (lf 97318524510375)))) (node (node (node (lf 2617368583) (lf 11879653521) (lf 1843417) (lf 3211631)) (node (lf 96217938911367) (lf 16980091061) (lf 128108608413863) (lf 100067235512366)) (node (lf 10671579283) (lf 120410416455883) (lf 132506990739632) (lf 131956025983066)) (node (lf 127005338427527) (lf 8265082710607389065360) (lf 3383707) (lf 127005338427527))) (node (node (lf 13490004103) (lf 8929043885775664726162) (lf 1810525) (lf 3416479)) (node (lf 936828446616682632) (lf 1556656) (lf 8855486620552901755048) (lf 113261912113206)) (node (lf 14832607381) (lf 14027432139) (lf 2007157) (lf 16242221170)) (node (lf 102816082665643) (lf 133605361344659) (lf 3326251) (lf 102816082665643))) (node (node (lf 13624270987) (lf 105015642841239) (lf 15101305037) (lf 131951059927056)) (node (lf 1220755) (lf 47834058006599) (lf 1941613) (lf 128655343566906)) (node (lf 87421510402190) (lf 114912858300615) (lf 1900760) (lf 87421510402190)) (node (lf 12684992683) (lf 16443482325) (lf 3293509) (lf 12684992683))) (node (node (lf 43432789811215) (lf 9224227824150620029082) (lf 1859683) (lf 12214255651)) (node (lf 118209782145171) (lf 5436416071) (lf 925775) (lf 15369617486)) (node (lf 1384611) (lf 53331750363153) (lf 1139548161054703836) (lf 1384611)) (node (lf 97318524477583) (lf 1777753) (lf 3359067) (lf 97318524477583)))) (node (node (node (lf 9597689991) (lf 8855234388183685070992) (lf 1558296054712647754) (lf 3391859)) (node (lf 6420178585566483398790) (lf 1564847) (lf 1044962122311188646) (lf 117659421818926)) (node (lf 14698111115) (lf 129206375243915) (lf 1666395641519816786) (lf 15369764960)) (node (lf 8486322021408760414342) (lf 63227757764691) (lf 3359007) (lf 8486322021408760414342))) (node (node (lf 900812294115631238) (lf 7852171315) (lf 68725987057749) (lf 10939924496)) (node (lf 1812127763) (lf 680003) (lf 7181262891) (lf 12214640694)) (node (lf 120958896783508) (lf 14832771277) (lf 16980549875) (lf 133056342933606)) (node (lf 129204227498123) (lf 1089990970954113170) (lf 3522871) (lf 129204227498123))) (node (node (lf 7453250302387237781643) (lf 171527639564328) (lf 1843297) (lf 100066161770526)) (node (lf 30238650327059) (lf 127007486189767) (lf 139104396091627) (lf 13825065027)) (node (lf 855771350710796430) (lf 936862535504150670) (lf 16980598971) (lf 855771350710796430)) (node (lf 11879686285) (lf 1540279456911474710) (lf 3293511) (lf 11879686285))) (node (node (lf 87420906365067) (lf 1548349) (lf 1089997568963535010) (lf 13825064995)) (node (lf 10134659209) (lf 14564270279) (lf 876591) (lf 133054732320846)) (node (lf 1482921) (lf 114912858316945) (lf 2056383) (lf 1482921)) (node (lf 105015105872015) (lf 14564384981) (lf 3539291) (lf 105015105872015))))) (node (node (node (node (lf 1204359) (lf 1450033) (lf 14564384969) (lf 3490145)) (node (lf 113809185431687) (lf 139100906021045) (lf 1876195) (lf 15436374118)) (node (lf 14496743560) (lf 14027399305) (lf 1974385) (lf 128657222615126)) (node (lf 1368103) (lf 132505178595473) (lf 3227907) (lf 1368103))) (node (node (lf 11208351879) (lf 133602945179827) (lf 138003542139091) (lf 3309941)) (node (lf 97316511015049) (lf 12819292335) (lf 132506789404873) (lf 126455514972206)) (node (lf 120409073868947) (lf 981897982156300426) (lf 134706483716307) (lf 15435874405)) (node (lf 15637749927) (lf 118211795902611) (lf 3522847) (lf 15637749927))) (node (node (lf 5033517067) (lf 12148170901) (lf 139103053766869) (lf 113259361976336)) (node (lf 14161191059) (lf 1679561) (lf 138004481532075) (lf 133053121708086)) (node (lf 18144022454295) (lf 1695823) (lf 16980549813) (lf 133057014022256)) (node (lf 6862972516324592599178) (lf 14564368595) (lf 3522875) (lf 6862972516324592599178))) (node (node (lf 13758505101) (lf 1414162721943142426) (lf 1585320401323032608) (lf 15369224222)) (node (lf 14429642899) (lf 118211393151111) (lf 130307900154029) (lf 15704342595)) (node (lf 811043) (lf 53331750412361) (lf 16846250171) (lf 811043)) (node (lf 3154468903) (lf 119311441649815) (lf 3342667) (lf 3154468903)))) (node (node (node (lf 1335443) (lf 16174686383) (lf 15101272277) (lf 3228003)) (node (lf 96217938911371) (lf 16980091061) (lf 1892455) (lf 16107462768)) (node (lf 32437673615371) (lf 8560262142083443769480) (lf 132507057660081) (lf 15369715802)) (node (lf 127005875314855) (lf 132506252353737) (lf 3449251) (lf 127005875314855))) (node (node (lf 13356032135) (lf 133602945163411) (lf 1126020867820241050) (lf 3219847)) (node (lf 114910844559501) (lf 12752224432) (lf 16175145161) (lf 138550143057966)) (node (lf 12684845205) (lf 6241755211) (lf 1126034063570518194) (lf 16107044965)) (node (lf 1400875) (lf 133605361377491) (lf 3326245) (lf 1400875))) (node (node (lf 13624254603) (lf 1499191) (lf 16980353243) (lf 15369109520)) (node (lf 12013756563) (lf 1876173) (lf 1126029664986939562) (lf 123157785346106)) (node (lf 1288046537603203086) (lf 5436465167) (lf 16376463576) (lf 1288046537603203086)) (node (lf 7315234859) (lf 14832836821) (lf 3195205) (lf 7315234859))) (node (node (lf 17043571204107) (lf 105015911211163) (lf 15101296848) (lf 133051511095326)) (node (lf 14429642887) (lf 1035941177416278150) (lf 9298240007367613317292) (lf 117661569302606)) (node (lf 1859747) (lf 62128917192781) (lf 1711436585662906428) (lf 1859747)) (node (lf 105015240155307) (lf 118761685926038) (lf 3424599) (lf 105015240155307)))) (node (node (node (lf 4764852231) (lf 16174686377) (lf 1777865) (lf 3285391)) (node (lf 113810124955783) (lf 16980091053) (lf 127008828350631) (lf 102266258800686)) (node (lf 10671579275) (lf 129206509478091) (lf 132506990543024) (lf 133055537627226)) (node (lf 127005875298439) (lf 8855378520966094717072) (lf 3244303) (lf 127005875298439))) (node (node (lf 11342585993) (lf 8929061900174174208146) (lf 53332555817045) (lf 3506557)) (node (lf 936845489248256136) (lf 1540272) (lf 1925227) (lf 117659958689846)) (node (lf 14832607373) (lf 14832738507) (lf 68727329415253) (lf 16913309820)) (node (lf 96218878664843) (lf 981902380739747986) (lf 3408183) (lf 96218878664843))) (node (node (lf 11476885643) (lf 104465887019174) (lf 16980353237) (lf 133050571571216)) (node (lf 1482901) (lf 56630687899719) (lf 68727060930637) (lf 131953878499386)) (node (lf 104464276209814) (lf 114912858267791) (lf 16980599027) (lf 104464276209814)) (node (lf 11611234445) (lf 16443416725) (lf 3342661) (lf 11611234445))) (node (node (lf 25840603750407) (lf 9224227824150619963546) (lf 106993846205060452603936802) (lf 12215148598)) (node (lf 118208171532423) (lf 5973286983) (lf 925743) (lf 126457662455886)) (node (lf 1417379) (lf 62128917192721) (lf 1139548161054703804) (lf 1417379)) (node (lf 105015240155279) (lf 53332287348821) (lf 3391835) (lf 105015240155279)))) (node (node (node (lf 10134560903) (lf 1466419) (lf 1558296054712647706) (lf 3424627)) (node (lf 82209907429036952849072140) (lf 1564831) (lf 1044962122311188646) (lf 119858445107246)) (node (lf 14698373275) (lf 129207314800843) (lf 1666395641519685682) (lf 126458870415456)) (node (lf 1384489) (lf 63228026216531) (lf 3408159) (lf 1384489))) (node (node (lf 1812062219) (lf 4094107701) (lf 68725987057741) (lf 95667175669776)) (node (lf 5570256915) (lf 811075) (lf 138004616012003) (lf 15369420854)) (node (lf 120958896783500) (lf 15906513101) (lf 16443662549) (lf 138553901154406)) (node (lf 102816082649227) (lf 1744981) (lf 3277113) (lf 102816082649227))) (node (node (lf 1155085) (lf 1531963) (lf 53332555800609) (lf 102265185058846)) (node (lf 30238650327047) (lf 113812943986823) (lf 132507057873101) (lf 14362001475)) (node (lf 53328528793617) (lf 114363102478478) (lf 16846315755) (lf 53328528793617)) (node (lf 15906250925) (lf 1540279456911376406) (lf 3342663) (lf 15906250925))) (node (node (lf 96216999387275) (lf 68723570860085) (lf 1089999767986790562) (lf 13825761358)) (node (lf 10067542152) (lf 15638012103) (lf 843855) (lf 138552290541646)) (node (lf 1482925) (lf 123709085573321) (lf 2048190) (lf 1482925)) (node (lf 855780697969082534) (lf 14564384981) (lf 3318163) (lf 855780697969082534))))) (node (node (node (node (lf 1335431) (lf 11879702701) (lf 14564384969) (lf 3514795)) (node (lf 96217938927759) (lf 139100906021037) (lf 1908965) (lf 15704342563)) (node (lf 14496727176) (lf 15638143177) (lf 7584194641) (lf 131955757547606)) (node (lf 30239724199943) (lf 132506252353741) (lf 3260675) (lf 30239724199943))) (node (node (lf 13355835527) (lf 133603213615283) (lf 120410684874907) (lf 3252619)) (node (lf 114908697059465) (lf 12819292319) (lf 132506789404841) (lf 128654538260526)) (node (lf 120409073868939) (lf 1053962173263995018) (lf 134706483585203) (lf 15436914790)) (node (lf 11879653513) (lf 133605361361107) (lf 3178789) (lf 11879653513))) (node (node (lf 9597722763) (lf 16443154611) (lf 14832853205) (lf 117657408552976)) (node (lf 10403111059) (lf 1745097) (lf 1126029664987136202) (lf 138550679928886)) (node (lf 1288047087694594070) (lf 5436465227) (lf 16443416757) (lf 138554572243056)) (node (lf 8633859947400709554314) (lf 14832804051) (lf 3350935) (lf 8633859947400709554314))) (node (node (lf 13758734477) (lf 105016045559979) (lf 1585320401054597152) (lf 126454441230366)) (node (lf 10671546503) (lf 127007486173319) (lf 139104396091597) (lf 16107044931)) (node (lf 1368227) (lf 62128917192783) (lf 16846119099) (lf 1368227)) (node (lf 3154468879) (lf 118211661586583) (lf 3277139) (lf 3154468879)))) (node (node (node (lf 89070240874630) (lf 11879686289) (lf 1777877) (lf 3309923)) (node (lf 113810124955787) (lf 1548461) (lf 6913024071) (lf 16241680498)) (node (lf 50031738740763) (lf 1663051) (lf 132506789224625) (lf 126458467762266)) (node (lf 127004935774343) (lf 123709085524113) (lf 3514795) (lf 127004935774343))) (node (node (lf 9731907719) (lf 133603213598867) (lf 1126020867820175514) (lf 3375485)) (node (lf 114910844559497) (lf 1556668) (lf 16175145129) (lf 102266795671606)) (node (lf 12684845197) (lf 7315497035) (lf 1126034063570387122) (lf 16108003440)) (node (lf 58827831894059) (lf 120410953375891) (lf 3211559) (lf 58827831894059))) (node (node (lf 10403045515) (lf 1396146674501828630) (lf 139103322218709) (lf 126453501706256)) (node (lf 14161240211) (lf 125358554317000) (lf 9224435015574619766954) (lf 15369453626)) (node (lf 105014032031895) (lf 5302214727) (lf 1999080) (lf 105014032031895)) (node (lf 7315365933) (lf 16443449557) (lf 3227973) (lf 7315365933))) (node (node (lf 17043571204103) (lf 102816351084699) (lf 15101264080) (lf 11677319203)) (node (lf 14429905047) (lf 1035945575462789254) (lf 925803) (lf 119860592590926)) (node (lf 434221) (lf 53331750395921) (lf 1711436585126035516) (lf 434221)) (node (lf 97318524510351) (lf 118761685827734) (lf 3490135) (lf 97318524510351)))) (node (node (node (lf 4764917767) (lf 132503030800529) (lf 1794139) (lf 3482023)) (node (lf 113811198697607) (lf 1564859) (lf 127558852821190) (lf 11677491246)) (node (lf 14698143899) (lf 113813212455051) (lf 132506722107568) (lf 138553095848026)) (node (lf 6715398561535624495238) (lf 8855446076609772716176) (lf 3457297) (lf 6715398561535624495238))) (node (node (lf 13490069641) (lf 8929061901273685835922) (lf 53332555817037) (lf 3539325)) (node (lf 936845489248239752) (lf 581699) (lf 7315742795) (lf 119858981978166)) (node (lf 103364428988556) (lf 15906480331) (lf 13724904574675183108148) (lf 128658296356966)) (node (lf 129204361732267) (lf 1089988771796639890) (lf 3424567) (lf 129204361732267))) (node (node (lf 13624369291) (lf 104465887019158) (lf 16980353229) (lf 10940039198)) (node (lf 1745045) (lf 98531217785703672605851654) (lf 68726792233005) (lf 133053390143546)) (node (lf 104464276209806) (lf 113813078204559) (lf 16980599019) (lf 104464276209806)) (node (lf 15906218155) (lf 1761367) (lf 3162439) (lf 15906218155))) (node (node (lf 43433863667727) (lf 9224218816401005428890) (lf 133606435250403) (lf 12483584058)) (node (lf 118209782210711) (lf 5973352521) (lf 876647) (lf 128656685744206)) (node (lf 1482915) (lf 123709085573325) (lf 1139548161054572732) (lf 1482915)) (node (lf 105015105904807) (lf 53332287348809) (lf 3440987) (lf 105015105904807)))) (node (node (node (lf 11208302727) (lf 32439284441139) (lf 1558296054712582170) (lf 3506547)) (node (lf 79724190736521) (lf 12819325111) (lf 127558852591782) (lf 123156980039726)) (node (lf 102815008776339) (lf 120410416439435) (lf 1666395090623021106) (lf 128657893703776)) (node (lf 3825541159) (lf 102158438020455122562727954) (lf 3440927) (lf 3825541159))) (node (node (lf 2885804043) (lf 7852204085) (lf 123709890978005) (lf 100065222246416)) (node (lf 10134659219) (lf 630857) (lf 130307900334283) (lf 126456051843126)) (node (lf 990895282450497676) (lf 14027432077) (lf 16443662517) (lf 131957099724906)) (node (lf 129205167055019) (lf 6241820755) (lf 3326265) (lf 129205167055019))) (node (node (lf 9731940491) (lf 33539064487963) (lf 1585320401323098192) (lf 10603749406)) (node (lf 47832447049751) (lf 127008023060679) (lf 132507057873069) (lf 14630469699)) (node (lf 319523) (lf 114363102445710) (lf 16846315739) (lf 319523)) (node (lf 15906349229) (lf 1540278906820018198) (lf 3162443) (lf 15906349229))) (node (node (lf 113809185431691) (lf 68723570860077) (lf 827491) (lf 14362632278)) (node (lf 118757323341960) (lf 13490512009) (lf 843823) (lf 123159664394326)) (node (lf 1876141) (lf 132505178595529) (lf 3162371) (lf 1876141)) (node (lf 855780697969082510) (lf 123709622509769) (lf 3375457) (lf 855780697969082510))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d2e27884f30de9 0xd723a6c301059d 0x1a923a7c36105f2 0x1aa23a8c73909ea) (w 0x1d463a884f109fe 0x26a2cdc6390b35 0xdec1ae475380a2 0x1d5e08786cc8eab)) (q (w 0xb3a3acc477092d 0x43c368475b880e 0x166c2ff475d8e1e 0x10a23b0c14b0ebf) (w 0x8c1af4763863a 0x1d9e199874c8ecb 0xe04167476986be 0xc5c167476b86f6))) (q (q (w 0x16962c885a48edb 0xd823b7c1bf0405 0x39c0ac477185a2 0x13bc27b87388ee7) (w 0x1dde08781488eeb 0x3a3b4c76906c1 0x80a117c16b045e 0xcf428947798536)) (q (w 0x75c2ba477b8a2e 0x136c288477d83a6 0x1e061e287668eff 0x14ba3c1c4090aa5) (w 0x136c26347858a76 0x1e26208846e8f0f 0x5523c5c38308dd 0x3ac0ac478d853a)))) (q (q (q (w 0xa7414d86588f1f 0x1e4e04c81568f23 0x1aca3cac67f001d 0x3a3cbc6930132) (w 0x1e663498675011a 0x18123cdc5930c5d 0x85415946058c0e 0x1e7e1c6846e8f3b)) (q (w 0x11922c6c58d0b6d 0x18e42f945b78ebe 0x1e8e2c785c28f43 0x16742e0c6330b81) (w 0x1e8e3d185f88f4b 0x3a340c681001d 0x1a0c00747a78d22 0x19de33b800e8d07))) (q (q (w 0x10ba3d4c2e306b1 0x1eae2ac84490626 0x1e4a3d6c3fd0eb5 0xddc16747938552) (w 0x1ec610e82608f5f 0x17b23d9c58f0b71 0x1ed62cf85ed8c52 0x18e42f447b787ba)) (q (w 0x1ee62c6859e8bd3 0x3f233ac675001d 0x6d40ff47bb81d2 0x1efe10382b08f7b) (w 0x17fa224c449059d 0x18cc31847c18bd2 0x163e2c785a28f87 0x56a2d1c4090aa1))))) (q (q (q (q (w 0x23c0ab47c58132 0x1c0433f81828f8f 0x1f262e582c28cff 0x1a4639a86910305) (w 0x1cd633584f30cc1 0x162e0b8858b0b59 0x5522d6c08d02ad 0x14ec2a847cb81c2)) (q (w 0x15940df84cc8f9b 0x1f4610682ac8f9f 0x94413085c10b69 0x1f5629d852c8fa7) (w 0x13223ebc055001d 0x18cc2fa47d988ee 0x1c0a3eec5eb0fb7 0x1aa23efc7070946))) (q (q (w 0xac23f0c6a50946 0x14c04d47e38422 0x9523f2c35f06b2 0x1edc0a547e78486) (w 0x19a23f4c6590d36 0x19823f5c66b09de 0x19a23f6c66709fa 0x3a3f7c66109f2)) (q (w 0x19f400747f18ce2 0x6dc27284ca8cfb 0xe941f647f3862a 0x59c0cc47f587fa) (w 0x6840d285168333 0x13dc278873e8fef 0x121c245854e8ff3 0xc0418385168ff7)))) (q (q (q (w 0x1cfc27d86a88ffb 0x13d427786a68fff 0x13ec38f47ff8ffe 0x77c26648018d3e) (w 0xcf4276480383a6 0xb2c1cb48058912 0x18a430e4807858e 0x18a631c86188c3b)) (q (w 0x1862404c3a107d5 0x122427546198f36 0x202e315857e8f37 0x169e0b880010b4e) (w 0x3f230dc6330c35 0xc2401d480d814a 0x16042bf8000901f 0x160617c82ee8aff))) (q (q (w 0xd7a408c11702ad 0x16041ae48138056 0x7440e4458186c2 0x20561bf82ce8393) (w 0x11ea2c8c5910b89 0xd8223dc16d090a 0xc741b045c58642 0x14402984d0902f)) (q (w 0x206e26d84c89033 0x2076299827b0aed 0x147a40fc4db0ae5 0x111422448218446) (w 0x1eb407283ea888b 0x11260ee81fe87d7 0x208e0e981d903fd 0x982412c1a103fd)))))) (q (q (q (q (q (w 0x84c05848278446 0x20ae25285109053 0x177a416c4d30a21 0xe0c23445df8c56) (w 0x25404c87f0905f 0x20ce04a87729063 0xd7a41ac2830aed 0xb641f7483785b6)) (q (w 0x157c1d684309073 0x20f617183609077 0xfc2220c441059d 0xb3a41fc029005a) (w 0x2641ae4841879a 0x211616c83589087 0xffe1fc83ff059d 0xfc2423c2a90405))) (q (q (w 0xbec167484985ca 0x10fe21f84409097 0x154a220c5330a99 0x704101484d8352) (w 0xdf43d7484f8552 0x214604c83608f5f 0xaca429c565098d 0x21560bd817d0436)) (q (w 0x164e2c9862f0add 0xb0c000880b0b95 0x87c11085a68b97 0x8861e3846a843f) (w 0xb3a0b9c173001d 0x1ec0ab438d871a 0x11bc19d846a8b4f 0x215e22887ae9017)))) (q (q (q (w 0x1eba42cc46f08d6 0x31c0ac485b881a 0x15ca42fc15710bb 0x121423c4861879e) (w 0x218e17d82ea88f3 0x95a432c37508cd 0xf4c29548678456 0x21ae1d3842d10d3)) (q (w 0xfb2436c31d06b1 0x18fa437c3f105f6 0x15d2438c69300e2 0x7fa133c57d04ce) (w 0x1d7c23148738416 0x10c419a842c90eb 0x1584115853090ef 0x21ee24a847a90f3))) (q (q (w 0x11b243ec6330b39 0xbe424f487f8712 0x11dc29548818606 0x1ee40a548838af6) (w 0xd042754885849e 0x106c2c985f289d7 0x221e10a85128b27 0x119a444c4a30a2d)) (q (w 0x51a445c3dd0f82 0x21f42fa488d821e 0x43c20f888d10fb 0x104420682ce911f) (w 0xe361c3838c8823 0x145c28881dd09d5 0x224e3af84669123 0x1cc1b488958292))))) (q (q (q (q (w 0x22662aa8572912f 0x107a44dc2e307e1 0x2094101489d8872 0x15c027835c913f) (w 0x16242e385e49143 0x131a451c0010622 0xbf42a948a589c2 0x22a61e28550914f)) (q (w 0x93a3d9c7b30bdd 0x224c0a347b98f72 0x37c3db81469127 0x22ae10982b28f6f) (w 0xaba0ccc1a10331 0x14f429548ad8522 0x10e414486ac915f 0x22c614082ae8513))) (q (q (w 0x3f22eac5d50585 0x11dc45748b3805e 0x22de3c8857c916b 0x153245cc2970af9) (w 0x103c2a848bb8a12 0xa5c13a48bd8a7a 0x17be30385ee917f 0x7120e1c1c3045d)) (q (w 0x1a52117c2310012 0x17242dd42838506 0xfa401583ec8b77 0x230e1b183589183) (w 0xd62462c2990af9 0x1542463c35d004e 0x8c1b048c98a7a 0x15f2465c84905ca)))) (q (q (q (w 0x9bc0e248cd853a 0x233e2dd825084df 0xbb646082ed07d1 0x30e06680c3027d) (w 0x23461ac88c705dd 0x234e232875f0291 0x1d4246ac29904ad 0x1a8c45e82cf09ba)) (q (w 0x236613d82ae91af 0x236e02881c30389 0x11a246ec4010aa1 0xd0423648df8802) (w 0x1542470c2cf067a 0x15413748e38826 0x6340e1822e84df 0x12ac24b8499005a))) (q (q (w 0x14c426882470306 0x139446b84770a56 0x19c445e82cf066e 0x219a117c55d0d46) (w 0xf242a8429f853e 0x18f40ae865890cf 0x239e06f814691cb 0xb3c1a0833d08d1)) (q (w 0x1542474c3a30802 0x23b62b588eb8a66 0xaca477c5fd0c49 0x11042b548f18432) (w 0x23ce2ae88c48883 0x138429d88a9059d 0x23d625585529153 0x60c47bc53f0aa1))))))) (q (q (q (q (q (q (w 0x1394351867111ea 0x13940c148f9859e 0x23ee1e4853f059e 0x23f6255818d0931) (w 0x23fe29f82250a59 0x117c1ba80b70c79 0x15ac31886330c02 0x1f5c21746318872)) (q (w 0x684318869d0766 0x1264268818f0346 0xcdc1a0833d0686 0x23ec16786ad0956) (w 0x19c429983c90a76 0x8bc269855d0d46 0x1a620c7c8d708ee 0xcdc19e87a909e6))) (q (q (w 0x34435182cf076a 0x11dc2ae818f0a5a 0x176a318c22f11ae 0x5c16b853711de) (w 0xf6c1b383710482 0x17ac22f856b07b2 0x18e431985ff0c5e 0x106c2c985f30bea)) (q (w 0x1a6c0eb84d1061e 0xb2c1de83a309da 0x1a5c20b84390c62 0x157428c86a30d42) (w 0x1234117839909a6 0x15a435488d708ee 0x1344137842e8bb7 0xb3c19b834109ca)))) (q (q (q (w 0x1a7423b855d074e 0x15740c785db0a5a 0x1ab435488d708ee 0x19c4351822f1152) (w 0x8bc1e488e0831f 0xf14110426f8d46 0x9bc29680d1076a 0x235c2ae8477082e)) (q (w 0x8bc0c7869f11d2 0x9b40e2418f8d46 0x1394268842f00aa 0xe9c16783370682) (w 0x19c42be818f0d3a 0x11dc117855d0d46 0x173c161418f91ae 0x1a8c47c88d68443))) (q (q (w 0x77c0f0814084df 0xb2c1e583c709da 0x22a40c783f304de 0xbaa0c7c6a3045e) (w 0x125c137c499005a 0x176e17384a08b9f 0xd7a2f9c4a30a99 0xf242f945f5804a)) (q (w 0x63c26e82cf078a 0x63e46b822f0d46 0x2262117c10f0f21 0x39400746318a76) (w 0x57445b46338ce2 0x9923ebc63d0c73 0x1e42454c695021e 0x238631e88d782ba))))) (q (q (q (q (w 0x11aa474c31511a1 0x104c23748ef8866 0x23ee209846a91f3 0x12ca480c55d0af9) (w 0x24162a98903834a 0x15ac483c5330a9d 0x242e087841e9213 0xf74486c7c108bd)) (q (w 0x174e2e982c2921f 0x60c46d853f0a5d 0x144428a84af03a2 0xde4266835d118e) (w 0x1a9246dc55d062a 0x236c34c891189fa 0x1a8c0c782cf0ea2 0x86431e46718ce2))) (q (q (w 0xa0e087828291b7 0x17e246dc15d11b5 0x22f433849138c0e 0x22f606f824e8ce3) (w 0x8740d6826b1151 0x16419248a98f22 0x226248ac4c9098e 0x1a4a227c541089e)) (q (w 0xc3c263491781be 0x246e13d82ac9233 0x173a139c28104e5 0xccc46f84690a96) (w 0x22bc1678335062a 0x11dc263852b0d46 0x24760c7855d0ce2 0x181c2fc822f1139)))) (q (q (q (w 0x9ac45486950b86 0x17e617183e8845f 0x181e338855d1169 0x14ec356822f0af9) (w 0xc6434e85310a56 0x247434f8607059e 0x11dc263830f0d46 0x63c2ae86710fb2)) (q (w 0x181e2518510845f 0x19c60aa804f02b1 0x11e20adc15b0cb1 0x5ac11a447982da) (w 0x65e0b38196846b 0x11f22a4c48b0a91 0x5ac119447d82da 0x7160b481c48467))) (q (q (w 0x66a0e3c169038d 0x5ac11b419b82ce 0x8c60b58230846f 0x12ca274c48909d1) (w 0x122427644b3890e 0x20c6047883089db 0x1f620e4c1690391 0x5840d847d98aba)) (q (w 0xc4615c83108363 0x14da29cc4830a71 0x120426c45378906 0xe7e15d839e89b3) (w 0xb5a0afc15f0311 0x59423a4189856e 0xb5e07287f482cb 0x21aa23ac08d109d)))))) (q (q (q (q (q (w 0xae445147f58abe 0x16262c48000909f 0x22c1c5830001 0x161c00045858b0a) (w 0x161e2d481708003 0xb0a0b8c5ab02e1 0x174416145a98b9a 0x140e30985028587)) (q (w 0x16622cbc6170b2d 0x18ac2eb45998b92 0x1726316860a8b57 0x160a2e6c62d0bc1) (w 0x18b42d445838c5a 0x1746313860c8b53 0x161a2c2c6270b09 0x189c11045878c4e))) (q (q (w 0x630a80008443 0xb0a0b8c61502e1 0x17f42e942c38c2a 0x16ce2e385b28ba7) (w 0x16222dfc5c70b7d 0x59c00745898b8e 0x5de0bb800e82cf 0x3a0b6c16d001d)) (q (w 0x5ac007416982d2 0x5d60ba800e82d7 0x3a2e3c679001d 0x1a1400745d78cae) (w 0x17f6347800e8bc3 0x3a305c68d001d 0x18ec007460d8d12 0x1e0038182801f)))) (q (q (q (w 0x60a005c00b0305 0xaf40b2400d801a 0x121423e416588fe 0x11f62b187628307) (w 0x11a2309c15d112d 0x1443f84615866a 0xb441ac461786ba 0x18ae10881c48c4f)) (q (w 0x5aa316c1950461 0x145231dc00b000e 0xf1c43446578682 0x14b41e485308cf3) (w 0x1a263ee84208d0b 0x1e6a346c1490cb1 0x1a3e288851703ba 0x1d8e2bb81df09d1))) (q (q (w 0x17ca206c40d08d5 0x11c09c48698a7a 0x225e08a815710d7 0xed2451c2e70fe1) (w 0x128c44848a98196 0x22d606883b49123 0x1fc243fc45310fd 0x2c48ec00d000e)) (q (w 0x24861cc852e923f 0x245e3c88299122d 0x21a2491c31306b9 0x18642b549258816) (w 0x1f741ed46198a36 0x24a622882ce924f 0xf5409d492b8d46 0xa0e08482830aee))))) (q (q (q (q (w 0x24b61b082d107bd 0x1962497c83102ad 0x75c2764931828e 0x131c49ac4d11267) (w 0x24e60128166926f 0x184249dc5330a35 0x73c49ec4d90ba6 0x250602987f0927f)) (q (w 0x1fc2040c08102b1 0x10a421680c700ae 0xe844a1c3ed1182 0x228446387f0928b) (w 0xcbc4274427884e 0x854145891c928f 0x1a8c15982af0422 0xa4409d491d8af6))) (q (q (w 0xabc0ec821a9293 0x4843f8494b8566 0x23ac28d494d8246 0x254628782b2929f) (w 0x11aa4a9c4a30aa5 0x1a8c167840b1256 0x25561ce869a9257 0x15ca4abc5430aa1)) (q (w 0x24da3b1c5430ec6 0xe641f64937863a 0x256e01383f092b3 0x15e248fc6a3123d) (w 0x115c44c495d8522 0xa242bc495f89ce 0xd2422f42898866 0x1f6c2f6860107b2)))) (q (q (q (w 0x1f041ec43498bee 0x106c1a3834f08be 0x88c34943498692 0xd223e0c2a70d2a) (w 0x115c1674961873a 0xa4422ac57908aa 0x6ac08244578d46 0x21861e6886092c7)) (q (w 0xfbc1f480cb0771 0xb7c252849692cb 0xa4077819692cf 0x25a616f849681df) (w 0x144a4b3c47712cd 0x145a4b5c5150606 0x11dc263496d8432 0x15041d1852a92df))) (q (q (w 0xe9c11745418aaa 0x1fc24b8c6a3059e 0xc6426349738232 0x46c3f8497589ba) (w 0x25de214842f075e 0x18ca4bcc28b0015 0xeb44a1463381da 0x46c41d49438abe)) (q (w 0xb14276497b8646 0x25bc268818f03ae 0xbf424c497d88ee 0xcd448a497f8942) (w 0xfba4c0c47712de 0x90c119498385d2 0x261613c82750467 0x1dfa4c3c5b7028d)))))))) (q (q (q (q (q (q (q (w 0xeda4c4c301060e 0x11b24c5c42f019e 0x125c352498d871a 0xc9400483b4931f) (w 0xabc09981069323 0x26341fc846a9327 0xb1c17c8964932b 0xb14252868e932f)) (q (w 0xda44b6863c9333 0x26762b188b69337 0x267e2258447059d 0x131c26883411265) (w 0x161c2d881b09267 0x16c64ce869c8b0f 0x1fdc199879b0a25 0x65c21781790342))) (q (q (w 0x1264153802d129a 0x2536251857d092e 0x16c44cec4f90d4d 0x268601681968b63) (w 0x125a3e0c2a30f81 0x119a4d0c4991342 0xbec47a49a387e6 0x12a415384971342)) (q (w 0xa8e151857c854f 0x266a48cc4db1231 0x218c2a9499b86c6 0x126401687f1075e) (w 0x1e044a949a5892e 0xc8c4d284bf0a22 0x158c351842d085e 0xc6416749a58946)))) (q (q (q (w 0xbec1f083fb0852 0x1264016855310c6 0x144a431c563092e 0x14424d3c4bf0432) (w 0xeda4d4c4dd0716 0x10a406783c50eb6 0x184c31e89a9134e 0x424431895307e6)) (q (w 0x1a9435484a3134a 0xd1435184fd09e6 0x131a3adc5630d3e 0x158c4ba486389ba) (w 0x154c25682ce92eb 0x1a743ad85b0934b 0x1d6e02a81c48b63 0x269e26384d109ca))) (q (q (w 0x25a24d5c4a9092d 0x158c2be49698952 0x10ec1fa845e935b 0x125c17d85ce935f) (w 0x26ce20782ce9363 0x26de26e89b5882a 0x91c2a449b98a22 0x37c349854f04ae)) (q (w 0x128c4cd49bb81b2 0x10cc26989089337 0xf3419d874c937b 0x1d344de85108e9b) (w 0xfcc22f86010f86 0x1a8c251899b12a6 0x1d6a4cdc4330d5a 0x12b42a9475b84da))))) (q (q (q (q (w 0x266e4cd8910937b 0x154a4dfc4dd0a21 0x1a8c4cf89c18952 0x271646286929387) (w 0x1aa24e3c4090d35 0x16c434f899b09e6 0x262e4c584289337 0x15e24e4c9c1059d)) (q (w 0xb3a4e5c4e31006 0x221c48f49cd89c2 0x15e4289854503b2 0x221e26d881f0946) (w 0x15f44e5875b09a1 0x11342d8475b885e 0x10b22d8c69d1336 0xa4415a499b8232))) (q (q (w 0x273e14a891e9397 0x26724e8c5450a9d 0xc0c2a945b18b62 0x110c23585b093a7) (w 0x16c420985b10d3a 0x1a944a986a88b63 0x15424eac4fd09e6 0x9242a449d78a8e)) (q (w 0x27324edc2af13b3 0x14cc2398573054e 0x1a8c3e0851d0a3e 0xa542bc42a78aae) (w 0x24ea14ac55709c6 0x23ac28e457382ca 0x24ee25785528f83 0x24aa4e6c545123d)))) (q (q (q (w 0x1f82495c2c70596 0x15223f0c4fd09e6 0xa224eec4b302f6 0xa4c4e742898ab6) (w 0x56e087815a8ab7 0xfcc3558961138d 0x16c62d8843913aa 0x3de06c80f71261)) (q (w 0x221a14ac4330529 0x13cc354877f0e9a 0x155c3f089d50d46 0x26c22d8c5b10d5a) (w 0x60c3f089d5068a 0x16c64ea84090b62 0x10cc3bfc4db12b9 0x24442d8869e910f))) (q (q (w 0x24c61c689be8b63 0x16c64ea84130b61 0xbec4d883e1045d 0x14524aec75908ee) (w 0x118c22f88db06c6 0x273e47a89a0938f 0x1a8c0c784450c61 0x277e180899893ab)) (q (w 0x2786219855b0aed 0x156a4f1c29904b1 0xcec16749e58956 0x27a62af842893cf) (w 0x24424f5c29904a9 0x26742d8834512ba 0xd8c41645b18fc2 0x17fc317845f0ad6)))))) (q (q (q (q (q (w 0x16c42a9482d8872 0x22d429645b18fc2 0x11dc4b448b58a56 0x11c618184709223) (w 0x712313c30f0c4d 0x132c0e8895d80a2 0x1d4426e851510a6 0xc543d4835d08f6)) (q (w 0x2676044815692d3 0x27b6084810f0cb2 0x15ac2ec85350b51 0x13c4283836d0312) (w 0x271c35445a985e6 0x130404486590b52 0xb4400b835906be 0x18bc1ec83db08be))) (q (q (w 0x1f6c3d085ed0c02 0x1a844f6841d0bee 0x15ec1ce86990d2e 0x106a2d4c5650d2a) (w 0x17a43d083d90c4e 0xb3c18b88d08c4f 0x1aa420784a3123a 0x1a8c2d4863d06ea)) (q (w 0x189c2ff845f060e 0xfcc34c869b073a 0x14414b81c48b53 0x124426384d109ca) (w 0xc54468835906ba 0x16a42be840f059e 0x16a634c83070d46 0x10c42783291365)))) (q (q (q (w 0x106c20e80170176 0x17a43d083d907b6 0xd8c4e3c45f0bfe 0x102434d839d0b52) (w 0xfcc2d8866f0d46 0x16a625a83070d56 0x24dc49982cb1315 0xd64251849113db)) (q (w 0x27be2b1831d11a2 0x1d3423e83c51315 0x158c20489ef13e3 0x1a8c2d4869d063a) (w 0xc1c35685b10d32 0x1ffc25186a48b53 0x262a4f9c6a709ee 0x16a44f949f58896))) (q (q (w 0x137416745a98d3e 0xdd44dc86a893ef 0x141c48449b98d46 0x103c16789a90d52) (w 0x117c4dc863d082a 0x1a8c31385ff0c5e 0x24261ce869907e6 0x24241b18301138d)) (q (w 0x1a8c204869b073a 0x1aac1f985b10cde 0x27d41674909896a 0x1a8c1ac82fb081e) (w 0x27c44d4c5b10d32 0x1a7418e85630812 0x16c434c86a31212 0x26e617184969213))))) (q (q (q (q (w 0x271e20789db0a9d 0xf642f489071059 0x26ca416c6ad073a 0xcdc4d4490786f2) (w 0x271c288868f0af6 0xfcc168882d0d3a 0x1a644dc869b0d56 0x1a940c184970b62)) (q (w 0x24243ff86a709ee 0x1a944ef89070d5a 0x242435384f70ffe 0x16c434c86a30b52) (w 0x23422d4c6ad0d3e 0x11f2416c35905f6 0x99c4ae4909878a 0x15d4266835d1006))) (q (q (w 0x103c16784e1062a 0x1d42401c5570d46 0x1d3440f857713ca 0x152c4f985571006) (w 0x115a401c6a3060e 0x103c4d4c2cf09c2 0x276e3518557082a 0x1ffc28884e71369)) (q (w 0x139e40186a313b6 0xf3c246881f0ea1 0xca415f82cf0312 0x276e25a8557109e) (w 0x1a9c0c184f7131d 0x2ec2c485dd13b6 0x107416880170086 0x1e841ec83db0836)))) (q (q (q (w 0x1d3422f85ff0bd2 0x200c27383630602 0x1a8c204869b073a 0x16c434c866f0d2e) (w 0x16a41f986ab0d3e 0x1ac418868c89cf 0x200e189898a8d1b 0x10542078445059e)) (q (w 0x13dc352498f8ab2 0x1a74204898e93b7 0x16c434c86a309ce 0xc5416744e78b52) (w 0x6222d4c415081e 0x162442785dd057e 0x5c02180bb8176 0xf6c1ec841b083a))) (q (q (w 0xb8c4338964857f 0x92448f45dd8bf2 0xacc2a881a903b2 0x712427c57b055e) (w 0xa5c028898f83ae 0x1ea423d84d1098e 0xb5c3f849e586ba 0xfbc16c82e5059e)) (q (w 0x25a44f283210c66 0x1a8c427857d13e6 0x552427c5b10d32 0x247a4b4c0f10226) (w 0xb3c4f2c21113ae 0x18cc1f749f18a2a 0xb943b283ee93eb 0x213e42785528ecb))))))) (q (q (q (q (q (q (w 0x13844fcc957059d 0x1ea416c847b098e 0x1a924fdc55706b2 0x60c4f984f71372) (w 0x1fc1b049fd8d4e 0xb8c4ab896493ff 0xb3c1a988a49403 0x22962ab899712ca)) (q (w 0x12ac1f780ef0941 0x1fc2077c2e31372 0x18ca501c08500fe 0x201c50183610642) (w 0xfbc1e483a50be6 0x105c2fc82e312ca 0x8c41887528c67 0x106c18783610996))) (q (q (w 0xfa41f78399074a 0x1fc402a8156874b 0x364446865901e2 0x1074084815a940b) (w 0x1a5450283ed0732 0x131c42984cb0af6 0xe94172835306aa 0x18242ff85a50f42)) (q (w 0xd8c2d8869908ca 0x5743c882b282b7 0x18f4287850902b6 0x154c2d88699070a) (w 0x11ec3a88379059e 0x213c4cb86a30c66 0x105c34f85b10d32 0x16c434c89fd09ce)))) (q (q (q (w 0x1f242ef831082b7 0x19643c8815486ab 0xb441ef80d9028a 0x1ab20a2c10906b2) (w 0x8ec29c43a591da 0x23b211dc51b0a3e 0x10c29cc355065e 0x106c20e83f707ea)) (q (w 0x18043d086270f86 0x1a6434b86a10bfe 0x29408245df873a 0x36448b894b0566) (w 0xd641ae82d107be 0x1aa426a88ec8c67 0x1354220484f8946 0x17242e9884f0a06))) (q (q (w 0x18bc4a781650c1e 0x1a842fb87a10c3a 0xfdc4d7848d0d2e 0x213c2a9444188be) (w 0x5141aa85eb0f86 0x106c20e830f0086 0x119422f83f70882 0x1a6434b86a1135e)) (q (w 0x18620a2c5df073a 0x141c1b882210a6a 0x17342e8850302ca 0xcac02183110bc6) (w 0x1a5c350841b083a 0x135628388ec8443 0x140c2f985c90ae5 0x1354281c48d0d52))))) (q (q (q (q (w 0x17dc3d0861d0c5e 0xe742d881450442 0x27e20a2c48d096a 0xd641aa82db0652) (w 0xfd4110c30f0086 0x189c20d841d07ee 0x1a5c35086a30f42 0x107226ac4b50d32)) (q (w 0x1a84351841b0442 0x88625a86990d2e 0x18cc254831513f1 0x17dc2f688f50aa6) (w 0x117c1fb83f50442 0x17fc4a986990d46 0x26a226ac39d09aa 0xc3c1de835905b6))) (q (q (w 0x1a64351841b0442 0x59411d42218aae 0xb0c2e986230c1e 0xfd448b83da8477) (w 0x17dc2f6861d0476 0x13541b683710442 0x155c2be89530d52 0x1a5c35081450d5a)) (q (w 0x123425a839d0b62 0xf6c00b80ba828b 0x14e200bc04307b2 0x10c00b83f707ea) (w 0x1e843e1841b083a 0x1a842ff86010bd2 0xe7434f866f0d2e 0x24b205dc6ad091a)))) (q (q (q (w 0x40408380d9014e 0x14141cb855107aa 0x18bc2f486290a06 0xca419782cf074a) (w 0x1074187804306aa 0x117c22083f70836 0x1ab44e980bb135e 0x1a7c34b86a10d46)) (q (w 0xd8c355839d0d32 0xca44ab89c88177 0xfdc1fa823b0443 0x18a420d841d002e) (w 0x1a8435185e90f42 0x12d41ce866f0d2e 0xd5200bc569091a 0x106c20e80430442))) (q (q (w 0x12d434b86a10d46 0x154c18189f88443 0x17dc30e823b0652 0x117c1fb83f50442) (w 0x2ec2b480170bfe 0x1a8c246814506c6 0x1aac1ce86970d42 0x139c2d8815b0d36)) (q (w 0x279200bc4b50d3e 0x134c2888515095e 0x1e8431788eb0ad6 0xc3c18a841b059e) (w 0x1a8c35689bd11a2 0x1aac1ce85b10d32 0x99a05dc69b0ea2 0xc8448f81c50a8a)))))) (q (q (q (q (q (w 0x1324263851503a2 0x2ec2ab84db1276 0x1d4423d85b10d32 0x214c12f86948177) (w 0x14cc19788bb0ade 0xb5428d851f06aa 0x12d434b86a1091e 0xdfc1bc82cf077a)) (q (w 0x10c18786a30d32 0xf641fb8538828b 0x106c20e8043028a 0x17a43d086290f86) (w 0x1a5c35085ff0c02 0xb3c1de84b5073a 0x1a8c34c837f06f2 0x154c3c889508087))) (q (q (w 0x155c48c414582ba 0x10c3d086ad0836 0x18f40a284650bfe 0x1d4405d8363070a) (w 0xe7400b86a508f6 0x1a640ad869b0d56 0x5e34f84e70b62 0x5c021c9f30aa5)) (q (w 0x1d84232401789ce 0x54431e865902ba 0x15f41b1806b1406 0xc742b1835906c2) (w 0x2ee06c85b10d32 0xfbc05d818301dd 0x1a6c2fc82e3075e 0x262a05dc5b10d32)))) (q (q (q (w 0x158c351844512ae 0xf4c1e4847c81df 0x3bc4f78552828b 0x56e18e835905b6) (w 0x1534501849106c1 0xf241d48807126e 0x11f44c589530596 0x56c4e080ef1386)) (q (w 0x16c434c831d0ac6 0x5c34e80bb07ae 0x280a05dc69f09ce 0xd744c584290752) (w 0x8863b182ce82b7 0x111411082cb1005 0x15642a984a90946 0x139c05d804284bf))) (q (q (w 0xebc13684308177 0xd7402887f1038a 0xf4c4a242678eca 0x20144e988bb059e) (w 0x1532136c33d0d46 0xca62b882d58606 0x99c136875b088a 0x131c268857d03ae)) (q (w 0x27f4351831d0ac6 0x1a742d886990d36 0x2344453835884cf 0x51445d426d863a) (w 0xcf44e98805059e 0x1d6c19480ee865f 0x13440eb826d065e 0x1a8c18e8563098e))))) (q (q (q (q (w 0x13dc35340ef88f6 0x99c1eb80ef04db 0x1a7405d86a508f6 0x139c2d88699002e) (w 0x1d944a0835e802f 0x196205dc2e30f52 0xc744f640ef8296 0xca6084868c84cf)) (q (w 0xfba197c99f085d 0x17e417180bb0196 0x1a54087814c8177 0x17c448b82970b4a) (w 0x1ac04483d90cb2 0xdb61ac835d05a2 0x1ac06c815101dd 0xafe1ce82be81df))) (q (q (w 0xe9616382d912c9 0x13441eac05106b9 0xf3448444418642 0x135618a8862888b) (w 0x11f421783af0651 0x33c21344e7863a 0xc7423e842f084f 0xf6434687708a07)) (q (w 0x10bc1cc8109019e 0x226a28dc31d08fa 0x1fc40cb83a101e6 0xc4c18f8025059e) (w 0x2ec3d4835f060e 0x3ce0d282e30d46 0x65a1b6c36d11c1 0xd7c0d280250532)))) (q (q (q (w 0x27d229cc4a1092e 0xd64189831f0f5a 0x4240a445718d46 0x37c0a545738cb2) (w 0x173614885768b93 0xe7431345d1889a 0x178e070892e8bbf 0x8bc25482db0eb1)) (q (w 0xc7434e841b0732 0x1a643a8897d061e 0x1e8400b855d0b62 0xc3c1ae45f78bfe) (w 0x188e16c822e8c33 0x8bc313c3ab059d 0xb9c16d87f10c67 0x18cc501466f8d46))) (q (q (w 0x19bc3ac835f0952 0x11dc4be8441062a 0x18f43a8855d0d46 0x117c1b186a906ea) (w 0x1a6400b869f0bee 0x189429b45f78b62 0x17dc3ff46338ba6 0xb3c18a896e8bef)) (q (w 0x1a8c4888541031e 0x18c22a0c4770aaa 0x27540c788b50cf2 0xf6416887590952) (w 0x220c1cc85410d36 0x15542be853b08ee 0x1a642ff85e90ea2 0xc541b645418b62))))))))) (q (q (q (q (q (q (q (q (w 0x8bc167869d0732 0x1054207869b13aa 0x117c1b185510812 0x1a8c2be854108c6) (w 0x155429d85b10d32 0xfec077876886db 0xb8c35185f91136 0x150619a884081df)) (q (w 0x1a7c2fb836d0ffd 0x14cc45a436d802e 0xc744be45f78ad6 0x10c44bd89728d1b) (w 0x1d861d6831d1196 0x40a3b1c55d0ffd 0xeac3f88029003e 0x12a411782cf0796))) (q (q (w 0xc8433787590942 0x1ffc23b897d062a 0x16c434c86a30ec6 0xf0c319466f87e6) (w 0xc841ae42418482 0x1d8e50187f10787 0x9062b782410ad5 0x1d8a311c62307d1)) (q (w 0x280c1c0835f05ba 0xd741bd897085bb 0x1dc618e8a0305ba 0xdb400b866f0ea1) (w 0xdb41f980170f9a 0xb3c18a875486db 0xb7635182dd1406 0x128c3d483370a21)))) (q (q (q (w 0x23642b6466f86f2 0x18043e1854f0a66 0x15ec251869f08c6 0x213e2ae826c8eab) (w 0x19641ae808f1239 0x1dec28888db066e 0x1d5420782cf06f2 0x1a64351855d13be)) (q (w 0x1a7c00b86ad0b62 0x8ba3aac36d0946 0x135416d82cf078a 0x1dee35184770eb2) (w 0x1e4403585c90d25 0x144419b835d118a 0x169420782cf06f2 0x1a6435184630c12))) (q (q (w 0x1a7c204869b0b62 0x214e1b6857d0946 0x18f4431c38512d9 0x1dec4ef88530c72) (w 0x5c2d886990eaa 0x1d561b684a30d3e 0x1a922f1c5e302a9 0x134c2fb477b909e)) (q (w 0x20b4288831d097e 0x17de163837f095a 0xde4427c31506b1 0xf141ec82cf05a2) (w 0x1f0c2fb822f0732 0x1a8c2ff86010bd2 0x16a441645f78d36 0x1a8c2fb845f06c6))))) (q (q (q (q (w 0x16c434c877b04da 0x20522d4c6a50812 0x1d542d445f786f2 0x1ab41b680170d3e) (w 0x17e429289b88b53 0x185a3aac4a30be6 0xb3c26683790eca 0xe8c2ae86a3031e)) (q (w 0x211230bc6230762 0xc3c30b877b86fe 0x118c2ff87a10836 0xec416e863d0c72) (w 0x188c34e83990746 0x9b434f855d0ec2 0xdb400b87550d4a 0xb762d485b10d32))) (q (q (w 0x27c23b0c2c511d1 0x154c25684af031e 0x63e4a986a30ec2 0x22dc1ed80df1389) (w 0x8bc2ff83990bd2 0x63c1b1837f08be 0x1a6c2d886990aba 0x1a9c4a989da845f)) (q (w 0x16a416e822f102b 0x8be1b680170d3e 0x1fc425683210c2d 0x188c1d887650aa6) (w 0x1a8c31183a30bee 0x1a9c3aa89da85bb 0x16c434c83f305ba 0x16c40c7869885bb)))) (q (q (q (w 0x63e1f982dd102a 0xdfc16ec8c9059d 0x8bc1f9818f06f2 0x16c434c80170d46) (w 0x2184167418f86da 0x153a117c4db1312 0x14ac23c85a98946 0x257c11782cf078a)) (q (w 0x105429d85550d46 0x5c0c7853b0aa2 0x15c0ab401786da 0x37c446418f86c2) (w 0x185e121823086db 0x1a741cc899f0859 0x1a541b683db0212 0xa5c3c8891711ce))) (q (q (w 0x1a8c462857d0d26 0x107c43e814c8c47 0x1e8415f4755821e 0x205623185ff0bd2) (w 0x10e434e85630ffd 0x214e34f8017108b 0x27f2430c4a31371 0x1ab421c869d0ac6)) (q (w 0x16c434c869f002e 0x248c34748838d36 0x222c3f4836300d6 0x103c2a947e987ae) (w 0x125c16887e91376 0x1a6427b89f30d4a 0x60c35381430b62 0x1a742b188530af6)))))) (q (q (q (q (q (w 0x1ab434f80170872 0xfcc02147e99106 0x10e434e85630fd2 0x10e34f80170d5a) (w 0x18241b085a509cd 0xd8c4bb846705ca 0x1a742198503063a 0x1a6434f80170872)) (q (w 0x24da3f4c7ff0b62 0x8c4c1847b134e 0x25dc08e82e506c2 0x1ffc429c31d085e) (w 0x1a7421987e907e6 0x1a7c00b86ad0872 0xd823f4c5b10d32 0x201c3f88a0305ce))) (q (q (w 0x262c23d80cf0236 0x11f418e8267085e 0x1fa43ff82678a06 0x1a7421985b10d32) (w 0x1ab434f80170872 0x17a428d47e98086 0x119c30485ff0b4a 0x10cc28183630d3e)) (q (w 0x146e2d88699002e 0x131c26884df0389 0x51422285f308f6 0x10bc167811d0236) (w 0x140c18e837906fe 0x10e434e84330d46 0x16c434c869f002e 0x1a9c43089da9107)))) (q (q (q (w 0x229e2d886990d36 0x154c4da840f1005 0x10cc1eb86a30946 0x1a7c00b84390d3a) (w 0x60c45385b10d32 0x10c3f486ad1106 0x1ab444186a713b6 0x178a021c0430fd2)) (q (w 0x45c2d886990af6 0x10e434e80430cb2 0x178e34f80170d5a 0xc743ff81831299) (w 0x10cc08b85e3085e 0x19642d886990d3a 0x1ab400b84390086 0xc7413647e98d3e))) (q (q (w 0x1a742198117085e 0x1a6434f80170872 0x1fa435248038b62 0x10c32c85e31006) (w 0xc4c3d640438d5a 0x1a8c4a183ad0852 0x157c2d886990866 0x1ab421c869d0086)) (q (w 0x266a2f1c69f002e 0x127a3f4c55f0766 0xb9c1bf84a50bea 0xc4c1d387f1059e) (w 0x1a8c217842d063e 0x128c24f45f58abe 0x1fc4173835f004a 0x146c3ff85f50236))))) (q (q (q (q (w 0x1fa42af85e30d36 0x1ab421c869d0086 0x1a6400b84330d3e 0x17a431145f58b62) (w 0x119c30485ff0b4a 0x1ffc2fa836306fe 0x178c34d855f0a36 0x1a742d886990086)) (q (w 0x5c34f86ad0872 0x1a9428d826c8beb 0x178c34d855f0bea 0x1ab421c869d0086) (w 0x1ffa2f1c0170d3e 0x16c434c85f58d1a 0x10e434e89530abe 0x188e00b869f0d5a))) (q (q (w 0x140c1bc837f12e1 0x1a943a884f70d4e 0x157c2f183f30c46 0x1ab421c869d0086) (w 0x10cc34f85b10d32 0x155c3ff4043802e 0x188e1e283b88bc7 0x280407783fb0771)) (q (w 0x16c434c85e30afa 0x1a3630485a50086 0x1ea405d83150f59 0x16c434c86a30177) (w 0xdec153809a9007 0xfec3d683990ed2 0x1a8c2be8a0101de 0x17e2077c2e30d56)))) (q (q (q (w 0xa9e17183ef0196 0x1400480ef1005 0x17fc2d286290d1a 0x5c21985e30c12) (w 0x10c2d886990d36 0x119c1b180ba81df 0x1a6434d86a301de 0x2ee3ff869f0b62)) (q (w 0x129c28981a1093d 0x136c2ab85790ab6 0x3bc0c1886081df 0x5c02184330176) (w 0x1a6c2d8869905c6 0x33c063889a8177 0x156e1fd895681df 0x131c26483210389))) (q (q (w 0x155c26d82950512 0x11ec3a8826d0bc7 0x1a7c34e80bb0d4a 0x16c434c80170086) (w 0x1a361f98a008177 0xb3c452831513f5 0x1a3423d855b074a 0xfcc2d886990d46)) (q (w 0x276c1f985dc8ab7 0x1a6c05d855b0d4e 0x2ee02185b10d32 0x127a2adc6a31369) (w 0x12a4186891f0346 0x255c2a882cf0a8a 0xc5435182950ab6 0x1a6400b804306b2))))))) (q (q (q (q (q (q (w 0x2574266430d8b62 0xa2614a85570512 0x255c1e885730271 0xe5c16780a30112) (w 0xd84035828909c2 0xa2634f84330d46 0xa24199855b13f1 0x1a84351823b05e2)) (q (w 0x10dc02185690d2e 0x12d434f8017086a 0x18a424685b10d32 0x119c30485ff0b4a) (w 0xe7434f830d06c6 0xa2634e86ab0176 0x180c23383710475 0xf642f585ed0c36))) (q (q (w 0x1a5c350828905a2 0x5c21a84370ad2 0x1aac05d839d0d3e 0x123402184b50d3a) (w 0x17bc30f423b8d52 0x10cc3bf823a8513 0x8ee0218557002e 0x11ec186c5e30ea1)) (q (w 0x10c2d886990476 0x8ee34e869f002e 0x6840ee89d1123d 0x119c1b185170a22) (w 0xb441ec85ed0c06 0x1ffc25184970932 0xe741b8c69f0086 0x60c34e86ab0176)))) (q (q (q (w 0x8ec35389db0476 0xa544e689e08177 0x128c3ff423b8aae 0x23d411d84358aa6) (w 0xc3434c423b802e 0x5c34f80430b62 0x8ec352847b04da 0x10c34e80bb07e6)) (q (w 0x17fc4d189828177 0x139c3f8859b0046 0xebc2178361009e 0x140c23e831d06c6) (w 0x156400b84330d3e 0x16c434c82e30086 0x42407b81968477 0x3de216889b107e))) (q (q (w 0xc4c3d5832906c1 0x3dc1d083af059e 0x3de17185590d46 0x1eac3f8804f06c1) (w 0xfbc16780290626 0x119c1f98945054e 0xc0c07b859b0bfe 0x128407981a506c6)) (q (w 0xb8c11d81831372 0x5c219869f0d46 0x1a6402180bb0ab2 0xfcc4ab40f38b62) (w 0x10cc18e851b1316 0x15642d88699002e 0x3cc34d80430176 0x8ee16d89aa81ef))))) (q (q (q (q (w 0xb3c25185430a9d 0x10a4189823b0442 0x10cc07b81830732 0x10c2ac86a3002e) (w 0x8862d886990176 0x1a6a11dc1a1032d 0x3dc0c180f306e2 0xfcc12f42218442)) (q (w 0x1a8c07980f70442 0x16c434c80bb0086 0x156418e875a81e7 0x2ec2d886990866) (w 0x5c079847b0086 0x3de19e82ce8177 0x3cc35280bb04d9 0x3ce29d85768177))) (q (q (w 0x1554110c4330522 0x10e00b80430176 0xc4c3d584270851 0x15ec4e385528177) (w 0x5c42286ac84bf 0x128c12f430d8d3e 0xca6171857084bf 0x196212fc25f0619)) (q (w 0x97c4ed430d9022 0x10e434e85630d4e 0x97e356869f002e 0xdc621985030ffd) (w 0x1a7c00b84390d3a 0x266a213c5b10d32 0x1fc421bc2cf0752 0x18f40ad831f0626)))) (q (q (q (w 0xca429c88d705ce 0x140c0c186a30afa 0x10cc28184271332 0x1ab421c869d0086) (w 0x16c434c869f002e 0x1114429415b84be 0xe0416787ff04ce 0x276c353426786f6)) (q (w 0x97c219850302b6 0x5c35684390d3a 0x56e2d886990d3e 0x18f40ad838504cd) (w 0x1a64351825f0c72 0x1a7402184330b62 0x1a7c00b86ad0872 0xd7c18f88a282b7))) (q (q (w 0x157c2fa425f86ba 0x1a7c00b84390d3a 0x1ab42d8869902b6 0x280c41888e484cf) (w 0x99c1c287d68653 0x1fa4194855f04be 0x1ab421c869d02b6 0x1a7c02180170866)) (q (w 0xc32133c5b10d32 0x9b2186c15d11ae 0xca4186863d0ee2 0x56c21987e90086) (w 0x5c35684390d3a 0x1a942d886990d3e 0xe741ed415b84ce 0xb8c4aa842084cf)))))) (q (q (q (q (q (w 0x9b61ae835f061e 0x56c186c57b1159 0xb9c3b187fe884f 0x1a7c021832906be) (w 0x54a194c5b10d32 0x424141865901c2 0xf642f587db04da 0xb6c34d82cf073a)) (q (w 0xd7c18a82d105c6 0x3f20a9c6a306ba 0x4ec0a080c7013e 0x1ffc0a9829101a6) (w 0x10cc2d886990652 0x1a740ad804308ba 0x109c355869f002e 0x54e46b88ac813f))) (q (q (w 0x10c04f826d8c7a 0x4a204fc69f02b6 0xa4409d814100be 0x56a141c14301ae) (w 0xa0c3c84329915a 0x109c21983291172 0x27c1bd8381059e 0x16c434c815b002e)) (q (w 0xd4c26842838d46 0x147c0c284730942 0x17ac2dd861b04a2 0x71448b83db0be2) (w 0x1a6c1ce87ff052a 0x1a4c34a82d70446 0x2419482991172 0x109c355845d0506)))) (q (q (q (w 0x27c1bd8381059e 0x10c0ad80170d3a 0x1a8c2d886990d3e 0x1a7c021815b04da) (w 0xe741ec409f8ea2 0x1554110801684db 0xad204fc09f02b6 0x27c0ad82910432)) (q (w 0x1a7c02181530c7a 0x10dc12f409f82b6 0x54e1af86a305b6 0x16c434c8371002d) (w 0x8860ad809f0ab2 0x5040a281e109d1 0x156414884570ba2 0xe0435182cf01ae))) (q (q (w 0x16c434c822106f6 0x5c219815b013e 0x46406989488443 0x54c4ed425f9406) (w 0x16c434c85030d4e 0x8841c280bb04be 0x27c2ac85b10d32 0x1f5c00b843302b6)) (q (w 0x10c34f809f0ab2 0x1ebc236401782b6 0x1a6400b892b0087 0x4da04fc6a30b62) (w 0x104423740bb8516 0x1a6449581538f5e 0x27c22986a30b62 0xf3c2a74017802e))))) (q (q (q (q (w 0x56e1e982ce813f 0x88616783410a21 0xd0412fc6071059 0xabc1e989d88507) (w 0xf3c2a442958aa2 0x1a2194c54f05af 0x3a40aa43718672 0xa40658166884f)) (q (w 0x23c28086b2886f 0x133222bc6750f32 0x44c33a445d8382 0x13cc27a879689cf) (w 0x146e0df82788a07 0x1aca29cc47709a1 0xf143b4454386be 0x156e42482e507de))) (q (q (w 0x1622273c11509cd 0x24a22b4c10b021a 0x2c33a457188a6 0x150a2b9c6bd001a) (w 0x26d22a1c4f30a06 0x8ea2c4c2c50d7a 0x145a11dc02503e6 0x8ec24f45b1841a)) (q (w 0x1afc27786c30a2e 0x1acc1af86c109ee 0x1b0c25186c109f2 0x1b0427b86bf09de) (w 0x15ce00385728ba3 0x17760ae88f10c7d 0x1ad425189bf0f59 0x1af427e89610d7e)))) (q (q (q (w 0x7b434945e387e6 0x1afc23d84ff0992 0x144428a84a30afa 0x17d62e886bd136e) (w 0x10e42f1884f0d65 0x1af43d684010d72 0x17d42ab86c70d8a 0x13fc3cb45e38ba2)) (q (w 0x128c2ee86bf0cb6 0x13042ff851108c6 0x1acc1ac835f0bbe 0x1b1c2bd843912c2) (w 0x13f435944c18aae 0x24c425186bf0ec2 0x130435c840b0822 0x1b142e883f30d7a))) (q (q (w 0x13062f186b50bea 0x15f428b81f1093d 0x140435f86930946 0x158c43686b309fa) (w 0x7c62e884c10d6e 0x13061e783c50a55 0x14ac0fa84bf0a29 0xf3c1e2855d1202)) (q (w 0xd641af8315059e 0x17440f885890d7a 0x13fc34984fd0d66 0x1d7c3bb41f58d7e) (w 0x177e28086928bbb 0x14543ec86b303d6 0x130416784dd09aa 0x15740fa84770942)))))))) (q (q (q (q (q (q (q (w 0x17442c486bd03e2 0x130442782ce83e3 0x15f20fac55d08ee 0x13d434985e38536) (w 0x180e0f885f58d86 0x1ae40ae84391029 0x18fc1fd840b0d6a 0xc54045865b059e)) (q (w 0xd7c2a186c70d6e 0x180c2ab856306b2 0x1a4c35981f50d8a 0x13c427a84f30d7e) (w 0x1ac435e81f10d86 0x12d42c483f30ce6 0x20c10041f18ba2 0x184c154865a8107))) (q (q (w 0x158c21781090afa 0x7d6280869307e6 0x140434982a902a9 0x1ad41f1841d0212) (w 0x1ae421c83990692 0x43c309434987e6 0x19d40e0805a8a87 0x3d407884e708ae)) (q (w 0xd244b086b507e2 0x10e422f85ff0f42 0x2404362833f06c6 0x1adc2a1865b0552) (w 0x1abc35e874d03ea 0x1ae419e83330f9e 0x1b0c1c5863f070e 0x1a4c1f981f109e6)))) (q (q (q (w 0x155c2be43498a02 0xaa41a486c70ba3 0x7d435b85430cb6 0x18fc35e874d07e6) (w 0x1b0c1c386b90716 0xccc3e786af09e6 0x140434981f1067a 0x13f42d486be83eb)) (q (w 0xb3c1e784f30d86 0x7d635e858903ea 0x15f21a4c1bf04e9 0x214410681ff098a) (w 0x150e0fa86b30132 0x3c433a84570b89 0xafc35a83f101ea 0x117c2ff85e90f42))) (q (q (w 0x15f42ab86c70872 0x1a4c27f89010d8a 0xfcc33986b10a86 0xe0c35c84b506c6) (w 0xb3c22286b7078a 0x1af42c481f106f2 0xafe14e81f50d66 0xe5c2be84c510e5)) (q (w 0xd840f8858908b6 0xb2c27a86930552 0xafc36185030ed2 0xfc60fa86b30d7a) (w 0x42406c89270841 0x1ad40ab8159073a 0x1b141f886b907fe 0x111418789010d6e))))) (q (q (q (q (w 0x1da41b082a90596 0x1b0c27a85030d26 0x1acc1f986bd057e 0x216c0f842bf83ea) (w 0xfc60fa86b30d7a 0x1da222bc4770981 0x1694357877700d6 0x219434986090f9e)) (q (w 0x1b0c31f84f502ba 0x1d9c1bc833d06f6 0x16241f986bd059e 0x196c0fa86b303e2) (w 0xfc435c840f057e 0x25c27a8692857f 0x33c1bc86750d86 0x10bc3b482cf009e))) (q (q (w 0x158c222831d08fa 0x1af40f8874d0b12 0x1ada0fac1f50d66 0x16a20fac1f5057e) (w 0x1acc1bc82cf079e 0x13dc35f858909f2 0x7d436084ef0d86 0xd820f8c6bd03e2)) (q (w 0x46c21541f58122 0xfc61e283b4857f 0x116e0f884950ef1 0x15ec2ab84491009) (w 0x70422d84d10996 0x13c427786bf0d82 0x7fa224c0910d86 0x185c2bb445b841a)))) (q (q (q (w 0x1af42c4890688fb 0x227c0cd8202898b 0xd7426284488a07 0x11f434744498122) (w 0x125429782030542 0x1a2223ec4910306 0x43c13684c5873a 0x130432d86af0d8a)) (q (w 0xb441f982a90542 0x7c423e845b03e2 0xf3402c830f0012 0x162416783c5079e) (w 0x1afc27786c30d7a 0x116a23ec6c109ee 0xb8c35a847d0af6 0x13bc27b86c30d7e))) (q (q (w 0xc8402c86b70d82 0x11241a9831f062e 0x1b02224c1f10122 0xf4409c445b8786) (w 0x133426e82cf079a 0x1b0419085890d7a 0x1b0c22d8047009e 0x112434984fb09ea)) (q (w 0x10cc23686b887a3 0x1f6c3bb841d02ba 0xe742f885eb0b4a 0x1b1435b810f04da) (w 0x15942ae85630d5e 0x1fc32d863f07a2 0xfcc22d806b011e 0x1ad427d86c105a2)))))) (q (q (q (q (q (w 0x1a4c27f86bf05c6 0xc841ea81f10892 0x112434984fb0d82 0x574466865a87a3) (w 0x9b42f485ff08ce 0xb441f984570d8a 0x9b222dc6bf03e2 0x1b1c3628439121a)) (q (w 0x1adc22d85570aba 0x1ae431f82cf088a 0xd8c1c1838506f2 0x1b0c17186b507a2) (w 0x13fc27a86c10d7e 0x1af4224869309f6 0x7c4168858907e6 0x112621c845e87a3))) (q (q (w 0xd8c224885b0d71 0x116e2ff83f30d7a 0x18fa23ec3cd08d9 0xd5432d8373133a) (w 0x42408781110656 0x10e4224841d0836 0xef422d847d0d72 0xe741a286bb0d62)) (q (w 0x17ac3ed85e90bfe 0x7c416883f304da 0x43c3e5865a8223 0xe7421c841d0212) (w 0x1ad413685eb0fb6 0xef60f882d107e6 0xef435c84530085 0x1ad433a8111059e)))) (q (q (q (w 0x1af435f82e305ce 0x12d41e881f10b12 0x1abc2ab86c70af6 0x1adc2ae86c50aca) (w 0x1eb435a40438ac6 0x162435e82cf0222 0x1594357857b096a 0x158c35b855d0d8a)) (q (w 0x1452088c5570d8e 0x13741ae84cb03de 0x1a4c088831506f2 0x13c427f847b0d86) (w 0x10e2ae8043091a 0xde426e820d0a29 0x13c427f86c30d26 0x124428841118d7e))) (q (q (w 0x17d426a837909ba 0x26cc02181f10222 0x80a021c6bd0b12 0x10a2088c2010392) (w 0x1b0a0e4c42f019e 0x10c36084ef120e 0x16c20f8c6bd0b12 0x1b0c35f81f10946)) (q (w 0x13ec27784f70d26 0x1042021c0430d82 0x144a0f8c40b1262 0x140434984dd041a) (w 0x1b0c27e86bf0946 0x1acc27c86c109e6 0x10e35e89b50086 0xbba1dec557103d))))) (q (q (q (q (w 0xf1445443d18056 0x112619983268817 0xaba22dc6bd0ae5 0xa2c22d447d8516) (w 0x11dc49a452f851e 0xc1c167454392de 0x11dc22b89b10ae7 0x162629f852c8aef)) (q (w 0x33413845b1844e 0x228433a45c584ea 0xb6c16745f5818e 0x184e1e985508c07) (w 0x18e6172808506bd 0x18f616c840707d1 0x1542339c3fb07d9 0xd62344c55313ba))) (q (q (w 0xcf4220468d86fe 0x1a5608d842e8d1f 0x1a661f4843707dd 0xfba34ec3330725) (w 0x3240b546238c46 0x10bc1e389e682d7 0x124c2a9469f8862 0x1a8e12382308d43)) (q (w 0xd7a352c5310a56 0x15408844498892 0xd7c3c083ee8d4f 0x1ab61d685308d53) (w 0xeb429582470a61 0x1ad411885308d6b 0x59c10146b5875a 0x23c0c746bb82d2)))) (q (q (q (w 0x12840d28196831f 0x4540ab475b892e 0x1d8e07a81588ebf 0x131a3b3c5671309) (w 0x127a3b8c4d1131e 0x21dc420449f860e 0x1dde1f6886f085a 0x1a7a3bcc2e30941)) (q (w 0x1dfe1b0835d05f2 0x1d6a3c0c29d02ad 0x157c35a479785c6 0x1e662aa857c8d6b) (w 0x15f23d5c2230a39 0xcec1cb47cb8aca 0x121c4dc87268f9f 0x1aa444d47d7890a))) (q (q (w 0x1da2354c2e3107a 0x12823f8c3c507c2 0x1862401c025004e 0x128c24c461986c6) (w 0x27e04f89ce902b 0x56224fc2db093d 0x1ff44fb481f8052 0x11ac42d846c905b)) (q (w 0x20fe17e82ee9063 0x1e02422c2fb05dd 0x21260478781822a 0x153a429c4ad0a21) (w 0x8c40c085738ae6 0x133c134823090b7 0x22642ba83350486 0x14ac068857309c2))))))) (q (q (q (q (q (w 0x1fec260853b0a5a 0x216a134c53b0aa2 0x14b429580d1052e 0xcdc26844cf8982) (w 0xf8417545738992 0xc0e084410eb6 0x216c14d81c490b7 0xb1419e84dd0966)) (q (w 0x9ac118817d02f6 0x12ca42dc0d10ae6 0x7b40fb85150942 0xccc45a81c507c2) (w 0x216c26383190636 0x8c40bd817d0a9e 0x133c162857304d6 0x1304296852b01a2))) (q (q (w 0xc6e06f83da83db 0x13220f6c1ed1201 0x37c44244b389be 0x7b60f68550899f) (w 0x10bc27682cb1169 0x16402a8933098e 0xb5618082d490b7 0x1952430c56103d9)) (q (w 0x1c2fe486f8416 0x1a439c7330016 0x19da441c209040e 0x2216367800b000e) (w 0x2266073809302b1 0x1c0b4816703f9 0x13c49c48a38016 0x2212452c1ff03fa)))) (q (q (q (w 0x17144524885801a 0x228e00688a28b8b 0x6cc13ac5c504e9 0x175a0d9c6651146) (w 0x3433280070016 0xcf43cd45c58cca 0xbaa3cdc5130a2e 0x11dc25048a392fe)) (q (w 0x229e23b8498914b 0x3fa353c6a7108d 0xdd437c48a98066 0xe3428b48b786d2) (w 0x231626d85129177 0x3f2465c4730941 0x14cc49048cd834e 0xe241c782ce91af))) (q (q (w 0x8c01482008713 0x236e0eb85c4871f 0x1334265855d08f5 0xa842b281b291c3) (w 0x77c0ee817902fa 0x12ce0db84b28367 0x153c2a883071205 0xf3c163890491cb)) (q (w 0x1a52474c8e50a92 0xb2c1c946958646 0x125c17c87f691d7 0x144a24bc4b10932) (w 0xe4416744b18946 0x15443d683f08fef 0x12fc19b852d01a2 0xc1c17d8758866f))))) (q (q (w 0x17141148588860f 0x1fcc0e0818b0bae 0x19ac39a84f50cb2 0x199422b82cf0ae6) (w 0x162601684770aba 0x62c11880090ee1 0x14fc0e185c5031a 0x11dc2ae852b0a62)) (q (w 0x149c42d85d68fe7 0x14ac296855d01a2 0x162424c485b8aba 0x25bc270885b0a96) (w 0x115c16784d5062a 0xb8c23b855d0cca 0x2c4c2db05ce 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(11,1425454),(33,14564114486),(64,855771350442320007),(65,7010555477762455511175),(79,8560329705974264152238),(93,99516138291340),(97,990895284128211084),(119,1040449725315375251),(121,1139548160987463868),(123,1067478470241165512),(136,70729171047969565449502858),(162,1103511116020621519),(169,1026944424327373004),(173,1103507267864068296),(175,10847144907794660253702),(178,194620672491619),(179,91819019944070),(180,94018043199622),(181,98416425255046),(182,124804368777350),(184,14794739135668052885538),(185,92918531571846),(186,95117554827398),(187,99515601338502),(193,16242262243),(196,12027736546106405347334),(199,932353987268829323),(203,819750800968704134),(204,1035925232752582790),(205,1035927981128999046),(216,10994736874783114616842),(217,71637525624150771287441438),(225,8966176068551625236614),(226,837765199746654346),(227,1053937981860438154),(228,1126020867820175507),(246,9224471048770289418422),(248,8892389116999087431897),(250,932356186829086859),(271,16616688732438838669006218255830958086),(272,72846340947973834312122568),(279,76473782548158868191125708),(280,837769598330101906),(281,1089975025887764626),(282,1089973376486105234),(283,1089973376620322962),(285,100067437764751),(288,63140865383266934065693321275441217602),(303,72846488472382979528319178),(307,12618090910408166268950),(308,9335178534810310951094),(310,12618090910408166268998),(311,70126220951341723301773511),(313,1126004372998078618),(314,75564874335441879144194218),(321,596753900093937813436585582794),(324,3039575),(330,1135040161837154494),(335,133603213631638),(337,16778748063),(339,1040450275608486035),(351,990912328639266955),(353,14794739153262386675778),(362,16376275145),(363,1135041812513890484),(366,1094500068273782984),(374,8486475169637500305608),(387,1094503917571219657),(390,2072827),(392,12175328513094859710474),(397,12617969311018801094687),(404,1135040162575360180),(407,9224398977979897151642),(411,5071206589103077228311895674085579),(420,75566534551416262752592026),(426,2150183031385254387290908018622474),(438,86441553801713007995387935),(440,914325292021031050),(452,1026944424327389329),(454,1085492869623087313),(455,855780697968926855),(463,12470512453668838203410),(466,8929206035155875651785),(478,1139544862318485724),(481,1058460275534053515),(488,1035945575462789271),(490,936862535503929483),(501,8412683686993852940435),(504,981904030141407378),(511,1026944424662982860),(517,981904030141407383),(518,15101296853),(520,125359426838732),(531,104465886863514),(538,128658364367022),(539,116009685147786),(543,1026944424931451080),(544,9224430507025982152843),(546,1058466323519676623),(548,70730204160228680669446282),(551,1139544312227045589),(554,9335178530961550278844),(555,9224466540772347027669),(557,819754099772031030),(558,9224435015573008933003),(568,1049462423001170121),(570,1058442130840871051),(572,15705358563),(573,16242229475),(574,1556661),(587,1085494518957547689),(591,1040450824827379878),(600,132506990731440),(601,9224457533572756398253),(608,1126033512673779925),(610,12654984398555518156826),(615,26296202859679909463449614),(618,9224457533572756660429),(620,13429734148749316948012),(627,819742553758810166),(628,1080994218401956012),(629,9298226494919463903404),(630,1135039063399170220),(641,69520245210340538033750150),(653,75566534551415712392798362),(663,103916064014390),(667,1675403390463148084),(668,9224466540772346904746),(672,1026942225639629000),(673,623997346629756185814108831946),(676,1135041812513849524),(685,8412683685340961161351),(692,123615100291544634567647238),(696,125359426871496),(697,1126029114627170474),(699,5071204110804925625861958037782732),(703,14351864145614343323654),(704,8486466158039661658246),(705,14499438098204019736582),(706,14647012050793696149510),(707,2150183021712667094620374800023562),(708,40380067310217567795410905107268878366),(709,15089887040847405711394),(710,3449143),(711,3514655),(712,3547451),(713,37782916774058281973399612),(715,3481873),(716,3547409),(717,3383583),(721,1999063),(722,3547423),(723,855771350710755467),(724,16376537319),(725,3187015),(726,855780147139395723),(728,1126033512673534133),(729,3350827),(731,1292586425543950368),(733,3547447),(735,3350841),(736,3416379),(738,810742502202261534),(739,80273610948675),(740,10551929453568162258958),(741,2028448957264014187361744988487686),(742,139105000128732),(743,8560329705974331457736),(744,16980467902),(745,14942313105852063088706),(746,15052993570294320398402),(747,711649014735487006),(749,1040455772629418119),(750,13023811176042774913038),(751,100067235717174),(752,1035908187906162790),(753,2048175),(756,3383639),(758,3449175),(759,3514711),(761,134156593717464),(762,62871780391747587306209334),(763,1085492868750647503),(764,1040450275608510671),(766,1089951383434608754),(769,8523422699330979070151),(770,3514721),(771,132506990731472),(773,1080944184179867760),(774,1053922586415644778),(777,14832828629),(778,1013428677374484683),(779,851282596369686674),(780,113808983597131),(781,3416435),(782,3449203),(785,73148055835491134084399250),(787,8966144556550051135635),(788,3383667),(789,8892168410377152192650),(790,69822329082286605218234503),(792,139104530301148),(793,289712427268365160154757873716),(796,968388282986668167),(797,8412526043962317013138),(798,118211594543305),(811,1085489020191482032),(823,1085494518219399373),(824,104464276177035),(825,118211795894422),(826,819735405792378934),(827,837749804301860922),(828,1126033512673812693),(830,927821796849270862),(831,963869287847886934),(832,981864992377716826),(833,1008886590141939808),(834,1126033512673747122),(836,76171255940843682332836040),(838,1085481323207401670),(839,75566608541075432885821579),(840,1135006073687965820),(842,1126029114224631947),(844,972895730300936330),(846,8265082710607321956496),(847,75566276427615165891543194),(848,127008090153127),(849,1103484175502434450),(850,75566829861463123251609746),(851,579413369224966680163468402830),(852,8523422700980246069390),(854,9224466535823739379890),(858,73450582456316567458594962),(861,7010550958218298867846),(922,131955221053470),(933,15436726385),(934,125359158403281),(935,113813011112078),(936,16108011694),(937,6420237140058287759494),(938,27808651491856696255627278),(939,8264979067335235330075),(940,1094503917638443206),(941,8523413684433464967302),(942,8486484160886587252763),(943,104464276111499),(944,8671005660219488985293),(945,968378384160768135),(946,972895730972352647),(947,599229174713352975205407080594),(948,8412692695292820635790),(949,1026937277300465809),(950,8412670174545636294795),(951,8670825501388772262030),(952,75566534713553545852207242),(953,104464276111495),(954,16108011627),(955,75566276427618464962920598),(956,1040455773166624934),(957,1085485721589465289),(958,1139548161054187691),(959,75566276427614066379538574),(960,10671472779),(961,1900759),(962,1139548160987381938),(963,9335178533710799323338),(964,15101198537),(965,132506252411087),(966,10671571094),(967,118210251972750),(968,12818169886),(969,113811198828698),(970,963850593868234838),(971,69823804979453883109982342),(972,16980533438),(973,9298244509318241452204),(974,16174792873),(975,132506252411081),(976,3383643),(977,2842939),(978,2580767),(979,1134987379708313724),(980,1040449725382910154),(981,13651113095329265180727),(982,125358889951436),(983,1026944424327389391),(984,1414228693312036890),(985,2810167),(986,2810143),(987,26599578080272879938953242),(988,1292563883072307222),(989,100615985463432),(990,7010555477762925248651),(991,104466222538925),(992,1666450617101074482),(993,3416445),(994,7637807826662893764758),(995,932349587141902475),(996,14315123807345938333762),(997,15772139707),(998,16980533464),(999,8855446083207178027152),(1000,132503903371439),(1001,18136064257745605194104854),(1002,1139548160987513010),(1003,125908511481958),(1004,1094504467595583658),(1005,3416411),(1006,2842967),(1007,1049456368438526038),(1008,128104782225454),(1009,132503903371437),(1010,62871780463815627174445190),(1011,855787845331624102),(1012,133605428519059),(1013,131957100101662),(1014,126457662914590),(1015,128656686170142),(1016,8412692696942356586638),(1017,330793511405284982707302736110832629891102),(1018,1094498968963555482),(1019,8892357580805304320145),(1020,16108044391),(1021,229),(1022,132505715417264),(1023,16108044462),(1024,128657894260832),(1025,127008760782983),(1026,1135039063399211180),(1027,1080987070167130256),(1028,8080646800016091431062),(1029,15101264077),(1030,797219607349960847),(1031,977373487780929670),(1032,120409275228302),(1033,936862532081139847),(1034,132506655146150),(1035,1058466322848465038),(1036,1126029114626662539),(1037,9335178533710799323306),(1038,1139548159443116093),(1039,855775749092786311),(1040,13651108582383788974135),(1041,855787844794687630),(1042,7010550971414250578062),(1043,11585073225236054728730),(1044,761188061149233288),(1045,1085497268072218825),(1046,72846525446943617425506480),(1047,1085491220020134095),(1048,125359426863311),(1049,113812205461639),(1050,1139548161054572731),(1051,1040445877025054862),(1052,972895730905194646),(1053,1094495120404332698),(1054,1040449725315760270),(1055,1049465171377447046),(1056,1026942225639637192),(1057,936862535503962271),(1058,1035947225669755014),(1059,788223404419571854),(1060,13892837515),(1061,1026940026280837319),(1062,14496964777),(1063,1058460275534569670),(1064,932356186829086879),(1065,132506990543049),(1066,1080968376321687696),(1067,1026944424931369167),(1068,125359426830543),(1070,855771350777880718),(1071,104464276152462),(1072,9003105611887496618166),(1073,132506722099345),(1074,12987016787981636993041),(1075,14497259731),(1076,1094507216106094805),(1077,990876590350131339),(1078,1058466322915647686),(1079,1089968428347703312),(1080,6715398548333900587023),(1081,8929034874177625145458),(1082,1292586425544015904),(1083,1126020317460406426),(1084,1094498968359362743),(1085,133056142303399),(1086,2842911),(1087,15101173905),(1088,127007620407462),(1089,1026919682966675591),(1090,8412553066109837049914),(1091,1139548160853368925),(1092,132506654998704),(1093,29319698144468883111936022),(1094,10551947470165694996502),(1095,27808651491856696322809878),(1096,76171219020334487710703824),(1097,29319698112917294823981078),(1098,29319698112917294823981070),(1099,990896382297669771),(1100,104465349992583),(1101,1040449725517127830),(1102,12765709902292852490266),(1103,855780147877716110),(1104,114363102093451),(1105,69823804974949734867583110),(1106,1094503917571063974),(1107,1094503917638443174),(1108,972888030498160775),(1109,12752068753),(1110,2072766),(1111,1126033512673747154),(1112,1556667),(1113,82473305383047),(1114,75566866831521262576779476),(1115,1080977166776803345),(1116,2048187),(1117,8892375604000980631728),(1118,11437373169657520209951),(1119,1126003273486385306),(1120,118761685926023),(1121,113813011087441),(1122,1139543212648366256),(1123,114363102478471),(1124,16309223637),(1125,127006881923171),(1126,97318121685140),(1127,1950088878576943126),(1128,8486466158589753508040),(1129,29319845686869884500393998),(1130,12282380438),(1131,1126033509451735123),(1132,1556541),(1133,8744567432890773913630),(1134,16376406231),(1135,123709823836368),(1136,1062978720112394410),(1137,1999073),(1138,1099010265910640807),(1139,10551929453568162258970),(1140,76171255940843683137880231),(1141,8265100726655300206736),(1143,15101263965),(1144,16174792849),(1145,16309379255),(1146,15503917225),(1147,16309223605),(1148,1843408),(1149,1843420),(1150,127008761110697),(1151,1126033512673501365),(1152,16309379262),(1157,12765561280205473407007),(1159,29319845722928921377816598),(1161,3514715),(1162,75566571647587286204924108),(1165,12752126013),(1167,810743601982406702),(1170,1094507216106168533),(1176,72846451646456524242059469),(1181,16175005865),(1182,2271899778577775247328590166507564),(1183,2271899778577775247328590166507581),(1187,269902967976462551764787347462),(1189,1080968375851876496),(1193,16175128792),(1195,16980312277),(1196,118761685434451),(1197,968389378673074311),(1201,128107601535126),(1202,8929206035155875692742),(1203,8966203116541158547657),(1204,118210251972755),(1205,132506990485680),(1207,9224466541322371391690),(1210,1085496717980950733),(1212,1026924630433398923),(1215,127008761258150),(1216,619043470594153401883691794638),(1219,29319845686869884500394006),(1221,75566792940958327749902538),(1222,1085492869623152852),(1224,65894353330339971014951115),(1225,121510531940488),(1226,1085492869623152855),(1227,8929206035155875668169),(1231,125359158419656),(1232,8560329705972183711912),(1234,1085492869019107532),(1238,15772377278),(1242,15302598860),(1246,16175005897),(1248,15503917257),(1253,2072752),(1255,8560329705974465478830),(1259,14497259701),(1260,1135041812513849533),(1265,12282282134),(1268,1094495670428647626),(1269,12282380454),(1279,932356186828841099),(1281,7637735753124997619758)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404288,get4 s2404288 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404288 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14fc42dc8f50b89 0x25bc23b868e91db 0x1712347c55d0642 0x150c134822511fa) (w 0x3442eb83210d1e 0x1624476852d0be6 0x162617384770aba 0x25bc2eb83150c4d)) (q (w 0x19942c481d70376 0x162616d82e70aba 0xc8416783ab0bad 0x19942c484d10ae6) (w 0xb6c17384770aba 0x171425584988b13 0xc544b784e50fe6 0x14f429f82cf0ae6))) (q (q (w 0x157433285890a56 0x139616d82e708ee 0x13b40f081df027d 0xbac00283b4827f) (w 0xba41d885d685d7 0xb3c18c82ea85d3 0xecc19185d68b13 0x75c42d46279322)) (q (w 0xb84313896f09a2 0x11dc2ae82c505f6 0x1a3e29f853d09ca 0x15cc4b784ab11b5) (w 0x1a3c16785890b9e 0x11dc2ae866505d2 0x173e29f853d09ca 0x12ac24c802d0fe5)))) (q (q (q (w 0x15744b781d70b8a 0x70c0e2468f88ee 0x12ac24c802d0316 0x175a0c5c4770b8a) (w 0x12644d0802d045a 0x30e06185d6805b 0x1401589e30461 0x6dc01684930186)) (q (w 0x62c0bc81d30372 0x15cc34783350672 0x14fc29e8665059e 0x30e23b855d0a62) (w 0x5e401684b30e69 0x216c27284770aba 0x14c406182fb0952 0x11dc2ae853f0b9e))) (q (q (w 0x14b411281ec805b 0x62e2ae84770187 0x15443b884570b11 0x344118857d054a) (w 0x11dc2ae852b0a5a 0xa941158860854b 0x3442eb82e10316 0xb4295852d05d2)) (q (w 0x139423b855d0cca 0x138c3be87d8805b 0x14b411288fd0b8a 0x11dc2ae853b04d2) (w 0x199419b852a8317 0x6ec26484d10646 0xa9623b855d005a 0x14f416782fb1381))))) (q (q (q (q (w 0x17140dd8573054a 0xb4332822511fa 0x1712152c4770aba 0x12a447a89cf0366) (w 0x13242b982cf05f6 0x14f429f82310386 0xc23b855d0cca 0x7b4152802d0012)) (q (w 0x70e23b855d054a 0x15cc16782df0c4d 0xc272866509a2 0x70c3428531005a) (w 0x1cd2152c4770aba 0x1ff447a42e189ca 0x68417084dd059e 0x25bc2e284ab0932))) (q (q (w 0x14fc15280590376 0xb40e1852d0d0a 0xb623b855d0cca 0x6ec3ad88ff0b89) (w 0x6942ae80030382 0xb43ac84770942 0x3440c985d68377 0x16c4295852d038a)) (q (w 0x75c2e281c38a7e 0x11dc25081a50aba 0xa960dd802d0eb2 0x11dc250817d0385) (w 0x70e2ae81bb005a 0xed400288d50eb5 0x17140db83c90a4e 0x10dc3ac81a50386)))) (q (q (q (w 0x6ec23b802d0942 0xba631685d685c3 0x1a64170433781a2 0x12a42a582cf0632) (w 0x199419b852d0d0a 0x1574152896f0376 0x6940e185c50372 0xb43ac84770942)) (q (w 0x14116875a854b 0x14c2116c4a105d2 0x6dc0dc822d054a 0x15740dd81c30b8a) (w 0x1d6423b84a1034a 0x6cc11841b7805a 0x7b20d9c17d0322 0x1d6425482cf0a7a))) (q (q (w 0x15740db8573005a 0x4fa0dcc66508ee 0x6e4115822d00ae 0x1a1429581b30796) (w 0x12a4167853d0cf2 0x1d6433284ed02fa 0x15cc264802d0942 0x11dc2ae81b709a2)) (q (w 0xb43ac84a30316 0x62e25482ce827f 0x1994068852b0a7a 0x6dc2b9802d0eb2) (w 0x4fe09f84770aba 0x15cc09f86850315 0x11dc0168759036e 0x1f52016c55d0cca)))))) (q (q (q (q (q (w 0x824159413f8aaa 0x48409181668317 0x6ce02881fc8247 0x96412a80c90469) (w 0x6e614585c4836f 0xabc1598209040e 0x6e614781b88377 0x1e7a0d9c1b30401)) (q (w 0x17120e1c2c50822 0x1a8a0fec2150422 0xfb429580c904a6 0x15ec34284c10746) (w 0x153c1e7882c8403 0x7b2116c5530f36 0xa2428f41ed8aba 0x1e6a11ac39d04ce))) (q (q (w 0x16cc2f24253895e 0xa9614b88b084ab 0x41a170c2ff0075 0x1af405582e9936a) (w 0x2bc2fa433780ca 0x124e0808107003a 0x4a41ae80c71019 0x22844da844b066a)) (q (w 0x50435e84930e9a 0xa7415a8337026e 0x13cc3594335852e 0x1b0c22d80d5066a) (w 0xaac10c820f0426 0x11842ee86b6866b 0xcde35e8433133e 0x52404e85970b41)))) (q (q (q (w 0x4ec0a0810900ba 0x97a230c15d066e 0xa0a19cc3390686 0x1acc19c81410a82) (w 0x11841ba83690d86 0x26d4204841507e6 0xa0e20986b90d7a 0xda4361825f0d65)) (q (w 0x15041a0833706ea 0x10541f982970d5e 0x57435e89b50812 0xa7432d84130d72) (w 0x854108845a84bf 0x42402e813c866f 0x16942cc8149013a 0x1b0c1ba88650c12))) (q (q (w 0xa0c06a825f066e 0xcd4438863f02ba 0x196c155829b040a 0xfcc14b86af053a) (w 0x225202ec4130d72 0xcd4084863f02ba 0x196c155833f027a 0x1d341b183f3053a)) (q (w 0x1af44da86b90d7a 0x26d204ec05d0826 0x1dc43886b306f6 0x1af414d8693013a) (w 0x17614e865b00ba 0x128c04ec4ff0d7d 0x13d436142058d26 0x1a4c02e8553040a))))) (q (q (q (q (w 0x84c22d405d8536 0xffc2374205841e 0xa0e00e803a84bf 0x26d4155c0d5020d) (w 0x3840738674866b 0x102e1f1840a8673 0x1721b8c04d06e1 0x1224275405d8532)) (q (w 0x11860458a0288b7 0x1f82249c55d12dd 0x157422b44b38a02 0x138e150876e88af) (w 0xce2272c55f0d59 0x3431d40e981d2 0x9a62aa82688673 0x2262275c37f10a5))) (q (q (w 0x39c04045898552 0x165e18089968103 0x18ca117c557045d 0xae41aa44838906) (w 0x150e2ae854286ab 0x23922ccc2970ecd 0x5e412945a18ff6 0x6060c0833484a7)) (q (w 0x1f4219ac55d1301 0x10141d245b18536 0x9d61508274874b 0x1e22bbc55d0aed) (w 0x221203cc5850b2a 0x8c4ad45858d9e 0x16ce10682b28b2b 0x9be3ac847704dd)))) (q (q (q (w 0xab22e7c31d0efd 0x122428945dd9046 0x6442d045e5890e 0x17d62af857c8b43) (w 0x132426380590389 0x192c1b586f08c4f 0x21e043815886d7 0x18b604b80910bad)) (q (w 0x13b6264857309d9 0x2c319c00d0d75 0x18ee10382091106 0xfb2347c8a30941) (w 0x340b646938792 0x121624280070016 0x2c351c00d02cd 0x15261e485488d5b))) (q (q (w 0xd6a367c2090559 0x14aa1adc805092a 0xc042a94495875a 0xa2428e47678606) (w 0x9e402788228513 0x774264427984e2 0x235c2b6451d89da 0xca42a9476f883a)) (q (w 0x23423bec4af0653 0xb433447d1863a 0x12ac19447d58cda 0x11ac0d389928653) (w 0x88c12747d98566 0x273c04f884a849f 0x1c306409f8946 0x1cae395800d0016))))))) (q (q (q (q (q (q (w 0x1f86006800702d1 0x3400580070cf9 0x85415a46f38de6 0x15d4285854e8fe7) (w 0x13ec39b45758af6 0x15d4157482389fe 0x155c40d4575856a 0x20b625189a09037)) (q (w 0x1cac10884fb123d 0x2c00381691036 0x122c2a28485001a 0x8443f985b10aea) (w 0x167a2bac291056a 0x1c34145b18c3a 0x1a230ec00b001a 0x1fce0a0813b0092))) (q (q (w 0x1872429c00b001d 0x1c2f0461d8e36 0x1c6e393800b001a 0x145a393c00d10e5) (w 0xeb43bb485b870a 0x39407681688eef 0x1eae1ce87aa90c3 0x12fc26e884b06b1)) (q (w 0x17dc41685530a22 0x212e0bd85470946 0x29e18280a70075 0x121e24584870a99) (w 0x21c628084fb0ded 0x43c439c0710291 0x55c08a87949107 0x10f421d85d4910b)))) (q (q (q (w 0x176e0c985da9133 0x7fa0dec1bd04f1 0xc740e442798122 0x169e08a85a68393) (w 0x15fa451c31d118d 0xc54266457f821a 0xc6426648c789ba 0x11441c448d589ba)) (q (w 0x21fc208846f08d6 0x14c434283b490ff 0x236e492838c91af 0x1dbe3e187db0edd) (w 0x19fa472c28f0cfd 0xa6c104820708fa 0x23b614d82b28cff 0x19fe14d867f0565))) (q (q (w 0x239247ec47d0c75 0x1e940a648e58516 0x11f247fc2630f4b 0x10e44c349038536) (w 0x129c4624905821e 0x241e206898c918b 0xd72079c55501e5 0x27a3e7c74f0f9e)) (q (w 0x27e23b875909aa 0x14543fe8341059d 0x14e62ae85388ffb 0xb5a04fc55d013d) (w 0x27c2a985a91096 0x1c0427d87050e06 0x140437684ff0fbe 0x19fc34d84f50e0e))))) (q (q (q (q (w 0x15fe085857e85af 0xaba2d4c443120d 0x13d438346ed91ca 0x114422981528e03) (w 0x11bc229841082a7 0x9a623b826888a3 0x20aa229c29d0565 0xa742fa47039102)) (q (w 0x1a6c2ba87008beb 0x96a16bc2d70cfe 0x22b20b8c1710b7a 0x136c28a467f853a) (w 0x1c061e687fc8d37 0x1f7e21c810f0edd 0x134440c80550efd 0x43c3d887de8ffb))) (q (q (w 0x7440ee84cc8f63 0xe2e1c587f68fbf 0xe4625283910a2d 0x2392116c22d0a25) (w 0x1fde15782b30426 0x1dd63ba87f90e6d 0x216a415c4ff0311 0xaec1ef484b894e)) (q (w 0x1ee4473485b856e 0x24444f47b981be 0x22b621c856c913f 0xb63f7802d0fd9) (w 0x149e293852903d9 0x222a294c8750b91 0xb4e16983f706ca 0x1c4a1b2c0970405)))) (q (q (q (w 0x13bc37c487589de 0xc2c01d488b89f2 0x19141b386528617 0x13fc37a4367916e) (w 0x209442348b78a02 0x12bc2558750904b 0x27e251809e908f 0x1c9a3f0c00b0fc1)) (q (w 0x13d437c47278e66 0x14a402148e58a02 0x1f54333452987e6 0x24260c681b68fab) (w 0x15ac2b68331127d 0x233e46785f08663 0x214a486c0350161 0xce2429c007001a))) (q (q (w 0x140944247848e 0x11dc3ff49118006 0x43c35749178ea2 0x111c06b81388d5f) (w 0x46c08c867c888f 0x85e10b884a9233 0x19f2425c03501f9 0x35c080491d81ce)) (q (w 0x182a207c40f123f 0x24860058007001a 0x248e111839d0a3d 0x24963a184390e21) (w 0x144a493c53f0a9d 0x7443f0451383be 0x84c2c249298352 0x11f415782b303b2)))))) (q (q (q (q (q (w 0xce400688d69257 0x24be19c88d6925b 0x197636580770cb9 0x24ba499c15d1209) (w 0x1a02497c00d090a 0x24d6006800b000e 0x24d2490c72f1241 0x1934429470d8e1a)) (q (w 0x13fc0c483dc926b 0x83c10c8920926f 0x1f9e3f381b69273 0xad249fc7fb0671) (w 0xa2c3934941841e 0x251614c82ae9287 0x2526147828b0e19 0x189a09fc339027d))) (q (q (w 0x1ed4446494d89b6 0xa3c4a0494f84ce 0x84428982ac9283 0x1b6408787168a27) (w 0x254619d84588e2f 0x1c4324810f0c81 0x25e2324c14b028e 0xc844ff4955851e)) (q (w 0x24260bd890892b7 0xad23bec17b0ef9 0xb8c1f7495d8502 0x2c00386a292bf) (w 0x197408786ee8d47 0x19760a5814700ee 0x1e6a4b0c2e30ed1 0x1e6e0bc8215094e)))) (q (q (q (w 0x25b623e828f0e55 0x1c006816713d5 0x11f4147800b0672 0x1fec4a283398532) (w 0x153c291857c92df 0x63425589eb0a47 0x214a4b8c96f0532 0x19360ae864d08fa)) (q (w 0x2512429c9550569 0x24244b749738492 0x25ba484c9710532 0x25be14c89010efa) (w 0x6de3fd88e9036d 0x78c4b788f310aa 0xce242ac9090532 0x215415989450426))) (q (q (w 0x208a19cc2990ff6 0x251219cc3391212 0xce615283390522 0x1f1a42ac2991161) (w 0xa3c3f148b1822a 0x29e00d80a68fc7 0x18b2367c29b0d9d 0xaa43e2462d8132)) (q (w 0x12562af84948f8b 0x11f2474c2131271 0xaa404348f3853a 0x20961548824810f) (w 0x18ea166c2cd1261 0x5ec194463b8536 0x24262ab894c8653 0x87a240c4811279))))) (q (q (q (q (w 0x140449b416382c6 0x8b62f2822c843f 0x2042498c29d0f1d 0xb240e14811853a) (w 0x1dde2af87768387 0x1c020dec2a10379 0xb1c47547018bca 0x1ba413686dc91d7)) (q (w 0x9c311426d856e 0x75c3f045958b2a 0x1f8614c88aa8c47 0x22ae2fd859104c1) (w 0x187249bc3c50855 0xa2c15a49398516 0x216e42d86dc927b 0x1a3a0efc1df09d9))) (q (q (w 0x13f437c468f82ce 0x9d23a5c74b0e72 0x5a13ac565037e 0x25be14c894d8b66) (w 0xd723dfc28f0f7d 0x27a20f7c8e103de 0xfcc4ac4971875a 0x25de14c847c92b3)) (q (w 0x1b4227cc4f90de9 0x1c7237ac6d509e2 0x21924bcc72109e2 0x84c15a486582ba) (w 0x48e091815692f7 0x2012276c16909d9 0x7fc470835d03ba 0x23860e083210122)))) (q (q (q (w 0x25f630584f10bc1 0xf0a4c0c11b065d 0x34c07e43c380fe 0x261618e87709307) (w 0x3f24c4c55709a1 0xf52407c101101e 0x13dc30643d580b2 0xc3c461498d8bc2)) (q (w 0x206c0e989089187 0xbec17f810283a7 0x13e627c8736931f 0x1bda39bc5f706b1) (w 0x13de27c84f709fa 0x33606680cf0a61 0x11ea27cc67908b1 0xc7440b877105ce))) (q (q (w 0x44227ec0030ac6 0x142ca4991812e 0x1aee04c86ba8b2b 0x2a4cbc05306bd) (w 0x1de23dec63b0f7a 0xb8c153869902da 0x26663b382ce854f 0x13b60b6817509d9)) (q (w 0x128c24c81a104a5 0xaa42d64253905a 0x23761e988dc8b5b 0xfa2397c72f059d) (w 0xc0c17c854d0a42 0xbe623784870ae2 0xfa644584f30e7d 0x9e013802307dd)))))))) (q (q (q (q (q (q (q (w 0x1072290c79f0ae1 0x223443e854d821e 0x23ae47589509337 0x26761068871002d) (w 0x11f40fe864d0c39 0x14524d1c2150af6 0x15ec3f1845b133a 0x15742aa82f911d6)) (q (w 0xbe42bd88f085f3 0x116e27d801685f3 0x23ae1f4888b0ded 0xbe620482f90aba) (w 0x267601a8213016d 0x14824d3c2a90af9 0xb1c22c4521890e 0xd0427c49a9858a))) (q (q (w 0x116227cc33508ee 0xcec32b46138c26 0x15343d182628caf 0x21a44a847a3821e) (w 0xce44b748699122 0x8342f288688673 0x179643884f7002e 0x5c10686570c25)) (q (w 0xbe42f284f9116e 0xfa437b45218a42 0x1ee03d860c87d3 0x15c22d3c5a70c19) (w 0x121e243846f0ece 0x23aa2f2c5c10f61 0x148417c848709f2 0x121e42682b285f3)))) (q (q (q (w 0xbe629082f90e95 0x13e638984f30ddd 0x1a42290c4f30e8d 0x102417c461388fa) (w 0x1efc0c5848485f3 0x324298465788fa 0x3fa3d8c3ed0d4a 0x25aa434c0d301ca)) (q (w 0xa6c2e8489189b6 0x10243e682f892a3 0x25ae150857c85f3 0x1b2a041c1930105) (w 0x1efa4b7c6d509e6 0x121409f47bf8536 0xd441a388d2827f 0x5241a68464868f))) (q (q (w 0x17ec3d085a50bfe 0x1d221a3c347083e 0x10341c643518aea 0x1e442d9438d8ae2) (w 0x1df62ba877c881b 0x24b2112c225127d 0x1452469c8b50a7e 0xf7a3efc4df0fbe)) (q (w 0x142448a492d8f6a 0x1f6c20e4387870e 0x1cc0a545098b3a 0x1656011859480e7) (w 0x1ef24d5c4390e91 0x9c15347bd8536 0x26c602f8138935f 0x11ac23788dd0f5d))))) (q (q (q (q (w 0x1fc1af48dd8802 0xefc05e85ca9367 0x181c0ee8888877f 0x13fc194873a8b97) (w 0xabc33f81d90e4e 0x1aac14e82b311e6 0x1d7e14e875f011a 0x26de07380e10bf9)) (q (w 0xa2c09788290e4d 0x1d7c4db4829851e 0xa6c43782b28ebf 0x2504109872690df) (w 0x3ee07d80d50162 0x8644dbc4f50e89 0x2c401a88529373 0x13c43786ab1372))) (q (q (w 0x21be32a873300be 0x5044dcc74d020d 0x26ee39980fb0166 0x1c9a4dfc4f30df5) (w 0x18c10981818302 0x20a44dd82b500ca 0x21bc2fe8023003a 0xaca414c655018e)) (q (w 0x7340b1486f8af6 0x7600e82e882c7 0x540b149bb8e66 0x98c20f856f0082) (w 0x1e843e1814d04c2 0x17fc30085a50b22 0x10e422f890f0c12 0x10b43848715021e)))) (q (q (q (w 0x3941b183f30d8a 0x2d408380e30196 0x21bc4dd80350bfa 0x4d43938749033a) (w 0x9ec14581310522 0x1cc44ae82b50dae 0x19402f80d90dd2 0x2ac0c040e380c6)) (q (w 0x18c03280e30426 0x84c48640638cda 0x4dc147828b0e4e 0x4e2031c06301f6) (w 0x239435540e39372 0x17f41c5807d00fe 0x2dc07180bf01ae 0x1bea03ec0230e66))) (q (q (w 0xf741a782d106b2 0x534187859f0bda 0x1c5421c810f0eaa 0x3941f9842d0e12) (w 0x4d42fe81070196 0x1f402380a30262 0xa443938749006a 0x257415a86d70516)) (q (w 0x8c03580d910de 0x1c9c06a80ba80fb 0x250403e80a10426 0x57432a882900c6) (w 0x26fa031c75f0cda 0xe2c167874506f6 0xd408280b70602 0x35c06a87270426)))))) (q (q (q (q (q (w 0x250a03ec9410e66 0x1f407e8137006a 0x25ec393407d9282 0x1c9a050c0d50262) (w 0x3f401a80ab127a 0x19544a0807d0142 0x18c3c6866d02ba 0xad405580fc80fb)) (q (w 0x1c9a050c12f0256 0x28e145812d1096 0x2bc2a0835d137d 0x4040a08037014a) (w 0x1d1439380d501fa 0x28c15a82190426 0x57432a89410142 0x28603e80630e66))) (q (q (w 0x25435585010df5 0x13c08985fd0126 0x284336829d02b2 0x502031c06300fa) (w 0x23e4391407d815a 0x1ccc0e1838d00c6 0x1f6204ac0630e46 0x18c39180a18826)) (q (w 0xacc15781d91286 0xa6c27a86aa80c7 0x18e04a874500c6 0x21b204ac2a10691) (w 0xd82051c30105f6 0x159428d40a58892 0x2be3ed841a8157 0x108205dc92d0299)))) (q (q (q (w 0x7c42f940bf90fa 0x1c31940fb8946 0x181c3b0412b8016 0x4be27585f7059e) (w 0xf6a09ac2230da9 0x4243e241638f6a 0x73c0e682628303 0x73e2568516839b)) (q (w 0x1072131c2a104e1 0x136c22a4271873a 0x131c19989148693 0xc4412a81b0869f) (w 0x10840e58045065a 0x244c13282610a9a 0x147c310861f0b22 0xc7421841b1821e))) (q (q (w 0xc4614c82d684ab 0x217c442438d8fee 0x191c0ae86630622 0x1e3220fc38d0dfe) (w 0x44e08980e181c2 0x1e54027842705ad 0x198c0898311083e 0xe3437f864702ba)) (q (w 0x1eec0968944883f 0x1e340ac801b05ae 0x574331841f01ce 0xe3432383110dfe) (w 0x1bb220fc413071b 0xe34188841f0fb2 0x70c2b889068623 0xe3621c84628387))))) (q (q (q (q (w 0xd741af83130c05 0xdd4232441f8ed6 0xd960c98364884f 0x9ca218c2970559) (w 0x62a139c11d052e 0xfdc2ea418b8536 0x20940cd444987ea 0xdbc1b987c88337)) (q (w 0xd7c17d854086df 0x82c47642fb86ba 0x115613d88fe86e7 0x117e33687b70d89) (w 0x12b6389810f0da9 0x136e1ee87b3049d 0xa6c275c4ff002d 0x145e1af82e30e76))) (q (q (w 0xfcc4a984ff0e75 0x4ba28dc29b002e 0x230c4c3454189ba 0x1c522eac10f111e) (w 0x1ccc084810f0b9e 0x180614e866d0af6 0x180e19081c109a1 0x18ce14d8501002d)) (q (w 0x15c417d823b093d 0xa643c5846d0e02 0x13fc3a2873b0706 0xa6c00b873309ea) (w 0x5a11dc6330df6 0x1d0217dc29b136e 0x117c300846d89f6 0xd7c38482d10a36)))) (q (q (q (w 0x1c432a83850a2e 0xa74336806300d6 0x1bec14d80170532 0x117e17d86d70c66) (w 0xc7419782db0d19 0x13ec27f87410e76 0x43c38a857b0e66 0x127e14e866d0212)) (q (w 0x145e384851b0f6d 0x17dc39b87a905a2 0xa7433680630e66 0x145a28dc2990d8a) (w 0x19b403182d105c6 0x145e14c86c5053a 0x10e43a482910691 0xb1c1ac836308ca))) (q (q (w 0x17fc2bd87330a36 0xa7433681490b36 0x1d2228bc51700c6 0xc3c44e890b110e) (w 0x16743ed857b0a2e 0x13fc39d84fb0e82 0x18cc37d849f0292 0x5c031829d0cda)) (q (w 0x5142f940638536 0x1c5418e851b088a 0x13fc3a0873b00c6 0xbec22f849f09f6) (w 0x18cc37d823b0e46 0x18e36b829b002e 0x1c9a11dc31d0ff9 0x41a17dc211042a))))))) (q (q (q (q (q (q (w 0x26d42a9445f805e 0x4041848840893f 0x1dac41b430981fa 0x37c49685c88a2f) (w 0xa2614483da8a37 0x1c821dcc3c90771 0x172a1b3c36706d6 0x1e4a0bfc17f11b6)) (q (w 0xaca1b5c09910ba 0x25cc0db45cb8532 0x64614c81910b42 0x6440dbc7e71289) (w 0xa640db41918532 0x7cc2a2863a836f 0x1fec0c881b70b42 0x7cc29f863a8323))) (q (q (w 0x64411289eb0b42 0x1fec2e58209040e 0xd84199835e8323 0xa640cc82b2836f) (w 0x6344a541998052 0x1ab20c6c1990532 0xa643f082b303b2 0xa40c6894512ee)) (q (w 0x8943f3418d8ff6 0xacc109820f128a 0x148a0ccc9eb0532 0xacc4a587e70352) (w 0x6344f58199128a 0x76449f418d8532 0xacc0d0894a8333 0x1f8412181988353)))) (q (q (q (w 0x95c14c89450566 0x9640d48299031a 0x6360c88299031a 0x1f920c8c4890c45) (w 0xa5c03141999366 0x76616582cc8353 0x2aa04ac5650129 0xdf43c440ab8542)) (q (w 0x83e2b1825483e7 0x195a112c2a906d5 0x158c34a42438536 0x95e0a1865c84ab) (w 0x145a0b0c1610b0d 0xc0cc4259858e 0xa6610c89a28333 0x2352166c2bb077d))) (q (q (w 0x158c4c2436b8ac6 0x966164825886fb 0xe1a14cc2110531 0x155c1a442c98706) (w 0xa1c14284848693 0xa1e3b58638850b 0xb8c00189610d31 0xe1e3cb87791006)) (q (w 0x3de3a780f706b9 0x178a1dfc2070bb9 0x21540c644898ac6 0x14c34f418d8672) (w 0x24a42884339809e 0x15cc26e834f0a2a 0x4a402481408a2f 0x1bbc08786ca8253))))) (q (q (q (q (w 0x3944c145238cc2 0x161e3d688688a8b 0x4ea2d0c4390df9 0x168437741298252) (w 0x131c0c884d08b43 0x131e18f89808323 0xf7e12887b307bd 0x7c40f9815b08d1)) (q (w 0x128c1c181d901f6 0x56e208855281f7 0x7661e6874d0441 0x30a0f8c18d05ad) (w 0x5b429840c38a7e 0xfb4216816b018e 0x25c41d688c10646 0xc8e06181908443))) (q (q (w 0xb642fb89970ef5 0xe0e332857085b3 0xf3625181d912a5 0x104636a84ef0da5) (w 0x254a284c509028d 0x246c41345cb8826 0x18062ce85c10bbb 0x1704413881d0f55)) (q (w 0x1abc35b46238c36 0xd7c02982a68c67 0x173a029c7650f52 0xcf444445cf8ac6) (w 0xb2c2a046398962 0xb3c2fb81ce8a83 0x14f42228550839f 0x157406646478bee)))) (q (q (q (w 0xe8c339465788ee 0x15862b088b88cbb 0xb3a28bc9750a2d 0x1cda051c4450146) (w 0xb8c3d683fd062a 0x6ac185466392be 0x199619081f48617 0xb3a153c2a705c6)) (q (w 0x1082183c457060e 0x19ce1ce8457821e 0x204a34ac3150ee1 0x32c14f46998046) (w 0x8ae115887911ae 0x133214fc32108b9 0x16a22ec32107aa 0x228418b806107aa))) (q (q (w 0x1ac28d405b80fe 0x77c264406185a2 0x77e075878c80ff 0xf5635184851029) (w 0x231a356c1b7059d 0x1dec16e46af8aba 0x71216ec7ad0642 0x13743ef851503de)) (q (w 0xde42ae86af062a 0xb8c3eb86ac83df 0xa2c147800c8a2b 0x66e0cd82028d5b) (w 0x52c0a3806f0afd 0x18e15080628aff 0x6fc03f851d04e9 0x159c139407f8aca)))))) (q (q (q (q (q (w 0x1cec07d86fa84e7 0x13d427f85010e8a 0x1aac27d87410e66 0x9d61c2888881f7) (w 0x13fc3a2873b0432 0x147635586fb09ea 0x174406c89ab0ba9 0x198e39982e30cc6)) (q (w 0xfd412081cd0901 0xe34482832b07ee 0x1cc43748439113a 0x1c2406f8351021e) (w 0x11b43a2873b0cc6 0x17043ed87c30bfe 0x166c27d84f509fe 0x19540ae88830b3a))) (q (q (w 0x6a4355866d0a3a 0xa9436b818d0d8a 0x1bec07d87230e2a 0x153a1a8c67f01f7) (w 0x12c409782fb0a8e 0x128c2be882d097a 0x6a40c687330652 0x13fc3a087450e76)) (q (w 0xf5c1a884fb09ea 0x17f2097c6fb0d56 0x24c4419808f0226 0x4bc38486fb0352) (w 0x3ee355850101f6 0x4be2b1823b06f9 0x3ec4d6846d0d55 0xc3c44e40fb8352)))) (q (q (q (w 0xbee08a85ac8353 0xd221a8c20d11d9 0x62c39343499122 0x3ec031847d0f7e) (w 0x3ee1f9895280c7 0x2961b080590149 0x132c0ee850d1009 0x2144421887b1312)) (q (w 0xdde1bb884e83bb 0x14a16cc2c705b1 0xa5c3e5437d85c6 0x11dc4ba857687af) (w 0xa4e14989a888db 0x18a240c8a500c5 0xc1c11044cb89ca 0x13962f280628443))) (q (q (w 0x91a286c56100c5 0xa743ce42478916 0x147629880628917 0x18a298c601028d) (w 0xcd403145618f32 0x248c2d8814c866b 0x26922bbc0df021e 0x1e1403145b193ae)) (q (w 0x17f646c87d28bcb 0x4022e2c64d0b89 0xaac06a83050506 0xb24137428382f6) (w 0x16dc03942c988ee 0x267c15f407386d2 0x159415142bf863e 0x157423b80c28547))))) (q (q (q (q (w 0xda620481008187 0x18a1d6c3ad00c5 0x89c031455f8abe 0x8a61148062844f) (w 0x18a29fc53f00c5 0x14ac031452d8a5a 0x15762ae80628a57 0x60a23bc47700c5)) (q (w 0x149403141838a32 0x15562aa80628a4b 0x18a29dc53b00c5 0xe9c03143a38746) (w 0xeae1d58062874f 0xeea1dbc519076d 0xecc03143bb8a32 0xec61d880628767))) (q (q (w 0x18a11bc519046d 0x20ec031453d8a7a 0x11ee28c847a8c03 0x18a326c7f500c5) (w 0x113c03146318c62 0x195628c8964889f 0x18a331c96700c5 0x19e4031466d8eb2)) (q (w 0x1a1634280628cf3 0x262a249c49300c5 0x14642cb46ab8a32 0x1b1645a80628b2f) (w 0xe92260c4c100c5 0x240403143a58a32 0x1ba63f480628daf 0x18a14ac5190529)))) (q (q (q (w 0x7b403146b58d6a 0x150e2a1806283db 0x1662344c5190d11 0x14644ec45998a32) (w 0x9be13780628ddb 0x18a24ac49500c5 0x146419442018402 0x1a9635280628653)) (q (w 0x18a37dc77700c5 0x1f3403140f381e6 0x17d62fa80628dff 0x18a380c8d700c5) (w 0x9a403147098ede 0x27e04f806284d3 0x18a29cc53900c5 0x245c031402d805a))) (q (q (w 0x9b628c826c8e2b 0x13f22cac5190b29 0x33403144fd8a32 0xbe617c8062819b) (w 0x8ca391c7b100c5 0x149c03142338a32 0x1c9e28c877c8a4f 0x18a398c92f00c5)) (q (w 0x23dc031473391a6 0x152628c85488e77 0x18a3a0c8a700c5 0x5fc0314745924e) (w 0xee628c83b882ff 0x18a3a4c8af00c5 0x191c031413f827e 0xc8e19180628c8f))))))))) (q (q (q (q (q (q (q (q (w 0x18a357c6af00c5 0xc1c03146578cae 0xb7616e8062860f 0x18a3acc8c900c5) (w 0x7bc031465d8cba 0x8ae115806283df 0x18a0eec51903b9 0x884031446d88da)) (q (w 0xb2616480628443 0x25a2031c0c300c5 0xaa435d40c3853a 0x23ac25184f68a33) (w 0x2340e0819a89ef 0x1c420cdc2a90006 0x13bc36146bb90ea 0x17415a475f8d82))) (q (q (w 0x211c2a9405d855e 0xacc14d852f0086 0xa4402e4761856a 0xec05387728ecb) (w 0x104c2378993060a 0xba2050c29d0142 0x35410240a78d7a 0x2d403280a70edf)) (q (w 0x4c415a40a78166 0xcfc35e82e90167 0xa2c10240ad815a 0x1af4083874d00fa) (w 0x29c05680b10ede 0x1f4054876080fb 0x29e021810680fb 0x29c03e80b3016d)))) (q (q (q (w 0x1f605380d5040a 0x17403e80350a5d 0x69c07480fc80fb 0x29e14e8453112e) (w 0x196c0ae88fb0d71 0x18fc02e852f014e 0xc1408340a780fa 0x1d3403e83950153)) (q (w 0x2b6053833b0d7a 0x2b40e180a90725 0xcec35e874d00fa 0xcdc22940a9814e) (w 0x2b632d829d08fa 0x2ce3c586b902ba 0x3fc408808f01d1 0x57418289a90cb6))) (q (q (w 0xcec3b286b9072e 0x18fc35e874d0166 0x1f435e80a910ae 0x1f1c33a40a9814e) (w 0x2ce14e883309ce 0x1ae40ae865b0226 0x1af405380a908a2 0x177a102c07d0c7e)) (q (w 0x57432d82e985f6 0x114435c82050d66 0x18fc35e80a70152 0x6c07e420580fa) (w 0x814074867502b2 0x57432d829d0226 0x29c05484510d72 0x6e03e863f0d7a))))) (q (q (q (q (w 0x55400d812d00b9 0x1acc174829d01d2 0x11ac099805c814f 0x1ae4054c01b0826) (w 0x18fc053865b02ba 0x2cc32d40a780fa 0x29c05486b902ba 0x1f431f801b01a6)) (q (w 0x7cc2b888fa8037 0x29e14880f280fb 0x1fa054c44305f1 0x135c2b7407f88ee) (w 0x1a0c0ae800e8167 0x19643c881ba801f 0x4ce0b1814a81d3 0x132c06680c90df5))) (q (q (w 0x1b0a066c55f0d6a 0xc407e415589e6 0x4e4149803a8063 0x2c06a82ab026e) (w 0x233a01dc04b036a 0xfcc02182670446 0x44c28c868e82c7 0x5c2c48243022a)) (q (w 0x6d64728016822b 0x7ce21281510af9 0x1fec16c876d0e6d 0x2fe08780be840b) (w 0x13fc41183210bc1 0x2fe05f888c8487 0xa4e3fd84431061 0x13602680570271)))) (q (q (q (w 0xb6638580bf0d99 0x6dc1db83cb0039 0x32c07c802b0046 0x266200ec7fb031a) (w 0x1a640db801d074e 0x32c07c80230056 0x1c3a00ec7fb031a 0x1542015c71309e2)) (q (w 0x741da83c907e2 0x90c230401d8196 0xa1c1be835f06b2 0xf9c1f180cb0ed6) (w 0x6de3fd801d0746 0xa1e15384770eb5 0x149419e82d5059d 0x1d4c1908819099a))) (q (q (w 0x15741d1809b0fca 0x10e405742a78ff6 0x52c3d3830f0b3a 0x1a04007813f09a2) (w 0x5cc0b681750d06 0xa9c316809102d2 0xf9c065839901b2 0x7407681b70aba)) (q (w 0xa9a057c7fb00d6 0x32c05781770122 0x741f380ed036e 0xc842fb897c815f) (w 0xa1c057836106be 0xf8c0c680cb01da 0x1fec00e83a307ce 0x11944cd86cc815f)))))) (q (q (q (q (q (w 0x1b3420c8826827f 0x1b620a5c6b905b2 0x10e43638717104e 0x4a413d813f0296) (w 0x166c1b185c10bfe 0x78c32487e50b3a 0x10e42ea413f8732 0x199434187a70cee)) (q (w 0xf2c1eb813f002e 0x1c3a09fc655078e 0x199400b84ff0be6 0x4fe1dc813f0d02) (w 0xdf41ac832112f9 0x195409f814b900e 0x13fc2f98666827f 0x19941ac8017100e))) (q (q (w 0x195409f85d70642 0x13c435413f8772 0x175a0dbc32106c2 0x6de0db800f801e) (w 0x6dc09f83bd0295 0xee40c680d901da 0x19541e383cb0196 0x741f183e7015e)) (q (w 0xc3c13d8592827f 0x1324268827709a6 0x266c08486770aca 0x255c3d384390a12) (w 0x5b40b586830d02 0x36407688610bae 0x2bc32a80cb0732 0x52e00e83e307ce)))) (q (q (q (w 0x1d520b5c5570b99 0xc3c1af867700d6 0x13b4268838507ae 0x9ec45541b782da) (w 0x4a408782230a9a 0x10e40db85650cee 0x175c34186810f4e 0xe6406c80ed10c2)) (q (w 0x52c0b5801b0796 0xf9c32a83c7027e 0x7405783b907c6 0x4fc4ad80cb031a) (w 0x2012057c01d07ce 0x22040cb8179089a 0xce423d842f099a 0x8ec332804f00a2))) (q (q (w 0x21b440b8563063a 0x5b426841298ff6 0x8c39b812902d2 0xe8440b831d0ac6) (w 0x63406580af075a 0x2be3fd801d07ce 0x4a621b87790ee9 0x1cdc05783ad0306)) (q (w 0x1fec00e83e70742 0x52e0fa87fe827f 0xe841f38737027e 0x4fe3fd80af003a) (w 0x60c09f831f0251 0x4a600e83ad015e 0x4a42fb86991319 0x10dc3bc83a10196))))) (q (q (q (q (w 0x2bc0c1813f063e 0x4a63fd801d075a 0x10dc4d788810a29 0xf9c1f18053091a) (w 0x32c1dc855080a7 0x4fe00e812907c6 0x13413c80d50c75 0x2440fa80a50536)) (q (w 0x2bc09487ff0ff6 0xf9c09f83a3040a 0x1bfc22c404d803a 0xf8c026814b062e) (w 0xe8c10280af0252 0x13600e83e7027e 0x2963fd85f70d31 0x2bc06580ed1319))) (q (q (w 0x4fc1d1804d00a6 0x208c00b404d803a 0x13446e801c80a7 0x157c3bf401d8ff6) (w 0x1fec1da83b7063e 0xb2c18983b4809b 0x5dc2ae8730815f 0xc841dd817502e6)) (q (w 0x3ac07380cb063a 0x1f1a094c7fb003a 0x3ac057832700ae 0xa7409480cb003a) (w 0x116c306413f803a 0x4a409f831f0a32 0x4a600e80cb01ce 0x15ec0a781510efd)))) (q (q (q (w 0x4a40ab87fb003a 0x7421781f3003a 0xf1421a413f8252 0x743c980cb076e) (w 0x52e09f855f0ac6 0x3d41f388510f2d 0x4a40c6801d0296 0x4fc2b1855f0306)) (q (w 0x1d3c1f383d08297 0x14c00e809906c2 0x4fc2b181290296 0x14c08b801c80a7) (w 0x3ac43383b480a7 0x32c00e80530816 0x2c40d18852803b 0x12c14d820b0366))) (q (q (w 0x62c01d40538ff6 0x17e4281805500a6 0x237400e8003031a 0xee3fd80910536) (w 0x1fec1f283fd0ed1 0x1d3c15f803a8253 0x4a42fc850300b2 0xc0c6829b0122)) (q (w 0xafa01dc7fb003a 0x208a02cc7fb0c7a 0xb7209fc47b1032 0x4fc39184790d5e) (w 0xa5c2fc818d00a2 0x1cf209fc7fb0afa 0x1c3c368864f1266 0x13fc3c386670e3a))))))) (q (q (q (q (q (q (w 0xe143ac847b1046 0x4fc1ae83630bee 0x5c46e857d052e 0x1d443fd85f900b2) (w 0x742fc803b01b2 0x1660c6800301f2 0xabc14784870015 0x1fec02c857b08fa)) (q (w 0xec121801680b3 0x3e400e85f900b2 0x3e4204818d0006 0x3e201dc18d0006) (w 0x1660c680030812 0x255209fc1ab0aa6 0xc2c2a9414b8ff6 0x4fc0a5813700be))) (q (q (w 0x16408380590006 0xad410381b480bf 0x4fc426800a827f 0x35402c803b056a) (w 0x6d202cc7fb00be 0x1640a5803b0316 0xa6c47e81fe80b3 0xec3fd88e5002e)) (q (w 0xee02c804f00aa 0xaaa02ac4af0f05 0x1e0c001830b0812 0x214c10c82110016) (w 0x3e401d80550ff6 0x5d201dc18d0006 0x1fec28b405581da 0xc64355405989aa)))) (q (q (q (w 0x1fec167405f8596 0x53e3fd87ac827f 0x1eba0a8c7fb07d5 0x1fec1ff41578ff6) (w 0x5ae3fd876882d3 0x2a006c7fb0019 0x1fec003400b8ff6 0x68e3fd822e800f)) (q (w 0x1d320d5c7fb1329 0x1fec4cf41b38ff6 0x7ce3fd89b4836f 0x1aa2102c7fb0ab5) (w 0x1fec34f422f8ff6 0x90e3fd877e8477 0xe2213bc7fb0fe1 0x1fec2fb42878ff6))) (q (q (w 0xaae3fd88ba854f 0x1bea167c7fb0c75 0x1fec04f42d58ff6 0x54e3fd8152813f) (w 0x258216ec7fb10fd 0x1fec19742e98ff6 0xc3e3fd873685f7 0x10fa18bc7fb0f79)) (q (w 0x1fec2b843198ff6 0xcbe3fd838a864f 0x38a095c7fb0255 0x1fec39940e38ff6) (w 0x70e3fd81c2866f 0xc2212fc7fb04bd 0x1fec3b543098ff6 0xcfe3fd86a28673))))) (q (q (q (q (w 0x3da1bec7fb070d 0x1fec24f40f78ff6 0x73e3fd81ce870f 0x56a0ecc7fb03b1) (w 0x1fec263415b8ff6 0xe2e3fd841e8713 0x191a1c9c7fb0a81 0x1fec2e743978ff6)) (q (w 0xeb63fd83cc8747 0xf52183c7fb060d 0x1fec35643b98ff6 0xef63fd88308777) (w 0x4ba1e4c7fb0b51 0x1fec051412f8ff6 0xf363fd85b08147 0xd22110c7fb0441))) (q (q (w 0x1fec15f43498ff6 0xf463fd846c857f 0x1f21eac7fb10b1 0x1fec46e407d8ff6) (w 0xf963fd858687c7 0x162066c7fb0199 0x82449c40598aba 0x1efc14d82b3055e)) (q (w 0x116c27f87d487cf 0xa6c0dd43eb802e 0xfc60c686b08377 0xff636e80df10b5) (w 0x257a1ffc20d08a5 0x116a205c5f9003a 0x102c36e441986a2 0x10d60a7840a883f)))) (q (q (q (w 0x135418344378cde 0xc3a21fc55d08ee 0xaf44104445888a 0x1f7442d44518576) (w 0x1b7408780df0842 0x10fc097840b0dbe 0x9741a882bb0572 0x116620c86e508ee)) (q (w 0x1a5c22c85010db5 0xae422b445986a2 0x37c20f44578576 0x79c463814d0146) (w 0x16941118265035a 0x140436d86210b22 0x1b7c2b183510d2e 0x114430f891308ae))) (q (q (w 0x6b620c86e508b2 0xf1c0db82db061d 0x6b4084820f085e 0x115c36f831d0ac6) (w 0x187c48985010db6 0x1064372845908a2 0x8820d6c3510d2e 0x25d424a813f07a6)) (q (w 0x1112110c4770cc6 0xc3e18e840b05c6 0x1b2420c83d70dc9 0xa7436b41ad835a) (w 0x106437281ad0cbe 0xadc07d83d8878f 0x114430f85ef0576 0x19bc0d140fb878e)))))) (q (q (q (q (q (w 0x100437041a38816 0x106c0d186eb0872 0x1b6c187840b0dbe 0x1b744d386970a02) (w 0x1b9415d82b901f6 0x244c0d6865f0832 0x3ee1e384510c3e 0x6ac23583f304d9)) (q (w 0x106c21984390dc2 0x155c2b186eb0dbe 0x187c2f7891301f6 0x1b9415d82b908a2) (w 0x1b2207dc3c70832 0x106437280fb0546 0x197a07dc1ad0cbe 0xae422b84210302))) (q (q (w 0x13fc34b41818576 0x3ee07d86e306a2 0x102a0d1c4010815 0x13041be41ab8812) (w 0x6b62ae84770816 0x3ec37384f50d2d 0x25c172816a84db 0xade2ae85e28547)) (q (w 0x3ec37384f10dc5 0x1fe134807e85cb 0xff2134c3fd0cbd 0x1b7c44d81810fba) (w 0x1b921bec20f0192 0x3ec37384ef0dae 0x17ac3ed8180878f 0xec41d983fd0dbe)))) (q (q (q (w 0x14721ebc26d003a 0xaa432f83d706fa 0x176c2e38657078e 0x11442ae84770c06) (w 0x1b9430f82e504da 0x1b9c27986db09de 0x13141fe437d81f6 0x3bc32f86df0dba)) (q (w 0x1b6c15c811f024a 0x874055810909e6 0x934172807f0a3e 0x1b9415d82bd0c3e) (w 0x1b2407d86e709de 0xd6a08fc26d06fa 0xc8444f84e3050a 0x2440de829f0c06))) (q (q (w 0x874131811f0b8e 0x1fc2b283650a3e 0xdf436482a1037e 0x13bc27986e50db6) (w 0x93415d82bd0c3e 0x9b417280fb0dce 0x108409386de80ff 0x47e1b281090b8e)) (q (w 0xaec15c81bf0156 0x13bc37240ab8542 0x3ec37380ab024b 0x9b403f891305ca) (w 0x6fc08f80948157 0x2ac11984ef0dca 0x93415d82b90542 0xb9413680fb0dce))))) (q (q (q (q (w 0x9a204ac07f1226 0x9e4101883d03ba 0xb940e080910642 0x2ae03f85ef04da) (w 0x197c06c80f510b5 0x205c36f81b10302 0xaec15e809705ce 0x3d6372834503c6)) (q (w 0x3d42e3829b0155 0x1b2411184ef0dca 0x9b407d86e7012a 0x1fc48985ef05ca) (w 0x48421086de812b 0x197c06c87c50212 0xaec15c83fd10b6 0x1fc48985ef04da))) (q (q (w 0x102c094822e8157 0x47e17280ab01eb 0x2194370837702d1 0x264045865f0c86) (w 0x9b407d86e7023e 0xfcc171807f0c0a 0x1fe17280ab0816 0xb9404a81ab0155)) (q (w 0x2ae27986da812b 0x25607d86e7012a 0x1fc30185db0b8d 0x25423b855d04da) (w 0x3ec37380ab05ca 0x1fe07d86e7024a 0x2564a9843f07a1 0x1ea203fc07f07e1)))) (q (q (q (w 0x5aa055c40b0366 0x3ee171840b07f2 0x11dc2ae85270d09 0x4fc1998614823f) (w 0x12a4191853d0a96 0x69423b855d03da 0x48624081950cda 0xc1c09f82f908e1)) (q (w 0x7ec100857301f6 0x15742be896b03ee 0x11dc3ad866d0902 0xeac3a440fb8242) (w 0x59c192835f02ae 0x47c1da41258aba 0x15cc09280090d4a 0x25ac0fb81fb0a72))) (q (q (w 0x1d6c240855d0afa 0x63407d812108ee 0x15742b9815a81f7 0x15cc09f82fd08ee) (w 0x47e07d855d08ee 0x47c2b983070eb1 0x1bfa08fc4770aba 0xd3a090c4e1060e)) (q (w 0xf84175412582ae 0xb6c18a813e824f 0x4a419a86308253 0x3ec090844f0926) (w 0x237c2a5826e8243 0x11dc2ae81270a56 0xb14093c46901f6 0x4940948915066a)))))))) (q (q (q (q (q (q (q (w 0x124c07d84770aba 0x24541a98468824b 0x49416584c10cf2 0x3ec23b855d0926) (w 0x130433c8468824b 0x802094c4770aba 0x4a4164857d04d6 0x1a1433c8543105e)) (q (w 0x157416382cb0982 0x494261812108ee 0xcf40934129823e 0x4a4092813f0682) (w 0x8ac00481c4824f 0x7ac12389a10e02 0x150c15586c50342 0xb144bf82fd05be))) (q (q (w 0x48407d84770aba 0x47c09281d70986 0x104c47a41218252 0x7e434a822b032e) (w 0x4fc19e844105ce 0x3dc23b855d05c6 0x130c07d8121024e 0x3de094811f024a)) (q (w 0x3dc24c84ab066d 0x4a4090812705c6 0x3ec08f812503ae 0x4fa07bc55d08ee) (w 0xc7430040fb8a8e 0x25241488328823f 0x43c278870f055a 0x97414d8531095a)))) (q (q (q (w 0x4963e1856a8243 0x1bf43a1809f0e79 0x78c280845b09fe 0xfd429b8330824f) (w 0x17fc232838d05ee 0x10e42ce859b0f86 0xf3c176412980fe 0x56e37682c70742)) (q (w 0xf0a0c0c6ff1249 0x39416a41958672 0x46407041a18232 0x1fc2bf836e81c3) (w 0xde01b8106834b 0x34c01b41bd8ca6 0x21dc0f9842d036e 0xde1d9855f0232))) (q (q (w 0x1dd40db84a9070d 0x194c03986f9041e 0x38433580df006e 0x10b421988770e42) (w 0x1c1c1d981190abe 0x10b422186c30342 0xde1d981190abe 0x7cc069815d0379)) (q (w 0x19ac0db84430e42 0x10b443b80370bea 0x6341d981190abe 0xa041048430806f) (w 0xe043c6809a80e7 0x2400282db10da 0x90c06582fb0232 0x72410781190846))))) (q (q (q (q (w 0xd6204dc1190ffe 0x14a44c78103060a 0x1c84045865302ba 0x108c0db84430486) (w 0x1f143358433084a 0x126c39c40e1849a 0xc2c239848f030a 0x1634081851f04a2)) (q (w 0x167c16883f30c36 0x172428d81330b3a 0xef4390410381be 0xdc002810302ba) (w 0xebc38380c50732 0x32c08c87c50cd6 0xe2c3ba41038ca6 0x40a0d0c08b0746))) (q (q (w 0xebc38380c501c2 0x4641d481a10196 0x10942118242818b 0x4440c283de81c3) (w 0xd842bd856705a2 0x61424e4103885e 0x6241af83df0606 0xc4c09f82f105b6)) (q (w 0x1fe42ec80e10206 0xe8c2c181830eea 0x314035806f00da 0x2e400481a10ca6) (w 0xe641a280370d16 0x1f1433580df0752 0xebc38380cb0232 0xdc36a822300fe)))) (q (q (q (w 0x344139818d0d86 0xe8c030886c806f 0x26c27f873880c3 0x1ffc2b18037002e) (w 0x13ec39f4037806e 0x5c08c8037041e 0xabc0c583ba806f 0xde01b806d8536)) (q (w 0x10b402f83a9027d 0x23aa037c563036e 0x26e47280170912 0x3dc3a840b9806e) (w 0x1fe40af40c58ffe 0x54c03681b481a3 0xe52070c41308d6 0x1d9c29e828702ae))) (q (q (w 0x104c471846f1016 0xe642aa85e481ef 0x1b54130831b043a 0x1bfc41a827b07e6) (w 0x1d1c2aa853b01e6 0x170438984330872 0x3ce2cf85ed0b3a 0x189426c816f0251)) (q (w 0x9042e984b70c22 0x1bfc3a3889d0656 0x261c1f983f707ea 0x1f0c2ff80f308c6) (w 0x239c2ce859b0fb6 0x37c39087130e5a 0x2482079c07f0e0e 0x40e083873b006a)))))) (q (q (q (q (q (w 0x2484114853f0495 0x1941bd899d0776 0x5c472810303e6 0x194c4a080d300da) (w 0x1c8405c80f302ba 0x19ac0c686c301c2 0x3941f640e18226 0x38607083b10812)) (q (w 0xb0a000c07f0001 0x1fc2e9410380fe 0x54e03f87c88253 0x120a0abc07f0b05) (w 0x1fc2b4415f80fe 0x68603f889882df 0x11220dac07f0661 0x1fc03c41bd80fe))) (q (q (w 0x1fe03f857e80f3 0x14ba0dfc0910c15 0x2401d41c1831a 0x7260c685988077) (w 0x1d8a0ebc29b077d 0xaa435341dd853a 0xc7c001858083d7 0x37c49688e683db)) (q (w 0x1fac06f875e83ef 0x7ee105886e83f3 0x15ec0c5847d062d 0x24418f811b0486) (w 0x1f3c026842a8403 0xc641de4203900e 0x6ce0d98936843b 0xc7c004820306b9)))) (q (q (q (w 0x1ae4213863e8407 0xc7c12142298d86 0xc7c3a7821c8457 0x9dc1538688843b) (w 0xd742ac883d0742 0x8ac2af831f0e9e 0x7b40d989528457 0x241158203009a)) (q (w 0xafc10e831f06ba 0x26c2026c31f0e9e 0x6dc1ae83390796 0x1d3c15f804d063e) (w 0x3e4082404d863e 0xbfc42281b3831a 0x23c00182ef0012 0xc0d941ed809a))) (q (q (w 0x6ce026808f0012 0x157a0ccc3050331 0x241c482bf076e 0x6640f981b28407) (w 0x8042238203058a 0x7b4026808f008e 0x66418081048367 0x111c10182db06b2)) (q (w 0x2400180f90366 0x11c100818d063e 0x60a023c04d011e 0xc055879704aa) (w 0x2ae100818d063e 0x11ec0ccc12f1045 0x5c00481c90156 0x180402680510402))))) (q (q (q (q (w 0x16da004c31f008e 0x11e03085c906c6 0x5a004c11b0011 0x10241f6404d8332) (w 0x186204802680a3 0x7ba055c0970409 0x6661bc84dd08ba 0xc542ae83790f52)) (q (w 0x72634688d08367 0x2fc2e084bb04c9 0x37c473839d0b3a 0x93439f81ab05ae) (w 0x7342b741ed8446 0x1b5c43841cd84fe 0x80640f851883df 0x1f8c15982150771))) (q (q (w 0x13d4305820388fa 0x13fc45881130bc2 0x1462102c833002e 0x264112815901ce) (w 0xb3a073c8b1040a 0x562102c2b308fa 0x5c2808781123a 0x182a102c20510be)) (q (w 0x44c10ec67d09e6 0x2362d9808d0126 0x1f8c23e848b0de5 0x23400b850111ca) (w 0x1712046c0e7040a 0x39e3f1847d0f3a 0x8ae329815d0cd5 0x11f43df818b1269)))) (q (q (q (w 0x8ac27a801702ba 0x5c0dd808d01ce 0x234073822b09ea 0x31c0348136811b) (w 0xec0e285d7118e 0x8440fe80d5101e 0x198414b857b056a 0x116c33480170a02)) (q (w 0x1a614e81b90536 0x1fcc1e980a50611 0x71406a824b118e 0xc15a821103fa) (w 0x6e40348005046e 0x19a428086610af6 0x63414b801708b6 0x1c9c14d829d07d6))) (q (q (w 0xe14d829d07d6 0x85425388c50459 0x193c22d865102f2 0x1614d801709fe) (w 0x1a6147828b1269 0x213c34c83090fe5 0x142c31384910fca 0x7643f940a58a1e)) (q (w 0x3541bc837f0506 0x144426e838681cf 0x24d406a80a501ce 0x1403482b50422) (w 0x574328864f0c8a 0x13d427f822b0006 0xa5c00b845b0a02 0x2342bd829b053a))))))) (q (q (q (q (q (q (w 0x16168890e8007 0x41a046c4770d49 0x12140c8417983e6 0x6ee3d282648323) (w 0x168209ac1350d85 0x71627c84390a42 0x17720fec20b06cd 0x14cc2d142158b86)) (q (w 0x8b61fd87588457 0x8be15a89411271 0x2a2119c4771341 0xf8c054c3270b2e) (w 0x100c235844308de 0x3b401d8172846f 0x90420481048483 0x1a42121c0350a8a))) (q (q (w 0xad4123c28b051e 0xad2125c2431396 0x10e4117424d9292 0x90c11b824b049a) (w 0x92e2a485a2845f 0x183448c81450dd9 0x154c22d84b30b46 0x10b414883730812)) (q (w 0x1c066886f0496 0xa3c0a583bb090a 0x8bc15a82910516 0x8be121818d0866) (w 0x51427683b902b5 0x168c27d86ed0c1a 0xdcc15980170af6 0xeec24280cd000e)))) (q (q (q (w 0xa44145828f0296 0x33615a8243031a 0x5341b981e9002d 0x88c2e187d30b1e) (w 0x19f20a2c10f104e 0x53403b86a5003a 0x1c241b9859d002e 0x63406c886f028a)) (q (w 0x16140878007090a 0x1cac0d7801680ef 0x14cc296855d03f6 0x16443178827115a) (w 0x15343d185fb0f42 0x5162c2810f090a 0x1dc0a2839900a1 0x252430b82470c3a))) (q (q (w 0xa3c0dc814b0776 0xad413d82910516 0x63400d822f019a 0x1464ae8243046e) (w 0xda203bc0ed1165 0xda2066c0d501ca 0x1dc06681770076 0x13d4474407781aa)) (q (w 0x144105801700ee 0x53c073884e80a3 0x1bc420582e3014a 0x13fc38e85011002) (w 0xa9414c801701aa 0xad40be817b0436 0xc11b80510516 0x1a03bc90300a2))))) (q (q (q (q (w 0x3a018c0ed0062 0x8dc02880e50076 0x24440ed895c814b 0x69c15a40cd8062) (w 0xb840a840e781fa 0x39c006806707ca 0x334052800f019e 0x14409d81410092)) (q (w 0xda2024c077046e 0xa3c01880cd814a 0x3a024c0770092 0xbea067c11b0232) (w 0x21bc067813906e2 0x203c07e81a70072 0x1441478031014a 0xe60248077046e))) (q (q (w 0xcc0108809027d 0xc4033814f01fe 0x4ec0a080cf01da 0x8dc02880490072) (w 0x3b4454403980ee 0x2941844049880e 0xe40db844b0092 0x4dc15289108073)) (q (w 0xc4147803903b6 0xa3c15a80cd00ee 0xc603b80cd0062 0x1e003800b001d) (w 0x10242a9824112c5 0xfbc010830a8017 0xec02a400f820a 0x154c0058007001e)))) (q (q (q (w 0xc406980770812 0x114a005c23700a2 0x3e060800d119a 0xa743c7808903dd) (w 0x860758087002e 0xc614e80610f1d 0xe6157812d101d 0x1e3c027800f02e6)) (q (w 0x3ac01081df053a 0x5d2007c00b0062 0x13c018800f0226 0x2c0ef829d0f1e) (w 0x3c479800a801f 0x13c0898172801f 0x860ef829d0f1e 0x8401c812d1019))) (q (q (w 0xa7415782b30f1e 0x8600581df01d6 0x842ca811703bd 0x2c14e878f001e) (w 0xf54054846a8017 0x1574046400f82d2 0xc60cf81708043 0x38a007c00f04bd)) (q (w 0xe60698983018e 0x8e011807b01f1 0x35c19c832f07d1 0x2dc01c802301fa) (w 0xd4005818d0162 0xa3c145872b0426 0x4c403281788047 0xa3c39580350046)))))) (q (q (q (w 0x8643ff40238516 0xc01182b50416 0x20408985a68047 0x24940024035853a) (w 0x7d406c82af051a 0x1c14395812300ae 0x75c0f5860d02b2 0x894316883301ea)) (q (w 0x13cc37b87750f26 0x1cfc1ba829d0286 0x9740c580350ca2 0x20cc004860c800b) (w 0xe6438894c806b 0x1c1201ac29d006a 0x24c416880d907ba 0x1834047818f02b2))) (w 0xffc00b88711066 0x1c441c685ff0bd2 0x44c14e8023006a 0x358e86))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1805962143481282566),(1,9664471073),(2,594281947474506544178021466171),(3,554651545608169674432371097633),(4,14698537099),(5,1761313),(6,98967590600851),(7,123709689618636),(11,1425454),(13,12214255649),(14,14161666199),(16,71032915243979706371031154),(17,128649974784033),(19,118761685377159),(21,131956832157786),(22,113260301795358),(24,3689605548510925873186),(26,76171219020294897103806552),(27,1080984320984899696),(28,132506856308926),(33,14564114486),(35,2620635682577669083426277507141292302430101518),(38,8486520207832595775662),(41,788223952765960331),(44,8892389113699008675954),(45,936862535705043083),(46,1540150),(47,75566534686541295816122483),(49,129208119894130),(52,103915124293648),(54,1433747),(55,71032472540144030553628787),(57,12550791337),(60,193132550029904561722414415878),(62,1843407),(63,963203790936997240536834424849),(65,8523251542751781724295),(74,8892389116448727548018),(77,16107921614),(78,126456051449903),(79,72846451641941376856604786),(80,123709890486416),(81,1058466323519627468),(83,16980344946),(85,968387731083411591),(86,132503365402654),(87,7896156836882275721362),(89,14020088496555383291949),(92,131956093378672),(93,26297162157915291007500302),(95,27506087995559712257204246),(97,14429708435),(98,1080987620258201714),(104,88864903232698229182488582),(112,1080944732324888602),(116,10603577374),(119,1040449725315375251),(121,39881383673105233027426440712324112410),(123,16107970674),(125,134703866249397),(129,1805998431794724936),(136,70729171047969565449502858),(137,1302675),(138,1040449172338335790),(143,8670956121173276180594),(144,39881261874648860827345508670005043222),(146,1878069771875745884),(147,9298244480723690864687),(148,1824012830304206920),(149,7010573492161367834766),(151,8670987648569691291822),(153,26599578134303431016497166),(154,8855274924974552252467),(159,14228750536),(167,14564384972),(169,1747451636638908488),(170,131953609793590),(171,1769933346462318598),(175,4317051569790144544820),(176,262473513392659557448776220682),(177,537320987417808517285672173590),(178,194620672491619),(179,91819019944070),(181,977397681265098894),(182,124804368777350),(183,15089702383366206349318),(184,3689605548510925881378),(191,1085494518890209394),(192,70730204200712142873960541),(193,15705333875),(196,12027736546106405347334),(197,1433769),(198,183),(199,932353987268829323),(200,9224430493829963284648),(202,1058462474557333643),(203,819750800968704134),(204,619042866094327575228334948466),(205,8671005642625087955083),(208,15053106169082507141192),(209,127008694264015),(210,389299645075102643614248539636182877913105),(212,12766061198457352970266),(213,15503909071),(214,71032915266509249380204658),(216,19109802617489906538005272892369387551),(217,72846451569883784362279026),(218,63140865388219903370051416335550390344),(219,14832853192),(221,17833500702891379806879758),(222,15052993577442018517068),(223,72543186917134474973069424),(224,12684951606),(225,1974497),(226,9298239996920775581789),(227,1053937981860438154),(228,72846267097939997529555142),(230,114859537981668596111482906),(231,1085484072322039984),(233,76473450479738993235148974),(235,11745468558),(236,1085495068377948360),(238,118208171458695),(245,70729023424472431600033934),(246,2676407966504769897223551953385382337935826970),(248,1753174),(249,1777868),(251,26297162157928485549760538),(252,8855491097759551512599),(254,8855446074958693130321),(256,512564606697691743051123376266),(257,16175128766),(258,113262449647758),(263,1058466323049865370),(266,129362073254210091618852890),(267,1085494517682217105),(270,1080977170065604742),(271,846849517572517510034774736902),(272,75566756115030772146692210),(274,113811198828691),(275,102816485367922),(276,871582331471045670604538036256),(277,1761397),(278,14430150770),(280,837769598330101906),(281,71032952232041246404968562),(282,34760233285634986286137366),(285,9224358440085692678298),(294,119858579963994),(295,11437499272096421175318),(297,76171219020334487576166574),(298,129207382007947),(299,708167596529302768272017711126),(300,1040445326866129038),(307,12618090910408166268950),(312,12765664863547799822362),(313,14698373298),(314,1085494517682274449),(324,35063091916325800731099158),(329,15101288655),(330,1135028616629305459),(337,8006855318471955570823),(338,187),(347,15772016754),(358,2028471242300489109506482273075206),(359,98967926202510),(361,3579060206902842753046),(364,4543799549293695357042302686322710),(366,1843345),(372,8523373161384681005198),(387,1058472920589369458),(390,2072827),(391,8892389116448727556303),(392,14362001441),(397,12617969311018801094687),(403,15101305032),(404,138553968631923),(415,98967590600871),(419,29319845736435318991872026),(420,1139543212648005808),(424,1974447),(426,262473514573395310948597170186),(437,1085496717511073962),(438,86441553801713007995387935),(441,1433745),(449,1013431425616298014),(451,1900748),(454,12987070831177367224352),(455,855780697968926855),(456,1085494517279621265),(457,1085496717175546061),(459,8892389109850986635378),(463,12470512453668838203410),(465,1058466322848104590),(466,981902930159935603),(467,120410819158130),(470,132506655105224),(476,1085494515870302376),(484,16175079643),(486,132505648332981),(495,26297162157928486757777430),(499,15033819232),(511,16174669983),(517,127008090284239),(518,132502895575070),(519,1745046),(520,131957100331066),(524,1974379),(538,127008023109836),(539,132506655056079),(543,8892389116448593272946),(554,57123921881760154756759566),(557,1425515),(559,118757189099655),(570,1058442130840871051),(571,129208120270962),(573,15436898419),(574,1556661),(579,14497071273),(580,15772377263),(587,1085494518957547689),(598,8855419042361449373723),(600,132506990731440),(615,26296202859679909463449614),(618,9224457533572756660429),(621,284752808613717738307371589654),(626,8458383812525527414428616496734239),(628,1080994218401956012),(629,1425511),(635,15705383118),(636,131956026753114),(638,581898014790542441863391010931),(646,1532018),(649,132506721960109),(650,69823399137573463825432678),(652,7637740263871517638790),(657,8043708259925788049435),(686,16846250098),(687,16846119026),(688,16980099186),(698,2072817),(699,284755831075917288663582760974),(706,837768498281513018),(709,15089887040847405711394),(710,3449143),(711,3514655),(712,3547451),(714,981902925864427635),(717,3383583),(721,1999063),(722,3547423),(725,3187015),(726,96217939001483),(729,16174792879),(733,3547447),(735,3350841),(736,3416379),(740,10551929453568162258958),(741,16175128801),(744,16980467902),(749,1040455772629491847),(752,1035908187906162790),(753,2048175),(756,3383639),(758,3449175),(759,3514711),(766,57426153395221053372055574),(770,3514721),(771,132506990731472),(773,1080944184179867760),(774,1053922586415644778),(777,1135011571246104700),(780,113808983597131),(785,69291141348954978553658156077862543386),(788,3383667),(789,8892168410377152192650),(793,8043618185727237677083),(796,132506654974128),(806,1017933926604423282),(811,1058472916428152946),(814,118211795402866),(824,104464276177035),(825,104576326557677776622018591),(830,927821796849270862),(831,2072735),(834,1126024165952209010),(841,1103500670391722134),(842,619041052373453176065584644234),(845,1139543212648169648),(846,8265082710607321956496),(848,127008090153127),(861,131957100593242),(871,12617900201),(875,15772139634),(884,120960977100914),(890,131956831895610),(895,16980312178),(896,75566202636138018593980530),(897,1085497268072161446),(902,981883686357368922),(906,131956630470770),(909,1035926881885814886),(915,16174620787),(917,1053941280395296874),(919,1080980472493310064),(922,131955221053470),(928,1058473471284396146),(930,15570739314),(933,16108011726),(936,16108011694),(939,8264979067335235330075),(941,8523413684433464967302),(942,8486484160886587252763),(943,131957100298294),(947,1712329),(952,75566534713553545852207242),(954,16108044518),(956,1040455773166624934),(961,1900759),(966,10671571094),(968,12818169886),(969,113811198828698),(973,1135039612953878697),(974,16174792873),(975,132506252411081),(976,3383643),(987,26599578080272879938953242),(988,26296202859679909463449626),(991,1433773),(992,1666450617101074482),(993,3416445),(1000,71032878391039350506381512),(1005,3416411),(1007,9224457533571548659885),(1013,131957100101662),(1014,126457662914590),(1015,128656686170142),(1023,16108044462),(1024,128657894260832),(1027,1080987070167130256),(1029,15101264077),(1037,1139543212648317098),(1041,15705358383),(1043,11585073225236054728730),(1045,12027628456416746266630),(1046,8892371099298955641000),(1049,113812205461639),(1052,972895730905194646),(1055,1049465171377447046),(1060,13892837515),(1063,1058460275534569670),(1073,132506722099345),(1078,1058466322915647686),(1080,15705161775),(1081,10551749296938616569873),(1088,127007620407462),(1093,16107815019),(1095,27808651491856696322809878),(1097,29319698112917294823981078),(1098,29319698112917294823981070),(1102,12765709902292852490266),(1105,1058466322915647623),(1112,113812205461643),(1115,15436726319),(1118,11437373169657520209951),(1119,1126003273486385306),(1125,127006881923171),(1136,623994324020014192669631045771),(1138,16107814959),(1139,10551929453568162258970),(1141,16108044494),(1143,15101263965),(1144,16174792849),(1145,1482911),(1146,15503917225),(1154,309514329630138465305336471574),(1156,76473450479738993033724076),(1161,3514715),(1162,75566571647587286204924108),(1167,14497259670),(1169,111829881506892948957519927),(1170,9298212975316300472413),(1173,104466088075322),(1181,16175005865),(1187,269902967976462551764787347462),(1190,16174792750),(1191,284753715345052498618726211606),(1192,16980467887),(1193,16175128792),(1196,118207567044691),(1206,1053946779094286442),(1207,131955221282874),(1210,1085496717980950733),(1212,131956832206944),(1214,1080990364205138054),(1219,29319845686869884500394006),(1224,579418507307323539471310340231),(1229,27808651527885493341773846),(1232,8560329705972183711912),(1238,15772377278),(1246,16175005897)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404288 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0xd2002c0050ffd 0x208a002c0050aea 0xac201ac3f312a6 0xee14e879d12da) (w 0xec108847d0e55 0x63a01dc29d0f3a 0x26430681eb0d42 0x1dd441982250f26)) (q (w 0xfcc01d87ff11d6 0x1612e829d000a 0x154424382490e55 0xa94369403b855e) (w 0xd4400b4005800a 0x13e41187750093 0x10242a984f70816 0x10cc053892480a3))) (q (q (w 0xdb42cd85ff08c6 0x1c1401182a50da6 0x19a40c686c100a2 0x49202ac711000a) (w 0xdb4482859d0a0e 0x1434369405781be 0x14cc39f874300ae 0x15440c089530dfe)) (q (w 0x1b04011805507e6 0x1c140028669031a 0x13e027871100a2 0x10cc492830d0c45) (w 0xdb4087899b0b3a 0x13c1ce82a50da6 0x1c1406f80230e22 0x19a40c686c100a2)))) (q (q (q (w 0x72c018404f800a 0x209c1328251047a 0x16742cf85c10b1a 0x1ca434388e70f72) (w 0x14438280df0046 0x1b4c11180050cd2 0x13a202ac18d0d82 0x15e40f083430aea)) (q (w 0x1540848291027a 0x13c226804f0ab2 0x94413e803080ab 0x1f0c2c68827039a) (w 0x1ee42ce859f0b82 0xc611180df11ce 0x16f413f80b30205 0x15b202bc25b02e2))) (q (q (w 0x15e02b823d047e 0x118c0cf83f507ee 0x16342ff824f04a2 0x16742cf859b0f86) (w 0xfd414440618446 0x442032c39b0a6a 0x6140f480170536 0x182400485bb04a2)) (q (w 0xfdc16984630dee 0x14438280df0046 0x14334818d0d82 0x1e2033c06b009e) (w 0x7a4009834d034a 0x16ec302825108ca 0x13203bc6370c6a 0x19441b987ff105a))))) (q (q (q (q (w 0x11941a681a50dee 0x67c12885b90c0a 0x60c0278057033a 0x1842e4807700ce) (w 0x194018810b021a 0x1b4c11180550e86 0x19a4028870501be 0x8c0c686c1000a)) (q (w 0x132018c6870e52 0x19441b987ff04a6 0x11941a681a50dee 0xc445e85b90c0a) (w 0x1ca434380610b92 0x1940c1804f0046 0x1b4c11180550e86 0x19a40c686c101be))) (q (q (w 0xc60288705000a 0x1d43288373002d 0x6f40a9816f00fe 0x8c394868707ee) (w 0x1b04028870501be 0x1360028669031a 0x119c17980150599 0x37c26d831b00af)) (q (w 0x17bc3dc84cf007a 0x88c45e85b90c0a 0x1ee42dc858f009a 0x1ca434388bd099e) (w 0x1b4c11180650046 0x19a40c686c101be 0x10f40288705000a 0x18602a87430062)))) (q (q (q (w 0x1b04011804d11cd 0x1c140028669031a 0xb3c10a404d80a2 0x5c0b782390536) (w 0x67c0f4801304b6 0x167c2c7858d04a2 0x1a1c0de85bf009a 0x1b4c11180650e52)) (q (w 0x19a40c686c101be 0x10f40288705000a 0x18402a87430062 0xd7c37b404d80d6) (w 0x119c168834b06c6 0x166c2f685ff07ba 0x19603580230b3e 0xa6c2d985af01a1))) (q (q (w 0x7a4009801702ae 0x4e2dc8251033e 0x181418d805707b9 0x42c08680130bde) (w 0x8c026806511ce 0x19a4028870501be 0x88c3948687000a 0x10f40c686c10da6)) (q (w 0x18402a87430062 0xf7417984668027 0x13621e81a1037a 0xfcc14d87bf0075) (w 0x640c383dd002e 0x1b04028870501be 0x660028669031a 0x209c13f827d0b15)))))) (q (q (q (q (q (w 0x67c026801902de 0x16342f685ff04a2 0x16742cf859b0b82 0xc403080130b92) (w 0x1b4c11180550e86 0x37c01187290d0e 0x63436080510e0a 0x4e15280050cd2)) (q (w 0x12c3958073038d 0x89c45f813d03aa 0x157c1398281023a 0x1b3c3df872a8033) (w 0x16ac41581f68063 0xbc40d0815302de 0x2bc306813f0022 0x10bc37b8399063e))) (q (q (w 0xc400b8501085a 0x4ec06a80d701a6 0x1c1401187290d0e 0x19a40c686c100a2) (w 0x10ec21e855f000a 0x4c21980190da6 0x1944734031809e 0x6841f9816f0266)) (q (w 0x4401982f1020a 0xc7c057860d027e 0x1bdc1cc83a7003a 0x1404374842d085e) (w 0x8c3948687002e 0x10cc2af870501be 0xa3c145872b0316 0x19a40c686c10062)))) (q (q (q (w 0x643698051000a 0xc602780130866 0x23ac3ba81931321 0x622019c29b0b66) (w 0x1edc17981530b56 0x140427f80351126 0x4401980170ffe 0x42408d81190c1a)) (q (w 0x10f421d80190062 0x1c1406f80230e52 0x19a40c686c100a2 0x10cc009804f000a) (w 0x1d0c00980a68023 0x1ffa008c4330022 0x178a00cc017006a 0xc602780130abe))) (q (q (w 0xb04018821f002d 0x42ec85e7073e 0xf400a80bd02ae 0x172447383db07ba) (w 0x18242ff85a50bd2 0x37c011868708c6 0x63436080510e0a 0x4c20b80050cd2)) (q (w 0x178c00c8011009e 0x602780130abe 0x183a002c22304a1 0x10e44cd40118252) (w 0x438f4013873a 0x663ab870a802b 0x253a002c0df0009 0x17fc114403181be))))) (q (q (q (q (w 0x34003403386e6 0x1b0c27886be800f 0x1d1c2778742801b 0xbc06580f8806b) (w 0x1de201dc1070202 0x1ac44a403d82ce 0x13604b81be8097 0x13e1bd805b0d29)) (q (w 0x1aca025c3630095 0x195c010405182aa 0x15623b864d074e 0x15e27780370c15) (w 0x251a022c04504c9 0x22742b580dd007e 0x18bc0a3814904ca 0x18a42d285911226))) (q (q (w 0xfe21c86210c3e 0x119423182f70369 0x9c1f9889480b7 0x25641c6402780d6) (w 0x166c3ed85ff083a 0x4fa030c4390b3a 0x19632e814f1072 0x10e44828619111d)) (q (w 0x23d426f833e80cf 0x1d0402c8307122a 0x128c03184770aba 0xeb4202895280b3) (w 0x24240e8834880c7 0x26f2039c1d31036 0x202c0074075880a 0x1f02007c1f10802)))) (q (q (q (w 0x7c420483ed0732 0x1b2c11180d901be 0xf60b6803c80ef 0x123420583fb0a29) (w 0x1760e0805c80f3 0x1c8203dc5cb01ed 0x8ca03fc6f109e6 0x132040c4a5092e)) (q (w 0x324010408781c2 0x7648f8685003a 0x63422d81ad0001 0x9940f282508003) (w 0x16742cf85c10b1a 0x140429186cb04ae 0x79c13240898286 0x13d40628720811b))) (q (q (w 0x9c02f408f802e 0x1cbc11d833b0212 0x941b188071102 0x5b427e88a3010a) (w 0xc7409780370e42 0x5c3ff84f50ac6 0x176c02b40278012 0x9c2448183002a)) (q (w 0x9e04d807d0012 0x1d1c21985570c45 0xe74009859d1336 0x213a02bc0df06da) (w 0xe9403c83f30096 0x7c420582e3086a 0x12b438986d500ae 0x1ffc27a87210d86))))))) (q (q (q (q (q (q (w 0x13bc0f6404b802e 0x54208875f021e 0x15e0c680270d76 0x7c413887a10065) (w 0x18cc363840b0872 0x254402186b90d6e 0x634013804b00ae 0x10e23e870c8067)) (q (w 0x37c02180130c25 0xbd400881648027 0x7dc0d8832d0782 0xe7401882d91336) (w 0x4c38580190e32 0x7c406f8121040e 0x88c25a829b03c6 0x123401981ab0023))) (q (q (w 0x15c4a88329068a 0x4e0c680270096 0xce3df847d0b09 0x254419480130536) (w 0x9c0c6804b00ae 0x8ac01f401380fa 0x88c08780db00ee 0x7f44c3403f8cf6)) (q (w 0x1bf4008803f0242 0x222c03f81c5068e 0x5c4a8818d00a2 0x13e408788eb11ca) (w 0x266c1f988ee8023 0x3c1ce80df0062 0x9c27c848d0022 0x2544194818d00a2)))) (q (q (q (w 0x4c47588e5002e 0x254a007c01312de 0x4618783930146 0x6340c1835104a5) (w 0xe4c1c340138aea 0x128c0098437004f 0x76402f4013801e 0x158c2a981f3082a)) (q (w 0x1d9c10c869c807f 0x10e25f86070962 0x3c43884a3007d 0xdaa01fc013002e) (w 0x95409f86390c56 0x158c02184290742 0xfc1e4807500c6 0x63400b89a110e2))) (q (q (w 0x4c00787270946 0x7c201fc00f06a2 0x88c04480df0f06 0x63428086cb0d66) (w 0x128c009803f0092 0x4bc3ff400f801e 0x4e2af85e30e2a 0x436184ad01e5)) (q (w 0x5c062808f09ea 0x60078013031a 0xf9c277808700cd 0x7e403e810f002a) (w 0x104400986bb0286 0x158436b8035031a 0xd600780010536 0x24427780e10c15))))) (q (q (q (q (w 0xfec17480150546 0xd40f8840b0346 0x1b5c35d8411021e 0x3c00980010536) (w 0x15742f180168003 0x401ac8eb11ca 0x5fc3954001801e 0x116c04f80150f36)) (q (w 0x128c3a28575031a 0xfe000800f06a2 0x1642ae82210129 0xfc1a8801710e2) (w 0x13f2000c00f0002 0x1c843058003010a 0x412007c4f5006e 0x7c012840f02d6))) (q (q (w 0x7e250875b0052 0x5c000800f0ffd 0xf7a004c2930012 0x3e06f80bb03d2) (w 0x18840f485bb0009 0x7c23989230aee 0x1c4c1ce800f05a2 0x13d436a8135095a)) (q (w 0x400d800b0622 0x260048017031a 0x82c103847d000d 0x1e14d82b30412) (w 0x24000801f8286 0x72c25c81608013 0x19cc020819f047a 0x534127882704ca)))) (q (q (q (w 0x16942dd85910fb6 0x8d42f885eb08fe 0x37c1f9816304ce 0x6c111800b0622) (w 0x1f40044025821e 0x5a014c8e50013 0x40a18029000e 0x9414a846a806f)) (q (w 0x23ac4d685d109f2 0xdc0048001031a 0x2601480170536 0xce14d818b0065) (w 0x2601480170012 0xa622d80231001 0x4600480010022 0x10b433e83c508bd))) (q (q (w 0x9542b1800b00de 0x2340a6403781ae 0x16e42da858f0b82 0x7a422a82b4807f) (w 0x10601f800503ca 0x17c09f80370212 0xc10c8391036e 0x37c2b180110de2)) (q (w 0x6c111800b0622 0xa400b8501031a 0x932008c0010012 0x37c0204037821e) (w 0x6c111800b0622 0x86401b8041831a 0x40048017042e 0x61446540378022)))))) (q (q (q (q (q (w 0x3c002857705a2 0x192c1ce803f00e2 0x37c001870b0032 0x6c111800b0622) (w 0x4400b8001031a 0xdc2918040801f 0x1404008800f0432 0x40048143002e)) (q (w 0x3e0008143000e 0x86428082750d95 0x5740038641002e 0x40a1800f0d9a) (w 0x1404024400f8012 0x7940f481ba8023 0x88c06f803f000a 0x1e7c193846a800b))) (q (q (w 0x1bbc2918005004a 0x50c00883c900fa 0x2c188818d0036 0x1600780090002) (w 0x1b2c2808033002d 0x16007800500fa 0x4a004c0230e3d 0xd5c3ad400f800a)) (q (w 0x63400e4011810a 0x962009c55d08ee 0x65409f87710022 0xea008c013009e) (w 0x1c041188021048a 0x12b402780e1060e 0x23c27a855d0006 0x63400b87150ffe)))) (q (q (q (w 0x14000800b0286 0x7fc029860a8033 0x384045820b0106 0x24087800309de) (w 0xadc14d86bb07ce 0x14000800f0032 0x202004c005006a 0x25d409f400f88ee)) (q (w 0x4a00cc47700aa 0x11dc26a813f087e 0x4014800f0aba 0x1640c68009000a) (w 0x634014800f0032 0x1c00480050002 0x24aa004c0010286 0xa4000400f8af6))) (q (q (w 0x2427a86d48027 0x10fc008401d802e 0x6402c8477031a 0x4c00e82190722) (w 0x19040078005031a 0x2400086cd02ba 0x574320800f0bc6 0x1ec00080090d9a)) (q (w 0x163ba8001800a 0x11f43df818b0e35 0x12243ae40098536 0xe8a007c0050002) (w 0x1d2c01580b9009a 0x424087800f09e2 0x22007c0050002 0x1b44be400989e2))))) (q (q (q (q (w 0x463a580d90156 0x19c03080e50099 0x243a38011028e 0x1d2c14d855711c2) (w 0xac14d857d12f2 0xcb402283548013 0x2fc4cd85c108fe 0x16741fa83f70362)) (q (w 0x37c4738031073a 0x12d4111800903e2 0xd140c6800d03c6 0x25e4244802b0e96) (w 0x1b5c0008005001e 0x43a880050536 0x50c0038750800b 0xd44002c0050002))) (q (q (w 0x2600a845b000f 0x22dc27f812f0eb9 0x1a2007c47b002e 0x18447882af10e6) (w 0x1c9c27f870f0e7a 0x168a008c0d9135a 0x13540a7813f0d26 0x15ec06c8075116e)) (q (w 0x3c06f81f10022 0x400b847b00e6 0x4600280070012 0x9442e081e504c9) (w 0x440a3803f0b3a 0x5c0048223001e 0x192007c001000e 0x37c0f888b70366)))) (q (q (q (w 0x4600b800101b2 0x22dc27f811f0eb9 0x11a009c1090002 0x1ac21783990866) (w 0x1d741d1831d041e 0x4c0f888b709fe 0x157400080170212 0x4e0048007001e)) (q (w 0xf3449d82110e35 0x13fc11681cf029e 0x1c00b88b70332 0x1400480010aba) (w 0x1f7c0c84019801e 0x28c1e6893b072e 0x57a00ec55d063a 0xfdc195805b04fa))) (q (q (w 0x10e448284e507ea 0x15d4093838d113a 0x1f0c3ed8505031a 0x51c2cd85ff0b3a) (w 0x640f8801d0e1e 0x22dc27f81990e4a 0x3c2ae80110026 0x2425a80050002)) (q (w 0x5c04e8007002e 0x3e000818d000e 0x1e38e800709d5 0x13aa007c001001e) (w 0xbf43e8401186a2 0xe14431875d10da 0x2c00188b709fe 0x3c004801f002e)))))))) (q (q (q (q (q (w 0xbba009c001000a 0xd7c05a82fd005e 0x193c10c838510c6 0x6a438740198016) (w 0x167443681c90fb6 0x21439e814d107e 0x218c00c869b00d6 0x22dc27f8219070a)) (q (w 0x7c00b80130006 0x14000815d0012 0x6c005831101be 0x4003818d001e) (w 0x1600086f50007 0x1400080110da1 0x1d2c03e80038006 0x70c00140018002))) (q (q (w 0x8040f540018002 0xe3c98099044a 0x1621b84a3004d 0x1e112819b0a31) (w 0x2600a84190fd5 0xa74001845b0029 0x19ac27a80e88007 0x13fc20680168017)) (q (w 0x400580050cce 0x19fc002c0010012 0xe3c47982ce8013 0x1d4404c800702b2) (w 0x4aa005c29d031a 0x2640eb832911e6 0x22c4305400f853a 0x5c27a81131066)))) (q (q (q (w 0x1b5c005829d001e 0xe3c0ac400b853a 0x63404c8007041a 0x44c2f04007853a) (w 0x13fc14e88b11066 0x1e0058007002e 0xf407880ef0f19 0x3e14e82e3031e)) (q (w 0x12f438180fb0771 0xe4c0cb85130a9e 0xca42be84a3105a 0xa7400786d7031a) (w 0x24005800707fe 0x1414e8833000a 0x1c4248002800f 0x6340064003800a))) (q (q (w 0x1744194805c800b 0x432d829d0dae 0x6343af8005031a 0x63400080ac800b) (w 0x16540ee4005800a 0x26001874a800f 0xc00488b71299 0x2414e87ec8013)) (q (w 0x812004c0030002 0x239400b821d0126 0x61408485fc8017 0x19c423a85ad01b2) (w 0x88c00b80c3043a 0x1cd4003896f11ca 0x4542d640078002 0x239400b81130016))))) (q (q (q (w 0x26b40008735000e 0x2410180030012 0x1e442808660800f 0xc0008007053a) (w 0x2600188ea800f 0xc01c400b800e 0x1fba005c00b000e 0x4003800b053a)) (q (w 0x2e36b80078006 0xc00580390012 0x2414e802c8013 0x140018001000e) (w 0x104c050846a8007 0x11ac3b38382800b 0x12003c41308de 0x4003400585ba))) (w 0x1528003000a 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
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
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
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
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h55 h76 h78 h96 h97 h111 h119 h123 h124
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u80 := (R u96 (R u78 (R u76 Z815 76) 78) 96)
  have u18 := Z883
  have u82 := Z884
  have u92 := (R u124 (R u96 (R u76 Z1439 76) 96) 124)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u61 := (R u63 (R u55 Z3238 55) 63)
  have u59 := (R u63 (R u55 Z3241 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u128 := (R u127 (R u124 (R u96 Z3297 96) 124) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2404288 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z1180 u119 119),(R u124 Z2255 124),Z3759⟩,⟨Z331,(R u96 (R u78 Z1529 78) 96),(R u34 (R u18 Z2560 18) 34),Z3998⟩,⟨(R (R (R u76 Z614 76) u80 80) u92 92),(R u98 Z1836 98),(R u63 (R u55 Z2826 55) 63),Z4117⟩,⟨(R u82 Z914 82),Z2044,Z3318,(R u82 Z914 82)⟩⟩,⟨⟨(R u65 Z118 65),Z1247,(R (R Z2302 u47 47) u61 61),Z3841⟩,⟨Z382,(R u127 Z1594 127),(R (R Z2646 u119 119) u123 123),Z4026⟩,⟨Z657,Z1894,Z2944,Z4137⟩,⟨(R u82 Z997 82),Z2091,Z3464,(R u82 Z997 82)⟩⟩,⟨⟨(R u1 Z207 1),(R u18 Z1306 18),Z2357,Z3902⟩,⟨(R u65 Z437 65),(R u34 Z1720 34),Z2734,Z4045⟩,⟨(R (R u78 Z723 78) u80 80),(R u98 Z1948 98),Z2997,Z4159⟩,⟨Z1065,(R u34 Z2128 34),Z3591,Z1065⟩⟩,⟨⟨Z277,(R (R Z1470 u31 31) u61 61),(R Z2457 u47 47),Z3969⟩,⟨(R u76 Z539 76),Z1782,Z2787,Z4085⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z2010 u111 111) u119 119),(R u127 Z3163 127),(R u18 (R u1 Z836 1) 18)⟩,⟨(R u82 Z1121 82),Z2198,Z3663,(R u82 Z1121 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u96 Z1213 96),(R u124 (R u76 Z2259 76) 124),Z3764⟩,⟨Z335,(R u78 Z1536 78),(R u98 (R u82 Z2586 82) 98),Z4008⟩,⟨Z618,(R u98 Z1840 98),Z2897,Z4121⟩,⟨Z940,Z2052,Z3327,Z940⟩⟩,⟨⟨(R u65 Z128 65),Z1271,(R Z2323 u111 111),Z3861⟩,⟨Z389,(R u127 Z1599 127),(R u124 Z2681 124),Z4030⟩,⟨Z670,Z1905,Z2958,Z4143⟩,⟨(R u82 Z1009 82),Z2097,Z3491,(R u82 Z1009 82)⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1332 82),Z2363,Z3908⟩,⟨(R u65 Z446 65),(R u98 Z1737 98),(R Z2748 u119 119),Z4051⟩,⟨(R (R Z748 u31 31) u47 47),(R u55 Z1964 55),Z3016,Z4166⟩,⟨Z1074,(R u98 Z2151 98),Z3620,Z1074⟩⟩,⟨⟨(R Z296 u66 66),Z1478,(R (R Z2482 u111 111) u128 128),Z3976⟩,⟨(R u76 Z544 76),Z1792,Z2802,Z4097⟩,⟨(R u82 (R u65 Z862 65) 82),Z2020,Z3177,(R u82 (R u65 Z862 65) 82)⟩,⟨(R u55 Z1148 55),(R (R Z2217 u111 111) u123 123),Z3716,(R u55 Z1148 55)⟩⟩⟩,⟨⟨⟨Z88,(R u96 Z1223 96),(R u76 Z2267 76),Z3816⟩,⟨Z342,(R u96 (R u78 Z1542 78) 96),Z2623,Z4016⟩,⟨Z638,Z1875,(R (R Z2906 u119 119) u128 128),Z4128⟩,⟨Z961,Z2056,Z3339,Z961⟩⟩,⟨⟨(R u76 Z175 76),Z1282,(R Z2328 u111 111),Z3874⟩,⟨(R Z400 u80 80),(R (R u96 (R Z1656 u80 80) 96) u128 128),Z2692,Z4036⟩,⟨(R u78 Z714 78),(R u34 Z1917 34),(R Z2964 u123 123),Z4147⟩,⟨Z1046,Z2106,Z3521,Z1046⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1367 u31 31) u59 59),(R u78 Z2368 78),Z3913⟩,⟨(R u65 Z452 65),Z1746,(R Z2752 u119 119),Z4059⟩,⟨Z767,(R u55 Z1974 55),(R (R u124 (R (R Z3120 u92 92) u123 123) 124) u128 128),Z767⟩,⟨(R u82 Z1103 82),(R u98 Z2158 98),Z3637,(R u82 Z1103 82)⟩⟩,⟨⟨Z308,Z1495,(R (R Z2487 u80 80) u128 128),Z3982⟩,⟨Z551,Z1799,(R u63 (R u55 Z2811 55) 63),Z4105⟩,⟨(R u18 (R Z900 u2 2) 18),Z2028,Z3220,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1160,(R (R Z2222 u111 111) u123 123),Z3724,Z1160⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u96 Z1228 96),Z2285,Z3833⟩,⟨Z346,(R u127 (R u96 Z1586 96) 127),(R (R Z2642 u119 119) u123 123),Z4022⟩,⟨(R u78 Z651 78),Z1886,Z2912,Z4133⟩,⟨Z966,Z2064,Z3399,Z966⟩⟩,⟨⟨(R u76 Z187 76),Z1288,Z2332,Z3881⟩,⟨Z406,(R u34 (R u1 Z1666 1) 34),(R u55 Z2713 55),Z4041⟩,⟨(R (R u78 Z719 78) u80 80),(R u98 Z1938 98),(R Z2991 u60 60),Z4154⟩,⟨Z1058,(R Z2115 u97 97),Z3578,Z1058⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1392 u92 92) u123 123),Z2376,Z3963⟩,⟨Z512,Z1777,Z2776,Z4064⟩,⟨(R (R Z775 u80 80) u111 111),(R (R Z2005 u111 111) u119 119),(R u127 Z3153 127),(R (R Z775 u80 80) u111 111)⟩,⟨(R u82 Z1113 82),(R (R Z2191 u47 47) u59 59),Z3644,(R u82 Z1113 82)⟩⟩,⟨⟨Z323,Z1499,(R Z2537 u97 97),Z3991⟩,⟨Z564,(R u98 Z1826 98),(R u63 (R u55 Z2820 55) 63),Z4110⟩,⟨(R u82 Z906 82),Z2040,(R Z3227 u128 128),(R u82 Z906 82)⟩,⟨Z1167,Z2250,Z3739,Z1167⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z1181 u119 119),(R u76 Z2256 76),Z3760⟩,⟨Z332,(R u96 Z1530 96),(R u34 (R u18 Z2561 18) 34),Z4000⟩,⟨(R (R u76 Z615 76) u92 92),(R u98 Z1837 98),(R u55 Z2829 55),Z4118⟩,⟨(R u82 (R Z916 u66 66) 82),Z2045,Z3319,(R u82 (R Z916 u66 66) 82)⟩⟩,⟨⟨(R u65 Z125 65),Z1248,Z2307,Z3847⟩,⟨Z383,(R u127 Z1595 127),(R u124 Z2678 124),Z4027⟩,⟨Z659,Z1898,Z2945,Z4138⟩,⟨(R u82 Z999 82),Z2093,Z3465,(R u82 Z999 82)⟩⟩,⟨⟨(R u1 Z212 1),(R u82 Z1319 82),(R u78 Z2359 78),Z3904⟩,⟨(R u65 Z440 65),(R u34 (R Z1729 u2 2) 34),Z2736,Z4046⟩,⟨Z724,(R u98 Z1950 98),(R u124 Z3003 124),Z4161⟩,⟨Z1069,(R u34 Z2131 34),Z3595,Z1069⟩⟩,⟨⟨(R u78 Z287 78),(R (R Z1471 u31 31) u61 61),(R (R Z2458 u47 47) u64 64),Z3970⟩,⟨(R u76 Z541 76),Z1789,Z2788,Z4091⟩,⟨(R u18 (R u1 Z838 1) 18),Z2011,(R u127 Z3164 127),(R u18 (R u1 Z838 1) 18)⟩,⟨Z1129,Z2200,Z3665,Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u96 Z1216 96),(R u124 Z2261 124),Z3767⟩,⟨Z336,(R u96 (R u78 Z1538 78) 96),(R u98 (R u82 Z2587 82) 98),Z4009⟩,⟨Z630,(R u98 Z1841 98),Z2898,Z4124⟩,⟨Z950,Z2053,Z3328,Z950⟩⟩,⟨⟨(R u65 Z129 65),Z1274,(R Z2324 u111 111),Z3866⟩,⟨Z391,(R u96 Z1634 96),(R u124 Z2682 124),Z4031⟩,⟨(R u78 Z702 78),(R u34 Z1906 34),(R Z2959 u123 123),Z4144⟩,⟨(R u82 Z1012 82),Z2100,Z3493,(R u82 Z1012 82)⟩⟩,⟨⟨(R u65 Z226 65),(R Z1337 u92 92),(R u78 Z2364 78),Z3909⟩,⟨(R u65 Z447 65),(R u98 Z1739 98),(R Z2749 u119 119),Z4053⟩,⟨(R (R Z749 u31 31) u47 47),Z1965,(R u124 Z3111 124),(R (R Z749 u31 31) u47 47)⟩,⟨(R u18 Z1081 18),(R u98 Z2152 98),Z3632,(R u18 Z1081 18)⟩⟩,⟨⟨Z300,Z1484,(R (R (R Z2484 u80 80) u111 111) u128 128),Z3977⟩,⟨(R u76 Z545 76),(R Z1794 u97 97),Z2804,Z4101⟩,⟨(R u82 (R u65 Z864 65) 82),Z2021,(R (R Z3198 u61 61) u64 64),(R u82 (R u65 Z864 65) 82)⟩,⟨Z1156,(R Z2218 u111 111),Z3718,Z1156⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u96 Z1225 96),(R u124 (R u76 Z2268 76) 124),Z3820⟩,⟨Z343,(R u78 Z1545 78),Z2630,Z4017⟩,⟨(R u78 Z645 78),Z1880,(R (R Z2907 u119 119) u128 128),Z4129⟩,⟨Z962,Z2059,Z3341,Z962⟩⟩,⟨⟨(R u76 Z176 76),Z1285,Z2329,Z3875⟩,⟨(R Z401 u80 80),(R (R u96 (R (R Z1657 u80 80) u92 92) 96) u128 128),Z2696,Z4038⟩,⟨(R u78 Z716 78),(R u98 Z1932 98),Z2965,Z4148⟩,⟨Z1051,Z2109,Z3525,Z1051⟩⟩,⟨⟨(R u65 Z233 65),Z1379,(R u78 Z2370 78),Z3914⟩,⟨(R u78 (R u76 Z486 76) 78),Z1751,Z2753,Z4060⟩,⟨(R (R Z772 u80 80) u111 111),Z1985,(R (R u124 (R (R Z3122 u92 92) u123 123) 124) u128 128),(R (R Z772 u80 80) u111 111)⟩,⟨(R u82 Z1107 82),(R u98 Z2160 98),Z3639,(R u82 Z1107 82)⟩⟩,⟨⟨Z309,Z1496,Z2488,Z3983⟩,⟨Z554,(R u34 Z1800 34),(R u63 (R u55 Z2814 55) 63),Z4107⟩,⟨(R u82 Z901 82),Z2029,(R Z3224 u128 128),(R u82 Z901 82)⟩,⟨Z1161,Z2223,Z3733,Z1161⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1231,(R (R Z2297 u47 47) u61 61),Z3835⟩,⟨Z347,(R u127 (R u96 Z1588 96) 127),(R Z2643 u119 119),Z4023⟩,⟨(R u78 Z653 78),Z1888,(R (R Z2933 u59 59) u61 61),Z4134⟩,⟨Z967,Z2067,Z3460,Z967⟩⟩,⟨⟨(R Z190 u66 66),(R u18 Z1297 18),Z2341,Z3899⟩,⟨(R u1 Z417 1),(R u34 (R u1 Z1668 1) 34),(R u55 Z2716 55),Z4042⟩,⟨(R (R u78 Z720 78) u80 80),(R u98 Z1942 98),(R u124 Z2992 124),Z4155⟩,⟨Z1059,(R Z2116 u97 97),Z3579,Z1059⟩⟩,⟨⟨Z244,(R (R (R Z1420 u12 12) u32 32) u60 60),Z2435,Z3964⟩,⟨Z524,Z1778,Z2781,Z4079⟩,⟨(R Z776 u111 111),(R Z2006 u111 111),(R u127 Z3154 127),(R Z776 u111 111)⟩,⟨(R u82 Z1114 82),(R (R Z2193 u47 47) u59 59),Z3649,(R u82 Z1114 82)⟩⟩,⟨⟨Z328,Z1500,(R Z2538 u97 97),Z3993⟩,⟨(R u76 Z593 76),(R u98 Z1827 98),(R u63 (R u55 Z2821 55) 63),Z4111⟩,⟨(R u82 Z907 82),Z2041,(R u127 Z3256 127),(R u82 Z907 82)⟩,⟨Z1172,(R u124 Z2252 124),Z3741,Z1172⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1182,(R u124 Z2257 124),Z3762⟩,⟨Z333,Z1533,(R u98 (R u82 Z2577 82) 98),Z4006⟩,⟨(R (R (R u76 Z616 76) u80 80) u92 92),(R u98 Z1838 98),Z2859,Z4119⟩,⟨Z917,Z2047,Z3321,Z917⟩⟩,⟨⟨(R u65 Z126 65),Z1265,Z2308,Z3848⟩,⟨Z385,(R u127 Z1597 127),Z2679,Z4028⟩,⟨Z663,(R Z1900 u97 97),Z2946,Z4141⟩,⟨(R u82 Z1000 82),Z2094,Z3467,(R u82 Z1000 82)⟩⟩,⟨⟨(R u1 Z213 1),(R u82 Z1322 82),Z2361,Z3906⟩,⟨(R u65 Z441 65),(R u98 Z1735 98),Z2746,Z4047⟩,⟨Z725,Z1958,(R u124 Z3004 124),Z4162⟩,⟨Z1070,(R u98 Z2145 98),Z3596,Z1070⟩⟩,⟨⟨(R u78 Z288 78),(R (R Z1473 u31 31) u61 61),(R (R Z2459 u47 47) u64 64),Z3974⟩,⟨(R u76 Z542 76),Z1790,Z2789,Z4093⟩,⟨(R u18 (R u1 Z840 1) 18),Z2016,(R u127 Z3165 127),(R u18 (R u1 Z840 1) 18)⟩,⟨(R u55 Z1142 55),Z2205,Z3670,(R u55 Z1142 55)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u96 Z1217 96),(R u76 Z2262 76),Z3769⟩,⟨Z340,(R u96 Z1539 96),Z2594,Z4010⟩,⟨Z632,Z1850,Z2901,Z4126⟩,⟨Z952,Z2054,Z3333,Z952⟩⟩,⟨⟨(R u65 Z130 65),Z1277,(R Z2325 u111 111),Z3868⟩,⟨Z395,(R (R u96 (R Z1654 u92 92) 96) u128 128),(R u124 Z2690 124),Z4033⟩,⟨(R u78 Z703 78),(R u34 Z1910 34),(R Z2960 u123 123),Z4145⟩,⟨Z1023,Z2102,Z3496,Z1023⟩⟩,⟨⟨(R u65 Z227 65),Z1341,(R u78 Z2365 78),Z3911⟩,⟨(R u65 Z449 65),(R u98 Z1740 98),(R Z2750 u119 119),Z4056⟩,⟨(R (R Z750 u31 31) u47 47),(R u55 Z1968 55),(R (R u124 (R Z3118 u123 123) 124) u128 128),(R (R Z750 u31 31) u47 47)⟩,⟨(R u18 Z1083 18),(R u98 Z2154 98),Z3633,(R u18 Z1083 18)⟩⟩,⟨⟨Z302,Z1487,(R (R (R Z2485 u80 80) u111 111) u128 128),Z3978⟩,⟨(R u76 Z547 76),(R Z1795 u97 97),Z2805,Z4103⟩,⟨(R u82 (R u65 Z866 65) 82),Z2025,(R (R Z3200 u61 61) u64 64),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1157,(R (R Z2219 u111 111) u123 123),Z3719,Z1157⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u96 Z1226 96),(R u124 (R u76 Z2269 76) 124),Z3823⟩,⟨Z344,(R u78 Z1546 78),Z2636,Z4018⟩,⟨(R u78 Z646 78),Z1881,(R (R Z2909 u119 119) u128 128),Z4130⟩,⟨Z963,Z2060,Z3385,Z963⟩⟩,⟨⟨(R u76 Z184 76),Z1286,Z2330,Z3878⟩,⟨(R Z404 u80 80),(R (R u96 (R (R Z1658 u80 80) u92 92) 96) u128 128),Z2700,Z4039⟩,⟨(R u78 Z717 78),(R u98 Z1936 98),Z2971,Z4152⟩,⟨Z1052,(R Z2112 u97 97),Z3574,Z1052⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1389 u92 92) u123 123),(R u78 Z2374 78),Z3915⟩,⟨(R u78 (R u76 Z497 76) 78),Z1754,Z2767,Z4061⟩,⟨(R (R Z773 u80 80) u111 111),Z1991,(R u127 Z3151 127),(R (R Z773 u80 80) u111 111)⟩,⟨(R u82 Z1108 82),(R u98 Z2163 98),Z3641,(R u82 Z1108 82)⟩⟩,⟨⟨Z317,Z1497,Z2511,Z3984⟩,⟨Z556,(R u34 Z1801 34),(R u63 (R u55 Z2815 55) 63),Z4108⟩,⟨(R u82 Z902 82),Z2031,(R Z3225 u128 128),(R u82 Z902 82)⟩,⟨Z1163,Z2224,Z3735,Z1163⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1235,(R (R Z2299 u47 47) u61 61),Z3837⟩,⟨Z377,(R u127 (R u96 Z1589 96) 127),(R Z2644 u123 123),Z4024⟩,⟨(R u78 Z654 78),Z1892,(R (R Z2935 u59 59) u61 61),Z4135⟩,⟨Z970,Z2076,Z3462,Z970⟩⟩,⟨⟨(R u1 Z205 1),(R u18 Z1299 18),Z2343,Z3900⟩,⟨(R u1 Z424 1),(R u34 (R u1 Z1669 1) 34),Z2731,Z4043⟩,⟨(R (R u78 Z721 78) u80 80),(R u98 Z1943 98),(R u124 Z2994 124),Z4157⟩,⟨Z1063,Z2117,Z3585,Z1063⟩⟩,⟨⟨Z247,Z1447,Z2448,Z3965⟩,⟨Z529,Z1779,Z2782,Z4081⟩,⟨Z786,(R (R Z2008 u111 111) u119 119),(R u127 Z3161 127),Z786⟩,⟨(R u82 Z1115 82),(R (R Z2195 u47 47) u59 59),Z3651,(R u82 Z1115 82)⟩⟩,⟨⟨Z329,Z1507,(R Z2539 u97 97),Z3994⟩,⟨(R (R (R u76 Z612 76) u80 80) u92 92),(R u98 Z1828 98),(R u63 (R u55 Z2823 55) 63),Z4113⟩,⟨(R u82 Z910 82),Z2042,(R (R u127 (R (R (R Z3263 u111 111) u119 119) u123 123) 127) u128 128),(R u82 Z910 82)⟩,⟨(R Z1177 u119 119),(R u76 Z2253 76),Z3756,(R Z1177 u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u96 Z1210 96),(R u76 Z2258 76),Z3763⟩,⟨Z334,Z1535,(R u98 (R u82 Z2583 82) 98),Z4007⟩,⟨(R (R (R u76 Z617 76) u80 80) u92 92),(R u98 Z1839 98),(R u55 Z2862 55),Z4120⟩,⟨Z934,Z2051,Z3323,Z934⟩⟩,⟨⟨(R u65 Z127 65),Z1268,Z2320,Z3854⟩,⟨Z386,(R u127 Z1598 127),Z2680,Z4029⟩,⟨Z664,(R Z1903 u97 97),Z2948,Z4142⟩,⟨(R u82 Z1008 82),Z2096,Z3488,(R u82 Z1008 82)⟩⟩,⟨⟨(R u65 Z221 65),(R u82 Z1323 82),(R u78 Z2362 78),Z3907⟩,⟨(R u65 Z443 65),(R u98 Z1736 98),(R Z2747 u119 119),Z4049⟩,⟨(R (R Z747 u31 31) u47 47),(R u55 Z1961 55),(R u124 Z3007 124),Z4164⟩,⟨Z1072,(R u98 Z2148 98),Z3613,Z1072⟩⟩,⟨⟨(R u78 Z293 78),Z1475,(R (R Z2460 u47 47) u64 64),Z3975⟩,⟨(R u76 Z543 76),Z1791,Z2793,Z4095⟩,⟨(R u82 (R u65 Z859 65) 82),Z2019,(R u127 Z3166 127),(R u82 (R u65 Z859 65) 82)⟩,⟨(R u55 Z1145 55),Z2211,Z3703,(R u55 Z1145 55)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u96 Z1222 96),(R u124 (R u76 Z2265 76) 124),Z3773⟩,⟨Z341,(R u96 (R u78 Z1540 78) 96),(R u55 Z2606 55),Z4012⟩,⟨Z634,Z1852,Z2904,Z4127⟩,⟨Z953,Z2055,Z3337,Z953⟩⟩,⟨⟨(R u76 Z172 76),Z1280,(R Z2326 u111 111),Z3873⟩,⟨Z398,(R (R u96 (R (R Z1655 u80 80) u92 92) 96) u128 128),(R u124 Z2691 124),Z4034⟩,⟨(R u78 Z705 78),(R u34 Z1911 34),(R Z2961 u123 123),Z4146⟩,⟨Z1038,Z2103,Z3500,Z1038⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1364 u31 31) u59 59),Z2367,Z3912⟩,⟨(R u65 Z450 65),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2751,Z4058⟩,⟨Z762,(R u55 Z1970 55),(R (R u124 (R (R Z3119 u92 92) u123 123) 124) u128 128),Z762⟩,⟨(R u18 Z1094 18),(R u98 Z2157 98),Z3635,(R u18 Z1094 18)⟩⟩,⟨⟨Z305,Z1490,(R (R (R Z2486 u80 80) u111 111) u128 128),Z3981⟩,⟨(R u76 Z548 76),(R Z1796 u97 97),(R u63 (R u55 Z2808 55) 63),Z4104⟩,⟨(R u18 Z894 18),Z2026,(R (R Z3201 u61 61) u64 64),(R u18 Z894 18)⟩,⟨Z1158,(R (R Z2221 u111 111) u123 123),Z3722,Z1158⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1227,Z2276,Z3830⟩,⟨Z345,(R u127 (R u96 Z1583 96) 127),(R (R Z2641 u119 119) u123 123),Z4020⟩,⟨(R u78 Z648 78),Z1882,(R (R Z2910 u119 119) u128 128),Z4132⟩,⟨Z964,Z2063,Z3395,Z964⟩⟩,⟨⟨(R u76 Z185 76),Z1287,Z2331,Z3879⟩,⟨(R Z405 u80 80),(R u34 (R u1 Z1663 1) 34),(R u55 Z2703 55),Z4040⟩,⟨(R (R u78 Z718 78) u80 80),(R u98 Z1937 98),(R Z2989 u60 60),Z4153⟩,⟨Z1053,(R Z2114 u97 97),Z3575,Z1053⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1390 u92 92) u123 123),(R u78 Z2375 78),Z3962⟩,⟨(R u78 (R u76 Z498 76) 78),Z1769,Z2773,Z4062⟩,⟨(R (R Z774 u80 80) u111 111),Z1997,(R u127 Z3152 127),(R (R Z774 u80 80) u111 111)⟩,⟨(R u82 Z1109 82),Z2170,Z3642,(R u82 Z1109 82)⟩⟩,⟨⟨Z320,Z1498,Z2525,Z3986⟩,⟨Z557,(R u34 Z1810 34),(R u63 (R u55 Z2817 55) 63),Z4109⟩,⟨(R u82 Z903 82),Z2039,(R Z3226 u128 128),(R u82 Z903 82)⟩,⟨Z1166,Z2228,Z3737,Z1166⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1236,(R (R Z2300 u47 47) u61 61),Z3840⟩,⟨Z380,(R u127 Z1592 127),(R (R Z2645 u119 119) u123 123),Z4025⟩,⟨Z656,Z1893,(R (R Z2938 u59 59) u61 61),Z4136⟩,⟨(R u18 Z972 18),Z2089,Z3463,(R u18 Z972 18)⟩⟩,⟨⟨(R u1 Z206 1),(R u18 Z1303 18),Z2356,Z3901⟩,⟨(R u65 Z434 65),(R u34 Z1719 34),Z2732,Z4044⟩,⟨(R u78 Z722 78),(R u98 Z1944 98),(R u124 Z2995 124),Z4158⟩,⟨Z1064,(R u34 Z2122 34),Z3587,Z1064⟩⟩,⟨⟨(R u78 Z275 78),Z1453,(R (R Z2456 u47 47) u64 64),Z3967⟩,⟨Z531,Z1780,Z2783,Z4083⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z2009 u111 111) u119 119),(R u127 Z3162 127),(R u18 (R u1 Z833 1) 18)⟩,⟨(R u82 Z1120 82),(R (R Z2196 u47 47) u59 59),Z3661,(R u82 Z1120 82)⟩⟩,⟨⟨Z330,Z1509,(R u34 (R u18 Z2551 18) 34),Z3996⟩,⟨(R (R u76 Z613 76) u80 80),(R u98 Z1829 98),(R u63 (R u55 Z2824 55) 63),Z4115⟩,⟨(R u82 Z912 82),Z2043,Z3317,(R u82 Z912 82)⟩,⟨(R Z1179 u119 119),Z2254,Z3758,(R Z1179 u119 119)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
