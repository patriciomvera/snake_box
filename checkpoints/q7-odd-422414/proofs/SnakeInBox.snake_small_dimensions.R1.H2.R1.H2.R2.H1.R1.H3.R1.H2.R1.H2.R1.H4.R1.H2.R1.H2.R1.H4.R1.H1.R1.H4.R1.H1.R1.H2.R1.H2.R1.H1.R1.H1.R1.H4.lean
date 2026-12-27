import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s2533055 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 983075) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 88521357631641) (lf 7047028745) (lf 1666395090623021106)) (node (node (lf 87420906365063) (lf 13825212494) (lf 87420906365063) (lf 87420906365063)) (lf 8560118009301034123400) (lf 62128917192783) (lf 3440927)) (node (lf 47830836387863) (lf 97318323159184) (lf 118211594469526) (lf 3277149)) (node (lf 120407060603027) (lf 1531963) (lf 2007269) (lf 117657945423896))) (node (node (node (lf 11208302727) (lf 11677925422) (lf 11208302727) (lf 11208302727)) (lf 434221) (lf 99740291179273090748661770) (lf 16443662517)) (node (node (lf 7600842271574514024582) (lf 14362280022) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 8633859947400709554314) (lf 63228026216531) (lf 3162419)) (node (lf 118208171548823) (lf 133603213598867) (lf 1794139) (lf 3285391)) (node (lf 8043618172539877081226) (lf 35738222026797) (lf 66528037642343) (lf 117658213859356))) (node (node (node (lf 5033287691) (lf 12482797626) (lf 5033287691) (lf 5033287691)) (lf 100617059377319) (lf 6241755211) (lf 16443482301)) (node (node (lf 3422724115) (lf 15704342629) (lf 3422724115) (lf 3422724115)) (lf 8707709976289488486540) (lf 1089990970954113170) (lf 3440961)) (node (lf 48932092846101) (lf 12685090997) (lf 53332555817045) (lf 3187075)) (node (lf 1288047087694594062) (lf 614467) (lf 129758144512170) (lf 113260301500446))) (node (node (node (lf 86321394720907) (lf 1876032) (lf 86321394720907) (lf 86321394720907)) (lf 3825606697) (lf 5436465223) (lf 3211529)) (node (node (lf 7748434236364146507923) (lf 16241328242) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1450033) (lf 9003002018649834406036) (lf 3260747)) (node (lf 32437673631771) (lf 101167352037526) (lf 1585320401323098144) (lf 9664462864)) (node (lf 18144022437905) (lf 127008023060679) (lf 843855) (lf 1335360)))) (node (node (node (node (lf 1204363) (lf 11677466670) (lf 1204363) (lf 1204363)) (lf 88521290514576) (lf 13490512009) (lf 133605898215603)) (node (node (lf 113810124972175) (lf 128656685744206) (lf 113810124972175) (lf 113810124972175)) (lf 102816082665643) (lf 53331750395921) (lf 3195173)) (node (lf 47832446984211) (lf 92484965266054652776169490) (lf 66526963769431) (lf 3473761)) (node (lf 102815008776339) (lf 1414162721943142426) (lf 6913024071) (lf 126454038577176))) (node (node (node (lf 11208417415) (lf 113261912113206) (lf 11208417415) (lf 11208417415)) (lf 1482915) (lf 129207314784459) (lf 66528305946681)) (node (node (lf 97316510998665) (lf 128657491050586) (lf 97316510998665) (lf 97316510998665)) (lf 7315234859) (lf 133605092925651) (lf 3408183)) (node (lf 100615985488019) (lf 8929061900174174208146) (lf 1558296054712582170) (lf 3424627)) (node (lf 85837127663781805736280076) (lf 103916399665309) (lf 66528037642281) (lf 126454307012636))) (node (node (node (lf 9597722763) (lf 12483035194) (lf 9597722763) (lf 9597722763)) (lf 127005875314855) (lf 7315628109) (lf 3187075)) (node (node (lf 3422773267) (lf 16242221170) (lf 3422773267) (lf 3422773267)) (lf 3288719399) (lf 5973385237) (lf 3547567)) (node (lf 84122774184073) (lf 16443220149) (lf 53332555702301) (lf 83572547584016)) (node (lf 87421577519247) (lf 11953940565911115726914) (lf 13429720636300764741676) (lf 15369224222))) (node (node (node (lf 1171471) (lf 16241279040) (lf 1171471) (lf 1171471)) (lf 7046766601) (lf 5302181903) (lf 3277077)) (node (lf 117108257235091) (lf 62126769446959) (lf 12617969311018801217558) (lf 3244369)) (node (lf 50031738724379) (lf 35737953558569) (lf 106993846205060452603936802) (lf 9664593936)) (node (lf 53328528793617) (lf 127007486173319) (lf 7584194665) (lf 14362001443)))) (node (node (node (node (lf 1105927) (lf 119858445107246) (lf 1105927) (lf 1105927)) (lf 352291) (lf 15638143177) (lf 1099011914909499570)) (node (node (lf 113811198697611) (lf 119861129461846) (lf 113811198697611) (lf 113811198697611)) (lf 129205167038635) (lf 101553901283135817486237712) (lf 3326245)) (node (lf 47832446984199) (lf 100617462112403) (lf 66526963769417) (lf 3162467)) (node (lf 120409073901723) (lf 102816351084699) (lf 127008828350631) (lf 10201530392))) (node (node (node (lf 9740205152083120300038) (lf 12214640694) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 1482925) (lf 120410416439435) (lf 1693419987324829752)) (node (node (lf 114910844690577) (lf 1876064) (lf 114910844690577) (lf 114910844690577)) (lf 11879686315) (lf 133604958691475) (lf 3359035)) (node (lf 118208171532423) (lf 3825639445) (lf 121510733373595) (lf 3309941)) (node (lf 6936696433977169445004) (lf 12685107357) (lf 128108407095464) (lf 10469965852))) (node (node (node (lf 10403045515) (lf 12483166266) (lf 10403045515) (lf 10403045515)) (lf 127005338427527) (lf 13758980237) (lf 3318163)) (node (node (lf 12013707411) (lf 15435956326) (lf 12013707411) (lf 12013707411)) (lf 97318524510375) (lf 14564368595) (lf 3260741)) (node (lf 119309428072601) (lf 1396146674501828630) (lf 14832853197) (lf 95667175669776)) (node (lf 87971601793166) (lf 1745101) (lf 1067481769849749676) (lf 133051511095326))) (node (node (node (lf 43432789811215) (lf 14630469699) (lf 43432789811215) (lf 43432789811215)) (lf 11342766217) (lf 113813078204559) (lf 3424537)) (node (lf 117108525703317) (lf 35737416572945) (lf 119311441748167) (lf 3424599)) (node (lf 50031738740763) (lf 35737953542169) (lf 1089999767986790562) (lf 86871619387416)) (node (lf 53328528777241) (lf 1035945575462789254) (lf 7583965233) (lf 1335392)))) (node (node (node (node (lf 2617434119) (lf 126455514972206) (lf 2617434119) (lf 2617434119)) (lf 1400995) (lf 1663051) (lf 66528306159669)) (node (node (lf 113811198828687) (lf 126458199326806) (lf 113811198828687) (lf 113811198828687)) (lf 129204361715851) (lf 114912656949392) (lf 3408169)) (node (lf 100615582834835) (lf 133602810945683) (lf 119311374647496) (lf 3359079)) (node (lf 8043492070650799079562) (lf 103366643761306) (lf 1044962122311188646) (lf 100066027552796))) (node (node (node (lf 110511187435657) (lf 12214730806) (lf 110511187435657) (lf 110511187435657)) (lf 1368103) (lf 1053955576194228362) (lf 2007229)) (node (node (lf 7674638256168252850312) (lf 16241279072) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12685025453) (lf 133605361344659) (lf 3522875)) (node (lf 7895918115861830975622) (lf 12416622771) (lf 120960977551514) (lf 3424633)) (node (lf 8117414155484147122316) (lf 1441187618913452064) (lf 130307900334251) (lf 100066161770526))) (node (node (node (lf 13624369291) (lf 14362001472) (lf 13624369291) (lf 13624369291)) (lf 8486322021408760414342) (lf 15906611405) (lf 3482023)) (node (node (lf 14161207443) (lf 133056611369066) (lf 14161207443) (lf 14161207443)) (lf 96768768688294) (lf 14832836821) (lf 3211591)) (node (lf 7969822186296669536392) (lf 101717107859607) (lf 14832738461) (lf 9664225296)) (node (lf 18144022470681) (lf 98531217785703672605851654) (lf 925743) (lf 12214255651))) (node (node (node (lf 43433863667727) (lf 917571) (lf 43433863667727) (lf 43433863667727)) (lf 15637815465) (lf 114363102445710) (lf 3490077)) (node (lf 17044108140563) (lf 97318524493969) (lf 118761685926086) (lf 3391835)) (node (lf 87421711769739) (lf 101717107974297) (lf 958565) (lf 102264782405656)) (node (lf 35736342700049) (lf 4899528713) (lf 63228563054643) (lf 15704809578))))) (node (node (node (node (node (lf 1138823) (lf 1335416) (lf 1138823) (lf 1138823)) (lf 88521357631633) (lf 14027399367) (lf 134706483716307)) (node (node (lf 96216999387271) (lf 13825253454) (lf 96216999387271) (lf 96216999387271)) (lf 1400875) (lf 53331750412305) (lf 3490079)) (node (lf 47832447000599) (lf 1466419) (lf 1777753) (lf 3318163)) (node (lf 102814874558603) (lf 1414163272303001642) (lf 1892455) (lf 119856968712216))) (node (node (node (lf 10134610055) (lf 102266795671606) (lf 10134610055) (lf 10134610055)) (lf 10773348927599370633250) (lf 120410416455883) (lf 16443416757)) (node (node (lf 1187857) (lf 14630518874) (lf 1187857) (lf 1187857)) (lf 8633913990596238000266) (lf 102157552558725185994768402) (lf 3277107)) (node (lf 100615582834823) (lf 6863008549520194945170) (lf 50033349713947) (lf 3457393)) (node (lf 1286173) (lf 35738222026781) (lf 66527500755017) (lf 119857237147676))) (node (node (node (lf 2885902347) (lf 113262180548666) (lf 2885902347) (lf 2885902347)) (lf 96218610196615) (lf 5167996941) (lf 15906611389)) (node (node (lf 5570207763) (lf 15705350250) (lf 5570207763) (lf 5570207763)) (lf 1433647) (lf 1744981) (lf 3473729)) (node (lf 84628054252200188107210772) (lf 12416622741) (lf 53332555817037) (lf 3219847)) (node (lf 1288047087694561294) (lf 680003) (lf 129758144315562) (lf 117658348077086))) (node (node (node (lf 95118293082253) (lf 15435874368) (lf 95118293082253) (lf 95118293082253)) (lf 3288670217) (lf 5436465167) (lf 3457297)) (node (lf 10182981059645284720658) (lf 35737416622125) (lf 1761367) (lf 3342667)) (node (lf 50029859676187) (lf 100617260679318) (lf 1585320401323032608) (lf 15369109520)) (node (lf 35736342749209) (lf 118210990497927) (lf 843823) (lf 1335363)))) (node (node (node (node (lf 1335435) (lf 11677491246) (lf 1335435) (lf 1335435)) (lf 88521290481808) (lf 14564335817) (lf 134156727894226)) (node (node (lf 113811198713999) (lf 13825343566) (lf 113811198713999) (lf 113811198713999)) (lf 96218878664843) (lf 62128917192777) (lf 3227941)) (node (lf 30238650327047) (lf 92487031301390908245950482) (lf 53332287348761) (lf 3490145)) (node (lf 120407194820755) (lf 103916399648939) (lf 6912794663) (lf 128653061865496))) (node (node (node (lf 13355901063) (lf 117659958689846) (lf 13355901063) (lf 13355901063)) (lf 1417385) (lf 120410282221707) (lf 1693419988130267224)) (node (node (lf 114910844559501) (lf 14630649946) (lf 114910844559501) (lf 114910844559501)) (lf 4094042157) (lf 118211795902611) (lf 3424567)) (node (lf 118208171532435) (lf 1482805) (lf 1558295504352788506) (lf 3506547)) (node (lf 103914386186389) (lf 12685107381) (lf 108807456308923179341512744) (lf 128653330300956))) (node (node (node (lf 10403029131) (lf 15369453626) (lf 10403029131) (lf 10403029131)) (lf 127004935774343) (lf 14027432139) (lf 3195139)) (node (node (lf 5570453523) (lf 983141) (lf 5570453523) (lf 5570453523)) (lf 3288719375) (lf 7852499029) (lf 3178821)) (node (lf 119307817394325) (lf 16443154581) (lf 12839366271999003951132) (lf 85771570872336)) (node (lf 720663361889681550) (lf 1679561) (lf 15906726093) (lf 126454441230366))) (node (node (node (lf 17043571204107) (lf 983104) (lf 17043571204107) (lf 17043571204107)) (lf 89464347826477860678582280) (lf 12322785372643846045710) (lf 3293461)) (node (lf 99516339626131) (lf 62125695688721) (lf 1540279456911474710) (lf 3342675)) (node (lf 32437673615379) (lf 35737953558553) (lf 133606435250403) (lf 133050571571216)) (node (lf 53330676293663) (lf 127008023044231) (lf 7584194641) (lf 14362632278)))) (node (node (node (node (lf 1006706695) (lf 11677728814) (lf 1006706695) (lf 1006706695)) (lf 417827) (lf 14564270217) (lf 133605831098546)) (node (node (lf 96217938911367) (lf 14362083414) (lf 96217938911367) (lf 96217938911367)) (lf 129204227498123) (lf 114912858316945) (lf 3162407)) (node (lf 84022336846697872777953286) (lf 133602945179827) (lf 66526963769369) (lf 3260771)) (node (lf 120409073868947) (lf 846779546229620890) (lf 127558852821190) (lf 86871887822876))) (node (node (node (lf 84122371432583) (lf 15369420854) (lf 84122371432583) (lf 84122371432583)) (lf 1876141) (lf 129206509461643) (lf 13872496542763149099064)) (node (node (lf 6493974569610265067656) (lf 15435874400) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12684992683) (lf 133605361377491) (lf 3391803)) (node (lf 118209782210711) (lf 4094074901) (lf 120410684874907) (lf 3342709)) (node (lf 8117288054694580748428) (lf 12685058205) (lf 1925227) (lf 10603487262))) (node (node (node (lf 11476787339) (lf 12483231802) (lf 11476787339) (lf 11476787339)) (lf 127005875298439) (lf 14832771277) (lf 3326211)) (node (node (lf 14161191059) (lf 133056342933606) (lf 14161191059) (lf 14161191059)) (lf 97318524477583) (lf 14832804051) (lf 3293509)) (node (lf 6789122479188201341064) (lf 1396146674501730326) (lf 121510733389981) (lf 100065222246416)) (node (lf 87971601760398) (lf 125358554317000) (lf 925803) (lf 10604183582))) (node (node (node (lf 25840603750411) (lf 786499) (lf 25840603750411) (lf 25840603750411)) (lf 15637749927) (lf 114363102478534) (lf 3522841)) (node (lf 954862087250813074) (lf 62126769446953) (lf 119311441748119) (lf 3490135)) (node (lf 50031738707987) (lf 66524816023605) (lf 827491) (lf 10939990040)) (node (lf 35736342732817) (lf 1646665) (lf 13577312604388730732592) (lf 15435874339)))) (node (node (node (node (lf 4764917767) (lf 128654538260526) (lf 4764917767) (lf 4764917767)) (lf 1466531) (lf 50033081294923) (lf 13724904574675183108148)) (node (node (lf 6420178585566483398790) (lf 128657222615126) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 129205167022219) (lf 1728595) (lf 3244331)) (node (lf 118207768879251) (lf 102816619585683) (lf 119311374647448) (lf 3211625)) (node (lf 8043618172539944263826) (lf 102816283967642) (lf 127558852591782) (lf 102265050841116))) (node (node (node (lf 900812294115631238) (lf 133053121708086) (lf 900812294115631238) (lf 900812294115631238)) (lf 56628540153895) (lf 1053962173263995018) (lf 1941725)) (node (node (lf 7674638256168252833928) (lf 983136) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 15906250925) (lf 981902380739747986) (lf 3326269)) (node (lf 7896026202252887867526) (lf 12685058227) (lf 990912328639266970) (lf 3449251)) (node (lf 8117414157133615890572) (lf 1441187618913386528) (lf 130307900137643) (lf 102265185058846))) (node (node (node (lf 13624500363) (lf 14630469696) (lf 13624500363) (lf 13624500363)) (lf 8486322024707295297670) (lf 8707854109071898132620) (lf 3514795)) (node (node (lf 12013756563) (lf 15704457322) (lf 12013756563) (lf 12013756563)) (lf 96768768688270) (lf 16443449557) (lf 3260743)) (node (lf 7969822190145161576584) (lf 100617327796375) (lf 53332555800657) (lf 113259361976336)) (node (lf 18144022470673) (lf 118211393167559) (lf 876647) (lf 12215148598))) (node (node (node (lf 87420906365067) (lf 983107) (lf 87420906365067) (lf 87420906365067)) (lf 12416524425) (lf 113813011087502) (lf 3522845)) (node (lf 30238247673875) (lf 97318457409704) (lf 972895731106496662) (lf 3440987)) (node (lf 102815008792731) (lf 101717107875993) (lf 1876195) (lf 10201071640)) (node (lf 53328528744465) (lf 5973352521) (lf 1666395641519816786) (lf 917539))))) (node (node (node (node (node (lf 1204359) (lf 100067235512366) (lf 1204359) (lf 1204359)) (lf 88521357598865) (lf 14564270279) (lf 134706483716275)) (node (node (lf 113809185431687) (lf 15369617486) (lf 113809185431687) (lf 113809185431687)) (lf 58827831894059) (lf 62127843434513) (lf 3522847)) (node (lf 30238650327059) (lf 32439284441139) (lf 53332287348821) (lf 3375457)) (node (lf 120407060603019) (lf 1414163272303001626) (lf 7047274567) (lf 10201333784))) (node (node (node (lf 11208351879) (lf 12214337590) (lf 11208351879) (lf 11208351879)) (lf 1384611) (lf 129206509478091) (lf 1103514964915290292)) (node (node (lf 44533509398537) (lf 15369715802) (lf 44533509398537) (lf 44533509398537)) (lf 1417261) (lf 102158438002440724053245970) (lf 3326259)) (node (lf 118207768879239) (lf 8929061901273753084066) (lf 1558296054712647754) (lf 3359091)) (node (lf 51131384569883) (lf 35738221912093) (lf 66527500754985) (lf 10469769244))) (node (node (node (lf 5033385995) (lf 117660227125306) (lf 5033385995) (lf 5033385995)) (lf 127005338443943) (lf 6241787981) (lf 134156258083004)) (node (node (lf 1812127763) (lf 917605) (lf 1812127763) (lf 1812127763)) (lf 3288719403) (lf 7852433491) (lf 3506497)) (node (lf 84628054252200188107210760) (lf 16443187381) (lf 53332555816989) (lf 3416479)) (node (lf 1288046537603203086) (lf 811075) (lf 129207784521898) (lf 119857371365406))) (node (node (node (lf 112710479126669) (lf 15704342592) (lf 112710479126669) (lf 112710479126669)) (lf 7046832169) (lf 5302214727) (lf 3522833)) (node (lf 10182981059645553156114) (lf 35737416622121) (lf 48934106587159) (lf 3359055)) (node (lf 32437539397643) (lf 1515577) (lf 1585320401054597152) (lf 126453501706256)) (node (lf 53328528793625) (lf 127008023109831) (lf 647215) (lf 13825064995)))) (node (node (node (node (lf 1335443) (lf 113261375242286) (lf 1335443) (lf 1335443)) (lf 88521156264080) (lf 15638077641) (lf 134156727894194)) (node (node (lf 96217938911371) (lf 133054732320846) (lf 96217938911371) (lf 96217938911371)) (lf 129204361732267) (lf 53331750363153) (lf 3260709)) (node (lf 47830836371463) (lf 92487031319405306755432466) (lf 66526426882073) (lf 3514795)) (node (lf 102815008776331) (lf 103916399648923) (lf 13208337187768711561254) (lf 10201464856))) (node (node (node (lf 13356032135) (lf 119858981978166) (lf 13356032135) (lf 13356032135)) (lf 1482921) (lf 129206375243915) (lf 1693419988130267192)) (node (node (lf 114909770817673) (lf 14630715482) (lf 114909770817673) (lf 114909770817673)) (lf 3288702989) (lf 133605361361107) (lf 3506487)) (node (lf 118209782145171) (lf 7852171315) (lf 121510733439179) (lf 3539315)) (node (lf 121506572230797) (lf 103916399599773) (lf 128108541542600) (lf 10469900316))) (node (node (node (lf 11476770955) (lf 126456320278586) (lf 11476770955) (lf 11476770955)) (lf 100617059360903) (lf 14832738507) (lf 3285391)) (node (node (lf 10134659219) (lf 1876088) (lf 10134659219) (lf 10134659219)) (lf 3154468879) (lf 6241820693) (lf 3195205)) (node (lf 119307280490633) (lf 1499191) (lf 14832853205) (lf 86871082516496)) (node (lf 720663361889681550) (lf 1745097) (lf 15906726061) (lf 128653464518686))) (node (node (node (lf 17043571204103) (lf 13825065027) (lf 17043571204103) (lf 17043571204103)) (lf 11879653543) (lf 114912858300615) (lf 3277079)) (node (lf 117108525670547) (lf 35737416605713) (lf 1540279456911376406) (lf 3359063)) (node (lf 32437673615371) (lf 66524816023607) (lf 1053968771944571042) (lf 9664659472)) (node (lf 18143888220177) (lf 963883583378350214) (lf 7584161873) (lf 14631067738)))) (node (node (node (node (lf 1543626759) (lf 11677769774) (lf 1543626759) (lf 1543626759)) (lf 811043) (lf 15638012041) (lf 2007157)) (node (node (lf 113810124955783) (lf 14362124374) (lf 113810124955783) (lf 113810124955783)) (lf 102816082649227) (lf 114912858284177) (lf 3309863)) (node (lf 84023517438318590189256710) (lf 102816485367955) (lf 119311441764505) (lf 3309923)) (node (lf 120409073868939) (lf 103366643826858) (lf 127558852821158) (lf 10940022812))) (node (node (node (lf 92919001325703) (lf 126456051843126) (lf 92919001325703) (lf 92919001325703)) (lf 1876149) (lf 129207314768011) (lf 2007277)) (node (node (lf 7674566190327676371080) (lf 15704342624) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 11611234445) (lf 120410953375891) (lf 3440955)) (node (lf 118209782145159) (lf 7852236853) (lf 120960977617098) (lf 3252619)) (node (lf 8117414157133615939732) (lf 12684992669) (lf 7181459531) (lf 10940039198))) (node (node (node (lf 13624270987) (lf 548928) (lf 13624270987) (lf 13624270987)) (lf 6715398561535624495238) (lf 15906513101) (lf 3350935)) (node (node (lf 10403111059) (lf 15436021862) (lf 10403111059) (lf 10403111059)) (lf 96218744414351) (lf 16443416787) (lf 3342661)) (node (lf 7969714099905612644488) (lf 1396146124410372118) (lf 14832853149) (lf 102264245534736)) (node (lf 87421510402190) (lf 1630279) (lf 925799) (lf 11677319203))) (node (node (node (lf 43432789794827) (lf 15435874371) (lf 43432789794827) (lf 43432789794827)) (lf 12416589993) (lf 936862535504150670) (lf 3375389)) (node (lf 954862087519248530) (lf 62126769446929) (lf 119311441649815) (lf 3539287)) (node (lf 50031738707979) (lf 66524816023593) (lf 860261) (lf 95667712540696)) (node (lf 53328528777233) (lf 5436416071) (lf 1990771) (lf 15436374118)))) (node (node (node (node (lf 9597689991) (lf 11677859886) (lf 9597689991) (lf 9597689991)) (lf 1859747) (lf 58829979639883) (lf 13724918087123332661300)) (node (node (lf 7600770206283894702214) (lf 14362214486) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 6862972516324592599178) (lf 50033618231379) (lf 3309867)) (node (lf 87421443301511) (lf 133603213631667) (lf 119311374549144) (lf 3309933)) (node (lf 8043618172539944263818) (lf 1548349) (lf 127008761233574) (lf 10469507100))) (node (node (node (lf 5033271307) (lf 12214796342) (lf 5033271307) (lf 5033271307)) (lf 56628540203047) (lf 1679437) (lf 1941693)) (node (node (lf 1204243) (lf 15435874405) (lf 1204243) (lf 1204243)) (lf 12684992653) (lf 1089988771796639890) (lf 3350935)) (node (lf 7896026205551422750854) (lf 12148170901) (lf 120410617757850) (lf 3506553)) (node (lf 1302559) (lf 1441187618644951072) (lf 129207851638955) (lf 10603724830))) (node (node (node (lf 7453250302387237781643) (lf 786496) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1384489) (lf 1695823) (lf 3547567)) (node (node (lf 14161240211) (lf 16241279088) (lf 14161240211) (lf 14161240211)) (lf 96768768655502) (lf 14564368533) (lf 3342663)) (node (lf 7969822190145161560200) (lf 101167352135846) (lf 53332555800609) (lf 117657408552976)) (node (lf 35736342749213) (lf 127007486189767) (lf 876623) (lf 12483584058))) (node (node (node (lf 96216999387275) (lf 117661569302606) (lf 96216999387275) (lf 96216999387275)) (lf 15637881001) (lf 1712209) (lf 3359007)) (node (lf 17044108140551) (lf 97318457409680) (lf 118761685926038) (lf 3490139)) (node (lf 120407194837147) (lf 101717040857256) (lf 1908965) (lf 10201096216)) (node (lf 53330676293657) (lf 7047094345) (lf 1666395641519816754) (lf 1335408))))) (node (node (node (node (node (lf 1335431) (lf 102266258800686) (lf 1335431) (lf 1335431)) (lf 88521223381137) (lf 15638012103) (lf 134706483585203)) (node (node (lf 96217938927759) (lf 126457662455886) (lf 96217938927759) (lf 96217938927759)) (lf 90068884478223274941366282) (lf 62128917192781) (lf 3178789)) (node (lf 47830836371475) (lf 63225878470707) (lf 53332287348809) (lf 3440993)) (node (lf 120409073885339) (lf 1414163272302936090) (lf 7047274535) (lf 15369175064))) (node (node (node (lf 13355835527) (lf 12214362166) (lf 13355835527) (lf 13355835527)) (lf 1417379) (lf 113813212455051) (lf 66528306077785)) (node (node (lf 82209907429036952849072140) (lf 126458467762266) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 4094009387) (lf 120410953392339) (lf 3359031)) (node (lf 118209782161559) (lf 8929043885775664726162) (lf 1558296054712647706) (lf 3391859)) (node (lf 85837127663781805736280084) (lf 11658617006051033448476) (lf 66528037642313) (lf 15369207836))) (node (node (node (lf 5033517067) (lf 119859250413626) (lf 5033517067) (lf 5033517067)) (lf 100616656707719) (lf 5436448781) (lf 3162371)) (node (node (lf 5570224147) (lf 1876080) (lf 5570224147) (lf 5570224147)) (lf 26941189316623) (lf 7852466261) (lf 3522881)) (node (lf 84628054252200188107194376) (lf 12685058197) (lf 53332555767837) (lf 3383707)) (node (lf 88521357615255) (lf 630857) (lf 1941613) (lf 10603986974))) (node (node (node (lf 918828891648401546) (lf 917568) (lf 918828891648401546) (lf 918828891648401546)) (lf 7046897705) (lf 5302214671) (lf 3178773)) (node (lf 86321931657363) (lf 35737416622097) (lf 1540279456911474758) (lf 3178833)) (node (lf 50029725442059) (lf 35737953558581) (lf 1859683) (lf 128652524994576)) (node (lf 35736342749201) (lf 118211393151111) (lf 13503521123394619293742) (lf 13825761358)))) (node (node (node (node (lf 89070240874630) (lf 117659421818926) (lf 89070240874630) (lf 89070240874630)) (lf 319523) (lf 14027399305) (lf 134156727763122)) (node (node (lf 113810124955787) (lf 13825409102) (lf 113810124955787) (lf 113810124955787)) (lf 102815948431499) (lf 62128917192721) (lf 3309861)) (node (lf 47832447049751) (lf 102816619602099) (lf 66526963769429) (lf 3539297)) (node (lf 120407194820747) (lf 103916399583387) (lf 128108608643271) (lf 133051108442136))) (node (node (node (lf 7305658333200028598407) (lf 12214599734) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1876137) (lf 129207314800843) (lf 1693419988130136120)) (node (node (lf 114910844559497) (lf 827488) (lf 114910844559497) (lf 114910844559497)) (lf 4094009357) (lf 120410819158163) (lf 3522871)) (node (lf 100615985488007) (lf 4094107701) (lf 121510733439131) (lf 3277173)) (node (lf 103914654638229) (lf 12685107373) (lf 128108541542568) (lf 133051376877596))) (node (node (node (lf 13624254603) (lf 128655343566906) (lf 13624254603) (lf 13624254603)) (lf 127005875364007) (lf 15906480331) (lf 3293443)) (node (node (lf 10403094675) (lf 128658296356966) (lf 10403094675) (lf 10403094675)) (lf 3154436111) (lf 7852433429) (lf 3227973)) (node (lf 119309428007061) (lf 1396146674501828646) (lf 121510733455517) (lf 10939924496)) (node (lf 87971601793174) (lf 1876169) (lf 130307900154029) (lf 10604118046))) (node (node (node (lf 25840603766799) (lf 14362001475) (lf 25840603766799) (lf 25840603766799)) (lf 12416524455) (lf 114912858300559) (lf 3326231)) (node (lf 99516339658901) (lf 62126769446957) (lf 1540278906820018198) (lf 3408215)) (node (lf 50029859659787) (lf 66524279136281) (lf 1089997568963535010) (lf 85772107743256)) (node (lf 35736342732825) (lf 1035941177416278150) (lf 7584161841) (lf 786467)))) (node (node (node (node (lf 2617368583) (lf 15369355310) (lf 2617368583) (lf 2617368583)) (lf 1368227) (lf 8560262142083443769480) (lf 66528306159701)) (node (node (lf 113811198697607) (lf 15369683030) (lf 113811198697607) (lf 113811198697607)) (lf 129205167055019) (lf 114912791199944) (lf 3326247)) (node (lf 87421443301523) (lf 133603213615283) (lf 119311441666201) (lf 3342691)) (node (lf 6862900449933387776138) (lf 103366643826842) (lf 1044962122311188646) (lf 95667980976156))) (node (node (node (lf 92919001391241) (lf 128655075131446) (lf 92919001391241) (lf 92919001391241)) (lf 1026919682631073954) (lf 981897982156300426) (lf 2007261)) (node (node (lf 7674638256168252850316) (lf 917600) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 15906218155) (lf 133605092909203) (lf 3506491)) (node (lf 6715326495144419672198) (lf 7852171285) (lf 120960977617050) (lf 3375481)) (node (lf 8117414157133615939724) (lf 1441187618913452080) (lf 130307900334283) (lf 95668115193886))) (node (node (node (lf 11476885643) (lf 13825065024) (lf 11476885643) (lf 11476885643)) (lf 8486285992611741450374) (lf 14027432077) (lf 3449251)) (node (node (lf 12013723795) (lf 15704391786) (lf 12013723795) (lf 12013723795)) (lf 792729753094504590) (lf 14295916693) (lf 3162439)) (node (lf 7969822190145161576596) (lf 101717107957911) (lf 14832803997) (lf 9664200720)) (node (lf 1318945) (lf 47834058006599) (lf 925775) (lf 11678277678))) (node (node (node (lf 25840603750407) (lf 15704342595) (lf 25840603750407) (lf 25840603750407)) (lf 11879653513) (lf 114363102478478) (lf 3391773)) (node (lf 1237015) (lf 97318524526737) (lf 118211661586583) (lf 3359067)) (node (lf 87421711769747) (lf 66524816023577) (lf 893029) (lf 100065759117336)) (node (lf 53330676293661) (lf 7047028807) (lf 64329148424243) (lf 15704342563)))) (node (node (node (node (lf 10134560903) (lf 133052584837166) (lf 10134560903) (lf 10134560903)) (lf 368681) (lf 50033081278475) (lf 16443662549)) (node (node (lf 7600842263877932630150) (lf 133055269191766) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 8633913991695816810658) (lf 63228026200147) (lf 3326251)) (node (lf 100615985504407) (lf 133602945163411) (lf 119311240331416) (lf 3244399)) (node (lf 8043618171440365453450) (lf 35738222026805) (lf 1908841) (lf 113260167282716))) (node (node (node (lf 2885804043) (lf 12482773050) (lf 2885804043) (lf 2885804043)) (lf 88859811084653856798556166) (lf 5436448843) (lf 1810621)) (node (node (lf 1812111379) (lf 15436914790) (lf 1812111379) (lf 1812111379)) (lf 15906349229) (lf 1089990970819895442) (lf 3375425)) (node (lf 1253401) (lf 16443154611) (lf 1810525) (lf 3539321)) (node (lf 1288047087694594070) (lf 581699) (lf 129758144512202) (lf 10603749406))) (node (node (node (lf 1155085) (lf 827456) (lf 1155085) (lf 1155085)) (lf 3288670247) (lf 5436465227) (lf 3383707)) (node (node (lf 14161436819) (lf 983152) (lf 14161436819) (lf 14161436819)) (lf 96218677297294) (lf 16443482325) (lf 3162443)) (node (lf 1269787) (lf 101167352135830) (lf 1585320401323098192) (lf 119856431841296)) (node (lf 53328528793629) (lf 113812943986823) (lf 876591) (lf 524323))) (node (node (node (lf 113809185431691) (lf 119860592590926) (lf 113809185431691) (lf 113809185431691)) (lf 15637749897) (lf 53331750412361) (lf 3408159)) (node (lf 30238650343447) (lf 97318457376912) (lf 118761685827734) (lf 3539291)) (node (lf 102814874558611) (lf 101716906541208) (lf 1941733) (lf 113259898847256)) (node (lf 53330676293649) (lf 5436416009) (lf 1666395641519685682) (lf 16241680498))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1722471c4b309f1 0xbd440445778aee 0xba43ab45c985d6 0x221a2e4c5c90ea2) (w 0x1d92472c5d50bae 0x17542ec88190116 0x23a620583d291cf 0x23ae23d8479084a)) (q (w 0x23b623d840308ed 0x13fc25b8125001d 0x10941e983db09f2 0x176440c48ef8866) (w 0x178c40e48f191a2 0x23c647888f38baa 0x19f238cc7470e31 0x23de35f88f58e8e))) (q (q (w 0xa6447848f9837e 0xf9c1f2811b001e 0x16fc30184fd0b86 0x187c1ed83d3084a) (w 0x23ee28186350b02 0x7440dc84930419 0x13409b80f308ee 0x23f6004805300ae)) (q (w 0x23fe45985a11175 0x1afa480c5130f11 0x23dc1dd49038e8e 0x22dc289878c920b) (w 0x5c40df490791be 0x1f4c42981eb1213 0x14c04d490b915a 0x4ac47e800e921b)))) (q (q (q (w 0x3541cb48fd8266 0x24462498476921f 0x197436349138116 0x22ca48ac3bd0d8f) (w 0x1b12480c8d51202 0x245e34183bd0cb6 0x241c48cc5d51201 0x23ee1f288fb1237)) (q (w 0x6fc485815f072d 0xef435f865f0cfa 0x1db40f5836b05ea 0x247641e87d30f22) (w 0x1b0448fc73b0e71 0xa42ce89189243 0x10cc477800f120e 0x13fc25b86030b7e))) (q (q (w 0x160428188fb09f2 0xef247dc61f0c6a 0x78c3b0891985ea 0x4c423c87c7092a) (w 0x5c442449238046 0xe5c0f181bf124b 0x3c09580d50f8e 0x109445183d31246)) (q (w 0x248e07b8433085e 0x13e4493c40b0a3d 0x18d42df84730c06 0x15ac2c949298c3e) (w 0x22dc2cf88ff1257 0x8c25b800e91ff 0x104423c84f909fe 0x1754459492d881a))))) (q (q (q (q (w 0x24b445b8593125f 0x160430f842507a6 0x1402498c9290866 0x24c430186051246) (w 0x197c32b867d0d82 0x24a431987370e72 0x18542c0878506ee 0x22dc47d861f0c72)) (q (w 0x170a47fc8ff1176 0xf4c007842500a6 0x145c475811b024a 0xf4a491c4f90a02) (w 0x109447789318a2e 0x160449186030b7e 0x1cda477c61f0c6a 0x18bc0e1892391ea))) (q (q (w 0x23ac04b88f09267 0x1cec38349358b02 0x159449cc739126f 0x7ac49ec62f1277) (w 0x20e43e7836d127f 0x7ac2b2494191be 0x25162ea87ca9287 0x18ca4a3c7071286)) (q (w 0x1f2c3b885a106ee 0x25262d0862a8c67 0x252445381711099 0x19f40df815f072e) (w 0x7ac4a187050cbe 0x251c32b87390c66 0x11f424a8941123a 0x7c09a8131082e)))) (q (q (q (w 0x3c49a84ff01ee 0x18e430a84b70c0e 0x164c21788ff11f6 0x187c21283d3125a) (w 0x23bc49484330b02 0x35c011800e8c67 0x13e4280861311d6 0x10cc30f85810c66)) (q (w 0x1c12319c8ef1252 0x24b60e1891d91ea 0x1f2c0fe89359286 0xdb431749418f12) (w 0x1cdc2ea88df1072 0x7ac0e1867d0cbe 0x25362ea87ce9297 0x1d1c39b494b9296))) (q (q (w 0x7f41bb8932929f 0x252c46a87890f96 0x8c007812b025a 0x140447580f700d2) (w 0x18cc2b5860309f2 0x23bc49488ff0866 0x23ec30f86150b02 0x251c48f89488c67)) (q (w 0x23be3a3870491d7 0x237a47fc91d1285 0x1d1c35849298baa 0x234424787649267) (w 0x1b4c381868e928f 0x25461e4894b8446 0x12342a082ed073e 0x15942b083bd0772)))))) (q (q (q (q (q (w 0x8dc3b4825d03fe 0x1c1c478828d1226 0x18bc39c86570d82 0x22ac41c885106da) (w 0x1fec43c88c511be 0x10f430a85810baa 0x7fc2b24953884a 0x23c44898765128e)) (q (w 0x18bc39c86570e0e 0x254c46a883506da 0x18d42e183e50c2a 0xf4c21286370a6a) (w 0xef24a9c58107b6 0x23c24aac62f1242 0xf944a98957852e 0xf6c1e984250b86))) (q (q (w 0xd7a4a9c6350b02 0x3c096836304de 0x2566148829b046e 0x9bc11b828d04ad) (w 0x6fa4adc36306be 0x1f3c0fe817111fe 0x23fe455878d10a2 0x1f2c4a0806f0ec9)) (q (w 0x124c47f85d51032 0x14c14c847708fa 0x49c47e812d001e 0x254c4ac895b01ee) (w 0x170c1f383e50c72 0x109431b85350c6a 0x23f62c083db07a6 0x23f447fc92f116d)))) (q (q (q (w 0x10942df86030c0a 0x18cc1f283db07a6 0x187c31a858111f6 0x8742e046338c42) (w 0xc7c00748fb8432 0x11e4146802504aa 0x164c139840d046e 0x203a47ec3dd0b3a)) (q (w 0x8dc146892f8bb2 0xf742ce859304e6 0x175444c49418b02 0x2274310894112a7) (w 0x187c21283d30b82 0x23ec31985bf0b02 0x253c35349418c6a 0x25662178534929f))) (q (q (w 0x22744a0856b12a5 0x18ce31a88fb0c66 0x16c24a0c36506bd 0x11cc206895d84e6) (w 0x257e1f2859d0b26 0x257c4b0c5d5119d 0x18cc46b85811136 0x258e259853492bf)) (q (w 0x3a4b2c02308f1 0x23a24b3c02300aa 0x25ae23c89698896 0x13e428080d712ce) (w 0x25b41f2896092db 0x1fe430f85810c26 0x257c319889b11ae 0xf4c213800e92db))))) (q (q (q (q (w 0x25c61ed83e712df 0x140c24788eb119d 0x9427f87670b3a 0x11e40118085012a) (w 0x1fe4213844b001e 0x10342c9896091d7 0x10ec1e9805508f2 0x12cc25b897111d6)) (q (w 0x18542c0895f12da 0x236c46b87f90c3e 0x23ae319889b116a 0x147c29b83cb0875) (w 0x1544b3811b01aa 0x140427c896908f2 0x1f340ff893492bf 0x147c24981210ece))) (q (q (w 0x1a423e840b07a6 0x3dc4af847b08e6 0xf9427c85010a06 0x226c475856d0c06) (w 0x160431987f9116a 0x206a475c61f0c6e 0x166c12789358bb2 0x233c1b6859f106e)) (q (w 0x1ce44a4862f0c56 0x7fc2b287070cae 0x258624a83d292bf 0x257c3b3896d8926) (w 0x18542c0847308fa 0x8dc152822292e3 0xd8432882490d1e 0x169c1e488370da6)))) (q (q (q (w 0x99c1b2836d06e6 0x18ac24e80f7119e 0x139c27689490c5e 0x197c32b86ed0e72) (w 0x7fc2b287050e0e 0xf4c21e84930ece 0x18542c0847d0806 0x230443b87f90fee)) (q (w 0xf4a133c3d50a12 0x233c02f83dd08b6 0x1ce43318949014e 0x1c1c38486570cb2) (w 0x16040ff82f50aca 0x22c49a405f8c2a 0x142402f86518ece 0xc7c1af405f80d2))) (q (q (w 0x1e2c41b81190cc7 0x1c261b2837706da 0x11dc02f848f0ca1 0x14d4454897104ce) (w 0x188430f86370c6a 0x22d446d850911ae 0x39c0dd405f91d6 0xf4c2138451001e)) (q (w 0xf741f4878b040e 0x233c1bb87670f56 0x2524317848f0a8a 0x1c1439b85650ac2) (w 0x99e3fc86150b02 0xd941b68663106d 0x1b042f883bc8ca3 0x194431787390cae))))))) (q (q (q (q (q (q (w 0xfa41e98427001e 0x16042ea88cf07ba 0x25ba331c7f90c2a 0x233c32883dd07d2) (w 0x195c39c89490c5e 0x3dc33185650e0e 0x99c32f86ed09da 0x18e431b86150b02)) (q (w 0x142446b87f90c3e 0x17c47588b511b6 0x36c309426787aa 0xf741ef856d001e) (w 0x14dc218842307a6 0xac02c800e8cc7 0x1eac0e981d102ee 0x75c0f581f70f9a))) (q (q (w 0x11c433188a904ce 0x1fe430f86370b02 0x257a133c05f116a 0x198e0428767091e) (w 0xdb42cd8253106d 0x1ce44a4862f119e 0x7fc2b287070cae 0xf4c24a840d0ece)) (q (w 0x198c23c847d0896 0x20da331c6150b02 0xdb440d859b049e 0x252431785d9119e) (w 0x159438386570e72 0x1254206876703fe 0x109c23c83d308fa 0x1fde30a858100aa)))) (q (q (q (w 0x3543e68651127d 0x112c21d85370316 0x3dc32848c188fa 0x19f439c81c30c5e) (w 0x1c14383865f0cae 0x2243e681eb1286 0x1946034895f0ece 0xba40f5870912a9)) (q (w 0x22c044881b0f9a 0x11e4328848f0ece 0x198c3fb800f1182 0x18dc30a805f04ce) (w 0x142446b87f90c3e 0x17e47588b511b6 0x167412283cb0b61 0x233c40d843b0b26))) (q (q (w 0xf542ea85d912e2 0x1cdc32f86ed09ce 0x2425c87090c5e 0x235c30f86150b02) (w 0x23ac45a88db0a12 0x99e02f86030936 0x1cf2328c66312e1 0x233c37989490cb6)) (q (w 0x19441ea83e909ce 0x1592328c5090c2a 0x7ac23e865f0e0a 0x139c3e684770dda) (w 0x14e41ea818f00a2 0x1944007843112e2 0x17c24d82670976 0x235c46d88b50a12))))) (q (q (q (q (w 0x138c30f86370ff2 0x23b41f8405f91d6 0x14c2b5826788f6 0xc21985c30b7e) (w 0x7fc1b6893c8ca3 0x1c263b288350cc7 0x175441c86630ed1 0x2352331c5090e12)) (q (w 0x230646f87f78baa 0x124c1b188ff0cc6 0x16fc23b860508fa 0xac01383d3084a) (w 0x16041f483df005a 0x1944007861f0c2a 0x24d631a88fb09c6 0x2582342c65d0d09))) (q (q (w 0x21423d8479084a 0x257e14b82de927f 0xd8441c4961849a 0xb9c4aa836506da) (w 0x259c04b8025103a 0xd824aac47908e6 0x198c3c68123049a 0x1ce4317836506ee)) (q (w 0x1594383865711e2 0x18542ea895508fa 0x23c2331c1ff0a12 0x1e240918361049a) (w 0x1ce4317836506ee 0x1c242b287070cae 0x142430a8663128e 0x180c2df466383fe)))) (q (q (q (w 0x18dc31a842f0a6a 0x22ac2ea88a68e13 0x258604b896092ab 0x3c49a893f0cc5) (w 0x18d447d84e30ca2 0x198e47f85810c3e 0xe524b3c15f0731 0x17543b2496f863a)) (q (w 0x24fc46086630ed2 0x138c328800f126a 0x17c31a88fb11d6 0x16c2331c5810c3e) (w 0x1704309827311fa 0x198c2b585930b3a 0x187c2c089350976 0x194438488fb0c42))) (q (q (w 0x18d447584e300be 0x69417487968cc7 0x44c0e083bd0772 0x1934373866d0922) (w 0x111436b86db0c92 0x15841df801b07b2 0x14242b284e709d6 0x69617483bc8227)) (q (w 0x1eb2336c8b71026 0x123c36dc8ab0a8a 0x14242b281130ac2 0x1bb436087070cda) (w 0x1ce432f86570cfa 0x2082089c62d0e6e 0x75c08988df0bb2 0xd941bf813f02aa)))))) (q (q (q (q (q (w 0x9540dc834d06be 0x11e414682b500d2 0x36406980dd046e 0x103420a84110936) (w 0x1674309859f04e6 0xfcc1ee88fd0b26 0x15ac2df842507a6 0x117430a85810b06)) (q (w 0x188430f86390c6e 0x138c328870911f6 0x44e05e80050c6a 0x1f2c3d4817703a1) (w 0xad60eb81eb03ee 0x18de1de85f10ac9 0x18dc0ff88e70569 0x1ce432b86c10e0e))) (q (q (w 0xc7c4ad42b58c5e 0x1e2441a86518232 0x142415a837706da 0x160446888d51166) (w 0x18d447d86210c2a 0x1e32336c113000a 0xdb42ea88390ca2 0x23ec310858106ee)) (q (w 0x19b408980050c6a 0x11ea328c66d1252 0x43c48446e787aa 0x1eb249ac1eb11fb) (w 0x5dc1c3893f8746 0x162c276497182be 0x25c40ea80f706a6 0x25c649a87cf0132)))) (q (q (q (w 0x1e343e781fd1211 0x256c07b81190252 0x23c44b88839063e 0xa0c00288ab10a2) (w 0x74c06a81d092b7 0x255c2ea895a92e3 0x19f435386b10dda 0x142431787370cbe)) (q (w 0x18542c086511252 0x1c2431a88fb0c42 0x22da089c66d0226 0x19b408986518baa) (w 0x1edc14b87ba8227 0x21342ea88508cdb 0x20d408b835e8d63 0xd941bb836d0f12))) (q (q (w 0x255e28485d5056a 0xb6c16f826d04b1 0x255c3fb495b8132 0x1b041de49578c2a) (w 0xb8432b81d712e7 0x26416d873912e2 0x9bc1b282570c5e 0x14094836306be)) (q (w 0x25d44ad88f092eb 0x18544ab88df0a12 0x18d447d88ff000a 0x256e08c835e92af) (w 0xddc1b68789106a 0x25264a4862f06ca 0x20d41b280f706bd 0x5c449a82b5037e))))) (q (q (q (q (w 0x19f445387cb03d6 0x14244a487370cbe 0x25ca15ac7f70baa 0x1ce416d865705c2) (w 0xd94137862f04ae 0x3dc034836306be 0x24d40df81c11072 0x1ce60b881eb0a12)) (q (w 0xdb43c6895b1071 0x1cdc317836506ee 0x142439c867d0cbe 0xad446f88ab0f9e) (w 0x255c358800511fe 0x17042b58605072a 0x18e430a86630226 0x1c2431a88fb11d6))) (q (q (w 0x4740e9405f80be 0xad62ea88628227 0x198e02f865f90ce 0x8dc14685d91011) (w 0xf742c9859d04e6 0x1f8443386210cc6 0x16fc21283d30b82 0x187c02f88650c6a)) (q (w 0x7ec2b246638b02 0x15ac15a467d891e 0x17c43288670cc6 0xad609284fe80bf) (w 0x198e2e985db11a1 0x702384c18b0a6d 0x23ae0f5873982e2 0xd7247dc96b08f5)))) (q (q (q (w 0x24d6124859b04fa 0x25260f581e70ec1 0x1e042a282010f41 0x158c28485131122) (w 0x166a4abc1d70aca 0xc84007495b84a2 0x1d04350496b8436 0xc2e111830b0d0e)) (q (w 0xd3a350c13303a9 0x102c27f497386da 0x3fc0e149758806 0xce4191497783ca) (w 0x25ee49986be92f3 0x16524bec4d112d1 0x23dc0e1497f849e 0xec41cb49818776))) (q (q (w 0x261609081d29307 0x1edc4078121039d 0x262604c81d0930f 0x20a24c5c7eb001d) (w 0x3a4c6c8050132 0x263e40287db011a 0x1c2a4c8c37b02a5 0x264e362870b8e1a)) (q (w 0x195c35549958ac6 0x158a355c3530caf 0x1d1c37b4997923a 0x1ada4ccc7050def) (w 0x1d14359499b8cb6 0x1bf24cfc67f133b 0x1fb4007499b9336 0x26564ca83ba8fdb)))))))) (q (q (q (q (q (q (q (w 0x3a3f0c7e1001d 0x1f7400747f18fe2 0x19a4390868c8fbb 0x11ca4d0c0e30446) (w 0x108c29c49a387ca 0x145449849a58aa2 0x220404c88129263 0x674004819a934f)) (q (w 0x6763a386a68337 0x18ba4d4c1211315 0x67435f49ab9242 0x1ab24d7c353135b) (w 0x1a0c1a989b18cb6 0x26d639d86f09367 0x26e627689b78d02 0x1cdc4ddc7470dd9))) (q (q (w 0x26fe32b8680937b 0x3a4e0c0d50279 0xdb445047db8fb6 0xd8a4e1c8591056) (w 0x15441e949c5849e 0x20ac284883c938f 0x26ec38249c9905e 0x196e32d86829397)) (q (w 0x22ea341c9030dd9 0x240e417885d06da 0xb6a4e6c08f03a1 0x193435149cf8132) (w 0x8da326c68d061a 0xf223f5c8970fd6 0x175c3e049d18d96 0x175c42b49d38f9e)))) (q (q (q (w 0x1a424ebc86713ab 0x252a32ac2230caa 0xb7a348c3c90662 0x2340e8494b8122) (w 0x276e08b81ce93b3 0x160430649dd8312 0xe5c02b839493bf 0x278e4c983ba93c3)) (q (w 0x1f824f2c19103a9 0x86c1b149e7811e 0xa5c16c49e9842e 0x27b604681d493d7) (w 0x279c42b49ef831a 0x27c614b85c293cf 0x1aa24f9c09903a9 0x15ac2e049f5933a))) (q (q (w 0x27e60c581ce93ef 0x1be2372c7470dc9 0x27f637789fb8e8a 0x15ac30949ff8a4e) (w 0x11cc02a809a9403 0x26e40e14a0388f2 0x281e2188534940b 0x28263e785d30f99)) (q (w 0xb7a505c24f0b35 0xfc402d8a0d849e 0x283e048847908ee 0x284646984a1114d) (w 0x284e42683a30f51 0x285640485e510ad 0x3a50bc9170385 0x27a40074a198fae))))) (q (q (q (q (w 0x1f9e3f3800e93d3 0x182a50dc33d01e9 0xb6a50ec57b0b02 0x13f250fc091052a) (w 0x95a510c5150956 0x175446b4257842e 0x5843d44a238bb6 0xd7a512c84d0f96)) (q (w 0x1262513c1190636 0x11e423d840b0896 0x196632c87229453 0x1c8e46b85df1039) (w 0x1c8c2ec85d31035 0x203c28488208e47 0x204c2ef88b49457 0xacc15f85c2945b))) (q (q (w 0xf341e88498857f 0x28c61f48478945f 0x1ca2519c2e70779 0x1d1c39247298e76) (w 0x28d610081ce8e4b 0x113421c4a378242 0x1aa221cc5370a7a 0x28ee3938a398e8a)) (q (w 0x73a51ec3e708f5 0x9f420b4a3f82ee 0x290e39b86309483 0x2916098812b001d) (w 0xe5a523c47d08f1 0xe12524c3390682 0x191a525c3b912f6 0x43438a4d8e82)))) (q (q (q (w 0x144c3174a4f8446 0x1c9e3a2872694a3 0xea529c4dd01e9 0x191c00044138826) (w 0xac23c46478c92 0x29560c587f08c93 0x253e1a9894f0c61 0x1e4252bc2b10545)) (q (w 0xe1a52cc36b06da 0x29761dc8a5b92f6 0x297e402836d1011 0x294232ec65d0d71) (w 0x3dc0ea46b986de 0x8742bd856e94a3 0x298604a81d28adf 0x298e02b80590b89))) (q (q (w 0x1712532c42f08f5 0x18c2533c05300aa 0xa0c16f4a698b42 0xa5c16d4a6b8472) (w 0x29be4fa834e94db 0x16fa538c36d0f79 0xc1c30046438c86 0x271e2a689c694e7)) (q (w 0x46c27d4a758a6a 0x64c29b44fb9262 0xacc15c82da94ef 0x29ee13682da94f3) (w 0xe6a53ec3070709 0x1d0436f4a7f8322 0x25404c8a188dbf 0x2a0e217853c9503)))))) (q (q (q (q (q (w 0x165a542c59f0c61 0xb9c3b44a878b3e 0xb0c1748a89903a 0x2a262e48a889517) (w 0x752546c36f10d5 0x14f2547c0950052 0xf9423d4a918966 0xa401685009527)) (q (w 0x2a5e26c83d2952b 0x279a54cc09908ed 0xc024f3c857012a 0x25f427f4a9b8462) (w 0x2a761f3850092fb 0xdfa51cca390df1 0x1d143774a9f8456 0x143431746b38d66))) (q (q (w 0xbfc11582fc9543 0xbfe181839a85fb 0x11ea551c29905bd 0x9bc12b4aa58132) (w 0xd8c554c35f154f 0x1dce3b9800e9557 0xf240008a4d0d95 0x896112800e8d97)) (q (w 0xd8a526c07b03a1 0xc741cd4aad863a 0x15b62bd856c955f 0x15924f1c9e30ac1) (w 0x16423d4ab1891e 0x2ad625984fc9567 0x2ade2a884290a71 0x182a15ac9310569)))) (q (q (q (w 0x10bc2394ab989be 0x140420284fc9577 0x19363268222957b 0x6fc55fc91d0ac1) (w 0x14d40af853f1583 0x14da561c4b31522 0x6fa562c53d089a 0xc743094ac78202)) (q (w 0x2b2e2c8856e9593 0x166a566c7450cfd 0x70a567c40d0806 0x1892568c351137e) (w 0xee2569c33f0c0e 0x6441cb49ab9356 0x2b5e4e5856495ab 0x2b3437c4ad989da))) (q (q (w 0x5c429489090df3 0xcfc1a48394959b 0x2b7648e856495b7 0x1c42418adf8382) (w 0x2b8e0b081be95c3 0x1684289893b0c61 0x2b9610189709277 0x2b1c080850b1371)) (q (w 0xf4c253843695cf 0x2bae1f2850095d3 0xb7a576c05f0c1d 0x14423b4a7b94f6) (w 0x26642b04aef80b2 0x1af43714af18a4e 0x2bce00084210ca6 0x109457ac5cb0b7d))))) (q (q (q (q (w 0x2be6044847895ef 0x22457dc20503a5 0x2bfe18e860c95fb 0x1ec580c2050395) (w 0x26c64d886f29607 0xd42582c397100d 0x24dc2b04b07937e 0x2b740df46f18de2)) (q (w 0x26e64dc81be926f 0x5e43cb4add821e 0x2c260f281f10f6e 0x182a585c29b155d) (w 0x2c3e2b58b0d8c3e 0x1dd223fc47f0ac9 0xec43cb4b1183ca 0xd8258ac5451627))) (q (q (w 0xf2258bc24706f6 0xddc40446d58daa 0x2c6e09387749633 0x11ea353c8ef0d4d) (w 0x75c0e748ef811e 0x1bce38686f2963b 0x1aba58fc29b12d5 0xac27e46af8d92)) (q (w 0x11f42394b2189f2 0x9c2394b2387aa 0x8c23d4b2588ee 0x2ca654e83e7164f) (w 0x23c2595c3910539 0xfbc27c4b0f961e 0x2243db4b2d9642 0x24740e04b2f8ea2)))) (q (q (q (w 0x7a4599c5631663 0x1edc3a88171091e 0x1a4007808f00fe 0x201c3eb8477164a) (w 0x14c58f829c966b 0xd7c0148256966f 0x15c5954b3986ba 0x2cee2e583d29657)) (q (w 0x1eda59ec817161e 0x43c0df4b3f83d6 0x1b4c38187309683 0xd825a1c3c90c36) (w 0x26d42754b4584ea 0x3641af4b478e0e 0x2d2e01583629693 0x14e25a6c2490b29))) (q (q (w 0x11642e785c51656 0x15ac25683d3089e 0x1b3e36783c88b9f 0x2cae1248b1f0645) (w 0xfb25a7c8171675 0x1654016800f0866 0xadc2d885c50b26 0xfa412a4b518456)) (q (w 0x8dc2c985950626 0xfa45954b538b62 0x8b42b585930b2a 0x11f4382855e9657) (w 0x2c7c3768b350e8e 0x16741ea83e909ce 0x1f5c5a98b2b04e6 0x15ac2e2881d102e))))))) (q (q (q (q (q (q (w 0x165401683ec963f 0x203259ac59f0b26 0xfa42ce4b558bae 0x10cc007824b16af) (w 0x2d545a98b1f16b3 0x28ac407881d0936 0x12a45a884d50c1a 0x15ac59e8b4f0962)) (q (w 0x2c7e3eb881711e2 0x6cc38281d70ac9 0x15c026874708fa 0x2cdc00786ed08ee) (w 0x16741ea83e909ce 0x15ac2e28b2b04e6 0x2d542b58b5316b2 0x2d4458f85450f2e))) (q (q (w 0x134c4078a2b0c1a 0x12c425484d709aa 0x126c40b87d7169e 0x2074478856b167a) (w 0x164c4ae859c963f 0x18ac5928b3492bb 0x183402b8615001e 0x12e425985cf0a72)) (q (w 0x113c2e2845508b2 0x1cdc2b584ad07a6 0x28ac27386ed0e8e 0x2c7c40884b3101e) (w 0x208459e849b0fae 0x23c42b5895d07aa 0x1eda22cc813102e 0x291408d85cf9622)))) (q (q (q (w 0x29d2376c7d7001e 0x5c429447478852 0x1b4e36983c89623 0x2cba58fc9390c55) (w 0x3a595c1eb03fe 0x29140e981770102 0x1edc3cb875102f2 0x7ac0fb81ff130e)) (q (w 0x1f5e27187d703ae 0x5c40b18b13100d 0x1bf638686fc948b 0xd42589c1950a79) (w 0x16c21b4b2f821e 0x2c6a59ac5c10b7e 0x2c6e4048a5f06ee 0x2cde31889210771))) (q (q (w 0x159259ec5bd08f5 0xf9427c4b4f88fa 0x2d4e2eb881c96a3 0x2c3c1e98425101a) (w 0x23c42b585bf102e 0x1c40e04b0f88b2 0x286e0688a1a96ab 0xca22b6c21d0ad9)) (q (w 0x85c12a43298436 0x96e10b825a84ab 0x15c2312c5810c49 0x86c1934571843a) (w 0xa7610c829c864f 0xa8a14fc219053d 0x86415042a38432 0x96610b82588543))))) (q (q (q (q (w 0xc8a192c21b0649 0x15fc2e843238436 0x239e47388e48ba3 0x16b22d7c57d0b5d) (w 0x15f42d845ad8afa 0x25e610d89788b63 0x295a540c08f1501 0x16045694a578432)) (q (w 0xa1e108828695a7 0x186a2d5c5750b55 0xf04210461b8af2 0x18762bc861c8843) (w 0xc22186c2130619 0xf0c25143098426 0x12961e184a48947 0xf62107c20f047d))) (q (q (w 0x8542b4423f877e 0xf6608d8a20842b 0x2c5a2b4c08d1545 0x84c1854a218246) (w 0xc2e1e08af28427 0x2327c64f0001 0x192c00046538ca6 0x192e34382228003)) (q (w 0x88a343c6890445 0x1a3411146898d16 0x88e34782228d17 0xf22135c69904d5) (w 0x1b441e4468d8d9a 0x179e38f85e68793 0x19c233bc7450ced 0x1c3433c46718e76)))) (q (q (q (w 0x199636486648cf3 0x19ea339c6c90ce5 0x1d04388467b8d92 0x1a663a086d68d1f) (w 0x2349c7410d25 0x1d0c34340018e86 0x1a363a1868c8d0f 0x1b3a344c7350d11)) (q (w 0x1c8438946c98e6a 0x1b3e39086e08d9b 0xf22345c7210d15 0x1c0c33543c98e42) (w 0x193e381864e8cd7 0x19ba368c7030da5 0x1af434b466f8d7a 0x1a7e35e869e8d2f))) (q (q (w 0x1aea352c6bd0d49 0x1af432946bb8d7a 0x85e10b800e8ca7 0x3a114c229001d) (w 0x864007421d843a 0x86e10d800e8433 0x3a113c227001d 0x1ed400746bd8fc6)) (q (w 0x1b5e3fa800e8da7 0x3a370c7ff001d 0x1e5400747038ffa 0x1c46401800e8e1b) (w 0x3a389c7f9001d 0x1c11b400f8e9e 0x2e0058236800f 0x852006c00d046d)))))) (q (q (q (q (q (w 0x15c210ac573078a 0x135456942378af6 0x15ce0018a0e8ae3 0x2b9a38fc1e915c1) (w 0xf54239472183ca 0x1cee01682168e6b 0x25e23a0c1791431 0x1c10d474386ae)) (q (w 0xe8c1dc47458016 0x168c2d289508e9f 0xe5c15982a08f2b 0x2406e82a18736) (w 0x1f8e36383ba8f6b 0x1fd631789bd09d5 0x2d023fcc91f0c61 0x134c55c47fd82c6))) (q (q (w 0x183426a86128fff 0x26f60e087b69007 0x11e423980550875 0x2a8e1ea895c941f) (w 0x16c255cc0df0975 0x24843184ad384fa 0x8e42cd4921877a 0x140cf4ae18b3e)) (q (w 0x2bce0af852a95cf 0xd7a3f1c2e10fc5 0x250258bc31f0252 0x94c50c49418606) (w 0x4b409a8a1896b3 0x2d761f5850096b7 0x40429389fd09d5 0x1fd25afc4a10a1a)))) (q (q (q (w 0x23dc1dc47f58206 0x2d8e0df87b696c3 0x1fd25b2c025042d 0x1c6c2d547f586de) (w 0x15450c45ab8d0e 0x2d9e04081d28e37 0x14dc06a80591431 0x2da627e8b210a6a)) (q (w 0x2c9450c4b6b894e 0x74a5b6c53315de 0x9c2804b6f825e 0x2dce0fb89e296e3) (w 0xd94181835f14bd 0x2dde09084fc96eb 0x2de62ab855907a5 0xee25bdc5670c01))) (q (q (w 0x1f5c3ba4b7d83fa 0x13e406c84be8faf 0x7f43eb4b7f89fe 0x2e0609084fe8faf) (w 0x16fa3ebc7d71011 0x12a43054b838ad6 0xf842cd4b858c3e 0x2e26310860c970f)) (q (w 0x12b45874b8b8626 0x28625c6c81707a6 0x73c02a808101b2 0x2e3e0e885370a72) (w 0x8525c8c1f71011 0x114405a4b938e2a 0x4c409285ce972b 0x4d45ae45cf8dda))))) (q (q (q (q (w 0x2d762598b688ddb 0x2da61dc89930ac1 0xf84495841109f1 0xf844e34b97961e) (w 0x2d665138b589733 0x18925cdc4350a71 0x101c2ca4b9d867e 0x2a142cd4b9f8b3a)) (q (w 0x2e863208396950b 0xe5a5a3cb470ac1 0xe8c5b94ba3830e 0x2e0c2268b34974b) (w 0xfac27f4b358ad6 0x2ea619d8326974f 0x2eb61cd8bab8732 0x18325d7c997037d))) (q (q (w 0xe625d8c621062e 0x2ed614d8bb38306 0x2ede092811b1431 0x12f25dcc0e701c1) (w 0x1ed25ddc53901ba 0xf845bf47b581be 0xc741ae4bbd879a 0x2f061b283b8977f)) (q (w 0x153e2a9854f07a5 0x2f0e344869b050d 0x13fa5e2c131174d 0x7ec3a84bc78262) (w 0x7442e7877500f6 0x203c3db81cf130e 0x80c5c74bc983ae 0xb412a4b8f82fa)))) (q (q (q (w 0xca25e5c5950b26 0x2f361b183610672 0x15925e7c12f04a6 0x4ac50c4bd18a06) (w 0x2f5609a8ba697a7 0x23a626c845311d1 0x14da5ddcbbb0a69 0x10a457a4bd78302)) (q (w 0xe6406d832695eb 0x40456c4bd9872a 0xc6c1b14bdb83ca 0x2f7e01b815a97bb) (w 0x2d8e07b813316c5 0x184a5f0c3a10c95 0x114c1e94be38972 0x2f9e18e839697cb))) (q (q (w 0x18325f4c0630165 0x1cd255cc60b1572 0x80c0e847358832 0x1edc3cb8beb8112) (w 0x2fb60af817102d2 0x1bdc27387350a49 0xf942c947359376 0x2242e781d297df)) (q (w 0x1edc5e487511612 0x173e0eb81e503f6 0x173a584c4d112b1 0x2a044de45cf89c6) (w 0x108c5dd49bd80d2 0x2fc621283d29793 0xc2c36e83c7047d 0x6c02280c50ca6))))))))) (q (q (q (q (q (q (q (q (w 0x13ac27385250a4e 0x31615b829c808b 0x13fa1e3cbd30f6d 0x11ea36ec3e712ca) (w 0x1fc50c496580fe 0x2a044864bd3810a 0x1b7c2104bf38046 0xcb430e4bf593a2)) (q (w 0x8545fbc5fb0c02 0xf24368872f0e2a 0x137c26a895897f3 0x2f261e88bc897f7) (w 0x268c36e871b08f1 0x2b9450c471b87ca 0x1e5c3db875107d2 0x7dc0f581ff08f2))) (q (q (w 0x1d040e84bfd9656 0x1edc3a883e915ca 0x7ac0ff847b0f2e 0x2ffe0eb8b2b03ee) (w 0x26f2600c349072d 0x153c29c4c0382be 0x8c0e183c6980b 0x149424d850101ee)) (q (w 0x1c3c38286850dee 0x24c43ba85cf0ac2 0x1064212843300d2 0x205c1f289a308f2) (w 0xf1e2818b53101a 0x13ac273801b047d 0x1c6c06c84fe8037 0x11238dcb5107ca)))) (q (q (q (w 0xf6c5bf40458942 0x14c23b4c07879a 0x302e21985c51813 0x1c6a584c4d91611) (w 0xf1e5a9880d078e 0x2dfc2558bd3145d 0x70a606c3e516a2 0x12ac3db8aeb01ee)) (q (w 0x124c5e9808907a6 0x1912607c069102e 0xe741af85010ae2 0x278c1b28b1b14be) (w 0x12642e485cb077a 0x1a143eb8809181e 0x102c2af870f0d8e 0x205c606850311d2))) (q (q (w 0x20341f2881d1042 0x20441e3847d16a6 0x2edc3ba4c119026 0x2ede281851309fe) (w 0x304e31885ef0779 0x202424d8aeb1636 0x1bdc48f87d70a4a 0x1c3c38287070d8e)) (q (w 0x10642198bb70abe 0xf1c23e8c111526 0x204c5a9880d07ca 0x23c440e88111042) (w 0x302c36e8a18878f 0x14e425a8c029637 0x2fca608c42f12b2 0x12545a885c301b2))))) (q (q (q (q (w 0x271c474863b12ea 0x158c38786851822 0x11f454988170fae 0x2d4c406842f1346) (w 0xf1e47883c71026 0x20245ff843317f9 0x128439a87050ac2 0x2db239acb53101a)) (q (w 0x10bc4ac853901ba 0x11cc1ee89c70faf 0x205c39a8811085e 0x203c5a9880d103e) (w 0x139c4de86e68e6b 0x14e424d815f01ba 0x1dd24bac42f12b2 0x297c1bb880716b2))) (q (q (w 0x14c1de8ba506ca 0x2b3c3cb85c30b92 0x155431d88ed092a 0x20245ff8975138e) (w 0x1c3c34286c7102e 0x1bdc0228811085e 0x11f42af87051376 0x202c3ea85b30b06)) (q (w 0x1cd440e8b53101a 0x28ac478880f103e 0xf1e4108813078e 0x954253812d15d5) (w 0x10c401283d31432 0x268c23c84110846 0x9cc1f288170e36 0x3a607480e08e6b)))) (q (q (q (w 0x15823eac41112b9 0xf1c39149399272 0x2d662ed8818878f 0x2db617782f30ca9) (w 0x57c0e04bf3877a 0x17dc1a84bfd8f6e 0x2ffe08781c28bef 0x286458784b107a5)) (q (w 0x2c3e40b83e907ba 0x2a5a59fcb3f1011 0x173c5614c15889a 0x4cc3ba84310f6e) (w 0x2d4c406812716b6 0x104458d45cf81ee 0x24ac4ae84b7081a 0xf9440b856b172e))) (q (q (w 0x20341e38ac38e46 0x2a8c2734b1b96a6 0x182c55c849b079a 0x205c38289bb00be) (w 0x14844078b53101a 0x2572551c56b0b66 0x205c1e683d1161e 0x17c55c4b0f8ad6)) (q (w 0x157c23e8c0b161e 0x20342d9856b1546 0x2a8e391852116a6 0xf74495840d08e5) (w 0x15ac2178af5171a 0x2e362cf859a96b7 0x1c8a570cae10c61 0x2a8c4088b5b96b6)))))) (q (q (q (q (q (w 0x204c5a9880d1636 0x11da551c8f1078e 0x4b427e4b1b8866 0x64c29e4b97896e) (w 0x2b0c5154c178972 0x244260ccb53101a 0x30644784911884a 0xf1e1e388131546)) (q (w 0x13f2551c42508e5 0x24543874c19896e 0xdbc5708352922b 0x24243db8133100a) (w 0x2b861f28aeb01ee 0x306e23d805903a1 0xe6a60ec33b0645 0x1bdc0224c1f8642))) (q (q (w 0x1162b087051376 0x2c12610c3030c01 0x2c160af8a4502e2 0x11ea611c3d5148d) (w 0x26ec4ba4c2587d2 0x159438787050d0a 0x14fc3eb847d1026 0x25d65a9880d078e)) (q (w 0x2d5a613c4af0a6d 0x12e45eb4c2984a6 0x94c1f4859a97af 0x30b626884be9857) (w 0x15450c802315d6 0xf944d1871b08f2 0x6dc0a5851e985f 0x102c5228a2f0372)))) (q (q (q (w 0x30344de8bd30092 0xf94408843308f6 0x2c544034c31985e 0x136c2db8ae10c8a) (w 0x102c47d895d09a2 0x1abc342853f102e 0x2084383891f0e1e 0x1912570c3e508f6)) (q (w 0x13542db81bf148a 0x2c845bf895d01ee 0x1dd45708c0709fe 0x205c23d8425056a) (w 0xf943878685185e 0x204c40883c70a7e 0x2ca258acb53101a 0x2f4c2378a2f097e))) (q (q (w 0x30bc6188a19162a 0x15143cb870f0d0a 0x204c40883c70a7e 0x249a58acb53101a) (w 0xad45758ba709a2 0x10942198a190262 0x2c543db8a8108f6 0x20341f28817185e)) (q (w 0xc6c5824b1596a6 0x1ce44bb8807100a 0xe741dd48078382 0x185432288090b92) (w 0x2fbc2b385b70bf6 0x126c26883d30822 0x1edc044812b15d6 0x24c40348775100e))))) (q (q (q (q (w 0x268c38d8479084a 0xf1c29f8813102e 0x2d4c40683e5103e 0x2b8449887748bf7) (w 0xf9423d8425102e 0x13fc06c8b5095c3 0x8044c34b0587ca 0x26c51781bd0a3e)) (q (w 0x2c142058ae1181e 0x2c5400280090bf6 0x1c1436386850e4a 0x15143cb881d0e1e) (w 0x2d4c406880f078e 0x18c22fdc8131022 0x1a0448f85ed1632 0x24c44108775100e))) (q (q (w 0x22421280690f6e 0x268c38d8479185e 0x1594558847d0ea2 0xf9440e88170bf6) (w 0x20445a9880d101e 0x2baa2fdc7231026 0x2d424c3c0dd01aa 0x126c225843b15c2)) (q (w 0x11ec20c80590a56 0x1c1434286f7137a 0x30bc23e85650e1e 0xf942fd815f130e) (w 0x203c40983c71022 0x6d22fdcb53101a 0x1dd452280e7040e 0x2243db88070382)))) (q (q (q (w 0x17ec478480780d2 0x20842198bb68bf7 0xf9438d8c0d08f6 0x203447885031026) (w 0x2ef44ae471b96a6 0x2d64281881707ca 0x17ec38d881b046e 0x17ee5a9880d101e)) (q (w 0x1d4238dc7d50b25 0xdb4064830917da 0x14ac3008ab106e6 0x27ec39387070c6e) (w 0x1bd437789b50d8e 0x1a3c34c82150036 0x205436a89d10d4a 0x12845a9880d1016))) (q (q (w 0x18c407b8b748193 0x1c9448f84eb0c02 0x159c38287071376 0x122c2d3895d0aca) (w 0x205c40480c907e6 0x160c2d985410a86 0x11cc4108419103a 0x17ec2508b53101a)) (q (w 0x204c1e3881f1022 0x18de58f85648613 0x2f4c0448bfd100d 0x1a6400d46a580d2) (w 0x30841af47d593a2 0xd944ae8a5f0ace 0x1f541f985a70c62 0x247c27580f71042))))))) (q (q (q (q (q (q (w 0x1c1438389bb0e4a 0x205c184847d0aca 0x15042a1880b102a 0x17ec2508813078e) (w 0x160c5a98811103e 0x3244044309903a 0x2fe435284770832 0x2ac423e848b0ea2)) (q (w 0x1a1439387070aca 0x139c37a86ef136a 0x202c40a830907aa 0x1e5c2a085430a7e) (w 0x128440983c70a8a 0x16cc408881f0bf6 0x20742c18b53101a 0xc26379872a8193))) (q (q (w 0x28ac39180c911e1 0x32640985fb09c6 0x8c3828bd1174d 0x1446088a1911ea) (w 0x11f425a853908f6 0x204c3eb8959085e 0x20341f283c70a7e 0x2d8c12a45a796a6)) (q (w 0x14dc5758a9502be 0x2694601847a8bf7 0x129c25a83d30846 0x17ee1f288170bf6) (w 0x269450c805108f5 0x13fc1e980290846 0x15942818b6b160a 0x10342fd88f50e0a)))) (q (q (q (w 0x167439a827308fa 0xf942d3823717de 0xf1c29f8813102e 0x169e5a9880d0192) (w 0x3244098a2b12e9 0x23c439185a7101e 0x169e22a83d28193 0x3245a98ac31019)) (q (w 0x11642198b828bf7 0x17c55c83cd161e 0x17ec39185b30ad6 0x23c40648b53101a) (w 0x11e423e893688b3 0x286409880230f6e 0xf94575898701ee 0x248c35c45fb82be))) (q (q (w 0x173c3db8805037e 0x2864280813101ee 0x147c30a80db07b6 0x15b45c2860b0c26) (w 0x57c49887750bf6 0x14dc4ac88210846 0x12cc2818535140e 0x14fc409881716ba)) (q (w 0x203422c80c9078e 0x2d6c06445cf96a6 0x3265a9880d08b2 0x11644ba85db1035) (w 0x173c40780c91032 0x32640985cf1456 0x2e0222cc4a109d5 0x5dc0e645cf9262))))) (q (q (q (q (w 0x1d440ff88088bf7 0x1ae625084e68d4b 0x2b945f5811d0e81 0x7ac3ba87b715fa) (w 0x1e5c40481fd1656 0x204c06483c70a8a 0x3243528b53101a 0x2cfa39ac8131022)) (q (w 0x1cd45c88797171e 0x204c1e3853f0192 0x32606488130d4a 0x73a1e3c96b072d) (w 0xf6c27c46a58252 0x1abc1a947358966 0x1d4608f81d28e83 0x16c23eac08903a5))) (q (q (w 0x19a3ebc41104f2 0x5a4293480788a2 0x20462b5895c901b 0x204e01480d9042d) (w 0xa5c16e82510ad9 0x20d42178c24902b 0x205e2eb85d51052 0x7743bb81130f71)) (q (w 0x20e2089c1d703de 0x206e41488198bae 0x20da40ec3e709fd 0x151441685d3102e) (w 0x1b14385848f0ac6 0x81441c8753105e 0x175441a48178776 0x20e423c83e91043)))) (q (q (q (w 0x9444af88229247 0x20d440288370746 0x17542ec85d30776 0x94441049758226) (w 0xb84174880505ba 0x159438786c712ea 0xb7440241138226 0x8324bac2e105d2)) (q (w 0x5e43ed49bd8162 0x1f6a503cae503a2 0x1ddc503811700f6 0x7f43a987990f72) (w 0x75c0ff81f703d6 0x28ae24088389433 0x20ac27b847b1035 0x158438289bb09d6))) (q (q (w 0x14f429c849b0a7e 0x17744144a4581ee 0x297e21a8431106e 0x297c0c78a4503a9) (w 0x23c2f28828948b 0x20e24c7c7db131e 0x10cc52fc8370ba6 0x20e2561c8191052)) (q (w 0xf94570c8350baa 0x11f41ea8ad91056 0x3dc561847708f6 0x2bf640c882903aa) (w 0x15141d182e113c5 0x15c3cc882305b6 0x20b457e8179031a 0x176441c4a45948a)))))) (q (q (q (q (q (w 0x2914587c80515fb 0x15924c7c7db131e 0x20f2522c377122a 0x2c661dc8b1586ee) (w 0x132419880c31341 0x149c13082ad0282 0xee41dd81a9034e 0x1c14363867b0dee)) (q (w 0x20a20a0c3a30e1e 0x158c23e8aef1456 0x20b42a2898f0282 0x6340c787991046) (w 0x20c43ec815f02f2 0x2ddc4e4467b8fb6 0x140c37b85270936 0x111c26486909343))) (q (q (w 0x6a40d38261055a 0x19d41dc83bb04c3 0x209c0b489a10d7e 0xab61fd88310fb2) (w 0x111e0e9811d140d 0x2043ed8a19147d 0x1ee43bb844700f6 0x7ac0fe87530f32)) (q (w 0x111e0eb81ff03ee 0x20e2264c1770fb5 0x20644c642eb85d6 0x17644c6467595fa) (w 0x144c41e46918bae 0x26861028777131b 0xe6a503c1210eed 0x26342b24a19852e)))) (q (q (q (w 0x2c7e17a8838947f 0xb7402b80290431 0xb84175880505b6 0x2cae5d288249653) (w 0x20f44e48513140d 0x2094223867a940f 0x15145038b2a967f 0x63c41681790f32)) (q (w 0x1712595c18d1046 0x2cac4174b538ad6 0x1a3433080309657 0xff42628269088a) (w 0x18bc0a285650ac2 0x19c438584eb0c62 0x1b0436289bb123e 0x20f41bb83bd0d7e))) (q (q (w 0x142c0fe8831104e 0x3dc41782699056 0x4743bb81310022 0x19c606a8b2b0fb6) (w 0x2092595c47b1051 0x107459546718ce2 0x124c21d441d8832 0x2d6623c8b2b88f6)) (q (w 0x20e25adc545105d 0x209433a897592ea 0x35459f802916bb 0xb6a338c671105e) (w 0x201459fc3870506 0x75c3638b1896c7 0x208c1d182050eee 0x74c41282030f32))))) (q (q (q (q (w 0x2c663a986750ce2 0x11f451589231051 0x8143bb8923947e 0x75c417818b0cf6) (w 0x19d433881d3104a 0x64458c870f0ea6 0x13fc26888fa9457 0x20125b5ca9d07ce)) (q (w 0x2d6441c82e914da 0xb44ba4b5985c2 0xc33a882516b2 0x20dc20e852892eb) (w 0xb6c38282970dee 0xba42408805147e 0x25d4414802d1072 0x57c0018005033e))) (q (q (w 0x8143bb882503ae 0x80c3cc8b5b05c2 0x20bc515882d16ba 0x1d4c33a867103a6) (w 0x1c3c4c68560883b 0x107433d81891632 0x75c515882d16b6 0x8143bb8825105e)) (q (w 0x19c40e982030f32 0x20aa20ec7530cea 0x2e94281850b09fa 0x374416882316b6) (w 0x2094417818b0312 0x80c3cc82050eee 0x1d4c33a867103a6 0x26844174975883a)))) (q (q (q (w 0x1d4c33a867103a6 0x20f41bb83bc931b 0x26342b0870f0d8e 0x1e64102877716b6) (w 0x20bc412841d0406 0x19c40e981d70ea6 0x1c2c491498d8cea 0x208c1d183bb0d8a)) (q (w 0x1ddc4c6882d0322 0x10741018799040a 0x20bc41289750cf6 0x19c40e981d70ea6) (w 0x19745b1441d8cea 0x2e9438782e105d6 0x158a175c3a30ac2 0xe8c17582ad0282))) (q (q (w 0x834416882316b6 0x5dc0c581890f32 0x57c33a88310fb2 0x20d2156c41d0146) (w 0x2e9c175c8290bc2 0x272433a883316d6 0xab433d81c70a06 0x20e41bb8918838f)) (q (w 0x10741008777107a 0x71c2b0870f0d8e 0x20e424781128ce3 0x19c43cc841d0cea) (w 0x44e0e382ad0cf6 0xbd40e3c9151561 0x20f441c851306ee 0x15143cc82010eee)))))))) (q (q (q (q (q (q (q (w 0x205a089c41d0226 0x1e6410683a3163e 0x20b40c8817d1046 0x19d4156867b0226) (w 0x71a089c41d0146 0x2ca441e883906ee 0x4c4415850b083a 0x25c433d811d0eee)) (q (w 0x209433a811303a6 0x5e42644113905e 0xab60fd882e838f 0x71c3cc81f5105d) (w 0x74c1568777023a 0x19d420e811303ae 0x71e2ec88048227 0xc0413c859b1041))) (q (q (w 0x71c16f82dd0562 0x44c0ea802b0052 0xab641c80a30cea 0x3dc1568b5d04d1) (w 0x4c40148011104a 0x44c0ea811d0eee 0xe6a134c82f0cea 0x281c4c742ad8536)) (q (w 0x7440eb81d50012 0x9a441286750226 0x1c24416441d905e 0x15843cc853f0a8a) (w 0x26ec3a987050406 0x20e456c84ed091e 0x4ac3bb882b0a16 0x10743ed811701b2)))) (q (q (q (w 0x7440eb81d501ee 0xf5441782690226 0x20b220ec67508f2 0x20ec11b84a1085e) (w 0x20d423d860f0b26 0x24ec1ea859f0c2a 0x2b6427586310c5e 0x20ac4dd891f06ee)) (q (w 0x4ac38287070eee 0x159408b80d901ae 0x20f45038839131e 0x75407b841d08fa) (w 0x19d408981d103ae 0x206c4178269104a 0x144c1bb8b688227 0x5ac0b6865284d3))) (q (q (w 0xb8c172864a883b 0x20e414b81c685c7 0x1d4c04582da85cb 0xb8417482f5100a) (w 0xb941cc839d0776 0x209441c870f0d8e 0xb940af852885cb 0x1c1437b8b111046)) (q (w 0x1ee420c842f105a 0x16f416f42e58226 0x2e92264c2510b3a 0xdc41dc46718a8a) (w 0x10944894371873e 0x19ee19d839a8ceb 0x2c3ed47098732 0xe9a40bc833001a))))) (q (q (q (q (w 0x23ac053832f055e 0x199435d83bd0776 0x1c3c36a86c70d0a 0xbd42a085430a8a) (w 0x1d4c4168ab1091e 0x1a4045842f088e 0x23ec23987b9104a 0x174c40288370226)) (q (w 0x209c41988390bb2 0xfcc1e685031062 0x2064414840b080a 0x7a4172855e814f) (w 0x1ee40458753091e 0xabe2ec8691100a 0x20e415784731051 0x102c28184791052))) (q (q (w 0x101405388191052 0x2bc2053c82f14be 0x1c40b42af8a8a 0x136c268860a865f) (w 0x16f41d88398874f 0x1e6438d882302be 0x1a145ad87390382 0x20bc558870f05ca)) (q (w 0x140c41985d5106a 0x20b423981130f72 0x11e40348a5f1576 0x7a441742e59072) (w 0xb9608987b905ca 0xb943a9808b161d 0xb72172c81b08f2 0x5c438f46658106)))) (q (q (q (w 0x1aee14b83988d23 0x23ea1d3c56b074d 0x1a14411873900d2 0x2ac4402870f13e2) (w 0x20e43a985d903d2 0xf4c4b484550926 0xb9405385031066 0x44c3dc88191052)) (q (w 0x2c3c0458498902f 0xe743f1491388f6 0x250c32282db0e1e 0x20942db85bd088e) (w 0x176441a88050e36 0x244c23788390baa 0x20bc40b83d109b6 0x23a423e80a70a06))) (q (q (w 0x2064414883305ca 0x71a3f1c1130f72 0x3743ed8839012e 0x256429c88fb00a2) (w 0xb944748b09085e 0x71e40c88291066 0x297c0e387e31059 0xb96048847a838f)) (q (w 0x17140e3859105bd 0x174c41a88370532 0x1f8e04888390baa 0x205e53d825905bd) (w 0x1f8e5878ac30fc5 0x206635c84a113fd 0x152a489c9cb1285 0x434380890903d6)))))) (q (q (q (q (q (w 0x11c210830b0d9e 0x206429583870882 0xec4411882502e2 0x1a1425087d90346) (w 0x1bbc4fd86f50cba 0xb7a2a5c39d0d72 0x17d456546cf805a 0x20661d385188e03)) (q (w 0x11dc0da841915e5 0x1474045820709ba 0x152c3a9847d0a32 0x15043cc8ab10aca) (w 0x209c022853f16b6 0x1ee42d9845d0fb2 0x2f42ec88050226 0x12843f183e90fb6))) (q (q (w 0x26ec38286ef13f6 0x29c40c883b0d72 0x20d41f2882b0a06 0x71c1ea88390baa) (w 0x1374223882489bb 0x20b45848518888f 0x1d1a26ec0a7088e 0xf4c0e384dd09e2)) (q (w 0x29c223882d1612 0xb7a053c82f1066 0x14d20e3c2dd14ae 0x297a223c53901ba) (w 0x40450240a7814e 0x152e122859489bb 0x11e2053c0a71035 0x26ec52147478132)))) (q (q (q (w 0x2016225843a8fc7 0x206629589fd09cd 0x17142e0844f086d 0x146c1e6851c9233) (w 0xcbe419832e8a37 0x6d228ec321072d 0x2482491c3b102fe 0x6ea2d0c2e90b42)) (q (w 0x2f8a49dc1b7019e 0xb624bac7db12d6 0x36c1ca498d848a 0xaf4033498f8732) (w 0x1f6a15ec1b3036a 0x7024d0c0d515de 0xf741e949ff82c6 0x1e4a4d2c9a5140b))) (q (q (w 0x21423a4a0783ea 0x21423c4a2b87ce 0x271c29b4a3f87ce 0x190632083989487) (w 0x295e27c881309fd 0x16742cf8239129d 0x8c10d494f8b26 0x136429b4ac381ae)) (q (w 0x10145214af387a6 0xeea587c50109fa 0x26bc1de4a5b94b6 0x2c6661684fe935f) (w 0x86a58fc1310fe1 0x134c5f24b2981ae 0x100c5acc53d0a72 0x182c19f832296b7))))) (q (q (q (q (w 0x201423c4b5d8c26 0x71a5b1caa5100b 0x11e25b4c2df00ae 0x2a74552897d92fa) (w 0x4ac4fc4b7587ce 0x2e0620283ee93f3 0x184a5c7c50109fa 0xcfc3094b918966)) (q (w 0x184a5dbc4b30c16 0x2ede2598bb70646 0x2bca5e8c2951759 0x93c1b04af3958a) (w 0x86410b82de97cb 0x2640988b7497db 0xf9402d881696eb 0x26ba5fcc47908ee))) (q (q (w 0x23c60d49af86d6 0x1674139825497fb 0x16945274c038b26 0x303e0fe8782981b) (w 0x74a608c987039d 0x39c0ab4c1b8262 0x30be17488b69843 0xf9c54e84d109fd)) (q (w 0x29560c78a549863 0x28c25b7c09516dd 0x15543d24c33812a 0x29be5378384986b) (w 0x3162e280c50b7d 0x166a61bc12b039d 0x4ac3b94c398822 0xf942ce4c3b8f02)))) (q (q (q (w 0x11ec5ad8476987b 0x30fe0c781d096b7 0x300a620c3e107a5 0x10bc2e24c4387ca) (w 0x9bc194835e988b 0x311e5e68257045a 0x26ba2ffc3070bfd 0x114c24c49af85d2)) (q (w 0x312e183834e9893 0x15ec2be8bef117d 0x2a4c4be8aea989b 0x13c447d497d87ca) (w 0xf942cd4c4f89a2 0x104420384fe98a3 0x1afc0ce834e98a7 0x13f40138b8098ab))) (q (q (w 0x9c2ce4b818a02 0xf845794c57804a 0x13fa579c50109fa 0x11c40624c5987c2) (w 0x31762aa853898b7 0x10c45ad4c5f82fa 0x12f4269853898c3 0x2409d4c639626)) (q (w 0x2b3c24c4c658006 0xd740978b2898cf 0x134c25e4c6986c2 0x31ae06c860e897b) (w 0x1712636c40507e1 0x13aa227c5c1089e 0x7a43ab4c6f821e 0x1eb2638c85d0f7a))))))) (q (q (q (q (q (w 0x31ce42887cf02c2 0x1f72568c10f15a1 0x1f76425800b000e 0x31d608e809303a5) (w 0xb6263bc18b13b5 0x2c0038219042e 0xb640288b6498f3 0x343ee4c7b85b6)) (q (w 0x31f64c78c7a8fbb 0xe6263cc00d18f1 0x134c25f4c7d98fa 0x2c3694c7f8a5e) (w 0x1f2400687c9000e 0x2c00687e09903 0x1f82641c861000e 0x6240ea4c858126))) (q (q (w 0x24c1144c87822e 0x2346424c89811a 0x24e649c862e990b 0x74c530809904ad) (w 0x6240c687e084af 0x32361f4802e9917 0x1672647cb9f07d9 0x15ac2ca4c918ad6)) (q (w 0x32561a083949927 0x325e13a826f05b1 0x2f6264cc20516cd 0x134c25d4c9b875e) (w 0xb7c14681c6993b 0x32862e685c0993f 0x24c0ea4ca3851a 0xa2453c8398994b)))) (q (q (q (w 0x325619c8c94994f 0xb5e13a826f05ad 0x120e241848f1115 0x1fc2654c24d05bd) (w 0x32ae424818d0312 0x32b63d885130edd 0x32be42485450f35 0x2e3a658c177186d)) (q (w 0x62461b4cb3896e 0x21c046800e986f 0xe4416f4cb58126 0x4c46524cb786c6) (w 0x32ee09989e89973 0xe6a65ec24d06c5 0x2044f44cbf81be 0x219a4f4c13300f6))) (q (q (w 0xa3c1cc4cc18902 0x74402983989987 0x2b0c1cb4cc5831a 0x1bc422c4ac383a2) (w 0x2b0e6628ac28de3 0x294e0ad8a5302a5 0x217248cc2971231 0xa5c2e24cc58a16)) (q (w 0x332612882dc998f 0x90c3324ccb98ae 0xa5410c8c81199b 0x1f410b4ccf8512) (w 0x333c16d82d90106 0x315662a83b6999f 0x3346011802905b9 0x14e2669c3af0729))))) (q (q (q (q (w 0x55266ac435030a 0x10442d84cd78072 0x24aa66dc27d19b3 0x2e0a66ec411080a) (w 0x6e266fc4250b96 0x17643e74ce1873a 0xa64672c7b719c7 0x12c436984330b8a)) (q (w 0x16c45e54ce78ad6 0x2c32674c22b051a 0xf7466f83d319ce 0x274c2b587c907d2) (w 0x1fd628687f4961b 0xa4c6018b8b1901 0x167413980030532 0xa4e586892b0ad6))) (q (q (w 0xc5c36982510539 0x1884305860d01be 0x2c342b5859d0462 0xa3467242938526) (w 0x167413982931902 0xa4e586892b0ad6 0x944369843313a5 0x16743e785d90f6e)) (q (w 0x15ac14985c5161a 0x337e2e68c808f6f 0x24ac2ce82730632 0x15ac14985c1161a) (w 0x188466f47b78f6e 0xa4c2e087b70c1a 0x2c34495859d04e6 0x1640d042938ad6)))) (q (q (q (w 0x24ae21784768f6f 0xba586c40d0b61 0x337e049812f049a 0x339e284850d0f09) (w 0x339c3c8850b1175 0x224c289878099d7 0x33be662885899db 0x33b66758ced1141)) (q (w 0x2cb627c84071659 0xca2678c05305b1 0x33ce1b0835d01ae 0x2fe267ac50910d5) (w 0x33c416e4bf98122 0x33de14987d099e3 0x128422c83090c01 0x9e413982dc99f3))) (q (q (w 0x33f60958bec99f7 0x33fe1e5843b11d9 0x2ca2680c2d50735 0x340e1cb8399052a) (w 0x26a2682c69f0dc5 0x7440e7802300f6 0x7fc3e349a993ba 0x5724a4c9490e9a)) (w 0x7dc4ca4d0781de 0x9958746 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14499438098204019736582),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(13,846849518089030855946956030024),(34,1282437145588709876344517400990511179273355296),(47,134706483552362),(83,14564114486),(98,8670987639222433071242),(100,1425454),(116,64383048328715367900954771),(137,12215115830),(160,480495319308519437382797690381242216980506),(205,981886983952629915),(206,3383607),(210,11806425149669892284448),(227,8633913992245169733770),(263,10847144907794660253702),(265,282280554095039643588122443794),(266,194620672491619),(267,91819019944070),(268,94018043199622),(269,98416089710726),(270,124804368777350),(273,14905419600110310195234),(274,92918531571846),(275,95117554827398),(276,99515601338502),(283,16242262243),(287,12027736546106405347334),(298,819750800968704134),(299,69520872336584250657857686),(300,1035927981128999046),(301,1035927981531652230),(304,212523165492200682788326650029407069528578917757329434),(307,8486466158039661658246),(308,36573585126059736060657689),(309,125732122414916735919767560),(323,10994736874783114616842),(329,1094503917570736158),(334,837765199746654346),(335,1053944579064430763),(336,8633918497494601515146),(337,1053944578930204810),(342,1058448728715903115),(343,29319808829438021958082586),(346,8412683683694915035271),(350,544755278406032920444406988938),(351,129206173802669),(363,833262149740863630),(369,117269494144196338226946082),(370,932356186829086859),(373,126457663111222),(382,11879694480),(383,102815746965555),(388,3039575),(389,262466865186225991416331452422),(390,11289920815357093109778),(401,837769598330101906),(402,1089973376620331187),(403,1089971177462849682),(404,1089973376486105234),(407,819754099772031030),(440,11806208973589042167833),(467,1094503917571219669),(483,8965964399367460831366),(484,14794739153262386675778),(492,118211795427475),(521,977373487780929670),(526,123615100291544634567647238),(528,12175328513094859710474),(540,8634062630277010899082),(547,120960977551507),(551,129207784546474),(556,12618090910408166268950),(575,12986944725439193096224),(577,113256207884305),(593,12470404365078758055954),(594,12470512451469814947858),(606,1089992620221554834),(612,71032915212461105579409543),(622,26599578080260235488075790),(637,68916704763853643288092819),(653,14564376728),(654,1094478076094660755),(677,1044962122311000233),(679,1026942225773822109),(692,1058442130840871051),(694,15705358563),(695,16242229475),(696,16443400371),(697,64685206127272410331078795),(699,1639370194860736556),(720,299615645461891771489036132384),(723,1067478470241165512),(725,2271889873848535090615370251567138),(726,15638249672),(727,15638249640),(728,15638003880),(740,95667176218673),(743,8412683683694915084441),(744,130307833036972),(755,14610325767817192390702),(763,93696068076206599713513494),(765,5903674262249538740366),(767,13651113095329265180727),(781,1675403390463148084),(782,1675405039931916340),(786,134706416484532),(793,9039999100033639825473),(795,36574286156395326617550880),(800,1103503417291391130),(801,1058470172078719165),(803,14351864145614343323654),(804,936862532081139847),(805,14315123789751604543522),(806,2312442300355490579888528234397714),(807,14942159955973048975366),(808,843872),(809,15089733908562725388294),(810,15089887040847405711394),(811,3449143),(812,3481969),(813,3514655),(814,3547451),(815,1884224),(817,1884267),(818,792729752825897095),(821,3318037),(822,8670739917045080899614),(823,3350807),(824,29319808829428677921341469),(825,3547417),(826,1058459725644292241),(827,3416349),(828,3514653),(829,851283146058317978),(830,12987016787981636935697),(833,2810177),(834,3547423),(835,14499591230488700059682),(836,14647165183078376472610),(837,14794739135668052885538),(838,14499591248083033849922),(839,3187043),(840,29319808829436374502596625),(841,3186983),(843,3350823),(844,3187015),(847,3350827),(848,968374535870169230),(850,824246703410593939),(851,2892087),(853,1896046233139855382),(855,3547447),(856,15436562490),(857,2810171),(860,12618090910408166268998),(861,1058449279075868826),(862,80273610948675),(867,3547457),(868,14647165200672710262850),(869,2028448957264014187361744988487686),(870,3285347),(871,896312544523829383),(872,14942313105852063088706),(873,711649014735487006),(874,15052993570294320398402),(875,1035908187906162790),(877,981870488190722141),(878,972895730972352647),(879,3187019),(880,1089951383434608754),(882,3383631),(883,113813010628679),(886,1040449725516931207),(888,284755528881373903497283764246),(889,3514711),(891,3383643),(892,2842911),(894,3514715),(896,124807925784691),(897,80273610948720),(900,102816485294234),(901,3514721),(902,702641815480746012),(904,80273610948728),(905,1053922586415644778),(908,3383655),(909,1040456873416532166),(911,3579064710499651502097),(912,3579060201952221806617),(913,1917102),(914,3383667),(915,3416435),(916,3449203),(922,8966104026902922125513),(924,10551947470165694996494),(925,109412615340170),(928,1950089428668301334),(929,837771247530205330),(930,8412526043962317013138),(931,936862535235526815),(935,11806208973589243494429),(936,824246703410585742),(953,684627416971264024),(970,20106703344301110340738612848971055138),(986,1053958323832209555),(987,8043694749126906568850),(1002,932333094467453073),(1003,15638143153),(1005,819735405792378934),(1006,8412553066109837049914),(1008,80273610948672),(1009,1544801199621603384),(1011,927821796849270862),(1013,963869287847886934),(1014,981864992377716826),(1016,80273610948704),(1018,4464634531228745654297),(1019,15436021873),(1020,1896081970556502072),(1022,86441553801710807428620317),(1023,133605831188693),(1025,133605831123122),(1026,70730204160228680669446282),(1027,914325292021031050),(1030,12765561280206010277917),(1032,8966176092744169619654),(1033,116009685147786),(1034,68613440138143526198296711),(1035,8486322025257252274310),(1036,27506309415048039130251290),(1037,13825916982),(1038,972895730904776839),(1040,126456051933238),(1120,1884280),(1137,1094495120471548102),(1138,15436726385),(1139,126453434687504),(1140,125359158403281),(1141,86441775180659589822799886),(1142,113813011112078),(1143,932356186828955787),(1144,1884334),(1145,1425511),(1146,3383583),(1147,2629919),(1148,1445673074652561430),(1149,8412692695292820635790),(1150,86441553801713007995387935),(1151,1884256),(1152,126454038577241),(1153,12214599737),(1154,1292568831210160160),(1155,10201464921),(1156,10551947470165694996502),(1157,708167595791306944670606041110),(1158,6420237140058287759494),(1159,846779546229465235),(1160,1058459725644046478),(1161,12654903332112488210463),(1162,1589806406348177440),(1163,1292568830941724704),(1164,71032730812578761746538634),(1165,15436283993),(1166,2892063),(1167,3449209),(1168,36573843362462369216593952),(1169,8117409653533988520083),(1170,837722313356206107),(1171,119311240405144),(1172,983143),(1173,1058466322915647630),(1174,1589788262728384526),(1175,117659422040150),(1176,1026940026482163865),(1177,3383611),(1178,1040440377856114857),(1179,29319698112917294823981078),(1180,36574286124867380446691360),(1181,8117414157133615882380),(1182,36574286124865180886564896),(1183,702623118883528763),(1184,100615380738099),(1185,12986944725439260139551),(1186,126454441320478),(1187,1035907085978312785),(1188,86871082803233),(1189,932341341542989963),(1190,10604044318),(1191,571996609764109550677930729494),(1192,2028448957264014187371642338213922),(1193,126458199416918),(1194,15436824666),(1195,871575682010008341325995057232),(1196,1058466873409683663),(1197,1044962120431952007),(1198,1040456873416392902),(1199,1058448728514674830),(1200,8670902062582974505095),(1201,1094495670428688586),(1202,932356186828841099),(1203,103366643761179),(1204,1026940026280878283),(1205,1094477525801844870),(1206,1026937277300465809),(1207,1094478076094898346),(1208,87971601735822),(1209,11437526296992653131814),(1210,601707171482019217629267410998),(1211,10551974489564368805902),(1212,837771247731761298),(1213,2629947),(1214,8523422700980246069390),(1215,1044962122311065775),(1216,19647258394216945615552526),(1217,102816283861146),(1218,968361891486441614),(1219,1040449725315375251),(1220,932341340871843994),(1221,963850593868234838),(1222,1040428282691272873),(1223,103366643761299),(1224,55314591967526261657600136),(1225,2892097),(1226,29319845686888028321480733),(1227,1292586425543950368),(1228,2892123),(1229,2842939),(1230,3416379),(1231,2580767),(1232,62871780391747587306209334),(1233,1040449725382910154),(1234,69823878784447326914666650),(1235,716150962276384814),(1236,56523185741244514390122582),(1237,36574286084320138514333728),(1238,2629943),(1239,279794095952418218034696757270),(1240,2810167),(1241,1292563883072208918),(1242,3449175),(1243,2810143),(1244,26599578080260235488083990),(1245,3383639),(1246,941349639705297048),(1247,2547999),(1248,7896026205551691227270),(1249,117659958689849),(1250,1040432131183337622),(1251,125359158419656),(1252,117659958714422),(1253,2892119),(1254,932333094467485835),(1255,932341891634380959),(1256,14315123807345938333762),(1257,13825720350),(1258,13825351744),(1259,1687616),(1260,788217906391629963),(1261,720663361889706131),(1262,842261101920067731),(1263,133606032556210),(1264,103366643826827),(1265,29319845722916825407553568),(1266,986391133402873998),(1267,716152614697943104),(1268,7932924197847889485967),(1269,1058448728581857446),(1270,788217356300238987),(1271,842269348257251467),(1272,1062978718233223343),(1273,932341340804694166),(1274,2580791),(1275,1094504467595583658),(1276,986406526632845459),(1277,3416411),(1278,2842967),(1279,10551947455322220896270),(1280,1094503917571162290),(1281,62871780463815627174445190),(1282,8523422699330979070151),(1283,5829873742162616893457),(1284,15704768542),(1285,1044962120432017583),(1286,1040432130981970062),(1287,8634058125577939419334),(1288,8929260079443331440723),(1289,8486340029205837258813),(1290,13825851456),(1291,19647110820264355939139598),(1292,1058448728716075162),(1293,116560246309013),(1294,16309330130),(1295,932347939015483531),(1296,100616656593031),(1297,1917031),(1298,8486340030308973068315),(1299,842274297670213779),(1300,977394931881607310),(1301,7933036814230610911367),(1302,15704899680),(1303,14295900304),(1304,1040445877024571527),(1305,11806208971939372072977),(1306,716158662750707862),(1307,968361341596418201),(1308,2842935),(1309,3039543),(1310,968387732895285383),(1311,968388282986668167),(1312,65289669010057027776749704),(1313,1026941125658214554),(1314,299610809205174961963494801433),(1315,113812742193233),(1316,102816753819802),(1317,19647258443769736931311642),(1318,720663361889640587),(1319,2028404384168011861222355525255174),(1320,87421510336535),(1321,455616342022563348727372857480),(1322,986375739971518560),(1323,972895730300936330),(1324,83567246254135),(1325,19647258443765338347929626),(1326,19647258443769736394440730),(1327,15704965174),(1328,932333094467453063),(1329,129207784136843),(1330,1058466322848465038),(1331,129207784038539),(1332,13872496541113814548536),(1333,96216797241383),(1334,1058448728581857422),(1335,18136064262251954405949466),(1336,711635265403674654),(1337,13651108582383788974135),(1338,1026941125658230984),(1339,990912328639144083),(1340,103915594293390),(1341,96218677321870),(1342,11585073225236054728730),(1343,986391134678106271),(1344,932332543839166510),(1345,1058466323049865370),(1346,113647550331341190040584248),(1347,1040455772025438313),(1348,95667175825457),(1349,79169199677487),(1350,35188197744665),(1351,932336942758183047),(1352,1094495120404332698),(1353,1040449725315760270),(1354,118211594215559),(1355,1026942225639637192),(1356,936862535503962271),(1357,99517681959056),(1358,968389382498336903),(1359,101716906582168),(1360,13872496542762007986201),(1361,1058460275534569670),(1362,932356186829086879),(1363,1035929630799093894),(1364,69519986937908557633470598),(1365,8486326530506415587462),(1366,1094477526070509718),(1367,1094477526070542490),(1368,12987016787981636993041),(1369,932353984919879819),(1370,1094495120471548054),(1371,129207314784410),(1372,9003105606939157643476),(1373,1058466322915647686),(1374,118211594494102),(1375,1292586425544015904),(1376,29319845722898681519357974),(1377,6936818032816711483543),(1378,120410617782426),(1379,10551929440923711389721),(1380,1094498968359362743),(1381,133056142303399),(1382,27808651491856696322809878),(1383,127007620407462),(1384,26296202859679909463449614),(1385,15638003897),(1386,986391685037965471),(1387,1544788004408262688),(1388,29319698144468883111936022),(1389,134702725243050),(1390,26599578080272879938953242),(1391,29319698112917294823981070),(1392,15436529718),(1393,10551803340134145040406),(1394,716158662280880270),(1395,8043618171440365387911),(1396,564565645462391544464620978314),(1397,1040449725517127830),(1398,1094490172064940138),(1399,114363102093451),(1400,29319845736440270149648410),(1401,69823878784448976383066262),(1402,129207784661197),(1403,129207784562893),(1404,936862535235395729),(1405,716156463458951310),(1406,12214255663),(1407,1099011914909311159),(1408,5866758253904959512718),(1409,5866758253904959512715),(1410,1040450275608486035),(1411,1292563883072307222),(1412,1058466323519676623),(1413,8966176068551893532811),(1414,15638077608),(1415,8412701704141543784598),(1416,12765561280205473407007),(1417,986403780672577675),(1418,819690870134980633),(1419,1094475876803010707),(1420,73148055835491134084399250),(1421,1058460275534053515),(1422,87421510402081),(1423,7932816107058786025568),(1424,118761685926023),(1425,113813010128967),(1426,114363102478471),(1427,932356186828890247),(1428,98416425255046),(1429,579421832554398342737652990090),(1430,8597218685024632193230),(1431,11437373169657520209951),(1432,1589788262728417294),(1433,29319845686869884500393998),(1434,73450951463264434129682638),(1435,36573843362462369485094944),(1436,8486331036855090659496),(1437,1067482319605629128),(1438,8670992145571644792974),(1439,94907170881870340119027738),(1440,10551929453568162258970),(1441,289712427268365160154757873716),(1442,824256049930616982),(1443,29319845722928921511723030),(1444,950360688727310483),(1445,896316943107408007),(1446,1044962122311065769),(1447,1585381974309797920),(1448,1040450275608510671),(1449,1094503917571096746),(1450,10551893412126692425745),(1451,1040455772629418119),(1452,8412701700842472407194),(1453,8412701699742960402574),(1454,8966135548799832473746),(1455,299616249518986732073845473305),(1456,1292568831210225696),(1457,579421832480570821402724253834),(1458,91819019985034),(1459,720663361621205127),(1460,8633913992245169840270),(1461,8412683685340961161351),(1462,123616834470152191827386402),(1463,932345738918355079),(1464,968389378673074311),(1465,29319845722916825407553565),(1466,8412683685342639022215),(1467,972895731106177177),(1468,125359158263965),(1469,1666456664415027250),(1470,11806353092076122865689),(1471,8929206035155875692742),(1472,8486470663288824971407),(1473,1094504467595583690),(1474,133605831139541),(1475,1044962121573015718),(1476,133605830860978),(1477,133605830877365),(1478,127006881923177),(1479,8486470663288824971398),(1480,1094498968963571890),(1481,222108463186019),(1482,62871706699349633019265160),(1483,1094493471136735379),(1484,8523422704279586791623),(1485,1058466873409224843),(1486,134706416484531),(1487,127008761258150),(1488,1103503417291456666),(1489,986391685037965469),(1490,29319845722916825340444701),(1491,1040450275608019079),(1492,1089975025887764626),(1493,73146911988722182323912850),(1494,8929066404872709161106),(1495,29319845686869884500394006),(1496,133605830910133),(1497,846779545692643467),(1498,1058449279075721355),(1499,73450582456316567458594962),(1500,63475173277808086433841299),(1501,8929215044004330766538),(1502,8929264583050610270409),(1503,1094477526137757862),(1504,1441253589946695712),(1505,2150183021712667094620374800023562),(1506,1040450275608092807),(1507,972895730300870791),(1508,8929215044004330725581),(1509,8560329705972183711912),(1510,8929061901822569136274),(1511,73148535320217265558929543),(1512,73146911988719982226849931),(1513,7637735753124997619758),(1514,1040450275608289415),(1515,1094495670428213395),(1516,8929070911221921120426),(1517,29319698144468883111927833),(1518,842273746773524627),(1519,65288783422205408773849233),(1520,960671696029296940649682370594),(1521,1094498968963268755),(1522,1040432681274695830),(1523,1094478076094898330),(1524,53199119357155448965939336),(1525,932332544577454225),(1526,788210208669253766),(1527,1044962122311327951),(1528,8670996651920655474888),(1529,8296297843674519892463142905856032),(1530,2150183031385254387290908018622474),(1531,112443752355270242096283730),(1532,64987437582166171482939526),(1533,1103511116020621519),(1534,932353985255563403),(1535,10551929453568162258958),(1536,1103484725191131290),(1537,8523413684433464967302),(1538,8412701696994047139994),(1539,8929206035155875651785),(1540,936862535503929483),(1541,1058470171206344843),(1542,164714113796514690470278985388312387207174),(1543,8043465016613079097377),(1544,69823399115029624413929619),(1545,931027628072796158036596424736),(1546,1026942225639629000),(1547,1094495119531794579),(1548,1094493471136465043),(1549,968361891486351495),(1550,851282596369686674),(1551,1094477525197996179),(1552,65288783381671362860073107),(1553,113808983597127),(1554,1040445326933213319),(1555,990912328840200339),(1556,1040455772629557383),(1557,1044962121035997319),(1558,1089990971155439762),(1559,52780920610863),(1560,968391031765778567),(1561,1040445877024710791),(1562,121510732496924),(1563,968376734960574611),(1564,1040450824424702118),(1565,48060409819999336426815512),(1566,1040455773166624934),(1567,986376289995833483),(1568,8523422700980582056135),(1569,69823804979453883109982342),(1570,1058470171944542378),(1571,599232499111764944048062873734),(1572,121510062260368),(1573,11437499272096421175334),(1574,125908511481958),(1575,8412692696942356586638),(1576,1044962121573064870),(1577,128107534688406),(1578,19647258430258388293517350),(1579,127008760782983),(1580,1040450275608436886),(1581,581900130410785320858819879050),(1582,120410080518298),(1583,120410080534685),(1584,8412701699739739078795),(1585,599229175598864247485581377675),(1586,963870386017198219),(1587,1040446426579255440),(1588,828762947891486858),(1589,1099011911687790739),(1590,1035947225669755014),(1591,12617969311018801094687),(1592,86871082795041),(1593,837756402579406875),(1594,788217906391621767),(1595,986376289995923603),(1596,8412526042313250930856),(1597,792729753094414482),(1598,846779546095444138),(1599,1089992620019769490),(1600,810742502202261534),(1601,98967590600768),(1602,788217355763310656),(1603,842260551761551502),(1604,815247750492995727),(1605,842260551895662656),(1606,69823103782471361639809159),(1607,69823804974949734867583110),(1608,1094503917571063974),(1609,1094503917638443174),(1610,102816753819818),(1611,101716571013289),(1612,716156463458951303),(1613,8929066404873380405418),(1614,995415378779332754),(1615,6862977020473640075402),(1616,129207784284330),(1617,129207784300717),(1618,788217356300238983),(1619,842269349196808334),(1620,824254950485901447),(1621,716157561896435770),(1622,702645111263797276),(1623,837755298839748666),(1624,968361891486474387),(1625,73450730012249808406995078),(1626,788217355763310608),(1627,56524034363536096271450254),(1628,968370137823658119),(1629,7932924197847889428614),(1630,824256600088952967),(1631,950362337122140307),(1632,53331750412352),(1633,846779545893945483),(1634,48934106431513),(1635,1058470170803527855),(1636,1040428282691043463),(1637,1040455770549117063),(1638,792729753027223687),(1639,463043982848657011876903919646),(1640,96768768532615),(1641,102816283992234),(1642,1058466873409249419),(1643,65289410570967669760229521),(1644,15638143144),(1645,15638143161),(1646,1094503917571219657),(1647,7305734908138730094727),(1648,8117274542246028476477),(1649,10603585566),(1650,11678236702),(1651,83571004612695),(1652,71032915316044996990574763),(1653,10201276503),(1654,14362542169),(1655,117653717385241),(1656,96768768655499),(1657,8929061902373466046630),(1658,53332287348800),(1659,1058472916629209118),(1660,34760233285634986286137366),(1661,128104850071694),(1662,64986219880867479893917830),(1663,8634058125027780444298),(1664,6899884020519520125071),(1665,6936818041062713122950),(1666,2711851),(1667,65288783476248604570755208)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2533055,get4 s2533055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2533055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x201a63fc0dd18fd 0x22c5e94807809e 0x25264a48c7097a7 0x32623a2c00d0e89) (w 0x4d465e4c71823a 0x2f3e0028bce9933 0x2fd25edc50b17b5 0xc5fc4bf58782)) (q (w 0x1e562ba879497f3 0x9a25e8c00917a1 0x2645b1426983fa 0x5060b4814096c7) (w 0x1f722e8c2b70ba1 0x8c5b847dd9096 0x2dc61268bcc9097 0x65e0018005032d))) (q (q (w 0x2d6a573c00315cd 0xadc1514cbd885e 0xd7a2ddc5bb00b6 0xfbc27f4d098676) (w 0x342e0bb86a487df 0x3436094831f06c5 0xc7c641828b044d 0x33fc1f84d0f8626)) (q (w 0x344602d826699ff 0x11dc1ea84191031 0x34560f8879c9a27 0x16c268bc05718f5) (w 0x86a68cc595173e 0x5e40e84d1b8126 0x347e08f81ce9a3b 0x17042df805b0539)))) (q (q (q (w 0x31a41268216853b 0x4a40978bec98d3 0x1d8424288809a43 0x25c04886d2890b) (w 0x34960158b289a47 0x2fb2693cb2906b9 0x343884d29801a 0x34ae46680070016)) (q (w 0x99a647cc8f0b39 0x34be0018d2d8866 0x34c645184591125 0x662699c29718f9) (w 0x14404e4d3581aa 0x2c006821c9a6f 0x1d1269cc57b000e 0x3410b4d3b861e))) (q (q (w 0x66269fc00b1a7b 0x35064c7839900b2 0x182a612c0971849 0x12cc5904d438966) (w 0x3f607e86529a8b 0xb7a6a3c4330b89 0xac1b04d498106 0x2efc014835e9a97)) (q (w 0x34ec1af4d4d863a 0x2a5a6a7c029048e 0x2a5e27e8501080a 0x166a6a8c30f06fd) (w 0x2a1a6a9c56d07d6 0x8c1b04a8787aa 0xf7c23a4d55804a 0xe6c0288a789aaf))))) (q (q (q (q (w 0x49c3b84d59872a 0x357613c8d189ab7 0xd726afc12d06bd 0x92469d4d61849e) (w 0x31ea6b1c35f06c2 0xa4c3e64d658326 0xc1c1a84d678fa2 0x325464b8d389ad3)) (q (w 0x358c692835c9ad7 0x9242ca859d04fa 0x35b61d583969a4b 0x2a4257fcc0115fd) (w 0x30ea600c05700b6 0x1dca61dc4e30262 0x1c3c3800b001a 0x1c38947878f0e))) (q (q (w 0x230e461800d0016 0x8626b7c289131d 0x1f9a6b8c00d000e 0x2214006800b000e) (w 0x35d6188835c9ae7 0x35de2f185df119d 0x35e60b881610f45 0x35ee11c828305b1)) (q (w 0x35f608780ff0f01 0x2c00680070fe1 0x5a40b887929aff 0x360e0b1879a9b03) (w 0x35f43bb81011055 0x7840f287609afb 0x361e005800e9b0b 0x1b5a6bfc8b11afd)))) (q (q (q (w 0x22fc005800d000e 0x2c3e2598b0e9b13 0x101e203841111c5 0x35c10d84311659) (w 0x3514471860f0b1e 0xf4c60a84df0ffe 0x2b145878a91080e 0xd4a208c4b30a6e)) (q (w 0x48c594458f821e 0x18ec29c47ff86ba 0x10d402980510b86 0x32861488ca0965b) (w 0x73a6c5c29112dd 0xeea6c6c1d10046 0x78c1dc4d8f85d2 0x353c1b04d9186d6))) (q (q (w 0xe1402182869a9f 0x31ac1af40438706 0x2ca46354d93863e 0x46c092821898d7) (w 0x365e2e988b69b2b 0x12842ff4d99916a 0x2a2c2e488668bff 0xbee13a82fa8b93)) (q (w 0x13f2545c31d0c1d 0x2a7a6cdc0df01ae 0x3940a34a9f8462 0x367629f81b6828f) (w 0x224c4508ced1489 0xddc5be4a458f02 0x7440bc898a96fb 0x1e8463a808712e2)))))) (q (q (q (q (q (w 0x7fc0fb87c30eba 0x7f43c081d703d6 0x36862ea889c9b3f 0x2b0e0bd8ac3039d) (w 0xa5c2e0863d18f9 0x1e840bd89a89b47 0x11fe288847e9353 0x1e043e189a90eb9)) (q (w 0x7f40f581ff03ee 0x48c1b049a983ae 0x17d46794da584a6 0x97e12f820e9b4f) (w 0x34925abc25116ad 0x93c68c8cf10456 0x3344678898a9a4b 0x35726d4cbe5049e))) (q (q (w 0x3496692897f049e 0x36a45f280d706b9 0x93c68c827904fa 0x368444c856712fe) (w 0x144422486d09abb 0x17ac2b285630a1e 0x10c10f820e9b53 0x35a41838c4b0032)) (q (w 0x351a021c933033a 0x37c1c1898b0506 0x87e306860b0606 0x2d5c021889f0c66) (w 0x22642b385d710fa 0x270c41582c3113a 0x1a7c34b889b1aba 0x24cc6d082150e2e)))) (q (q (q (w 0x35744e183bd0d7e 0x186a319c8931b3e 0x18b411c850f1896 0x9742d48d190c62) (w 0x18cc1d0839f0caa 0x1afc360819d123e 0x159c3f48895077a 0x367c450889d1132)) (q (w 0x35744e1882b1126 0x854366872f0e2e 0x64107425d9b42 0x6744b98351041f) (w 0xe7c18283b90d7e 0x1a5c12e82f316da 0x1fa444a82150e2e 0xb0c450889d1b42))) (q (q (w 0x270c41588931b3e 0x211444e85d31aba 0x257a12ec89d125e 0x25cc4c5823918ae) (w 0xe640ce830300b2 0x18f435f898f072a 0x270c2e285c1077a 0x225c69282971056)) (q (w 0x22846d088990ace 0x227449788931352 0x203a182c89b04ba 0xc1417082e91b46) (w 0x97444e85671136 0x346212ec89d0ba6 0x2162182c59519f6 0x5ec5f5425d84ba))))) (q (q (q (q (w 0x18ce14a8d588b53 0x2f941ae80271651 0x9e413e8cfb19e2 0x25fc127859d1a32) (w 0x186a397c9530d9b 0x15dc1ce82210086 0x132c29f84490c8a 0x1a7438e87310c2a)) (q (w 0x36a431685630d2a 0x171c2ea85e90bd6 0x170414b88450443 0xb0c44a886f0b8e) (w 0x1c2c360891f0d7e 0x224c6cf83bd0d8a 0x10c44f44cb9136 0x1b5410f86970d3e))) (q (q (w 0x121c24586150a1e 0x21bc2f9862d0c62 0x171e44d8933112a 0xf4c44f83031005) (w 0xf746258c550bd3 0x167c2ca85930472 0x22640ce88970b8e 0x224420c8b108b8f)) (q (w 0x2b9449584770f86 0x302c3ae898b0116 0x18c423e848f0ab6 0x175c43e8b570be6) (w 0xd3a34bc5d51132 0x8e41ee8c4b0bd2 0x1a5c2cf85950b26 0x225c2e383a30f42)))) (q (q (q (w 0x1afc37b819d0586 0x1b0c32c86c1123e 0x2d5c44d8d9f077a 0x175444c85d710fa) (w 0x18f44c7898a8b8f 0xa5c2e285c10866 0x2bdc5ab85c7108a 0x17542eb889910fa)) (q (w 0x174c265889b1126 0x1cbc41588a11386 0x5dc4ed44cb90b2 0x132e265892e8b8f) (w 0xc6c5ee80d51431 0x257c04b8091043a 0xde41bd8d388bd3 0xaa41c1830306ba))) (q (q (w 0x15da152c2a50742 0x36a42b1871d0892 0xa644a542a98bd6 0xd943ff8be48893) (w 0x1c3c3638577877a 0x17ac52282a50552 0x17a4422889510de 0x11244498d9f1142)) (q (w 0x21f42ea8899049e 0xd8a152c89b0bae 0xfa4181821d0232 0x167c3138a0b0bfa) (w 0x9742f98a450aca 0x224c6cf88a1049e 0x1b1438586c30cb2 0x28342de84768553))))))) (q (q (q (q (q (q (w 0x11f4247875d0116 0x291415485768bd3 0x367c22482a50bd2 0x15ac127889f1126) (w 0x17542eb889910fa 0x203c44d87251266 0x5642818942854b 0x1b1413b80d10e16)) (q (w 0xeec6b583011432 0xae407b8d7d02be 0x70c0e0848f073a 0x8743e1875d131e) (w 0x1a404b80990116 0x132c4af82d90892 0x367c14b85d710fa 0x189c2f942a990b2))) (q (q (w 0xa0c1c445778aca 0x4540b682df0bd3 0x19bc329808b0a26 0x17b436a875d0c62) (w 0x15dc243848b091e 0x8e400c80c70c2e 0x312c11086010bfa 0x225443783071ad2)) (q (w 0x24cc0ce825d0fd2 0x175c43e880f0e4a 0x1faa00cc8a11126 0xc0c1ca83af0756) (w 0xaa411c824512e6 0x1c2c00c8845052e 0x1b0c362891f0cb2 0x270c6cf83bd0d82)))) (q (q (q (w 0x15ac44f88931142 0x67447a85d51132 0xa94415880f1136 0x256200cc8590996) (w 0x176400c40c7938e 0x45625c8a768033 0x62110c0851461 0x112469340198ba6)) (q (w 0xa966d2824f17ca 0x175c44c880f10fa 0xddc3c085d50bb2 0x367c1de83651386) (w 0x1afc42c85d9101e 0x6645088930032 0x226a154c07f1635 0x2cf200cc5d30032))) (q (q (w 0x17c10f44878b22 0x1afc4998043113e 0x224c6cf889b0772 0x5c42514043901e) (w 0x250c1c486010a1e 0x1aa4385899d0e4e 0x87e62583070d5a 0x87c44f83191711)) (q (w 0xe8c3d08ae50f86 0x203c045825d0086 0x1a4c2438893017a 0x1a2432586eb0d36) (w 0x21143f5832b16da 0xa3441589c31316 0x91414182970532 0xb6c11c824f04a2))))) (q (q (q (q (w 0x226443e808b05ba 0x22542ea85f10bae 0xbcc17782e10fd2 0xbd43ae82e9101e) (w 0x228444d88590032 0x10e04381d08033 0x6210fc29905b5 0x24416d40198ba6)) (q (w 0xcae217844684bb 0x71a243cc57191d 0x93416e44a3812e 0x5e452644cb812e) (w 0x17ae21888128aef 0x22722f9c42f1649 0x10942e140198032 0x189e0af89f28c2f))) (q (q (w 0x12ea2fdc1170bf5 0xb7232cc6131006 0x8e44b9466f80d2 0x1a6e08586468d2f) (w 0x187234ec5451019 0x1a4c32544c5898a 0x1afc4998a7c8c3b 0x23b462484768d3f)) (q (w 0x1c3c32e8a7c8d87 0x416082869a8e3b 0x180234dc68f0429 0x854262c5fd098a) (w 0x192c32a868f0e66 0x1cbe6be87c28bfb 0x2d6a3aec56b191d 0x1e062e28a6700ae)))) (q (q (q (w 0x1fa615882bb0b85 0x2ca23ffc0f71211 0x2f941ae8cf119a2 0x4644c5480f849e) (w 0x224613e8b4c9057 0x186a44ac56b1715 0x131e3168631098e 0xcee19d834106b9)) (q (w 0x33ca30dc31f17c5 0x103c0aa489b8482 0x198c51188ce925f 0x254e1b687989297) (w 0xb724d4c2951765 0xf0c27749c3812e 0xb7406449db877e 0x1a411c82c7148b))) (q (q (w 0x25c66442c785c2 0x2c4617883bc95cb 0xa4c4a24b4d86d2 0x2d02149ca090f9e) (w 0x29ea4a2c10f160e 0x1bc4c04b078122 0x2ece14b8d489717 0xb7a5f1c23912bd)) (q (w 0xb9c5c54c49812e 0x315609187f09717 0x222a664c5d31155 0xea67dc5dd0ba6) (w 0x12043b44d25882a 0x2b02241c4830eb6 0x142446f4ac182c6 0x349e2b18561091e)))))) (q (q (q (q (q (w 0xa246a4c2f705b5 0x296458a87769ab3 0x2964546877a962b 0x35f4081877094b3) (w 0x90416e4a8d89c6 0x2c6b84d5d85f2 0x185e2e586169ae3 0x1ff63fe8545157d)) (q (w 0x2afe006800b0331 0x2cee59d8bf10b7d 0x2fc61d783ab1afd 0x1ae26cfc5d910cd) (w 0xf545c64da187aa 0x2b062a28ac0971b 0x222a464ca1d1191 0x1d4a50ec5e50bb2))) (q (q (w 0x170a6d1c76d06da 0x85c1ae4da9886a 0x36b602881989b57 0x2afe6b88abf0735) (w 0x194c2a485470da9 0xe1c16283ba8a8f 0x19fc47a899d0d7e 0x15266b387ca858b)) (q (w 0x18aa6d7c24919e5 0x1aaa6d8c5790aea 0x3232355c6810592 0xcc091808504a6) (w 0x36ce03181b6991b 0x36d600180050331 0x36de0058d3b1ad9 0x330a55fc745157d)))) (q (q (q (w 0x346c34cc3875a 0x140d04d87800e 0x15ac3914db98006 0x1940d94dbb91e2) (w 0x36ce1da8db29b7b 0x116e22d893b0f6d 0x6d23dbc0ef02a5 0x1f9a6dfc0ef0766)) (q (w 0x36aa6e0c1850302 0xebc6c54dab8436 0x2f7e1bd8bde9b17 0x370e0c1817f0fe1) (w 0x6da6e2c0610169 0x7fc3a5445b88b6 0x4643694dc783ee 0xdb428486309b93))) (q (q (w 0x47404081ca9b97 0xeb41d48c809b9b 0x254e4a987b09b9f 0x3746414836d111d) (w 0xcbe197836d1a55 0x2c003800d0e19 0xed41d987dc9ba7 0x2c0e0bc8b028fbb)) (q (w 0x2c003800d0e05 0x375e0fb879e9bab 0x376618384a10c01 0x1fec462887912a1) (w 0x376e0ba864e92a3 0x376a6eec37d02b5 0xc0c1aa417382e6 0x77c3ce4ddb872a))))) (q (q (q (q (w 0x37862a2879c9bbf 0x35c26f1c1830fc1 0x265c4ff42b18562 0x7a43a549ff8a8a) (w 0xa40aa474b83be 0x379e3a286589bcb 0x1d2e3a58a070e99 0x1e92503c1df15c5)) (q (w 0x77c3fe41db83b6 0x37a60fe88668ffb 0x7943bd4deb8f1a 0x7f43b84ded83d6) (w 0x34e46f34def83d6 0x1c3f64de7801a 0x37526f8c00d0016 0x144c4474dd5918e))) (q (q (w 0x22946f84df38efe 0x1d8e3b18d86914b 0x361e5a982b71705 0x1dc26abc43b1aad) (w 0x1d226f8c1e903f6 0x1d366f8874d03ca 0x7c63c681f10f59 0x37c622c89b71211)) (q (w 0x13fa6fac0231559 0x5c43aa4df78e36 0x70c0df806f0ebe 0x37ee1e8851e9bf3) (w 0x37f609681350439 0x37de1f28c4d1bed 0x11e26ffc43312c9 0x17ac4d14e01961a)))) (q (q (q (w 0x25745868b51177a 0xf946268bef0e36 0x37da2f5cd190b06 0x8b46d7495d8b06) (w 0x164e2be85929b5f 0x17126fbc3e509fd 0x1c69e4e038536 0x101428f4d3d8016)) (q (w 0x23ea28fc4fd0a02 0x32bc4234e0587ca 0x381e20b83d2995f 0x382657189090f45) (w 0x382e12482790b29 0x374a706c2190b89 0x135c0ac4dd38f4e 0x1e34285889c9c1f))) (q (q (w 0x11f423c84829c23 0x27360bc89cc9c27 0x2d9a70ac07b187d 0x4cc0e94e17825e) (w 0x62c35249e993d2 0x386e04781d49c33 0x1722691c0991a45 0x48461d45c98586)) (q (w 0x10462be84109877 0x330a546c34d1519 0xec43ee4cc38306 0x17ee10085fa8fbb) (w 0x243a2bbc2030aed 0xc3c57f490f81ae 0x31ae0028c6a95ff 0x2e2a684c3411a11)))))))) (q (q (q (q (q (q (q (w 0x15ac3054b8b83ce 0x2b060ef8ac09c3b 0x8624ffc1df13fd 0x2c6270fc12f0252) (w 0x35c258cc84b004e 0x5a415742b7856e 0x388632e8384855f 0x1fc2711c10115c5)) (q (w 0x7645714e258aee 0x38a616683869c4f 0x27aa4edc9db10dd 0xc6c10d49eb8482) (w 0x38b61278d189c57 0x211642285091091 0x239446885e11115 0x22cc2f088809c5f))) (q (q (w 0x1d840ed87c69c63 0x24469741db8e96 0x229c2ed88a88e97 0x226e116889a9c67) (w 0x30f44ae82730bd5 0x5841c2427397de 0x38d62ee88868bd7 0x35fa71bc2af114d)) (q (w 0x1fae3f58d2b0a12 0x229c0e1806914c9 0x1c3c0b883d50d0a 0x40433e893717b6) (w 0x1f2c4598765128e 0x38bc2ea88990f12 0x2f6e5088e36928f 0x10bc49588ed0931)))) (q (q (q (w 0x7040348bdb15ea 0x1d94558870f0d0a 0x1f2c45987a9144a 0x38bc2b785d51132) (w 0x142445b4a258d62 0x214a5edc8df113a 0x8e40e34845908a 0x38e618d8d5e9c6f)) (q (w 0xe5c4f080d50431 0x38f60f48ab09c77 0x38fe09c80d51a05 0xa246b84e4199a2) (w 0x391618f8d5e9c87 0x1fe2723c07d043d 0x147a3fcc6810b0a 0xc7c096860f09b6))) (q (q (w 0x1682724c4b7172e 0x37bc3de45a186ee 0x7ec3ab4e4b9bda 0x32140ff8cb49c9b) (w 0x20fc0fe8778996b 0x394610186a49c9f 0x394e38185d50dad 0x75c08f8cb503a5)) (q (w 0x2bee0438afa9cab 0x2f3272acd0b1ca9 0x301272bc36301be 0x2aa45ee4e59830a) (w 0xebc6db4aa98636 0x21c1064e5b8732 0x397e04481d49cbb 0xa3e72d828f1b6d))))) (q (q (q (q (w 0x77c3ce817f1bc5 0x1912645cc8b0f7a 0xec456145d18ba2 0xe5c18d82189587) (w 0x49c4154db78732 0x6340c187929057 0x372608f8dc89bc7 0x396e0c4817b0e19)) (q (w 0x14e424d853f168d 0x284c4f14b478a7a 0x1dea730c53f0aaa 0x81c0a94e639c9a) (w 0x10bc0624e6581ce 0x6d41d9800c9ccf 0xdc01c8b791b66 0x37240e74db381ce))) (q (q (w 0x62734c7730da6 0x39ae281850909fa 0x1b6a6efcddf0f79 0x38ba736c18b02ee) (w 0x38ba696c94b1a5a 0x2fca6a3c94b1a8e 0x122c35f86d506e2 0x122e0df893711ea)) (q (w 0x1742e580ab0931 0x24416d847711da 0x38bc14c84330b86 0x39be4788bf39296) (w 0xc4c738c4a90c1d 0x15bc69c83d30c42 0x1fa458388bf0b96 0x31ec47685c30b8a)))) (q (q (q (w 0x252c71785d51a5a 0x15c02880590012 0x39be4788e6f1ce7 0xe6a73ac12d17b9) (w 0x39e614b8e778636 0x2b342a185410915 0x106421788a702e2 0x1f2c1bb808b04ce)) (q (w 0x4640948789128e 0x1fcc717894b01ee 0x122e2ea88bd10ea 0x1bdc23c8705169d) (w 0x251e40c852b07aa 0x28445a7c31f15d9 0x284671786630936 0x251e1338419128d))) (q (q (w 0x239c475891d1c79 0x5c4508894700d2 0x39ee2ea8e2f114e 0x155404584b91449) (w 0x10bc2238b5b0a7a 0x122c4f987cb1cf6 0x22fc4318e2f0032 0x252c73c86b10baa)) (q (w 0x1b1c48f8c128917 0x2482512c70f0e0e 0x28942b285f10bda 0x366c57b89309243) (w 0x39141af87890ade 0x4b4490836506ee 0x218c717894b0916 0x2cea245c5d5117e)))))) (q (q (q (q (q (w 0xf6425a856f180e 0x6409384fd172e 0x122c28185091236 0x38bc2ea8e53117e) (w 0x122e73788f11296 0x22fe10d82190735 0x2bc248dcde110b5 0x229c44c85091422)) (q (w 0xd9428189209423 0x15145088e3909fa 0x175443188a70f52 0x3540af819302fe) (w 0x122c7378e5301ba 0x5dc73d87ca944b 0x229c50885450f52 0x37406a8e6b02be))) (q (q (w 0x2134431848b1ca6 0x39bc51285d51132 0x398417a88e69133 0x38bc217895904ce) (w 0x35473588991296 0x218c2458e5301ba 0x22665128e6f0baa 0x22646af83651241)) (q (w 0x37473585d510c6 0x39bc72980db01aa 0x7ac3c9448b8916 0x1f0244ccddf03ee) (w 0x14da473c85703d6 0x7ac3e54a118aaa 0x7f47344a2590c6 0x75c5f987e103d6)))) (q (q (q (w 0x357e1d88db69827 0x1a946cdc5d51449 0x122c0eb88f11826 0x55c20981529827) (w 0x7dc68587a88827 0x75c2ea88630dae 0x23c42458c131ce6 0x377e0f586d29827)) (q (w 0x378644c8c8b02fe 0x366a6efcddf0fc1 0x38ba245c48b1826 0x2fcc381812913e6) (w 0xc02609c48b11e2 0x31ec53d8e458fd2 0x1e3408f8afb1296 0x1eb436d83a304d2))) (q (q (w 0x6340bc818f10a2 0x2402c805100ae 0x197459f4e6190ce 0xb843878099167f) (w 0x2e942b083a31c5e 0x39b473588510f5a 0x35406e818902ee 0x57c4338e610e06)) (q (w 0x2e9624588f11826 0x2d23cac3a10f29 0x39e44a54c138072 0x3986245870311e2) (w 0x1fe656387f90e41 0x1eb436d83a304d1 0x540208c0c9cd3 0x23ac48485290c62))))) (q (q (q (q (w 0xe7c34286f7123e 0x1c3c38287070742 0xddc0b8856104d2 0x14ac2fc858c981b) (w 0xa0c20c83d50712 0x11f416d847708f2 0xef42b282e1058e 0x197437b87190e16)) (q (w 0x1cfc39b873d0d8e 0x51a2c6c0690c62 0x24f438786190ce6 0x1ac01884910aca) (w 0x1ba433086690ca6 0x1b2434683c90daa 0x542c685a50b46 0xddc0b888eb1212))) (q (q (w 0x5660685410a86 0x18c45be83710f29 0x1a0447a891f0d7e 0x30342a18541002a) (w 0x392446e8e690346 0x1e341bb87f90032 0x231443c87fb10ce 0x22ac0b885e1017a)) (q (w 0x2d3c46e401590a2 0x38bc331849b0942 0x159420c8b22828f 0x26d4382852b09ce) (w 0x19fc34088f513f6 0x51c4a380690e72 0xf260b88e2f113a 0x24c41e98b97180d)))) (q (q (q (w 0x12dc576458d87b2 0x163457b856f063e 0x23c445580150792 0x2e943e788d1118e) (w 0x38bc331848b10a2 0x31cc59840159296 0x14fc2aa80690ac2 0x54217853916b6)) (q (w 0x252c7178703118e 0x2e943e78bf31cc2 0x16321e4c8f10916 0x15bc7358af7096a) (w 0x241c5ed8b971056 0x38bc1e485030a12 0x23c45f987031296 0x2bb21e4c48b118e))) (q (q (w 0xf4c00583130952 0x23b42e585cd0ade 0x34b42e185c5160e 0x15c4a586631c5e) (w 0x231c478805900a2 0x2f6a2c6c3c90916 0x2f022d1c50309fa 0x1b1c4c78e39073a)) (q (w 0x51c3878297113a 0x1b6c57885611296 0x57c0bf81931156 0x35406e85a3002a) (w 0x219c1e4858d0e06 0x2cc200ac48b11e2 0x14fc476856100d2 0x38bc217895914ea))))))) (q (q (q (q (q (q (w 0x3742d180151296 0x231c2c6870301aa 0x57c2458ba50f9e 0x39543e740158792) (w 0x37ac0fb81eb0f5a 0x122c433801503ae 0xcf40dc401591e2 0xf2604686a0828f)) (q (w 0x2302245c12913e5 0xb8463d4015802a 0x6240c687108b1b 0x16961008d1e8b47) (w 0x12fc1e684d107dd 0x218c2ed886487df 0x1a3602d8c088bf3 0x1c6636b85db0e25))) (q (q (w 0x2c421f7c3ef171d 0x81c0ab479586ea 0x20ae06f8b488ff3 0x23ae202840902b1) (w 0x233a4a3c3a3070d 0x178444448cf9c6a 0x99a467c8cf0bb6 0x184a588c05900a2)) (q (w 0x1d22598c0db01ba 0x320a3a4c1ff03fa 0x7dc72d4b4983d6 0x37825a7cc8b031a) (w 0x1c325d2c8990306 0x7d43ab4bc183ee 0x21820facdc70f3a 0x2c3a5f9c7c903d6)))) (q (q (q (w 0x25041c24c07825a 0x250636286b70772 0x30262178b591575 0x299406283e90add) (w 0x128a606c003085e 0x9d472144a3849a 0x2a72645c2dd05be 0x2a760028c31097e)) (q (w 0x386a58cc0051631 0x2645f64d2d831e 0x378614a839a9b8f 0x184a71ac61f1ce1) (w 0x318a721c31f096e 0x309a631c009032a 0x47c1bf4c278316 0x85c10d8dab06c6))) (q (q (w 0x1c6a724c229044a 0x23c58d45938b26 0x295c10e8c3c8e37 0x29da582c3e5160a) (w 0x22446d74b1b896a 0x318e2188c629b5f 0x2d9a397ca8d0e5d 0x4ac60c4a8d8262)) (q (w 0x1da40fc878c96cf 0x395608e8a609833 0x398610b82251a31 0x39a6619821d1866) (w 0x238a5cdc18f1735 0xf9c5e34c419882 0x6240c68702978f 0x39be14a88169cdb))))) (q (q (q (q (w 0x3ca738c8c707a5 0x299c0e84e7381a6 0x39f604a81d49cf7 0xd0c07a4e7f8262) (w 0x209207ac15502b6 0x175c46b4e8194b2 0x8c27f4e8399f6 0x17743e64e85804e)) (q (w 0x5c42934e878f82 0x1e146c287c69d13 0x239c440474d8e9a 0x22d40f5886491cf) (w 0x3a2e0f5885a9b0b 0x220442b81ff0eb5 0x3a3e0ff87669d1b 0x1f32745ce8b0f89))) (q (q (w 0x7643de47cd9b0a 0x1dba748c79d0ef6 0x303c42d4e9383c6 0x21940fe878a981f) (w 0x3a561b7894e8f17 0x36466c880ff11f1 0x1d82747ce8f1169 0x1d263a4878503f2)) (q (w 0x3a5e42b85dd10c9 0x218a74cce8b1145 0x222274dc8570bc2 0x1d0a444ccfb1d06) (w 0x774749474381ae 0x27a668589e89d27 0x3a7643f84811155 0x2f2a74fc3e30569)))) (q (q (q (w 0x3a862bd822f0afa 0x1f1a3c5c78b1169 0x226442e87a503ba 0x2d7406b86129d47) (w 0x26cc0df4ea589fa 0x39c08d81549367 0x2cd631d8b349d4f 0x38ba660ccc110ad)) (q (w 0x1c3a59ac889166a 0x398c42e4ea99c42 0x25e46834e638e92 0x375c42b49798646) (w 0x24fe49f88669a0f 0x375e45b85d71101 0x3aae43f85d71155 0x37aa756cb150779))) (q (q (w 0x7bc3c94eaf8902 0x1e4e7488e930ee2 0x3a4618b82890e89 0xe5a1e3c9a9078d) (w 0x1992748c3991d22 0x5ec51b466584a2 0x3ac60bf821c9d27 0xe52759c3eb12b5)) (q (w 0xf1c4b5817f0432 0x60c75843c79352 0x60c0bf87e69d63 0x3ade14a82189d6b) (w 0xee4170839d18f9 0x3aee0f38b549d73 0x37f275ec5d710cd 0x175c4284ebf8532)))))) (q (q (q (q (q (w 0x3ae41de4ec19086 0x341e68388809d73 0x3b0e3d681f7116d 0x3b1645d81eb0fa5) (w 0x3b1e41781eb0f71 0x39760e78e5d03a9 0x3b265f3805712dd 0x119e233845f1665)) (q (w 0x1c140e084630ac5 0x14a437f86f70d0a 0x4b410c446788ce 0x292a599c3631932) (w 0x2f941b183650606 0x8c16f4a4b849e 0x3b2e18d835b0436 0x1ee2654c0231951))) (q (q (w 0x702397cd7d0e5e 0xb46a54ecd933e 0x3b3e4db84ee9a97 0x149a768c02504b1) (w 0x360a769c67f13f6 0x17126c1c1bf1212 0x70a76ac2971a82 0x8c58c4ed780de)) (q (w 0x3b667428b049633 0x159276dc0610365 0xa3411b4edd9326 0xbdc33282d9191e) (w 0x3b7e03f84788ccb 0x2072610c2071841 0x2de40dd481d826a 0x3b8e0b081c09dc3)))) (q (q (q (w 0x4e2772c2751135 0x1b2a773c0030012 0x2baa266c4cd017e 0x3b7451946cb896a) (w 0x50c05f81be9dd3 0x5dc37040bf81f2 0x1dac5818c71039e 0x1e3c0fb87af03fe)) (q (w 0x75c0f587d103fa 0x4742bb86e09607 0x1ebc3b58b03022e 0x7dc0ff87d10f1e) (w 0x1dae43481eb03fa 0x1ebe0aa88e90175 0xab23e8c0ab0375 0x1dac45c42ad831a))) (q (q (w 0x2c0e03f8dc48ed7 0x6ca68bc0091a2d 0x19126e2c06102f2 0x120476e4b9d973a) (w 0x1bd434281c29dd7 0x102c2028aba9ddb 0x26664cc85289ddf 0x216a778c9bb09d5)) (q (w 0x1c943004ef388b2 0x3124048821a9deb 0xc6c06a839a9def 0x3bee402847a9df3) (w 0x3bf60c980d90871 0x1f8277fc051051d 0xc6c10b4f01826a 0x3c0e1b0835f049a))))) (q (q (q (q (w 0x2a77acef50e09 0x3c1614a8a7b194e 0x1262783c24f0b39 0xf542ce4f098162) (w 0x4c409587e09e17 0x3c3e0b089449e1b 0x13ba788c4a10a55 0x1be429543098612)) (q (w 0x3c4e22684368df3 0x34a600580071a51 0xa8c00180911a21 0xc1c428429f853e) (w 0x34464db84ea8547 0x3c563bd81031049 0x29ba740cb151d01 0x3543f04a6f860e))) (q (q (w 0x5c437c87389e2f 0x3c6e25085269e33 0x309a78ec99f070d 0x1e92613c3d3138e) (w 0x3c7e42e88490e9e 0x360e7048d83108d 0x3642790c5db1169 0xa346b84d9183c6)) (q (w 0x37466e888569e47 0x11042108d05050d 0x3a2429582a7008e 0x197437e8389070a) (w 0x5c4300872d0e56 0x22242b58e2e850f 0x11061468d48854f 0x34a2682c1e3158d)))) (q (q (q (w 0x48c4c84d498756 0x245c0e04035806a 0x264607381b2922f 0x3b4616d8ed105b1) (w 0x11dc23c84231409 0x37c1934a0592da 0x3c9e24785629e4b 0x1592794c2971d71)) (q (w 0x151429444818902 0x3cb61288c489e57 0x12ea2d5c2650b55 0x3cbe269852f01ba) (w 0x31bc6b486290bfd 0x26d437f86af021e 0x18a625086fb0e52 0x2d9237dc1c30f71))) (q (q (w 0x2d6429e8acf0972 0x183c26f896c8dff 0x8740c580db0136 0x3a8437f852f1806) (w 0x319a26fc47308f6 0x11ec26f8085004a 0x300a26fc47308a6 0x137e26f80031b76)) (q (w 0x141628285070da9 0x1bfe41e8a691069 0x257c50c80291651 0x2d96285856494d3) (w 0x142c2b289cb08b1 0x3a860b48f2a98cf 0x3b8260dc0931835 0x293a054c0390152))))))))) (q (q (q (q (q (q (q (q (w 0x98c00982ab0666 0x5141de80bf0286 0x12344e840138386 0x101460a40bf8912) (w 0x1d3a131c47708f2 0x93400a433383ba 0x22da244cbe506c2 0x30561268a4f802a)) (q (w 0x60c3814ee1849e 0x3b841b04f2b82fe 0x325c15c8dd49e63 0x3bfa799c34105b2) (w 0x3cc446382df192e 0x171277fcee1052a 0x3bfc7814f318832 0x23d44b38b549e6b))) (q (q (w 0x3ccc17083bd0d7e 0x25c445836505b2 0x1da404987cf03ce 0xc3c7708c8b0106) (w 0xc6c38188c71e6a 0x22224b3c8671dfe 0x322c04b8967052e 0xc6c381830f118e)) (q (w 0x259e7708f351dfe 0x2d561bc837b1ba9 0x259e770896706c5 0x3782009c0130771) (w 0x4a409787031cda 0x1441cd4de192ce 0x2d8216bc29505ae 0x2ccc71f81c3073a)))) (q (q (q (w 0x322c64b8cd100d2 0x78c1b280f7118e 0x1e3413a8de10f9e 0xd641ab82d710ce) (w 0xb5e5aa8dd512ce 0x13b43188b8d1295 0x1a44dd891f12be 0xef450b86bf0d82)) (q (w 0x22742868e4105c2 0x1f3c0f188df01ee 0x1f41804b618f1a 0xa545c6ccf105be) (w 0x34845998b609bc3 0xd5c1ac836505be 0x4a45b04e4192ce 0x390401187031cea))) (q (q (w 0x259c1ac83651bc2 0x219c1a0822d16aa 0x23e41dc42d785ae 0xb5c1448cd296c3) (w 0xd7416bc96706ae 0x231c53c8d4886af 0x904126870300a2 0x259c77c839b06ae)) (q (w 0x1f3c0f3898086af 0xb84046876910ce 0xb64765806900fa 0xe741ab835b05be) (w 0x3b2a1abc96701ee 0x334e1ad82df00a2 0x259c1ab83950732 0x35260f588b686af))))) (q (q (q (q (w 0x8dc3668c1506b9 0xd5c1c5829705ae 0x204c2b68ac88717 0xa5414b8bbf049e) (w 0x259c16b838b182b 0x46471f438b86ae 0x8c59487031666 0x259c14a8e1f05aa)) (q (w 0x34ec705894a9bc3 0xa2446382dd06ba 0x259c16b8c15046e 0xd5c1c58de1052e) (w 0xb5c127894a85af 0x1c0a16bc357052e 0x20fa1abc12d026a 0x1ec21c5c85306da))) (q (q (w 0x21424b3c86b03ba 0x217260ac8ab02e2 0xa6c5d54de19bda 0x26c46b442ad855a) (w 0x12626f6c4ed1757 0x11a42764e0b8816 0x390676781be9c7f 0x39d621982990b89)) (q (w 0x2e523c0c42f0f01 0x2b5c2754b958896 0x3b862aa8cd49d97 0x23b266bc20719ad) (w 0x14342d04eff885e 0xb6c136895e8b43 0x5ec1cc4f33852e 0x36c6d64f358762)))) (q (q (q (w 0x3cde0bf81b09b5b 0x1f4279cc90f03a9 0x79c76b47d18162 0xde4187835e9daf) (w 0xb841748a449e77 0x16042bf864485d3 0x43c7678bfe9e7b 0x37860f18de09e7f)) (q (w 0x3d0672587850f8e 0x22e44498cf91145 0x3bce77988589127 0x384445b4f4390d2) (w 0x2fce5f988b09e8b 0x120e2418485116d 0x8da242c5d9116d 0x3d1e61e8a930866))) (q (q (w 0x218c3e58b8b0ec9 0x3d2614b85c08ecb 0x1f4a7a5c6f11155 0x29246b84f4d837e) (w 0x40c2764f4f84de 0x74a7a9c50b1ea3 0x3d5604c898901aa 0x28327abc24917b9)) (q (w 0x4cc690874b0532 0xc5884f598132 0x15c5068b109eb7 0x345c0588aee9623) (w 0x11ec22584789ebb 0x3d7e24d84e68897 0xf9425b812d0a01 0x1a34577839a9ec3)))))) (q (q (q (q (q (w 0x364c7a783629ec7 0x2abc159831d18d6 0x3d9654580dd17ce 0x3d9e016802b1559) (w 0x24d42cd8acf0b61 0x14cc31c8be69ed3 0x10ec2b68ac90c1a 0x34d27b5c003063a)) (q (w 0x16f44b7839b0762 0x3da47b58a650cb2 0x8c23c844b08f6 0xc740148135025e) (w 0x3da67b380050006 0x16f464a8d8b1a71 0xc741b182471a9a 0x362c02f860c9b17))) (q (q (w 0x112c23d8f6b0b66 0x3da41b1802504a6 0x37d26c5cf67063a 0x16844474df5804a) (w 0xacc6b98935110e 0x57c5578be71492 0x69435f88f51a0a 0x78c444895f0192)) (q (w 0x4bc3bf887d0f82 0xc745568123026a 0x37d46a683651ece 0x38ba2d0c8571116) (w 0x16866c585a104a6 0x221e2d080151101 0x32249ac6391d91 0xc744e28d4d8bb2)))) (q (q (q (w 0x221e1ac88871116 0x362e77c82b3121d 0x16846c589350fcd 0x24d618e888706be) (w 0x35cc1a48e3b15b5 0x221c1af85a1126a 0x35ca1a4c249063a 0x204c76483af0756)) (q (w 0xd7c1a482491516 0x3221a4c31d110e 0x1afc6c783bb0b1a 0x1f040ee81bf11ea) (w 0x57c75a818d0f3e 0xc7477c839b0fce 0x38ba2c6c0f710ae 0x243c3f343498692))) (q (q (w 0x14344d5488793c2 0x1f0430a887d03c6 0x1f9c70f8f65025a 0x221c1ce8857110a) (w 0x222243ec88f063a 0xdec3bf887d0536 0xd042c682b31ae6 0x2efc1b28887073a)) (q (w 0xc744458349155a 0xa6c39143498b42 0x15145d7458d852a 0x1ef442d879d10ba) (w 0x14416f8d4c90fb 0x1f3a443c31d0736 0x21f444383b911f2 0x60c0c681951d46))))) (q (q (q (q (w 0xd942c6839b02be 0x11f4764839d177e 0x163607b831d1ec6 0x30bc6c786db0ac5) (w 0xeec1708d170192 0x221e38286bf08fa 0x1c2c3e385450ac5 0x345c06448f98d8a)) (q (w 0x23e41dd8d8f05c2 0x6fc3e78de30f8a 0xe74751888711ea 0x60c0af847d1d92) (w 0x21f2443c195031a 0x6340ca88871d46 0x3d8c23e815f0306 0x2b2243ec0f7063a))) (q (q (w 0x11ec133856d09ee 0x2bfc2c08d3e910f 0x221c12485910c1a 0xacc029805b08f6) (w 0x163443e8aaf1616 0x277a2c0cec9063a 0xacc7a7858d9a72 0xd04137831d155e)) (q (w 0xc7431c860c90fb 0x34e43198aa6910f 0x14423d88870b22 0x9bc1a0887d00b2) (w 0x3b242c0836306be 0x18e47b24581863a 0x15ec2c088f9843a 0x24d46b78dba926b)))) (q (q (q (w 0x8747b283451a72 0xd7c13785810af6 0x85a49ac31d06c6 0x24d44438be71662) (w 0x24d62c0831d06c6 0x277e4b7890f0431 0x277c443857b11f1 0x16841a48581126a)) (q (w 0xd8c43e8be68693 0x326a2c0c31d06be 0x14242b045a18462 0x221e284856490fb) (w 0x35c215bc57f056d 0x3bc435f457f8b1a 0x23e676f8a028b1b 0x3a8a49ac5551d45))) (q (q (w 0x1a140e249df9422 0xec45d141c58dea 0x2a2e22e8e8293c3 0x3722553c00918d5) (w 0x63472d4adb8246 0x2c2e09f8de095ff 0x39420ecc1d91c45 0x80c6e24ba382ee)) (q (w 0x2aa60028aa898d7 0x3bf264dc3cb1d3d 0x8445e14d3f8012 0x15d62ba85aa8423) (w 0x2c422d5c39119a5 0xc47c4b1180a2 0x2f0e0c68f0491f3 0x326a156c0090559))))))) (q (q (q (q (q (q (w 0xc5884c9b879e 0x2f0e0468bc29623 0x1bc17389050381 0x7e00f828085cf) (w 0x166a140c11d1949 0x5f451a490584fa 0x317c02a81cc994b 0x334e284893898bf)) (q (w 0x35ce1d783ab1a71 0x2b9413c80971c01 0x1ee24adc3e912b6 0x264c43e4a7194e2) (w 0x26b64d6897295cb 0x19ba6c5c2c70b1d 0x140c542466f85c2 0x37164b68a3e950b))) (q (q (w 0x372647685a708ed 0x36726f0c1690f49 0x3676295852502be 0x21226f1cb650ef5) (w 0x4b41134e019c9e 0x6d43c94e23826a 0x12c0dd479383ae 0x214a025c1a10336)) (q (w 0xf1a0cdc77906ee 0x9e44c643c78762 0x5c4421454b8a96 0x9a23bcc7c110fe) (w 0xc8430942698a8a 0x9b45a247c1896e 0x2d1602881a09087 0x38ee00280090139)))) (q (q (q (w 0x393e0eb81b71d45 0x1f4a728cec510d5 0xe2c4114e5b94e2 0x219c1b688de8717) (w 0x175c46f4e839072 0x399608d8e649d3f 0x2efa753c9311d4d 0x27ae12089eb04ea)) (q (w 0x71a529c20914a5 0x2d140dc4eb584a2 0x12c0da40498092 0x6d677b82de8097) (w 0x385a762c6a70ac5 0x12f429e4ec98406 0xa640da44bd8a72 0x358412781191652))) (q (q (w 0x331c4794ef197ca 0xadc2e24ef7884a 0x10c472c42b78b7e 0x3be6508820c9cb3) (w 0x219477ec5d310cd 0x16f42ce865e9e0b 0x2ff43f0802905be 0x2640e98f55154a)) (q (w 0x205c2c885c49ec7 0x1f8402c80570ad2 0x3d547ac8f630056 0x3d8e04c81d303a2) (w 0x26c61aa89b109dd 0x18047b2c3031389 0x3da62fa85670ade 0x1cee4af81890e75))))) (q (q (q (q (w 0x3abe2b08eaf0abd 0x1e9442e81f30ec1 0x26dc6c141f583ea 0xa645c649b789d6) (w 0x1dc41bb87d2971b 0x356e0998d5a8ee3 0x3202130c3fb04c1 0x3a1a7b5c2f705f2)) (q (w 0x55447480b90116 0x1f24073890f1246 0x3a8c66783b11a66 0x75c7a080371ed6) (w 0x39c79b490f845a 0x54c0148bb29247 0x19b44c78c950da6 0x2a450483810586))) (q (q (w 0x3bc6e789a90f92 0x2a46998a088153 0xcc5f440a99b9e 0x32046b786d30106) (w 0x373c4d480a91ed6 0x75c7a0890f1d46 0x19b64cd8a7c8153 0x213a3e4c0031df5)) (q (w 0x552487c8510ba6 0xe521a1c15b0686 0x1e6a4cdc3991b5a 0x35e442381631b02) (w 0x1e6e76981be82c7 0x32063cf83a310ad 0x24161248905177d 0x7763e781dd0f59)))) (q (q (q (w 0x268c23c80551609 0xddc3ce4c958dba 0x35e674f888e999f 0x26d427684611285) (w 0x250e47a87050d02 0xee42b182610ac1 0x19dc35f87050776 0x9861d1867f11ea)) (q (w 0x1dba33bc0051965 0x17dc2754cb3999e 0x1eb2667c9bb033a 0x3544e24d818bb2) (w 0x15ac5984dad863e 0x337452b8b9e9b9f 0x1dea1f0c56b07c2 0x1dbe3b7878503ee))) (q (q (w 0x1f1a743c1ef0f49 0x1f22769c82f128a 0x26416f8817005a 0x2c2477783d28f93) (w 0x1a45f1883e9613 0x25dc484835317c7 0x18c279bc6850d5e 0x1c3c39f85650bda)) (q (w 0x21ac4128e811e6e 0x219c2ec80c90ef6 0x3fc585886b0a26 0x2f8a79bc77b104a) (w 0x1abc4bb83531ad2 0x2f4a5f1c0ff0d0a 0x10bc4958757088e 0x14fc4338cc10cfa)))))) (q (q (q (q (q (w 0x1c3c2b2856108fa 0xb0c79b885b17c6 0x3a04412886b0a26 0x219a5f1c77b1616) (w 0x144c39f86310bda 0x1cc1ff84cc8bdb 0x5140a18353002e 0x19cc3578977037e)) (q (w 0x158422285ed0d0a 0x1f7c42a885f0aca 0x5e07f8b0b0a26 0x1abc4bb82cf06a5) (w 0x32400b870f0d0a 0x21ac3bd80ff17c6 0x1f8200bce81104a 0x1712222c11b024a))) (q (q (w 0x37c2808b8f08e2 0x2c642ed88650736 0x15bc43181d50a42 0x386c1f744cd8bea) (w 0x17d458c84cd0fc2 0x2eb21f7c1d50a42 0x32fc57544cd8012 0xfbc26687e1142a)) (q (w 0x75429085f51632 0x13364f989d687df 0xa5c74b43ef87de 0x367c064452193e6) (w 0xfbe1f785210bdb 0x14861cd82911e9d 0x2a0a42fc87d10d5 0x215c4f384b90316)))) (q (q (q (w 0x178c43149779d7a 0x9c648865e93cf 0x25c0644025804a 0x212e259884a942b) (w 0x2f8e02881810fc1 0x284265fc96b1431 0x1f825f1c02517c6 0x945f184b91dc2)) (q (w 0x3a6c04888f297c7 0x2a0c4eb4cc18b06 0x33043f084b91d2f 0x217c42e4cc1804a) (w 0x160c74d485f8a7e 0x23d4382885e9d7b 0x3af44ac8ea31dc6 0x1f8425c8193107e))) (q (q (w 0x2f8c3ce8cc100a2 0x25dc3de802500d2 0x27dc2e68c8290bf 0x28419f82d5048a) (w 0x2a0c70e8613191e 0x299c3f084b91b9e 0x138c42f88630ad6 0x2c3a050c977004a)) (q (w 0x2e443f080d71b9e 0x94430856b14ce 0x31a19fc0a110b2 0x35455a8b811dde) (w 0x9443080510fc2 0xcfc05088590966 0x144c7258938818f 0x18544358e8110ba))))) (q (q (q (q (w 0x2ca4603877b0c1e 0x15429f87e1088a 0x31c5878a910a6e 0x25dc05088590966) (w 0x3492012c02510c2 0x79c3e740a184fe 0x3a22063c8670ed2 0xb9219fc4a10c52)) (q (w 0x2c141f284458866 0xe9c66e83d290bf 0x2e060198de492ef 0x1840798347036d) (w 0x174c43243478012 0x216c0af8cbd17c7 0x3d042858c67126e 0x218407b81230ef6))) (q (q (w 0x2f32660c85d037a 0x32443282531766 0x33042ec85d30cbe 0x21423c847d10ce) (w 0x197a660c8690fc2 0x1f846608cdd87d2 0x337c6a64cc190b2 0x337423c80ad10ce)) (q (w 0x21466087bd16de 0x2dbc7a040ad8fc2 0x75c6f14cc183ae 0x197a66ecb6f18e2) (w 0x34967a08cdf991a 0x337667a8cdd0aca 0x75c6608e551a49 0x10bc2568a7499eb)))) (q (q (q (w 0x4bc7648e7d033e 0x11741a487e110c2 0x337e66f877a9a4b 0x1ef441f879d03b2) (w 0x5c45638cde83b3 0x2562563c83f10b6 0x76456384ad0a9e 0x1a1467a8d250f7a)) (q (w 0x3bf44328cdd0e1e 0x218423e849512da 0x76622e87e10692 0x21740ec8a310cbd) (w 0x1f840428859015a 0x7660b8852a815b 0x322563cad31aa9 0x177c4324ad38946))) (q (q (w 0x2b4e3f08ad319bb 0x197a66fc12f1cf9 0x8b413c83291926 0xa3404b82dd0602) (w 0x33d63f0824d1892 0xc0413a8d610cbd 0xa3404b82dd19ea 0x2b4c3f0824d1892)) (q (w 0x25842f64ad38bda 0x17b60568ad30fc2 0x13ba67ac5df0191 0x30a42fc46e78dce) (w 0x17b422e8349046e 0x2b63f080ad15a6 0x258411b8c291295 0x337a569c45d0692)))))))) (q (q (q (q (q (q (q (w 0x30a46bb4cdf8322 0x2b4c0648349046e 0x2b1c5324d2588ba 0x94c1f48c2b159e) (w 0x1262563c42f164a 0x2b1c4784de39dfe 0x3542563cad31a4a 0xd8c1b0803304f6)) (q (w 0x13440aa427b805e 0xb040d68b9c95a7 0x35cc1e6899b0732 0xd8c13e8d3b0b62) (w 0x2c940118d550b7a 0x140018a311cd2 0x8dc615857d04a6 0x6b622e83491852))) (q (q (w 0x126413e8d550895 0xfa41298acf161a 0x16dc0d642c19856 0x258417e82c1164a) (w 0x11741a48c29046e 0x2dbc4a441ad958e 0x9f42d742c183ae 0x10346ab45b7835a)) (q (w 0x139a592c0030796 0x10342d64b9d8a12 0x16dc6aa8d4b08f2 0xf3c69d45ad835a) (w 0x15bc59c8ca10932 0x11e422e8349035a 0x2b1c225843b12c2 0xc6aa8d4b08f6)))) (q (q (q (w 0x91c00f8d4e879f 0xbf41e7822b045e 0x112c21d89610b5a 0x35546a5847b158e) (w 0xc3c5a5401f8006 0x9344b08c8b1df6 0x23c2115c003012e 0x8bc18042fd8586)) (q (w 0x312411582dd0512 0x7c4788097049a 0x1f3a00fc1ad158e 0x2482115c76900de) (w 0x78c3e9430f86ee 0x35243e741e38f22 0x227463388aa879f 0x176444988dd0f1a))) (q (q (w 0x9f4482835d0606 0x11f45868cc119da 0x323461580c9158e 0x9ec07b8c290ace) (w 0x23c41f4808504a6 0x2144788a31003e 0x2c942d8427b803e 0x16b4615894a8b5b)) (q (w 0x9ec1268bb31aba 0x7e00f8085158e 0x2ae05880ab0361 0x192213dc00516e1) (w 0x2e5451545ad8046 0x2141f382b512da 0x75c70b8bf30066 0x1eda15ac1231862))))) (q (q (q (q (w 0x13643e845b786f2 0x2d44b680f102aa 0x13665f480630572 0xbc07883df0a31) (w 0x1c123803517be 0x3a8c5f985b709b2 0x21401982b516de 0xd609181d70582)) (q (w 0x128a123c4d715a5 0xd466042b58006 0x37406c8580806b 0xb0618e8ac90cb2) (w 0x171410e81931ced 0x128e7ab856e87bf 0x136606c80d51505 0x14662178b2d1525))) (q (q (w 0x16de00180911cdd 0x1dba324c3d51ea5 0x7d475181fd18e2 0x224e1168a9a8f6f) (w 0x1ea422485911ce9 0x174c2ea87970f56 0x11ec2eb879f0bb2 0x35324b0c5d70f3e)) (q (w 0x175c3cf89610122 0x28ae00a87a492c3 0x10cc518c5d30f55 0x1eb42eb879f12c2) (w 0x2a6e590801892c3 0x2b1e1ea80691e7d 0x2b263d585d30f59 0x2b4e1b2882b12a5)))) (q (q (q (w 0x2c360eb81cf1d45 0x1424592c9210f59 0x2cc43d887a5161a 0x2b4c25b87a101b2) (w 0x17c3cf47a18f3a 0x182c3d685d30bae 0x17543d447a18f42 0x315c04b88e495a7)) (q (w 0x17543d648e58f5a 0x2cb61288304961b 0x1c344728b0d0f52 0x2cb23d0c9610f42) (w 0x1e846a648e598ae 0x9f468c47a18f5a 0x9fc2d845958b2a 0x362c5ff4415882a))) (q (q (w 0x1b1c34286af077a 0x2cb6091870c961b 0x2b4c3d0856b1461 0x25c64b8870c8f43) (w 0x28c63d289210f61 0x2a6a3d0c7a10f59 0x1c3254dc5030a12 0x1e7a569c11b024a)) (q (w 0x175c3d587a910be 0x17643cb85d30baa 0x17843cf4b398f5a 0x2ce45d383e70f52) (w 0x32b400c8ad309fe 0x140c3d889610a12 0x4bc3864ad38f4a 0x32dc0ea4b398252)))))) (q (q (q (q (q (w 0xe6a5a5c093049a 0x2bfc18d8bdd1e9e 0x3c0c54f8b4b0e1a 0xc6c144839a96e3) (w 0xdec3868aff1ba6 0x2ce479d8f031696 0x14841504b9592c2 0x62418d8a2717ba)) (q (w 0x17940d6879e8a43 0x1c3463885e30f52 0x25843d38b390a42 0x6920d6cb950f2e) (w 0x1e943d687b71dd6 0x2a720d2c79d15a6 0x6943cf801f19be 0x32cc4b08b390f42))) (q (q (w 0xdfa0d2c7b1035a 0x36dc1af82490756 0x2bfc18d8bdd1552 0x2ce416181a50e1a) (w 0x1e5a0d2c1ad12c2 0x1e9c0d681a516e2 0x28aa0d2c9611672 0x1c3459c80db138a)) (q (w 0x175c3d641ad92c2 0x9ec0d689f30f3e 0x1e840d289611672 0x6b62f187a8834b) (w 0x694290cd810f2d 0x1edc0438970834b 0x1e744b081d703ea 0x2c943d28d810f2e)))) (q (q (q (w 0x254c56987b10f4a 0x28c20d2c79d034a 0x1e5e3ce87ad15a6 0x25845138b2d1e05) (w 0x1ede091827a8f53 0x1c3408c8be51455 0x32cc4a987a90f6e 0x25843d8879706ca)) (q (w 0x3a8c290879d0f42 0x19046a141a5834a 0x1486259853716ba 0x19060bc807b0399) (w 0x2d72386c08912f9 0x19ea3cbcc0309ee 0x19ee6818bc3052a 0xf4a3d0c02916d5))) (q (q (w 0x3fc48447a98896 0x12dc0958aea92c3 0x381404a808f043a 0x30740a349718af6) (w 0x80c32041478646 0x15dc67e81d2944f 0x1ea2515c0870406 0x12a43d4c3e5189a)) (q (w 0x2d2c5e74a3196a2 0x93c7838c8f0056 0x2b4e19c82b09553 0x39e42b48d1b12bd) (w 0x210c5694aff9432 0x1492569cc6906c6 0xb445694b258dfa 0x373c531819e95a7))))) (q (q (q (q (w 0x93c46a419f8ad6 0x1c42596c5db05b2 0x4bc5a54b398122 0x2e563c08e6696e3) (w 0x207a052c0a50289 0x3ba240fc8dd0bb2 0x2f7e0fe83770a26 0x24825f4c1251bed)) (q (w 0xc3c4344c1d8a26 0x39ac490430f8a26 0x4645ee83651cae 0x256c22486e11de2) (w 0x22343b5824f10d2 0x175446988e10bae 0x217a289c81f11ba 0x140c284889f17d2))) (q (q (w 0xdb449046e1903e 0x144c41d86e110d2 0x22343b5830f0f1e 0x175446988e10bae) (w 0x2762187c8b911ba 0x174c46e451382f2 0x8c4af46e191b2 0xdbc1a9476b8052)) (q (w 0x207e2868f508f1f 0x3bea41dc3391389 0x34ca434c47b00b6 0x93c00a488d8762) (w 0x25c23d489f849a 0x171245cc42f07ce 0x1b82469caa51596 0x16c5ad430f861e)))) (q (q (q (w 0x13b461185648dc3 0x1a0447a89b50e0a 0x9e4136859a91b3 0x23761288bb284db) (w 0x35841ca82b91ad5 0x2752470c24f05b2 0x219c127831b036a 0x298c3f04acb852e)) (q (w 0x286447080d51952 0x2b2e14b8acb138a 0xb625d9c0511e2d 0x358464b824f1c8a) (w 0x1f84506805500fa 0x216c2508f1897d3 0x27dc0f084d9061e 0xaec20c8757013a))) (q (q (w 0x2403487e905ee 0x5c40e2409d8f7a 0x3a5c0e2c85b1e86 0xd14435860f0a1a) (w 0x21643bd809d1906 0x36409681190f7a 0x1a45d98be90252 0x93c50682d9192e)) (q (w 0x3dc6b08acb107e 0x24b443e409d938a 0x14ec29f885d1e82 0x2a0c64785bd10d6) (w 0x93c599885901ee 0x1f8408c80d501b2 0x27414c8e1f0f7a 0x28040e2453b938a))))))) (q (q (q (q (q (q (w 0x2b2c41f853b19de 0x3641278b3301ee 0x4643bd8e1f0f7a 0x271404e82990fc2) (w 0x1e4c48441c580d2 0x1bd45af86850a7e 0x1ef442d8f4302e2 0xc3c42c877b0a1a)) (q (w 0x143465e89d68a1b 0xd1419d886b1c3a 0x71416e82751ae2 0x36406a8119019a) (w 0xa6459987e11c3e 0x93c430809d051a 0x271407b8acb107e 0x17b44eb409d9ac2))) (q (q (w 0xc0028c99038b 0x2c2c26e409d813a 0xb74505806907aa 0x33cc1bf884304fa) (w 0x2b2c127831101ae 0x71226ec13f013a 0x6f426e8bcd1dce 0x4fc42c8acb049e)) (q (w 0x392406d84cc838b 0x1ef45e785691652 0x2b2c04e824f038a 0xa1a0e2c859198a) (w 0x1ef442d84cd8942 0x175c42b80991506 0x219c2ca8a0d0ace 0x36c06f8cf30562)))) (q (q (q (w 0x16cc12788610622 0xc3c04e8303107e 0x13764048acb1dca 0x86c286c2311719) (w 0x93c77284dd0652 0x1dec3db8859013a 0x13764048acb038a 0xb6419c837b1e45)) (q (w 0x7143bd84dd101e 0x202404e824f10c2 0x332c13e8d0e838b 0xdee127880f05b2) (w 0xac464182bb13ed 0x15ac189837b04f2 0x27412788611926 0x35545c68b2886f7))) (q (q (w 0x1d141888339179a 0xdec04e824f10c2 0x2bac4ea44dd9596 0xca4433874301be) (w 0x283426e823119e6 0xdec772809d049e 0x3c045e643299596 0xca414c82b10622)) (q (w 0x2b2c12788611dca 0x275a194c37b013a 0x203c3a18e5715d6 0x2741bd81c50652) (w 0x276404824f1596 0x2f8a0e2c24f0b29 0x367c04ec867013a 0xdee0b4879c8653))))) (q (q (q (q (w 0x13762ec809d0cbd 0x19ea29dc3e51929 0xbfc1aa4595831a 0x1dd42ec878c85ff) (w 0x1e24264847a8bdb 0x1e342eb85d50efe 0x1dcc014802b038e 0x21c0e980d502f6)) (q (w 0x17b62f685130086 0x8623a1cc91061d 0x149a3b9c17902ee 0x2742272c55d09ca) (w 0x31aa3bac5410a86 0xf6c57c4347868e 0x1dba3c4c96d07a6 0x1d243c28def0bda))) (q (q (w 0x36450845ed83ae 0x1e4e5c8830e8edf 0x22ea3c1c4590f05 0x20e2404c76d1a4e) (w 0x3d2a42cc78d0206 0x24b645b88590db6 0xc3a309c613061d 0x16417246218c42)) (q (w 0x27de4c383e50e22 0xa5c505c5db11b5 0x1e846244acb91aa 0x1e8604b88cd1596) (w 0x23345328b750341 0xf9c04b80050006 0x2b2c50588d49597 0xeac63c47a18f42)))) (q (q (q (w 0x106417082bf131a 0xc3c1ce8f110776 0x2b2e4668a01131e 0x2be646d85d311bd) (w 0x27ec35f886b1596 0x20f45a0867f11ea 0x23544c389c51142 0x1f4c45689671252)) (q (w 0x36c0c4817f0326 0x24a60af80dd01aa 0x128406583a50c99 0x13bc1dd836906ce) (w 0x26d435f886b06aa 0x26cc34088f50cae 0x8e41ea810f1682 0x1ec416f847b107a))) (q (q (w 0x2c444508967115a 0x6540c1809100b2 0x168c38889f70fa6 0x57c40088cb1e5a) (w 0x32e63d82e10702 0x15bc2ed8cc711b5 0x117402c85b70692 0x1f746ed43a591aa)) (q (w 0x2d040cc86810cae 0xe040af81bd021e 0x20f45058a6514f6 0x1e844508239003e) (w 0x3124016809711aa 0xe9606583a50e22 0x1a404c81c30fa5 0x29e41d58d2a8c9b)))))) (q (q (q (q (w 0xb6411c82fe8f43 0x24a44c0865705c2 0x193438887d30d02 0x1a40488099012e) (w 0x21ac1ce883d0f42 0xb8459688da85ff 0x1f4c49489811cf2 0x24404c80970e22)) (q (w 0x168c7a647a180d2 0x236c47a8a1902be 0x34ec1dd85db0d7e 0x29e4170824d11aa) (w 0x1e8416d82df141a 0x23341ce886b05fe 0x1e8650688c085ff 0x1c44494831b0725))) (q (q (w 0xbfc3d08091012e 0xbfe17f83988727 0x32c40b8f2d1181 0x24a463d839305a6) (w 0x2ce416f40cb85fe 0xbfc49480cb1892 0x26041ce898e8197 0x21ac0f382e100d2)) (q (w 0x2c1c04b871105b2 0x22c3b680990fa6 0x2bac45042d394f6 0x20f41cd810f01be) (w 0xb4c07b88c117ca 0x24a404c87d3192e 0x2c1c53d80970e22 0x24c477b8a0a85a7)))) (q (q (w 0x3fc450879102b2 0xbfe06888cd021e 0x75c0f081530f21 0xd54356865b0c9a) (w 0xc0c59480d105fe 0x2643e98c970736 0x9c411c808b0eda 0x307c122856f11aa)) (w 0x29ec04b87111252 0xb4c120883d160e 0x483 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14499438098204019736582),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(9,239478555724302879372056982676053456799775627191435274),(10,126456119214177),(11,71031107201812666079772703),(12,1753174),(13,846849518089030855946956030024),(15,963884132261617799),(18,1094503916765306944),(26,113811735502881),(33,788217906391629969),(34,1282437145588709876344517400990511179273355296),(36,36558191914900458220800452084559372427),(37,4462669911486872350414054800654482),(47,134706483552362),(78,127005874454574),(80,128102769434758),(82,5679292590952196048860084468629521),(83,14564114486),(84,6899870500373311791134),(85,63173310847859545213141137),(86,7896138809285666750528),(95,117269494288329120636485649),(98,8670987639222433071242),(99,86871083188257),(100,1425454),(101,512563700003340547824181051414),(116,64383048328715367900954771),(122,534854175943384603354314457224),(126,1012654900665982928595003260938),(130,117570471175457090184601610),(137,12215115830),(138,1094495670428459155),(160,58654213782778251633642296189116481565),(163,544749839051600474697813344396),(177,8043618172539943247899),(185,122407096840672632358789126),(203,837756402579759239),(205,837753097937174585),(206,3383607),(207,73450914551754739026198683),(210,1277980),(214,126454306562076),(218,7637758287067730985106),(226,1040455771153162415),(227,8633913992245169733770),(236,12765556771658043711519),(237,86871888756769),(238,711654510548230177),(241,711652312061845537),(248,702645112270495777),(250,10470162465),(263,10847144907794660253719),(264,262473513392659557448776220682),(265,282280554095039643588122443794),(266,194620672491619),(267,91819019944070),(268,94018043199622),(269,98416089710726),(270,124804368777350),(271,1058442681200525451),(272,1040445877024596103),(273,14905419600110310195234),(274,92918531571846),(275,95117554827398),(276,99515601338502),(277,711647913478316047),(283,16242262243),(287,12027736546106405347334),(288,7637794315864749973624),(291,7859263322892843270280),(298,819750800968704134),(299,69520872336584250657857686),(300,1035927981128999046),(301,1035927981531652230),(302,932341891634380939),(303,10847144909444330348550),(304,390660774542806199975480254115423709274138),(305,8412710712440176369806),(307,8486466158039661658246),(308,36573585121556136433262617),(309,125732122414916735919767560),(310,127006882013353),(313,1089998118585032911),(317,8929061901823173116039),(320,788217356300263559),(323,19109802617489906538005272892369387551),(327,8412557571358463312011),(329,16308748318),(334,8707921672960638042284),(335,70730646913613845308473515),(336,8633918497494601515146),(337,837732760126152755),(338,71032915230467808044638361),(339,16309313742),(340,1058460275534078091),(342,73148682898672905106964619),(343,29319808829438023770046493),(344,1026919682966642856),(346,8634008573885799587975),(347,1058470170803470504),(350,544755278406032920444406988938),(351,129206173802669),(352,8966135553199758074039),(354,86742825904327641916506138),(355,3288653839),(363,102816619552880),(369,117269494144196338226946082),(370,932356186829086859),(371,19647258389713345988214801),(372,747675611052908593),(373,126457663111222),(381,101716705263788),(382,1884207),(386,1040455770481934478),(388,1670883296013762582),(389,262466865186225991416331452422),(390,11289920815357093109778),(391,1982578),(401,837769598330101906),(402,1089973376620331187),(403,1089971177462849682),(404,15503646784),(405,1058466873409659027),(407,6715425585332478287929),(409,11806208973589243486237),(413,103916131229862),(415,299616249518986732075724759071),(417,7969808679346279465096),(419,4462655047742924050855373231497355),(420,133603213631566),(427,968374535333167216),(440,11806208973589042167833),(445,702611573944311835),(453,102266795671609),(466,4198921830427365709243195574190111),(467,1094503917571219669),(483,1094477525533565062),(484,7932924206644854997131),(487,86868935319585),(492,118211795427475),(495,581898014606079509675604263046),(496,8966176092743297212554),(503,4361181109371793424089352090902592),(515,1094502817254269129),(520,1094502817254269082),(521,455612715245090992391564951686),(522,1908873),(526,123615100291544634567647238),(528,12175328513094859710474),(540,8634062630277010899082),(544,1058442131310518414),(546,1058459725174530187),(547,120960977551507),(548,1058459723630952587),(549,113813212414094),(551,129207784546474),(556,12618090910408166268950),(557,321263112565330333312722423503567937839244),(563,29319845736435318991872026),(575,12987052816778052313120),(576,12987016787981637378080),(577,13825605713),(578,786479),(579,8523413693231168536719),(580,828762948495392865),(581,7637776301465502171283),(593,73148387750768276181008531),(594,12470512451469814947858),(606,8929210537655118545042),(610,112443752355270242096021554),(611,113652751966364216383176756),(612,71032915212461105579409543),(613,932345739992227975),(614,19109802617489906722472713629464903711),(620,1058466322848080019),(622,12281847872),(623,4929197528786737898674918973161646),(626,856683826994317094600625569815),(637,68916704763853643288092819),(642,123314123386405015691821122),(646,8670784962394586398859),(649,788217906391654539),(652,8671010166568365187211),(653,14564376728),(654,1094478076094660755),(655,968390482211307670),(656,601707171482145318420981432466),(669,1040450275608494287),(675,16617317571321613030285861654378921990),(676,711631420401696798),(677,1040455770481967273),(679,1026942225773822109),(692,1058442130840871051),(694,15705358563),(695,16242229475),(696,16443400371),(697,64685206127272410331078795),(698,277330306866150144393750085666),(699,87421711687819),(703,8965928365623847772328),(704,1094477526070411414),(710,1445703864736694294),(711,11437373169657520111647),(713,127008761389254),(714,68915671588534786429378694),(720,1089973926376087722),(721,842260551895662712),(722,824246153520562329),(723,1067478470241165512),(724,932347937874485393),(725,6899906540717217112215),(726,114363102060679),(727,15638249640),(728,15638003880),(731,8486434621845811880075),(733,130305752514731),(739,720663362091032723),(740,9664077871),(743,8412683683694915084441),(744,9003065071243036688555),(755,14610325767817192390702),(756,1414224295198343194),(757,11584825526706189361181),(758,83567246057496),(761,1058466322915647623),(763,93696068076206599713513494),(764,15705358400),(765,716158662683549838),(766,503637843795665278203456558679590902759458),(767,111829918476942290041921591),(777,124258908258418),(779,129206509478058),(781,1094498968963309715),(782,10884029392041627942946),(784,16443154546),(786,134706416484532),(787,932341340804661275),(788,859166961513258265664530341919),(793,842270998598623371),(795,36574286156395326617550880),(800,5903674262249538723979),(801,1058470172078719165),(803,14351864145614343323654),(804,12618469216075332902937),(805,14315123789751604543522),(807,14942159955973048975366),(808,843872),(809,15089733908562725388294),(810,15089887040847405711394),(811,3449143),(812,8966135553199758000274),(813,3514655),(814,3547451),(815,1884224),(817,1884267),(818,599232802376341099175820443793),(821,3318037),(822,12802558334100885135386),(823,96218407903247),(824,29319808829428677921341469),(825,3547417),(826,1058459725644292241),(827,8966153565948462940307),(828,3514653),(829,564557181653276972079543050374),(830,12987016787981636935697),(833,2810177),(834,3547423),(835,14499591230488700059682),(836,14647165183078376472610),(837,14794739135668052885538),(838,114363102224523),(839,3187043),(840,29319808829436374502596625),(841,3186983),(843,11437733493362508881970),(844,3187015),(845,213862125977699),(846,12765583798204147130397),(847,11843327642267988451354),(848,968374535870169230),(850,824246703410593939),(851,2892087),(853,10588683330128273858582),(855,3547447),(856,15436562490),(857,2810171),(860,12618090910408166268998),(861,1058449279075868826),(862,80273610948675),(865,995409330659524750),(867,3547457),(868,14647165200672710262850),(869,8523382168583599734931),(870,127008761110703),(871,896312544523829383),(872,14942313105852063088706),(873,711649014735487006),(874,15052993570294320398402),(875,1035908187906162790),(877,981870488190722141),(878,972895730972352647),(879,3187019),(880,68916852324277289187655819),(882,3383631),(883,103370795438902506085302294),(886,1040449725516931207),(888,284755528881373903497283764246),(889,3514711),(891,3383643),(892,1292583126337929242),(893,86444911428887246354432014),(894,3514715),(895,113647513365766309310562358),(896,124807925784691),(897,80273610948720),(900,102816485294234),(901,3514721),(902,69823878766430176404488337),(904,80273610948728),(905,1053922586415644778),(908,1053968766440915078),(909,1058460275534192779),(910,13023919262985399754778),(911,3579064710499651502097),(912,3579060201952221806617),(913,1917102),(914,3383667),(915,3416435),(916,3449203),(919,963870386419859479),(922,8966104026902922125513),(924,10551947470165694996494),(925,581891969423525057927769604234),(928,1950089428668301334),(929,1058472919313989746),(930,1026919683100868776),(931,936862535235526815),(932,83572547919905),(933,8671005660219421614219),(934,86871620321313),(935,11806208973589243494429),(936,824246703410585742),(942,73450914551752541345202310),(945,810742502202146832),(946,69519064447542895225200662),(949,1058448728514551943),(951,986374640392921235),(952,711652308370792478),(953,770202957992124550),(954,117269494288334069109948482),(956,8043708259925788049435),(960,8670996659618042208395),(961,846816878936697266070224044054),(963,810742502202212376),(964,68916704772862492212977809),(965,128653061865505),(967,11437526291493953937430),(969,1017933926738837618),(970,11806461178465904492561),(971,40379986168199147558125788063388024966),(973,27808651527870649867649046),(980,69823399137573463825432678),(983,37887480728195765903539943364824760456),(986,1053958323832209555),(987,8929061901823173140615),(992,1094498968694907027),(996,579425459663898571157869510815),(998,128653464518689),(1000,66498631664601462463430801),(1002,932333094467453073),(1003,15638143153),(1005,819735405792378934),(1008,80273610948672),(1009,1544801199621603384),(1011,927821796849270862),(1012,129206173704365),(1013,963869287847886937),(1014,981864992377716826),(1016,80273610948704),(1018,4464634531228745654297),(1019,15436021873),(1020,65288783368158364753363089),(1022,29319808829440772280672285),(1023,10552217703737335218207),(1025,133605831123122),(1026,70730204160228680669446282),(1027,111611974123661),(1028,12987156412214738083872),(1030,12765561280206010277917),(1031,1040432681274704047),(1032,8966176092744169619654),(1033,116009685147786),(1034,68613440138143526198296711),(1035,8486322025257252274310),(1036,27506309415048039130251290),(1037,13825916982),(1038,972895730905047175),(1039,12618117929805699014681),(1040,126456051933238),(1045,116010826260627),(1053,8523229028602338467990),(1057,100617193595030),(1058,117660227149882),(1061,1094495120403849351),(1068,819738702582046743),(1071,71032915271017248731816070),(1076,8634058125027579355278),(1086,12987052816778924843040),(1091,12987052816778589241376),(1092,1917134),(1094,1058448728581857437),(1096,1040455771153162409),(1097,12148154512),(1098,1094503917570941109),(1100,86871888371745),(1101,8929061902373466005673),(1103,100617059360865),(1106,981883686357368922),(1116,8670956121173276352647),(1119,842257802512646278),(1120,1884280),(1121,1053941280395296874),(1124,15369650290),(1127,15705358542),(1129,599234011043888282374350626975),(1132,710640149700285549333606301718),(1134,8671010148973494280327),(1136,69823841746828046554751146),(1137,1094495120471548102),(1138,127008761045127),(1139,113260301500449),(1140,125359158403281),(1141,7416487435122425118868),(1142,113813011112078),(1143,932356186828955787),(1144,1884334),(1145,1425511),(1146,3383583),(1147,2629919),(1148,7674777888649368551563),(1149,8412692695292820635790),(1150,86441553801713007995387935),(1151,1884256),(1152,126454038577241),(1153,12214599737),(1154,8966158060200966676649),(1155,10201464921),(1156,10551947470165694996502),(1157,708167595791306944670606041110),(1158,6420237140058287759494),(1159,15704997946),(1160,1058459725644046478),(1161,12654903332112488210463),(1162,1589806406348177440),(1163,19647110820264355939172366),(1164,71032730812578761746538634),(1165,981870487184056384),(1166,2892063),(1167,3449209),(1168,36574175444400737622622240),(1169,56826413324833400894414988),(1170,837722313356206107),(1171,119311240405144),(1172,62568811035564030844625016),(1173,1058466322915647630),(1174,4422015950924079323985045283856416),(1175,65289705903524282327285908),(1176,1026940026482163865),(1177,3383611),(1178,121510733004833),(1179,29319698112917294823981078),(1180,36574286124867380446691360),(1181,8117414157133615882380),(1182,36574286124865180886564896),(1183,85769423659067),(1184,1059731987518848873676346228762),(1185,710606902247952746125117874198),(1186,26296202859679909463449626),(1187,11584848044703789326362),(1188,10604380193),(1189,1917158),(1190,10604044318),(1191,571996609764109550677930729494),(1192,33853022344527157685223464),(1193,819740898450939932),(1194,15436824666),(1195,871575682010008341325995057232),(1196,1058466873409683663),(1197,127007485976711),(1198,1040455773166624918),(1199,1058448728514674830),(1200,86441553675610017862246425),(1201,1094495670428688586),(1202,932356186828841099),(1203,85769960300575),(1204,1026940026280878283),(1205,1094477525801844870),(1206,1026937277300465809),(1207,1094478076094898346),(1208,601708682934576767230818246815),(1209,11437526296992653131814),(1210,601707171482019217629267410998),(1211,8966176092744169758924),(1212,4381461043096104420541146531512456),(1213,2629947),(1214,8523422700980246069390),(1215,1044962122311065775),(1216,19647258394216945615552526),(1217,102816283861146),(1218,968361891486441614),(1219,1040449725315375251),(1220,932341340871843994),(1221,963850593868234838),(1222,1040428282691272873),(1223,103366643761299),(1224,66496823744058005826723980),(1225,2892097),(1226,29319845686888028321480733),(1227,1292586425543950368),(1228,1589821252104175642),(1229,65893393987035604224016527),(1230,3416379),(1231,2580767),(1232,62871780391747587306209334),(1233,1040449725382910154),(1234,69823878784447326914666650),(1235,716150962276384814),(1236,846779546028187787),(1237,36574286084320138514333728),(1238,11843354666614263267366),(1239,279794095952418218034696757270),(1240,26297162157928486757777430),(1241,16926990787607296603275286),(1242,3449175),(1243,4422025854442032297668523654897686),(1244,26599578080260235488083990),(1245,3383639),(1246,941349639705297048),(1247,2547999),(1248,7896026205551691227270),(1249,932341891634348167),(1250,1040432131183337622),(1251,125359158419656),(1252,117659958714422),(1253,2892119),(1254,932333094467510411),(1255,932341891634380959),(1256,14315123807345938333762),(1257,13825720350),(1258,13825351744),(1259,1687616),(1260,788217906391629963),(1261,188030850195478),(1262,842261101920067731),(1263,986403777719517217),(1264,120409074057373),(1265,29319845722916825407553568),(1266,986391133402873998),(1267,15435563055),(1268,7932924198398517813393),(1269,8966176068551893704873),(1270,788217356300238987),(1271,842269348257251467),(1272,1062978718233223343),(1273,932341340804694166),(1274,2580791),(1276,986406526632845459),(1277,3416411),(1278,2842967),(1279,3579078221848289452046),(1280,1094503917571162290),(1281,62871780463815627174445190),(1282,69823878784447326914224270),(1283,10551974491763392094230),(1284,15704768542),(1286,1040432130981970062),(1287,8634058125577939419334),(1288,120410617389210),(1289,8486340029205837258813),(1290,113809051148334),(1291,19647110820264355939139598),(1292,1058448728716075162),(1293,116560246309013),(1294,1687599),(1295,932347939015483531),(1296,100616656593031),(1297,1917031),(1298,1035914782559707169),(1299,716158662482206859),(1300,977394931881607310),(1301,7932888169051608719494),(1302,15704899680),(1303,14295900304),(1304,601708682528739386011101020262),(1305,11806208971939372072977),(1306,716158662750707862),(1307,968361341596418201),(1308,2842935),(1309,3039543),(1310,968387732895285383),(1311,968388282986668167),(1312,65289669010057027776749704),(1313,1026941125658214554),(1314,96768164479022),(1315,113812742193233),(1316,102816753819802),(1317,4685689757393953241241532473016346),(1318,720663361889640587),(1319,126456119214192),(1320,87421510336535),(1321,3732409073244376042967323861188744),(1322,986375739971518560),(1323,972895730300936330),(1324,10201014327),(1325,19647258443765338347929626),(1326,19647258443769736394440730),(1327,15704965174),(1328,932333094467453063),(1329,129207784136843),(1330,1058466322848465038),(1331,129207784038539),(1332,71031291772857638706069642),(1333,96216797241383),(1334,1058448728581857422),(1335,34758831188952601950732314),(1336,819742001720664094),(1337,13651108582383788974135),(1338,1026941125658230984),(1339,990912328639144083),(1340,103915594293390),(1341,96218677321870),(1342,11585073225236054728730),(1343,986391134678106271),(1344,932332543839166510),(1345,1058466323049865370),(1346,113647550416927178166837304),(1347,1040455769877454919),(1348,95667175825457),(1349,1917007),(1350,968361891486376071),(1351,932336942758183047),(1352,1094495120404332698),(1353,1040449725315760270),(1354,118211594215559),(1355,8412710711340798935190),(1356,936862535503962271),(1357,945830146903646297),(1358,8929206034605582499975),(1359,12416557208),(1360,13872496542762007986201),(1361,1058460275534569670),(1362,932356186829086879),(1363,134156727279763),(1364,599232802819099002784970039455),(1365,8486326530506415587462),(1366,1094477526070509718),(1367,1094477526070542490),(1368,12987016787981636993041),(1369,932353984919879819),(1370,1094495120471548054),(1371,129207314784410),(1372,9003105606939157643476),(1373,1058466322915647686),(1374,118211594494102),(1375,564566551271195428713596698780),(1376,3579078226246335963158),(1377,102815075917981),(1378,120410617782426),(1379,60149335686491133622616095),(1380,15704752156),(1382,27808651491856696322809878),(1383,127007620407462),(1384,26296202859679909463449614),(1385,4624842529188383954416683218780298),(1386,986391685037965471),(1387,1544788004408262688),(1388,29319698144468883111936022),(1389,824242854582894622),(1390,26599578080272879938953242),(1391,29319698112917294823981070),(1392,15436529718),(1393,10551803340134145040406),(1394,11843354684208932642848),(1395,981886983818403975),(1396,564565645462391544464620978314),(1397,1040449725517127830),(1398,1094490172064940138),(1399,114363102093451),(1400,29319845736440270149648410),(1401,69823878784448976383066262),(1402,129207784661197),(1403,129207784562893),(1404,1917048),(1405,788217356233130129),(1406,12214255663),(1407,71031291808897981603897498),(1408,5866758253904959512718),(1409,62871780292669494613074056),(1410,8523368657784717525126),(1411,932341341543014539),(1412,8670996655769617293516),(1414,130869429999517199419834399),(1415,8966144560948835467414),(1416,7896138809287613046923),(1417,986403780672577675),(1418,100065759207481),(1419,1094475876803010707),(1420,1089990971020664967),(1421,990912328974688403),(1422,87421510402081),(1423,7932816107058786025568),(1424,118761685926023),(1425,113813010128967),(1426,1932094823784398922),(1427,932356186828890247),(1428,98416425255046),(1429,579421832554398342737652990090),(1431,11437373169657520209951),(1432,133605830647955),(1433,64986515114354248252702858),(1434,133605495619790),(1435,36573843362462369485094944),(1437,8670996659617572446408),(1438,8670992145571644792974),(1439,130872714015405558066536474),(1440,10551929453568162258970),(1441,289712427268365160154757873716),(1442,8043618172539877081231),(1443,542278793642921171429886263318),(1444,6641602578036832870431),(1445,6899906538517120073863),(1446,11806208971389213605905),(1447,6899798441129268748321),(1448,1040450275608510671),(1449,1094503917571096746),(1450,833266547921461360),(1451,1040455772629491847),(1452,8412701700842472407194),(1453,8412701699742960402574),(1454,8966135548799832473746),(1456,19647258430245742634549270),(1457,70730204160225930347012234),(1458,12986944724889504055321),(1459,1094493471136538771),(1460,8633913992245169840270),(1461,8412683685340961161351),(1462,123616834470152191827386402),(1463,932345738918355079),(1464,842273747377578119),(1465,29319845722916825407553565),(1466,8412683685342639022215),(1467,972895731106177177),(1468,125359158263965),(1469,1666456664415027250),(1470,11806461196059701379097),(1471,8929206035155875692742),(1472,65288156192370657376477319),(1473,1094504467595583690),(1474,133605831139541),(1475,1044962121573015718),(1476,133605830860978),(1477,2398346971400487747601),(1479,8486470663288824971398),(1481,222108463186019),(1482,71032804635591001771557038),(1483,1094493471136735379),(1484,8523422704279586791623),(1485,1058466873409265803),(1486,12618117935304398225478),(1487,127008761258150),(1488,1103503417291456666),(1489,824246153520504977),(1490,6899793937529641377825),(1491,1040450275608019079),(1492,1089975025887764626),(1493,12654984380961251581974),(1494,8929066404872709161106),(1495,29319845686869884500394006),(1496,133605830910133),(1498,1058449279075721355),(1499,73450582456316567458594962),(1500,63475173277808086433841299),(1501,8929215044004330766538),(1502,8929264583050610270409),(1503,1094477526137757862),(1504,47153494035810483368894497),(1505,8412557569709665673355),(1506,1040450275608092807),(1507,972895730904850567),(1508,8929215044004330725581),(1509,8560329705972183711912),(1510,8929061901822569136274),(1511,8929264565456209174663),(1512,8929066404873044705419),(1513,932325396946477102),(1514,1040450275608289415),(1515,1094495670428213395),(1516,8929070911221921120426),(1517,14362214489),(1518,842273746773524627),(1519,36573585072016539659739153),(1520,960671696029296940649682370594),(1521,15704399936),(1522,1040432681274695830),(1523,1094478076094898330),(1525,932332544577454225),(1526,788210208669253766),(1527,1044962122311327951),(1528,103916399558752),(1529,15369224225),(1530,262473514573395310948597170186),(1531,112443752355270242096283730),(1532,7933036814229268979851),(1533,1103511116020621519),(1534,932353985255563403),(1535,10551929453568162258958),(1536,1094495120404078731),(1537,8523413684433464967302),(1538,8412701696994047139994),(1539,73450656243292862095245459),(1540,71032804604059206840533146),(1541,1058470171206344843),(1542,599234011486632664189098901639),(1543,981868288160776225),(1544,69823399115029624413929619),(1545,62871558931738411075223692),(1546,981886980864598043),(1547,1094495119531794579),(1548,684626315714240545),(1549,968370137890807943),(1550,36574175444388092634726425),(1551,1094477525197996179),(1552,65288783368158364753354897),(1554,1040445326933483655),(1555,8412701698093558784147),(1556,1040455772629557383),(1558,1089990971155439762),(1559,52780920610863),(1561,1040445877024710791),(1562,121510732496924),(1563,968376734960574611),(1564,1040450824424702118),(1565,968361341193633816),(1566,1040455773166624934),(1567,986376289995833483),(1568,601708682971479263127449272524),(1569,69823804979453883109982342),(1570,1058470171944542378),(1571,599232499111764944048062873734),(1572,932341341542989959),(1573,11437499272096421175334),(1574,125908511481958),(1575,8412692696942356586638),(1576,1044962121573064870),(1577,128107534688406),(1578,6752197464743610499168),(1580,1040450275608436886),(1581,581900130410785320858819879050),(1582,120410080518298),(1583,66194592298163197122363531),(1584,8412701699739739078795),(1585,8929210537655454359691),(1586,963870386017198219),(1587,284755528844462396549617623062),(1588,6789226074074862731402),(1589,8117283551094550700171),(1590,1035947225669755014),(1591,12617969311018801094687),(1592,87421443252359),(1593,837756402579406875),(1594,788217906391621767),(1595,986376289995923603),(1596,8412526042313250930856),(1597,792729753094414482),(1598,846779546095444138),(1599,133055739748507),(1600,927827290380279867),(1601,98967590600768),(1602,788217355763310656),(1603,842260551761551502),(1604,815247750492995727),(1606,8523328107792261324935),(1607,8523413693231168536710),(1609,1094503917638443174),(1610,8523368657784785199302),(1611,101716571013289),(1612,968374537145409671),(1613,118210990121095),(1614,995415378779332754),(1615,6862977020473640075402),(1616,129207784399021),(1617,129207784300717),(1618,986375740105891990),(1619,842269349196808334),(1621,716157561896435770),(1623,981886983817895994),(1624,968361891486474387),(1626,6457076578413041164321),(1628,968370137823658119),(1629,7932924197847889428614),(1630,8670996655768945770638),(1631,73450914353572713774268550),(1633,102815948316811),(1635,1058470170803527855),(1636,14630608986),(1638,792729753027223687),(1639,1022573837773095336522956595222),(1640,96768768532615),(1641,36574286124867380379582496),(1642,1058466873409249419),(1643,65289410557456870878118033),(1644,15638143144),(1645,15638143161),(1646,15703998511),(1648,8117274542246028476477),(1649,10603585566),(1650,11678236702),(1651,83571004612695),(1652,71032915316044996990574763),(1653,10201276503),(1654,14362542169),(1656,96768768655499),(1658,1425515),(1659,1058472916629209118),(1660,34760233285634986286137366),(1661,1687659),(1663,4746653365566915461945481910894726),(1664,6899884020519520125071),(1666,10551929459065653248025),(1667,113260167282721),(1668,103916131229846),(1669,824246703410618515),(1670,1094475325906346131),(1672,1292581477406097430),(1673,4219253764885110406635521900691482),(1674,702614872478982169),(1675,96768768565387),(1676,127008760987814),(1678,720663362090942603),(1679,824246703410593945),(1680,6752296548333794738314),(1681,932341339932188702),(1684,8412526041763293757582),(1685,98967590600824),(1686,986402128519151755),(1687,8671005660219421343883),(1688,103371201321300480420937750),(1690,8043492070650799120522),(1691,7600770212331275804806),(1692,124806650757288),(1693,8412557571359201657000),(1694,1026919682631073959),(1695,8634062628076712550547),(1696,65893947393870761792094364),(1698,1094495120471548039),(1699,126459005190283),(1702,1425521),(1705,8634121186418619629703),(1706,101167351849095),(1708,842269349196734606),(1709,968374535332282392),(1710,824254950418817166),(1711,6899906528621179781254),(1712,1040432681274720431),(1713,69823878640316744065187990),(1714,8080516174183870578843),(1715,1040418382992457758),(1716,11437499272096421175318),(1717,8375664084311025746090),(1718,102816485359770),(1719,846779546028318867),(1720,1026919682631098536),(1721,124807254859944),(1722,828762948898177171),(1723,15705358383),(1724,1687672),(1725,96768767647783),(1726,963870386016215063),(1727,98967590600800),(1729,86446239720617418101612566),(1730,128649974259743),(1731,1094503917571096749),(1732,1035926881885814886),(1734,87971601793159),(1735,11806425149670160719904),(1736,2398346975798534291481),(1737,1099011912090706067),(1738,968367938397724810),(1739,876640),(1740,1917024),(1741,1035914783297904673),(1742,856711332602670283501880361034),(1743,524335),(1744,12618469225971206258775),(1745,819734301381173264),(1746,1040432681274515591),(1747,6863017558368784269427),(1748,1062978719373934731),(1749,828762946549137542),(1750,8966158051953823932563),(1751,8929264587446643253417),(1752,206716307021912),(1753,564549020739889268130908872841),(1754,981871590655615111),(1755,6936818045460759527558),(1756,981886983952621703),(1757,16309313710),(1758,66498483964537087903039633),(1759,8117382631936224346265),(1760,8080601732130087682126),(1761,842259452384034912),(1762,8412683688093565460615),(1763,7637740263871517638790),(1764,8744783628215493673102),(1765,113643491624268673533354039),(1766,5903674260600472608903),(1767,1094503917570711699),(1768,113261912113209),(1770,98967590600816),(1771,1687648),(1772,111829881506892948957519927),(1774,534845109737661303627906728072),(1775,5829828728713110102049),(1776,702614324535320603),(1777,71032472517629884062892174),(1779,73450656238788712510881960),(1780,61579160985625),(1781,83570400698401),(1782,284752808613717738307371589654),(1784,284753715345052498618726211606),(1785,927825092632322126),(1786,1094477526070321287),(1787,1040450275608486038),(1788,708167595791243854139286085654),(1789,119310770569368),(1790,1022435325195247754),(1791,1058459725174284427),(1792,102264782405665),(1793,1058470170803527819),(1795,574473094970082798742581854344),(1796,86446239585456102966550550),(1797,119311039037584),(1798,8670987639219748421766),(1799,65289853522526062416937096),(1800,963853890657984601),(1801,891791900586811473),(1802,986376289995858059),(1803,824246703410520199),(1804,986388934446801043),(1805,932332544376094859),(1806,1099011915513651410),(1808,1950091627960090650),(1809,968374536809668746),(1810,5866771760855215292512),(1811,10551803339584254976022),(1812,11584825526705987993615),(1813,842273747645841542),(1814,1040455771018879144),(1815,1884366),(1816,15436726368),(1817,128658297274458),(1818,133605092925618),(1819,8633913992243559088167),(1820,968376736571383955),(1821,927828394523099279),(1822,12987016787981636984849),(1823,12617969311018599497743),(1824,26297162157915841098891286),(1825,1094498968694874259),(1827,1058442681200550027),(1828,824246152782233734),(1829,86871619936289),(1830,648571676950536217),(1831,8117414156033902870561),(1832,10604183585),(1833,126453636219014),(1834,932333094467477639),(1835,8929174493463661822102),(1836,8412701699742826209419),(1837,100066161795102),(1838,6457076583911337951382),(1839,932332544376094865),(1840,1040455768535548038),(1841,10201727009),(1842,64986551913254707258335368),(1843,71032730817082911062605962),(1844,8523332624586430890122),(1845,945838393240854617),(1846,842260551895662704),(1848,116561924391024),(1849,954879131560116373),(1850,1058470171138973835),(1853,8670987616130876784779),(1855,968387730009702535),(1856,12215058489),(1857,12214730809),(1858,118761685377159),(1859,702614322790277145),(1861,981871586695659553),(1862,113259361976353),(1863,1053921484755968033),(1864,73450656103665879947215002),(1865,968376734893449369),(1866,571996609764109550677863374870),(1868,119857371365409),(1869,15436726336),(1870,981897974974726225),(1871,983119),(1872,12765583798203610259485),(1873,10604478497),(1874,73450582442805770187129014),(1875,564565645203929936007949082760),(1876,1589803657770450970),(1877,14631419994),(1878,11806735945873540644896),(1879,12987192428367373336655),(1880,1022419930287661190),(1881,1044962121572802695),(1882,70730683680983608022089863),(1883,842269349062525062),(1884,96720965439677298989531168),(1885,10551893430268634284049),(1887,71032767692543465094471831),(1888,13825949754),(1889,85769423691809),(1890,1400672816600842272),(1891,819741997962543137),(1893,29319698144469983294652438),(1894,1418651476888338446),(1895,1292580927314640918),(1896,8486322025807343861928),(1897,450657930411919904025178538010),(1898,581900130816564151434351984796),(1899,10551830369978246414353),(1900,8523368657784717566090),(1901,66496823744058005491163275),(1902,1445708812606111776),(1903,936862535235281035),(1905,10551803340134145040398),(1906,8929061901823307538601),(1907,963857191877664907),(1910,1544752266454679566),(1911,1058466323519627465),(1912,581901641567992283501677453446),(1913,103371201321300479883870230),(1914,1589833896957722674),(1916,8080619748727553458320),(1917,8634058125027579117706),(1919,1058466322848489614),(1922,1916992),(1923,1040455772025577647),(1924,941364485729689761),(1925,127008760971335),(1926,968361341193633856),(1927,215419400557778545337688121373),(1928,12765664862997775466522),(1929,995415378242396298),(1930,819738700904136727),(1932,27506087995559712257204238),(1933,12765664863547799822362),(1934,1292566082363932698),(1935,11806753962473153822752),(1936,15704318048),(1938,1089987120515678387),(1939,12987016787981905428497),(1940,96722736381154319414001696),(1941,842259452384034928),(1942,1040445325121503367),(1943,121510397894811),(1944,129207784259659),(1945,1058448728514699406),(1946,102815747006621),(1948,6936818032266620067982),(1950,15369732284),(1951,26297162157928485549760526),(1952,10604445729),(1954,117657945636953),(1955,73148535450834849361936523),(1956,1062978719843836079),(1959,68915671633577930871070874),(1961,12618009843414642122777),(1962,932341340871843987),(1964,8670902060383414247575),(1965,1035945575932190859),(1966,7637740264971633303691),(1967,1540347076943732806),(1968,8966158069548157690003),(1969,8670902055984361103424),(1970,1040432130981806131),(1971,1094484123408851079),(1972,111834013960417611940257874),(1973,6641625099887354978334)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2533055 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2bac065810f1141 0xeb43e98ed112ce 0x34ac41e89f30572 0x1c2418d8b2901be) (w 0x24494898f0736 0x89a065c241000a 0xae453c825d012e 0x90438483991a56)) (q (w 0x259c1d242d38196 0x90415c8d2b0752 0xe9217fc0cb18f6 0x78c43543938196) (w 0x1c44014802102a6 0xe4c0eb89671352 0x9046958339067a 0xbfc1ca81b5037a))) (q (q (w 0xe920f1c0cb05a6 0xbdc435876d03ce 0x32c1698c7b03c6 0x79e4cc856283c7) (w 0x11f40eb88bb0a8a 0x11e44568a610832 0xa401687b108f6 0x168c0bd819105be)) (q (w 0x57c0f187d31a46 0x34aa065c0cb05a6 0x78e3848399075e 0xc3a120cc1f061d) (w 0x39ac2b042d38cee 0x16c413e815c85ff 0x38fc5ff433d882a 0x1c3c38286851376)))) (q (q (q (w 0x3dc5f24393821e 0x168e50c80c8874b 0x193608185ed1e29 0x3daa33bc5ed0ef5) (w 0x1e8617b82f91692 0x70c234846315b1 0x40428584699286 0x228673a8b948fbb)) (q (w 0xc3a46ac9f50711 0xc4c18744b38966 0xc5e18b830e8627 0xc3a18cc319061d) (w 0x182c187460d8c1a 0x183e307830e8c17 0xc3a308c611061d 0x17d4312456b8ad6))) (q (q (w 0x24a64b5830e8c4b 0xc3a11bc5f5046d 0x182418746058c0a 0x180e301830e8c13) (w 0x12fa193c5f5064d 0x187c18744bf8bea 0x17e02f830e8c3f 0xc3a254c4a9061d)) (q (w 0x12c418744ad895a 0x13062fa84c08963 0xc3a25cc4b9061d 0x181c18744b7896e) (w 0xc7618e830e8c0f 0xc3a192c5f50649 0xc7c18743218642 0x259e548830e863f))))) (q (q (q (q (w 0xc3a2b7c5f50add 0x2bb4187496b955a 0x26a62fa8b7e9333 0xc3a4facb85061d) (w 0x200c18749f7962e 0x282e5c1830e9007 0xc3a530c5f51779 0x17d45e748e391c6)) (q (w 0x2ab62fa8bba9523 0xc3a55ccab9061d 0x305c1874acb972e 0x2046408830e95db) (w 0xc3a39ac735061d 0x2f5c18743a7874e 0x2c5e5db830e9617 0x2f32596c5f5188d))) (q (q (w 0x17d45e84b398bea 0x25d64ba830e9693 0xc3a5afc5f518fd 0x3514187451d8a3a) (w 0x25be4b7830e96ff 0xc3a5c1cbbf061d 0x364c1874b859712 0x2d765ae830e9713)) (q (w 0xc3a5c6cc01061d 0x2c3c18744118822 0x2e465d8830e961f 0xc3a553caa7061d) (w 0x22541874407880e 0x196632c830e912b 0xc3a5a9cb53061d 0xa4c1874115822a)))) (q (q (q (w 0x2e5e6dd830e8527 0xc3a5d8c5f517b1 0x17d41394bb39b0e 0x2ede70e830e84e7) (w 0xc3a44dc5f51135 0x186c1874bbb9c86 0x2ef671a830e8c37 0x395a58cc5f51631)) (q (w 0x17d454e4bbf8bea 0x2f362fa8c0c953b 0x36ba5e7cc07061d 0x17d46314bd18bea) (w 0x2cc6598830e97af 0xc3a59acb35061d 0x258c1874bd99d4a 0x2fa6748830e92c7))) (q (q (w 0xc3a5d4c5f51751 0x2d9c1874c019882 0x2abe557830e96cf 0xc3a603c5f51dc9) (w 0x17d43324c0d9bce 0x305e649830e8ccb 0xc3a26fc4df061d 0x17d41564be797ce)) (q (w 0x2f262fa8bc8855b 0xc3a1a4c349061d 0x1604187457f8afe 0x2eb62fa8bac8b03) (w 0x3d1a60fc5f51859 0x37d41874c238bea 0x30b67b0830e9857 0x1682618cf67061d)))))) (q (q (q (q (q (w 0x17d425e45a18bea 0x2416482830e897b 0xc3a1e3c3c7061d 0x27ac18747c18f82) (w 0xf861f0830e93d7 0xc3a620cdcf061d 0x67c187497792ee 0x25c64b8830e833f)) (q (w 0xc3a012c025061d 0x17d413d47978f2e 0x2aa62fa8aa884f7 0x128a3dbc5f50f6d) (w 0x28c418744a38bea 0x311e65f830e9463 0xc3a55acab5061d 0x17d47924c579b5a))) (q (q (w 0xb06160830e98c7 0xc3a290c521061d 0x212c1874c7f9a1a 0x17d62fa88d29097) (w 0xc3a3aec75d061d 0xa9c18748d39402 0xc3e6d18756854f 0x39323abc93f10a1)) (q (w 0x5dc0fa4a0183fa 0x75c0e981cf0112 0x324604c897c9917 0x324e4588b751c61) (w 0x15fa5a5c1311695 0x15b414483911722 0x18322bfca6d18f6 0x29b61ca8d730c72)))) (q (q (q (w 0x38cc363836d1e51 0x2bc4387885b115a 0x75c0af8c930ac2 0x140c1288b4b0226) (w 0x126c049813103a6 0x295c65c8191152a 0x19125a5c003005a 0x15c479e87450576)) (q (w 0xb44536838d062e 0x307c5a5853f0afe 0xb41218a57152a 0x644002800304a2) (w 0x2d8a168c0931972 0x257c444800307ce 0x24c65c819105a2 0x147475b839885a3))) (q (q (w 0x1c4c2ee87e6871b 0x8740c88dc71232 0xf9e0c4818d05a2 0x22fa2b8c4b30871) (w 0x216a2bfc2d107ce 0x21841f78e9b15e6 0x177631f8b1a87df 0xeec2418edd116d)) (q (w 0x1c0428182d905c2 0x177448c850109fa 0x75c4f985d707de 0xe740ea8087186e) (w 0xd341cd8c63131e 0x15fc09583e70e12 0x151479a81a487df 0xb644d382e113c6))))) (q (q (q (q (w 0x140427e85910a06 0x177448c887f0ade 0x75416183ef10ae 0xe7461b81d713e6) (w 0xd341cd8c63131e 0x15fc09583e70e12 0x17764f9888887df 0x15fc1f7812b07ce)) (q (w 0x15fc09585dc87df 0xfbe1f7829707ce 0x6bc27e814b0419 0xc8428e84b701c2) (w 0x7540438c3707de 0x3861f3857f0256 0x2f720a5ccbb0fb5 0x754089831b1a02))) (q (q (w 0xb44070814b0256 0x232433d414b87ce 0x2d244f782d10966 0x6be1f3814b0792) (w 0x320c45282690f0d 0x29ec33d88cd17e2 0xe741e383af034a 0x2d241cc8709035e)) (q (w 0xf24046829505a2 0x52c4f7812107ce 0xbe417b800a8297 0x1f846428eb4835f) (w 0x62c25a8af284d3 0x23414c881685a3 0x5e44f643c98006 0xb8459f870e87cf)))) (q (q (q (w 0x273a1f7c9e30ac2 0x2645498dc700b6 0x1afc0ce8d688aff 0x228c28488ac8bbb) (w 0x218607581b88f0f 0x151415781410ac5 0x200445d886b0f62 0x1ae20a0c8531196)) (q (w 0x3324454487f9396 0x24ec0d081b6917f 0x22ec34e87b08343 0x23260348a46836f) (w 0x35fc2f6c1fd0bd9 0x2a343f8493b9906 0x272e5468e24934f 0x1ee24f1c3cb1bf5))) (q (q (w 0x53405a49ef8226 0x44c7638824829b 0x18b630a862c94db 0x17fe2ff8a3b1ad1) (w 0x22b258dc179039d 0xa2c12e41b7836e 0xa2e1bd885a84bb 0x158c1bdcde11145)) (q (w 0x1b14499870b14fa 0x5a438e4b3f8d7e 0x3c7c42d879d0ac6 0x22b238ecb3f0772) (w 0x254c1b6879d82d2 0x1c3c32e8a7d0516 0xd3438e89030ac6 0x1c763ce87b08517))))))) (q (q (q (q (q (q (w 0x1cc421085b50989 0x38c333866b0dbe 0x30c24f836d06d6 0x1d3c221803d0662) (w 0x6a40d3880d0a52 0x19e437e87290d7e 0xe1435b86b51266 0xf618381690746)) (q (w 0x30e1a8820f069d 0x38e75183b31c9d 0x1d7a0d3c4051871 0x1c2c69884590cfa) (w 0x3a046b441a98de6 0x7f4698420f869a 0x1bcc67683319de6 0xd34326820f0d5a))) (q (q (w 0x175c45b420f8032 0x57c5f58dd6880b 0x217425087490a4e 0x1bbc4fd8f411146) (w 0x117c5f588568887 0x1284293852502be 0x7f45008c0f0abe 0x26ec4fd87050886)) (q (w 0x19dc67683310dde 0x3d0429f85550032 0x215c2eb8dea8663 0x322c32087e08887) (w 0x7f45008443006a 0x322221cf4103ae 0x72c043849f8bca 0x190444087f102ee)))) (q (q (q (w 0x22042f088b31522 0x110c42e87490faa 0x83c536833101ee 0x155433b81d71c02) (w 0x75c56141cb9e82 0x1f820e5c1cb1e82 0x83e6588577151a 0x3d0433b885d1402)) (q (w 0x127a198c1cb03ae 0x4ac58f44438a26 0x110c65889a6898b 0x1e2444081fd03ae) (w 0xcc43a481fd1162 0x15640e58f410cee 0x7f474341cb8aae 0xcc468a885c8663))) (q (q (w 0x72e0e583318cee 0x8b412a8c89043d 0x34440e1421f8452 0x20cc60088208887) (w 0x24c474086fe8a4f 0x154441c852712ee 0x1c1c48f88330a9a 0x149e536853f0ac2)) (q (w 0x1e4c59880d7161d 0x176c41a455f962e 0x3dc0df45b5906e 0x15443878a970d0a) (w 0x2dfc281882f0ac2 0x6540c889750f72 0x20cc2af84b314da 0x149c2da45518a7e))))) (q (q (q (q (w 0x2a5401585030b32 0x20cc587841116fe 0x14822dac4b3105e 0xc842da87db171a) (w 0xc86419855f0f26 0xc86190815f0aa1 0x25d4290c0a716fd 0x157c1908537032a)) (q (w 0x2ad2190c4b31066 0x14843ed80d5014e 0x12cc4b1853700b2 0x154641989c70a43) (w 0x65410e8a951aa5 0xc08981368b6b 0x149c69f85b50ae2 0x101c281882f0642))) (q (q (w 0x15441e58a970a2e 0x101e41984b30a42 0x15543cc8e2713dd 0x20bc240870f0d0a) (w 0x1ddc53685031052 0xf2c54b80f70a2e 0x20cc25985210aa2 0x101e41c84071046)) (q (w 0x87407b812b0df5 0xc842988431161e 0x20bc2b0870f0d0a 0x14fc2818a6d1066) (w 0x212c03484070a42 0x8740c587b88903 0x259c0af8aef0382 0x98c034884b0902)))) (q (q (q (w 0x1c3c34288e90642 0x29b4419882f0ac2 0x101c290853f0a06 0x11f45d787b8880f) (w 0x57c3ed89a1031e 0x15b44178a8309b2 0xc842598a6d16a2 0x3dc5bf85210a7e)) (q (w 0xbaa240c407156a 0xbae19084810ad6 0x20cc1758b990ad9 0x101c47185210642) (w 0x24c65a87f085d7 0x17ec5f64321811a 0x312c51d8dd8880f 0x14860c68b488903))) (q (q (w 0x1f82293cbc10fc1 0x3e00787f103fe 0x14c642882af0f59 0x2c022a8c21d191d) (w 0x94416f4571810e 0x19b434e45b58126 0x21443d688390eae 0x237410e89188bf7)) (q (w 0x35ac0c48c688c83 0x8dc14b8aff0ad2 0x1542326c24f0d9a 0xa5c4af85b51502) (w 0x346447282248ccf 0x323a333c667046e 0x23aa335c3050132 0x9b472e83ed1ad6)))))) (q (q (q (q (q (w 0x26459480d11ae6 0x286435d82d91e6a 0x19ac11b829712be 0x148433380050312) (w 0x24821f6c0c90c9a 0x320c1978dd503ee 0x78c0d28bf10fd6 0x62479a898f0e12)) (q (w 0x37544908d2a83c7 0xeac5f881d71906 0x3ce40e88ced1d02 0x6240f182d5190e) (w 0xfb41228251042e 0x78e064864d0a42 0x297a197c36d0771 0xfb627686f50e82))) (q (q (w 0x386a290cae5065d 0x17546c4464d8266 0x8bc2bd823512fe 0x15ee463857d0466) (w 0x15f61b685091241 0x199e00a813504f5 0x175462685d71109 0x2332336c897118e)) (q (w 0x8d41178c830afa 0x19e646388b10466 0x31d40438d1d080d 0x2fcc49d87a70ec6) (w 0x19e40eb81f703fe 0x8bc641857b1066 0x19b44588233046a 0x8ce09a8a9c845f)))) (q (q (q (w 0x8be463822f1a99 0x1fc11acddf0fe1 0x2f5c26044079292 0x1f2a2bdc45d0692) (w 0x38c3d0466d929a 0x1f4c2848ad91292 0xb74434804d07aa 0x15cc1278a0d08fa)) (q (w 0x2b6c3e180f71622 0x12ec1e68c9d0f8e 0x19b406c84c119ee 0x19e667a8d6681c7) (w 0x130433c809101c5 0x38e06c8adb0cda 0x2b6c0718b110dc1 0x19b406c8d23141a))) (q (q (w 0x2cf415a40e3845e 0x4e400f802b16ae 0x3646918a0d01c6 0x1f8c27540e38cda) (w 0x38e0718ce48cf3 0x1f3c3e987711839 0x3d043e38d5b0f7a 0x11d2071c0e3024e)) (q (w 0x1b5a33ec07f12da 0x2f4c582869d8bc6 0x207406c847b00fe 0xc0416c46b589e6) (w 0x204c10c82251c46 0x13cc40e80d90122 0x1b865a987228dbf 0x13cc40e890d11e2))))) (q (q (q (q (w 0x1c8a37dc6b50dbe 0x1bec4d488f10a32 0x13cc40e86df0136 0x27fc51645198d6a) (w 0x1b7e67a88a90f56 0xf3435a849908e5 0x285a28cc51907a2 0x146423d46b585c2)) (q (w 0x1be60b886f88a33 0x1bee3af87551bf2 0x178c6bb84330dad 0x2c142198cdc8dff) (w 0x13cc40e80d90dfe 0x2b3c51847298a32 0x1b7a3a0c5831846 0x33d4454820b1b3a))) (q (q (w 0x2e2c33f839d13f6 0xb0c23e8ed700de 0x1b7c1cd86fa8dbf 0x164394874106b6) (w 0x10c4219805b009e 0x106424d86ff160a 0x49c28c84791292 0x36407184f3103a)) (q (w 0x1be4484435b81ee 0x1be679088b28dbf 0x10cc02d8a0d1295 0x14641ad80c917da) (w 0xd6e06c84f3103a 0x36ac1b286b505b1 0x204c10c87e10136 0x25241ad806900aa)))) (q (q (q (w 0x207407180d901ee 0x2f4a1adc51909e6 0x17641ab46b58dfe 0x13cc40e8bed0192) (w 0x36458286b501b2 0xd6c28c84f3103a 0x216c36f883e8d6b 0x32400a84848e53)) (q (w 0x207423c82df0e82 0xd6c03f835909e6 0x146435a805b0d6a 0x8dc139894a86b3) (w 0x1fc23c896d0952 0x8bc28c843306b6 0x13cc40e83591b56 0x35dc064435981b2))) (q (q (w 0x8c53282b506b7 0xd6406c8139003e 0x86462287188a33 0x1a7406446b5843a) (w 0x146409186b48e93 0x6cc4db451981b2 0x19c00c820b19da 0xef4676858c80cf)) (q (w 0x1c189835d06ca 0x327c17080671aba 0x36e400c88f105ba 0x3dc09c801f0046) (w 0x2b440980e30936 0x12ec26b83d1193a 0xd6428c80d90982 0x2ca432c4067845e)))))))) (q (q (q (q (q (q (q (w 0x13040338123043a 0x19e1ac80d90a32 0x22a44278171126d 0x11f467a8a2d19da) (w 0x1d0c15a843b08ea 0x7c25d84c107a2 0xf4a105c59d043a 0x112c11b8acf095a)) (q (w 0x8c2ce8a650b5a 0x48c105835d845e 0x19c2ce821d0046 0xd6407180d901ee) (w 0x31547a040679026 0x364056806703d6 0x2d62033c35901c6 0x101c4a48475092a))) (q (q (w 0xc2188ea3030a 0x2acc0d9420b845e 0xc203894900c2 0x6ca23acea303ae) (w 0x11d228cc04f00b2 0x82c64e84bb09ae 0x228c36f88488417 0x3dc506801508eb)) (q (w 0x38c10580030936 0x106406c83590af6 0x1636033805500b6 0x211c3d18285128d) (w 0x27ec295885b1152 0x360c0b1867f133a 0x1bec5c58728850b 0x14640dc8207073a)))) (q (q (q (w 0x1642c680c9050a 0x3dc20c8433009e 0x38c773820b0936 0x15ec25d84d7193a) (w 0xa1606c835900ce 0x2e2c1ce804908f5 0xb940648cf510ca 0x163467a87668b1b)) (q (w 0x1d922c6c96505ca 0x1245a9839d0bc6 0x25942c6847b121a 0x12617280c90006) (w 0x178c4318a130ec9 0x11ec03f890d16a6 0x163617280c90006 0x213c3d583a30589))) (q (q (w 0x58c2c68cf510ca 0xb9406480491b06 0x130426b857b050a 0x82c07b8c9d0976) (w 0x364071835900ce 0x82e117867c8093 0x1c8a142c18518b9 0x124218858d85ca)) (q (w 0x12f45cb467d80ce 0x19f453288a100a2 0x124218857b05ca 0x8bc06c835900ce) (w 0x13bc0348eec8093 0x10c41ea849b16b6 0x19e117852f0032 0x100c2048b031291))))) (q (q (q (q (w 0x19c0eb8ea31cb2 0x3a8c7204067845e 0x19c29c815f030a 0x6421883d50936) (w 0x12427b80e301ee 0xd661038eda80cf 0x57c1ac83491b05 0x3612201c45d037e)) (q (w 0x15c5a98a0d19ea 0x75c751851906b2 0x13bc37a86850806 0x7ac433440380fe) (w 0x126c20180188a5f 0x130426b8c9d07aa 0x100e25d83cd07e2 0x110a33ec5731a99))) (q (q (w 0x19f40648bdb0456 0xf3424d8a2f0ae6 0xeea33ec0191292 0x100c33e46b59512) (w 0x38c07b80670976 0x13dc06c802b0272 0x130460640678092 0x8a411384f7044a)) (q (w 0x364024802b00ce 0x33d43894139845e 0x57c5068cbd0807 0x5422189b900d2) (w 0x262c11282190fd6 0x1fc40f58229044e 0xf5424d822f015a 0x13dc01580670272)))) (q (q (q (w 0x36407b80e30092 0xac532894a8093 0x12406c813d0046 0x22d42848eca80cf) (w 0xaf40ed40ad91b6 0xa41ae806681c7 0x12406c813d0056 0x4e6485886a80cf)) (q (w 0x13aa071c1d701c5 0x19f628482bd9226 0x7ac15e86df1089 0x3dc478865f0ed6) (w 0x10ec01487430526 0x106400184bb07a2 0x11f4011802b08f6 0x12409e80190b5a))) (q (q (w 0x36403384c10936 0x228c33e885a8df7 0x1bec47f467d915a 0x1d0c14980f70cfa) (w 0x12ec1e8843b0052 0x8c015847b0006 0x19c26085ad08fa 0x12406c813d0032)) (q (w 0x16bc20b40678936 0x4dc11283d30072 0x371429d8edf1546 0x13cc02480d912da) (w 0x8bc03384a909ee 0x16bc2378e06882f 0x89410e85c5089e 0x2e5a237c22f0432)))))) (q (q (q (q (q (w 0x12a42378a670122 0x217c2b58c0288df 0x103c2d385c28b5f 0x26c501890d0866) (w 0x18d4306440f845e 0x86410e8b290b82 0x11ba2d3c0d90122 0x12a406c85a7081e)) (q (w 0x13dc09285af082e 0x103e024806709e6 0x2ca4237c05f0c19 0x103c23d8433043a) (w 0x16cc27b80d9024a 0x1d0c478440f80ce 0x103c09b84f70052 0x169e03380d90092))) (q (q (w 0x11ba2d7c5bd1891 0x270c2d988930646 0x11ec01484170b5e 0x1dac03384f70046) (w 0x12420781370b4e 0x58c5d7440f81b2 0x28bc36e416388ea 0x26a406c8049026e)) (q (w 0x19c27984f7081e 0x11cc2198e52882f 0x105c0928a2f0a76 0x13dc20789a901b2) (w 0x394a20bc06709e6 0x13cc06c8125160a 0x132406445a780ce 0x17542ec88a70993)))) (q (q (q (w 0x1ef22d7c8ab08f6 0x4e44908017802e 0x1764064876b1d02 0x4c433413981ee) (w 0x1e3446f816f06de 0x20e446288790ff6 0x1bdc29581390f9e 0x1c1436386850ce6)) (q (w 0x4e07b85650e1e 0x17542ec84c91201 0x1064009890708f6 0x4e01185af08f6) (w 0x22dc23a876b1a99 0x11ec20c80130f8e 0x4dc51f802308fa 0x12424d80f70b4e))) (q (q (w 0x19c27b840f01b2 0x49411a4013882e 0x36403380131e82 0x19c27b84171bfe) (w 0x1a140e18ce28027 0x76c24285630e1e 0x32429c853f0aaa 0x1a4217844500a2)) (q (w 0x4e655d847d14ca 0x103e10c821d0b89 0x2aec011896d0272 0x4c2538a65085e) (w 0x19c27b80d901ee 0x30f44a54013845e 0x12cc11b81399026 0x13dc2c680670026))))) (q (q (q (q (w 0x4e220bc01300ce 0x4c11b84170862 0x3bea09cc0670966 0x21a416f44178046) (w 0x3b6456787a888eb 0x13cc64a85831026 0x4c50444c989ee 0x32bc36f88be8b1b)) (q (w 0x310c12d416382c6 0x58a12dc0291692 0x1641ac825b1d46 0x28bc03f847b0832) (w 0xa409b8a0f08fa 0x12424d80f714ae 0x4c11b80d90b1a 0x26a426984d707a2))) (q (q (w 0x4e403384f309ee 0x75c28c8ea28053 0x96e048847482c7 0xd6a1acc0511565) (w 0x30f409c84f704b6 0x4c11b80670052 0x10ec593871884b7 0x26a41e880d904b6)) (q (w 0x30f409c84f309ee 0x4c11b80670052 0x36420b87188053 0x105e304839a84b7) (w 0x28c402d840d17de 0x11d664a858308f6 0x24402984171885 0x252c1ac84750006)))) (q (q (q (w 0x13dc014801309e6 0x243a1acc04900ce 0xb9420c88bf0dbe 0x3dc1ac87230936) (w 0x13dc2c680130272 0x25b44a4435980ce 0xd6403380290952 0x304c1e94417845e)) (q (w 0x1fc1058427009e 0xa425484171292 0xc09b806709ee 0x1241ac81d701b2) (w 0x13dc12d4049845e 0x12426480130272 0x4e03380290952 0x363409881910981))) (q (q (w 0x4cc00c402981b2 0x93c14f40498026 0x2644e782dd04ba 0x8bc63084ba80cf) (w 0xf4478485728273 0x7440338139079a 0x2fb47ac857b1622 0x4cc09780d90132)) (q (w 0x14c445540678026 0xeec6c78c2f1e8a 0x96e03387228417 0x82c2b283a31091) (w 0x1bd44dd86c70e0a 0xf54675832909d2 0x10cc69781a508f6 0x126c07b825b197a))))))) (q (q (q (q (q (q (w 0x11f403380c90092 0xcc406c81330af6 0x8bc009811f0aee 0x13045a9825a8093) (w 0x63c7ad805900ae 0x36400981330092 0x12ec0c781388093 0x4cc06c8049145e)) (q (w 0x176438140498026 0x324009812f01b2 0x23c024413980ce 0x1c8a024c0130272) (w 0x19c00980490e36 0x83401440498272 0xe8c0518f1f061a 0x198407280310346))) (q (q (w 0x1a2c34386690d46 0xcd420084cf0182 0x50c1a882650556 0x1abc756832f028a) (w 0x19e437a86c70ce6 0x33ac45d84eb0fea 0x22bc3f7849b01ee 0x20bc3c2885d06d6)) (q (w 0x364271813b0022 0x3662014c0490026 0xa400c84c50866 0x11f456b40298026) (w 0x4ec67685ad09d6 0x36424d80f70032 0x8f44d740318092 0x371c3ed86d70192)))) (q (q (q (w 0x1c0c7868b051876 0x4c402480d901ee 0x2762033c4f30026 0x310c206857f1e12) (w 0x3b141a940a397de 0x29e40dc8a590a7e 0xc0410681131ce6 0x15fc53d89d91126)) (q (w 0x2e5c254847d011e 0x28c11b84a90f12 0x252c29d87410472 0x4c402480d901ee) (w 0x4c033808f09e6 0x109c027805b045e 0xa4033843300b2 0x13c0188028809f))) (q (q (w 0xf4421184ba8053 0x13e0db88528063 0x89c11282291819 0x36421784330982) (w 0x4c0148121023a 0x1bfc0644067845e 0x10ec02d808f102e 0x3065178a0e8147)) (q (w 0x16444d883030c19 0x304072c23907aa 0x135424d82df0226 0x1c8c21d805b011e) (w 0x3dc0e882050146 0x13040248019023a 0x10ec02c808f0976 0x4c01481210062))))) (q (q (q (q (w 0x100a018c06701b2 0x19c01884311b8e 0x4c06c8029023a 0xc61178b5b0053) (w 0xadc033ccf51185 0x89c1128229043a 0xc40118099011e 0xc6014801301b2)) (q (w 0x12423d80231805 0x13dc27780188147 0x30624d80f707aa 0x4c0e4802908f5) (w 0x2e5403341398062 0x19e11382250452 0x4e40158dc7043a 0x3640188191031e))) (q (q (w 0x144a018c22f0026 0x142456c41398402 0x4e42ca804f116e 0x371c23e80ad0ba6) (w 0x126c07b87231532 0x641ea80290026 0x13dc06c80310276 0x30437789fb0056)) (q (w 0x3462027c22f0092 0x380c191822d04aa 0x15ac10c82991006 0xfc402780ad96a6) (w 0xac26084bb079a 0xa402480d909ee 0x23c10e40318062 0x364051847b0046)))) (q (q (q (w 0x4c0148031154a 0x2a9406480d90d3a 0x13e00980290062 0x4c014803111dd) (w 0x13c04a847a8147 0xc401480130146 0x3646e388f28053 0x200c25d40318026)) (q (w 0x28e53f804f8982 0x28c033821d009d 0x1b5c62182191652 0x8740098dc70062) (w 0xc6117804901b2 0x1674260856b0875 0x4c440980d906ba 0x254015844b08f6))) (q (q (w 0x33b2027c0130062 0x19e009811d0262 0x7440af852b12a9 0x19c27586ef13f6) (w 0x2540eb849b01ee 0x4c09880290032 0x14cc0e840678832 0xac23d804f00ce)) (q (w 0x75c0098031012a 0x13dc5fe40318052 0xa40eb804918ca 0x2ff2027c0130062) (w 0x39416f406783ae 0x23c0e880570e46 0x19c1f8846d015a 0x130425d83cd09aa)))))) (q (q (q (q (q (w 0x75c06c849b01ee 0x48400c80310006 0xa45368013009e 0x75c61f404f8092) (w 0x19e009808f0052 0x19c0278aef03a1 0x75c0098031011e 0x145447d40138052)) (q (w 0x2cd2014c22f09ea 0xc61e88553097e 0x25a2027c22f07a5 0x8bc4984067845e) (w 0x2b611789c68147 0x2ba2060c22f09f5 0x8bc00640e5845e 0x2e117800a801b))) (q (q (w 0x23a2003c22f000d 0x8bc2a7413b845e 0x6de11788108347 0x173a0e4c22f16d5) (w 0x8bc5ba420b845e 0x9561178b78847b 0x2d6212dc22f12f9 0x8bc5ad425d845e)) (q (w 0xa7e117874484cb 0x290a186c22f14e9 0x8bc5794329845e 0xd761178c4e86b3) (w 0x31e21e9c22f1349 0x8bc69d43f1845e 0x105e1178a968803 0x2c3a213c22f1ac5)))) (q (q (q (w 0x8bc55f443b845e 0x11b61178d708897 0xa3a23ac22f1809 0x8bc5e7428f845e) (w 0x13161178c088983 0x1eba264c22f17d1 0x8bc69444cf845e 0x13a61178c0c89ab)) (q (w 0x309a277c22f1785 0x8bc13144f3845e 0xac611782b084c7 0x1e0227ac22f12d9) (w 0x8bc59d44fb845e 0x14ce1178d3c8a33 0x372229dc22f1e9d 0x8bc502454f845e))) (q (q (w 0x15ce1178cbc8aa7 0x1c322bdc22f12ed 0x8bc569458d845e 0x169e117867a8b2b) (w 0x2c222d7c22f1729 0x8bc64845c1845e 0x6be11781ae8b9f 0x36ca168c22f05a1)) (q (w 0x8bc7534609845e 0x8be117855e8c6b 0x1e3a2afc0ef0361 0x178c2a446618206) (w 0x276a2a4c0c919ea 0x37da334c86f021e 0x15fa33ccb510026 0x21ca2bfc5cf0256))))) (q (q (q (q (w 0xf14539467b83d6 0xf040ec467d8786 0x189c3df41d98786 0x17a20ecc1d90a56) (w 0x10bc12e85c502be 0xf0c1e081d88bd3 0x189e2cf862c83b3 0x202c316c5d910f1)) (q (w 0x1a2e2ea88788d0f 0x202a34ec24b0e85 0x175c43c46a38bb2 0x1b762b585ae8daf) (w 0x1b7e1e183bf1739 0x1cd237dceff0619 0x12cc217830d1dde 0x1c3604b81c88dff))) (q (q (w 0x21e438cc5d510e9 0x152c2998d188e53 0x15ac14b8b911942 0x310425c8a828a97) (w 0x1d0621882648e6b 0x234a3a2c6690f7d 0x39d44f980131652 0x19a23aac56b16ae)) (q (w 0x21c457581d913fa 0x1efc4698a8301ae 0x39d435e8c410eaa 0x175c436856b16ae) (w 0x1ca443c85d310ee 0x27ec0ec47638d0e 0x12e433488710dde 0x1d8c3438013096e)))) (q (q (q (w 0x1af462087550f7e 0x1a1c2b58b571cea 0x21dc39485d710da 0x1cac33e88790ba6) (w 0x19a44fe8f108cfb 0x261c3df887110de 0x21b41e081890326 0xc0c50c815f0bae)) (q (w 0x1cac394854b0c02 0x174c43b83c3078a 0x1a1c33e884110f2 0x39d45838d728ec7) (w 0xc0c1ca87630d7a 0xa5c2a58f2d0c02 0x21dc436867d1082 0xf1439585d30bae))) (q (q (w 0x1a1c39488790786 0x14ac0ca88708cfb 0x1d8e796815f0d7a 0xf0c1e082971432) (w 0x1d9e2e988768ecb 0x1bf439488790eca 0x1aea3b2c6870cfa 0x174c43b82970ec6)) (q (w 0xf0c1e087651752 0x1ca43438879069a 0x1d123b1c67d0dfa 0x10cc16f8a930bea) (w 0x1a1c39482990122 0x276a3a2c67d0de6 0x7643df80f70262 0xfa45328871050e))))))))) (q (q (q (q (q (q (q (q (w 0xb0c1e183c5012e 0x1af20ecc87708ba 0x174c43b81d90e8a 0x21e43b18841060e) (w 0x1bf437987290d0e 0x14ac43841d98cfa 0x3dc4f9815f0316 0xf0433489db0f7e)) (q (w 0x1bf437986870786 0x7944b046698cfa 0x21c443988410f7e 0x2994534812b0efa) (w 0x196c343825b0052 0xf9433c80090cfa 0x1d163948669130e 0x1efc3ac8e3d10e5))) (q (q (w 0x21e43a280990116 0x140c33e870b0d0e 0x19f639486690cf2 0xf9433e82370b25) (w 0x1ca40ec86690cf2 0x19a62eb886c83b3 0x1af20ecc87903b2 0x1a1c33e8e7516ae)) (q (w 0x19a439481d90ad6 0x76643c876710f2 0x862334c6df10f5 0x2d4c224861b16ae) (w 0x21dc127856b085e 0x209c2ec85d31016 0x175c436871903b2 0x1b5c1a4467d90f2)))) (q (q (q (w 0x21da36fc1d9104e 0x174c43a880b0eaa 0x5c43df85d50bb2 0xefc284881902be) (w 0x210443c83c30782 0x21cc33e88710dbe 0x1c66437887b10da 0xf94506844510d1)) (q (w 0x209c04885d510ea 0x21b443c867d03b2 0x1a8e43c86a30e32 0xf0c1e0867b1e31) (w 0x210433e887110aa 0x30b4555467b8dbe 0x26404a86bd063e 0x1a433d87bf0266))) (q (q (w 0x1c6443681d9104e 0x37f42c9467b8d46 0x21d433c83e504b6 0x1c64351867b0baa) (w 0x21e40ec882710da 0x13fa33dc8790bae 0x1af454a802d183e 0x5ec0bc81771672)) (q (w 0x209c099867b02fa 0x264343467d83b2 0x1b7e36b886c8d47 0x209c33e86a10d46) (w 0x15dc35e467d83b2 0x7fc01a8d0b0eb2 0x209c439885503ae 0x2dbc35e471983b2))))) (q (q (q (q (w 0x7644138d0b139a 0x1c1455888788e8b 0x1df428584e71376 0x1d1410182010eb2) (w 0xefc36b886d0e32 0x21cc33e886f0786 0x142e351825a877f 0x15c4ec89bd0d19)) (q (w 0x2834690811f19e2 0x1a1c04c89c5049e 0x209c1df86d710da 0xefe345887503b2) (w 0x142a334c66910dd 0x1b7c0ec88270266 0x17a4420450b8cd2 0x21c40c88eff1256))) (q (q (w 0x2644f9815f0a56 0x21dc436880b1eb2 0x15bc2ed85e10bc6 0x1bcc37e850b10ea) (w 0x1804396872b0cba 0xf141e083bf0606 0x19ec0ec88270786 0xe8c2f543bf90e6)) (q (w 0x6fc0af8a828783 0x14da024c0f70092 0x268a072c42901ca 0x36da285c6790276) (w 0x174c43c45eb976a 0x18c41b28be48cfb 0x140c222859f1bfa 0x30f41f2867918a2)))) (q (q (q (w 0x1b5c436887b049e 0x1c9437987370cd2 0xf1418186010e56 0x202c439867b0786) (w 0x76441387290c5a 0x70a1e1c67d10ee 0x1b1c34283bd0cde 0xb840348a16878b)) (q (w 0x1af414c8cf1141a 0x1bd43348c99025a 0x358407b8365078a 0x1efc0f583c3138a) (w 0x93c4398855077e 0x18b440581d9104e 0x76633e88770e52 0x13a1dfc0f71ec9))) (q (q (w 0x6621e1c3dd084a 0x5bc0e041999662 0x3e407e407580ea 0xb5c42840f983b2) (w 0x18bc30c857481fb 0x10a4027416f8c62 0x94c0d384a708ea 0x9620d3cbd50dda)) (q (w 0x13521e2c95f1e66 0xa5c7998ca70e12 0x16e44fa804e8853 0x12dc10c44a78b96) (w 0x3a625580e88b73 0x17544408aeb1165 0x27a2316c8b70bae 0x3c740df46698406)))))) (q (q (q (q (q (w 0x3c9a33dc1710cdf 0x2d0a33ec1ff122a 0x1a1e0ec85430a82 0x1d3a345c12d0d95) (w 0x7e451946a383de 0x189e313860c83f3 0x15ac55a8af50af5 0x13c2bd8c588d7b)) (q (w 0x13f45d385b88daf 0xfac1f081b68b73 0x91423641b78006 0x33a214ecce9053a) (w 0x151417f43e18796 0x18dc39e8e9d0e16 0x6943168d790c56 0x54c0eb86390372))) (q (q (w 0xf84236827f04fa 0x185414e8c170b3e 0x184c5db831901a2 0x2cc425b87c11776) (w 0x16e410c89e30a06 0x1094228842d089a 0xf2c22785cb1416 0x15ac4fa86bd0dae)) (q (w 0x1b6c45b427d836e 0x6407b825a84ff 0x6742c78353053b 0xb3c16583bd0d7e) (w 0x172448a42ff80d2 0x22dc23e84f50aca 0x140c05185151546 0x1e3400c8df707ca)))) (q (q (q (w 0x20e407b80ff021e 0x70c3558a1687c3 0xb0c39182ff07c2 0xbfe17e8e831072) (w 0x2eda1f0c3af0731 0xe4c4e9442d8c42 0x35d46d343938aca 0x1a40af8428889b)) (q (w 0x6fa227cbff1682 0x22da228c351137e 0x2e1a2c7c53f10fa 0x13d4154459f98a6) (w 0x18864028a928b73 0x219a315c3e50b25 0x77c45b4637879e 0x147a0efc7ad0f9e))) (q (q (w 0x271406446ab977a 0x2224365894a8d7b 0x219c3ab8d908d97 0x3a0c19946d78f9e) (w 0x219c1e089330d7e 0x6043d6818b0f9e 0x20e40c98851060e 0x1bb65a0889c8dbf)) (q (w 0x3b8c16582cd14b5 0x21443e7815f058a 0x7740c987570f5a 0x3240c0818b10ce) (w 0x141618aaa8e33 0x222a394c0db01aa 0x1fa43b4842f1d76 0x3b8c03482db0882))))) (q (q (q (q (w 0xccc14686bf11ea 0xd941a2826f0a66 0xcce433835f06c6 0x183c19987290191) (w 0x3540af861b0ada 0x21443e780dd01b6 0x219c0ee87ad0326 0x702199c1810316)) (q (w 0x22dc034872984c2 0x15342df853f0a9e 0x252c717842f12b2 0x219c0ee83330ade) (w 0x3740af88c50ff6 0x64c428818b0f9e 0xcce0ec81810f5a 0x153c1c480691d99))) (q (q (w 0x15342e285bf0506 0x38bc217895903be 0x60406e815f1296 0x2144183818b0f9e) (w 0x15bc19988390326 0x2564229892a8e7b 0x2ad4169856d0b82 0x37406d80d50f26)) (q (w 0x1fec130886685a7 0x9860ec88b7118a 0x2d0403482d31139 0x256429f82611dc6) (w 0x1cf40ef894b1c5e 0x3740af83331072 0x64c428818b0f9e 0xcba130c1810f5a)))) (q (q (q (w 0x64c46f88670eae 0x9844e288390302 0x23d435f80db01aa 0x271444e88391682) (w 0x57c62087230d96 0x62c3e780db01aa 0x271436f42d384c2 0x1c6413080db01aa)) (q (w 0x62c0c081df05a6 0x98616b82a081ab 0x237c45b89071271 0x237c1b7853f05a7) (w 0x79445b43338f1a 0x183c30a83330f9e 0x4ac08d80d70f1a 0x12e406a85370876))) (q (q (w 0x8043ab86b483cb 0x3545084333840a 0x247443e443b8972 0x10ec3d681df15c6) (w 0x35429b853f116e 0x43c46f88510972 0x10ee0f2889d0f9e 0x1484229ca110ead)) (q (w 0x14fc46f883910ce 0x35436fc5370d97 0x79445b889d0972 0x7c445b41e59072) (w 0x12e406a8c771422 0xd340f281d70876 0x35845cb41e59072 0x22dc00a8cd306ca))))))) (q (q (q (q (q (q (w 0x14dc29f800511be 0x354260889d0c36 0x79418f860f0c2a 0x38641e7443b8972) (w 0x794433843b03ae 0x24a45d0860e83cb 0x24002853703ca 0x1e320f2c4b901aa)) (q (w 0x22dc0f5889d0fba 0x31cc5258e2e879f 0x219c42881df0eae 0x2459480d51422) (w 0x32221dc0df000a 0x10ee21d84c1943a 0x323c17085bd05b1 0x14fc7178995049e))) (q (q (w 0x27c29e85370872 0x8143d688b70906 0x10ec70c85a503aa 0x2459480d510ce) (w 0x10ee42880df000a 0x104c0eb86df116d 0x22da30dc0d5000a 0x284429b81df0d96)) (q (w 0x34406a861b15f6 0x37c00280091652 0x7941928339045a 0xc9644e843b0982) (w 0x14fc45b8f451d5d 0xd4435685370e16 0x20e442c886706d6 0x222c06f830301aa)))) (q (q (q (w 0xd46192878d113a 0x323c2de8c9706fd 0x38bc5f2824f0a7a 0x2ca406a888b1516) (w 0xc9406f80050012 0xc4626083510622 0x3540028359171d 0x140048b290622)) (q (w 0x105c29b431181be 0x140048b29158a 0x252a192c0df01aa 0x35406f83519506) (w 0x7160e28be48877 0x186e54188d719ea 0x2d82365c5df11ad 0x277c63988671d06))) (q (q (w 0x1f3c0878a1108a6 0x20e436580c913e6 0x24594843b0c36 0xc445418237000a) (w 0x22740f280df01aa 0x2c343874311864a 0x237c741889d0b1e 0x20e419489df157a)) (q (w 0x302192c7cf10ce 0xc9453b40c187b6 0x2ca406a89f30636 0x37c18880050012) (w 0x35406f8a830e46 0x130431f86ba864b 0x24192843914ee 0x10e618880d501be))))) (q (q (q (q (w 0x219a21dc52111bd 0x17942d1458f9d86 0x14bc3e7461b9516 0x126c5ed8c6e8a5f) (w 0x2ffa36fc89d0d97 0x22dc29785631192 0x14fc3e7870b0cb6 0x1c641ee83288e33)) (q (w 0x78c3e786df14ee 0x354161839b0512 0x1bcc41c889d03ca 0x2f6c276473d8872) (w 0x20e43e7810f0de6 0xf5438c44ed913a 0x20e444e8a7709da 0x20e43e786f30d96))) (q (q (w 0x158c45b44ed913a 0xf4c23946cb88fa 0x14fc0e781d70d96 0x14f429c80d9095e) (w 0x13b6276870b01aa 0x1c6606c89f30f69 0x10bc39e83250541 0x13b606a800909da)) (q (w 0x12543658b1d0135 0x2400283dd1576 0x36429f80ad01aa 0x1cf606a852d04ca) (w 0x1c8a3a2c31b04c1 0x1d8e06a87599506 0xd423a2c0090e89 0x11c40e3435181aa)))) (q (q (q (w 0xd443b18f07049e 0x8dc29e80090e8a 0xd460f280d51506 0x126c39e85671de9) (w 0x1c8c1958a831cce 0x214418380d50012 0x165c468447183ca 0x2842b385890472)) (q (w 0x195c0ac860106aa 0x1a041ea85030e4e 0x2ffc79f84430cfe 0x7a445b40a1821e) (w 0x79400280a102b3 0x12d444e80d30936 0x36406a89f30f9e 0x3d1422140a18ed2))) (q (q (w 0x78644e878d03c2 0x2841b2815915a1 0x43c24d876903c2 0x36406a89f30f9e) (w 0x252a050c4b5113a 0x56604585730aa6 0x28606a84af0142 0x16620f0c52d04c9)) (q (w 0x11e44d8840d0472 0x13c1f983dd047e 0x1b640f085390846 0x411b894b1446) (w 0x1a4036806b0ae6 0x2f40ac87690142 0x126c22e81e50ff6 0x27cc3e7810f095e)))))) (q (q (q (q (q (w 0x12d444e80d901aa 0x7144a5400183b2 0x3542b9823701b2 0x1592050c06903ca) (w 0x1c1445b80e317b6 0x1b7c23c89bb08fa 0x176c468855307ba 0x108c02780a11072)) (q (w 0x34c25784b50012 0x78406c89f30f9e 0x354034857311ae 0x35403481e10a72) (w 0x1a140718bfe8143 0x23442a986df0dea 0x12bc0048bc90bb6 0x1f3c25a889d01a6))) (q (q (w 0x78405080d913e6 0x79406a857311ae 0x20e44e2894a81c7 0x35406f857301c6) (w 0x1ca445b40e381b2 0x14fc2aa87ad18e6 0x31c33188d70656 0x271416b80fd10ce)) (q (w 0x1f3c06f88c50ff6 0x28406c80d513e6 0x5660ec80e30116 0x71606a8a191295) (w 0x79442883070001 0x3cfa000c1591072 0x8dc16a80c71e16 0x450c81c50736)))) (q (q (q (w 0x38c04581591072 0x3544f987cf0142 0x37c06c849b03ca 0x1ed2000c4b5113a) (w 0x24002809b0ae6 0xd8a050c00101aa 0x23c427684270a76 0x12d406c86b50d8a)) (q (w 0xafc1ce839b0002 0x2b5406a8719085e 0x31e43380df0142 0x38e2b98ac71575) (w 0x27920acc49b0f6a 0x128c32141c58112 0xf7c19582b31baa 0x9846db8d09085e))) (q (q (w 0x79406a8009000a 0x5620f0c0df01b2 0x13d40e287cf0c6e 0x227425780d901aa) (w 0x78441c8001096a 0x28458e80c682b3 0x28606c80d502b2 0x2c72063c1ff116d)) (q (w 0x178c468415981aa 0x28400080c908e2 0x28cc4c986ca838b 0xd7c2c883651576) (w 0x14fc41c815906c6 0xcac0e2809b0ade 0x219c39185731cce 0x36406a8009000a))))) (q (q (q (q (w 0x28400080c901be 0x1c8a04dc76903ca 0xf4c2b741598002 0x13d40ac8e671576) (w 0x12bc00080a10136 0x60f280d50012 0x4508409b86a2 0x43ac40a181aa)) (q (w 0xeec433415981aa 0xe0c14182db05c2 0x267435f845303ae 0x8e41aa86a9033a) (w 0x27cc04c80f7038e 0x454180091312 0x2144183815901aa 0x31cc36b415983ca))) (q (q (w 0x9cc32d86ec838b 0x219c1e0894b0d6e 0x2843d681df18e6 0x8dc18381590f9e) (w 0x79406a80011506 0x26c41c40a190a2 0x28440ef409b8142 0x406a81d71eaa)) (q (w 0x1b1413984ec8143 0x79411b83b91296 0x35404d8a830e8a 0x28643380a10002) (w 0x2820acc11b082d 0x1d141cb839d1d06 0x26c06a80011506 0x10e415040a1864a)))) (q (q (q (w 0x2a0c050809b0012 0x186a000c0d50002 0x10e4000888b01aa 0x38bc50e86bc8137) (w 0x222c1e788668143 0x267c1e041e18f9e 0x118c1c941e9940e 0x43c4a181eb0386)) (q (w 0x1f3c4458bdb10ce 0x70e00088b7113a 0x28211fc9c50029 0x7840e188390232) (w 0x7120e1c4390002 0xd5c3c688391422 0x14dc562835902b2 0x240e184b51c5e))) (q (q (w 0x56604d800101aa 0x3dc42c82d11139 0x70e0008e2f02b2 0xaac1f9890702dd) (w 0x237c75684f30772 0x3543fd81d7156e 0x444585e11112 0x67435f873702b2)) (q (w 0x79409f81c31ad2 0x26c428883906d6 0x7143b781ce838b 0x67435f86a30f5a) (w 0x4fc1b581c31ad2 0x26c42881e501aa 0x1d3a0e1c83902b2 0x141c2a341c58bba)))))))) (q (q (q (q (q (q (w 0x29f42b2856302ca 0x1b1408889330e16 0x3a0c3a781c50d7e 0x1d5c44e88b70906) (w 0x329416881d70f5a 0x1e3408b8c770ae2 0x1fec05e88390386 0x26c42880d5118a)) (q (w 0x28740648e2f03ca 0x76443381590002 0x4a418880a081ab 0x26e0ac80010136) (w 0x5a42fd40d581aa 0xe0410087ad116e 0x7dc43e88de8253 0x22dc3d688670db6))) (q (q (w 0x316c601416581aa 0x1c8c2f188d10ad6 0x70e0648009000a 0x45c0b2ca3502c9) (w 0x3cc475041e5913a 0x15ac3ae885105aa 0x17844688889188e 0x75410087ad116e)) (q (w 0x144f9888b039e 0x45c06a88ab0012 0xe7435a42618dee 0x70c08b851d1916) (w 0x70e36388670112 0x321c0e681d70665 0x219c13084c10386 0x1c3c3638705022e)))) (q (q (q (w 0x70c5ed84588387 0x22ac0f287051376 0x1120f2c89d01aa 0x80445b86db17b6) (w 0x45c3fd89dd1916 0x354455889d08ba 0x4a40e7426183b2 0x177c2f1826110a2)) (q (w 0x45c06a88ab0942 0x592094c0c9113a 0x59644e81170386 0x98610280890399) (w 0x4a6260812902c9 0x106c32985050d71 0x3c6c292816708ca 0x70c4dd86f70942))) (q (q (w 0x120c36d85630e0a 0x75c10087ad116e 0x27cc57d888b039e 0x22740f281110252) (w 0x22ac46287fb017a 0x76441c811701aa 0x38bc145827c8253 0x22dc24186db1112)) (q (w 0x73c51b893f03ae 0x27cc0a58afb10a2 0x4a441c811701aa 0x23c20b3c4c102cb) (w 0x1b6a0e1c1171bee 0x1b143858561146e 0x22dc74181ff1466 0x9843b481c30a06))))) (q (q (q (q (w 0x4a40b280c902ce 0x4a608b886701aa 0x5445b98e390ead 0x1b6c3d688670a06) (w 0x37dc00a415181aa 0x54645b800502a2 0x2dcc1ce8db70ead 0x219c004800517b6)) (q (w 0x35445b86db0f5a 0x219c4f98a8902a2 0x16943528205022e 0xc0c71041518252) (w 0x8fc387875702d2 0x27c2b182d701fa 0x1eb436d81510906 0x75c10281d5116e))) (q (q (w 0x1409486a50b4a 0x45c06a88ab0012 0x15843858940813f 0x214436d81f71cd6) (w 0x237c3ab88670f5a 0x3740af8117116e 0x5dc06a80051cda 0x35413f4129813e)) (q (w 0x2d9a0a8c09f02ee 0x21444558503007a 0x227441c87ad01aa 0x2641f7403d90ce) (w 0x219c3ab803d11e2 0x14736885102be 0x163c22e88b702a2 0x227404f898702ee)))) (q (q (q (w 0x1d5c21d403d8252 0x20e40028e6d10ce 0x22dc0bb858f007a 0xf604f812902a2) (w 0x596717819f1111 0x1c2c750845f0ac5 0x59e53e86b70dfa 0x219c3ab8ec302ca)) (q (w 0x54445b803d1116 0x21443d681291072 0x27c0af8e6d02ee 0xf606a88ab000a) (w 0x9f204fc24f18fd 0x384456c41298256 0x216445b8151913a 0xf541f281d7113a))) (q (q (w 0x244448b631eaa 0x59604f803d01aa 0x5441ea8e9511bd 0x21642b588390f1a) (w 0x22dc7a28deb113a 0x27c01e81650252 0x1abc33088de82a3 0x227411c8f530dea)) (q (w 0xa9c2308129191e 0x1e34002888b1112 0x54404f8839007a 0x1d5471b866082cb) (w 0x1b6c1e3817711be 0x26ec35787050ac2 0x22747088f530dea 0x1d1c0eb83d507ca)))))) (q (q (q (q (w 0x140b28f550132 0xf43c680d50012 0x54423e809f1072 0xdac52e4151916e) (w 0x5a442888670eae 0x205c1e2828310a2 0x38bc04c878d1072 0x5963d681d71296)) (q (w 0x22aa0cfc0050029 0x14fc670416582ca 0x185446f82d31356 0x99c2de88070c22) (w 0x35c095836b1c22 0x27cc43380d9019a 0xa340b281770406 0x22dc0cf8839102e))) (q (q (w 0x252c7aa809903ae 0x35400281511c5e 0x3d4a066c03d0f1a 0xdac1ea81f90d06) (w 0x54606488391806 0x1da40a8831f08dd 0x1e34002820310ce 0x32450e8b9719ea)) (q (w 0x22dc01e8129113a 0x54606688f10e46 0x219c1b286a310a1 0x1e3406a89f70582) (w 0x19246014165807a 0x1b1c4dd81651072 0x1b6c2b0870f0e0a 0x140eb81510f5a)))) (q (q (w 0x384444e8b970f1a 0x1c8c45b803d0252 0x54606a80cd11e2 0x59636d81f10ac1) (w 0x185425880ed09c1 0x3141b78aa10786 0x14fc56188df0a36 0x59439b80090ac2)) (q (w 0xf547a989bb0e0a 0x1e3444e80051806 0x384462086a51072 0x35401e88b70252) (w 0x18b 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,120410415980656),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413281),(9,14161666199),(10,126456119214177),(11,71031107228854606017339456),(12,1753174),(13,846849518089030855946956030024),(15,963884132261617799),(18,1058466318552809536),(20,8006855315719552426126),(24,8154411253364453253266),(26,113811735502881),(30,87421443268720),(33,788217906391629969),(34,1282437145588709876344517400990511179273355296),(36,708172734943746126729409986591),(37,4462669911486872350414054800654482),(39,14228750536),(47,134704066871402),(51,119311240405195),(58,10551947481160811274251),(77,120408805367920),(78,127005874454574),(79,8523220017003560591474),(80,113261980041366),(81,119311441690777),(82,5679292590952196048860084468629521),(83,14564114486),(84,6899870500373311791134),(85,63173310847859545213141137),(86,14832853192),(95,117269494288329120636485649),(96,64987511369154562693996691),(97,767611684168065468537604784168),(98,319903810948397575297120719153733405900832),(99,61577013501969),(100,1425454),(101,932347938948333688),(102,788217355830182000),(106,14698045552),(112,7932942221043364347959),(113,39050514738930727418244461215384600607),(114,4766911016672049768654339180806282),(116,64987621918987124745617555),(122,534854175943384603354314457224),(124,15089589791725851959306),(126,100617058910266),(130,117570471175457090184601610),(137,12215115830),(138,990912327095312498),(148,8671010164365583343730),(156,788217356501590155),(157,14832836817),(160,56220806536713242571046944),(163,544749839051600474697813344396),(165,118210050777247),(166,537328847096122236276697055372),(168,725166961046995056),(172,120407127646320),(177,8117481710027910766625),(178,106393515609148617009143896),(179,156546007539287597799713708712786114355226),(183,511804786755282129721090455014657052999714),(185,122407096840672632358789126),(203,837756402579759239),(204,68312352300297199169912946),(205,837753097937174585),(206,3383607),(208,4462669911486872350414054800588938),(209,121510733349021),(210,1277980),(211,581901642010853752857947226247),(212,71284273369141572135528050510868455446),(214,126454306562076),(215,810745251450986635),(218,7637758287067730985106),(219,1058472920454586482),(226,284745856257174233466464870422),(227,8633913992245169733770),(228,968387729405624455),(229,121506236358689),(236,67),(237,86871888756769),(238,711654510548230177),(239,86871888494625),(240,963883580559392880),(241,69823362131476081516896302),(243,29319845736435871566266394),(244,29318849468124207614500886),(248,702645112270495777),(250,10470162465),(252,11806208971939372015633),(261,968386083359547545),(263,7932820615057198161984),(264,262473513392659557448776220682),(265,282280554095039643588122443794),(266,194620672491619),(267,91819019944070),(268,94018043199622),(269,98416089710726),(270,124804368777350),(271,581886831267435274867204833414),(272,1040445877024596103),(273,14905419600110310195234),(274,92918531571846),(275,95117554827398),(276,99515601338502),(277,711647913478316047),(279,8338914727845095194738),(281,8043748803868984664179),(282,711649014735487009),(283,15705333875),(286,968387731083485319),(287,6752310067928702697569),(288,842266599142613106),(291,7859263322892843270280),(298,14832697501),(299,69520872336584250657857686),(300,1035927981128999046),(301,1040449725315334286),(302,986403230916870298),(303,10847144909444330348550),(305,995414828620832910),(306,986402131404865678),(307,8486466158039661658246),(308,579425760714617726263345889344),(309,125732122414916735919767560),(310,127006882013353),(313,1040455773166624883),(317,6863013050369096867955),(318,1058472920454709362),(320,788217356300263559),(322,120410080518283),(323,19109802617489906538005272892369387551),(327,842273746907775115),(329,10604134430),(334,1040445322906222615),(335,98968060395688),(337,837732760126152755),(338,71032915230467808044638361),(339,15235399794),(340,1058460275534078091),(342,71031291804385585078034547),(343,29319808829438023770046493),(344,98967926169768),(346,8634008573885799587975),(347,1058470170803470504),(350,240186967199498103152007438358),(354,86742825904327641916506138),(355,3288653839),(360,8523382168580378509459),(363,102816619552880),(369,117269494144196338226946082),(370,932356186829086859),(371,19647258389713345988214801),(372,747675611052908593),(373,986406528108871734),(381,101716705263788),(382,1884207),(383,62568626284338785615609887),(386,1040455770481934478),(388,1670883296013762582),(389,262466865186225991416331452422),(390,120410617757896),(391,100065222270992),(393,100617462112370),(395,102816485367922),(396,99517816004722),(398,102816619585650),(399,100617327632498),(400,788217355763310625),(401,837769598330101906),(403,819754100241612915),(404,120410617741466),(405,1058466873409659027),(407,11806461178467179749408),(408,10470228001),(413,103916131229862),(414,8597155625830064529556),(415,299616249518986732075724759071),(417,7969808679346279465096),(419,4462655047742924050855373231497355),(420,102816619053134),(427,968374535333167216),(429,15705358510),(430,977399330801049742),(440,11806208973589042167833),(445,981870487116668955),(453,102266795671609),(454,6936818041062712983666),(466,1040432681274695703),(467,1058472920589443186),(479,1040432130980995095),(480,11584848044704326213661),(482,71032878246906568029356166),(483,842269348122902642),(484,8671005642625087955083),(487,7895891072269001695263),(489,8523382166934332694682),(492,118211795427475),(495,581898014606079509675604263046),(496,102815948423322),(499,788217356501565579),(502,579410947757369242907366965270),(504,810744701695393960),(512,842273747646120104),(513,1053937980115337350),(514,786511),(515,7637663695530825400353),(519,1058456972905496710),(520,1049459124130234482),(521,455612715245090992391564951686),(522,1908873),(526,123615100291544634567647238),(528,12175328513094859710474),(532,1058448728514576526),(534,1058472920119418994),(544,1058442131310518414),(545,26599578134303431016497166),(546,1058459725174530187),(547,120960977551507),(548,1058459723630952587),(549,65893357062023359596052636),(550,6863017558367844589683),(551,708172733763010338040922243103),(552,16926990841650492131721238),(556,12618090910408166268950),(557,321263112565330333312722423503567937839244),(563,29319845736435318991872026),(564,240186967199484584104573526038),(566,98967590625448),(570,986399382491603098),(575,12987052816778052313120),(576,284755831075917288663650066470),(577,13825605713),(578,786479),(579,8523413693231168536719),(580,828762948495392865),(581,7637776301465502171283),(591,1425487),(594,12470512451469814947858),(595,8744815155061682692210),(596,118211795902578),(598,120410819158130),(600,117112149532786),(601,120410953375858),(603,118211661160562),(604,120410684416114),(606,8080637785666051260531),(607,981901281160478835),(608,1687726),(610,8670956116774760267930),(611,113652751966364216383176756),(612,6936818041063652671602),(613,932345739992227975),(614,19109802617489906722472713629464903711),(615,4482848325663525781442146834940040),(618,810744151738220686),(620,1058466322848080019),(622,12281847872),(623,4685783854137226491796772124737650),(626,856683826994317094600625569815),(628,8043744285425212391538),(631,842272098110136459),(634,116562259992721),(637,1058470171944542347),(642,123314123386405015691821122),(645,1040453024387555530),(646,8670784962394586398859),(649,788217906391654539),(652,1058470171474780360),(655,968390482211307670),(656,299610809352780439751368302624),(659,5756041752418271895585),(663,86868935581729),(664,460560846853634004508767567904),(665,98967590600871),(669,6899915544067912818842),(676,95668115750942),(677,1058472918575865970),(679,1067469673812541582),(680,69823362217041175029825670),(687,56826191963904516446953612),(692,1058442130840871051),(693,129208120270962),(694,15705358563),(695,15436898419),(697,1058466322848104590),(698,277330306866150144393750085666),(699,87421711687819),(701,1058472920589369458),(702,36574175444400187866800160),(703,69823399115038421580767366),(704,842273745968218226),(710,8523364149783822516369),(713,127008761389254),(714,453139555803097756709925568650),(719,1040449724912812182),(720,842273197487636595),(721,1058448728715903022),(723,56523739143566725542404230),(724,932347937874485393),(725,6899906540717217112215),(726,114363102060679),(727,8670987648569691291822),(728,15638003880),(730,1040427732599824519),(731,8486434621845811880075),(732,1058462474557333643),(733,130305752514731),(736,1058466323519627468),(739,720663362091032723),(740,9664077871),(743,8523364149784896331926),(744,9003065071243036688555),(755,14610325767817192390702),(756,6369258515677478065345607642865714),(757,71031328720404924974973062),(758,83569393803297),(761,1058466322915647623),(762,581894387828566615445524963443),(763,93696068076206599713513494),(764,15705358400),(766,503637843795665278203456558679590902759458),(767,287236849089221411387440816150),(769,134705409843314),(770,134705409581170),(771,134704335839346),(772,48362825755862776908226697),(773,134155586912370),(774,134155586650226),(775,134154512908402),(777,124258908258418),(779,129206509478058),(782,10884029392041627942946),(783,16443416690),(784,579425761895389517357620773002),(786,134704402956403),(787,113647624244424871515144248),(788,859166961513258265664530341919),(789,1040455773300908239),(790,118211594076256),(793,842270998598623371),(794,64987289796530653948436616),(795,10604118049),(800,4766938251050350465139613189152906),(803,14351864145614343323654),(805,14315123789751604543522),(806,7933032297433958400139),(807,14942159955973048975366),(808,843872),(809,15089733908562725388294),(810,15089887040847405711394),(811,3449143),(812,8338910223695174844530),(813,3514655),(814,3547451),(815,1884224),(816,11437526309087280939033),(817,1884267),(818,571992983282041853086264336499),(819,69521167565563020402647137),(820,968374535870193809),(821,69823804974932690222702726),(822,15436333086),(823,18136064199188913963876374),(824,29319808829428677921341469),(825,3547417),(826,1058459725644292241),(827,10200817688),(828,127008090284239),(829,27505276271257128777539606),(830,34155733486830477442940945),(834,3547423),(835,289712427268423716297037643828),(836,14647165183078376472610),(837,8523382168583600005267),(838,114363102224523),(839,3187043),(840,29319808829436374502596625),(841,3186983),(843,11437733493362508881970),(844,3187015),(845,213862125977699),(846,8671010155020405497970),(847,11843327642267988451354),(848,968374535870169230),(849,11806208973589243469849),(850,824246703410593939),(851,2892087),(853,7933045805483591647346),(855,3547447),(856,15436562490),(857,2810171),(860,12618090910408166268998),(861,1058449279075868826),(865,995409330659524750),(867,3547457),(868,14647165200672710262850),(869,1585381975316463648),(870,127008761110703),(871,896312544523829383),(872,14942313105852063088706),(873,711649014735487006),(874,15052993570294320398402),(877,981870488190722141),(878,71032915284523648158122098),(880,1040442576275325042),(882,3383631),(883,103370795438902506085302294),(888,284755528881373903497283764246),(889,3514711),(891,3383643),(892,15705358432),(893,8670956118424497504398),(894,3514715),(895,1058466323385409650),(896,124807925784691),(897,80273610948720),(900,102816485294234),(901,3514721),(902,968387731083411591),(904,80273610948728),(905,1053922586415644778),(909,1058460275534192779),(910,981870488727281691),(911,3579064710499651502097),(912,3579060201952221806617),(913,1917102),(914,3383667),(915,3416435),(919,963870386419859479),(922,8671010166567827824754),(924,10551947470165694996494),(925,581891969423525057927769604234),(928,986402128183541899),(929,1058472919313989746),(931,936862535235526815),(932,1035923581605855366),(933,8671005660219421614219),(934,86871620321313),(936,824246703410585742),(939,102265051283517),(949,1058448728514551943),(952,711652308370792478),(953,770202957992124550),(954,117269494288334069109948482),(956,8043708259925788049435),(961,846816878936697266070224044054),(963,119852807954519),(965,128653061865505),(970,11806461178465904492561),(971,38386042735230309766337391595998986354),(973,27808651527870649867649046),(976,54408192818277211983061025),(980,69823399137573463825432678),(987,6863013050369298194547),(996,579425459663898571157869510815),(998,128653464518689),(1000,66498631664601462463430801),(1002,932333094467453073),(1003,15638143153),(1005,819735405792378934),(1008,80273610948672),(1011,927821796849270862),(1012,129206173704365),(1014,981864992377716826),(1016,80273610948704),(1019,15436021873),(1020,65288783368158364753363089),(1022,29319808829440772280672285),(1023,10552217703737335218207),(1025,124259109585010),(1027,111611974123661),(1028,12987156412214738083872),(1031,1040432681274704047),(1033,116009685147786),(1034,68613440138143526198296711),(1035,8486322025257252274310),(1036,27506309415048039130251290),(1037,13825916982),(1038,972895730905047175),(1039,12618117929805699014681),(1045,116010826260627),(1053,8523229028602338467990),(1057,100617193595030),(1058,117660227149882),(1068,819738702582046743),(1072,66497856869814173953056908),(1076,8634058125027579355278),(1086,12987052816778924843040),(1087,13023919280029776404550),(1091,12987052816778589241376),(1092,1917134),(1094,1058448728581857437),(1096,1040455771153162409),(1097,12148154512),(1098,1058472918307479666),(1100,86871888371745),(1101,6863017558368448749683),(1103,100617059360865),(1106,981883686357368922),(1116,8670956121173276352647),(1119,15705260122),(1120,1884280),(1127,15705358542),(1130,1400651923061030938),(1132,710640149700285549333606301718),(1134,8671010148973494280327),(1136,69823841746828046554751146),(1138,127008761045127),(1139,113260301500449),(1142,113813011112078),(1144,1884334),(1146,3383583),(1147,2629919),(1148,7674777888649368551563),(1150,86441553801713007995387935),(1151,1884256),(1152,126454038577241),(1153,12214599737),(1154,8523287577596651708530),(1155,10201464921),(1156,10551947470165694996502),(1158,6420237140058287759494),(1159,15704997946),(1160,1058459725644046478),(1163,19647110820264355939172366),(1164,71032730812578761746538634),(1165,981870487184056384),(1167,3449209),(1168,36574175444400737622622240),(1169,56826413324833400894414988),(1170,837722313356206107),(1171,119311240405144),(1172,842271545871089778),(1173,1058466322915647630),(1174,4422015950924079323985045283856416),(1175,65289705903524282327285908),(1177,3383611),(1178,121510733004833),(1179,29319698112917294823981078),(1182,36574286124865180886564896),(1183,85769423659067),(1186,26296202859679909463449626),(1188,10604380193),(1189,1917158),(1191,571996609764109550677930729494),(1192,33853022344527157685223464),(1193,819740898450939932),(1194,15436824666),(1195,871575682010008341325995057232),(1196,1058466873409683663),(1197,127007485976711),(1198,1040455773166624918),(1199,1058448728514674830),(1201,990912328974811250),(1203,986406529451376754),(1205,842273746773524594),(1207,846779546565165170),(1208,571996912696964135681015406706),(1209,11437526296992653131814),(1212,4381461043096104420541146531512456),(1213,2629947),(1215,1044962122311065775),(1216,19647258394216945615552526),(1217,102816283861146),(1218,968361891486441614),(1219,1040449725315375251),(1220,932341340871843994),(1222,1040428282691272873),(1223,103366643761299),(1224,66496823744058005826723980),(1227,1292586425543950368),(1228,945869733147590762),(1229,65893393987035604224016527),(1230,3416379),(1233,1040449725382910154),(1238,11843354666614263267366),(1241,16926990787607296603275286),(1242,3449175),(1244,26599578080260235488083990),(1245,3383639),(1248,7896026205551691227270),(1249,932341891634348167),(1250,1040432131183337622),(1252,117659958714422),(1253,64985666478548567410745440),(1254,932333094467510411),(1255,932341891634380959),(1256,14315123807345938333762),(1257,13825720350),(1258,13825351744),(1259,1687616),(1263,986403777719517217),(1264,120409074057373),(1265,14564303000),(1267,15435563055),(1269,8670811988390866919538),(1270,788217356300238987),(1272,1062978718233223343),(1273,932341340804694166),(1276,986406526632845459),(1277,3416411),(1284,15704768542),(1285,1062978720179503218),(1286,1040432130981970062),(1288,120410617389210),(1289,8486340029205837258813),(1290,113809051148334),(1291,19647110820264355939139598),(1293,116560246309013),(1294,1687599),(1295,932347939015483531),(1296,100616656593031),(1298,1035914782559707169),(1299,716158662482206859),(1300,977394931881607310),(1301,7932888169051608719494),(1302,15704899680),(1303,14295900304),(1307,968361341596418201),(1308,2842935),(1310,968387732895285383),(1312,65289669010057027776749704),(1314,96768164479022),(1315,113812742193233),(1316,102816753819802),(1317,4685689757393953241241532473016346),(1318,720663361889640587),(1319,126456119214192),(1320,87421510336535),(1321,3732409073244376042967323861188744),(1322,986375739971518560),(1325,19647258443765338347929626),(1327,15704965174),(1328,8523377665534265466995),(1329,129207784136843),(1330,1058466322848465038),(1331,129207784038539),(1333,96216797241383),(1334,12214255649),(1335,34758831188952601950732314),(1336,819742001720664094),(1341,96218677321870),(1342,11585073225236054728730),(1345,1058466323049865370),(1346,113647550416927178166837304),(1347,1040455769877454919),(1348,95667175825457),(1350,968361891486376071),(1351,932336942758183047),(1352,8523233532200489115763),(1353,1040449725315760270),(1356,936862535503962271),(1357,945830146903646297),(1359,12416557208),(1360,13872496542762007986201),(1361,1058460275534569670),(1362,932356186829086879),(1363,134150553231474),(1364,571996610354788219239751999603),(1366,8117553798412569755763),(1367,842273747041992818),(1368,12987016787981636993041),(1372,9003029041347177382002),(1373,1058466322915647686),(1374,118211594494102),(1376,3579078226246335963158),(1377,102815075917981),(1380,15704752156),(1381,972895729294139506),(1382,27808651491856696322809878),(1388,29319698144468883111936022),(1390,26599578080272879938953242),(1391,29319698112917294823981070),(1392,15436529718),(1395,981886983818403975),(1397,1040449725517127830),(1398,986399381619105906),(1399,114363102093451),(1400,29319845736440270149648410),(1402,129207784661197),(1403,129207784562893),(1404,1917048),(1405,788217356233130129),(1406,12214255663),(1409,62871780292669494613074056),(1411,932341341543014539),(1413,990912325082046578),(1416,7896138809287613046923),(1417,986403780672577675),(1418,100065759207481),(1420,981902925864427635),(1421,720663362091008139),(1424,118761685926023),(1425,113813010128967),(1426,1932094823784398922),(1428,98416425255046),(1429,579421832554398342737652990090),(1430,569508639874179046496250413171),(1431,11437373169657520209951),(1432,124255217016946),(1433,64986515114354248252702858),(1434,121510666289266),(1435,36573843362462369485094944),(1436,6863013045421294633075),(1440,10551929453568162258970),(1442,8043618172539877081231),(1443,542278793642921171429886263318),(1444,6899902034917157068915),(1446,11806208971389213605905),(1447,6899798441129268748321),(1449,1058472919582457970),(1450,833266547921461360),(1451,1040455772629491847),(1454,8338874179505261527154),(1455,121510196109427),(1456,19647258430245742634549270),(1457,70730204160225930347012234),(1458,12986944724889504055321),(1459,972895727683526770),(1460,8633913992245169840270),(1462,123616834470152191827386402),(1463,932345738918355079),(1464,842273747377578119),(1467,972895731106177177),(1469,1666456664415027250),(1470,11806461196059701379097),(1472,65288156192370657376477319),(1473,842274297670320242),(1474,124256962101362),(1476,1098979476430282866),(1480,124257364779122),(1481,222108463186019),(1483,15235137650),(1485,1058466873409265803),(1487,127008761258150),(1489,824246153520504977),(1490,6899793937529641377825),(1491,1040450275608019079),(1493,12654984380961251581974),(1494,6899902032168378056819),(1495,29319845686869884500394006),(1496,6936818044912748806259),(1497,1058472919582482546),(1499,1099007517198532722),(1500,63475173277808086433841299),(1502,118211795632242),(1503,7785363769252576936051),(1506,1040450275608092807),(1507,972895730904850567),(1509,8560329705972183711912),(1510,581898014790542441863391010931),(1512,8523413677836462268531),(1513,932325396946477102),(1515,8080637788417044865139),(1516,68312278770055771986509938),(1517,14362214489),(1518,842273746773524627),(1519,36573585072016539659739153),(1520,960671696029296940649682370594),(1521,15704399936),(1522,1040432681274695830),(1523,846779546565034098),(1525,932332544577454225),(1526,788210208669253766),(1528,103916399558752),(1530,262473514573395310948597170186),(1531,112443752355270242096283730),(1532,7933036814229268979851),(1533,1103511116020621519),(1534,932353985255563403),(1535,10551929453568162258958),(1537,8523413684433464967302),(1539,6863013051470286495859),(1541,1058470171206344843),(1544,69823399115029624413929619),(1546,981886980864598043),(1547,1058473471284396146),(1548,684626315714240545),(1549,968370137890807943),(1552,65288783368158364753354897),(1554,1040445326933483655),(1556,1040455772629557383),(1557,842273745229897842),(1558,8523364149785433104498),(1560,896319142465953906),(1561,1040445877024710791),(1562,121510732496924),(1563,968376734960574611),(1565,968361341193633816),(1566,1040455773166624934),(1568,1058472916428152946),(1569,69823804979453883109982342),(1571,71031291772857637833588850),(1572,932341341542989959),(1573,11437499272096421175334),(1576,1044962121573064870),(1579,8523220017003292156018),(1582,120410080518298),(1583,66194592298163197122363531),(1585,950359589014364275),(1586,963870386017198219),(1587,284755528844462396549617623062),(1588,6789226074074862731402),(1589,8117283551094550700171),(1590,1035947225669755014),(1592,87421443252359),(1593,837756402579406875),(1594,788217906391621767),(1597,792729753094414482),(1598,846779546095444138),(1600,927827290380279867),(1605,932332544107634721),(1606,8523328107792261324935),(1611,101716571013289),(1613,118210990121095),(1616,129207784399021),(1617,129207784300717),(1618,986375740105891990),(1619,842269349196808334),(1621,716157561896435770),(1624,968361891486474387),(1633,102815948316811),(1635,1058470170803527855),(1638,792729753027223687),(1639,1022573837773095336522956595222),(1640,96768768532615),(1642,1058466873409249419),(1643,65289410557456870878118033),(1644,15638143144),(1645,15638143161),(1649,10603585566),(1650,11678236702),(1651,83571004612695),(1653,10201276503),(1654,14362542169),(1656,96768768655499),(1658,1425515),(1659,1058472916629209118),(1660,34760233285634986286137366),(1661,1687659),(1663,4746653365566915461945481910894726),(1666,10551929459065653248025),(1667,113260167282721),(1668,103916131229846),(1669,824246703410618515),(1673,4219253764885110406635521900691482),(1674,702614872478982169),(1675,96768768565387),(1679,824246703410593945),(1686,986402128519151755),(1687,8671005660219421343883),(1690,8043492070650799120522),(1691,7600770212331275804806),(1692,124806650757288),(1696,65893947393870761792094364),(1699,126459005190283),(1702,1425521),(1706,101167351849095),(1708,842269349196734606),(1710,824254950418817166),(1711,6899906528621179781254),(1712,1040432681274720431),(1714,8080516174183870578843),(1716,11437499272096421175318),(1717,8375664084311025746090),(1718,102816485359770),(1719,846779546028318867),(1721,124807254859944),(1723,15705358383),(1724,1687672),(1725,96768767647783),(1726,963870386016215063),(1738,968367938397724810),(1739,876640),(1740,1917024),(1741,1035914783297904673),(1743,524335),(1744,12618469225971206258775),(1745,819734301381173264),(1746,1040432681274515591),(1747,6863017558368784269427),(1748,1062978719373934731),(1749,828762946549137542),(1752,206716307021912),(1754,981871590655615111),(1758,66498483964537087903039633),(1759,8117382631936224346265),(1760,8080601732130087682126),(1761,842259452384034912),(1763,7637740263871517638790),(1765,113643491624268673533354039),(1766,5903674260600472608903),(1768,113261912113209),(1771,1687648),(1772,111829881506892948957519927),(1774,534845109737661303627906728072),(1775,5829828728713110102049),(1777,71032472517629884062892174),(1780,61579160985625),(1781,83570400698401),(1782,284752808613717738307371589654),(1784,284753715345052498618726211606),(1785,927825092632322126),(1787,1040450275608486038),(1790,1022435325195247754),(1793,1058470170803527819),(1796,86446239585456102966550550),(1797,119311039037584),(1798,8670987639219748421766),(1799,65289853522526062416937096),(1800,963853890657984601),(1801,891791900586811473),(1802,986376289995858059),(1803,824246703410520199),(1805,932332544376094859),(1812,11584825526705987993615),(1813,842273747645841542),(1814,1040455771018879144),(1815,1884366),(1816,15436726368),(1821,927828394523099279),(1822,12987016787981636984849),(1827,1058442681200550027),(1828,824246152782233734),(1829,86871619936289),(1831,8117414156033902870561),(1832,10604183585),(1833,126453636219014),(1834,932333094467477639),(1837,100066161795102),(1839,932332544376094865),(1840,1040455768535548038),(1841,10201727009),(1842,64986551913254707258335368),(1844,8523332624586430890122),(1845,945838393240854617),(1846,842260551895662704),(1848,116561924391024),(1850,1058470171138973835),(1853,8670987616130876784779),(1855,968387730009702535),(1856,12215058489),(1857,12214730809),(1858,118761685377159),(1861,981871586695659553),(1862,113259361976353),(1863,1053921484755968033),(1865,968376734893449369),(1868,119857371365409),(1871,983119),(1873,10604478497),(1876,1589803657770450970),(1877,14631419994),(1880,1022419930287661190),(1881,1044962121572802695),(1883,842269349062525062),(1884,96720965439677298989531168),(1887,71032767692543465094471831),(1888,13825949754),(1889,85769423691809),(1895,1292580927314640918),(1897,450657930411919904025178538010),(1898,581900130816564151434351984796),(1900,8523368657784717566090),(1905,10551803340134145040398),(1907,963857191877664907),(1911,1058466323519627465),(1912,581901641567992283501677453446),(1916,8080619748727553458320),(1917,8634058125027579117706),(1919,1058466322848489614),(1922,1916992),(1923,1040455772025577647),(1926,968361341193633856),(1927,215419400557778545337688121373),(1928,12765664862997775466522),(1929,995415378242396298),(1930,819738700904136727),(1932,27506087995559712257204238),(1940,96722736381154319414001696),(1941,842259452384034928),(1942,1040445325121503367),(1943,121510397894811),(1945,1058448728514699406),(1951,26297162157928485549760526),(1952,10604445729),(1954,117657945636953),(1956,1062978719843836079),(1961,12618009843414642122777),(1962,932341340871843987),(1964,8670902060383414247575),(1966,7637740264971633303691),(1967,1540347076943732806),(1969,8670902055984361103424),(1972,111834013960417611940257874)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2533055 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3140fd8beb0ed1 0x3d4c4dd870502ca 0x1a9441c8c0307aa 0x22dc44e8e1102a2) (w 0x2e5c50e8c410252 0x33406488f10e46 0xf43c680d5000a 0x3361018042818b)) (q (w 0x21643928f691551 0x2d94633870501ee 0x38bc06480cd0906 0x2274250878d143a) (w 0x19cc05283bc81db 0x219c37a836b0d8e 0x3dc41c845918ce 0x35445589f30916))) (q (q (w 0x2960bb803d0f1a 0x1c9c1de837717ed 0x6c37a86ef0d8e 0x1a3c34c8731042a) (w 0x76424680bf0da2 0x6c5ef88de8037 0x150c2a088670b92 0x32467a85e3008a)) (q (w 0x23143fd8769014a 0x227470884a10f1a 0x5dc6f580ed08ba 0x354455803d018a) (w 0x37ac0768beb03b2 0x35445580c5007a 0x28200dc8b702ee 0x3dc0c4831b1cbe)))) (q (q (q (w 0x7c43788531125a 0xf445b8f450db6 0x22ac062889d0942 0x1a92052c01b01aa) (w 0x14c44968189041a 0x227425088b71e8a 0x1da40f680d51156 0x2943d6803d0f1a)) (q (w 0x252a00dc0c50036 0x29623b825b084a 0xdfc4038d0910c1 0x14fc23e89a3153e) (w 0x1b1438585610aca 0xd94106824903f2 0x20ac28186a506c6 0x2bac6fb898701be))) (q (q (w 0x2643b480c911e2 0x219c01e878d0112 0x6c0958c8b116e 0x2fc12d8014817f) (w 0x6c0958005116e 0x148c1088388817f 0x3da417882ed083e 0x1c941b883bd08d6)) (q (w 0x1c14363865d0dca 0x22dc24185650e1e 0x3f44458867118a 0xf544bf87690192) (w 0x1a404381d70a06 0x13f4280836519b6 0x37c5f286a10d4a 0x284064830301b6))))) (q (q (q (q (w 0x2fc50e8e2f19f6 0xf43c680d51156 0x28600d812b018a 0x57c05fc75702cd) (w 0x73c3d686db03e2 0xf406a88ab1962 0x2144445812b018a 0x20e400d800901c2)) (q (w 0x22dc50e80c90142 0x1b6c0b480be81db 0x2fe42888ab0f5a 0x2d3406182ed0c39) (w 0x1c3c36386af077a 0x241c49e85650c32 0x1da4241836b11be 0x75c05f8a2b10ce))) (q (q (w 0x214418388b701da 0x28742f080c901c2 0x1fec00480051116 0xf43c680d5118a) (w 0x28441c801b018a 0x80c4f98a88817f 0x1a8c1de87ad02ee 0x75c05f801b0256)) (q (w 0x1e34050883906d6 0x126c5bd40e1807a 0x3b64788aeb1886 0x57c0bb875714f9) (w 0x24cc39280ed13e6 0x1443380e10d7e 0xe0405f801b0256 0x28441c80c5060e)))) (q (q (q (w 0x16f449389a2818b 0x310c25580df0736 0x23c43918ed915d6 0x140c4814b03aa) (w 0x6c095803d0012 0x23c201ec0bf0142 0x21440628f551822 0x6c09580bf007a)) (q (w 0xf60eb8cb08037 0x28619788f717fd 0x24002817f1abd 0x2a241158916817f) (w 0x1142062c7cf0192 0x214460a80e1860e 0xd24714885081db 0x293c4e280c900f2))) (q (q (w 0x1afc47a89330382 0x141af83650772 0x1f3c43381eb063e 0x1e608c88b70036) (w 0x3f608c831f06bd 0x18c0d88b971661 0x219c0f580c5040e 0x39c45b801b0f9e)) (q (w 0x2d541b28079073a 0x22dc18f823f01fa 0x66207ec0050232 0x1d5c2c082d7172e) (w 0x2408c807901fa 0x2b0203cc01b01aa 0x22dc44e8f450202 0x130c28f40fd8f1a)))))) (q (q (q (q (q (w 0x10407c86eb094a 0x1a1437b81c10a52 0x2b04578870f0e0a 0x4b4565850302ca) (w 0x1b6c07e84e3096e 0x22ac3fd80bd0f5a 0x1f3c43381eb01aa 0x1e43c688b70036)) (q (w 0x12dc09686aa81f3 0x1a1a07ec079063e 0x2a84390863107ee 0x247c46288df06ee) (w 0x23d438285610d02 0xdc40f5889d1a0a 0x23d435f80bf10a2 0x3f444e8f451a0a))) (q (q (w 0x7ac03c878d01f2 0x1f3c06a88ab10ce 0x1a1a03cc8b70036 0x1c143178561065a) (w 0x1a0447a83f5123e 0x2d0456e8937128a 0x219c74181eb021e 0x2fe46f8839118a)) (q (w 0x22ac07cc89d17b6 0x22dc00d87cf01aa 0xff434340fd80f2 0x18bc3188561065a) (w 0x1a0447a891f0e0a 0x4060df893708a2 0x24a419a838510a1 0xff430786870606)))) (q (q (q (w 0x18bc31885650c2a 0x23d44ce891f0e0a 0x24002867f0d02 0x237c07e84b7118a) (w 0x4b606a88ab116e 0x1ba403a806b0921 0x15043ba86c9020a 0x294445407583b2)) (q (w 0x159423e807508fe 0x3dc45588c50ff6 0x234203ac069087a 0xd3c2c382a70f52) (w 0x1854307860b0606 0x1abc48f862f0c62 0x1a403a870f0e0e 0x28c55e812d0382))) (q (q (w 0x12dc07b84fd0a2a 0x237c08080ff0f1a 0x231406a88ab116e 0x1e441c801b0f9e) (w 0x10f4210407581fa 0x194c05186630dc6 0x10427e8aeb0f1a 0x14a407b80ff0216)) (q (w 0x1bdc44581bf0382 0x1c3c38284670d0a 0x22ac3fd80bd0ac2 0x35445b801b0f9e) (w 0x3a0c03a404183b2 0x3f425b88390082 0x6c297404180f2 0x13f2020c041116e))))) (q (q (q (q (w 0x10428189070236 0x193a020c0fd096e 0x7644e8407583b2 0x2960ec86d480f3) (w 0x11207ec1d90c8d 0x76420e404583b2 0x4160ec81048217 0x1412096c1d902e5)) (q (w 0x7643ba415183b2 0x59e0c685a682cb 0x5ce28083eb1c5d 0x1f3a0ccc1f30f59) (w 0x3b0c6f581eb1d26 0x3220cfc8b710ce 0x25c404887cf05fe 0x2bac25b84a90e06))) (q (q (w 0x1c0a0e1c95d04b6 0x152c44441d98122 0x2d3c5d241e59c5e 0x7c639d842883db) (w 0x78a0b3c00302cd 0x1d2c4a541f38296 0x14453241f991e2 0x1c8c2d784bd0b22)) (q (w 0x7e60fc8431049e 0x63c69680130a79 0x16e439141fb8862 0x1f3c3ab82e70ed2) (w 0x2c44064815f10ce 0x12b40c28ea30bb2 0x32422e834903f6 0x3b8a115c4b31622)))) (q (q (q (w 0x5860b083a3058a 0x6b40b085e31099 0x32475189e70a92 0x6b626e886682c3) (w 0x58211fc43118b9 0x1a402980910dc2 0x8fc3a0845d0692 0x23b2029c1fb0862)) (q (w 0xc3402980510862 0x14e21880530456 0x2cb20b0cc070601 0xc29e81fb8026) (w 0x8ae02984310012 0x210c2858a1f11e1 0x2c4c14785390026 0x14c2188bd7032a))) (q (q (w 0x14e4285822a847f 0x14c2188009097a 0x102c27c422b847e 0x2d7c05683db08f2) (w 0x9840fd853484c3 0x10c400480031526 0x8ac028823f00a6 0x240fc8bbe83f7)) (q (w 0x8fc0fd85350026 0x2b20fcc43100a6 0x8ac02881f911da 0x15bc6a341f98862) (w 0x2441328057141a 0x14e218805303f2 0x2a4c0298057102d 0x7e604880030862))))))) (q (q (q (q (q (q (w 0x7ee1dc82f51b45 0x24421881f904c9 0x35f467589b883f3 0x224c1be8a0914a6) (w 0x23b427a81db0076 0x57c00c847707aa 0x240c7813d030a 0x13ec68b8a7b00a6)) (q (w 0xb9402b82df0b22 0xc04881f904ce 0x3a041f6403b8862 0xc34123872f19d6) (w 0x28bc7ae80af0032 0x11dc1ea88ed0076 0x14c004818f027a 0x164427d82391a2e))) (q (q (w 0x99c172805705be 0x10c4001809103f2 0x43c7678b408077 0x24401d8264815f) (w 0xc203403b8862 0x76e3a0808f0012 0x142c2b784fb1aed 0x32421889670a72)) (q (w 0x110c3e341f98076 0x3d43978ceb168e 0x1a41e98c6d0812 0xc09e801903b6) (w 0x243a0808f00a6 0x14f4269849b03f2 0x10c429c8555015a 0x3d426f88f081eb)))) (q (q (q (w 0x1fc01d85550412 0x12f40298741011e 0x10c429c81f90012 0x2ffc23e899681eb) (w 0x15344b140e381c6 0x170c697856f0a9e 0x14402b843109f6 0xec1ad41db81ea)) (q (w 0x17640ef41db83b6 0x63c0c2803b0192 0x126c186418581ea 0x63c01d8ce483bf) (w 0x77c05741f981ea 0x11ec1ea88ed02be 0x2a4c00c81f9030a 0x76c07a80510862))) (q (q (w 0x14c01d80c915fa 0xec1958e0c8077 0x14e223803b043a 0x15ba057c4b30a6d) (w 0xa6473a8091141a 0xdb42fb862e81eb 0x4d609a81c8830b 0x8040bc8c750e05)) (q (w 0x3ec00c878d146e 0x3f43e780bd0212 0x1d5c1cf864b020a 0x3ee3fd88c510a2) (w 0x774084c69f0775 0x2144433875718e6 0xdac07f80ec83b7 0x3b44a2829c83bb))))) (q (q (q (q (w 0x77e60a8851060e 0x222201fc03f0421 0x6411b894b04e6 0x21441838c15128a) (w 0x846035810483f3 0x8ae2f9842f00a5 0x37a211fc13f1cc5 0x7f468a42618bae)) (q (w 0x16a413485f884cf 0x215c7b18f55139a 0x75c11f826104ce 0x3d8c42b423f83fa) (w 0x4fc11f8f4084c3 0x3242ec8de8827f 0x175c381413f827e 0x984432423f8fce))) (q (q (w 0x17642e985d70192 0x3d546e3426190ce 0x1d6c133c9cd1caa 0x1da42ec85d70192) (w 0x19dc0eb826103fe 0x7fe0fa8949027e 0x15ac6ec84a10611 0x45c57d42698ace)) (q (w 0x3240438bec84ff 0x341a145c7e70bca 0x2d72147cec30bae 0x144c11f42a18ad6) (w 0x32413f828f18ea 0x7fc0eb8261143a 0x31aa11fc13f0cee 0x9fe2dc80f10aae)))) (q (q (q (w 0x3c441b28a391895 0x22ac20c81530af6 0x3c411c8b810032 0x82c532847b02be) (w 0xcc6e684f5005e 0x1c0c11083e9023a 0x1764428801b04fe 0x24442d482670192)) (q (w 0x75c044875114da 0x75c13081f7034a 0x8fc0ff813f0cee 0x1cac2ae8b24823b) (w 0x16742b38dd919f2 0x3dc09280190942 0xbc1838e8b0832 0x9445368a6508f6))) (q (q (w 0x19dc01a83e90066 0x2a43dd8cf7027e 0x7fc29785d90192 0x139435c423f823a) (w 0x376439586f30dfa 0x57c2e2856704d2 0x3a2c02e801914da 0x10cc1ea83e5141a)) (q (w 0x111414c80610076 0x2a43dd823f0da6 0x1764064889919ee 0x2a60ff811d0a5e) (w 0x2e9441f82690b89 0x10cc0878e8b00ba 0x6414c80610076 0xf541f483e51bbe)))))) (q (q (q (q (q (w 0x7ac08e889903fe 0xc1c266801880bb 0x167441f81250ace 0x94446e8743005e) (w 0x29946ef8e8b0066 0x1374536805d088a 0x4fc33b80a903d6 0x1764064845d0b66)) (q (w 0x2f4c08e81ff0a5e 0x4740ff852f0bb2 0x239c2eb852e805f 0x1eea017c11d005e) (w 0x394202ec83f03d6 0x256c6e340a98a12 0xecc3e8413f9eaa 0x620ffc8990f42))) (q (q (w 0x3dc6ca83650bfe 0x11b401b815502ba 0x136c5fd86231d16 0x3c40eb86150c3e) (w 0x29b211fc8991c96 0x188c11f83f11aba 0x2264446805d1c8e 0x8fe04582db0882)) (q (w 0x22c16e82451b35 0x1ae4359838884c3 0x3a2c00c80a9060e 0x8640298a931882) (w 0x11ec1ea802d04b2 0x36fc322815f0b76 0x29b4130846d0766 0x14bc141823f113e)))) (q (q (q (w 0x22c22082db05ba 0x1747238e4b03ae 0xf3424b8899111a 0xed40dd40a987a2) (w 0x34e415b423f80c6 0x98614c8da884b3 0x9a633c89e30b81 0x98213fc12b05a1)) (q (w 0x20e2130cb9b0c76 0x2f94064428f8546 0xdbc07f84508547 0xace41d8be48557) (w 0xade4b98a6b0711 0xcba155c3070555 0x59215fca7d12f6 0x35ec1c44105820a))) (q (q (w 0xb0635686b712e6 0xb1614188d51895 0xb4642d8171107d 0xb4e09280330685) (w 0x183a16ac0f1009d 0x32216bc3450672 0x32c44e542e592b6 0xc2658c81b685cf)) (q (w 0x30dc6558a4d0fe1 0x1d0a188ca8d0702 0x2f2a192c27d09ee 0xa433c432d8ad6) (w 0x1794746402984b6 0x2040eb8c750192 0x115c0594081812a 0x2040e940b98172))))) (q (q (q (q (w 0x398a040c13103ae 0x20604081d7151a 0x239a199c1c70191 0x21419ac0c90bca) (w 0x28c03280b50106 0x25240198ea303ae 0x2902042c0811e82 0x18c027800707c6)) (q (w 0x3a1405a433980ca 0x5540ad80f10672 0x494019808505a6 0x75c7a08ea31292) (w 0x289445940858102 0x17602e88488673 0x3d021a7c0811291 0xd3e040834f0066))) (q (q (w 0xb7416f82750561 0x181c1b1837c8563 0xbec15c86450c4a 0x115405c82b104ea) (w 0x13fc0278031005a 0x13d464d8b211d0a 0xb4c0ad815501e2 0xd3c042800503ae)) (q (w 0x3d0409289491d46 0x166c47840318102 0x1c13a826f199a 0x336c11f81bb0682) (w 0x4ec75181d7029e 0x2144a480a308ae 0x2e60408f410062 0x28840a382a70c19)))) (q (q (q (w 0xed412e8007097e 0x140d586390762 0x3bc4a4845709ea 0x3d0475181d702a6) (w 0xce42ea819e800f 0x180c25985930342 0x3bc00386450c4a 0x75c27880b902a6)) (q (w 0x494751834f0006 0x115c033840b0276 0x21428a80a308aa 0x5cc0408f410062) (w 0xc428a84f5024a 0x21404089491e82 0x12d40c089de800f 0xa1411a40319d46))) (q (q (w 0x19e75180070062 0x2cc040c1af093d 0x3c4473804f0072 0xec02a842b01de) (w 0x8d42aa806102c6 0x3d0400381d70062 0xc603389491d46 0x7f433b8c3b1949)) (q (w 0x27e400387f10fc2 0x317a033c03103ae 0x398a042c1d70242 0x19c04281d71c2a) (w 0x149c3f840678062 0x7d409081cd00f6 0x27e400380670662 0x2952033c03103ae)))))))) (q (q (q (q (q (q (q (w 0x19c0c7817d0a4e 0x1c0eb803113f2 0x2242f28d068063 0x4840fa8afb0192) (w 0x4840eb81d30662 0x75c0e940678662 0x2ce27a8476810b 0xb9a05cc5030cf1)) (q (w 0x100a092c06703ae 0x75c0e98cb10642 0x3c3209dc067000e 0x103a0a3c1210bda) (w 0x1c28a8b770956 0x83a0a7c3d1086e 0x4ec0a781558bda 0x19c01881d7028e))) (q (q (w 0x4ee0338577024a 0x19c0a7c577028d 0x4ec04481d3024a 0x224042412583ae) (w 0x5e41a34085829e 0x2240e58b348113 0x2260eb8121028e 0x4ee03381d702a9)) (q (w 0x1f9a0a3c1771321 0x2bec06480070bca 0x289c0eb8065028e 0x22409d8559010a) (w 0x19c0188125010a 0x28c2048ddc8277 0x82c0278229044a 0x75c01e87e10bda)))) (q (q (q (w 0x2245138669000e 0x19c0188125010a 0x19c0eb82e70276 0x1c01e800e810b) (w 0x398c09081d71636 0x2a007c067010a 0x18da01ec3b50766 0x19e00788e70bae)) (q (w 0x2162eb852f0c59 0x14ba044c02f116d 0x19e4092c3390baa 0x28c33c83390ca2) (w 0x3c7a089490926 0xf64027406780ce 0x32209dc2350cea 0xaa409d41478116))) (q (q (w 0x178c2ed80c90f9a 0xce40338949000e 0x18d411a413b801e 0x4ec1e580391606) (w 0x252400381d71d46 0x3c7a0800f00ce 0x239c2f083388277 0xf209dc13b001e)) (q (w 0x2d140a7c0b5006e 0x36f20aac1b30376 0xf6427e804f01ba 0x335a0b1c11b01ce) (w 0x21447341738a2e 0x1940d980dd130e 0x75c0b9804f04aa 0x4ec1ec811b001e))))) (q (q (q (q (w 0x3a8c007894901ce 0x298412a4085801e 0x19e40188ea3166a 0x3220b9c00f0276) (w 0x75c0aa419f8f42 0x8d4030803100ce 0x25247518007010a 0x2ea0aac173001e)) (q (w 0x19c0eb81490102 0x18409d867911ce 0x25240038085046a 0x3c751815501de) (w 0x2ec13a815a8103 0x75c040803d006e 0x21411a806100ce 0x3c7518949000e))) (q (q (w 0x13c15d845a807b 0x2dc01b80390016 0xf47278b45016a 0x5cc0aa80ef01e2) (w 0x3a8c4a4823500c2 0x3c018800703ae 0x532005c08500ce 0x75c72781bb168a)) (q (w 0x19c12a89491d46 0x8d403080310a2e 0x25247518007010a 0xcd2005c00f0016) (w 0x21411a840700fa 0x53c0078949000e 0x252411a80610016 0x1c0eb80851d46)))) (q (q (q (w 0x3c7a08067001e 0x3bc1d481b08017 0xc61ed804e801f 0xeb44918cc30469) (w 0x2c00381d700c6 0xe64a48ea31e82 0x60c1d883990015 0x1f3201ec00b1d46)) (q (w 0xa5414d80c90bbe 0x133a01ec00b007a 0x3401b8e6504ea 0x46c073800f0366) (w 0x75c01e823502fe 0x3a8c7a0800b000e 0x3a2007c0391292 0xdc027800d062a))) (q (q (w 0x5fc08d80e719ae 0x19411a80a30c6a 0x252401c800f00c2 0x1c0eb8f411d46) (w 0x7b40e7400f8016 0xcc40fa81210622 0x2c007800703ae 0xb9c0fe820e800f)) (q (w 0x1c74986771cc6 0x1e0eb800b001e 0x8746e38c430e91 0x32c42bb828b151a) (w 0x2e3348203151a 0x3e27f835d0a01 0x73c08b85770e25 0x5e40bb8712806f)))))) (q (q (q (q (q (w 0x2caa01bcc71006e 0xe6001822107d2 0x3a3c0fb80370f55 0x75c43287cd0f16) (w 0x26400981d2806f 0x11e41ea8dec807b 0x235a031c47d0ab6 0x19e43280371242)) (q (w 0x322040c2890191 0x3ccc0644085994e 0x5e00b885c816b 0x32205bcbab08b1) (w 0x247c6d840bb91ca 0x24240b886810202 0xcdc1ff868681d3 0x5142b08db11542))) (q (q (w 0x19cc38287370286 0x3d4c56c86f51376 0x3ae406440ef8206 0x2fe05f82928203) (w 0x32479488f7089d 0x45e21480c88207 0x195c4da818509d5 0x152c064413b923e)) (q (w 0x51679480c88287 0x228a0a4ccc70191 0x57c56f414d924a 0x5562e988da829f) (w 0x38b20b9cbdb0a12 0x5943cd417997a2 0x43c25081711196 0x27243c385090a0e)))) (q (q (q (w 0x15f445541658032 0x26e04d8702830b 0x68628487f717b5 0x1f4c72d89210f9d) (w 0x43c6f841b18f7a 0x11c4658bf48367 0xfec21f849d0a12 0x1e6c5608acd0cde)) (q (w 0x2f92023c545175e 0x6045dc41cb8562 0x73625c831f0232 0xeea0e7c10f1035) (w 0xb6c06441f783f6 0x93c15981ca83f7 0x7f61d182be8397 0x82e07b80690395))) (q (q (w 0x39aa107c0f71495 0x8fe07b8221977e 0x62093c1270441 0x88607b810f04fa) (w 0x55c01980d90279 0x2e400c40d982ba 0x223c0938df28173 0x26d46d08472827b)) (q (w 0x2b7c340841908fa 0x12840b887391e32 0x28c07f879082af 0x3fe28188bb126e) (w 0x1424183836d1da5 0x344c23c425d9392 0x9d628481b284df 0x2e12142c0690539))))) (q (q (q (q (w 0x21a450642898632 0xad4783821d0122 0xaa61f28c2d053b 0x1da43488127120d) (w 0x49e1278e9f0bae 0x175c3b48bdb0d21 0xacc093849e8567 0x24dc1058ade824f)) (q (w 0xaf2105c24f027a 0x12842848287077e 0x82c36680190ace 0x49c4478a1d0192) (w 0x22242d9848302e2 0x3afc50641279bae 0x5bc48b420b8396 0xe841b28e6b08fe))) (q (q (w 0x2f945df891f0e0a 0xd5c34088f51496 0x82c034807d0e72 0x8dc12781710b06) (w 0x2d541d2416f8ff6 0x19945ed81e108d2 0x175c46f816f0032 0x127c0de824f02f2)) (q (w 0xd946fe8be482df 0x4f4105892100fa 0x1f611b824f111e 0x142414383bf1be1) (w 0x33ec03e80190942 0x222c16181790ace 0x375c0b784c1111e 0x1f67608eab024e)))) (q (q (q (w 0x245c28882f112a1 0x12a038c0710e3e 0x29840b184bf09ae 0x1892025c20709fa) (w 0x19432281bb0696 0x12c05185150b96 0x150c0388769040e 0x64233853f0a82)) (q (w 0x24fc1d0839f01ee 0x3b44a2878d073a 0xa3c0ee82bf03f2 0x5c40de88391d06) (w 0x412032c5d71d3e 0xbd448b867d00d6 0x298412a804b0eb6 0x64281851101ee))) (q (q (w 0x11443bf839d1902 0xaac15f857d1242 0x223c4148dd1060e 0x19444588830fca) (w 0x1f47608171037a 0x2112025ceab1bae 0x66a032c5030cf2 0x1944908365054a)) (q (w 0x21242ec890f0192 0x369a038c85310a2 0x12a03ec80f1126 0x1a456f407180e2) (w 0x416045820a81db 0x96c54984331bf9 0x23d43ff81ca824f 0xef448b86bf00d2))))))) (q (q (q (q (q (q (w 0x22c3b6416382e2 0xd940b182f505d2 0x256c224821d089a 0x32446d824f02f2) (w 0x5be46f85d90ba6 0xa0c1cf820f0cf5 0xbb417882d90d12 0x11341b2816305c2)) (q (w 0x179c07a895b043a 0x93c0bc82370b66 0x5c422e85830586 0x185a07ac8c50ff6) (w 0x19e418480a3121a 0x645ed81568337 0x66c01441bb916e 0x1bc1bb878d0376))) (q (q (w 0x3d40648723018a 0x1be0b881bd0ed2 0x2f6c062c8d91211 0x72c10580f70032) (w 0x22dc0bc808b046e 0x13d420c89a281eb 0x27ec24d84d10a56 0x19fc33c83e50a02)) (q (w 0x1fc39c81bb06ae 0x9ca0cdc17100d2 0xdd41354127824e 0x88c1fc83f713f6) (w 0xe841cf8f111032 0xc2c03a80fd00f2 0x15042a1810714b6 0xb34167807300ee)))) (q (q (q (w 0x12840228df10596 0x49c00c8bdb0376 0x3243918cf50336 0x1fec462806f01ea) (w 0x5c422e8583116e 0x142433c801880df 0x1de49080738a06 0x1e60b182f50ec2)) (q (w 0x93c03c836500f9 0x8a408c8ce680f3 0xa6426a8df112b6 0x28346ae801901ee) (w 0x22c08284410396 0x3240bc823700f2 0x12c0b7806f0bb2 0x8fc490406f80e2))) (q (q (w 0x1fb42268365142e 0x1e603480970122 0x283416e828d02c1 0x22ac3af82f500f2) (w 0x57c0554079849e 0x256c19d822901d6 0x23640df8e0908ee 0x3dc14c85bd114a)) (q (w 0x357416e84410f0e 0x22c00c81cb141a 0x93c0bc8079020a 0x228c2ec88bf0192) (w 0x12c03788ad1156 0xbc4344406f80e2 0x16cc3b489170bce 0xe841cf808b00d2))))) (q (q (q (q (w 0xafc06481df03f2 0x305417f88df1d06 0x20e442887fb118a 0x1bc025845d0b06) (w 0xe2c490884880e3 0x2422032c06510a6 0x1cb434287390422 0x1e6183864b0bfa)) (q (w 0x25142288285122d 0xe841cf807906d2 0x5c42c182f50212 0x1a6c0b24079860e) (w 0x6425081b3050e 0x1f641e83071176 0x19e41f28a4701fd 0x1db4045891100fa))) (q (q (w 0x200441e88db00f2 0x174c22e85831196 0x1940b885d90192 0x1e6025806f00e2) (w 0x150c37b830b1e21 0x1c14036806b020e 0x221c0ab8df1008a 0x123c33c80191392)) (q (w 0x240c18787d9014e 0x5c422e858306da 0x2e4490406d80ca 0x1d4c3b0857d00fb) (w 0x43c71e882e8173 0x3dc12d801904ba 0x1a447a870b1212 0xef448b86bf0d8a)))) (q (q (q (w 0x6f403680b905ea 0x1fe2036c06502e2 0x3dc27a879901e2 0x12846f8826f055e) (w 0x29c01480191392 0xd941b68b151206 0x3dc07040b982e2 0x38633c825b014e)) (q (w 0x9740d98921105d 0x22c05c80e10032 0x1940b8807900da 0x1c42ec85d30192) (w 0x1b6037804b037a 0x20b42be836d00f9 0x1b445688ab1146 0x18da025c06f0096))) (q (q (w 0x239a036c04b037a 0x1b402581bd0bae 0x3bc41bc82b080db 0x3243e6824f0116) (w 0x3d0464685d90ba6 0x7ac45b81bd1292 0x1bcc04586e680df 0x14ac35680c90832)) (q (w 0x43c3148d690bb2 0x12840378a6d1206 0x3a644a4814d116e 0x640de805d1ca2) (w 0x1b4025800703d6 0xa428180ec8097 0x11f4551405d8cf2 0x19e41f2805d0146)))))) (q (q (q (q (q (w 0x174c43282750032 0x137441282ab0ef6 0x20fc168885b10ba 0x12c0d6406d93aa) (w 0x7fc054886480df 0x11dc05980f10ba6 0x3d044a4885d0116 0x3c4406484190a7e)) (q (w 0x29b4314833f0bb2 0x6475189d500de 0x21ac433806d000e 0x12c42d82d1107e) (w 0xa9c366404b837a 0x1be2f2806d8192 0x26cc5ed82390649 0x222411082a101d2))) (q (q (w 0x22dc03788391d06 0x237c45588511116 0x1be0258c150082 0x1b32038c1cb0191) (w 0x1f606480798ad6 0x1ba051c5d900d9 0x8e43a140a98bae 0x9f45ec89b309ee)) (q (w 0x140c44482a70442 0x37442be89210032 0x1de444788811052 0x1bc05181bd0152) (w 0x3dc0e5406f8096 0x2a631586788147 0x105407b8e0f0f19 0x305c49b8721176e)))) (q (q (q (w 0x2f6c1ea83a70c3e 0x153c12488910032 0x96423e8a9308f6 0x302c5338bb31416) (w 0x225461487030866 0x2ce45b80410ad6 0xf5404880a31371 0xa74381801917b6)) (q (w 0x305402082b50552 0x24660a80b30e46 0x26e2051c0791a99 0x2e2407b829d07aa) (w 0x5cc490836517ca 0x174c00c88b500be 0x5c40aa87230552 0x12c04880a3121e))) (q (q (w 0x28c455409180de 0x246048804b117e 0xa43108009026d 0xa6045803904b6) (w 0x1bc01cc06510a1 0x9f45ed40658122 0x2d74110801301d2 0x10445b88391d06)) (q (w 0x15ac048806f11be 0x28e03281710096 0x542059c11b04f9 0x150c55883a10caa) (w 0x232c404876d03ee 0x57205cc8bb1002 0x254c07382070c12 0x2c541b28c410746))))) (q (q (q (q (w 0x81c06c861281c3 0xe144a9830301ce 0x19d42bd80e1008e 0x2c5405980190172) (w 0x6f41b2836906ce 0x22ec0b885b308ba 0x1c1435f867f133a 0x39d4388890911ea)) (q (w 0x8842ec80c916ae 0x28c0328091107a 0x11e025856b00de 0x200c3b68675009d) (w 0x8e418182f5173e 0x11c4d98451077a 0x23d42ec86bf0192 0x1bc41e82211212))) (q (q (w 0x5c402580910ad6 0xc3a023c0a300ca 0x24dc46c848f0116 0x7da027c1711212) (w 0x1ac36380fd17c2 0x123c5588adf0e1e 0x1ae3ec88310ea6 0xbbc44382131d51)) (q (w 0x30843cc40b98be2 0x1ac07080b90ce2 0x29c02780f7021a 0x2cc05e80191392) (w 0xdcc1ba88310fb6 0xd941b68b151206 0x28c03281710122 0x1bc73a8b57008e)))) (q (q (q (w 0x2482035c04b0ad6 0x189a053c82f1392 0x1a041818c17123e 0x26cc47e89450472) (w 0x5c42b580a70442 0x1ac6a640b38032 0x28c02380a90166 0x1bc025856b00ca)) (q (w 0x25c0e140478122 0xa40748a2901ee 0x6f433c83e50a06 0x32441c88b711be) (w 0x22dc74180f905fe 0x11c048806f0096 0x297a014c06502e2 0x174c45a406586da))) (q (q (w 0x140c032892100d7 0x15f403540a38cf2 0x6403280a700d7 0x1bc01481550146) (w 0x762014c0470122 0x15f400c4047812e 0x15ac45180a900cb 0x20b445f88ad1156)) (q (w 0x12c03780910052 0x6b2037c9d70053 0x13c07440918052 0x642ec85090192) (w 0x15ac110885d0152 0x21ac41f885b0096 0x244412806f10ce 0xa44338be30052))))))))) (q (q (q (q (q (q (q (q (w 0x6f420288e68053 0xcec2af404f83d6 0x6bc02b80611dce 0xb740e38a0d0396) (w 0x13c0144057849e 0x2e7c16a833c80c3 0x1be2bd856b182e 0x1f3202bc08b00ad)) (q (w 0x7ac0de88b70ba6 0x328c14484e88117 0x8d4048c2450ad6 0x19d45ab8e7500de) (w 0x252445b85d90192 0x3a8c0eb856b1e82 0x1840f5804b037a 0xa40458029000e))) (q (q (w 0x1ba045c9d700c3 0xbc06486750122 0x3d044a4885d0bb2 0x12c0de8ea303ae) (w 0xa4003806110ce 0x1844338be30116 0x335407284748053 0xf3c3db84c08097)) (q (w 0x155466a8703034e 0x3540de815f18e6 0x36943c640618052 0xddc2aa8cd51b56) (w 0xeec1de893f06ca 0x3dc0df88f50d7e 0x1794064824f1672 0xa406a8ec100c2)))) (q (q (q (w 0x33c4668821880c3 0x3241278b3905b2 0x35403082e10bca 0x18674f85d70052) (w 0x645d383eb1509 0x9446b48b2f01ee 0x1c0c064819d123e 0x335450e86bf0d82)) (q (w 0x6f40ed83bd0aaa 0x287412f408b81aa 0x180439686af12e6 0x1d438b8695042a) (w 0x126c38180110216 0x31cc508855519aa 0x6f40af816d02d6 0x1d606a87fb0b66))) (q (q (w 0x336438f8ccd0ed1 0xfac5d3859b0a06 0x155466a870304a2 0x32449f801901ee) (w 0x179415f894508a2 0x3a0c04582e100ea 0xa406a828f1072 0x1842eb85831d3e)) (q (w 0x1edc3bf40619d82 0xd941bb844d1b56 0x142409e801880eb 0x226c286408b911e) (w 0x24841b280751b4e 0x223c445824f0116 0x15546e0804a80eb 0x3dc3cf8ba70b3e))))) (q (q (q (q (w 0x312c6b483c10472 0x12e183819d1266 0x126c29b8a9b1b81 0x30c35487270c02) (w 0x15543478693042a 0xbcc1cf8c810c96 0x1afc1de832f05de 0x248400c85030096)) (q (w 0x20a46e883070afa 0x223c50e80c900ea 0x18444588830fca 0x3b0401485b30b06) (w 0x1860bc80c88097 0x1302025c04b1bad 0x11a203cc04b00f2 0x8bc00c8e9f0a12))) (q (q (w 0x640e780290ad6 0x15ac0148079045e 0x192045c4050096 0x222c03c8829045e) (w 0x15ac045888f1102 0x2a0a025c0290096 0x27145df8b3901b6 0x13643884065849e)) (q (w 0x1e601d806512b6 0x22e034847d029d 0x268c2818517098a 0x9a433c83e5024e) (w 0x1e46a64091885e 0x1e6025802911be 0x1944ad84d90439 0x2142032c03b02f2)))) (q (q (q (w 0x22c5e640a38bb2 0x35404d84bd0be6 0x14242ec803b085e 0x32403c80910032) (w 0x1214014804b00ca 0xa402580650192 0x1a424d80e280cb 0x68c0c08eff0a7a)) (q (w 0x6408781e90f62 0x1c44029853f0a16 0x237c1838d4d184a 0x10bc429883d1176) (w 0x43c09d40798076 0x2b40348efe8117 0x208c2aa87991dc6 0x1c3c38386850116))) (q (q (w 0x142c00c850910fa 0xbfa048c42f0a7e 0x309406480a78bb2 0x246217809100a6) (w 0x142c00c8f0f1869 0x17640648c2500a6 0x22dc4178903060e 0x19403c80911092)) (q (w 0x196014804b085e 0x16bc5ab87350431 0xec032856b16a6 0x12e014804b085e) (w 0x12c0d6406593ae 0x11f40af805c80f3 0xf944d18517098a 0x2b7202ec42f0cf2)))))) (q (q (q (q (q (w 0x2d1c0af89371646 0x17400c8509021e 0x6f403c8825002e 0x10bc025885d10d6) (w 0x1f8203cc02900ca 0x16bc1328c251882 0xec03c856b004a 0xa40258065085e)) (q (w 0x11ca025c04f004b 0x91a027c3dd092a 0x14c55680130066 0x10bc02781a312b2) (w 0x75c014804b00cb 0x25247518f41000e 0x1ba025c1bd004a 0x1e62b5825315ea))) (q (q (w 0x204c1258b851bb9 0x2bd42bd806f12f2 0xcc03c82a10ad6 0x335458587f10067) (w 0x3d040eb8029126a 0x7ac0de89491d46 0x275c025c04b004a 0x1c0eb802900ca)) (q (w 0x944a48f411d46 0xcc6ef4065837a 0xa42aa8cd51616 0x25247a08ea303ae) (w 0x12c012885d037a 0x16c0e3402580ca 0x944444033941a 0x30f434582168097)))) (q (q (q (w 0x1c8a02dcc290076 0x19a032c23702f2 0x1c0a033c8b50a12 0xdb403385d30002) (w 0x1c8c00c8b5715f2 0x8dc0328a5f04e6 0xa4025803b004a 0x1f340f58d9680cb)) (q (w 0x940328f0480cf 0x16c6fe8aea80cb 0x2be202dc03b0966 0xd945c4406f804a) (w 0x174c490821d00be 0x1c8c15a809b0d9a 0x6401d80250a12 0xa4032804b00b6))) (q (q (w 0x16e0128d9900de 0x3a8c01a81cd0469 0x1940de805b1e82 0x16e014804b0076) (w 0x24dc10e847d0b59 0x19e4281815f130e 0x1a9c1a9407981ee 0x314429f82390ac2)) (q (w 0x3dc03c8411015e 0x12cc281836d15d6 0xec117867905d6 0x16c0128a5e80f3) (w 0x44ad87028123 0x6404887230afa 0x12c01d802500f2 0xa4032806f00b6))))) (q (q (q (q (w 0x9403380251b32 0x947824029837a 0x9ec06440298052 0x16e17082c08097) (w 0x19639c89170cb6 0x25cc1c4823b007d 0x5201fc19d1266 0xa43584067826a)) (q (w 0x37c407b827a80df 0x5433380190a12 0x5c41b6806480f3 0xb6a048c30700cb) (w 0xef417082c7058a 0x244034803f0d7e 0xb0c2d988c511a2 0xafc1d0839f11e2))) (q (q (w 0xc1c4aa817106da 0x67449982b6807f 0x158c2a180a48123 0x1c141de85f116da) (w 0x19403480910d7e 0x22f43f9850f0a22 0xe7c01f85d51242 0x2b84183836d057e)) (q (w 0x25540b888f100f2 0xa403788c111fe 0x645ed8f5e807f 0x299451e830d07aa) (w 0x402387031dfe 0x1f42032c42f0076 0x126426b8a5b073a 0x57c0cb80ad061a)))) (q (q (q (w 0x12f477f854f05c2 0x142f980970996 0x2bd42e08015103a 0x10bc2e282830b7e) (w 0x19742f440798ade 0x19477f892b0dea 0x2b2000c001008e 0x394c02984b50182)) (q (w 0x15f448080191172 0xdb400085d51242 0x23c403c8ae1060e 0x15bc57a88c10d62) (w 0x23fc717842f0076 0x601481bd007e 0x252a01fc6670191 0x197a000c0290002))) (q (q (w 0x600080798052 0xac2052c733098d 0xd8a056c489113e 0x2b644f80ad0626) (w 0x8aa057c0150fe1 0x21f4443853f08fa 0x20e04180c88167 0x31205cc4cb0191)) (q (w 0x2b400c80f70a12 0x23fc00a809700ce 0x19e71788f112aa 0x25e49f85d51425) (w 0x3c5de86170061 0xe1c03483030506 0x23d449981c1070a 0xee45b086bf01ee))))))) (q (q (q (q (q (q (w 0x2db42f780a48063 0x29645e87f311a2 0x11e421283db1ce1 0x2d344a840ad88ee) (w 0x15042a187690a22 0x11f436584f50aca 0x17540208047015a 0x1afc38283bd014a)) (q (w 0x38bc34088f5123e 0x11e1b6894b11e2 0x2ef41de830300b5 0x23d432d80470d7e) (w 0x1912023c36d11e2 0x205c1ed84a704aa 0x3dc034870d001e 0x17c02381bf0382))) (q (q (w 0xe741cf83a1012e 0x198c4788e2f0062 0x2b841b681711296 0x6842be80be801f) (w 0x6f447f800f0032 0xa457080011182 0x19c4aa806f02e2 0xa4000806f1182)) (q (w 0xd940248488801f 0x1942be892115c2 0x1c3c38286851376 0x6447f80b30a12) (w 0x38bc478894b0dfe 0x400780291182 0x7ac47f400180f2 0xa432f80010052)))) (q (q (q (w 0x11046ae84d48003 0xa61258532801f 0x2aec3a680d3125d 0xf74777804f1506) (w 0x10bc0eb81a30302 0xdc516403189b2 0xdc45a404799ea 0x11ec3678816806f)) (q (w 0x19842c5881e8093 0x1bea027c5d50f1a 0xf6217803d0132 0x371a02dc12d1725) (w 0x39ea032cf550792 0x10d425e406794c6 0x2a62004c009031e 0x1be21780991bc6))) (q (q (w 0x398203cca990191 0xa6406440a5843a 0x2f614b80c8815b 0x32205fc24d0191) (w 0x90c06440c184a2 0x24e04980c8818b 0x322069c2d90191 0xa5406440d985be)) (q (w 0x38612780c881b7 0x322046c08d0191 0x2640644087810e 0x38e12280c88133) (w 0x322072c2f90191 0xb0c39140e985ee 0x3b655280c881d7 0x322078c5690191))))) (q (q (q (q (w 0x27c406440f594f6 0x3f640a80c881f3 0x32207fc8170191 0x8f4064410597f2) (w 0x42e5b180c8820f 0x322086cbed0191 0xb0c601410f9692 0x46e4c680c88233)) (q (w 0x32209bcc750191 0x31ec064413b98fa 0x53664b80c8827b 0x3220a7c9190191) (w 0xfc4064415192be 0x55e4f980c882ab 0x3220aecc690191 0x1d1c064416199a2))) (q (q (w 0x59650680c882c7 0x3220b5c6330191 0x35ac064416d9ade 0x5c66b280c882df) (w 0x3220b9c6cd0191 0x31240644179960e 0x63e6ac80c88303 0x3220cbc2c30b5d)) (q (w 0x1324064419b93da 0x68e75980c88343 0x3220d3cb330191 0x135406440438086) (w 0x6ce76a80c8835f 0x3220ddc6bb0191 0x13bc06441bd9946 0x71e4e780c88387)))) (q (q (q (w 0x3220e5c9890191 0x16ac06441cd9e92 0x76679680c8839f 0x23e20edcd610191) (w 0x2bec06441dd8586 0x78614080c883bf 0x3220f4cf590191 0x6d406441eb9de2)) (q (w 0x7de66680c8836b 0x3220f8c1f10191 0xb0c3cb41f993d6 0x82e3e480c8840f) (w 0x322107c5950191 0x311c06442119552 0x85e2db80c88427 0x3220b3c1670191))) (q (q (w 0x315c06442218a26 0x8ae5b880c88447 0x322117c9c30191 0x237406442358ed6) (w 0x8fe47080c8847b 0x322121c5f50191 0xf1c06440cb8196 0x91e44f80c8848b)) (q (w 0x322125c66b0191 0x4e4064424d9d6e 0x93e18280c88273 0x322128c5cf0191) (w 0x1904064425996ae 0x9761c680c884b7 0x32212fc4450191 0x16d406442658792)))))) (q (q (q (q (q (w 0x9d66e380c884d7 0x3220a5c14b0191 0xf9c06441f383e6 0xa0619080c884f7) (w 0x322142cb690191 0xf1406442878afe 0x27e04f80c88513 0x322066c0cd0191)) (q (w 0x98406441e583ca 0xa3615880c884c3 0xcb207dc0fb0191 0x4fc064428f8586) (w 0x7fe0ff80c8827f 0x322133c2670191 0xf406442959836 0xa5e16186dc807b))) (q (q (w 0x322023c2c3008d 0xcc064400f801e 0x19603280c88067 0x32214ccc250191) (w 0x1d406440498092 0x1be03780c880eb 0x32202bc0570191 0x1c00c40918122)) (q (w 0x159c6ec856a8193 0xa96000866c853b 0x14c058802d045d 0x16fc076863b007a) (w 0x10bc0cb806f00f2 0x6201ec56f15ee 0x7840ce89bb009e 0xee40af86bf1cfe)))) (q (q (q (w 0x1592037c36d057e 0x8041018e13120e 0x58452281d3005a 0x1afc38283bd05c2) (w 0x5d411d80fa80f3 0x67404889731ad2 0x1bc04b83a100f2 0x175400d8e530022)) (q (w 0x26447f830706da 0x25c15f401185fa 0x26140ab820102be 0x248400c89010242) (w 0x26400888d10afa 0xbf447f895504ca 0xdb4152834d0d62 0x19472a85ec8023))) (q (q (w 0x75c17e806591fe 0xa9401e865f0022 0x8041334011869a 0x38bc00888c0807b) (w 0x2d9c5e382748023 0x24842be85030032 0x26ec7af406f86da 0x2994382830d07aa)) (q (w 0x142421780b31dfe 0x26ec01e804e8167 0x1cfc39b80970d5e 0x13e1b68dcb166e) (w 0x1e3401e8ae703c1 0x22ac027858501de 0x41c00c8bdb0166 0x1bc00d88d11ca6))))) (q (q (q (q (w 0xdb4358801111fe 0x2641a682650cbe 0x75c0324011854a 0x197c152834d0022) (w 0x13e04a80b28023 0x38bc46082fd0021 0x1962e381f48023 0x20fa037c1370e05)) (q (w 0x14240d840398072 0x15ca04bc7d30f8e 0x25c04c82750316 0xa64029850b0032) (w 0x1f1a029c03b085e 0x4ac08640b38362 0x2cc04c810704a2 0x19e41f2850304be))) (q (q (w 0x3c540318c668167 0x246c01e8e810ef6 0x217442d8509008a 0x11741a687df10d6) (w 0x61445640638132 0x3be632827a81db 0x1ab437981a90f05 0x5dc0ab80f71ad2)) (q (w 0x4fc13a82030036 0xf47408ced01de 0x3ee172834d0032 0x422076c0ed1145) (w 0x1c740a083a30be2 0x12840398bdb0f62 0x1ec2083c01901da 0x41c29882af0afa)))) (q (q (q (w 0x41e00c80ed0942 0x22ec3d2837b03f9 0x25c03180fb020e 0x14c2c185b30032) (w 0xd3400880250072 0x44012834d0166 0x4401289d28073 0x68c3eb8a4480a7)) (q (w 0x2945e280c10126 0x292031c27f04c2 0xa5410081391962 0x175c48340b38402) (w 0x187207dcdd71be6 0x1e545be80c30742 0x1da43c686c70d5e 0x15e430c870f0ff6))) (q (q (w 0x35e449e85651242 0x120c0598e8101f6 0xc1c2c1834d0016 0x5a415f40b39bae) (w 0x2cc6bc81a50746 0x14c03189d71d56 0x14e00880391d82 0x333c38181e110b1)) (q (w 0x15f449e870501aa 0x35e41b68509110e 0x5f406684831bae 0xe41a689d7012e) (w 0x2942031c011004a 0xafc0e2809302be 0x35449f87ad0e06 0x375c6bc836d0afa)))))))) (q (q (q (q (q (w 0x275c04b800900c6 0xe41a68ec10032 0x1e2031c011004a 0x334145815f0122) (w 0xdb46eb80870aee 0x15d203cc01b1af2 0x1ae46e583a107ae 0x26ec48f832f077a)) (q (w 0x1c1438386190d8e 0x120c443893d0e1e 0x15f43fd888b00f2 0x375c6bc836d0a12) (w 0x3b404b83070b06 0x3b0400c89d700c6 0xd3400880250072 0x14242be853080f3))) (q (q (w 0x128403c8dd71af2 0x644eb806301da 0xcaa01cc0530072 0x25ec1db40318062) (w 0x291414182e10706 0x16c537405381b2 0xc1c02982390902 0x2ac131834280a7)) (q (w 0x16e0738dbf0c12 0x9bc24a825503fd 0x75c0cf805b02be 0x16e07381470192) (w 0x267438a812d0711 0x312c24086a9042a 0x29140fd82390506 0x444029839d00b6)))) (q (q (q (w 0x12840a3830701ee 0xc43e280b70192 0x1f1c28489d3005e 0x16cc4a48f411d46) (w 0x29c401c80c90b06 0x1ef43dd834d0fa6 0xbe00880250f66 0x164056824301e1)) (q (w 0x375a018c1cb027e 0x75c0178031023a 0x28c017c0110072 0xe66cf802e8063) (w 0x28a423e808f1cd1 0x19e41f2870b0aca 0xef450e86c500e6 0x14e45b801b0b92))) (q (q (w 0x71450e80f70b19 0x338c029800b0f5a 0x17641b68011004a 0x2e01780390062) (w 0xa746e58239150d 0x1c9448f897309ce 0x1afc360819d1376 0x854164848080a7)) (q (w 0xef41cf82e30d1e 0x16cc2508053065e 0x14e1b683070b06 0x24381804f1439) (w 0x645ed80531156 0x231400d88b70016 0xbc67185d90ff6 0xe40188011004a))))) (q (q (q (q (w 0x2e2ec88de8013 0x1212004c02f0012 0x940178ce3023a 0x3192004c0090022) (w 0x19c180819b040a 0x37c10d821f14c6 0x38c299842d170a 0x15ac05d81bd0496)) (q (w 0x2a407d894e805f 0x48474080f70ad6 0x33dc09482a109ee 0x2413e834d004a) (w 0xbc0548d790022 0x442b5802519ee 0x81a017c009069a 0x15ac0db827d0252))) (q (q (w 0x8b42d8828e8063 0x196425d8323079a 0x287400d81970542 0x33dc018856b0bb2) (w 0x44004802f004a 0x128479f4009869a 0x96004894a8023 0x3ba017c0091e09)) (q (w 0x1947314031807a 0xe604381d70502 0x3b0c6f5803d0a5d 0x222401b85d3116e) (w 0x884037403d9e0a 0xdb403b88b4809f 0xbc4448af90ba6 0x28a2017c0250012)))) (q (q (q (w 0xa1c0828bfd0162 0x14e04c83e50cf2 0xc43ab86db0a41 0x9d401d80530032) (w 0x241a6888905ca 0x6c46f88b710ce 0xbc07580010f9e 0xda012c0250012)) (q (w 0xbe00480250ba6 0x3ac018c01b009d 0x22dc76187cf1bd6 0x940eb802f10ce) (w 0x662004c0010012 0x75c60c87690062 0xbe00a88fe804b 0xa9408981e90096))) (q (w 0xa4a018c94b0012 0x602018c0310002 0x1405f80b9041e 0x44c0f4802f0006) (w 0x17c0090062 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1523743),(3,1761313),(4,1523767),(5,983087),(6,98967590600851),(7,8670793972341076508718),(8,284753715308082447078618554382),(9,14161666199),(10,126456119214177),(11,8670789456647290773568),(12,1753174),(13,10671513712),(15,963884132261617799),(18,5866713195362992373793),(20,1040430481513177223),(23,1058472370162319406),(25,579425761341856577560853463086),(26,113811735502881),(28,87420771352609),(29,14698537099),(30,15703851041),(31,69521167565563016375967790),(32,80821755969562),(33,720663361889640494),(34,156547503123621811077211596800599508926496),(35,15703859233),(36,69520872489714884996612142),(43,318542681237324909827073189217567308390446),(46,4766938251352914051496491885002783),(47,134704066871402),(48,8523413677836461826094),(53,70726625068476235443003424),(54,1040444775902101550),(56,1040432129304018990),(57,1040445321497026649),(58,319903810542697392460859932608411063402528),(59,571990864525631769989467275296),(62,1058472918306930734),(64,102815948431406),(65,79724190687278),(66,842268248410013742),(68,1058472915823886369),(69,1042382087327481035551121268767),(70,87420772114478),(73,87420772081710),(75,819741999438757918),(76,113810124955694),(77,986388932970201200),(78,127005874454574),(79,8523220008206661992494),(80,299607786041985620508739362830),(82,127003392032902),(83,7637771737385218080799),(84,127008761372879),(87,1035928529408180358),(90,1058448728111824942),(93,127008760717358),(94,129205167022126),(95,100616522227758),(96,127004801294382),(98,92919940833326),(99,61577013501969),(101,932347938612379694),(105,96768433111086),(108,93469629595694),(109,102815813951534),(112,127005875298350),(113,127004935774254),(114,97318121644078),(116,97318390079534),(117,1916975),(120,1058437182568620078),(122,93469830922286),(124,1062978718233223214),(126,68613440138141325228826670),(127,8486322022506594091054),(128,96720965417101575888158752),(129,4766829272729370187430001906024479),(133,70730204160225929273098286),(135,6899902023371278147630),(137,12215115830),(138,990912327095312498),(139,1058448727105191982),(140,8523413684433464639535),(141,1040428282355720238),(146,126454441189409),(147,71032915266509249447051379),(154,968387731620216967),(155,720663361822449710),(157,846779546095403054),(158,792727003308638254),(161,1058472918575366190),(162,96722736381093845670412320),(163,113809185431598),(164,1058470170803527726),(165,118210050646062),(166,101716235460654),(167,71032730812578761746235438),(168,1058448727910498350),(170,810744701494034478),(171,932332544376094766),(172,120407127646320),(174,6789226065277897228334),(176,96767157788718),(177,936862535235395630),(178,1040432130646196270),(179,842260551627268142),(181,842270998464127022),(182,846779545893888046),(183,8375664084310824402990),(184,8080516174183534911534),(185,127008761110574),(188,932338592696590382),(192,932338592495231022),(199,842268247806033966),(206,3383607),(208,6936818037214422122542),(211,64986515114352048893673518),(214,1499200),(215,810742502202130478),(217,581900130816564151433211117614),(218,7637758284318683316270),(221,1058449279075696686),(225,842272097036230702),(227,932341891298746414),(228,968387729405624455),(229,932333094467485742),(230,1062978719843835950),(231,6899906540715874902062),(236,1040445324785672238),(237,1040432681274720302),(238,7674777888648294653999),(239,716156463458951214),(240,716157013416009774),(241,69823362131476081516896302),(242,113262247952430),(243,29319845736435871566266394),(244,8670902060382340440110),(245,581901641567992283500200902702),(246,842258351462817825),(248,71031734548761351438811182),(249,8523238029752802369582),(250,10470162465),(251,792726452881645614),(252,8670811988390463815726),(261,579425459663898571157533876270),(264,571996610354788219238677897262),(265,71031291678273249297186862),(267,8486434621845811585070),(268,94018043199622),(269,98416089710726),(270,124804368777350),(273,8523220006007638736942),(274,92918531571846),(275,95117554827398),(276,99515601338502),(277,842273746303639598),(281,8043748803868984664179),(282,1058448726903808046),(283,15705333875),(286,8671010148971480932398),(287,69823841746828046554710062),(288,842266599142613106),(290,842259450974584878),(291,100616521916462),(294,842267148361449518),(295,1040455769877757998),(299,69520872336584250657857686),(300,1040455772629164078),(301,4766938251050350465123670203383854),(302,6936818029516498550830),(306,8671005642624014049326),(308,8671010166568365187224),(309,1040424983082360878),(310,127006882013353),(313,1040455773166624883),(322,8633913987296629211182),(324,71032878246906565814698030),(326,833264898251276334),(331,71032915284523648157630511),(335,98968060395688),(337,1040432681274490926),(342,71031291804385585078034547),(363,115461137539186),(370,127007485648942),(382,1884207),(393,100617462112370),(395,102816485367922),(398,102816619585650),(403,819754100241612915),(404,120410617741466),(408,10470228001),(409,8633913987295756763182),(420,102816619053134),(427,968374535333167216),(495,581898014606079509675604263046),(496,102815948423322),(512,842273747646120104),(521,455612715245090992391564951686),(549,65893357062023359596052636),(566,98967590625448),(578,786479),(579,8523413693231168536719),(600,117112149532786),(603,118211661160562),(620,1058466322848080019),(652,1058470171474780360),(665,98967590600871),(669,6899915544067912818842),(680,69823362217041175029825670),(693,129208120270962),(694,15705358563),(695,15436898419),(699,87421711687819),(720,842273197487636595),(721,1058448728715903022),(728,15638003880),(744,9003065071243036688555),(757,71031328720404924974973062),(770,134705409581170),(775,134154512908402),(777,124258908258418),(779,129206509478058),(795,10604118049),(806,7933032297433958400139),(812,8338910223695174844530),(815,1884224),(822,15436333086),(828,127008090284239),(838,114363102224523),(843,11437733493362508881970),(846,8671010155020405497970),(865,995409330659524750),(867,3547457),(877,981870488190722141),(892,15705358432),(896,124807925784691),(897,80273610948720),(900,102816485294234),(901,3514721),(909,1058460275534192779),(919,963870386419859479),(929,1058472919313989746),(934,86871620321313),(936,824246703410585742),(952,711652308370792478),(953,770202957992124550),(1002,932333094467453073),(1003,15638143153),(1012,129206173704365),(1022,29319808829440772280672285),(1025,124259109585010),(1037,13825916982),(1057,100617193595030),(1087,13023919280029776404550),(1091,12987052816778589241376),(1092,1917134),(1097,12148154512),(1119,15705260122),(1127,15705358542),(1146,3383583),(1151,1884256),(1154,8523287577596651708530),(1163,19647110820264355939172366),(1172,842271545871089778),(1177,3383611),(1179,29319698112917294823981078),(1188,10604380193),(1189,1917158),(1195,871575682010008341325995057232),(1205,842273746773524594),(1207,846779546565165170),(1216,19647258394216945615552526),(1217,102816283861146),(1219,1040449725315375251),(1223,103366643761299),(1228,945869733147590762),(1229,65893393987035604224016527),(1238,11843354666614263267366),(1248,7896026205551691227270),(1254,932333094467510411),(1257,13825720350),(1259,1687616),(1264,120409074057373),(1284,15704768542),(1290,113809051148334),(1293,116560246309013),(1294,1687599),(1303,14295900304),(1314,96768164479022),(1316,102816753819802),(1319,126456119214192),(1327,15704965174),(1329,129207784136843),(1334,12214255649),(1351,932336942758183047),(1352,8523233532200489115763),(1353,1040449725315760270),(1363,134150553231474),(1367,842273747041992818),(1372,9003029041347177382002),(1377,102815075917981),(1380,15704752156),(1392,15436529718),(1397,1040449725517127830),(1398,986399381619105906),(1399,114363102093451),(1404,1917048),(1428,98416425255046),(1436,6863013045421294633075),(1440,10551929453568162258970),(1463,932345738918355079),(1473,842274297670320242),(1474,124256962101362),(1480,124257364779122),(1487,127008761258150),(1489,824246153520504977),(1490,6899793937529641377825),(1494,6899902032168378056819),(1496,6936818044912748806259),(1499,1099007517198532722),(1517,14362214489),(1518,842273746773524627),(1523,846779546565034098),(1528,103916399558752),(1548,684626315714240545),(1556,1040455772629557383),(1557,842273745229897842),(1560,896319142465953906),(1561,1040445877024710791),(1576,1044962121573064870),(1585,950359589014364275),(1616,129207784399021),(1621,716157561896435770),(1649,10603585566),(1654,14362542169),(1659,1058472916629209118),(1663,4746653365566915461945481910894726),(1669,824246703410618515),(1679,824246703410593945),(1690,8043492070650799120522),(1691,7600770212331275804806),(1692,124806650757288),(1696,65893947393870761792094364),(1706,101167351849095),(1718,102816485359770),(1721,124807254859944),(1724,1687672),(1743,524335),(1754,981871590655615111),(1761,842259452384034912),(1771,1687648),(1793,1058470170803527819),(1797,119311039037584),(1803,824246703410520199),(1805,932332544376094859),(1813,842273747645841542),(1815,1884366),(1816,15436726368),(1821,927828394523099279),(1828,824246152782233734),(1846,842260551895662704),(1862,113259361976353),(1873,10604478497),(1880,1022419930287661190),(1916,8080619748727553458320),(1917,8634058125027579117706),(1922,1916992),(1929,995415378242396298),(1941,842259452384034928),(1943,121510397894811),(1952,10604445729)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2533055 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x252a018c0090225 0x48c0f5402f805e 0x1dc1b287710546 0x1f3c3e987bd0f8e) (w 0xbc00080090f72 0xc40f48070806f 0xde01780370132 0xdc11b806114bd)) (q (w 0x33da01bc02f0012 0x2824025c07d0226 0x24000802f006e 0x2122018c031009f) (w 0x24cc38583830aca 0xe741dd86bf0d8a 0x3cc0ed81b90606 0x1b0c4498a2f051a))) (q (q (w 0x33b423e80b1041a 0x13434681cb05c2 0x2914099811f0506 0x59419982850066) (w 0x38404e809f00e2 0x12c02780990062 0x24000802f006e 0xe40f481d28063)) (q (w 0x3c1bc81ea8067 0xd44a48f41028e 0x3a8a007c1d70066 0x1c0eb894900ae) (w 0x1e0048a6d001e 0x1c01c82850395 0x29b401780e1001e 0x1e004803103ae)))) (q (q (q (w 0x182007ccff1df5 0xbf4003402f846e 0x467180068063 0x20e42ec80068067) (w 0x21fc44340358012 0x11f4455801907aa 0x23c01d8a9308f6 0x6c38184330e36)) (q (w 0xc400380730bb2 0x1c54884850066 0xde01a80330062 0x12c47248a631c35) (w 0x17c5db8ab90026 0x15ac14b8c290152 0xcc01885b3000e 0x1c01b800a8063))) (q (q (w 0x1a005c0350062 0x1f52003c00b01d6 0x75c0fa8331023e 0x342c4e68e488017) (w 0x29b40eb8b6f0016 0x1e0048033000e 0x722005c03b0135 0x274a018c0950262)) (q (w 0x2092019c0070002 0x206a01ac009035a 0x1d201bc0070012 0x2ce400d804b8bae) (w 0xfc09980e1005e 0x12c717402f800e 0xfe01b8035000e 0xc05f80930665))))) (q (q (q (q (w 0x1c11b8211002a 0x1c0c5488e2e8097 0xfc00d824701e2 0x1c01b802f0096) (w 0x77a017c0350066 0x1c6eb4035823e 0x1c50e802f007f 0xd8c189828c805f)) (q (w 0x2fc097809302ba 0xcc00a8003000a 0xda025c02f006e 0x1c017804b00da) (w 0xbc0038a1c805f 0x1c717402f807e 0x5943b98330806f 0x385c01c80350086))) (q (q (w 0x15dc724403583ae 0x287401a403f9746 0x29b40198037000e 0x3a32019c009005e) (w 0xcc01780070bae 0x75c70b8a4e800f 0xbc53680010f9e 0x31c3b440338012)) (q (w 0xce01788670066 0x1eb43a881ef0f19 0x385c381803f00f6 0x3aa01ac01b03ae) (w 0x2a4412980270e86 0x347c3a880510e06 0xcc01a80251832 0x1c43387cf0036)))) (q (q (q (w 0xbc53681d70002 0x1e1c080018012 0x2bb40a48a150439 0x2f410b842f0092) (w 0x5242b783490002 0x38bc000845d085e 0x9618a80008013 0x2017c3170001)) (q (w 0xea400040338756 0xde1488000806b 0x201fc29b0001 0x24a40004043817a) (w 0x12e0ca80008093 0x2026c1930001 0x644000404f830e 0x15e0c6800080a7))) (q (q (w 0x202dc3910001 0x5ec000405f8306 0x18e0c4800080c3 0x2032c17f0001) (w 0xe640004067872a 0x1be1cb800080db 0x2038c3b10001 0xc7400040738736)) (q (w 0x1de040800080eb 0x203cc0db0001 0xebc000407b8636 0x2061d6800080fb) (w 0x2043c38f0001 0x3e4000408f92d6 0x26e07e80008123 0x2051c2410001)))))) (q (q (q (q (q (w 0x43c00040a9931e 0x1e0038caa8157 0x2056c13b0001 0x54400040b3829e) (w 0x2160428000816f 0x205ccbdd0001 0x100400040bd9492 0x31e6a080008187)) (q (w 0x2064c96f0001 0x5ac00040cd9706 0x36e6b6800081ab 0x2073c16d0001) (w 0x5bc00040ed9722 0x3c60b8800081df 0x2079c1150001 0x63c00040f997e2))) (q (q (w 0x3f66e1800081f7 0x2082cba50001 0x40400041079d62 0x4260d080008203) (w 0x2086ce6d0001 0x2abc000410f9c06 0x45622580008223 0x208ecbb10001)) (q (w 0x6ec000411f8366 0x48e2d180008243 0x2094c1c30001 0x734000412b9e56) (w 0x4c65f38000825b 0x205ac0b50001 0x73c0004133828a 0x4ee15680008273)))) (q (q (q (w 0x209fc3490001 0x35cc000414193c2 0x53e6508000828b 0x20a8c53b0001) (w 0x524000415d975a 0x5a661580008293 0x20b5cc310001 0x2414000416d8b42)) (q (w 0x5c64cd800082df 0x20bac1f10001 0x84c000417783f2 0x5f610b800082f7) (w 0x20b3c1670001 0x8ac000417f87be 0x7e00f80008307 0x20c2c2350001))) (q (q (w 0x8fc0004187847a 0x62e38480008313 0x2065c0cb0001 0x7b4000418d9586) (w 0x6461228000831f 0x20c9c24d0001 0x974000419584b6 0x52e0a58000832f)) (q (w 0x20ccc1f30001 0x50c000419b83c6 0x67e71580008287 0x20d0c2890001) (w 0x17ac0004117822e 0x6961f080008347 0x20d4c1e50001 0x40c00041ad9306))))) (q (q (q (q (w 0x40e07a81ae8003 0x7da0d8c18b010a 0x285409a41b381ca 0x5047514135803e) (w 0x26004894a8283 0x4b20dbc0150df1 0x15bc0dcc1210c7a 0xb477d41bb9296)) (q (w 0x1c40d98108805b 0x42675189490322 0x14ca0c8c0431295 0x86c0da807d018a) (w 0x28c0c5806d00e6 0x38bc0dd817d0322 0x3dc0e481a0818b 0x23d40e081bf00d2))) (q (q (w 0x4cc00086bf0032 0x19b4570865f06da 0x3144a580cb02be 0x285401640018322) (w 0x19c0548049036a 0x38bc0928000805b 0x31653180b28003 0x2ca000c00111fd)) (q (w 0x41a055c0c50156 0x2aa07bcd35030a 0x67434b40ab8ade 0x2a435f8303036a) (w 0x4061b6810100ce 0x52083c1350029 0x23fc08380b30006 0xe00080090ade)))) (q (q (q (w 0x32422e81450189 0xc09f811102ee 0xe00080090086 0x40018135036d) (w 0x3ea000c003119e 0x1f40734003828e 0x14c0dc4009801a 0x36000856f1296)) (q (w 0x61418080b103a5 0x5d40d080b502c6 0x2ac0e380990576 0x15bc0218265025a) (w 0x36000800d1296 0x9940bd8093022d 0x7840728ef880fb 0xbc02481af02c2))) (q (q (w 0x55c04280130c26 0x15b404c803b0396 0x4006805300fa 0x34029807d119e) (w 0xdb409940138002 0x1c3c363865f010b 0x44c009814b12ae 0x3d40c082570196)) (q (w 0x11f402180ff030a 0x99404c817502c6 0x40442e40ab8002 0x32c07a80ab01f2) (w 0x10c00081130132 0x1fa478986448157 0xbc3028d390b9a 0x24c05a814500ce))))))) (q (q (q (q (q (q (w 0x4f405580c5043a 0x10c132807d00c6 0x1f6009800d0002 0x142b6805b0cb1) (w 0x264007802b02ae 0x5f4105810b0296 0x4006801300fa 0x1a006c07d119e)) (q (w 0xcc40e88137031e 0x340eb818d0072 0x45c37c400d8002 0x26409a8107000e) (w 0x4bc04981d4800f 0x2dc467400f802a 0x18c0578093017e 0x3e003800f00ae))) (q (q (w 0x48c049808d033d 0x3c7184013822e 0x60068001000e 0x34a003c02f01b5) (w 0x2da006c27704e2 0x1d32007c01d0042 0x3bc69c815301ca 0x75c01a81ab0102)) (q (w 0x39407480c2802b 0x2be40358f048043 0x4139801914be 0x5640a08123046e) (w 0x1ff40d68ac8806b 0x3c1403588b717b6 0x25c52f8af9117e 0x8dc13980398032)))) (q (q (q (w 0x401a803d0246 0x9640c940358246 0x411b8035007b 0x12dc01c40358246) (w 0x18e431f860f01e6 0x64c084806f0246 0x2224000803505ca 0x201ac0730246)) (q (w 0xe60218237007a 0xca445f801114bd 0x2e7c04b806907aa 0x9cc00c824f0b3a) (w 0x38c06f8043046e 0xd401c802508da 0x64a008c00100ee 0x10c11b80010176))) (q (q (w 0xf602188888073 0x51c12740118022 0x94236894901c6 0x1dc0008039007a) (w 0x440218237006a 0x960a9874c8023 0x4402482e51111 0xd4000804300f2)) (q (w 0x5c39789808023 0x6404b820902a6 0x39471d8aeb002f 0x46c0a6800d05c2) (w 0x1a400080710012 0x318c090839d022e 0x57406b80d10316 0x3c1201cc0350022))))) (q (q (q (q (w 0x1a45048a5f0142 0x32c03681b1073a 0x22dc035882e807b 0xf400c406f90ba) (w 0x8dc008800104e6 0x62c14f40398072 0xf6008803502da 0xc9c06c80e51c75)) (q (w 0xf411680e30236 0x4401a80010072 0x34406b80248073 0x534006832701ca) (w 0x75c01e822d0236 0x4401a80010072 0xe600881a4804b 0x28c07181b50351))) (q (q (w 0xd40178039053e 0x460088001004a 0x3c14045806b17b5 0x6452f8b410d02) (w 0x25c11b8273004b 0x8dc139801902be 0x2be400080110086 0x9404b40358086)) (q (w 0x2222012c01915f2 0x3a8a01ac043006a 0x412c819300ca 0xd44448043046e) (w 0x266201ac0430022 0x64c06e80410ba6 0x4402d815f05ca 0xd40d48001006a)))) (q (q (q (w 0x12c10e8148806b 0x47201cc42f009a 0x19402f822900e2 0xb840678016807b) (w 0x46c0a6800d044a 0x4540348051028e 0xe41ce80330206 0x444e0816d007a)) (q (w 0x3601a800103b2 0x31c0da870108f5 0x47c03380a902e2 0x9e4628800c802f) (w 0xcc08a80e30236 0xe401e801702da 0xd4008800103b2 0x1340528000801b))) (q (q (w 0xe600880178096 0x3c40b6826d0601 0x36401381870022 0xe400080350182) (w 0x39469b80b48073 0x26b404240418236 0x8e440d8d7913ae 0x19c0b88303016e)) (q (w 0xf401c80c5028a 0x4401a800d0082 0x224c08e400d8002 0x61c6da813d00e2) (w 0x401c800d000a 0x92006c0350022 0x57c006823704e6 0x3444480010022)))))) (q (q (q (q (q (w 0x19402f80a4801b 0xcc0aa40258002 0x41407e4039815a 0xd400081d91d46) (w 0x472020c011001a 0x3dc0078893002a 0xf4062813d032a 0x4027806500be)) (q (w 0x3401a80111d46 0x104444400d8082 0xcc033400d801a 0xc0a38103005e) (w 0xe411880088007 0x26000811b027a 0x104c284872f126d 0x270406a8a1b00de))) (q (q (w 0xdf423e8a2f0032 0x5e45778a930206 0x7640af805900a2 0x3e1048a090196) (w 0xb406e86390c1d 0x224c0078049014a 0x5c00180250012 0x340a1803503b2)) (q (w 0x2222001c0110002 0x3400080030286 0xdf43eb815a8007 0x1d34449826d0b36) (w 0x20c0118027003a 0x9409e80c101b2 0xc0eb8ea300ca 0xe01a80010022)))) (q (q (q (w 0x2ca402a863d0121 0x34e407788431aaa 0x84449806d0572 0x2dc021818901a6) (w 0xc0708173046e 0x245c4e940098002 0x4e41b083651292 0x1ec0da800902be)) (q (w 0x62403482e10042 0x8dc02180b701a6 0xc0b980e1013a 0x18e455340098002) (w 0x2f414681690432 0x384066808f0262 0xf2c2e8400d80f2 0xb5c1a285b11e5e))) (q (q (w 0x5ac146816f0b36 0x88c043821902d2 0x62403c81a7001a 0x242b58075019a) (w 0x400180e102e6 0x26c015826c8007 0x2604980bb03aa 0x18e455381570351)) (q (w 0x11b40048193032e 0xc00080770332 0x52c0b6819a8013 0x3600180010012) (w 0x3405181290149 0xc000800904d6 0x8c40cc80068013 0x1e00180010012))))) (q (q (q (q (w 0x403b826b044d 0x26001806300ae 0x18c05282e50351 0x1c004819900ae) (w 0x121a003c0030002 0x5940098099046e 0x52c0cd80770012 0x400380e10006)) (q (w 0x60c0b385508013 0x4fc04f808f08ba 0x52c00380e10012 0xbf4000c0010006) (w 0x1e07580008007 0x2004cce30001 0x367c000400d943a 0x340538000801f))) (q (q (w 0x9a2007c00f0012 0xdc299401180ba 0xd8c03980bd0492 0x10cc087401386be) (w 0x67c4c38012802b 0x382a009c0a506ae 0xfc03f81dd0c2e 0x22dc00882330026)) (q (w 0x3409383e50cf2 0xbf400780eb0bb2 0x1c40d140118002 0x2f6c02286db0256) (w 0x22ac44e87fb116e 0x4400f800b0027 0x3c006845d01d6 0x42ec85df0bc6)))) (q (q (q (w 0x2e40a8835e8017 0xdc10c804d09b2 0x10bc01d819f02fe 0x260058008801f) (w 0x2400085d90c6d 0x8dc2de815c8013 0x2a3c04a847b0b3a 0x1c0a002c00507d2)) (q (w 0xbf2002c0050276 0x1764023801b0112 0x1600280088017 0x1c0c007864d0025) (w 0xc400f400f8012 0x160048005001e 0x11ec23e841903cd 0x1b6c04a83e91866))) (q (q (w 0x14c030810d1156 0x3ac45b800502be 0x28742f2801b05fa 0x42f185df0bb2) (w 0x24000800b0012 0x2e7c0148118800b 0x200c0a7851907ba 0x4fc000856b170a)) (q (w 0x1a72000c00508ba 0x53c024829f07d2 0x15ac00080ed002a 0x1c0068003000a) (w 0x0 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H4 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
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
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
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
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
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
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h55 h59 h95 h97 h112 h125 h126 h128
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u119 := (R u55 Z2806 55)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u61 := (R u63 (R u55 Z3238 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u124 := (R u128 (R u127 (R u126 Z3291 126) 127) 128)
  have u120 := (R u128 (R u127 (R u126 Z3292 126) 127) 128)
  have u96 := (R u128 (R u127 (R u126 Z3294 126) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2533055 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4013 u124 124),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z804,(R u34 Z1815 34),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z331,(R Z4105 u112 112),Z331,Z331⟩,Z1021,Z2019,Z3463⟩,⟨Z519,(R (R Z1234 u96 96) u120 120),(R (R Z2222 u111 111) u123 123),Z3746⟩,⟨Z651,Z1447,(R u98 (R u82 Z2587 82) 98),Z3929⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4032 u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z894 18),Z1875,(R u126 Z2998 126)⟩,⟨⟨Z352,(R Z4122 u124 124),Z352,Z352⟩,Z1072,Z2076,Z3553⟩,⟨Z545,Z1280,Z2276,Z3823⟩,⟨Z670,Z1502,Z2652,Z3950⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4051,(R u1 Z207 1),(R u1 Z207 1)⟩,Z948,(R u34 Z1910 34),(R u126 Z3222 126)⟩,⟨⟨(R u1 Z414 1),Z4143,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1126,(R Z2116 u97 97),Z3616⟩,⟨Z581,(R u82 Z1325 82),Z2330,Z3866⟩,⟨(R (R Z748 u31 31) u47 47),(R u34 (R u1 Z1666 1) 34),(R (R Z2748 u119 119) u125 125),Z3969⟩⟩,⟨⟨⟨Z275,(R Z4072 u96 96),Z275,Z275⟩,(R u18 Z981 18),(R u55 Z1964 55),Z3352⟩,⟨⟨Z455,(R Z4165 u124 124),Z455,Z455⟩,Z1182,Z2166,Z3666⟩,⟨Z621,(R (R Z1392 u95 95) u123 123),(R (R Z2458 u47 47) u64 64),(R Z3909 u112 112)⟩,⟨Z782,Z1780,(R u63 (R u55 Z2823 55) 63),(R Z3988 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4019 u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R Z827 u96 96) u112 112),(R u98 Z1829 98),Z2958⟩,⟨⟨Z335,Z4109,Z335,Z335⟩,Z1051,Z2026,Z3489⟩,⟨Z528,Z1256,Z2229,Z3761⟩,⟨Z656,(R (R Z1473 u31 31) u61 61),(R u55 Z2606 55),Z3934⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4038,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z903 82),Z1886,Z3087⟩,⟨⟨Z391,Z4128,Z391,Z391⟩,(R u18 Z1083 18),Z2093,Z3574⟩,⟨Z550,Z1286,(R (R Z2300 u47 47) u61 61),Z3837⟩,⟨Z695,Z1532,Z2665,Z3955⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4056 u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,Z952,(R u34 Z1922 34),Z3318⟩,⟨⟨(R u1 Z423 1),Z4148,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u55 Z1136 55),(R u34 Z2132 34),Z3620⟩,⟨Z593,(R u82 Z1332 82),Z2344,Z3895⟩,⟨Z761,(R u34 (R Z1729 u2 2) 34),(R Z2778 u62 62),Z3974⟩⟩,⟨⟨⟨Z300,(R Z4076 u96 96),Z300,Z300⟩,(R u18 Z986 18),(R u55 Z1977 55),Z3417⟩,⟨Z489,Z1191,(R Z2192 u47 47),Z3691⟩,⟨Z628,Z1399,Z2511,(R Z3914 u120 120)⟩,⟨Z786,Z1791,(R u55 Z2860 55),Z3995⟩⟩⟩,⟨⟨⟨⟨Z88,Z4024,Z88,Z88⟩,(R u18 (R u1 Z836 1) 18),(R u98 Z1839 98),(R Z2963 u125 125)⟩,⟨⟨Z342,Z4114,Z342,Z342⟩,Z1058,Z2034,Z3496⟩,⟨Z532,Z1264,Z2240,Z3765⟩,⟨Z660,Z1490,Z2636,(R Z3938 u124 124)⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4042,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u82 Z910 82),Z1893,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z399,(R Z4134 u112 112),Z399,Z399⟩,(R u82 Z1103 82),Z2100,Z3589⟩,⟨Z556,(R u18 Z1302 18),Z2311,Z3848⟩,⟨Z718,(R u126 Z1536 126),(R (R Z2699 u120 120) u124 124),(R Z3959 u124 124)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4061 u120 120),(R u65 Z231 65),(R u65 Z231 65)⟩,Z962,(R u98 Z1938 98),Z3326⟩,⟨⟨(R u65 Z440 65),(R Z4154 u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1156,(R u98 Z2145 98),Z3637⟩,⟨Z610,(R (R Z1364 u31 31) u59 59),(R u126 Z2363 126),Z3900⟩,⟨(R (R Z774 u95 95) u111 111),(R u98 Z1739 98),(R Z2802 u120 120),Z3978⟩⟩,⟨⟨⟨Z309,Z4083,Z309,Z309⟩,(R u82 Z999 82),Z1997,Z3434⟩,⟨Z498,Z1199,Z2198,Z3719⟩,⟨Z634,Z1406,(R Z2539 u97 97),Z3919⟩,⟨Z790,(R Z1796 u97 97),(R u55 Z2869 55),(R Z4000 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4028,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 (R u65 Z862 65) 82),Z1852,Z2969⟩,⟨⟨Z346,Z4118,Z346,Z346⟩,Z1065,(R (R Z2063 u112 112) u120 120),Z3509⟩,⟨Z541,Z1271,(R (R Z2270 u112 112) u124 124),Z3784⟩,⟨Z666,(R (R Z1497 u95 95) u125 125),(R Z2644 u123 123),Z3944⟩⟩,⟨⟨⟨Z185,(R Z4046 u120 120),Z185,Z185⟩,Z917,(R Z1901 u97 97),(R u128 (R u126 Z3216 126) 128)⟩,⟨⟨Z404,(R Z4138 u112 112),Z404,Z404⟩,(R u82 Z1113 82),Z2109,Z3596⟩,⟨Z560,(R u82 Z1316 82),(R (R Z2326 u111 111) u125 125),Z3860⟩,⟨Z722,(R (R Z1629 u31 31) u64 64),Z2733,Z3964⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4068 u96 96),(R u65 Z238 65),(R u65 Z238 65)⟩,Z967,(R u98 Z1948 98),Z3335⟩,⟨⟨(R u65 Z447 65),Z4159,(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R Z1177 u95 95) u119 119),(R u98 Z2154 98),Z3644⟩,⟨Z615,Z1375,(R u126 Z2375 126),Z3904⟩,⟨Z778,Z1769,(R u63 (R u55 Z2815 55) 63),Z3983⟩⟩,⟨⟨⟨Z320,(R Z4095 u120 120),Z320,Z320⟩,(R u82 Z1009 82),(R (R Z2009 u111 111) u119 119),Z3456⟩,⟨Z513,Z1214,(R (R Z2217 u111 111) u123 123),Z3735⟩,⟨Z646,Z1423,(R u34 (R u18 Z2561 18) 34),Z3924⟩,⟨Z794,(R u34 Z1803 34),Z2932,Z4008⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4014 u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,Z805,(R u98 Z1826 98),Z2946⟩,⟨⟨Z332,Z4106,Z332,Z332⟩,Z1023,Z2020,Z3465⟩,⟨Z522,Z1235,Z2223,Z3756⟩,⟨Z652,(R (R Z1469 u31 31) u61 61),Z2594,Z3930⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4034,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 (R Z900 u2 2) 18),Z1880,(R u126 Z3010 126)⟩,⟨⟨Z353,(R Z4124 u112 112),Z353,Z353⟩,Z1074,Z2086,Z3559⟩,⟨Z546,Z1282,Z2294,Z3829⟩,⟨Z671,Z1503,Z2655,Z3951⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4053,(R u1 Z211 1),(R u1 Z211 1)⟩,Z949,(R u34 Z1912 34),(R u126 Z3223 126)⟩,⟨⟨(R u1 Z415 1),Z4144,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1129,Z2117,Z3617⟩,⟨Z588,(R u82 Z1328 82),Z2331,Z3868⟩,⟨(R (R Z749 u31 31) u47 47),(R u34 (R u1 Z1668 1) 34),(R (R Z2750 u119 119) u125 125),Z3970⟩⟩,⟨⟨⟨Z287,(R Z4073 u96 96),Z287,Z287⟩,(R u18 Z982 18),(R u55 Z1968 55),Z3395⟩,⟨(R Z483 u2 2),Z1184,Z2170,Z3670⟩,⟨Z622,(R (R Z1393 u95 95) u123 123),(R (R Z2459 u47 47) u64 64),Z3911⟩,⟨Z783,Z1781,(R u63 (R u55 Z2824 55) 63),Z3991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4020,(R u65 Z29 65),(R u65 Z29 65)⟩,(R (R Z828 u96 96) u112 112),(R u98 Z1836 98),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z336,(R Z4110 u120 120),Z336,Z336⟩,Z1052,Z2028,Z3491⟩,⟨Z529,Z1259,Z2230,Z3762⟩,⟨Z657,Z1478,(R u55 Z2613 55),Z3935⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4039,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z906 82),Z1887,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z395,(R Z4129 u120 120),Z395,Z395⟩,(R u18 Z1087 18),Z2094,Z3575⟩,⟨Z551,Z1288,(R (R Z2302 u47 47) u61 61),Z3840⟩,⟨Z703,(R u126 Z1533 126),Z2670,Z3956⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4058,(R u65 Z225 65),(R u65 Z225 65)⟩,Z953,(R u98 Z1932 98),Z3319⟩,⟨⟨(R u1 Z426 1),(R Z4149 u124 124),(R u1 Z426 1),(R u1 Z426 1)⟩,(R u55 Z1139 55),(R u34 Z2134 34),Z3632⟩,⟨Z604,(R u82 Z1334 82),(R Z2355 u62 62),Z3896⟩,⟨(R Z771 u95 95),(R u98 Z1735 98),(R u126 Z2787 126),Z3975⟩⟩,⟨⟨⟨Z302,(R (R Z4077 u96 96) u124 124),Z302,Z302⟩,Z995,(R Z1980 u47 47),Z3418⟩,⟨Z491,Z1192,(R (R Z2193 u47 47) u59 59),Z3706⟩,⟨Z630,Z1400,Z2525,Z3915⟩,⟨Z787,Z1792,(R u55 Z2862 55),Z3996⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z4025 u112 112),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u18 (R u1 Z838 1) 18),(R u98 Z1840 98),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z343,(R Z4115 u112 112),Z343,Z343⟩,Z1059,Z2041,Z3498⟩,⟨Z533,Z1265,Z2242,Z3771⟩,⟨Z663,(R Z1494 u95 95),(R (R Z2641 u119 119) u123 123),Z3940⟩⟩,⟨⟨⟨Z172,Z4043,Z172,Z172⟩,(R u82 Z912 82),Z1894,(R Z3097 u64 64)⟩,⟨⟨Z400,(R Z4135 u112 112),Z400,Z400⟩,(R u82 Z1107 82),Z2102,Z3591⟩,⟨Z557,(R u18 Z1305 18),Z2320,Z3849⟩,⟨Z719,(R u126 Z1545 126),Z2700,Z3961⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4063 u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,Z963,(R u98 Z1942 98),Z3327⟩,⟨⟨(R u65 Z441 65),Z4155,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1161,(R u98 Z2148 98),Z3639⟩,⟨Z612,(R (R Z1366 u31 31) u59 59),Z2364,Z3901⟩,⟨(R (R Z775 u95 95) u111 111),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u63 (R u55 Z2808 55) 63),(R Z3979 u124 124)⟩⟩,⟨⟨⟨Z314,(R Z4085 u112 112),Z314,Z314⟩,(R u82 Z1000 82),(R (R Z2005 u111 111) u119 119),Z3439⟩,⟨(R Z509 u66 66),Z1200,Z2200,Z3722⟩,⟨Z637,Z1407,(R u34 (R u18 Z2551 18) 34),Z3921⟩,⟨Z791,Z1799,(R Z2885 u64 64),Z4005⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4029,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 (R u65 Z864 65) 82),Z1854,(R Z2990 u62 62)⟩,⟨⟨Z347,Z4119,Z347,Z347⟩,Z1069,Z2064,Z3521⟩,⟨Z542,Z1273,(R (R Z2272 u112 112) u124 124),Z3794⟩,⟨Z667,(R (R Z1499 u95 95) u125 125),(R (R Z2645 u119 119) u123 123),Z3945⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4047,(R Z190 u66 66),(R Z190 u66 66)⟩,Z926,(R Z1903 u97 97),(R u128 (R u126 Z3217 126) 128)⟩,⟨⟨Z405,(R (R Z4139 u112 112) u124 124),Z405,Z405⟩,(R u82 Z1115 82),(R Z2112 u97 97),Z3604⟩,⟨Z562,(R u82 Z1319 82),(R Z2327 u125 125),Z3861⟩,⟨Z723,(R (R Z1630 u31 31) u64 64),Z2736,Z3965⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4069 u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,Z969,Z1955,Z3337⟩,⟨⟨(R u65 Z449 65),(R Z4160 u124 124),(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R Z1179 u95 95) u119 119),(R u98 Z2157 98),Z3647⟩,⟨Z616,Z1381,Z2446,Z3906⟩,⟨Z779,Z1777,(R u63 (R u55 Z2817 55) 63),Z3984⟩⟩,⟨⟨⟨Z328,(R Z4099 u124 124),Z328,Z328⟩,(R u82 Z1010 82),(R (R Z2010 u111 111) u119 119),Z3458⟩,⟨Z515,(R (R Z1230 u96 96) u120 120),(R Z2218 u111 111),Z3737⟩,⟨Z647,Z1428,(R u98 (R u82 Z2577 82) 98),(R Z3925 u96 96)⟩,⟨Z795,(R u34 Z1810 34),(R (R Z2933 u59 59) u61 61),(R Z4009 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4017,(R u65 Z25 65),(R u65 Z25 65)⟩,Z808,(R u98 Z1827 98),Z2947⟩,⟨⟨Z333,Z4107,Z333,Z333⟩,Z1038,Z2021,Z3467⟩,⟨Z524,Z1236,Z2224,Z3758⟩,⟨Z653,(R (R Z1470 u31 31) u61 61),(R u55 Z2600 55),(R Z3931 u112 112)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4035 u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z901 82),Z1881,(R Z3015 u124 124)⟩,⟨⟨Z372,Z4126,Z372,Z372⟩,Z1076,Z2088,Z3561⟩,⟨Z547,Z1283,(R (R Z2297 u47 47) u61 61),Z3833⟩,⟨Z681,Z1514,Z2656,(R Z3952 u112 112)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4054,(R u1 Z212 1),(R u1 Z212 1)⟩,Z950,(R u34 Z1916 34),(R u126 (R Z3228 u125 125) 126)⟩,⟨⟨(R u1 Z417 1),(R Z4145 u120 120),(R u1 Z417 1),(R u1 Z417 1)⟩,(R u55 Z1133 55),(R u34 Z2125 34),Z3618⟩,⟨Z590,(R u82 Z1329 82),Z2333,Z3875⟩,⟨(R (R Z750 u31 31) u47 47),(R u34 (R u1 Z1669 1) 34),(R (R Z2752 u119 119) u125 125),Z3971⟩⟩,⟨⟨⟨Z288,(R Z4074 u96 96),Z288,Z288⟩,(R u18 Z983 18),(R u55 Z1970 55),Z3399⟩,⟨(R Z484 u2 2),Z1187,Z2174,Z3680⟩,⟨Z626,Z1394,(R (R Z2460 u47 47) u64 64),Z3912⟩,⟨Z784,Z1789,(R u63 (R u55 Z2826 55) 63),Z3993⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4022,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z829 u96 96) u112 112),(R u98 Z1837 98),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z340,Z4111,Z340,Z340⟩,Z1053,Z2029,Z3493⟩,⟨Z530,Z1260,Z2233,Z3763⟩,⟨Z658,Z1479,(R Z2618 u59 59),(R Z3936 u120 120)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4040,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z907 82),Z1888,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z397,(R Z4131 u124 124),Z397,Z397⟩,(R u18 Z1088 18),Z2096,Z3578⟩,⟨Z554,(R u18 Z1297 18),Z2307,Z3841⟩,⟨Z706,Z1534,(R (R Z2694 u120 120) u124 124),(R Z3957 u120 120)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4059,(R u65 Z226 65),(R u65 Z226 65)⟩,Z960,(R u98 Z1936 98),Z3324⟩,⟨⟨(R u65 Z434 65),(R Z4150 u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u55 Z1145 55),(R u34 Z2135 34),Z3633⟩,⟨Z606,Z1341,(R u126 Z2361 126),Z3897⟩,⟨(R Z772 u111 111),(R u98 Z1736 98),(R u126 Z2788 126),Z3976⟩⟩,⟨⟨⟨Z305,Z4079,Z305,Z305⟩,(R u82 Z997 82),Z1985,Z3427⟩,⟨Z492,Z1196,(R (R Z2195 u47 47) u59 59),Z3716⟩,⟨Z632,Z1401,(R Z2537 u97 97),(R Z3916 u124 124)⟩,⟨Z788,(R Z1794 u97 97),(R u55 Z2865 55),Z3998⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4026,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 (R u1 Z840 1) 18),(R u98 Z1841 98),Z2965⟩,⟨⟨Z344,Z4116,Z344,Z344⟩,Z1063,Z2044,Z3505⟩,⟨Z534,Z1267,Z2253,Z3773⟩,⟨Z664,(R (R Z1495 u95 95) u125 125),(R (R Z2642 u119 119) u123 123),Z3942⟩⟩,⟨⟨⟨Z175,Z4044,Z175,Z175⟩,(R u82 Z914 82),Z1898,(R u128 (R u126 Z3214 126) 128)⟩,⟨⟨Z401,(R Z4136 u112 112),Z401,Z401⟩,(R u82 Z1108 82),Z2103,Z3593⟩,⟨Z558,(R u18 Z1306 18),(R (R Z2323 u111 111) u125 125),Z3854⟩,⟨Z720,(R u126 Z1546 126),(R u55 Z2712 55),Z3962⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4065 u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,Z964,(R u98 Z1943 98),Z3328⟩,⟨⟨(R u65 Z443 65),(R Z4156 u124 124),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1167,(R u98 Z2151 98),Z3641⟩,⟨Z613,(R (R Z1367 u31 31) u59 59),(R u126 Z2365 126),Z3902⟩,⟨(R (R Z776 u95 95) u111 111),Z1746,(R u63 (R u55 Z2811 55) 63),Z3981⟩⟩,⟨⟨⟨Z315,Z4091,Z315,Z315⟩,(R u82 Z1007 82),(R Z2006 u111 111),Z3451⟩,⟨(R Z510 u66 66),Z1202,Z2205,Z3724⟩,⟨Z638,Z1412,(R u34 (R u18 Z2557 18) 34),Z3922⟩,⟨Z792,(R u34 Z1800 34),Z2912,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),(R Z4030 u120 120),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 (R u65 Z866 65) 82),Z1866,(R Z2991 u62 62)⟩,⟨⟨Z348,(R Z4120 u120 120),Z348,Z348⟩,Z1070,Z2065,Z3524⟩,⟨Z543,Z1274,(R (R Z2274 u112 112) u124 124),Z3816⟩,⟨Z668,Z1500,(R (R Z2646 u119 119) u123 123),(R Z3946 u96 96)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4048 u124 124),(R u1 Z201 1),(R u1 Z201 1)⟩,Z935,Z1905,(R u128 (R u126 Z3218 126) 128)⟩,⟨⟨Z406,Z4141,Z406,Z406⟩,(R u82 Z1119 82),(R Z2114 u97 97),Z3613⟩,⟨Z564,(R u82 Z1322 82),(R (R Z2328 u111 111) u125 125),Z3863⟩,⟨Z724,(R (R Z1631 u31 31) u64 64),Z2745,(R Z3966 u96 96)⟩⟩,⟨⟨⟨Z244,(R (R Z4070 u96 96) u112 112),Z244,Z244⟩,Z970,Z1958,Z3339⟩,⟨⟨(R u65 Z450 65),(R Z4162 u120 120),(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R Z1180 u95 95) u119 119),(R u98 Z2158 98),Z3651⟩,⟨Z617,(R (R Z1389 u95 95) u123 123),Z2448,Z3907⟩,⟨Z780,Z1778,(R u63 (R u55 Z2820 55) 63),Z3986⟩⟩,⟨⟨⟨Z329,Z4103,Z329,Z329⟩,(R u82 Z1011 82),Z2011,Z3460⟩,⟨Z517,(R (R Z1232 u96 96) u120 120),(R (R Z2219 u111 111) u123 123),Z3739⟩,⟨Z648,(R (R Z1442 u96 96) u124 124),(R u98 (R u82 Z2583 82) 98),Z3926⟩,⟨Z796,(R u34 Z1811 34),(R (R Z2934 u59 59) u61 61),(R Z4010 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4018,(R u65 Z26 65),(R u65 Z26 65)⟩,Z814,(R u98 Z1828 98),Z2948⟩,⟨⟨Z334,Z4108,Z334,Z334⟩,Z1046,Z2025,Z3488⟩,⟨Z525,Z1248,Z2228,Z3760⟩,⟨Z654,(R (R Z1471 u31 31) u61 61),(R u55 Z2601 55),Z3933⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4036,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z902 82),Z1882,Z3085⟩,⟨⟨Z377,Z4127,Z377,Z377⟩,(R u18 Z1081 18),Z2091,Z3572⟩,⟨Z548,Z1285,(R (R Z2299 u47 47) u61 61),Z3835⟩,⟨Z694,(R Z1525 u62 62),Z2664,Z3954⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4055,(R u1 Z213 1),(R u1 Z213 1)⟩,Z951,(R u34 Z1918 34),Z3317⟩,⟨⟨(R u1 Z421 1),(R Z4146 u120 120),(R u1 Z421 1),(R u1 Z421 1)⟩,Z1135,(R u34 Z2131 34),Z3619⟩,⟨Z591,(R u82 Z1331 82),Z2342,Z3881⟩,⟨Z751,(R u34 Z1719 34),Z2753,(R Z3972 u112 112)⟩⟩,⟨⟨⟨(R Z296 u66 66),(R (R Z4075 u96 96) u120 120),(R Z296 u66 66),(R Z296 u66 66)⟩,(R u18 Z985 18),(R u55 Z1974 55),Z3412⟩,⟨Z486,Z1190,(R (R Z2191 u47 47) u59 59),Z3689⟩,⟨Z627,Z1395,Z2488,Z3913⟩,⟨Z785,Z1790,(R u55 Z2829 55),Z3994⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4023,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 (R u1 Z833 1) 18),(R u98 Z1838 98),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z341,(R Z4112 u124 124),Z341,Z341⟩,Z1057,Z2031,Z3495⟩,⟨Z531,Z1262,Z2235,Z3764⟩,⟨Z659,Z1481,Z2623,Z3937⟩⟩,⟨⟨⟨Z139,(R Z4041 u112 112),Z139,Z139⟩,(R u82 Z909 82),Z1892,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z398,(R Z4133 u112 112),Z398,Z398⟩,(R u18 Z1093 18),Z2097,Z3579⟩,⟨Z555,(R u18 Z1299 18),Z2309,Z3847⟩,⟨Z709,(R u126 Z1535 126),(R (R Z2695 u120 120) u124 124),Z3958⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4060,(R u65 Z227 65),(R u65 Z227 65)⟩,Z961,(R u98 Z1937 98),Z3325⟩,⟨⟨(R u65 Z437 65),Z4153,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u55 Z1148 55),(R u34 Z2137 34),Z3635⟩,⟨Z607,(R (R Z1363 u31 31) u59 59),Z2362,Z3899⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 Z1737 98),Z2789,(R Z3977 u120 120)⟩⟩,⟨⟨⟨Z308,Z4081,Z308,Z308⟩,(R u82 Z998 82),Z1988,Z3430⟩,⟨Z497,Z1197,(R (R Z2196 u47 47) u59 59),Z3718⟩,⟨Z633,Z1404,(R Z2538 u97 97),Z3918⟩,⟨Z789,(R Z1795 u97 97),(R u55 Z2866 55),(R Z3999 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4027,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 (R u65 Z859 65) 82),Z1850,Z2968⟩,⟨⟨Z345,Z4117,Z345,Z345⟩,Z1064,(R (R Z2058 u112 112) u120 120),Z3506⟩,⟨Z539,Z1268,Z2258,Z3774⟩,⟨Z665,(R (R Z1496 u95 95) u125 125),(R Z2643 u119 119),Z3943⟩⟩,⟨⟨⟨Z184,Z4045,Z184,Z184⟩,(R u82 (R Z916 u66 66) 82),(R Z1900 u97 97),(R u128 (R u126 Z3215 126) 128)⟩,⟨⟨Z403,(R (R Z4137 u112 112) u120 120),Z403,Z403⟩,(R u82 Z1109 82),Z2106,Z3595⟩,⟨Z559,(R u18 Z1308 18),(R (R Z2325 u111 111) u125 125),Z3858⟩,⟨Z721,(R (R Z1628 u31 31) u64 64),Z2732,Z3963⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4067 u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,Z966,(R u98 Z1944 98),Z3333⟩,⟨⟨(R u65 Z446 65),(R Z4158 u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1176 u95 95),(R u98 Z2152 98),Z3642⟩,⟨Z614,Z1370,(R u126 Z2374 126),(R Z3903 u96 96)⟩,⟨Z777,Z1751,(R u63 (R u55 Z2814 55) 63),Z3982⟩⟩,⟨⟨⟨Z317,Z4093,Z317,Z317⟩,(R u82 Z1008 82),(R (R Z2008 u111 111) u119 119),Z3452⟩,⟨Z512,Z1211,Z2211,Z3733⟩,⟨Z645,Z1413,(R u34 (R u18 Z2560 18) 34),Z3923⟩,⟨Z793,(R u34 Z1802 34),Z2922,Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4031,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z890 18),Z1867,(R u126 Z2997 126)⟩,⟨⟨Z349,Z4121,Z349,Z349⟩,Z1071,Z2070,Z3525⟩,⟨Z544,Z1277,(R (R Z2275 u112 112) u124 124),Z3821⟩,⟨Z669,Z1501,Z2647,Z3949⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4050 u96 96),(R u1 Z206 1),(R u1 Z206 1)⟩,Z940,(R u34 Z1906 34),(R u128 (R u126 Z3219 126) 128)⟩,⟨⟨(R u1 Z411 1),Z4142,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u82 Z1120 82),(R Z2115 u97 97),Z3614⟩,⟨Z565,(R u82 Z1323 82),Z2329,Z3864⟩,⟨(R (R Z747 u31 31) u47 47),(R u34 (R u1 Z1663 1) 34),(R (R Z2747 u119 119) u125 125),Z3967⟩⟩,⟨⟨⟨Z247,(R Z4071 u96 96),Z247,Z247⟩,(R u18 Z971 18),(R u55 Z1961 55),Z3341⟩,⟨⟨(R u65 Z452 65),(R (R Z4163 u120 120) u124 124),(R u65 Z452 65),(R u65 Z452 65)⟩,(R (R Z1181 u95 95) u119 119),(R u98 Z2160 98),Z3661⟩,⟨Z618,(R (R Z1390 u95 95) u123 123),(R (R Z2456 u47 47) u64 64),Z3908⟩,⟨Z781,Z1779,(R u63 (R u55 Z2821 55) 63),(R Z3987 u96 96)⟩⟩,⟨⟨⟨Z330,Z4104,Z330,Z330⟩,(R u82 Z1012 82),Z2016,Z3462⟩,⟨Z518,(R (R Z1233 u96 96) u120 120),(R (R Z2221 u111 111) u123 123),Z3741⟩,⟨Z650,(R (R Z1446 u96 96) u124 124),(R u98 (R u82 Z2586 82) 98),Z3928⟩,⟨Z797,(R u34 Z1812 34),(R (R Z2935 u59 59) u61 61),Z4012⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
