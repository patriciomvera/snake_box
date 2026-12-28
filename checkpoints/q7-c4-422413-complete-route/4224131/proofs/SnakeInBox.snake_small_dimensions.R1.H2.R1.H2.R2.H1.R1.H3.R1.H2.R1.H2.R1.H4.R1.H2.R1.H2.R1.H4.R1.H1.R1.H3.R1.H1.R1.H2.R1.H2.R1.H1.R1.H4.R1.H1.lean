import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s2577747 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 14630559834) (lf 548871) (lf 548871)) (lf 102816619602099) (lf 1794139) (lf 3408193)) (node (lf 87421443301511) (lf 9150449853405299277976) (lf 1908965) (lf 3473789)) (node (lf 8117414157133615939732) (lf 1745091) (lf 16175145137) (lf 12214255651)) (node (lf 7046897705) (lf 925775) (lf 1711436585126035516) (lf 12483076154))) (node (node (node (lf 891803995751956615) (lf 15435874405) (lf 891803995751956615) (lf 891803995751956615)) (lf 7852204085) (lf 53332555816989) (lf 3457359)) (node (lf 7896026205551422750854) (lf 35738222026797) (lf 1908841) (lf 123155503644696)) (node (lf 106113677910173) (lf 127008023109831) (lf 68727597867123) (lf 15436374118)) (node (lf 90068884478223274941366282) (lf 8929188018558074372242) (lf 1843393) (lf 128655746220096))) (node (node (node (lf 3422740499) (lf 138554169589866) (lf 3422740499) (lf 3422740499)) (lf 101717107957927) (lf 139103322218709) (lf 3195235)) (node (lf 32437673615379) (lf 139100906021037) (lf 1630361895557480490) (lf 13087506460)) (node (lf 1859747) (lf 99740291179273090748661770) (lf 991319) (lf 119858445107246)) (node (lf 11611234445) (lf 5973401623) (lf 3391773) (lf 15704342595))) (node (node (lf 86321931657363) (lf 35737953542169) (lf 15101304993) (lf 3375473)) (node (lf 981871590655615122) (lf 12953526433) (lf 68727060930605) (lf 105563719991326)) (node (lf 88859811120682653817520134) (lf 15906480331) (lf 16712114409) (lf 123157516910646)) (node (lf 96768768688294) (lf 66526426882073) (lf 3326251) (lf 128656685744206)))) (node (node (node (node (lf 1597575) (lf 131956025983066) (lf 1597575) (lf 1597575)) (lf 133602810945683) (lf 1558295504352788506) (lf 3522881)) (node (lf 118207768879239) (lf 1414163272302936090) (lf 7047274595) (lf 85772107743256)) (node (lf 157232243359766) (lf 1745101) (lf 64329148424243) (lf 12886237248)) (node (lf 12416589993) (lf 63228026216531) (lf 16980484317) (lf 131953878499386))) (node (node (node (lf 11544002701) (lf 16108003440) (lf 11544002701) (lf 11544002701)) (lf 12148170901) (lf 53332555767837) (lf 3359067)) (node (lf 119307817394325) (lf 68723570860077) (lf 136905372803303) (lf 128653061865496)) (node (lf 123708011454623) (lf 7896134315035445444742) (lf 112434528969722038816768052) (lf 16241279011)) (node (lf 129205167038635) (lf 7852466261) (lf 3227907) (lf 138551351017536))) (node (node (node (lf 10134659219) (lf 136355683172466) (lf 10134659219) (lf 10134659219)) (lf 828762948696850582) (lf 139103322218653) (lf 3342691)) (node (lf 50031738740763) (lf 9298023808194401697964) (lf 129207851638955) (lf 123155772080156)) (node (lf 1417379) (lf 129207314784459) (lf 942135) (lf 128654538260526)) (node (lf 15906250925) (lf 119311441748167) (lf 3440927) (lf 16241279043))) (node (node (lf 954862087519273109) (lf 66524816023577) (lf 106993846205060452603936802) (lf 3539313)) (node (lf 51131384569877) (lf 614467) (lf 132507057873101) (lf 117658348077086)) (node (lf 127005875314855) (lf 1695823) (lf 136905641238713) (lf 128655075131446)) (node (lf 106114751783085) (lf 136903762043093) (lf 3506479) (lf 138552290541646)))) (node (node (node (node (lf 1105927) (lf 15033213024) (lf 1105927) (lf 1105927)) (lf 133603213598867) (lf 120960977617098) (lf 3227973)) (node (lf 118209782145171) (lf 103916399583387) (lf 128108608643239) (lf 95667712540696)) (node (lf 19193389078) (lf 1630279) (lf 134706483585203) (lf 13825761358)) (node (lf 1400875) (lf 118211795902611) (lf 2072817) (lf 12885450816))) (node (node (node (lf 113811198697607) (lf 16913309820) (lf 113811198697607) (lf 113811198697607)) (lf 12685058197) (lf 123709890977997) (lf 3539291)) (node (lf 972878684850667668) (lf 68723839311901) (lf 136904835915945) (lf 138548666662936)) (node (lf 1008911880453062808) (lf 15638012103) (lf 139104664576213) (lf 16912769148)) (node (lf 1053944578930204834) (lf 14295916693) (lf 3416479) (lf 14362894422))) (node (node (lf 10403111059) (lf 101167352037526) (lf 8265136760400524181660) (lf 3359083)) (node (lf 102814874558611) (lf 175926223011896) (lf 129758144315562) (lf 131951865233436)) (node (lf 1876137) (lf 1053962173263995074) (lf 13798705061769037660214) (lf 138550143057966)) (node (lf 1433647) (lf 118761685926038) (lf 3178789) (lf 16912449603))) (node (node (lf 30238650343447) (lf 136901614297269) (lf 8634112179769926238370) (lf 3424633)) (node (lf 121506572230805) (lf 1663171) (lf 130307900154029) (lf 15369224222)) (node (lf 127005338427527) (lf 113813011087502) (lf 16711884985) (lf 138550679928886)) (node (lf 132504104607919) (lf 123709622509721) (lf 3211577) (lf 15369683030)))) (node (node (node (node (lf 13355835527) (lf 131956428636256) (lf 13355835527) (lf 13355835527)) (lf 1482805) (lf 120410617757850) (lf 3162443)) (node (lf 118209782145159) (lf 103366643761306) (lf 127558852821158) (lf 13087473688)) (node (lf 87971601793166) (lf 113812943986823) (lf 134156727763122) (lf 14631067738)) (node (lf 58827831894059) (lf 120410953375891) (lf 2040033) (lf 119859653066816))) (node (node (node (lf 113261375774854) (lf 136354877866086) (lf 113261375774854) (lf 113261375774854)) (lf 3825655847) (lf 121510733455517) (lf 3490145)) (node (lf 32437673631771) (lf 139101174472891) (lf 1925227) (lf 100066027552796)) (node (lf 811043) (lf 50033081294923) (lf 9298262528114529304756) (lf 11677491246)) (node (lf 7315234859) (lf 16443482325) (lf 3547567) (lf 15033983072))) (node (node (lf 14161240211) (lf 35737953558569) (lf 9298167940976408625308) (lf 3244397)) (node (lf 120407194820755) (lf 175926223011896) (lf 68727060930667) (lf 10940039198)) (node (lf 1026919682631073954) (lf 761933) (lf 8121131065) (lf 13087719478)) (node (lf 166029410254886) (lf 1777753) (lf 3162407) (lf 123159127523406))) (node (node (lf 47832447049751) (lf 101717107875993) (lf 860261) (lf 3219847)) (node (lf 121508719763613) (lf 696387) (lf 1974385) (lf 133051511095326)) (node (lf 8486322021408760414342) (lf 6510207053) (lf 68726792364093) (lf 113262180548666)) (node (lf 1080969475564863656) (lf 136904298930377) (lf 3506491) (lf 133055269191766))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 15369715802) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 100617462112403) (lf 1558296054712647754) (lf 3440961)) (node (lf 100615985504407) (lf 1531963) (lf 1941733) (lf 3506557)) (node (lf 8117414157133615939724) (lf 1679561) (lf 132506990739632) (lf 12215148598)) (node (lf 11879653543) (lf 7584096333) (lf 16980549869) (lf 15369453626))) (node (node (node (lf 2885902347) (lf 15436914790) (lf 2885902347) (lf 2885902347)) (lf 7852236853) (lf 68725718605909) (lf 3539279)) (node (lf 1253401) (lf 35738222026781) (lf 66528037642343) (lf 10201374744)) (node (lf 123705863954589) (lf 118211393151111) (lf 68727329415253) (lf 15704809578)) (node (lf 90068884532266470469812234) (lf 8929206032956583854226) (lf 1135043461647171776) (lf 131954281152576))) (node (node (node (lf 3422773267) (lf 133057014022256) (lf 3422773267) (lf 3422773267)) (lf 101717107957911) (lf 123709890928797) (lf 3228003)) (node (lf 50029859659795) (lf 139100906021021) (lf 130307900334283) (lf 113260167282716)) (node (lf 434221) (lf 99740291233316286277107722) (lf 991287) (lf 123156980039726)) (node (lf 15906218155) (lf 5839151175) (lf 3522845) (lf 15705071722))) (node (node (lf 99516339626131) (lf 66524816023605) (lf 15101272225) (lf 3408241)) (node (lf 981886983818403986) (lf 869298094524989600) (lf 110016382146554406048989228) (lf 10603749406)) (node (lf 100617059377319) (lf 13758980237) (lf 16712114393) (lf 12214640694)) (node (lf 96768768688270) (lf 53332287332377) (lf 3359023) (lf 131955220676686)))) (node (node (node (node (lf 1335443) (lf 133055537627226) (lf 1335443) (lf 1335443)) (lf 102816619585683) (lf 121510733439131) (lf 3547567)) (node (lf 118209782161559) (lf 1414162721943142426) (lf 7047274535) (lf 86871619387416)) (node (lf 157232243359766) (lf 1876173) (lf 7718330419) (lf 1335363)) (node (lf 15637815465) (lf 102158438002440724053245970) (lf 139104664395965) (lf 133053390143546))) (node (node (node (lf 13691617421) (lf 16242221170) (lf 13691617421) (lf 13691617421)) (lf 16443154611) (lf 68725987057741) (lf 3391835)) (node (lf 119309428072601) (lf 68723570860061) (lf 132506789404873) (lf 131951596797976)) (node (lf 123705863938201) (lf 8486430125394151096454) (lf 139104933028083) (lf 16241680498)) (node (lf 129205167055019) (lf 14564368595) (lf 3293443) (lf 13825065027))) (node (node (node (lf 10403094675) (lf 138554706460786) (lf 10403094675) (lf 10403094675)) (lf 101167352135846) (lf 139103053717661) (lf 3178857)) (node (lf 87421711769747) (lf 9298023808193998979228) (lf 129758144512202) (lf 15369207836)) (node (lf 1482915) (lf 129207314800843) (lf 843863) (lf 131953073193006)) (node (lf 12684992653) (lf 119311441748119) (lf 3473695) (lf 16241942642))) (node (node (lf 1237015) (lf 94300641405253634983526424) (lf 106994141352965631956762658) (lf 3309941)) (node (lf 10478164998020038606868) (lf 680003) (lf 132507057873069) (lf 119857371365406)) (node (lf 127004935774343) (lf 183623744045126) (lf 136905641107641) (lf 131953610063926)) (node (lf 132503030849709) (lf 119311441764505) (lf 3522863) (lf 119861129461846)))) (node (node (node (node (lf 2617434119) (lf 15369764960) (lf 2617434119) (lf 2617434119)) (lf 6863008549520194945170) (lf 990912328639266970) (lf 3260741)) (node (lf 100615985488007) (lf 102816351084699) (lf 128108608413863) (lf 100065759117336)) (node (lf 88521357615247) (lf 56630687948871) (lf 133605898215603) (lf 14362001443)) (node (lf 32438747504683) (lf 133605361361107) (lf 2072801) (lf 13087801408))) (node (node (node (lf 113811198828687) (lf 128658296356966) (lf 113811198828687) (lf 113811198828687)) (lf 16443220149) (lf 139103322218715) (lf 3318163)) (node (lf 972878685320454294) (lf 106115557187765) (lf 8855486620552901755048) (lf 86871887822876)) (node (lf 319523) (lf 15638143177) (lf 139104664576181) (lf 100067235512366)) (node (lf 1053944579064422562) (lf 14832836821) (lf 3449251) (lf 14630469699))) (node (node (lf 12013723795) (lf 100617260679318) (lf 9298167940976811344028) (lf 3391851)) (node (lf 120407060603027) (lf 175926223011896) (lf 1062978719843958954) (lf 133051376877596)) (node (lf 1482925) (lf 1053962173398212802) (lf 2039929) (lf 102266795671606)) (node (lf 166029410254886) (lf 972895731106496662) (lf 3195173) (lf 16913031292))) (node (node (lf 47830836387863) (lf 106115288719529) (lf 8929260084949279064226) (lf 3449251)) (node (lf 103914386186381) (lf 1728707) (lf 9298240007368016167084) (lf 126454441230366)) (node (lf 127005875298439) (lf 13893189774) (lf 136904835801273) (lf 105565599039546)) (node (lf 132504104607917) (lf 136903762043081) (lf 3359035) (lf 126458199326806)))) (node (node (node (node (lf 11208417415) (lf 133055940280416) (lf 11208417415) (lf 11208417415)) (lf 3825639475) (lf 1810525) (lf 3244363)) (node (lf 6715326495144419672198) (lf 102816283967642) (lf 1044962122311188646) (lf 113259898847256)) (node (lf 87971601760398) (lf 127008023060679) (lf 1099011914909499570) (lf 15033172003)) (node (lf 58827026554891) (lf 133605092909203) (lf 2040001) (lf 123158187999296))) (node (node (node (lf 113261375897743) (lf 138553901154406) (lf 113261375897743) (lf 113261375897743)) (lf 3825655831) (lf 139103053766861) (lf 3514795)) (node (lf 50029859676187) (lf 103916399665309) (lf 1630362445917470794) (lf 102265050841116)) (node (lf 1368227) (lf 58829979639883) (lf 9298276040562678857908) (lf 13087653934)) (node (lf 7315365933) (lf 14832803989) (lf 3383707) (lf 1876163))) (node (node (lf 14161436819) (lf 35737953558553) (lf 1843297) (lf 3309933)) (node (lf 120409073901723) (lf 12953559225) (lf 62129722712141) (lf 95668115193886)) (node (lf 1368103) (lf 893005) (lf 8121032761) (lf 113261912113206)) (node (lf 97318524510375) (lf 53332287348821) (lf 3309863) (lf 13825253454))) (node (node (lf 87421443301523) (lf 136901614297257) (lf 893029) (lf 3375485)) (node (lf 121508719730837) (lf 1459221260487196738) (lf 202317723697256) (lf 136350046027806)) (node (lf 1384489) (lf 7583948877) (lf 1711436585663037532) (lf 117660227125306)) (node (lf 1466419) (lf 136904298930329) (lf 3522875) (lf 136353804124246))))) (node (node (node (node (node (lf 1204359) (lf 126458467762266) (lf 1204359) (lf 1204359)) (lf 133602945179827) (lf 1558296054712647706) (lf 3473729)) (node (lf 118208171548823) (lf 1414163272303001642) (lf 2007269) (lf 3539325)) (node (lf 8117414155484147122316) (lf 1745097) (lf 1990771) (lf 12482723875)) (node (lf 12416524455) (lf 925793) (lf 16980549853) (lf 126456320278586))) (node (node (node (lf 5033385995) (lf 15705350250) (lf 5033385995) (lf 5033385995)) (lf 12416622771) (lf 68725718605853) (lf 3162451)) (node (lf 48932092846103) (lf 68723839311931) (lf 66528037642281) (lf 15369175064)) (node (lf 106113677910169) (lf 127007486173319) (lf 68727597867093) (lf 16107044899)) (node (lf 102816082665643) (lf 5973385299) (lf 3162371) (lf 133053792796736))) (node (node (node (lf 5570256915) (lf 136355548954736) (lf 5570256915) (lf 5570256915)) (lf 101717107859607) (lf 139103322218701) (lf 3260771)) (node (lf 32437673615371) (lf 106115557138589) (lf 130307900334251) (lf 117658213859356)) (node (lf 10773348927599370633250) (lf 120410416455883) (lf 942183) (lf 15369355310)) (node (lf 12685025453) (lf 5839151127) (lf 3359007) (lf 16107044931))) (node (node (lf 954862087250813074) (lf 35737953443865) (lf 123709823844512) (lf 3457393)) (node (lf 981886983952621714) (lf 1597507) (lf 110016824868412175078228012) (lf 13087522846)) (node (lf 127005338443943) (lf 15906611405) (lf 16712114361) (lf 15369420854)) (node (lf 96768768655502) (lf 66526963769369) (lf 3408175) (lf 133054732320846)))) (node (node (node (node (lf 1597587) (lf 136354072559706) (lf 1597587) (lf 1597587)) (lf 133603213631667) (lf 121510733373595) (lf 3178821)) (node (lf 100615985488019) (lf 103916399648939) (lf 6913024039) (lf 10200834072)) (node (lf 157232243359766) (lf 1876181) (lf 134706483716307) (lf 1597603)) (node (lf 15637881001) (lf 120410953392339) (lf 1139544861982818492) (lf 136351925076026))) (node (node (node (lf 96217938911367) (lf 16643981413) (lf 96217938911367) (lf 96217938911367)) (lf 12685090997) (lf 68725987057693) (lf 3473755)) (node (lf 828750302635278484) (lf 68723839311925) (lf 132506789404841) (lf 133051108442136)) (node (lf 1008911880453079196) (lf 8486466154191170060422) (lf 136905641320661) (lf 16643981347)) (node (lf 837765199746654370) (lf 14832804051) (lf 3326211) (lf 13826023502))) (node (node (node (lf 12013707411) (lf 138555109113976) (lf 12013707411) (lf 12013707411)) (lf 101167352135830) (lf 139103053652125) (lf 3211625)) (node (lf 102815008792731) (lf 1581121) (lf 129758144512170) (lf 126454307012636)) (node (lf 1417385) (lf 981897982156300482) (lf 843831) (lf 133052584837166)) (node (lf 15906349229) (lf 118211661586583) (lf 3490079) (lf 16643981379))) (node (node (lf 17044108140563) (lf 106115288719541) (lf 106994141370980030466244642) (lf 3211639)) (node (lf 1279072875734867994) (lf 811075) (lf 139104127639757) (lf 123155906297886)) (node (lf 100617059360903) (lf 113813078204559) (lf 16712016089) (lf 133053121708086)) (node (lf 106114751783081) (lf 123709622509769) (lf 3162419) (lf 123159664394326)))) (node (node (node (node (lf 10134610055) (lf 126458870415456) (lf 10134610055) (lf 10134610055)) (lf 8929043885775664726162) (lf 120960977617050) (lf 3293509)) (node (lf 118208171532423) (lf 103366643826858) (lf 127008828350631) (lf 102264782405656)) (node (lf 87421577519247) (lf 118211393167559) (lf 134156727894226) (lf 14362632278)) (node (lf 58827026571307) (lf 133604958691475) (lf 2072769) (lf 113262583201856))) (node (node (node (lf 95668115988614) (lf 131956831289446) (lf 95668115988614) (lf 95668115988614)) (lf 1499191) (lf 123709890977949) (lf 3375457)) (node (lf 972878685320454292) (lf 106115557187757) (lf 9150634525732254580904) (lf 10940022812)) (node (lf 352291) (lf 127557845983430) (lf 134706483601589) (lf 102266258800686)) (node (lf 1417261) (lf 16443449557) (lf 3482023) (lf 14631329882))) (node (node (lf 14161207443) (lf 1515577) (lf 9298167940976811278492) (lf 3457387)) (node (lf 120409073885339) (lf 21475369020) (lf 129207784521898) (lf 136349911810076)) (node (lf 1876141) (lf 630859) (lf 8121131113) (lf 105565330604086)) (node (lf 20267261994) (lf 118761685827734) (lf 3309861) (lf 117661569302606))) (node (node (lf 47832447000599) (lf 106115288719513) (lf 8929278099347788546210) (lf 3539321)) (node (lf 121508719730843) (lf 1859779) (lf 8855504637150434525356) (lf 128653464518686)) (node (lf 6715398561535624495238) (lf 13893157006) (lf 1121530463204868280) (lf 12482797626)) (node (lf 132504104607913) (lf 119311441666201) (lf 3391803) (lf 128657222615126)))) (node (node (node (node (lf 13355901063) (lf 136354475212896) (lf 13355901063) (lf 13355901063)) (lf 7852171315) (lf 53332555817045) (lf 3342667)) (node (lf 7895918115861830975622) (lf 1548349) (lf 127558852591782) (lf 117657945423896)) (node (lf 87421510402190) (lf 118210990497927) (lf 133605831098546) (lf 15033720928)) (node (lf 58827831861259) (lf 133605361344659) (lf 1974497) (lf 15369502784))) (node (node (node (lf 1204243) (lf 131957099724906) (lf 1204243) (lf 1204243)) (lf 3691405351) (lf 121510733389981) (lf 3539297)) (node (lf 50029725442067) (lf 139100906021045) (lf 1630362445917470762) (lf 105563585773596)) (node (lf 1400995) (lf 58829174300683) (lf 991347) (lf 113261375242286)) (node (lf 11879686315) (lf 1761367) (lf 3424537) (lf 15435874371))) (node (node (lf 7748434236364146507923) (lf 66524816023607) (lf 193520556802136) (lf 3342701)) (node (lf 120409073868947) (lf 12953559217) (lf 68726792478765) (lf 100066161770526)) (node (lf 30239724216359) (lf 7315628109) (lf 8120901689) (lf 117659958689846)) (node (lf 97318524510351) (lf 66526963769431) (lf 3162411) (lf 15369617486))) (node (node (lf 100615582834835) (lf 136901614297241) (lf 958565) (lf 3391869)) (node (lf 6936696433977169445004) (lf 1646787) (lf 16175177961) (lf 138549069316126)) (node (lf 3825541159) (lf 7584096335) (lf 1711436585663037500) (lf 119859250413626)) (node (lf 32439284441139) (lf 9150593986187843240136) (lf 3350935) (lf 138552827412566))))) (node (node (node (node (node (lf 1335431) (lf 128657491050586) (lf 1335431) (lf 1335431)) (lf 133603213615283) (lf 1558296054712582170) (lf 3506497)) (node (lf 100615582834823) (lf 1414163272303001626) (lf 1892455) (lf 3383707)) (node (lf 1302559) (lf 1876169) (lf 7852679267) (lf 12483584058)) (node (lf 15637749927) (lf 1728595) (lf 16980549821) (lf 128655343566906))) (node (node (node (lf 5033517067) (lf 16107044965) (lf 5033517067) (lf 5033517067)) (lf 12685058227) (lf 68725987057749) (lf 3359063)) (node (lf 10330573028832560988180) (lf 68723570860085) (lf 13282196222757368004648) (lf 126454038577176)) (node (lf 123705863954585) (lf 127008023044231) (lf 68727597867061) (lf 16107462768)) (node (lf 129204361732267) (lf 5704933397) (lf 3187075) (lf 136352327729216))) (node (node (node (lf 5570453523) (lf 138554572243056) (lf 5570453523) (lf 5570453523)) (lf 100617327796375) (lf 123709890863261) (lf 3309923)) (node (lf 50029859659787) (lf 106115557073053) (lf 130307900137643) (lf 119857237147676)) (node (lf 1384611) (lf 129206509478091) (lf 942167) (lf 126455514972206)) (node (lf 11879686285) (lf 12617969311018801217558) (lf 3408159) (lf 16107724912))) (node (node (lf 954862087519248530) (lf 66524816023593) (lf 1859683) (lf 3482023)) (node (lf 1286173) (lf 581699) (lf 139104396091627) (lf 113260301500446)) (node (lf 100616656707719) (lf 1062970472097464460) (lf 136905641238745) (lf 126456051843126)) (node (lf 96218677297294) (lf 123709622509781) (lf 3457327) (lf 136353267253326)))) (node (node (node (node (lf 106663500726406) (lf 138553095848026) (lf 106663500726406) (lf 106663500726406)) (lf 133602945163411) (lf 120410684874907) (lf 3195205)) (node (lf 118208171532435) (lf 103916399648923) (lf 128108608643271) (lf 10939990040)) (node (lf 19193389082) (lf 1026937276964864194) (lf 134706483716275) (lf 13825064995)) (node (lf 1044936280432255142) (lf 133605092925651) (lf 2072825) (lf 138550948364346))) (node (node (node (lf 113810124955783) (lf 16644874360) (lf 113810124955783) (lf 113810124955783)) (lf 16443187381) (lf 123709890978005) (lf 3490139)) (node (lf 7969822190145161576596) (lf 68723839311917) (lf 136904835915977) (lf 136349643374616)) (node (lf 1008911880453079192) (lf 14564270279) (lf 136905641320629) (lf 16644333688)) (node (lf 1053937981860438178) (lf 16443416787) (lf 3350935) (lf 14362001475))) (node (node (lf 14161191059) (lf 828762948696850582) (lf 9298167940976811344076) (lf 3342697)) (node (lf 120407194837147) (lf 175926223011896) (lf 1062978719843958954) (lf 128653330300956)) (node (lf 1482921) (lf 1053955576194228418) (lf 712759) (lf 136351119769646)) (node (lf 15906218125) (lf 118761685926086) (lf 3522847) (lf 16644595832))) (node (node (lf 17044108140551) (lf 101717107974297) (lf 133606435250403) (lf 3252619)) (node (lf 121506840682651) (lf 1630403) (lf 139104127639725) (lf 10604027934)) (node (lf 127005875364007) (lf 13893189830) (lf 16712016057) (lf 136351656640566)) (node (lf 132503030849705) (lf 136904298930391) (lf 3277107) (lf 14362124374)))) (node (node (node (node (lf 11208351879) (lf 128657893703776) (lf 11208351879) (lf 11208351879)) (lf 8929061900174174208146) (lf 120960977551514) (lf 3342661)) (node (lf 118209782210711) (lf 103366643826842) (lf 127558852821190) (lf 105563317338136)) (node (lf 87971601793174) (lf 127007486189767) (lf 134156727894194) (lf 14630469667)) (node (lf 58827831877675) (lf 133605361377491) (lf 2040049) (lf 117660629778496))) (node (node (node (lf 113260302033030) (lf 133056342933606) (lf 113260302033030) (lf 113260302033030)) (lf 3825655859) (lf 139103053766869) (lf 3408225)) (node (lf 1269787) (lf 106115557187741) (lf 9150666052578913616040) (lf 95667980976156)) (node (lf 417827) (lf 1663051) (lf 9150688575524852891828) (lf 105564793733166)) (node (lf 4094009387) (lf 14564368533) (lf 3514795) (lf 15033172035))) (node (node (lf 12013756563) (lf 35737953558581) (lf 9298154428528259072156) (lf 3539307)) (node (lf 102815008776339) (lf 21475369016) (lf 1941613) (lf 138548935098396)) (node (lf 1876149) (lf 6241755211) (lf 8121131097) (lf 12214362166)) (node (lf 20267261990) (lf 118211594469526) (lf 3326245) (lf 119860592590926))) (node (node (lf 47830836371463) (lf 136902151184567) (lf 827491) (lf 3187075)) (node (lf 103914654638229) (lf 630851) (lf 9298240007367613317292) (lf 131951999451166)) (node (lf 8486285992611741450374) (lf 113813011087502) (lf 2072701) (lf 13087752250)) (node (lf 1080961229026328744) (lf 136903762043033) (lf 3473723) (lf 131955757547606)))) (node (node (node (node (lf 13356032135) (lf 138553498501216) (lf 13356032135) (lf 13356032135)) (lf 4094107701) (lf 68725987057755) (lf 3408207)) (node (lf 7896026202252887867526) (lf 35738222026805) (lf 127008761233574) (lf 119856968712216)) (node (lf 88521357631641) (lf 127007083520135) (lf 2007157) (lf 15435874339)) (node (lf 90067113590792198824411146) (lf 8043744303020015894674) (lf 1974465) (lf 126456722931776))) (node (node (node (lf 1812127763) (lf 136355146301546) (lf 1812127763) (lf 1812127763)) (lf 3691307031) (lf 139103053766813) (lf 3162467)) (node (lf 50031738724379) (lf 103916399599773) (lf 1630362445917274154) (lf 10469531676)) (node (lf 1466531) (lf 99739700883462732043010058) (lf 991335) (lf 117659421818926)) (node (lf 12684992683) (lf 5973401683) (lf 3375389) (lf 15436636262))) (node (node (lf 15944596496403) (lf 66524279136281) (lf 15101305049) (lf 3285391)) (node (lf 837756402579759250) (lf 12953526449) (lf 68727060930637) (lf 102265185058846)) (node (lf 56628540203047) (lf 14832738507) (lf 13872496542763149099064) (lf 119858981978166)) (node (lf 96218744414351) (lf 53332287348761) (lf 3309867) (lf 126457662455886))) (node (node (lf 118207768879251) (lf 9150449853405433594024) (lf 1876195) (lf 3416479)) (node (lf 8117288054694580748428) (lf 1679555) (lf 16175177905) (lf 11678277678)) (node (lf 7046766631) (lf 794703) (lf 1711436585662906428) (lf 123157785346106)) (node (lf 92487031301390908245950482) (lf 9150593986187708924056) (lf 3375425) (lf 123159932829786))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1392427c397079d 0xdf43f344e588f6 0x3a428c845103a 0xf541cd88538112) (w 0xd1c1878315079e 0x215e2a6876e90ab 0x1a1c2e248599072 0x43442ec5ff10b7)) (q (w 0xc8c03f800e90bf 0xd1c265850d07a2 0x12142988315061e 0xd9a430c3d90b06) (w 0xf9435348638382 0x219e34385fe90cb 0x1aaa434c85d05a9 0x21ae422881907ca))) (q (q (w 0x432436c091001d 0x1bec3c6886f8192 0xd41b94871901a 0x205429f881c90e7) (w 0x18262dc860890eb 0x14fc353487785ae 0x21d442c83e510f3 0x20e4432881490b3)) (q (w 0xb5c2db860690cb 0x24442c487b8b9a 0x14341e88861001e 0xc8c18783470996) (w 0x163c2428321062a 0xf6429885830b26 0x21c405b829690b3 0x17fc2dd85c5021a)))) (q (q (q (w 0x1bec357825b05ae 0x541ba45c58ede 0xf541cd800f10c3 0xf6442c8871879e) (w 0x21f6064877e90b3 0x125a33ac5b90ce9 0xccc438487f88de 0xf5c03f885290e3)) (q (w 0x22061fa830e90a7 0x1434265834710aa 0x14c42c1848510a6 0x215634385e290a7) (w 0x7542af84a30e8d 0x16ec2d985e30ce2 0x9a416b85ff0c06 0x1c42e245b390f2))) (q (q (w 0x16cc3b786fb0d5e 0x211429f88348b67 0x5c12985b30b8b 0xdd41e58031005e) (w 0x144400783350a3e 0x161c2c8858f0736 0x21c424b834b10b2 0x12142988347061e)) (q (w 0x13340c8885306de 0x5400745b38b06 0xf5c28e837500a6 0x216c31a45b38b66) (w 0x215a338c1110c07 0x14fc42248538a7e 0x20e42a1876690af 0x3c048885390a6))))) (q (q (q (q (w 0x14341eb8375002a 0x14362c785b308de 0x20d22d9c6870be5 0xe1437b45f3870a) (w 0x21c62c7885290b3 0x15343b548838642 0x5640d38176910b 0x21b4129824d030a)) (q (w 0x134419183211106 0xc5418783470b06 0x14fc40a486d890a 0x132c287886c9107) (w 0x143418a830f068e 0x14cc2988583090a 0x4f40a084cc8a1b 0x5d4107800e90db))) (q (q (w 0xdd40d38017110f 0x127c24b818702b2 0x222629f87f3062e 0x13342c787fb0a66) (w 0xd1c187886d0a1a 0x121429885830996 0x17ac33a855e9117 0x5d412681d904aa)) (q (w 0x12840ac81a70e7e 0x127c24b815b030e 0x64428f8485062e 0x19d629f87f28abf) (w 0xe7c00280550abe 0x1fec299888b0a3a 0xd1c18784cd0b1e 0x132c1a584850a62)))) (q (q (q (w 0x157e2c1886d0a1a 0xb5c445c8670bc5 0x69c12a873f03b2 0x56c0c381590162) (w 0x1fcc18b849f092e 0xe7c02780550a7e 0x6442c787fb0a66 0x14c41a3830f099a)) (q (w 0x1434265834b090a 0x1472058c58310da 0xf9434e80b11112 0xd1c187855f07b2) (w 0x14c424284cb099a 0x1fb42c787fb0a66 0x160c436850d0b26 0x157e1a584108163))) (q (q (w 0x1fec058846f0ce9 0x160c436858f0a1a 0xbc417a84ca8163 0x932058c5830162) (w 0xc841b7450d84aa 0x21b60c384b68ceb 0x20f42c98385102d 0x1982058c5910162)) (q (w 0x83c12648898d0e 0x1254129488d80fa 0x173a447c20f0a3a 0x6ac0f345cf8b72) (w 0x224e1c2881c9123 0x164c2c8858f108a 0x225e106824c912b 0xdd244cc8550cc1)))))) (q (q (q (q (q (w 0x150444a489b802e 0x108436840b18162 0x178c0ea48959012 0x199c2e5489d8b76) (w 0xa8c368489f8bce 0x46c02881189143 0x84406b82969147 0x1dfc1c28788914b)) (q (w 0x22a62a08844914f 0x150440e48ab870a 0x22be0ad8252915b 0x1644458c3850f45) (w 0x164c2ca80b10f36 0x22ce04483d48163 0x22d629f85410fe5 0x22d441c854b0ff5))) (q (q (w 0x22de06c8414916b 0x1cfa45cc0c9021d 0x22f63a788bb8a82 0x22fe2a0854f0edd) (w 0x22fc3fd85430eb9 0x12740c6824a9183 0x6640ea48c382d2 0x231e0b8849c918b)) (q (w 0x232609f8211001d 0x14fc405846f1009 0x19dc2f648cb8a7a 0x5140ff85d10bdb) (w 0x233e04b811c919b 0xe3c1e883b50a29 0x234e15282d091a3 0x15f246ac22f0a75)))) (q (q (q (w 0x13ea46bc527054e 0x1c408848d9894a 0x2376112821291b7 0x46a46fc5b30bfd) (w 0x5bc24c48e18252 0x2396295851891c7 0xb54473c85d0221 0x23ae042811a91d3)) (q (w 0x3a476c0330231 0x1d6a477c7b10e2a 0x18e2478c7330066 0x23ce30386398c76) (w 0x180247ac6670c41 0xb5447bc67d0cfe 0x23ee343862891f3 0x16dc2fc48fd8c6a))) (q (q (w 0x240633f85f491ff 0x23fc31749038b8e 0x1ed438c800e91ff 0x241647d867a8e33) (w 0x241e39887d3001d 0x1c263c98709001d 0x1c7638e87b9001d 0x1c1e3bb8707001d)) (q (w 0x175c17d85af0c2d 0x1114220830e9213 0x22061f588808883 0x75c2f3c5b50bcd) (w 0x178c0eb490b8c0a 0x3406f45e38b76 0xbc41798410921b 0x24460fd8286921f))))) (q (q (q (q (w 0x244e3fe85411099 0x24563f385430eb5 0x245e3cb854f0ea9 0x246636e854f0dd1) (w 0x1c0e3ac8703001d 0x1fea2f5c5b90bd5 0x246e3cb875d04ba 0x94a48ec54f0ee1)) (q (w 0x10ec187491f82de 0x1d741ee876e9243 0x19fc33e49238ec2 0x16de2db85cc924b) (w 0x174a2e6c8670c4d 0x174e0a285f10cf2 0x5622f8c8ad0fd9 0xbea313c7f10e2a))) (q (q (w 0x1cc40ac47158c1a 0x15043c647319062 0x150437d48678ef6 0xfec46048ad8dd2) (w 0x150c37d43fb87e2 0x16bc2eb49278dba 0x15c00745af828a 0x24a603d81168baf)) (q (w 0x121428b492b81ae 0xb52497c47f125b 0x36c08e493191e6 0x24d61cc83d09267) (w 0x24de09d813f04a5 0x24e606d80d70e31 0xf5a49dc1ab03c1 0x134249ec2ef05e6)))) (q (q (q (w 0xcc08e493f8356 0x1e9c29e87a49283 0x1d542a187a69287 0x1d842a1881c928b) (w 0x1e5c2a387a4928f 0x252e23784cc9293 0x18aa4a6c90b05a9 0x11bc28e494f8cfe)) (q (w 0x254e190837492a3 0x12724aac8f50b95 0xdd24abc165095a 0xbbc1964959806a) (w 0x20bc2a087f092b7 0x257e0b7849c92bb 0x1b5a4b0c16f03cd 0x1b324b1c2a50546))) (q (q (w 0x1e2a4b2c7850546 0x1d424b3c6d30546 0x127a4b4c6b70562 0x4424b5c2ef05ea) (w 0x174c135496d90f6 0x1cec007426b905a 0x24dc00745d38dfe 0x1c440074937927a)) (q (w 0x8a403347118f5a 0x1b2405d87fe80cf 0x11fc24285148453 0x75c44f811092df) (w 0x69c27884ce92e3 0x4ec0bb44cf868e 0x152c2a287f882ef 0x1bcc05c86cc92e7))))))) (q (q (q (q (q (q (w 0x80414a49758f0a 0x82c12649778566 0x19924bdc07d12f3 0xf743a7497d8b6a) (w 0x10943ff497f8e7e 0x19424c0c6c9103e 0xc941ba46878d0e 0xaac0cc82889307)) (q (w 0x261e48582d6930b 0x194244cc89909f5 0x194625e84fb1112 0xdd2444c32306e9) (w 0x262e19189898062 0x2636042811f022d 0x9fe0a6815304fd 0xdba4c7c3230041))) (q (q (w 0xb4a4c8c2ef05e2 0x1a1c33d499391ee 0x265e1c287f6932b 0xa5a4ccc01d06e9) (w 0xa1a4cdc225045a 0x16924cec2d311be 0x51400185d10cee 0x66e0ca819b133f)) (q (w 0x7624d0c5210df5 0x17fc16a49a38bca 0x26864d086fc934b 0xb524d3c2b105a9) (w 0xa4d4c1d51116 0x268a2d2c5a70b4a 0x198a2d3c5f50b62 0x7c1ba45b1924a)))) (q (q (q (w 0x26ae0de81b09347 0x17d44d6c67f0bc9 0x26c615282d4935f 0x79a4d9c8f90afd) (w 0x97435749b59346 0x237c14449b784b6 0x1e340cc874e91bf 0x1ccc12e87369373)) (q (w 0x26f606d84149377 0x11ca2dcc5b90bf5 0x19ea239c14108fe 0xbc08d45fb8b66) (w 0x64426b84cc937f 0xd2c1bb49c18afa 0x27161c088189387 0x13324e3c3850fc5))) (q (q (w 0x16d430244e789ce 0x263e0c1898e8b6b 0x16d616b85b50cc9 0x1b82332c3850d55) (w 0x9743e749c984ba 0x10dc49049cb8f26 0x27364e387d89243 0x10524e7c89903a9)) (q (w 0x199c32a49d181ba 0x78a2fbc5f713a7 0x78a4eac1bf038a 0x66425f49d78306) (w 0x12fc2fb828893b3 0x276e33f86528bef 0x210a329c9ad0ca5 0xbcc20c49ad870a))))) (q (q (q (q (w 0x19dc31249dd85e2 0x19dc30c46258c1a 0x186617d833f0c1a 0x277e01780330ba5) (w 0x16024f0c34b0831 0x97c3d349e389b2 0xfb418a83d484bf 0x279e117828093cb)) (q (w 0x10624f4c3810f45 0x22640eb49eb872e 0x27b623181169133 0x27be0bb81850499) (w 0xc3a4f8c431082d 0x10c420849f38862 0x27de15586bc93eb 0x27e600d801f07ad))) (q (q (w 0xdc24fdc3b3061d 0x1c224fec017003e 0xf524ffc795005e 0xcbc1e84a01803e) (w 0x281606c811c9407 0xc3a503c15303f1 0xf5a504c3e707da 0x5341404a0b8646)) (q (w 0x283e1d6830e941b 0x1e54508c59d13d1 0x285621789f29427 0x187a50bc34506e1) (w 0xdc22fac5f50cfe 0x5d424c461f802a 0x286e2f381d49433 0x5da50ec03306ed)))) (q (q (q (w 0x27bc1294a1f830a 0x1a64347800e9443 0x16ec33d85808d1f 0x162c119853a8b77) (w 0x51e0a3800e8b17 0x94a511c3811011 0x83414d4a25841a 0x24264848144944f)) (q (w 0x1172238c47f08e1 0xc2422a49319262 0xe5c1e8445388a6 0x28a61c0874a88ab) (w 0x1452459c8811165 0xe4c20a8a2b8772 0x24ae093892a945b 0xf5a517c34b06dd))) (q (q (w 0x180c22e4a039406 0x10641af84149463 0x28d6039810c9467 0x171a51bc20d0a39) (w 0xfbc1e84a398cfe 0x28f61a784109477 0x14da51fc2b105a5 0x18a229bc22b0a22)) (q (w 0x12ea2ddc4030b76 0xf0422e462989b2 0x28e651c862a9483 0x290e064840710de) (w 0x101a522c26905ad 0x18b2523c33b0176 0x100c32ac6550cce 0x292e19d8a498982)))))) (q (q (q (q (q (w 0x293611582330529 0x2072527c0b90219 0xf5a528c81f0b1e 0x107c2034a538642) (w 0x295e058851894ab 0xb2a4ebc9d703cd 0x256252cc5a10b26 0x117252dc375002e)) (q (w 0x297620288fd91fa 0x145a52fc4ed0995 0x33c08c4a61841a 0x56427584b694c7) (w 0x1262532c5350a5a 0x29a60b48a67895a 0x117230bc61705f5 0x19f433f8a6b8c6e))) (q (q (w 0x1d4420f857b0cfb 0x942536c51f0a62 0x299a537c16704f2 0x299e0ac84f702d6) (w 0x125c538c01f0931 0x14c4533814d14ca 0xc2423785150a6a 0x13dc0a684b294cf)) (q (w 0x90c2ba85970b1e 0x14b41f4851907a2 0x14fc3a34a738612 0x1a4253bc74f14eb) (w 0x29cc53b4a798116 0x15343994a738e8a 0x23dc2c04a7b8e8e 0x29ce5398a7a91ef)))) (q (q (q (w 0xdba53dc5930ea1 0xcb639d8a73065a 0xfa4539c53f0e9d 0x1d2a53ec747079e) (w 0x16643a14a7f870a 0x2a0e2a5873e9503 0x1d2a542c54b0e8d 0x2a0a543c3810b3a)) (q (w 0xcb439d832b14fa 0x180c086432d8e8e 0x199c310836a94fb 0x14542968a728c43) (w 0xcb619687470986 0x130e31e8609147d 0xf42333c37d0e79 0x1d3c39983e90132))) (q (q (w 0xf42544c53f0a9a 0x1d1a545c3cf003a 0x1d1c1968a831512 0xdcc00c836e865b) (w 0x2a362cb8a7e9513 0x187a547ca870e79 0x117230fca0b0646 0xaac14344c38986)) (q (w 0x2a4e14981ac9523 0x12640b485430e65 0x1d2c2758159095a 0x2a563a286ff06fa) (w 0x299424c824702e9 0x167427b4a9788de 0x2a543a18a97029a 0xf3c1e883210e7a))))) (q (q (q (q (w 0x1bfc3a28a670612 0x1d3c28e83b50a6a 0x11bc28a85310a5a 0x221c24c4a95865a) (w 0x221e237814d14ca 0x16743a1897f14d9 0x1d0454a888709ee 0x299c18484d70e76)) (q (w 0x14b428e86ff0e8a 0xcb423785150a62 0x221c2eb8a2c910f 0xcb42378a670a3a) (w 0xcb639d87450dfe 0x175e545832b079d 0xcb418784e914fd 0x29ca443c7450e76))) (q (q (w 0x1d0c4bfc7470b32 0x6c0bb4887910e 0x299e125824d14cb 0x92c126814f14c9) (w 0x7c46481ac94cb 0x14ec25884970932 0x147426a822b02b2 0x13c4443846f0a2a)) (q (w 0xcb4187836109da 0xcb639d87450dfe 0x221e3a583850e85 0x13a4187838f1505) (w 0xcb439d8745110e 0x1e40864a6d8e8e 0x29b62cc8a6c94e7 0xbec31f86770c19)))) (q (q (q (w 0x29b65368a768c1b 0x199a541c18904a1 0xe3c18783610cea 0x29b4196873b0e8a) (w 0x2a5e02a824c952b 0xebc2888565073e 0x70c19b84d49533 0xc2415284f70b76)) (q (w 0x16c106839f0e6a 0x166c39b8a990a2e 0x1cec3a28401083e 0x153c399838709ae) (w 0x94a54cc5770e7e 0x5cc106849f003a 0x13c426a800f035a 0xe4c1ce830f06c2))) (q (q (w 0x163c3a84a9b88de 0x1ccc54d87411532 0x1bfc54a873f0a9e 0x11bc196873b0e8a) (w 0x135254ac74b14da 0xd842788a99835a 0x2a545404a9b861e 0x2a760b48498952b)) (q (w 0x81428b4a9f8962 0x2a4c20b4aa18a5e 0xd841b284f109aa 0x2a4e2378393061e) (w 0x100a308c61105f5 0x7c00748fd91fa 0x53425b84970932 0x126400f83289547)))))))) (q (q (q (q (q (q (q (w 0xc9424f4aa5892e 0x125c436849e954f 0x2aa62ac857c90db 0xc9c0074aab85a6) (w 0xcb439d86ff0736 0x2abe1198296955b 0x16402d85170a76 0xc3c1cf8a9b09da)) (q (w 0x1004196873b0dfe 0x1d14237886d155a 0x13da54dca9514da 0xc241ca8aa30b26) (w 0xcb439d86ff1536 0x1d142378a7f0e86 0x29c254dca9514da 0x14ec0a7800f096e))) (q (q (w 0xc3c54984ed0a2e 0x2a6c3a08393073a 0x1d1437f8a9510da 0x29b4237832d0e76) (w 0xc9444d849e94e3 0x2a62549c46f001e 0x12b40ac8207069a 0x2a4a54ac46f154a)) (q (w 0x145c54a873b0dfe 0xe541c9838f075e 0x29c427584e9061e 0xcb439d87450dfe) (w 0x942196ca6d08de 0x199c3a54a6d84ee 0x29c653f8a808ccf 0x12ca4fac34913e9)))) (q (q (q (w 0x81428c44b3830e 0x3242034a7f8a5e 0xf5c04583fe9503 0x185417d4a93879e) (w 0x2a561a484108c2b 0x145428e822b0a75 0x165c5388a769533 0x189417d4a7194ee)) (q (w 0x18be31d862e8c4b 0x132a31dc3e70bad 0x56c1254a77869a 0x26ec1348a789537) (w 0xbc1ba49bb8e6e 0x53425b8aa494f3 0xa4c00781ad1516 0x2a8e1a6841500ae))) (q (q (w 0x83c0a684b71431 0xc94464800f035a 0xee4296886d1546 0x147428a8309076a) (w 0x1cec3a286ff0b3a 0x164c2cc8a989433 0x11bc26587451432 0x28661968a711296)) (q (w 0x15c0078a8b1179 0x147439d86ff145a 0xd3428a852d076a 0xf3a37fc3090e76) (w 0x2a9645e8aa38642 0x14541da852d0dfe 0x29c4196846f0996 0x2ab62fd857e8dff))))) (q (q (q (q (w 0x199c2c885971531 0x1d0c37f830f068e 0x132c39d87451432 0x199e1968a7108de) (w 0x19fc37fc5c7021d 0x7c129462b8c56 0x29c612d82d69433 0x19a239c2f508e5)) (q (w 0x5042384067809a 0x85e09f821688e3 0xe7a0bac13b02e9 0x121429c439f85e6) (w 0x11d60a084748a73 0x852194c2ef0651 0xbcc1d14215827e 0x6b609e81ac8747))) (q (q (w 0x6ba0d8c13d0361 0xbc41a641af827a 0xe8617983a0869b 0xcaa0bcc13b02f1) (w 0x4fc109432b85de 0x235624288d48427 0x6ca29dc4850a75 0xbc41a841b3827a)) (q (w 0x13d624184f486a3 0xd4a1a7c2f1069d 0x120425b435385e2 0x13de24184f6896f) (w 0x12d2279c48309e5 0x4fc46e44b58902 0x26ae09e89aa91bb 0x162a29bc4850a6d)))) (q (q (q (w 0x4d40d0458b8772 0xd0e17483428343 0xcfa1a0c2e90681 0x4d40d1433f85d2) (w 0x129e23c84a68347 0x7fa294c47d0a51 0x11ec27141ff826e 0xe2e175838a89c7)) (q (w 0x5820cfc135033d 0x4e423541618266 0x11a609c846888d7 0x29ba236c13908d9) (w 0x4dc4664a6f810e 0x9ae396826a826f 0xa0cdc1350335 0x16b400145ab8b56))) (q (q (w 0xe2d480028b5b 0x5122d4c5d10289 0x183c17d41458baa 0xbee30982fa8ba3) (w 0x17022a8c66d0aa1 0x19cc2de45c18cfe 0x170e30585c28b7b 0x17622eac6770c7d)) (q (w 0x19dc2ee45d98cee 0x182e33c86408bbb 0x190a2e8c6790ba1 0x19bc001460f8cde) (w 0x184633786108007 0xbea309c65f0c89 0x18cc2d542fb8cbe 0x185631986148b57)))))) (q (q (q (q (q (w 0x16b22f0c5fd0bc1 0x4ec00745ad8bfa 0x52e0a5800e8277 0x3a0a0c141001d) (w 0x4fc007413d827a 0x5260a4800e827f 0x3a2fec70b001d 0x1c8400746338db2)) (q (w 0x1906395800e8c7f 0x3a321c727001d 0x1cbc00746458d6a 0x3e391800e8cbf) (w 0x562003c00702b1 0x1c340ac400b8016 0x11ae176846a82b3 0x11b2234c2ed08d1))) (q (q (w 0x11dc235446d85da 0x11a623b846888d7 0x11c2236c47708d9 0x11fc23a447785ea) (w 0x14de1d7853688eb 0x5022c5c4850b15 0xb942fe414185ea 0x5663dd81588bfb)) (q (w 0x18fa319c6e50c65 0x1f2c320463f8f7e 0x190e3e386428c83 0x197a322c6c10c89) (w 0x1f0c007465f8f9e 0x19b630482d4801f 0x1674192859910d9 0xe4c1ca834d027a)))) (q (q (q (w 0x5cc109466f861e 0x4fc193839e8ce7 0x7c09d467780b6 0xa5c24c80590cf3) (w 0x54c11984b7035a 0x19dc28b853b029e 0x164c2ce859910da 0x1cec33783090692)) (q (w 0x132c4a586670e8a 0x19be4bf832d08de 0x237233fc0bf1521 0x1c09f46b58486) (w 0x1c2e15182d28db3 0x3b2386c269147d 0x15451045c38b86 0x6fc0d74721800a))) (q (q (w 0x164391c29b052e 0x1cae4ef83748e4f 0x1472397c3ad1455 0x18b23ddc517075e) (w 0x255408746218c42 0x43c36d47bf86d6 0x23361a8836e8f87 0x2a9246ec2af0b5d)) (q (w 0xf9c45e4a2b8b32 0x22f2515c5991456 0x25fc5478a2b071e 0x166439d8745061e) (w 0x160448284069457 0x2a3e1558425017e 0x2a46049808d0281 0x291a552c4a51211))))) (q (q (q (q (w 0x23e42c04ab1884a 0x23e635b8969084a 0x2ace1af86751179 0x22f44dd838714a5) (w 0x182447d8a3f080a 0x2ec2c086850cf6 0x15dc35b8969084a 0x12724b4c74f0e6e)) (q (w 0x13ec19084a114b6 0xb5c302897d117a 0x25a4095869104d2 0x4ae3a787370db6) (w 0x1194095812311f1 0x1cdc3a584d91566 0x1cf42d0859d0b32 0x1d24515897f150e))) (q (q (w 0xe7a095c5770cde 0x16c1cf446580aa 0x25a6233851c91f3 0x1a422d8c5b10af9) (w 0x182445e83f10e1a 0x109415885810d0a 0x16643a785a10e6e 0xcec33a873c8e1b)) (q (w 0x147c53049bb866e 0x150c2be84670e66 0x180434389250c52 0x2a1e26c82d30bfe) (w 0x6bc1a981c310c5 0x2a1c14e820d052a 0x43a431c7490802 0xb4c543c5ff10b6)))) (q (q (q (w 0x1cd4559c0c9054a 0x1d2c2a1873310c6 0x1d244dd874f04d2 0x23c2e9486386d2) (w 0x2ade4f68095156b 0xe1c31486550811 0x25443683d708ce 0x2dc06585d3064e)) (q (w 0x16643a58745156e 0x19bc3a4897f1376 0xa7405b81028cab 0x18242e782d3021e) (w 0x21b423386290cae 0x1cf433a832106c6 0x26ec32a86db10c6 0x22f41f8869104d2))) (q (q (w 0x1cdc3a7870d0d6e 0x16842cc846308be 0x4ac515897f0e8a 0x19bc3a4874b09b2) (w 0x19561c385188257 0x38a095c59d0255 0xe1c4b4470d800a 0x4ac53d486383f6)) (q (w 0x83c046824c8257 0x14360fd850c92d3 0x1adc15280d50e69 0x1cd61348a3f05a6) (w 0x1a441f8808b07a1 0x150c30487330e6a 0xcdc23384bb0cae 0xe5c51984111532))))))) (q (q (q (q (q (q (w 0x1d443a584d9117a 0x16842c9859d0e6e 0x19bc3a487450e9e 0x4ac3a084310612) (w 0xf5a095c5991456 0xc9c1eb466f8736 0x1cd631784048d23 0x16ea4bfc53d0e9d)) (q (w 0x10124ddc4d90676 0x21741694a2b9472 0x17362e682d694f7 0x148421282b11365) (w 0x2ade0e184f69367 0x2aee2658ab989aa 0x4ea55ec06b07a9 0x185432d4abf802e))) (q (q (w 0x2a242e94ac189c6 0x17fc5224ac3881e 0x23ae09388ea948b 0x2422562c0930235) (w 0x105a26fc4e109be 0x2aea563c337016e 0xe1c1e84abb8696 0x2ec21284049593)) (q (w 0x1c8602d87209597 0x1852566c01907ad 0x18941c544238846 0x189619d84028717) (w 0xc3a567c08507a1 0x100a568c44b089a 0xcdc2014ad3870e 0x199c23783870996)))) (q (q (q (w 0x2b5e31c845c95ab 0x125a56cc4d90af5 0x11bc56dc31b0956 0x2a62196c32d15bb) (w 0x11bc2654adf88de 0x14c41c7851495c3 0x1836306846a95c7 0x145a572c08b07a9)) (q (w 0xd841a74ae78a66 0x2bae06985d295d3 0x2bb627483490995 0x1a42577c2af05a9) (w 0xd5c25d46918132 0x16bc327435786ba 0x2bce18d83ce95e3 0x117257ac67d0afd))) (q (q (w 0x2be61698af791e6 0x127a57dc06b0221 0x174c57ec173063e 0x127c198849895ff) (w 0x2c0e15c82989603 0x2992582c0790221 0x24c2532c53b11aa 0x35414b4b078546)) (q (w 0x2c2e119853a9613 0x29da586c42d08b9 0x29de2378ae106be 0x852587c32707a9) (w 0x2c4614d8299044e 0x2c4e044807f0ba5 0xe8620b80590741 0x244258ac0570499))))) (q (q (q (q (w 0x105428c8b17816e 0x2c6e13388d29633 0x2c761bf859d0e85 0x28a2393c05b0e4d) (w 0x99c1684a29963a 0x15fc293852509be 0x6a427b4b1d8b02 0x92a58fc4d50996)) (q (w 0x28ac0864b21841a 0x2c8e12a82d29457 0x10f4592c439061d 0x13541b28ab6964f) (w 0x2545874ab78996 0x2cae18e83d49653 0x126424b801f02e9 0x9441128216965b))) (q (q (w 0x24c0b98b2f84a6 0x2cce27484ca9663 0xfa61f983e9061d 0x2c3a1f9c4af092d) (w 0xe842084b358132 0x2cde06984148743 0x85252fc34914bd 0x2ce614a829900ae)) (q (w 0x67e2d485dd033d 0x9422eec20b04a5 0xa944984b3b8922 0x2cee2b98b3a967b) (w 0x147259fc9930afd 0xe1c47e4b41873a 0x2d1643b863c9687 0x10425a3c0710219)))) (q (q (q (w 0xa5a5a4c36506c2 0x81c28c4b4b841a 0x23e428b4b4d8a5e 0x83453348f98a2a) (w 0x101443b8630969f 0x11b42ea85a896a3 0x2d561a3836e96a7 0xe825abc33706dd)) (q (w 0xe8655d8ab70612 0x157a5acc321092d 0xd1433a4b5b8756 0x1f0e4ef87c296bb) (w 0x6b24efc347061d 0x2ad436d4b5f8386 0xc8c43083d4956b 0xee41d7855e96c3))) (q (q (w 0x2d965b085d296c7 0xe82546ca8d0e85 0x2c9c20b43a18696 0x540888ab496cf) (w 0x1541ea4ab580d6 0x2d96551832116ca 0xdba5adc3b316b5 0xd2c33a4b69862e)) (q (w 0x14de29b858c96d7 0x2b0a599c3471665 0xd2c2af841700b2 0xe340488a529587) (w 0x5c18785d302ea 0x19d41ba8333068a 0xc843a2873b16ca 0x2a344bf4b6d830e)))))) (q (q (q (q (q (w 0xc142284b6f8e9a 0x2dce1ca830e96e3 0x14a25bac4a109f5 0x27ea294c6150cd6) (w 0x2bac22c466b86be 0x187c20c8303060a 0xe5c1a586670abe 0x88c1d485288ccf)) (q (w 0xe6c04883d08447 0x2dde296851495d7 0x88c2bd4b79871e 0x37420c42238b02) (w 0x28c445c4b7b873a 0x2dfe1cd83d096fb 0x19d23a7ca8d0e9d 0x2d0c5294a8d86a2))) (q (q (w 0xcdc1a28b130e82 0xffc53a83d90cea 0x1cf43a183030612 0x2c4e3a785531452) (w 0xcb456e8ad50e81 0x2ad4529432d8cce 0xdd41968a8d072e 0x173c47d8a750642)) (q (w 0x2c4c22e863d0c6a 0x1cf44438b6f0e86 0xcb61ec874f1452 0xff6181830907f9) (w 0x140a333c07910dd 0x22f255ac58109ae 0xcb63a78553065a 0x2b5618183151199)))) (q (q (q (w 0x28a439e8b6514e9 0x2c4e108829a94eb 0x1d3c1968a751175 0x283a196c8870b22) (w 0x7ec28b474f86be 0x2d645b6849e9177 0x106c5614a0f8642 0xcb420f874114eb)) (q (w 0x2b0e514873d0e86 0x11d42a28a0f0e8d 0x28a439e873b1586 0x1d0c196841f0e82) (w 0xdda507c7510e9a 0x151c39f4ac3864a 0xcb2507c74d141e 0x29d6514873d14ea))) (q (q (w 0x282a0cec19d0981 0x34c2e9832310c2 0x1adc20d8397082a 0x283c514873d085a) (w 0xcb43a8841f0e82 0x29d43a04b438e86 0x1d0c1968751083e 0xe7457f830e94eb)) (q (w 0x105c20a8a2d068a 0x2a9a57fc7450e76 0x34c2e98b6582e6 0x5cc24e4aff95fe) (w 0xc3c2e984af0632 0x10541a28393073a 0xc663a2873b082e 0x195c2e787c306e9))))) (q (q (q (q (w 0x2a2239dca290e7a 0xc9439d8629066e 0xc6405b80d30ba6 0x1d1c3998aff08ce) (w 0x106c45e854b0a9e 0x107c3a0842d0d6e 0x1cf43a1832d0ea2 0x2d0c39f8a0f1452)) (q (w 0xc6653a87490e96 0x127239dc39d166d 0x174c3a2c173064a 0x153c18c84a90e66) (w 0x1cec5a1873f117a 0x107c3a0842d0d6e 0xcb420d87430ea2 0x2a145078a290e7a))) (q (q (w 0xe8a18ccb430e7e 0x154551432d8756 0x221a2e9c32107aa 0x294a18cc3190b22) (w 0xcd235bc05900a2 0xccc4364335895e 0xc5c1f94741892e 0xc541cd83ce87e7)) (q (w 0x1d1e46482968e87 0x25623a4c08d022d 0x25fa3a5c31516c2 0x22f23e1c3190b32) (w 0x25fe18c812b07da 0xc543a1872b0e95 0x1d34095897f117a 0x1664514873d0f86)))) (q (q (q (w 0x23fc144412b8632 0x1cae18a884e8633 0x92a18ac315079d 0x20c08d473d83f6) (w 0xccc0c584b68e87 0xd8e1b1802a8e97 0x21b23e1c0bf0809 0x54c27b48bd88de)) (q (w 0x4ea4bfc5830a76 0x11c2507c01b00aa 0x11c60d581e502e2 0x1d6a514c0950239) (w 0x2a163b08a7586fe 0x1d8257fc32307a9 0x248c4984b37870a 0x1dc421683750646))) (q (q (w 0x2cdc3b585910b2e 0x2d0e0938761150a 0x16445b6c3850ed5 0x2cf25c0c77116df) (w 0xc844294b83883e 0xdf43ad4b859182 0x86c10e8b3e970f 0xe242c781ff0ee2)) (q (w 0xbec3ae89230bde 0xd541c383a5159e 0xa1c2038405008e 0x1d8c3ab85b311f6) (w 0x86e05f89a507b2 0x1da217dc0cb0e05 0x2e2626b84d909a2 0x2e2e2ce83810ed5))))))))) (q (q (q (q (q (q (q (q (w 0x1d6c5c6c37f0ec2 0x2e460c881d4971f 0x1d6a5c9c3f107a9 0x2e5e0178b958702) (w 0x26c25ccc37f0ec1 0x166445f4b9b8bfe 0x2e7e2cb8b6c973b 0x2e863b083bd1182)) (q (w 0x10b42614ba3973a 0x147c28c876c8987 0xac42168930974b 0x2cde59b876a974f) (w 0x1daa478cb8d11e1 0x167c5b64b8d86fa 0x2ea62d0876116db 0xa7415282970ea5))) (q (q (w 0x100c19b86749757 0x107c22e863511f6 0x294c1c383990ebe 0x2ebe2cb8852975b) (w 0x23c5d683850ed6 0x1401c8ba30eba 0x9a43b74bad83a2 0x2eb65d68b809763)) (q (w 0x174c5d9c5450ecd 0x1db400281d10072 0x23c1ec83d10736 0x2eb65d68ba30eba) (w 0xe643b689b30ebd 0x48c1e886b90736 0x1d54047811713da 0x1dbc2c987710b42)))) (q (q (q (w 0x2e9459f4bb58b32 0x2e9634982691366 0xf44158842507e2 0x15c02c86b90ebe) (w 0x1dbc5da80cb01b2 0x164c2cc87550ee2 0x23c5d687610b42 0x1c0a5d1cba30eba)) (q (w 0x16743b58ba3172e 0x2e8e5d18702972f 0x2e5c3b0802f14e9 0x6ac14d4b979746) (w 0x23c65cb88f09747 0x13525cbc2a305a9 0xac43b84bad88de 0x2ede1ba875a976b))) (q (q (w 0x1d845dcc5930ee1 0x16025ddc421084a 0x163c3b74bbd8556 0x2efe16b877104d2) (w 0x2eec151821b160d 0x1ae4098875f0ea6 0x116c06580d901ae 0x2224491421b859a)) (q (w 0xdfc3b5875b0b2e 0x1c0c478845b070a 0x2cf45df4bc18436 0x33408f87530d26) (w 0x2f0422e863d0c12 0x11742e1863c977f 0x1ae45b787710562 0x170e5e080b7177e))))) (q (q (q (q (w 0x170c5dfc41f1701 0x4c41518b428b87 0x36c06787530d72 0x86c38185c30ebe) (w 0x86e166845b11e2 0x36c35c8b070ea5 0x29d22e1c8f114c6 0x1d7c203833706ee)) (q (w 0x117431a88fb0b86 0x1d741ef801d016e 0x1c0c0408693012a 0x23c410d811b1146) (w 0x2e025a1cbbf0b87 0x1d7c53186b9085a 0x23c410d85c31686 0x86c5b687548437))) (q (q (w 0x23c44448b948437 0x364381859d0ed6 0x86c3b085991182 0x2e2414985188b87) (w 0x160419b83870a3e 0x249420384050afe 0x17fc300876d11f6 0x2eec05b82d51366)) (q (w 0x1dbc07380e30562 0x1dac2c987710b32 0x1d842d087550b3a 0x142e1875f0436) (w 0x46c04a88c09367 0x23c44d986b90246 0x26ce10d87610b32 0x15c02c81271749)))) (q (q (q (w 0x2eec15887031146 0x1dbc47882fb0d72 0x1d542c987710b32 0x1d7c10d87610b42) (w 0xbee4d9821b8b86 0x47400e837f176d 0x2e522e1c8f105f6 0x1d842ce876b06ea)) (q (w 0xbec08e801d0b86 0x166446045c391e2 0x1d6c5c283749147 0x16642ce876b0702) (w 0x22dc3af49b391e2 0x26cc3b0841b083e 0x23c417d811d00aa 0x26cc5b7876094c7))) (q (q (w 0x1d5417d8baa9687 0xf7c3ae4b6d9752 0x2dbe03d808f0d26 0x1d525c0c5911719) (w 0x14c5b68ba91262 0x2dbc5a1877114c6 0x1d8447882fb023a 0x9a416942fb9366)) (q (w 0x170c17d870291e3 0x170e2cb8b8c85f7 0x2be2021c043026d 0x7524d9c3e504d2) (w 0x3142d64a639116 0x237c4d840c18182 0xa7416a4b43854a 0x127c26481e696db)))))) (q (q (q (q (q (w 0x31c2d54b6f82e2 0x110c18740c38186 0x89c14d4b89888e 0x2c3814ba58532) (w 0x2ed435c4bab8eca 0x16ba222c447088a 0x35414c4bb584ce 0x2eee1cd8a52976f)) (q (w 0x14525d5c0071755 0xa625dfc3b50756 0x11bc5df4bc18356 0x2f1609680ac9787) (w 0xe7a5e3c1eb03c5 0x5e40f34bc98756 0x7c0f3417993ae 0x27ce1d989f29797))) (q (q (w 0x26ae0f289ab03cd 0x2f3620b80590821 0x12625e7c5970ed5 0xcc1ba4bd182ca) (w 0x11961d5846497a7 0x1c0a5eac2070529 0xd841a64bd781ae 0x2eaa5ecc4d5099a)) (q (w 0x84414b4bab8eca 0x2b842378ab897b7 0x1c0c4648b409573 0x14bc28b4bdd8eb2) (w 0x5940f04bdf840e 0xa6402b829497c3 0x78c00b81e097c7 0x2f9e2f581d497cb)))) (q (q (q (w 0x3fc08081cb0055 0x2fae05f898497d3 0x43a5f6c0510e05 0x15c41ea4bef8176) (w 0x164437b4bf184a2 0x2fd61c286ec97e7 0x17ec4f14bf78dee 0x2cfa2fdc2ab130a)) (q (w 0x283c1ea4bf98562 0x5409f4bfb879e 0xecc20a4bfd80a6 0x23c5024bff861e) (w 0x237e46f82d4940b 0x714600c2270595 0x301619683d49807 0x6c2603c053027d))) (q (q (w 0x8ac1094c09829a 0x4c2605c51d0a2a 0x13742be4c0d8156 0x3046197832a981f) (w 0xe64609c3d707a2 0x305e1c087d8982b 0xe5c28e4c199032 0x1454115851c9837)) (q (w 0x6dc4cf4c1d872e 0x3074109851c933f 0x2ac1ff4c1f872e 0x2ffe5198bfe9843) (w 0x1dea611c16f04a1 0x309614e82a5052e 0x79a4cbc59f132d 0x2872613c13d0276))))) (q (q (q (q (w 0x222250ec2ef05e2 0x61c0ba4c298066 0xf52615c497093e 0x30b61918a0b0756) (w 0x260a562c02f1589 0x26bc1424c2f805e 0x13545af84ca935f 0x30c6047811696bf)) (q (w 0x1a3a619c3330939 0x127a61ac69d011e 0xbc41b84c378642 0xc6c1874c3985de) (w 0x30f61908c2a9877 0x93261fc34b09a9 0x5dc0a78185042e 0x16c427d4c41965e))) (q (q (w 0x12045ac88228b63 0x222c0e94c4388fe 0x311619b84c09117 0x3042623c3210939) (w 0x30461eb83d10032 0x13da624cab7082d 0x5c5974c4b839a 0x26bc0ec4c4d9882)) (q (w 0x5c00c849e935f 0xf4418d8bfe989f 0xf525ffc93d07ae 0xe143214c518636) (w 0xe143bf4c538e3a 0x24c04688ee98ab 0x316600e849e98af 0x74c142815b0e79)))) (q (q (q (w 0x301a62dc5eb0b72 0x3176128824b0126 0x146262fc15f1029 0x298c16b4c6180aa) (w 0x3196254849898c7 0x2e42633c3171865 0xa4c1294c6990aa 0x17c0754c6b83ce)) (q (w 0xd8426a405f817a 0xe043bc40bd899a 0x31b61be879486c3 0xdfc40c4c6f8f36) (w 0x31ce1be879a98e3 0x1d8263ac37d0f45 0x31de1be8c5f98be 0x27c263cc2b10d91))) (q (q (w 0xdf43b049f18692 0x33408b4c7b8ed6 0x31ee63d875a98fb 0x31fe40a837d1069) (w 0x1de437380b90d85 0x1bdc05c86d09903 0x13ac2664c838f12 0x1d7c2a787ea990b)) (q (w 0x32261be86ec990f 0x1e8a645c6f70dce 0xe143cd4c8d98de 0x17cc40a4c8f8f46) (w 0x324e1be86e69923 0x2f42668c4b0531 0x20ac00386409897 0x7b40f486d8992b))))))) (q (q (q (q (q (q (w 0x1e0c0038706992f 0x326e06d829a9933 0x20464ec02d0235 0x4f409d81e0993f) (w 0x328e0ac80071943 0x2afe0f18abf03c1 0x1de25c6cb8d0eb5 0x2c64c4ca586fe)) (q (w 0x329e5f18abe9933 0x329a651c00b1945 0x1b943788ca3034a 0x32ae1c086e69953) (w 0x2c37880070c65 0x264c4f14cad8de2 0x1bda657c2b1084a 0x2c3844cab9956))) (q (q (w 0x1e740d28cb1800e 0x32d61c087949967 0x2352658c79d1961 0x1c2265bc5170f76) (w 0xdfc3cd4cb9805a 0x32f6016814a9977 0x7840f2802d0279 0xdfc3ca4cbf83d6)) (q (w 0x1c22661c79b1983 0x2c041944cc581ae 0x94c02b8748998f 0x332e237849e9993) (w 0xa52666c46f0931 0x16428c4ccf845a 0x334e2c887a299a3 0x33560c4818503c1)))) (q (q (q (w 0x10645198033069d 0x3296652877e99af 0x33660f381a71355 0x1fa266dc3851051) (w 0xdfc3f24cdd86fe 0x33861c0884499bf 0x13bc2664ce38fce 0x339e1bf877e99cb)) (q (w 0xa62674c02d0239 0x333a4eac1a513aa 0xdfc4e34ccf844a 0x107c21086d6938f) (w 0x33ae0b681e68daf 0x190a676c1270235 0x1a446084cef8702 0x33ce1cb80e299e3))) (q (q (w 0x33d609883ef0501 0x1e2267bc37d1011 0x167c4e3436186c2 0x16bc324846a99f3) (w 0x33f61cd8c1299f7 0x3012618c0d71861 0xd3a67fc9f9003e 0x33a2680c4191466)) (q (w 0x335c5024ce9812a 0x2774674813d0732 0x2052502c1ab01b6 0xc443104cd786fe) (w 0x337440f46218806 0x34161bf87b89a07 0x94a683c097126d 0x271c4e24d0982da))))) (q (q (q (q (w 0x2972685c9cd138b 0x15cc5ac4d0d883e 0x30146784d0f8ba6 0x36c49b802f0032) (w 0x344601c811c99e3 0x1a6a689c37f0fad 0x1f9a68ac3e506fa 0x345668a8d1786fe)) (q (w 0x21aa68cc42d101d 0x34643634d159a2a 0xe1442246d78dae 0x4645fe82969a33) (w 0x346e1c0869a97fb 0x1c7268ec1ed02b1 0x6ac5ec4d1f870a 0x34860d584d497b3))) (q (q (w 0x1f5232ac51f0ca9 0x344c3ff4d2386fe 0x20241c087d69a27 0x349e1bf87ac9a4b) (w 0x34a6181830508ad 0x12f236bc6d71301 0x33445ed498188ce 0x34ae26c86f499a3)) (q (w 0x34b61e88a8b0135 0x34be627817103c9 0x34c600a801b03c9 0x34ce0f781eb1959) (w 0x7240a681531951 0x6c466a4ca9839a 0x128c27d4d35829a 0x2ede1618bb68947)))) (q (q (q (w 0x1baa69bc37f0dcd 0xcec2034d398676 0x34f606a84149a77 0x63469fc333096d) (w 0x298c1684d418ae6 0x66444e4a638332 0x35160cc84bc9a87 0x21fa6a3c41f0dd5)) (q (w 0x2d7a6a4c333065e 0x14bc4648cad02ca 0x11bc37285150a3a 0xdcc0b280349a97) (w 0x32b41a384b10932 0x1b94296852f061e 0x18ca6a6c46f0de2 0x11bc6a6851700b6))) (q (q (w 0x2dca6a6c317064a 0x70c5708633068e 0xc9437886e51a9a 0xe543194b73862e) (w 0x1b945b980bd061e 0xc5c192846f0de2 0x3536258849896e7 0x2b842788d4b195a)) (q (w 0x14b4297830f068e 0x1bc43728b730a2a 0x2dce18b832508de 0x69c6a5c4b71659) (w 0x2dcc4564d4f829a 0x6341284b738642 0x2fd62c98bf49aa3 0x354e1948005073d)))))) (q (q (q (q (q (w 0x1bb26aac3810ded 0xdfc37b8d578b3a 0x2dce5b986e70702 0xd326acc56f04a1) (w 0x165c6254d5b8612 0x13a4255830e9abb 0x12dc1818ab89abf 0x18ca6b0c5331abe)) (q (w 0x145c0d6805b02e2 0x358e2978bdf0a2a 0x81c31981710359 0x359628a851700b6) (w 0x358c6b285351ac1 0x1b940e184c7195a 0x11bc24f81870de2 0x249a6b0cb7310fe))) (q (q (w 0x14cc54c8a0f049a 0x359429a822b045e 0x1bc437281531ac6 0x358e5b9846f093e) (w 0x142b4824d1855 0xebc288839f0a76 0x61c6b18cad034e 0x2dcc24f8a0f10fe)) (q (w 0x18ca2b4c6e508de 0x359602d86738ce6 0xc3c1a48bfb0ad1 0x1eec29d84af0ace) (w 0x1bc43728d650a2e 0x15dc0d48d6115c2 0x127c0c38d63195a 0x159e5b9887f08de)))) (q (q (q (w 0x19cc002820f1855 0x2fd437b4569893e 0x14742b386fd0b22 0x32b40d381a90ad2) (w 0x11bc24f81871ac6 0x249a2b3cb7310fe 0x32b42998517040a 0x127c0c3858f09de)) (q (w 0x159c2668b7310fe 0x32a4109467388de 0x22625fac15302de 0x127c0ad887f0942) (w 0x159c26684d716e6 0x145c5fa86db08de 0x61c25b83050a76 0x1bdc5b9887f093e))) (q (q (w 0x19cc05e84f702a6 0x1b6e2378567099a 0x12bc1878b791231 0x159c05e8b7310fe) (w 0x226637286f108de 0x2fd444c820d0ad1 0x1b6c257830f0f76 0x1bc437284f702a6)) (q (w 0x13345b9849f10fe 0x19cc2378567017a 0x13345b9887f09fa 0x1eea2b4c46f0ace) (w 0x32146af8cad0412 0x127c0c386f10dca 0x159c2668b7310fe 0x22f2339c56908de))))) (q (q (q (q (w 0xc3a36dc3050a5a 0x13bc36d8a99095e 0x16c1048515195a 0x127c0c386f10dca) (w 0x2f42668b7310fe 0x19cc2b4846f0ace 0x32b4277853a8ad3 0x54c29984f68db7)) (q (w 0x1eec18784af0db6 0x2f433985690a2e 0x127c0c38567099a 0x1b942378b7310fe) (w 0xf8435045338de2 0xf7c40e456787ba 0x1a722b4c5670d5e 0x3322339c7ed07ca))) (q (q (w 0x16c10b46db811a 0x1fea288c22b0a22 0x20722b4c5690ce6 0xcec42046f19a2e) (w 0x1a6c1ef87d49133 0x2de649b88ee96e7 0x24da5fac0910c65 0x33a41e8824d00b6)) (q (w 0x11dc28e4ca9812e 0x33261be86f6995b 0x9441258053042d 0x358e29986f89ac3) (w 0x14fc29e8d658de6 0x62c0c381e49acf 0x35ae0478c269ad3 0x25c46780d716f1)))) (q (q (q (w 0xc0c1a883729adb 0x25e604689789adf 0x328a6b8c37d0f59 0x35ce23f847702ca) (w 0x5826bacc07052d 0x19342ec85d10002 0x11e40bf84a70c96 0x17461f689f28003)) (q (w 0x283a23ac2f508e9 0xf2c23245d985e6 0x12ce24084b288cb 0x19ca325c09718ad) (w 0xbc433545678ace 0x19ae179874e8c9b 0x3422339c00b0db1 0xbcc33b46d98132))) (q (q (w 0x1d3e2418d5e8cef 0x28f2459c0091165 0x25bc54c49f3921e 0xe2e175838a941f) (w 0x14a251ec0051661 0x61c6a8452988fa 0x11ee23d84de9533 0x132a26fc0ab19e9)) (q (w 0x5643394b31869a 0x315e1088cd08ce7 0x13d2238c00908e1 0x1e0c64c44f58386) (w 0x1eec29d85169933 0x2b3600a8acc99a3 0x37a67ac16d165d 0x6ec4844d09800a)))))))) (q (q (q (q (q (q (q (w 0x24261a583728377 0x3546139826d1945 0x1c226afc33b151d 0x120c5984d77801a) (w 0x35ee113824c9af3 0x1d226bec32b07a9 0x83c1294d7f8196 0x32e665c8d81811a)) (q (w 0x81410781491961 0x136425e4d779aee 0x256e6b7895a9b07 0x2c0425b4d6f97a6) (w 0xe043ef4d858932 0x36261c288149b0f 0x1d226c5c9c7182d 0x45a6c6c08d162a))) (q (q (w 0x6b42664d8f8106 0x2bc657884a69b23 0x364e2d0859f110d 0x365662e816d0275) (w 0x365e0468093184d 0x13da6ccc01d180d 0x309a6cdc4cd017a 0x2c32f4d9d8016)) (q (w 0x127a6cfc82f000e 0x16643cd4cc7998e 0x25040468b149b43 0x28740198d951b2e) (w 0x23bc325893c962b 0xcec2044da38012 0x369e19d84c09b4b 0x2a2229ac5350a35)))) (q (q (q (w 0x1440704da98696 0x2b2c482857e9b57 0xad41598ca29b5b 0x36be02882969947) (w 0x25de0a981af12ed 0x93269bcd370dd9 0x83465b4db18116 0x36d62238a089b67)) (q (w 0x1f926a8c47f1aa1 0x2c0a04db78702 0x19ca6dcc47f000e 0x2c09d4dbb8402) (w 0x14e26dfc1591b7b 0x148442143af875e 0x6dc0cf4539908e 0x37060188ac2833f))) (q (q (w 0xbd417882ff163d 0x26d601889b4963f 0x2a2a6e1c3970a29 0x35420b4dc5872e) (w 0x2ce09680b29b8f 0xa6c14c82bf1b75 0x37261068294825b 0x36ec53381730495)) (q (w 0x373600e82509b97 0x834590801b0499 0x59c6dd824c9b9f 0xdfc3764dd18036) (w 0x24f419789fa9ba7 0x2fd24fdc3d107ae 0xc9c24e4bf58db2 0x9426ebc4771bab))))) (q (q (q (q (w 0xa6a6ecc017002a 0x543194ddb80a2 0x2dd65ba84989bbb 0x377e6cd81c90999) (w 0x18ca6f0c2010495 0x163c37e4de380a2 0x379e048824c9bcb 0x36126f4c16f0495)) (q (w 0x5a46dd4deb82e6 0x15fa6f6c24d04a2 0x94232ac4050caa 0x7b45f04def8132) (w 0x37ce06e8abe9be3 0x37d637c85330de9 0x308a6fbc1ab1be1 0x33546dc4df9812e))) (q (q (w 0x9ec6dc4dfb999e 0x36641254dfd84e2 0x25ac0c68ded1b33 0x37fe0b48499093e) (w 0x1aaa557caaf14c1 0x25461a4e018b3a 0x24c3474c35877a 0x242c1684e03811a)) (q (w 0x1a94005868e9217 0x2f8a702c6a5000e 0x1c09e4e07834a 0x36e46684e098016) (w 0x1c42705c27704e6 0x38363ee800b000e 0x383e3ef815f0eb5 0x1b1a708c2030495)))) (q (q (q (w 0x384e08788b90172 0x1ffa2fbc1990bed 0x290a70ac7d90676 0xae414a4e178676) (w 0x386e2a688369c33 0x387603c80710d39 0x387e3a981990ed1 0x388600580070e39)) (q (w 0x388e05f80c90d65 0x1a5436f80730ef5 0x1a4c039875c9c4b 0x227c45c4e1d9c3a) (w 0x204c7104e2783aa 0x32560058c949c43 0x12fa714c15f12e1 0x57c41c4e2b866e))) (q (q (w 0x6647134e2d8ede 0x28cc4fd84149c5f 0xccc4274e31872e 0x301c28c4e338662) (w 0xc3c32683b91b8a 0x277471889eb1c66 0x38d61cb84151466 0xf42272c4e509f5)) (q (w 0x81c5734e37980e 0x33960d48ce49c73 0xe7414d84c9146d 0x298271dc0dd16f6) (w 0x372271ecdb30aca 0x9b47058e3f8352 0x159428c42db85b6 0x390e1da88d49c83)))))) (q (q (q (q (q (w 0x45a722c19103a5 0xb4a723c119002a 0x13fc6ef4e4984b6 0x377c5f244ff899a) (w 0x16bc270857c97cb 0x11b428b86490a3e 0x8c0d0446d88ce 0x9320d0c285050e)) (q (w 0x3182725c20f18c2 0x5fc2534c61980e 0x22409e44a78916 0x286c2e54e4d80fe) (w 0x393e51c8aca9437 0x39462a4854f0ff1 0x351247bc8f711a5 0xc045074e5389b2))) (q (q (w 0x36b272ac2f505e6 0x14626d6c2b1084a 0x14c1e84e57841a 0x283272dc05b1cb3) (w 0xc642034a0d82a6 0xa7c1318a628633 0x5340ad8d849cbb 0x397e0c881ad03a6)) (q (w 0x39860e8846f1296 0x22e208cc1290231 0x1fda731c6310b9e 0x1fb2732c59d0946) (w 0x39a62cc8e67870a 0x39b62cb8e6b8fee 0x2d4e290852716a5 0x2372737c4270c29)))) (q (q (q (w 0x121c45a48dd855a 0x6ac27f8ca69ce3 0x1ec414e82a50ef6 0xe0c0dd4e738aee) (w 0x164c73341bb89f6 0x2ff408b4e758ffa 0x23bc5378dca97fb 0x25ec3f884cd0352)) (q (w 0x39de2d08e669b97 0x366c27f81cd194d 0x38aa73cc1ab099a 0x176451b4e2b8322) (w 0x246c73dcb21112e 0x13ea73ec59504aa 0x8445a045b58b6a 0x39b67368e709cff))) (q (q (w 0x39c621584270c2d 0x366a45dc51f1175 0x68414281b50322 0x92c0438c068343) (w 0x9a40b78c230d3a 0x1ec446982551236 0x1fec73682cd0fe6 0x397c266491b8b32)) (q (w 0x185272fc5990b3a 0x15f42c0852506b2 0x21544928e5f09ae 0x15f2740c5ff0c02) (w 0x32dc1254e8391ba 0x6840b781fb1d0b 0x1fd43f984670e7e 0x39b423486490bc2))))) (q (q (q (q (w 0x3a1c0e88e809d0f 0x1fbc3d785ff0b66 0x1fd42bb87f308ce 0x167473684690c8e) (w 0x3a1e3bd85990ff6 0x64c2be8c5b0d09 0x15642d7873f09c2 0x2c6c48d825504c6)) (q (w 0x1dec1528e8711a6 0x11a432487130fde 0x23042ce87f71cda 0x16643fd853d0ff2) (w 0x3a1e2ec8b209237 0x246c73dcdb31cf5 0x1fec460853d0ff2 0x246e2bb84670b32))) (q (q (w 0x1332737c42b1cdd 0x135c744c627034e 0x14bc236857d02f6 0x154428b81fd0a3e) (w 0x6840fd850b0ff2 0x1fbc2a985970fee 0x1fd42bb84670e26 0x11a432485e10c16)) (q (w 0x24942ff85b31cda 0x331a0d0c73f0c02 0x132c0f2801906da 0x5bc27e8501093e) (w 0x6842d188c111c6 0x39b43f984670e7e 0xa120d0c7f50aee 0x119c28585071382)))) (q (q (q (w 0x180449285ff0b66 0x6440a98d9a83fb 0x7ec02d82850426 0x1332236c5170a2a) (w 0x126426b815b1c8a 0x11b428f85610afa 0x154c2cb8551046a 0x5ec313450b8aee)) (q (w 0x6440c98c8516a6 0x145c0fd8205050a 0x119c38987ef0a3e 0x6d40d645518fea) (w 0x135c1ae84cd09c6 0x13e42a8857d0afe 0x142c3fd85a31182 0x6840e881fd0ff2))) (q (q (w 0x180442a85b3124a 0x15dc3f984670bfe 0x183c32c860b0fea 0x26c43bd8e6d08d2) (w 0x246c166877b054a 0x56c6a686268343 0x135c26681d70352 0x39b43fa87f308ce)) (q (w 0xd76043825083fb 0x25ec477850b82e6 0x964132875d0d3a 0xb5415682af0b5e) (w 0x1c4c3f782d704aa 0x9c41008a9a8aa3 0x1d742be81fd03ae 0x39e439f85490a0e))))))) (q (q (q (q (q (q (w 0x119c3fa85770b2e 0x39bc2c045e18f62 0x17843fc8bdf03fa 0x1ebc2cb8e790e7e) (w 0x15dc23387b10fde 0x39b423486470fea 0x14f473d87f88bc3 0x3782305c7fb1182)) (q (w 0x12643ae81fd0ade 0x5fc0ad815d0b6a 0x1cfc2d781d702fa 0x1fdc73c82ad055e) (w 0x249430585970bc2 0x15442ff860110aa 0x1fbc48d87ed0342 0x1fcc23387b10e26))) (q (q (w 0x11a432487f50aee 0x14146b0415d9cda 0x23bc1078e848343 0x5bc24f81e50032) (w 0x7f673687f308ce 0x11a6290852719f5 0x782290c171154d 0x37fa293cd851812)) (q (w 0x15460b78d85029a 0x17866118d3111dd 0xb5c27d818115e1 0x183e26c87130fde) (w 0x10ac21385070c19 0x180449289e30afa 0x1fbc3d7860d85aa 0x191e0ae84d91cda)))) (q (q (q (w 0x5bc6c2818b0a4d 0x33ea293c8c111c6 0x1fb2110c5070442 0x119c29385990c8e) (w 0x1fdc25c8e6d0fe6 0x149e3bd82a502ba 0x574323cd431735 0x149e3bd85270e7e)) (q (w 0x1fe412c8a610eb9 0x1fbc28f85070442 0x88673684670e26 0x35420b8e2b0531) (w 0x15ec20d841f0fd6 0x198c34389250442 0x88616b860f0cc2 0x1fc473585511181))) (q (q (w 0x149c73687f308ce 0x154626c860c8a0f 0x644306cbe311dd 0x125c0bf832503a6) (w 0xdf42508af10faa 0x181442a897d09f6 0x119c38987ef0bfe 0x88426c8e6d0fe6)) (q (w 0xab415882af0d8a 0x16643f68551053a 0x39b43f787af0aa6 0x1cfc293815d09b2) (w 0x23ba110c7f70a0e 0x28dc6d98dcf0e4e 0x230429e87f90aa3 0x149c28382210ff6))))) (q (q (q (q (w 0x57425c857708ce 0x238c28081fc8443 0x165c73687f308ce 0x16bc3428c0e83fb) (w 0x9542ac826718b6 0x6641528e5d14c6 0x19240ae87130fde 0x7f439f8e6d08d6)) (q (w 0x23043fd853d0ff2 0x141e2bb82210b2e 0x7f428385510ef5 0x1fec460853d0ff2) (w 0x57425c82210b2e 0x92a0aec4670aee 0x6342f08c2300a6 0x238c0b78d850316))) (q (q (w 0x164473687f308ce 0x16c47741fd8b1e 0x74110c5170a2a 0x127c24c818d04a2) (w 0x145c102862702d2 0x13be73084ef0b06 0x1fe43f9846710aa 0x164446081fd0e7e)) (q (w 0x1ff42c787fb0a7a 0x2ed2283ce6d02ba 0xb5416b82a1053e 0x141c46287f48a4f) (w 0x1dec29385ff10aa 0x7f439f87130fde 0x14f423586491182 0x1ff42c787fb1cda)))) (q (q (q (w 0x31a42ff450782ba 0xb5c2c382950aa3 0x141c73e8a61041a 0x14f40fe87f90e7e) (w 0x1ff42c787fb1182 0x36120aec46702ba 0x1fda0fec4991ad2 0x16842cf85079cce)) (q (w 0x9420aec15d0f2e 0x6342f0c49f1b32 0x23ba324c4991b0a 0x178232cc14d1bd6) (w 0x1786471816f0ade 0x14bc12581630c4d 0xa140fd85170aca 0x88248dc191034e))) (q (q (w 0x133426b857d0a3e 0x1fcc4b9891b17ca 0x18042d989250bc2 0x39cc3bd82d50bfe) (w 0x1ff427c87b11cf2 0xdf430c42218b1e 0x186620f842b084e 0x18a425e89e3004e)) (q (w 0x2e6c3008687124a 0x136448dc2a51362 0x92c2ec824c92f7 0x25cc51b820d1c7a) (w 0x17843f9897b0ef6 0x1fb43fe82210fea 0x1fbc3d785990b1e 0x301a110c15d0f62)))))) (q (q (q (q (q (w 0x35a4611824b0032 0x5bc24f8d85031a 0x88445a85e191c6 0x8863cb84f90f62) (w 0x126426b81651d11 0x147c2b0852f0afa 0x153472887f308da 0x17fc30085b3124a)) (q (w 0x39e4739877b05aa 0x1ff43ae84f90f62 0x18644f1446d8b1e 0x1fbc3d7891a8ac3) (w 0x13642cc87ed02ba 0x158230cc58f0ffa 0x158616a8601124a 0x232425081710931))) (q (q (w 0xa540cf82590b6a 0x6442b0829d055a 0x1ebc31484bd004e 0x5743d887130fde) (w 0x39443bd84d903a2 0x95c1578af0833f 0xb5c16a84fb04b2 0x195c34386090cc2)) (q (w 0x1c4c3f78487033e 0x15343f9419f89b2 0x11b43fa8619033e 0x16642c787ed0ffa) (w 0x2a920cfc75d0aa6 0x235c27d81970a4a 0x25f425e83570afa 0x18043028687124a)))) (q (q (q (w 0xa9446988f70bfe 0x344477425989b2 0x67c4604357852e 0x26a20cfc7970442) (w 0x12643f94221854a 0x11b60ad84a10916 0x149626b85510999 0x18d422e83e308f5)) (q (w 0x372c34e8265113a 0xb5412a82ad0af2 0x8843bd852505ae 0x1ebc26b84cd0322) (w 0x16643f6873f0e26 0x13ec23681d688f7 0x17fc302885512fa 0x35452a87ea8aa3))) (q (q (w 0x13546ae8337016e 0x15e62cc87ed0aee 0x11722dac8fb18d2 0x39bc30a857b0752) (w 0x13ec0c08383028a 0x16d431a86610cf6 0xac4157877b0d8a 0xb5c16a89b1055a)) (q (w 0x16643f6847b0aa2 0x1cfc38987ef0f5e 0x235c740814488f7 0x236430089250506) (w 0x1dea2a8c60512fa 0x6d40e685510c1a 0x74c0c884cd1b36 0x1fcc324815b02e6))))) (q (q (q (q (w 0x1ebc302897d1cca 0x13e43d887130fde 0x6d63fd85770e7e 0x15462ad85590b61) (w 0x397c26b81b505a2 0xa9445a87fb0e7e 0x15dc23d860b0ef6 0xa1401e81fe836b)) (q (w 0x16a40c888ef0bda 0x13ec26b84e1099a 0x1924131855b02e6 0x17fc33082d11636) (w 0x6d42f288551202 0x14f4305877b054a 0x11ec3fd85a3116a 0x1ec438987ef046a))) (q (q (w 0x15dc0cf879709f2 0x8e429282d6836b 0x135c266819103a6 0x39146cd447b90aa) (w 0x2cb424c814d02b6 0x13ec336866889c3 0x215423d84e10942 0x1fcc2bb873f09f2)) (q (w 0x11ee4d2875d0a9a 0x15e425881a90c4d 0x1cfc42a88fb09c2 0x23241ab44e18aee) (w 0x12c424b8499003e 0x253c2bc81a90c4e 0xb5c11c81d70bca 0x1fcc5ef84e10bfe)))) (q (q (q (w 0x1dec362854d1ca2 0x11ec14e82a50562 0x1fd439f84f90f62 0x1fd40da88c10eba) (w 0x1f520dac19f0f2e 0x5cc19d849f064a 0x25cc47787eb0fe6 0xa646e486c501aa)) (q (w 0x158414e82b117c6 0x18a425e80270322 0x13640ae87ef0f5e 0x16643f686190ef6) (w 0x11ee0c88dc886af 0x11b457881d312e6 0x60414e82ad055e 0x198416b82d509f6))) (q (q (w 0x195c34386090bd6 0x154c30c877b06ae 0xd5e26c87130fde 0x29841068a4d19a1) (w 0x394c25e877b0322 0x138626c857702ba 0x74c14e847b0ef5 0x156c236857d04b2)) (q (w 0x198433d84fb0aaa 0x138432b86870bd6 0xd5c3fd853d0ff2 0x57438987ef0f5e) (w 0x13640cf873f0f2e 0x2b0c3ea4357836a 0x23bc3f58c4f0676 0x2f8c14c86c501aa)))))))))) (q (q (q (q (w 0x6442b0829d0562 0x12f419b80270ef6 0x1fbc3d786291ca6 0x183a236c4d902ba) (w 0x198416b825715de 0x11b432b86870c12 0x150c3f985990fda 0xd5c3ae854d1182)) (q (w 0x67c39f8797036a 0x95e0658928836b 0x22d446084f909dd 0x163c3fd853d0ff2) (w 0x37fc313435790aa 0x38e453085871c7e 0x1974272446d8fe2 0x149c1c182a10ab6))) (q (q (w 0x17fc33082d505ae 0x1fe4236877b06ae 0x1fd446088b50a7a 0x1cfc3cb87130fde) (w 0x1fec2c987ed033e 0xd5e0da87fd0b1e 0x1c9c14a8659035d 0x298451b820d0b0e)) (q (w 0x14f43fc8d430ef6 0x1fec39f84f9116a 0x67c46084b90b1e 0xd5c0da87fd0b1e) (w 0xcdc54488ee88db 0x7542f289db0982 0x1b143f581990e76 0x10a420e841b0ef6)))) (q (w 0x1fe40dd845d1cfa 0x1f5429e855b0aba 0xb54131826706fa 0x1c4c3f787af05ae) (w 0x1fec2c987ed02ba 0x198431a85ff0b1e 0x6d43fe835708da 0x67e3cb819f0e7e))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,36271648864107700827897895),(1,14647012050793696149510),(3,1026919682631073927),(5,1026919682631073939),(7,128652659441770),(33,282280554095039643588122443803),(47,85837127803408787347546131),(51,116560246309013),(88,1139545412208287850),(89,554662426678488026638034608278),(94,129207784546474),(96,123615100291544634567647238),(97,122407096840658888262115334),(140,1013416029702013070),(149,1425454),(150,68915671624569631903293594),(155,282280554095039643588122443794),(157,106663836270726),(158,106664104706182),(159,106664641577094),(160,15234908294),(162,14905419600110310195234),(163,106663970488454),(164,106664238923910),(165,106664775794822),(172,107214464712872),(174,14362107990),(176,10847144912192706764806),(186,819750800968704134),(187,1035923583082487942),(188,8486322025257252274310),(205,2170465435547780508135207559380998),(206,13355924648406880313355),(207,1017931176415731798),(208,6863017558368784269427),(209,10994736881380184383498),(214,102266259734699),(215,128654538801323),(216,128655344107691),(217,128655344124075),(254,74962256293718159898493070),(255,11289920813158069854226),(265,837769598330101906),(266,1089971177462849682),(267,1089973376486105234),(269,819742553758810166),(272,562985691509022762),(273,63140865398124028221031242144504447042),(276,8265123215508995563547),(299,720663362091032723),(300,170161290326082713192072152560028587851810),(303,9150449786876590481433),(309,614054529363309102598229131288),(319,1116998273120780461),(365,623995230714212259459847610546),(381,12215115830),(394,972895731106570441),(396,27808651491857247890653210),(404,963883583378350214),(405,1035941177416278150),(406,1089990971155439762),(410,1121523315305423046),(415,12175256455500821782538),(416,12175328513094859710474),(417,12175328519691929477130),(422,119860593524939),(423,128656686547147),(424,128657491853515),(425,128657491869899),(430,828762947891437703),(432,131955221282874),(433,13624508557),(453,34458075595187426402336786),(463,981902380739747986),(464,623994928667413969166757707983),(465,1089990970819895442),(471,1135041812513841332),(500,9187505488733838868674),(505,1121523315976560841),(509,123709622239385),(510,1117015867454570701),(529,122408351372410727462174786),(544,9335079445721964413122),(546,68010231737541454230691894),(553,1135030266232520860),(554,1094495120471548054),(562,119861331779735),(564,2535600817310809674953263623241762),(565,194621209362531),(568,68613440138143526198296711),(569,16242229475),(570,16242262243),(571,15705358563),(593,1657391190910009447),(595,197920146923559),(601,1080992019110232231),(602,1117020816129196200),(603,1117024664621220008),(609,4612122915974116999197),(615,8670987641972487217325),(623,537330963897042314827213840540),(625,13429734148749316948012),(627,1139543212648317098),(633,1135039063399415980),(634,1080994218401956011),(635,1135039063399170220),(639,1135036313881682090),(643,131956429471830),(645,1040432681274515591),(646,100615380738099),(648,134704335896755),(656,1040455772629491847),(660,36272091640008665385680948),(665,1094503917570736158),(666,8966135550450710519986),(667,76473708738656327737770163),(668,9298249016208954138736),(669,1135043461982617780),(680,4612231016111954952249),(687,1058466873409683663),(688,20771479611373918284447792474008027146),(691,1008923974476701785),(692,1117015867252736089),(709,136355885326525),(722,14351864145614343323654),(723,173176235835430),(725,14942159955973048975366),(726,15089733908562725388294),(727,15089887040847405711394),(729,3383611),(731,3514655),(732,3547451),(733,37782916774058281973399612),(734,3449113),(736,3416349),(737,1121496369283588150),(738,136355549855856),(742,23018872888),(743,3547423),(744,68917073748282960992985282),(745,1040450275608486035),(746,3187043),(747,69521204589670402503540930),(748,14161338519),(750,842273746773524627),(752,74962256293718161173700783),(753,27716345894),(755,3481903),(757,3547439),(760,136354475982944),(761,131956831207521),(762,2744635),(763,32644945066126123295170586),(765,309519165923766777377276010522),(766,9798991939),(769,2892063),(772,3547457),(773,9298276030116378665046),(775,4103772713518677944862526871602668918494625836),(776,1787984033285242946),(777,3285347),(779,1837523629186318402),(780,75263527986439801350398011),(783,968389382498762887),(784,7342218522535402266698),(786,12765628834750780817487),(787,963869287847886934),(788,13356005721448725102666),(789,23287029786),(791,3514715),(793,86871217586206),(796,3514721),(797,569520428081687583222958457026),(799,126453636186214),(800,133050705952882),(801,131951194325104),(802,85771705958428),(803,563008781655957551),(805,100615985487958),(806,1026942225639629000),(808,4169450608248966889514),(809,2973999),(810,7708172377343631389729685710012442),(815,136349240836216),(818,131951596675096),(819,10551947485560669921311),(821,1026942225236975816),(822,29058670652),(823,1094492920239800467),(824,23689682966),(825,1026919683100868776),(826,127008023109834),(827,8523377663334973759667),(828,109414427451538),(830,209463475404888),(831,11585118278274758623261),(835,3383659),(839,83572682702872),(840,1040449725516931207),(858,837771247530205330),(859,1040449725315375251),(875,1135030266030686301),(876,968374537145409671),(877,824250002012627091),(888,136354475917432),(895,27917541402),(897,100065357119542),(899,102264380375098),(900,105562915258432),(901,1441187618846343197),(902,981886983818403975),(904,113259496652878),(906,1747451636638908482),(908,119856566419546),(910,123155101302880),(912,1035943925054292115),(913,1053945129088696474),(915,1053958323832209555),(917,8966104026902922125513),(919,133605831188693),(920,1135006073687965820),(922,1932094823784398874),(925,1094495670428213395),(926,101167352037427),(928,74962256293719262833090758),(929,824246703410585742),(930,1044962121035997319),(931,8965991421517195591814),(932,824246703410593939),(933,1117024664621359281),(935,72846525446946367144100034),(989,133605831123122),(991,355825057190371354),(993,12765561280206010277917),(1063,1094495120471548102),(1064,1117024664017289336),(1065,16644882614),(1066,3383599),(1067,136355548889191),(1068,131951999328286),(1069,3383583),(1070,2629919),(1071,176473696845846),(1072,113812742267015),(1073,133597307232307),(1074,9150621011629736509529),(1075,136353804664890),(1076,19260776508),(1077,9150666047626010296409),(1078,74962256293719262832951494),(1079,1288079525166702614),(1080,16980426934),(1081,932356185218334854),(1082,136354878718048),(1083,29058670648),(1084,126454038732824),(1085,19260776504),(1086,8264979067335235330075),(1087,1094503917638443206),(1088,8412692696941886718105),(1089,126458870571104),(1090,131953610063975),(1091,131956429144110),(1092,118211392684167),(1093,176474770718758),(1094,1094475876802961555),(1095,73450766883216111613165715),(1096,1058448728514674830),(1097,136354475212913),(1098,8855419025868775497821),(1099,1094477526137757846),(1100,9298212923638247186507),(1101,113812742398087),(1103,2482463),(1104,8855139778499468304443),(1105,15101247670),(1106,1094478076094701715),(1107,131956429242426),(1108,136355548889175),(1109,136355548766295),(1110,136353804435486),(1111,100617260548135),(1112,131954281029696),(1113,8412683683694915035271),(1114,16644882646),(1115,990912328638914707),(1116,157236270161951),(1117,133605830336563),(1118,614091710584585833374241325254),(1119,16644489303),(1120,16644751542),(1121,1040440377856114857),(1122,166033436925999),(1123,1044962120431952007),(1124,1094481374629748870),(1125,1058470721632542810),(1126,1053962173465329862),(1127,968374535870169230),(1128,1094498968695120022),(1129,1441220604597854264),(1130,1135043461982617785),(1132,1657391190910009385),(1133,157233854013465),(1134,123617277192009961460531234),(1135,292766965087682586),(1136,1013416029701980302),(1137,1044962122311065775),(1138,1139547611231568050),(1139,21542199318),(1140,35738154688534),(1141,1013428124329910414),(1142,932341340871843994),(1143,117657543163990),(1144,1441218405574606873),(1145,2892097),(1146,3481935),(1147,37782916774043986845720632),(1148,9003105606939157643476),(1149,3383643),(1150,3579082731499056414794),(1151,2842939),(1152,3416379),(1153,2580767),(1154,3121499),(1155,138548264091772),(1156,129207314800782),(1157,292766964886396966),(1158,878304192523108507),(1159,14765744323),(1160,1414228693312036890),(1161,138555109851260),(1162,136353267761230),(1163,117660630564928),(1164,117659959279646),(1166,138550679928919),(1167,1040432131183337622),(1168,9335079443522806939842),(1169,9150593984536427307062),(1170,3416445),(1171,136351656951838),(1173,1013412731167121555),(1174,133606032556210),(1175,16309330098),(1176,436899747295928380),(1177,986391133402873998),(1178,986407080079573139),(1179,968374535266123910),(1180,842260551895662682),(1181,1058448728581857446),(1182,14430003350),(1183,1062978718233223343),(1184,932341340804694166),(1185,136355683762240),(1186,136352328237120),(1187,136354475720800),(1188,133055269830720),(1189,1094504467595583658),(1190,35738154819622),(1191,3416411),(1192,1094503917571162290),(1193,127008023109774),(1194,2744607),(1195,1085494517078286505),(1196,932353986195079302),(1197,579425459663930110100766834822),(1198,16644874454),(1199,1044962120432017583),(1200,1040432130981970062),(1201,1134992872366907451),(1202,8486340029205837258813),(1203,8929061886975671803965),(1204,1094475876803010707),(1205,15503745190),(1206,35737886253078),(1207,16309330130),(1208,25841073643542),(1209,16242098279),(1210,8486340030308973068315),(1211,8633945524040772264110),(1212,842274297670262931),(1214,3481969),(1215,9150688574425945243852),(1216,1630427866926506026),(1217,127007485706375),(1218,94905289007684416478355482),(1219,35737886384166),(1220,113812742463623),(1221,118211392954503),(1222,968361341596418201),(1223,64987400553562886739443847),(1224,1695939),(1225,209461327659064),(1226,3121515),(1227,117660696977494),(1228,113809588076679),(1229,102816753819802),(1230,2398346977999235465242),(1231,16616688737389691836617105506075492358),(1232,9298275992726473170974),(1233,113810661818503),(1234,27649384508),(1235,175930249584669),(1236,35738154819626),(1237,1053944579131490446),(1238,133057014022241),(1239,2213875028714106208294),(1240,175930249584699),(1241,4464548965583463874585),(1242,113811198918791),(1243,1116976274834137143),(1244,9150422825756194070571),(1245,309519165923766794971811274812),(1246,990912328639144095),(1247,932333094467453063),(1249,1058466322848465038),(1250,131956429406287),(1251,16107815009),(1252,7084261359569871495198),(1253,1116999922856960055),(1254,131956429406286),(1255,508966138500472874),(1256,990912328639144083),(1257,3481963),(1258,842269349196808334),(1259,96218677321870),(1260,13355929156954310008879),(1261,3416427),(1262,14698438810),(1263,71032804572534009650282690),(1264,1058466323049865370),(1265,14020088508102268911676),(1266,1013428127551529110),(1267,9150688548034176155800),(1268,131954280882240),(1269,1094495120404332698),(1270,1013429223841546390),(1271,69519986937908557633470598),(1272,1058469622188712090),(1273,8634067138824709456076),(1274,1058469622188753101),(1275,7084252354570109820987),(1276,118211594215559),(1277,8412710711340798935190),(1278,113813010833543),(1279,7084265876919165763648),(1280,972895728220422279),(1281,118211594494102),(1282,8080642281020750913695),(1283,1080969475833340072),(1284,8412728726839155589314),(1285,968389382498336903),(1286,1116998273120706712),(1287,9298276039463033012434),(1288,123707943673920),(1289,123708884123712),(1290,8412728729038447247554),(1291,986402131606552718),(1292,896316943107276935),(1293,19260629034),(1294,113812541137055),(1295,1035929630799093894),(1296,8486326530506415587462),(1297,131956025802831),(1298,1094477526070509718),(1299,1094477526070542490),(1300,968361341394993287),(1301,3394610782210705539094),(1302,1094498968963555482),(1303,129207314800838),(1304,157786428899416),(1305,120410617782426),(1306,1288077324264357913),(1307,1094498968359362743),(1308,2842911),(1309,1121520016703504534),(1310,8929264565456209174663),(1311,1441220604597829661),(1312,1585320401323089943),(1313,3394610777814538117142),(1314,226507516026905),(1315,104576031414278396255133725),(1316,32342381650910976496189482),(1317,32342381650910976496230442),(1318,134702725243050),(1319,1288061931101593622),(1320,123153624793184),(1321,1040449725517127830),(1322,12765709902292852490266),(1323,9335146991469098057834),(1324,1013413832088191132),(1325,932353986195153054),(1326,3579082731499056414746),(1327,1139539913509396685),(1328,1099011914909311159),(1329,3947895998738931843119),(1330,623996742240588306150480822446),(1331,8486331036855090659496),(1332,1085494518957400233),(1333,228704928890968),(1334,1121502422369616022),(1335,100616656593031),(1336,175926222970905),(1337,1288077325875011610),(1338,113261912268854),(1339,601710194387062244390360170690),(1340,113812742332551),(1341,157784281153592),(1342,194065882890262),(1343,1121529911972389045),(1344,12765561280205473407007),(1345,824256049930616982),(1346,123159128227894),(1347,21542199322),(1348,13893189767),(1349,118761685926023),(1350,8634116677871190270156),(1351,4612172457219889520669),(1352,124806851977367),(1353,614085967264501865862003212471),(1354,1058466873409683661),(1355,950360688727310483),(1356,128105386942614),(1358,1044962122311065769),(1359,1121523315976364201),(1360,1121529913046130869),(1361,1040450275608510671),(1364,14020088512500382269497),(1365,114859759342613426833203260),(1366,1418702609883824188),(1367,73450582312183786861117594),(1368,104576695564619044209549341),(1369,4612095881731566403615),(1370,114856845238965178563526716),(1371,9298240006267967611082),(1372,76171292834334579537576138),(1373,76171182131347190535807180),(1374,118761685827607),(1375,873795096478564498),(1376,277331515939669829996165742636),(1378,932345738918355079),(1379,120960976511003),(1380,118761685434451),(1381,12765709898993713274909),(1382,118211594018951),(1383,972895731106177177),(1384,9335079443521531822237),(1385,1558361475721683018),(1386,1053962174002225353),(1387,235851754471512),(1388,14020088509751939129436),(1389,1085494518957662409),(1390,8966203116541158547657),(1391,623996742166823858302160109778),(1392,1094504467595583690),(1393,1139544311555875029),(1394,972895730301067417),(1395,1139544311555596466),(1396,130307833053387),(1397,1094493471136735379),(1398,1085496717980950733),(1400,297137347494842329581366870050),(1401,1040450275608510665),(1402,4612208489316651565116),(1403,176478126571608),(1404,3579082729848245289016),(1405,19194372127),(1406,1040455772226904199),(1407,972895730904776839),(1408,127008761258150),(1409,1139516821147566234),(1410,157236001693727),(1411,3579082729848245280797),(1412,986391685037965469),(1413,1135043461982617789),(1414,1585335794821431325),(1415,1040450275608019079),(1416,8929066404872709161106),(1417,1094477525197996179),(1418,932346290217803935),(1419,1414228699687387195),(1420,777500098112323837167787278395),(1421,11806479223652350386217),(1422,517282369375258677201055587894100954152994),(1423,1135039063264878779),(1424,1094477526137757862),(1425,175934276116540),(1426,68916926165314924583600285),(1427,8412710713539151020189),(1428,1040450275608092807),(1429,972895730502123655),(1430,8560329705972183711912),(1431,8929061901822569136274),(1432,8707921672962785788108),(1433,1085496717980852429),(1434,1040450275608289415),(1435,131956429209654),(1436,8929070911221921120426),(1437,75264229494205337832972438),(1438,4612122918174683832379),(1439,4612208486566060326968),(1440,1094498968963268755),(1441,562985691508981786),(1442,23689961528),(1443,1288059732078313497),(1444,130306826453197),(1445,1094478076094898330),(1446,1121529911972421813),(1447,73450729886136926427529384),(1448,3394610782212987486234),(1450,129206509478086),(1451,13893156939),(1452,1044962122311327951),(1453,1058466323519676623),(1454,1040451924875927757),(1455,1058470170803519662),(1456,118761685901447),(1457,1103511116020621519),(1458,1040455772629557383),(1459,68916852301775236653883546),(1460,127007486197961),(1461,1058472920723677391),(1462,21476384833),(1463,71032915212461105579409543),(1464,8265136760399987286172),(1465,7896134288640320413774),(1466,13577844094020107509868),(1467,1121529913046376658),(1468,824241204979875926),(1469,1094495119531794579),(1470,3579082731499056226335),(1471,1094493471136465043),(1472,1139510767793070134),(1473,4612122917624928018491),(1474,136353335009462),(1475,927841586380546102),(1476,8412728729037172129949),(1477,123707272585270),(1478,1080977172481187894),(1479,13825916982),(1480,20268277807),(1481,1013428126947156118),(1482,113261912399926),(1483,175926223003677),(1484,123157516771382),(1485,226507784462395),(1486,15100985431),(1487,136901412266038),(1488,123157516836918),(1489,1058448728716075162),(1490,102816485294234),(1491,563003285641371677),(1492,12953501750),(1493,819754099772031030),(1494,1094503917571096746),(1495,16175120566),(1496,9150404751430072582169),(1497,126456051949622),(1499,1139531114798727325),(1500,123707272953910),(1501,8966158069548157419667),(1502,14020088505352482938909),(1503,133605831155925),(1504,1058449279075868826),(1505,1094503917571219669),(1506,554655172828305338993608933524),(1507,1085463729074946190),(1508,981904030141407378),(1509,896312544523829383),(1510,120960977551507),(1511,136901412388918),(1512,1044962122311000233),(1513,113812742463647),(1514,1094478076094881962),(1515,6899902026121131114550),(1516,8670987648019868377263),(1517,1094478076094660755),(1518,73450582456301174026977334),(1519,1121529913046163637),(1520,1040428282691272873),(1521,103366643761299),(1523,29058523178),(1524,8117486214727653867668),(1525,94905289007702009469853725),(1526,819740354467119158),(1527,157236269932573),(1528,9187446931491174793366),(1529,139098825031710),(1530,64986515114354247380164638),(1531,131956429013022),(1532,4612208486566060294173),(1533,972895730301157543),(1534,7158183480144327598234),(1535,69823878784448976383066262),(1536,9298023808193931870364),(1537,9298023808193931911324),(1538,73148055835491134084399250),(1539,106664641618054),(1541,8966135548799832473746),(1542,8265118731706551247004),(1544,8486470663288824971407),(1545,8486470663288824971398),(1546,69521315270132641979064454),(1547,123159127662688),(1548,131956429406304),(1549,1094498968963571890),(1550,1094498968963571893),(1551,73450582456316567458594962),(1552,74961665934849711506137249),(1553,1040432681274695830),(1554,64684099083895969310842941),(1555,873794544776364166),(1556,968387731083485319),(1557,8523413684433464967302),(1558,968391031765778567),(1559,127007485845639),(1560,968376734960574611),(1561,1040450824424702118),(1562,968361341260849176),(1563,1040455773166624934),(1564,13893132430),(1565,69823878766432928203858114),(1566,69823804979453883109982342),(1567,1058470171944542378),(1568,599232499111764944048062873734),(1569,125908511481958),(1570,1630414672719790122),(1571,1044962121573064870),(1572,76171182131347190535766170),(1573,76171182131347188388020378),(1574,599232499111764944048062873743),(1575,127008760782983),(1576,1040450275608436886),(1577,131956428914822),(1578,123157785485370),(1579,1099011912359174291),(1580,1040455769877831815),(1582,873799495061913759),(1583,8486511180284925698087),(1584,9003105589342474756230),(1585,35737886384170),(1586,1121528813870399654),(1587,1040450824827379878),(1589,56524034363536096271450254),(1590,927847083938684992),(1591,1008919579114479680),(1592,131956428636239),(1593,1008911877231206464),(1594,1080969470195392576),(1595,69521499588903459315114023),(1596,8264843975289668640829),(1597,1080987069697146934),(1598,842261101920100502),(1599,1080990369439334479),(1600,7600896314770914394139),(1601,8855274911783164182555),(1602,1085496717980573866),(1603,119861130215514),(1604,1008893185533534238),(1605,1080987069696950302),(1606,1080987069697228864),(1607,131956429291584),(1608,131956832206950),(1609,927828392241012766),(1610,8929251051358054056050),(1611,564559297937638673671957897362),(1612,837768498281513018),(1613,986391134678106271),(1614,788217906391597191),(1615,788217906391621767),(1616,873795096478367878),(1617,68915893012529460567990440),(1618,123159128260666),(1619,7158183480145401471146),(1620,65289927187904619036795034),(1621,131955221053470),(1622,1094503367748239538),(1623,37783101309053012338475037),(1624,864790096045736000),(1625,58035339234529919429312576),(1626,113262583488576),(1627,9298276039463032791218),(1628,601696894284332867983982583872),(1629,123158187860032),(1630,7158151948349799022735),(1631,72844938756707060769087634),(1632,113262583357504),(1633,123159128309824),(1634,7084391984856363483200),(1635,8523413693231168536710),(1636,1080950778497720350),(1637,1094503917571063974),(1638,1094503917638443174),(1639,102816753819818),(1640,9298276039463032750258),(1641,139101106733120),(1642,101716571013289),(1643,126458870415439),(1644,837765749569536142),(1645,16108003425),(1646,138552290541665),(1647,133054732320865),(1648,136355548954703),(1649,136355549659256),(1650,1139539913509134509),(1651,123157785206842),(1652,968370137823658119),(1653,824254950485901447),(1654,1013397337601654926),(1655,131951194325071),(1656,4908875494824631247585896018624655),(1657,73450176591902203897405586),(1658,73146875099735434166681735),(1659,1080983763846643791),(1660,13826007137),(1662,73450730012249808406995078),(1663,73148055835466941607329927),(1664,1053962723422486682),(1665,138553499172988),(1666,15033983055),(1667,968374535870103686),(1668,837756402579759239),(1669,16107962574),(1670,4612122917624928157722),(1671,75264155684704447117074579),(1672,7600842272125008134278),(1673,123159933730906),(1674,74962256262181965846552665),(1675,136353267253345),(1676,136355548954721),(1677,113259899133976),(1678,7195099482442733838508),(1679,123155101302897),(1680,1058470170803527855),(1681,117661569392726),(1682,131956026753114),(1683,13826023521),(1684,1135028616763613340),(1685,8633787863964255625246),(1686,65289927304997658451706002),(1687,1040455770549117063),(1688,96768768532615),(1689,8892141388779454971934),(1690,1053944579802652841),(1691,123159128031262),(1692,8043492043707663343646),(1693,12765628834750780792858),(1694,990912328639144093),(1695,1117024664621359272),(1696,131957033476281),(1697,227056332267567),(1698,13355929156955920621615),(1699,8043492053604476100638),(1700,1094503917571219657),(1701,614090803558139179633424580776),(1702,1121523315976249510),(1703,5030631863957386563715866889134251),(1704,68613661539609205741576364),(1705,65894353330339971014918343),(1706,131951999180830),(1707,132501755133982),(1708,1121524412602171542),(1709,119861063303371),(1711,37782916841612276182507549),(1712,8929061902373466046630),(1713,1058472916629209118),(1714,1058432781501906974),(1715,129203220455454),(1716,128104850071694),(1717,64986920929204273545330822),(1718,64986662710816038026526806),(1719,4746653365566915461932288912244870),(1720,113262784815201),(1721,70730536080009972552138919),(1722,7158183480143924879494),(1723,73449327915570176206094400),(1724,8671001163217602461900),(1725,851281496925184150),(1726,69521204589668203077222534),(1727,824246703410618515),(1728,1094475325906346131),(1729,13356005721448725102634),(1730,9150666051479267508390),(1731,126457662546022),(1732,126458870505574),(1733,131956429406321),(1734,828762947488833683),(1735,824246703410593945),(1736,8707921672960638042284),(1737,12953436206),(1738,7158165463547801493650),(1739,7158160955549053804686),(1741,9298240006267967209642),(1742,564559297458000805908477755526),(1743,1116991675178483832),(1744,136902083346496),(1745,878302543322693718),(1746,12765628834200420999194),(1747,13355924648408021327914),(1748,129207314800775),(1749,981871590655615127),(1750,37783211917454912755327005),(1751,846779546229465235),(1752,968375087236792473),(1753,76171477315281164759933111),(1754,68917073748281861346967709),(1755,133054732320881),(1756,124806650757288),(1757,8412557571359201657000),(1758,68915929865476964466614406),(1759,8412526040113757872262),(1760,1040445326933483655),(1761,1099011914909573335),(1762,1094495120471548039),(1763,990912328102273181),(1764,1094478076094898346),(1766,896317493198766215),(1767,1094477526137757831),(1768,68915671629080378624761991),(1769,123155906158622),(1770,1044962121572728967),(1771,8634121186418619629703),(1772,101167351849095),(1773,842270998262898835),(1774,711651764051501086),(1775,9298240006267967250602),(1777,711653963410227230),(1778,136899801874462),(1779,968375087236792467),(1780,1040432681274720431),(1782,69823878640316744065187990),(1783,968375087236694151),(1784,1040437628540108969),(1785,66195846802871445708161179),(1786,1040418382992457758),(1787,8671010152272834715817),(1788,8523364137141049614495),(1789,8375664084311025746090),(1790,1121521114201645228),(1792,123705259589656),(1793,824246153184993304),(1794,810742502202212376),(1795,846779546028318867),(1796,8412589094906856038568),(1797,623995229164649726271867469996),(1798,927840490828922958),(1799,8486430115490425069607),(1800,828762948898177171),(1801,1288149350664855583),(1802,8265123242997524987979),(1803,32342160285471893740576790),(1804,1139516821147631786),(1805,133056342933559),(1806,963870386016215063),(1807,8633913996085943459883),(1808,1008905284121591904),(1809,711654509138894875),(1810,7896044219949998620695),(1811,409860004838195231),(1812,463901001343295510),(1814,9150620988537844391975),(1815,481935191867514911),(1816,8966144560948835467414),(1817,1094502817254269129),(1818,8966167083895043580058),(1819,7969961829224152457350),(1820,1139544311555645621),(1821,73450914497694500866375827),(1822,9298253512116429856951),(1823,8966176069101918019757),(1824,1121529911972405426),(1825,1135043461982658745),(1827,87971601793159),(1828,1441187618913443865),(1829,1099011912090706067),(1830,968380583989420183),(1831,10588994098295986184221),(1832,16242098231),(1833,109412398870107956040917039),(1834,138555110088899),(1835,1099011913835569335),(1836,972895731106341011),(1837,118761685672083),(1838,4464593986735927894063),(1841,190771374809119),(1844,136903559880790),(1847,14942425704640249831490),(1848,15053106169082507141186),(1850,117656066596950),(1851,117660697108566),(1853,9298276039463032807607),(1855,1094498968963342483),(1857,8296446400106602086429351135739938),(1859,8966067982160903987351)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577747,get4 s2577747 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577747 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xac461280d50d89 0x14f473487fa836b 0x39a445a41bb8ff2 0x6ee3fa81bb08de) (w 0x1fe2131c1911351 0x1fec45a853d08de 0x6ee0dd819e86af 0x96220ec39d13a1)) (q (w 0x96615284d90aa2 0x1ebc12c86190ff5 0x39d40ae87130fde 0x249455544298ef6) (w 0x11b633486630c12 0x156c23dc9930af9 0x11b623684fb0aaa 0x1fec4608dc9053a))) (q (q (w 0x33408786e889c3 0xac414c86c5016e 0x16643f68561053a 0x12f40c8802709c2) (w 0x1fbc3d7862909b2 0x9e25c847502ba 0x39d2270c1911889 0x1a1c0dd8429004e)) (q (w 0x9e0cf879710b6 0xb5415682af0c1d 0x17fc2a9858f0ffa 0x108c0a244298cc2) (w 0xd6415682af0fd6 0x8342bd857d036a 0x13ec3bd8555094a 0x1fbc3d784d904b2)))) (q (q (q (w 0x230473a815d0e26 0x11dc24384290ff6 0x19ec0dd84b908ea 0x1e5c0cf80270cc2) (w 0x1fac39d86c4804f 0x51620d841f085a 0x1b120cfc17111dd 0xa74158829701a2)) (q (w 0x9e73b80268377 0xc3a12cc34b1799 0x2bb46278b6f063e 0x107c0a287eb11de) (w 0x1eec28b851f0afe 0x132c0c8828503f6 0x1fb43d887f11296 0x167c3cb82a50b3a))) (q (q (w 0x9c3fb85910ffa 0x12640a2819e855b 0xab426b84fd0b02 0x1e5c152859d0fda) (w 0x1fdc2c887fd0b3e 0xc44d5419f804e 0x1cf218fc171055b 0x7921acc16f04aa)) (q (w 0x10a6018842382da 0x18042d98925033d 0x108a0cfc46f0bfe 0x6ec47744239bb2) (w 0x16443fe87b11192 0x15fa0ddc59f0f2e 0x23ba252c9310aae 0x2c641c9830f15fa))))) (q (q (q (q (w 0x22d446087b10fe2 0x51420d85ff0b66 0x1fac576853d0ff2 0x180449284a5083e) (w 0x1fec305877b1362 0x16743f6859f0f2e 0x165c1ab85910ffa 0x882272c0270fee)) (q (w 0x147c2be84e30326 0x10ac737865b09ca 0x67c492873f094a 0x1fbc3d789b10c02) (w 0x16743f688b50ffa 0x14f43fc859f0f2e 0xd5c305877b0ff6 0x1fdc2c885970fea))) (q (q (w 0x157456b4193804e 0x67e2bf8b3f0d06 0x165c45a831f11dd 0x348c25c80270fee) (w 0x1fec29e87f9028a 0x1ff42ce87ed0b2e 0x51601387f70b22 0x2d0c14282670085)) (q (w 0x39740cc8a6309ba 0x1dec0a2873f1a8a 0x64c29e815d0fde 0x12942ff86870b66) (w 0x150c16a8601124a 0x167c3cb85970ff6 0x16743f685910ffa 0x105a021c0270fee)))) (q (q (q (w 0x83406a829b09c2 0x10b43f586c50086 0x2494252841b083e 0xb542ff86010d0e) (w 0x23042c887fd02ba 0x167c3cb859d0fda 0x165c3fd853d0ff2 0x10e0c980270fee)) (q (w 0x67c2ac855715f1 0xa2456384c0828b 0x28c20aec5b30d0e 0x1ac043810d0ace) (w 0x107c3748173144a 0x1fac05b80cd0376 0x1b1410681b5052e 0xa7415282b10ef6))) (q (q (w 0x22d429e87f90086 0x1ff43cb87fb1182 0x16442cf85970fda 0x9e01387f70b3a) (w 0x3532021c0171449 0x67e237819382ca 0x13a40dac34709a1 0x99e3048b228377)) (q (w 0xc7e4d2885b1171 0x16dc45c4357854a 0xe7a26ec5f9094b 0x1952270c51d0f76) (w 0xe2a271c925129e 0x217c16743a7874e 0x108621087c2859f 0x13961698237050d)))))) (q (q (q (q (q (w 0x8f60e9823d0509 0x8f2277c34b16bd 0x26ba11ec8550b66 0x17fc46982370472) (w 0x76211bc2a5047a 0x3874374423d8332 0x107c06484e28a4b 0x154665b824c8a4f)) (q (w 0x149e06489110a4d 0x13422aac1a709a1 0x17fa2abc1bd0392 0xa122b0c2d51a86) (w 0x87456085678332 0xd6c1d485290286 0x16cc49285810afe 0xb545c185ff0c02))) (q (q (w 0x21ba0a1c41f054a 0x34c4603421d80d6 0xd6e0b78c230496 0x23ba1d4c53d0ff1) (w 0x63454e452980fa 0x156e2ad84fa8af3 0x89e113822d0495 0x15f634286091361)) (q (w 0x3b22d4c85b1735 0x83c5a040ed884a 0x16d619d89d88b63 0x1e522f6c1631ac1) (w 0x151c424460b98ea 0x107c406460d8a82 0x6fc165460f909a 0x76230ac2970536)))) (q (q (q (w 0x2c120ecc111113e 0x29f230cc5ff10b6 0x192652e845d078a 0x19241df83c11455) (w 0x192614e88e88783 0x134232ac41f0afd 0x79a278c1a909e2 0x173c5f746598062)) (q (w 0x19762cf88588cb7 0x1d9a331c4b10939 0x792341c54f0a96 0x2ec4349469d8312) (w 0x97c34b473d936e 0x1d4345425f936e 0x382203ac3bd1c3a 0x13b40da473f82b2))) (q (q (w 0x1fbe00580e0836b 0x1fc626582f113bd 0x20aa3fcc16b1601 0x20ac64a489d92de) (w 0x246e14e826291af 0x2112494c2970536 0x131c574497b86fa 0x269609d824a9327)) (q (w 0x1e524d7c591138d 0xcec52a49b793d2 0x211c20f88089383 0x27666a386fc93a3) (w 0x277e36882b1108d 0x28c636880bb1011 0x2956339873f0535 0xf0254dc37f1039))))) (q (q (q (q (w 0x2fc36143c18192 0x5a46b04a9d8fae 0x2a9e0cc87a0954b 0xb5c0ad825504a1) (w 0xa8c4344aab83ae 0x2b0e2a186d49583 0x5a45904ac78d72 0xbd4177849695af)) (q (w 0x2bbe2c7877095d3 0x38257cc41f120d 0x140724afd800a 0x2c8e09f89a49633) (w 0x20fa5a0c41f0781 0x941a049b99372 0x8e411d89708683 0x17fc11f85e28473))) (q (q (w 0x8fe29e87e48477 0x210a2f1c2c11c7d 0x17fc2724b5386fa 0x13962e3885b1202) (w 0x2dbe13782051b61 0x2ec617382e90f7d 0xa625daca1b021d 0xdf43c44b919722)) (q (w 0x18341d487fa97cb 0x183603e86328753 0x302623b81730281 0x303e2a685491ac9) (w 0xa5a612c41f1075 0x3431f4c5b840e 0x1f8426c87e298d3 0x33ee48e87fc992b)))) (q (q (q (w 0x1a0c3f9854d0eb9 0x1fcc2a388368d07 0x14fc379475d92e6 0x2c32147f38df6) (w 0x107c4034973800e 0x72c07f4d239082 0x13b43f840ff8592 0x22e437041cb861e)) (q (w 0x350e63987a28fe3 0x1cfa6a2c9050af5 0x152436e4d47837a 0x15245d94d4d8df2) (w 0x2ecc70d876c9767 0x196e32d86309abb 0x3596339800b09c1 0x36663c388b90de9))) (q (q (w 0x372e3c68199107d 0x378640685430ebd 0x20326f5c67309c1 0x20fc42686d517d6) (w 0x2e44c24beb8f1a 0x1e3442686d50df6 0x1e240cc883c9bff 0x1dc42a1884c9c13)) (q (w 0x196e32d8ab09c37 0x1cfa715c5451065 0x1b72722cd9b0906 0xe044234c0f981e) (w 0x150c3c64e5d8fd2 0x1f9a730c7531cbf 0x36644034e658a82 0x399e71787fe9b33))))))) (q (q (q (q (q (q (w 0x1dac734c5431089 0x1a4c2a686a69cd7 0x2c6dc8dea9cdb 0x2c00387189bd7) (w 0x39be6d5824c8e33 0x1f9a4b9c82912e5 0x39ce1bf869b07ca 0x1e3238cc8030e31)) (q (w 0x39cc22e4e7587ca 0x2eb40e18ae09ce7 0x1ac41f2884c9cef 0x39d673a86949cf3) (w 0x1b5273ec073149d 0x107c66e4e81885a 0xe144e84e8588ba 0x39cc20f8e7893a3))) (q (q (w 0x39e6740884c9ce7 0x189a739ce731d09 0x345422e46278a82 0x39943ea4d1588b6) (w 0x1fac2a588049ccb 0x20342a087ea9d03 0x1b542a086c48fd7 0x29fe5e48a7e9d0b)) (q (w 0xdf45e4cc950fd1 0x9046c24e8989f6 0x22a645487f68483 0x3a2e3f48c950b01) (w 0x192746c0b71469 0x3f607e81030776 0x167c2a0859b1a31 0xeee00a89828207)))) (q (q (q (w 0x38fa747c46f1cf5 0x545124e91856a 0x3a560b989831d27 0x2b7c46882471835) (w 0xe5c4b7846f1b0a 0x3a665df8a0e9d2f 0x5dc5338c0704a1 0x3a765b188d49d37)) (q (w 0x3a7428c820f0291 0x395474d826d1b72 0x187c2cd8e97156e 0xe5c2cf834b0abe) (w 0x2440a087409d37 0x1a4452983211546 0x37146038c1a9d3b 0x11dc5078bbf11a2))) (q (q (w 0x166c72a8e9d1d3f 0xe5c4b7859f1d36 0x2d8e5b1853a9d37 0x2adc5b18e4b0281) (w 0xe5c1a5855f0c3e 0x166c72a8e9d1d3e 0x25bc74d814f04e6 0x33e42cf8997072e)) (q (w 0xf5a4cbc10303a2 0x274422e4b63892a 0x203a74dc67113a3 0x21aa74fc78f0192) (w 0x116c74d886b870a 0xc844ac4e9b8146 0xe1442b85f29d43 0x28c22d886a90af))))) (q (q (q (q (w 0x265c0358e9a90d7 0xf5274dc59b0b3e 0x310c2898ea38e82 0x3a962438a530642) (w 0x5dc1918dd906e9 0x9442cf859b1d4a 0x7440138e9b049a 0x256274dccf90206)) (q (w 0x21ac4e84ea583a2 0x27460cc8be690d7 0x2f9e3c2853f0f19 0x18f42e78d9913a2) (w 0x522435c99710d6 0x2640488e0b1caa 0x274613b826d0486 0x11bc51080171111))) (q (q (w 0x24da6ccc2530aa2 0x1df2753cd99041e 0x173c47d8e130806 0x1b5c22e863d0c6a) (w 0xcdc1a3844f17d2 0xf540328b5f07b2 0x2c6461683870a26 0x83c7538a0b0646)) (q (w 0x2fa6051845b1b32 0xc841c783ff07a9 0x2fa456a886b14a6 0x9dc13680a308b6) (w 0x9c4e882e10b3e 0x265c67c8e9b0206 0xc8442b486b83a2 0x167c67c81d112b2)))) (q (q (q (w 0x40c013859b0132 0x274618483fe932f 0x94410781670275 0x21ac1398997049a) (w 0x382a435c59b1caa 0x379c0a0499784da 0x373c013859b1cf6 0x2fa61068e91132e)) (q (w 0x366604880990281 0x5cc1eb839b16f1 0x11dc6cc8a25092a 0x25dc013859b19a2) (w 0x744435820d17d2 0x14fc41b486b8206 0x37fc41f48378a7a 0x37fe29e884297d3))) (q (q (w 0x382e1908c431d45 0x37fe68c83851bfd 0x3a460e88ea1138d 0x310c3a085d91545) (w 0x3a6e6c284870642 0x20dc42485451071 0x21ac04c8e91106f 0x166c08180270b3e)) (q (w 0xffc52d8c669d23 0x294c19083d50756 0x28c22d81d119f2 0x3a442cd8103004e) (w 0x382e2438e0a8207 0x40c2cd886b106d 0x2cbc00f8c408207 0x53c55247218e42)))))) (q (q (q (q (q (w 0x2a96240849690d7 0x2112748c53f1045 0x3a8e4218ea18a7a 0x20d211fc23f0fcd) (w 0x3aa64218ea78a8a 0x36f2755c32107a9 0xffa6dec159000e 0x3ab61e883d7065e)) (q (w 0x197a55ec31b1579 0x16540814eaf966a 0x9061208cb68207 0x197274ec3971d39) (w 0x11dc6d941038206 0x167c332465d9c7e 0x25ca758c1030ccb 0x15040134eb3870a))) (q (q (w 0x3aca75bcb6f1d6b 0x395468c8eb70292 0x3ac42cf850b111a 0x22ac013450b8b36) (w 0x9442cf808b1157 0x166c758850b02d2 0x3ac629e86ae8a17 0x37fe2cd859f1bfd)) (q (w 0xb1c6dc8e451b21 0x142c6ff42c5858a 0x2bc1d88066858f 0x19e0458db107a2) (w 0x215a057c53f0be5 0xb1e163859b0b3e 0x13fa285c01f02ed 0xb1417181f7037a)))) (q (q (q (w 0xb1c13a866483ef 0x1b1a081c5950206 0x1262162ca4f10de 0x1352163c1690316) (w 0x2dc5da4665827a 0x39545914e458322 0x151c3744eb79b9e 0x3aee1788b229d73)) (q (w 0x3aec1b782ef1645 0x1aac1ef87f69d77 0x3afe4f188089d7b 0x1fda760c375138d) (w 0x1b12761c8350a96 0x20ea362c6cd0a96 0x3b1e4268ec58a7e 0x40c4e38c2f1d75))) (q (q (w 0x3aee08189690b3e 0x19fe33f88ff0f85 0x166c2cf8ebb10ad 0x3b262cd83a89d77) (w 0x31726ffcebb1bfd 0x32da62ecb2302e6 0x2de275dc1410486 0x9dc32f8ebb0a82)) (q (w 0x4846bf8dff1d77 0x11bc1204ecb8206 0x24c4df8cf88483 0x33e608181211d96) (w 0x126a765c53f107d 0xb846ff4ecd8a26 0x37fc13b88aa9d9f 0x1adc49b4ed18b3e))))) (q (q (q (q (w 0x33cc3484ed38072 0x45c08d8ed3000a 0x40c0e88ed1012e 0x1b6a768cecf19f2) (w 0x2b3276ac00502ee 0x38c49b8ed7872e 0x22d404b81170236 0x33e47678ed11daa)) (q (w 0x9cc13b810303a2 0x3b4c08d4cf99bfe 0xea4768c097022e 0x9dc08181d1147a) (w 0x3b4e7678cf91bfe 0x25c76a8c4d0235 0x7447678ed3116a 0x37fc13982770206))) (q (q (w 0x4546ee4cf999f2 0x30d60428c349bff 0x38d2701c0831c05 0x47c12b4e358902) (w 0x1d611a807484af 0x36ba6b6c3bd1ad9 0x8045574daf80a6 0x38ee1088e3a955f)) (q (w 0x31825fac09717e9 0x8b46bd4c61800a 0x11e623c8af09af7 0xb6a09cc13908d1) (w 0x27745b342db841a 0x2bc6237851488d3 0x368a5b3c0511bfd 0x346304da3801a)))) (q (q (q (w 0x4e623e813898c3 0xb6a47bc2a511ed 0x33c408d42db8b2a 0x4f2678cc31022e) (w 0x3ada6ffc093011a 0x40c764859b12d2 0x167c4554eb799f2 0x4ea75bceb704ee)) (q (w 0x944126820b1bb2 0x233c1de8da3012e 0x36c67f8d6c9d93 0x82c76480970226) (w 0xb8404b8251049a 0x44e75b8cf90206 0x301656680191809 0x25c67c811319e1))) (q (q (w 0x3aea089c1031d6e 0x197414b817301ae 0x9344cb8277056a 0x25c089820d144a) (w 0x40e0818cf91d6e 0x367a089c1c30e7d 0xdfc3f142778c4e 0x19762ca81028c4f)) (q (w 0x24da4cbc53f0d99 0x25c08d8d8d1bb2 0x33e626c881699e3 0x33fe2d0865d0be1) (w 0x147420a820f01bd 0x3ade17985149b1b 0x206a251c97d0945 0x3992764c81d0a7a)))))))) (q (q (q (q (q (q (q (w 0x7346cd4ecf8702 0x1b3405f88049da7 0x24ee0b1893a9dab 0x3b0276cc20b027d) (w 0x5bc6c24ec1803a 0x1dec1ee877e9db7 0x6ac58f8ca68ef7 0x5bc4b5835a963f)) (q (w 0xcfe30e833e9dbb 0x83423b897719a1 0xbbc1808a928c3b 0x3b8647d8aca9dbf) (w 0x3a6a2f6c14f0bd9 0x2d6461b8e0b030e 0x25a46d18c5c96b3 0xe5c2084e0b877a))) (q (q (w 0x106c36b83370823 0x2e426c85fb0bee 0x1dfc37688170556 0x2e414345f78d92) (w 0x17dc40c45fb8556 0x33cc56645f7903e 0x390c28d4cf3800a 0x2bac10783d7092a)) (q (w 0x33cc5bc839b0db6 0xef404b81170236 0x33ce67787108a37 0x305c7178e9d0ffd) (w 0x3b341294c17902e 0x2c3c0b983271a82 0x35fc08d8b79159a 0x3a6e1de809719e2)))) (q (q (q (w 0x2022579caf3061d 0x146a74ec83d1c5e 0x2b2228dccf11d36 0x197440f4ac987b2) (w 0x2fbc35d47518ea2 0x1cbc5074bef8efa 0x205a6c6c3971b1a 0x1c42733c6ed1cce)) (q (w 0x190c38e8e9b86fa 0x3b8e29f8ce29d9b 0x361e7718d871069 0x21143fb83dd1031) (w 0x1dee3bd878c9dc7 0x221a772c0bf1a75 0x221e2d0859f19fe 0x2072773c20b1bcd))) (q (q (w 0x19747644ee98a7a 0x21d26c9cd930b42 0x366444b4eeb8cba 0x187416d8e7b1ddb) (w 0xb6e4438d930b2a 0x5cc24a866f0275 0x25dc6688d99144a 0x395444382db1d1e)) (q (w 0xb6e2ca8d93041a 0x18762d08eeb0255 0x2c8a443c2e11c15 0x17ea4bbc0990122) (w 0x25dc12681fb09ba 0x1b242378d8d0ffe 0x305c40c44dd8bee 0x1ffa2fbc77f1026))))) (q (q (q (q (w 0x75c74b85e9094a 0x25dc128815b02d2 0xb8444386ed0bee 0x167c3dc8cff0b2a) (w 0xb6c095865d0efe 0x129630e8d930b42 0x1d443bf87b909b9 0x364c252851b0dda)) (q (w 0x165467f859f0c3a 0xb6c095865d0b42 0x1d462fb812a89bb 0x19742d087b912ed) (w 0x9440b481f6910f 0x13743a8846f110e 0x364c252851b0dda 0x165467f859f0c3a))) (q (q (w 0xb6c095865d0b42 0x13766a0849c83ef 0x7dc13982410bed 0x1874252851b0dda) (w 0x4ac32e8cff1b26 0x16842cf859505b6 0x340288d7483ef 0xbcc76f4241813a)) (q (w 0x81475942db85fa 0x2692252c1ed03d2 0x129436c85f79bce 0x165441b8e55116a) (w 0x4fa252c1f70b3e 0x20dc72a8423041e 0x18760fb84a50b2a 0x108c30e85f71169)))) (q (q (q (w 0x20dc72a84a503ee 0x83c6f344238b2a 0x16842118874894b 0x308c0298b228847) (w 0x7dc0b7896b0496 0x376476045f78846 0x167c0fb8c230bee 0x325c1028ec90846)) (q (w 0x17841ad805308fe 0x5bc611896b0496 0x7dc2d0859f0846 0x108e09e8d9a86b7) (w 0x20dc1ad85951d75 0x14641da8eac8bef 0xe6c575820f0122 0x22d441b85f70c3b))) (q (q (w 0x17de1ad82750b42 0x271a32ec0911269 0x5b40f287518062 0x167c2fb81f705be) (w 0x187475a45f786b6 0x69c23a82750b42 0xb7c0b781e11aa2 0x9cc0fb85f71db6)) (q (w 0x3aea443c59f06b6 0x165444387518ea2 0x35440d3847503ca 0x3b6c16f816f03c2) (w 0xd6c13981f70bee 0x2bec45648878b3e 0x83c30e86db04a6 0x12f432b85cf0ea2)))))) (q (q (q (q (q (w 0x2134422883f09b2 0x6440d38475110e 0x7940f084671aa2 0x16542fb816f1db6) (w 0xb7c0fb85a10b3e 0xd6c139827505c2 0x17de2d0887505c3 0x3aec12985130d21)) (q (w 0x11d42f8861d1b32 0x5bc76d81e1034e 0x9cc1708e210bee 0xd6c13682df04ea) (w 0x16542cf85a103ee 0x5240a582ca84eb 0xb865578cd085bf 0xd6e10689ef1449))) (q (q (w 0x17de10580911441 0x2c8a36dc08b16f1 0x1d4672a81411b66 0x221e20f867d0ca9) (w 0x24d6129805b165d 0x4f24bbca1d184d 0x269614c82970416 0x1832294c08b0a51)) (q (w 0x334322460d8106 0x222c16a49ef81ae 0x9a60bc15b1117 0x325e1ec83dd07a2) (w 0x33fe06c864b126d 0x14625a8c0c916a1 0x2442ee4d51871e 0x1b6e36d868e9b1b)))) (q (q (q (w 0x6ac6c9c20b0535 0x52c05182809b37 0xb6c36d8b23028e 0x10fc20a40a3877a) (w 0x1e646d287948db7 0xa8c4d94da58f42 0x39ee4dc82889c17 0x197a747c41b1261)) (q (w 0x47c6c74e9781ae 0xc141d58d7c9d67 0x16444254d7d8746 0x3b0629f88049d77) (w 0x4fa764c5f70145 0x6ac14d84d505e2 0x16441704d9b9b36 0x83414d81ab08ee))) (q (q (w 0xb8476488b485c3 0x215c22d8275106e 0x35f66be8c1285c3 0x107c76fc2a50289) (w 0x20ec2c888569dd7 0x2f9c29f879f1dd6 0x3342170c2e104ea 0x4f40a5813f09ce)) (q (w 0x13ac2814eef8282 0x58c0f04ef183d6 0xb847604ef383de 0x2a5e02d8a9685c3) (w 0x20dc20a83971169 0x162c72b4ef585c2 0x8343a88297073a 0x1e7c76f883a9def))))) (q (q (q (q (w 0x235277ccbe70a7e 0x83c4b485190772 0x106c77b8ef89df7 0xb8441b82751dea) (w 0x1992170c8570b22 0x28c4774665921e 0x33fe1de8cfe9deb 0x3bde02b80511441)) (q (w 0x14fc77c8c251009 0x15c02c851c984b 0x3bf405188b49dfb 0xb8422d827508ee) (w 0xb6c7774eff906e 0x20dc77f88b508b6 0xb6e1708ef710ae 0xc146dc84b51de1))) (q (q (w 0x146411788d502c6 0x16477e824d04a6 0x3954777805700a2 0x215c17082db0b22) (w 0x1b9a16dc8371dfe 0x113a170c6f51a76 0xa942934ef18e5e 0x18ac69d45279202)) (q (w 0x3bde0488e308c57 0x17e4169850d050d 0x48c08d450d8c0e 0x3c066d98dce9dff) (w 0x85a156c16d0559 0x53c0a6824f1bda 0x37b624084b71a82 0x1461683a31415)))) (q (q (q (w 0x30160028c048747 0x144c24e8d41049d 0xcc4bb4f03986e 0x14c62988d5092ef) (w 0x235229ac2050a69 0xe6c28e4d5187ce 0x1ac0844f05841e 0xbcc17783ce8213)) (q (w 0x94c04182809e0f 0x51c09d813f1646 0x396c5104f098296 0x30560488c149cb7) (w 0x30da3a0caa50e81 0xc842e98bfb0282 0x5046cc866e954b 0x15e4435466f88ea))) (q (q (w 0xbc41a28a0890d7 0xbc41a38a089e17 0x1d603a85249e1b 0xfb441787cf061d) (w 0xfbc783452587de 0xcd618b83349e1f 0x3c4633a835f1519 0x1cbc507866b156d)) (q (w 0x2e565ca876a8cd7 0x3c4e184839313e5 0x108a5bfc08f16fd 0x51c6c244238292) (w 0xe7445b4f158276 0x108e0a08422916f 0x108a78bc2b113c5 0x30ea78cc34b1512))))))) (q (q (q (q (q (q (w 0x1e3a78dc84f1e0e 0x1aec3c387891e2e 0x3c7e06b86429e3b 0x3c8641487c7061d) (w 0xbd4179800d1815 0x13e02780649e47 0x1d52792c5430ed1 0x3afc403425f84be)) (q (w 0x1e7c71487549d7f 0x541ea4e298dc2 0x13646af4f278032 0x1e843ca87a91abf) (w 0x3ca63d186bd0f32 0x1bd43598d5f0ded 0x10126afc6eb0dce 0x14fc3ef4f2b8192))) (q (q (w 0x28e47954f2d8fce 0x9a447b4f2f90de 0x32543f387950d36 0x325615289b291ef) (w 0x3cc63aa854d0f3d 0x233c1ea8f270655 0x325434f4f33812e 0x32563ff880d0f32)) (q (w 0x143279ac9c70ffd 0x3a2a79bc06b0c5e 0x19f63ca82a50cfa 0x3afa79ccb8318e9) (w 0x20fa79dc799054a 0xdf43bf4f259e4a 0xd9439784569e7b 0x217a79fca7708de)))) (q (q (q (w 0x35e27a0ce4900e2 0x24442714d7988fe 0x50e77581429223 0x113a7a1cf270e21) (w 0x46a7a2c303060a 0x1a6c08f80851e86 0xa942cb87e71366 0x114c20d87d90f2a)) (q (w 0x100a7a1cb7f0b3a 0x6642b384c110c6 0x1a1c47d85b30676 0x205c3e081428acf) (w 0x24942bf847d0ace 0x14144d885ff0c02 0x3c9c01c4143854a 0x150c739881c88fb))) (q (q (w 0x1cf446986070c72 0x32f4140456785f6 0x32a446788639a6a 0xa0c077811f0ace) (w 0x19dc0a08cd09953 0x46c1d6832b197a 0x2145678c9f07aa 0x46a739cb7f1e8a)) (q (w 0x159c04b8cf110c6 0x114c1418ca91ce6 0x47c739486396fe 0x16744314ca988a6) (w 0x50c09548638b2e 0x167427c841b10c6 0x51440641439e86 0x167420d81430ffe))))) (q (q (q (q (w 0x46a0a1c2a50b2e 0xc6223ec08508fa 0x150c41f89b90676 0x2cd449b48638506) (w 0x251404b8c251ce7 0x50c3d3879b0506 0x50e2ce8b7f0b2e 0x132c19585130db1)) (q (w 0x113c1b2835f14ee 0x25c1e883d5075a 0x32a464a85671e8a 0x47c23e4ca98836) (w 0xcac2898a1888fb 0xd941af8a770996 0xf441ea83ad089e 0x3252195cf45012e))) (q (q (w 0x106c654847d0ace 0x16742cb832b08a6 0x167c2ce8cc30286 0xcae2ce8d028287) (w 0x5143f341438286 0x18044d8447d8fb2 0x398c79545678a4e 0x11bc1b28ef09433)) (q (w 0x16cc4884c9594ee 0x26c4488c5ff0c02 0x34dc731c0c91953 0x16740a182a50836) (w 0x50c2ce8cc28287 0x50c2ce8d128287 0x385c79b8d3a8287 0x344e0648817128e)))) (q (q (q (w 0x374a0a1c59f0285 0x15343af4d378b3a 0x50e0a1832a9ba7 0xcae3ca82a51d15) (w 0x1d6c28d812711ed 0xa0c37387e70a86 0x3a2e1c08e6a91ef 0xa0c74584610a35)) (q (w 0x2bce4b78af28a37 0x106c0a1851b11ed 0x110c2238c3a8a37 0xe1c563896f079e) (w 0xcec26c89bb151e 0x251473582a51e4a 0xe1c5794a8f8836 0x110c22382a51376))) (q (q (w 0x357c37b86e10dea 0x50c20d88f70a36 0xee410c853a8a37 0x11c1c38519026e) (w 0xa1c795819703f6 0x16e447d8b1b0512 0x150c342867b0c12 0x1e543f3832b054a)) (q (w 0x141420d87db0fc2 0x16a408740478192 0x4ac0bd8eda826f 0x15ec15484670272) (w 0x19ec4dd84bb0b6a 0x18b447d838713a6 0xcec26c8d3b15e6 0x1e9c3d08443088e)))))) (q (q (q (q (q (w 0x2a3c1ab8f290f46 0x121c28d80c9008e 0x3cca023c1430836 0x866694819781c6) (w 0x48c08d8f271e11 0x15fa10cc0970432 0x1e7a154c2871176 0xa94195c7a70a7e)) (q (w 0x23ec2dc867b0552 0x1fcc0648f2b0c62 0xe6c42982190977 0x11dc3978a0f070e) (w 0x11e141841b008e 0x11c3cc857d1e75 0x39aa023c1430836 0x15f64a3851b86fa))) (q (q (w 0x32346718eeb1831 0x11e0a180471e6a 0x9d42be45b58b42 0x23de4bd881c9177) (w 0x50c2da88bb1399 0xdf43ff4047808e 0xcdc2dd45b58b42 0x156446945bb870e)) (q (w 0x18c46b386091b5a 0xe1c1cd87c30432 0x175c42986cd0f3e 0xa0c20d8d291e7e) (w 0x16ea2acc0470a7e 0x2b7c2ddcab909ae 0x1e8c41a82a514ee 0x2bca3e1c41b1052)))) (q (q (q (w 0x16ee20d8a770b76 0x10141c3821d07a1 0x1a1433d85cf11f6 0x1c7c3de8821163a) (w 0x324488879f0192 0x214c57582191ace 0x1f0c141841b0b76 0x14fc2ac8443088e)) (q (w 0x334210ec143008e 0x2c041ea8153048e 0x29dc237831b09ee 0x1e744a2879f1712) (w 0x1564223821d054a 0x8760a180470a7e 0x106c36a80bf1951 0x156610e87a7054a))) (q (q (w 0x106c3e1c2a51cc5 0x214c57582190df6 0x156422184470b76 0xa0c10e87a7054a) (w 0x205210cc0470286 0x2144141853f184a 0x11c0a18219192a 0x55c23f8cd08433)) (q (w 0x8662d08218843b 0x3cb466b853f1535 0x8660238219192a 0x1a142f581d70255) (w 0x135c0ad816f0b02 0x201453b866b1602 0xa944658de10a7e 0x156640688030836))))) (q (q (q (q (w 0x15643cc85b50fad 0x8640a18809008e 0x8662cc8d0a808f 0x1d6a023c0470286) (w 0x1da22acc7df0a9a 0x1ad22dac8330a9a 0x351469d45bb80a6 0x1ac79746b589b2)) (q (w 0x22ee13e8db08fbf 0x232e4f189051a75 0x20d2482cd2b0ded 0xdf440f4885910a) (w 0x50c0238e5c951f 0x251a0a1c45f008f 0x5143ec4b1b86fa 0x2c763f38795054a))) (q (q (w 0x5c612c51304a5 0xef477a8acd189e 0x251415288629877 0xbec2a1865f193e) (w 0x45c08d80b71876 0x218e12b811f010a 0xa940a28d130dd9 0x149c5354c3b9976)) (q (w 0x149e3d3881d0df6 0x2c741ec88631876 0xffc64a84530836 0x11c0a18f450766) (w 0x1e641ec8e8e90c7 0x218c3cc87ff054a 0x1f62431c143008e 0x33e440c467d8cfa)))) (q (q (q (w 0x2c7667b87fe94d7 0x2c7461dcf391831 0x325443185970cfa 0x50c02383d90836) (w 0xa2c1528aa690c7 0xb40fd82a90256 0x3c242a885b90cf6 0x1014429863111f6)) (q (w 0x47c08b811b016e 0x11dc25d42a988ee 0x3b0440642a98552 0x11941cd82a90977) (w 0xffc23b8a0f070e 0x2b4129827e8553 0x144c0168017035a 0x46c0788c111dde))) (q (q (w 0x95c26584d1022e 0x3be2056c085023e 0x2072078c8830506 0x3c447b425786fa) (w 0xffc141841b015a 0x3c429340ad8766 0xf6420d8f2d015a 0xaa425d835f06ca)) (q (w 0x113c7a284530836 0x218c0a180470766 0x3c62cb867c815b 0x9fe1ec841b1679) (w 0x2b407885971875 0x106c02383d90286 0xaa42cb8b1c8553 0x50c1ec841b01e2))))))))) (q (q (q (q (q (q (q (q (w 0x1bd2078c047015a 0x2cf43ca42a98c4a 0x144c45745278fb2 0x2dc08e8c11129a) (w 0x26c43b08911012e 0x189615288150a9a 0x153417d8e4b1b29 0x134a33ec5710ac6)) (q (w 0x19f4095862504c6 0x106c3cd82a5102a 0x9fc2cb8c7484c7 0x106c1ec852704c6) (w 0xd7c43180ad01e2 0xecc0a1844f06ca 0x2cf43ff40ad808e 0xf6420d80ad0f32))) (q (q (w 0x1bb2056c0470286 0x106c3ff879b0f86 0x9fc3f8879881e3 0x3c422e863d0b9e) (w 0x50c1ec841b015a 0x167c60c4047808e 0x3c613a8946815b 0x98e02382751229)) (q (w 0x98c28d859f008d 0x50c02380ad04ea 0x18a2023c0470b36 0x374c40240ad8676) (w 0x9fe2a6877084c7 0x11e02381431a05 0x2dfc1e880971815 0x134e29f86d48287)))) (q (q (q (w 0xa0c28689650546 0x3cbc373452790a6 0x3b2c41946258fae 0xc7618e88b28cfb) (w 0x3c923e1c593008d 0x23ec6f08ac71dca 0x5442408b2c8fe3 0x18841ea483388fe)) (q (w 0x214c33e80970676 0x11a310c4bb0836 0x2ca4388467d8b22 0x5bc61285e090c7) (w 0x22bc0988ed0915f 0x2ca42be809707a2 0x2fc15183189167 0x205c3648e150332))) (q (q (w 0x4ac6a189c70633 0x2b3c042857d115e 0x2c745bf88631166 0xf42431cb7f10c6) (w 0x2ca404b8ed1115e 0xc0c0cb8852915f 0x218c23b8ae308a2 0x1f0c14180470836)) (q (w 0x24520cbc67d16fe 0x2b4418d83d5012e 0xdf440948638fba 0xf5418d8ad11e42) (w 0x1134225857d012e 0x65c33e87c310c6 0x18847964197808e 0x65c23b8143070e))))) (q (q (q (q (w 0x38bc3d041438506 0x2df42ae8b50832f 0x1a6c04583d1070e 0x1b9c15189b3122a) (w 0x1f643ca87e70d86 0x1bb41518d128c43 0x1aa2431c79b0d92 0x34ec367883f1c16)) (q (w 0x22ce68a863511f6 0x2114151855d05a5 0x18c4304837d0da2 0xf441c3840514ba) (w 0x218c63a88b30116 0x3cd43108e230afa 0x50c3e1841b0cfa 0x2b4455e8e168abb))) (q (q (w 0x204c3ec88170dda 0x2af456846218836 0x189620d87dd0c4a 0x3c82154cf2b0551) (w 0x34541be808b18a2 0x15f415488fb0c6a 0x2bcc1c386210c4a 0x106c023844d0896)) (q (w 0x214429f8c7e8553 0x1f0c154844b9e5a 0x3cd433e855d0286 0x29da0a1c7c30cfa) (w 0x1f7c1ea42a98b12 0x14cc579831b070e 0x149e39a85268abb 0x149c05f84d31da9)))) (q (q (q (w 0xcac04b83d1070e 0x11c20d82a910a6 0x157418744d38286 0x11bc241836515c6) (w 0x149e023841b14ee 0x3ac02f8339074d 0x23ec2e08405080e 0x9a416985ff0c02)) (q (w 0x208436689650d4e 0xe9a2aec2830a7e 0xce42e080eb00be 0x1ac1628a430b8e) (w 0xa8c50c838707a2 0x157441686af0daa 0xf440458505077a 0xcac7968a19070e))) (q (q (w 0x388c29388530fe6 0x17e0a1841b09a6 0x20740a182a91105 0x17e02f80470892) (w 0x11bc1b28ae308a1 0x164451140eb94ee 0x17e02f80470fae 0x334a0a1c30316e1)) (q (w 0x17a154c79506fa 0x20ba02fc047135e 0x26459542c59d22 0xe9e2a687608673) (w 0x17a269c37d0ab1 0x30aa02fc0470b1e 0xc6c58083d50036 0x24522aec46f0a4f)))))) (q (q (q (q (q (w 0x388c143451b8a36 0x11c2ca805e8b83 0xc6618c879a80bf 0x245422e87f10c69) (w 0x308c13386308c43 0x4ac04588151a76 0xffc29f80bf0546 0x1e6c3648319128e)) (q (w 0x50c40e88170fb2 0x17c22f83b30836 0x117431c850c84cf 0x2a7436182a30633) (w 0x22843d146258f2a 0x22c1bf86248e6b 0xf6420d82670c42 0x117c1d9814307fe))) (q (q (w 0x3ac225426780be 0x11c22f867d04ce 0x2c1c363426780be 0x117c13387990ffe) (w 0x17e02f83d90836 0x17c224867d1831 0x19f44e3405f808e 0x163c023859500be)) (q (w 0x3c3c2274047808e 0x161417f83011caa 0x17e17a82f30a2a 0x8345324047808e) (w 0x291c37d426794c2 0x23ec3f386d5107e 0xb5c22285ff0a86 0x114a225c41b0e7a)))) (q (q (q (w 0x119c05646218b3a 0x19ec1c38687141e 0x1e241588f1d1376 0x1e1c3c786bb0ee6) (w 0x3c5c56346258ef2 0x249470d8f251cd6 0x251439e82d30c02 0x27bc15889068cfb)) (q (w 0x19f414e8bfd198a 0x1b1e61888af1652 0x19f23e1c2b11c35 0x112e20d89450896) (w 0x112c5758b350ea1 0x188431284570d8e 0x117c230841b008e 0x36cc678467d88a6))) (q (q (w 0x1d423efc47710a6 0xe6c3ef844b1e02 0x34a433e84770bae 0x11c310862508ae) (w 0x114c22f84610836 0x331415888ca8897 0x27bc483800f0e22 0x45c79380b71e3e)) (q (w 0x49c042892b11d6 0x1184229467d87e2 0x3c944658e6a8fbf 0x2b1a3f8c9151c36) (w 0x1fc649387f10176 0x1fc422287c31585 0x1116229841b128a 0x94c1ea84950aa1))))) (q (q (q (q (w 0xfc4222820d0116 0x111620d84530cfa 0x11dc4298db300cd 0xfc422b87df088a) (w 0x188402386250896 0x3c5a033c41b08a6 0x1dcc3c480ad132a 0x1de43c3878f0d76)) (q (w 0x112e3638d2c888b 0x25143f887c3158d 0x395c3ef844b0cfa 0x14642338053088a) (w 0x1cbc1f389fb0bae 0xc3418483ad0772 0x11c20d862100ce 0x18ea033c4531a52))) (q (q (w 0x11c5f3430d875a 0xd6a222c0671e7e 0x3c22225ca251402 0x214c04b811b0086) (w 0x299c42940439862 0xa5c52c814f1336 0x2adc278851301c2 0x24fc2ce85d70736)) (q (w 0x115c1b2835f088a 0x34a42298f3f061a 0x1114021845f00ce 0x1f7c22980671e7e) (w 0x1f5c2ce8a228087 0x114c2d084530086 0x19e1c089148087 0x96c3b5430d9cd6)))) (q (q (q (w 0x166402144458d56 0xdfc4a3404388a6 0x165c310c91508af 0x18965bf8b291a0e) (w 0x3d141d9859707fd 0x10c2ce811f0c4a 0x81c0d286728c4b 0x19f672c8d2c8c77)) (q (w 0xa5c7268b0f1191 0x1b1e0978ca50532 0x1b1a3e1cd31161d 0x167407780f9008e) (w 0x1a312c6250086 0x694103832712ae 0x1b1e14c82970e8e 0x32923efc089161d))) (q (q (w 0x3bc07c80470d8e 0x16741d9844f0616 0x251a363c6250086 0x17a431c87f188ba) (w 0x106c6528b4b1722 0x1b1c095859707b2 0x3bc07c80470c4a 0x339a07cc0430b3a)) (q (w 0x11c2f4c7790b3a 0xa6431d82968c4b 0x1b1e2ce86208c77 0x1b6412980910ea1) (w 0x1b1c431c20d02de 0x3282312c5970c4a 0x341c310488381a2 0x22860668c311c8e))))))) (q (q (q (q (q (q (w 0x83449480b70c55 0x205c3cd86ed0c42 0x39146e4462b8fb2 0x1b9c23e829d1252) (w 0x330466e837f041a 0x2284095862b0c42 0x106c2f4859d0b2e 0x189407c8043008e)) (q (w 0x5cc04c8a2481f3 0x2d2c068813c88fb 0xa740a245e99b92 0x20346f0847d0bd2) (w 0x16743ff85970efa 0x106c07c880f0f32 0x28a07cc043008e 0xe6c5f386c71e02))) (q (q (w 0x1cbc0238a0f0b3a 0x205207cc0f908ee 0x165c07c43a7874e 0x1886066898c81f3) (w 0x4e207cc59f01f1 0x19ec056857b11b2 0x18b447d897d13a6 0xcec4dd8403055e)) (q (w 0x36d4579413989b2 0x3cf4312c443088e 0x1e243c68139070e 0x1de43c3878f0ee6) (w 0x18ae243841b0f06 0x2b631689d30159 0x3c9419d84031cd6 0x106c23389151c36)))) (q (q (q (w 0x2fec58046c7870e 0x228622f8b890636 0x1e744148139105d 0x386c4508139904a) (w 0x2bcc1c386c7122a 0x121c20d886308be 0x19ba22fc4470886 0x189418d86c708fa)) (q (w 0x2e22312c47f1712 0x189422f8db50a4e 0x106c48a8e1b0272 0x18945078387090e) (w 0x162c2f441398886 0x189409c847d14c2 0x110e06881408273 0x3e431581390b45))) (q (q (w 0x1e2209cc0470086 0x231a22fc7791e7a 0x5943314527864e 0xc9c0b8849e8c4b) (w 0x34409e82948c57 0x207a331c7471192 0x86409c466f94d6 0x4e607c8d2501f2)) (q (w 0x3bc14b85131599 0x7b46b4818d05c6 0x5c4315849d096e 0x117c15b8663064e) (w 0x40c73040ef8b42 0x2452081c77f0256 0xadc2f481ed8afa 0x16847a280ef0206))))) (q (q (q (q (w 0x10c09c804701f2 0x40c23e81ec856f 0x16847a280ef008e 0x11c07c81390086) (w 0x3be07c8219056e 0x136420184a30c59 0x1e243c687850676 0x106c3bc87870f1e)) (q (w 0x198c78088528207 0x1cbc50783870206 0x10c07c80ef08ee 0x29844294139808e) (w 0x40c09c84770b16 0x11dc3978a0f070e 0x40e02380f901de 0x12ea09cc0cd19d1))) (q (q (w 0xa6a077c0ef0206 0x166407741039192 0x7b646d86aa81df 0x17a407a813d0535) (w 0x342a15bc20d0db2 0x2f9a077c0f901de 0x11c077859d192a 0x175a07cc04706c2)) (q (w 0x40a171c3ad0766 0x2f62081c0cd0272 0x198c14a8a8b0a26 0x2d433e43b38356) (w 0xa6c6fd82b70a26 0x3ec15f8c4b1626 0x118408183b301ea 0x111c2ce8d791412)))) (q (q (q (w 0x2d607781ab0086 0x3ee1b2835f127d 0x325407d82e3089d 0x3e407780b51e8a) (w 0x19ac6da855c816b 0x1674429846f1066 0x40e02180ef016a 0x2e2457583390ea1)) (q (w 0x40c106821d1b6a 0x214a021c0f90086 0x40e0778043192a 0xffc0b38b6f1b71) (w 0x3b246cc844b144a 0x113c133835f09e2 0x3bc64a8f4505c6 0xeb41dc8e56843b))) (q (q (w 0x40c0fb821c84cf 0x10e07c80b50086 0x165c5f240b58b32 0x10c02387790efe) (w 0x57c3b540f9816a 0xdf41d34103906a 0x10c2cb8559110a 0x7de05a80ef192a)) (q (w 0x3e42788dfd1dd9 0x113c1b2835f0996 0x32547a2804305c6 0x10e0fb80ef016a) (w 0x1de467380b58b26 0x150c4174047808e 0x3e6038896c81df 0x23da0fbc5910085)))))) (q (q (q (q (q (w 0x7dc05a89cd0a86 0x1d6c5c0876083ef 0x7de05a804303ee 0x11342c4834d127d) (w 0xaa6154879a843b 0x7da15bcd390de9 0x2de20fbc0430b1e 0x11dc6cc839b08fa)) (q (w 0xef42c28a611cae 0xb8e0fb8043008e 0xffc22580990145 0x1c1ad40a38c3a) (w 0x22c5b78db104f2 0x114418580fb0146 0x83405a814301d6 0xb8c02185e304ce))) (q (q (w 0x2fda051c1f7008e 0x3340c8812b176a 0x8745a58dc9016e 0x164405184490586) (w 0x10c0fb82e3008e 0x10c2c781f704ea 0x1524424404380be 0x14f43b740478a86)) (q (w 0x4f202fc0470eda 0x28e12986d90122 0x94c12a81fb1339 0x33aa05ac16f1846) (w 0x62446b40eb802a 0x50e17a8eb681f7 0x1d670e80750db9 0x35920fbc01f1b99)))) (q (q (q (w 0x277210ec8f90a5e 0x1fbc52a4267921a 0xd7e30188da85c7 0xe8a1b2c0151809) (w 0x2fec61b43b390c2 0xd141a583e908ea 0xecc19087cb1056 0x35747288321008e)) (q (w 0x3e46a643b3846a 0x96c23a8c2b17a6 0xfdc1f486ad068e 0xc8402387cb1056) (w 0xecc11a8d5d1ca2 0x8d46ae87cb154a 0x1e921d9c3b31ca2 0xece02383b30b36))) (q (q (w 0x19d2223cf271549 0x8d46ae8e510766 0xb5c11d896c8767 0x210c1d98db68477) (w 0x8ee11c823a8897 0x11e02385970895 0x206a225c2b10afd 0x164320444d86fe)) (q (w 0x96c07c4451822e 0x117e1f1861681f3 0x3b2230c2b111d1 0x118c22840ed8176) (w 0x254c52983d5005e 0x1db404b88370642 0x36dc2cc83a9008e 0x582228c59d1086))))) (q (q (q (q (w 0x176c5068dbb02f6 0x56c2d5825104a6 0x43c0eb81d50046 0x1b4037885b10aa) (w 0xb5c4b685ff00d6 0x15e449d847482c3 0x94c5068dbb0312 0x25b20bdc16f1846)) (q (w 0x4ac0bd84a380d6 0x20ac356826902c2 0x121c42487290f92 0x166413a87a5106e) (w 0x114437c80470eda 0x36dc2ce884282c3 0x12ee0458b930642 0x1e94356826910f5))) (q (q (w 0x2124023876d04ea 0xdc34e44f18b32 0x8940028a530502 0x308c1298b2f126a) (w 0x24d45ff455d82de 0x2dc42a81d702b6 0xb5c087880b0bfe 0x20ac2ae874d1172)) (q (w 0x1e2c22886f9106e 0x9d43d286ad04d2 0x2124023876d0752 0x13c457d859909e2) (w 0x2e45438b9689e3 0x1be40b084f08abb 0xea441b84bb08a2 0x586023876d0b32)))) (q (q (q (w 0xe2a228c2031bcd 0xea21d2c3a5077e 0xe1440d44bb8b2e 0x15f642184f182c2) (w 0x26457f45858b2e 0x162e12a896c8b13 0x9341e8822b075d 0x584226422b8b1e)) (q (w 0x167c42143af8fca 0x1902226c7a509e2 0x1be22d5c0990122 0x7ac4d645d792da) (w 0x185e05c810e8bb7 0x17b230ec0d50259 0x9a44b646418312 0x19ae04586f90d5a))) (q (q (w 0x11346118df900d6 0x161441b88490752 0x175a34ec0470eda 0x11c3b6806b012e) (w 0x176c46b45d7889a 0x175c1298189044a 0x206c0f0869d04aa 0x20dc0b783a902c2)) (q (w 0x175e023876d0b0a 0x212a07dc1bd01f5 0xa942edc10515a2 0x13402b8b0112ce) (w 0x1e2c5978475050a 0x6940d381c1037e 0x64422687cb1056 0x5bc12981fb0bae)))))))) (q (q (q (q (q (q (q (w 0x11c3b68585106e 0xdf428188428d3b 0x257c26283210fca 0x235c2bc818d08ea) (w 0x206c2ff85b30d3a 0x89407d83a902c2 0x20dc0b7825104a6 0x175c023876d0b0a)) (q (w 0x212c2c88b5281f7 0x1e2c19088d30fca 0x9e40c6817b12be 0xb340b0881b1056) (w 0x94412a80fb0752 0x1db42c2883702de 0x176a0bdc44d008e 0x234c02680571602))) (q (q (w 0x1e2c597896708ea 0x235c0d281a70382 0x3ec169829d02f6 0x175c22687cb1056) (w 0x944129822504aa 0x1db42c2883702de 0x25c335404d808e 0xea4424804d00d6)) (q (w 0x1134023876d0b0a 0x3ee50d8110809b 0x12ec02385ab0ed9 0x267a0bdc4f11086) (w 0xfc011801302fa 0x44408781d703aa 0x131610f85cf0bd6 0x16b2278c39914a5)))) (q (q (q (w 0x75401f80130046 0x2154088810f03ae 0xe8c4ac401390b6 0xf543568881068a) (w 0x212433a832104d2 0x1f2c41585970752 0xb5c1d7817b009a 0x165c41b4023889a)) (q (w 0xc3a011c0230b0b 0x30dc63384750376 0xf540ad81910756 0x294c19081d703aa) (w 0x1343a687cb1056 0x21542c284bb02f6 0x8e1d780230bfe 0x242c0ad89350829))) (q (q (w 0x1b4c4c686ad04d2 0x202c20d842d19fe 0x206c1528eeb028a 0x1343a6844d02c2) (w 0x11c3b68a3d02f6 0x165c42480230b0a 0x21220ddcebb0f16 0xac421681450b2e)) (q (w 0xebe22681611036 0x177466f8c2f1e11 0x2124134898702b6 0xb340b0881b0f96) (w 0xebc36986210d5a 0x6ec2c285911096 0x5ec01180470eda 0x165c226804d0e9a))))) (q (q (q (q (w 0x11e2011c57d0976 0xb52023c4fb0302 0x13630482d7098a 0x58630485eb1555) (w 0x9420bdc22b0ae9 0xf540bd83310966 0x45a0c0c3f704fa 0xcbc5174125824a)) (q (w 0x8ae2cb87a28377 0x48c63e4331870a 0x113620f8402875f 0x4fa23cc99b0501) (w 0x82c6ed44bb8cb2 0x2b60568ab0898b 0x1c222bec5970f4d 0x77c1ba45858132))) (q (q (w 0x16b616d87a68b57 0x9340b6820b0275 0x165c4f445d784a2 0x188614e89e28bb7) (w 0x1e6a335c5911a85 0x1e5434ec37f1422 0x1b1e13d824c8d5b 0x127a2edc5db0f4d)) (q (w 0xcc43cd46f982de 0x1ca651c84088663 0x2f1a3a3c0071b39 0x2ba23a6c747034e) (w 0x1cf412f44a98952 0x1db678387b084bf 0x1e2e088895506d5 0x1ec606487291171)))) (q (q (q (w 0xa223e4c3890809 0x8a47a047cb9206 0x8a63cd87610d42 0x138a3f2c0d109c1) (w 0xf1408647ef884a 0x206e05d8b469017 0x1172415c8690219 0x153c3b44833883e)) (q (w 0x1640a548358fea 0xc9409e4849969a 0x18ec14c8bdb0c4a 0x218e1ec8ba69097) (w 0x69415a81e9194d 0x22be03a896c9143 0x196210ac05b0429 0x53c50348b382e2))) (q (q (w 0x23660d7829491af 0xeb42058059073d 0x17be30985ee8817 0x1932309c1110db9) (w 0x23de1b98375065e 0xcd2485c0df0829 0x215c40c433587f2 0xfe60b7858f0b26)) (q (w 0x36ec4b9822d0499 0x28fa488c1631052 0x1bdc1268255150e 0x5b405b828f1e3e) (w 0xad43d183f9108e 0xad648882bf0da2 0x6fc15a8a271d51 0x269215ac16f1222)))))) (q (q (q (q (q (w 0x244615a816d0f8e 0xad46e4816f1d51 0x25560688642927f 0x2fe249fc1a5127d) (w 0x1e8c62b88450a72 0x954136822f04e2 0x10942eb86d1108e 0x25cc32180dd1012)) (q (w 0x211c0b187c7127e 0x255436882b507f2 0x94415ac16d1222 0x33540e2897287f3) (w 0x9d229cc22d03c2 0x29b413a45d78b36 0x28947514275856a 0x313c4b04911856a))) (q (q (w 0x289423a8ea9127f 0x244413d8973034a 0x82c321820107f2 0x2a1c16b4955856a) (w 0x1bdc4b2c0b712b3 0x224401685391782 0x9ec4b981a512aa 0x1e8c1fc82551222)) (q (w 0x82c100864304ea 0x9e44b94275856a 0x9d412943f984de 0x24c3214275856a) (w 0x29ea15ac275011a 0x904488c111053a 0x1f1c66a8d310146 0xad437b825500d6)))) (q (q (q (w 0x90c13987a30312 0xfe44b98275048a 0x9ce25186f68483 0x9d412a87c71b2e) (w 0x190c0468272856b 0x9d412a82b5002a 0x906120826d0f46 0x9040d285390529)) (q (w 0x90613a82450486 0x5bc2ec8477146d 0x190a121c1ab1642 0x9d46e78243098a) (w 0x26432142418482 0x151c3fb426d8122 0x210c13a826d04e7 0x2dc42f42418482))) (q (q (w 0x1ac527427585aa 0x1e3412e8772856b 0x2024064878887f3 0x251c04b85f08a73) (w 0x206e727881a9087 0x8a4aac1ef17c1 0xe1c20449678a8a 0x263605b810e92e7)) (q (w 0x34024caca8705a9 0x22424cec0dd0e4e 0x267e0d581e30306 0x18fa294c0870a51) (w 0x7ac33949ad92ce 0x80477981e1135f 0x26b624389ac9367 0x8344d6896b18d1))))) (q (q (q (q (w 0x91e105813f048e 0x190c4d6c37d0e39 0x26ee38885970b32 0x9c4e3c5470045) (w 0x91c04c820d13c7 0x1bf448284fa848f 0x151c3cb4a018dee 0x284675e8818940f)) (q (w 0x28663d189df05a9 0x1e6a50dc9d90dd9 0x6ac2664a2398f2 0x290e08886f69473) (w 0x1ffc73e89030b81 0x1a843f686c90dda 0x26443d645c18efe 0x2ec4058aca948f))) (q (q (w 0x241205dc8fb10b6 0x24942c080bb0a66 0x10944e385ff0c02 0x2d2c1068e6e8a67) (w 0x9544d8829d0d76 0x239c2c0c2d705aa 0x1af435980731017 0x271c2a786b90d12)) (q (w 0x165c29946898802 0x1bec37086f30562 0x15042a585ff0176 0x1e8456c87a28a67) (w 0x146423785970a3e 0x2d2c07080591dfa 0xa741558773041a 0x2ec2df867b01da)))) (q (q (q (w 0x1e9c3aa86e10f3e 0x39c2128533134e 0x15042a589c70a9e 0x136411540bb8802) (w 0xeb4072810481cf 0x2bc447c83b1072a 0xe1c3d840ed88de 0xec619b86e10457)) (q (w 0x18bc08683c50811 0x7ec14585f90b6e 0x1dcc06483b10a3a 0x2a846b283b18352) (w 0x11bc0c88337153e 0x39c3d0894b15c2 0x10044e383bd09ae 0x153c3aa85410f4e))) (q (q (w 0x152c3cf86e10f3a 0x1b840c883b081cf 0xef46b28e77066e 0x11bc5508a9f0f3a) (w 0x153c3aa85410f4e 0x271c2a5879f0802 0x1e5418887be8763 0xc3c25783f310fe)) (q (w 0x3b43b9852d0192 0x2f40e781cd1c7e 0x39dc19b83b1099a 0x11bc54f8aa11aca) (w 0x1e9c20089c7077a 0x1e742a787550a82 0x152c3cf86e10f26 0x1d540b789aa81db))))))) (q (q (q (q (q (w 0x73e2a5879f0a9e 0xa9c23585ef03fd 0x153c144828b1b06 0x2e220ffc54b0a8e) (w 0x7140e38105066a 0x1e8c0ff819103c2 0x9ec138800b0b2e 0x247c125804900a2)) (q (w 0xc4384803d041e 0x1e742a087a7138e 0x153c3aa816f0f26 0xdaa024c54b0f3e) (w 0x1e546d2833b0786 0x253c4ed88f50092 0x43c2e385cb1202 0x1e6c7178737039e))) (q (q (w 0x100414180c91682 0xafc6e440498f42 0x9ec1388deb1966 0x71e3ce816f1642) (w 0x3440c8898109c1 0x8341de8b4b1b92 0x9ec56b41cf938e 0x236415d8cb083ff)) (q (w 0x173c7468696854f 0x73c6e7865704fa 0xa9c15f8b4b0bd2 0x1dcc10681c703fe) (w 0x39c07687a10092 0x1d543c986e10f3e 0x153c1de87a70d7a 0x10042a0854b138e)))) (q (q (q (w 0xdc43f140498176 0x13046c18da7066e 0x542338dc90322 0x5040b98a25003a) (w 0x100410683bd09c2 0x39e4e38b4b01a2 0x1bd4076c85f05ad 0x1ac43b865701ce)) (q (w 0x373c0b98255144a 0x34427085970282 0xafc71f8b4b016e 0x271c1068401077a) (w 0x93442d810881cf 0x1a242c0827d0bfe 0x39c3598615016e 0x12405d85770802))) (q (q (w 0x39e4e3820d02a6 0x38fc5a584770fc9 0x8341de86c5057e 0x21c51241c7938e) (w 0x17a46e781730502 0x39c36a87cf057e 0x2ec2008541038e 0x39e0a68153138e)) (q (w 0x101426c861b0681 0xefc11186110806 0x11741be838307b6 0x151c318863d0d0a) (w 0x153c3b187570a82 0x39c5d041c7883e 0x43c36e41cf8a9e 0x1dbc2cc81ce83ff))))) (q (q (w 0x39e2a0854f01ce 0x73e5ef81931ac9 0x1d6c49286211095 0x290405b837d0c6e) (w 0x71c2e78111021e 0x271c5ce8761083e 0xef434185410ede 0x2f3c2a787590eca)) (w 0x271c0e7846f0ed2 0x1a0c2a0876f0802 0x73e2a78765077a 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,36271648864107700827897895),(1,14647012050793696149510),(3,1026919682631073927),(5,1026919682631073939),(7,128652659441770),(9,15238852613418722279455),(17,1982578),(19,1753174),(33,1094496220117393614),(35,7464223873909382567510261274869794),(36,7084261361771176714304),(38,130869909619371662761017375),(39,954879131560116373),(47,16644980918),(51,136353267761265),(58,963870386419859479),(81,64986920965243517535608998),(86,309519165923793816569373777949),(87,131956831363169),(88,1139545412208287850),(89,554662426678488026638034608278),(90,571983612963129057768741756954),(93,7084261361771176714269),(94,129207784546474),(96,123615100291544634567647238),(97,122407096840658888262115334),(115,58035339202995373101244503),(117,824254950485975175),(118,292764764185247766),(119,16644874295),(120,136354475810912),(124,35737819144217),(125,25841342078998),(126,465519862336850895076083253388),(127,41875144472763757057525538908229812372),(129,8855473083357954695207),(132,157240296464410),(137,1067478468093370536),(140,1013416029702013070),(146,869282149592932502),(149,1425454),(150,68915671624569631903293594),(155,562985691508891674),(156,7932942221043364503687),(157,106663836270726),(158,106664104706182),(159,106664641577094),(160,15234908294),(161,16376553667),(162,4612231007314788229180),(163,106663970488454),(164,106664238923910),(165,106664775794822),(172,107214464712872),(174,1022604971449958754996294475818),(176,1950159254032228399),(186,819750800968704134),(187,1035923583082487942),(188,8486322025257252274310),(189,616567288136468207895427080342),(192,616567288431679163469495738518),(201,1121523315976298665),(203,70729244407042865610743839),(205,2170465435547780508135207559380998),(206,13355924648406880313355),(207,9187573052624927580329),(208,6863017558368784269427),(209,10994736881380184383498),(214,102266259734699),(215,128654538801323),(216,128655344107691),(217,128655344124075),(218,1139539912234213546),(221,1058466323519627465),(227,130570703696234863483641943),(229,626468692683038006252437831874),(231,463044587274659802099556737055),(236,211692274780987414),(246,10552618557642832797727),(251,109413756493959),(254,74962256293718159898493070),(255,1288129559589732378),(265,837769598330101906),(266,1089987120515678387),(267,1089973376486105234),(268,16712073422),(269,819742553758810166),(270,5050921699085469258634026959601832),(272,562985691509022762),(275,103916131229862),(276,4543799551110257259754182165364767),(277,950309554120777759),(283,4611978784842451378218),(284,31339772764191),(285,35737819275295),(286,1360145915297783846),(287,136355683876942),(288,1080966727188471920),(289,73449143452635238231269527),(291,102816619585687),(299,1117015860944183375),(300,1058466873409659027),(303,1116998272919207993),(305,126458468417626),(307,986395533261389980),(309,614054529363309102598229131288),(310,1080982120351064176),(313,131955757572208),(314,698093680397115414),(315,1117010367413059752),(319,138550679928935),(340,1139533864853045312),(342,8634008573885799587975),(346,1288112510515535901),(347,8634058098081557733406),(354,16644882661),(355,1040455771018895529),(359,2398346976348290105366),(365,9150620989088540336225),(367,76169484837217280086655110),(368,856725236946700783730016108570),(369,564566551271195428713596698780),(381,12215115830),(390,136355549659318),(394,972895731106570441),(396,3712052368799887024581642130251802),(398,8412683683695116361863),(399,409863304245633055),(404,963883583378350214),(405,136354878455872),(406,1089990971155439762),(408,136904231616576),(412,972895730502393991),(415,15052948530999511834634),(417,12175328519691929477130),(422,119860593524939),(423,128656686547147),(424,128657491853515),(425,128657491869899),(427,562999985562935327),(428,1040432130981044275),(429,73450729886136376067539078),(430,828762947891437703),(431,194067493543961),(432,131955221282874),(433,13624508557),(434,1089990971020664967),(453,34458075595187426402336786),(463,981902380739747986),(464,623994928667413969166757707983),(465,8929206034605582499975),(466,4206308057702352912402),(467,126458871070816),(468,16644980950),(471,1013412731167154326),(473,133054799429687),(477,127007485780103),(480,3579082731498989117471),(500,9187505488733838868674),(505,1121523315976560841),(508,9150449853946866901047),(509,123709622239385),(510,1117015867454570701),(517,121510397894811),(520,1094495670428688586),(526,1094495670428459155),(528,12765583798204147130397),(529,9298240006265819512966),(532,932345739992227975),(544,9335079445721964413122),(545,1022419930287661190),(546,8855256894083166642233),(547,8523368657784717983887),(549,14020088509750529499165),(550,12765709902292852555850),(552,968375087236817043),(553,1135030266232520860),(554,1094495120471548054),(555,136354475720783),(559,123314123386405014953541657),(560,562985689629827094),(562,119861331779735),(564,8412701696994047139994),(565,194621209362531),(566,4612231016111954993212),(568,68613440138143526198296711),(569,16242229475),(570,16242262243),(571,15705358563),(572,74960485208106159719006360),(573,4612208495362153349176),(574,8966158069546815512711),(593,83017490432031),(594,1094492919300546707),(595,197920146923559),(596,136905372786883),(601,1080992019110232231),(602,1117020816129196200),(603,1117024664621220008),(605,62569069307998211073687698),(609,4612122915974116999197),(610,842273747041968275),(615,8670987641972487217325),(617,1035941176207614049),(622,8855477606204808044710),(623,537330963897042314827213840540),(624,8966135553199758000274),(625,1032515441575152628765896966170),(626,10588723865274370416666),(627,1139543212648317098),(631,8670987648569691291822),(632,8523382168583599734931),(633,1135039063399415980),(634,1080994218401956011),(635,1135039063399170220),(639,1135036313881682090),(643,131956429471830),(645,1035937327380496551),(646,129361814882671981649944602),(648,134704335896755),(653,1117024662809133153),(656,1040455772629491847),(658,8302012232500166361208),(659,1044962121572802695),(660,100615582834774),(664,1139544310817661106),(666,8966135550450710536373),(667,76473708738656327737770163),(668,8855419042361449373723),(669,1135043461982617780),(680,76171477315281164491440278),(682,1062978718233125037),(683,129206173704365),(684,126457663111246),(685,1657391190910009401),(686,35738087579677),(687,1058466873409683663),(688,481920898283561007),(691,73446855664506345747865631),(692,1117015867252736089),(700,1040455771153162409),(702,132504037032000),(706,7932964743439010906176),(708,972895730905047175),(709,101709187899414),(722,14351864145614343323654),(723,173176235835430),(724,157788307726395),(725,932353986262294695),(726,74961887183172657987985472),(727,15089887040847405711394),(728,1094498968963309715),(729,3383611),(730,128658296979562),(732,3547451),(733,102266997989527),(734,3449113),(736,37222805977165798200087628505493766194),(737,1121496369283588150),(738,136355549855856),(742,23018872888),(743,3547423),(744,68917073748282960992985282),(745,1040450275608486035),(746,3187043),(747,1581239),(748,14161338519),(749,105561169977408),(750,842273746773524627),(752,74962256293718161173700783),(753,9335147005211651268781),(755,3481903),(756,73449401725068868234485894),(757,3547439),(758,8929061902373466005673),(760,136354475982944),(761,131956831207521),(762,2744635),(763,69521167570066619963170950),(765,11585118260681968443421),(766,9798991939),(769,2892063),(772,3547457),(773,1080977173152276544),(774,824242854582861854),(775,9298276025712023183453),(777,1288129559589732374),(778,76169411027718040785748122),(779,157234122448925),(780,176477455179807),(782,68916852234211894783967389),(783,968389382498762887),(786,1121523314097250473),(787,131955220676705),(788,13356005721448725102666),(789,1040455773166362759),(791,3514715),(793,86871217586206),(796,3514721),(797,73450656103665879947215002),(799,126453636186214),(800,8929061901823307538601),(801,131951194325104),(802,85771705958428),(803,563008781655957551),(804,103908211154966),(805,100615985487958),(806,1026942225639629000),(808,4169450608248966889514),(809,2973999),(810,14020088509750865256508),(812,932341341542989959),(813,4612167953620597465117),(814,986407080079843475),(815,136349240836216),(817,8965991421517195616390),(818,71032730821593108833255558),(819,10551947485560669921311),(821,1139533863912595520),(822,29058670652),(823,9298240005718076661856),(824,23689682966),(825,1026919683100868776),(826,127008023109834),(827,8523377663334973759667),(828,109414427451538),(830,65289927304997659861041304),(831,37782326473739374294351901),(833,15436791990),(835,3383659),(839,83572682702872),(840,1040449725516931207),(846,12885549120),(854,13825998912),(858,309520072839559989372977274906),(859,1040449725315375251),(867,1121496924475957398),(875,1135030266030686301),(876,968374537145409671),(877,1139531116342124698),(888,136354475917432),(892,1040455772025577647),(895,27917541402),(897,100065357119542),(899,102264380375098),(900,105562915258432),(901,1441187618846343197),(902,981886983818403975),(904,113259496652878),(906,1747451636638908482),(908,981883686357368922),(910,123155101302880),(912,599232500034174211926862971030),(913,1053945129088696474),(915,1053958323832209555),(916,1292583126337929242),(917,8966104026902922125513),(919,133605831188693),(920,1135006073687965820),(922,8855301932278463569979),(925,1094495670428213395),(926,1116992773347090489),(927,1026919682631098536),(928,9150666051479267909830),(929,824246703410585742),(930,1044962121035997319),(931,68915929865478614002499726),(932,824246703410593939),(933,1117024664621359281),(934,596758131740044746872449204366),(935,72846525446946367144100034),(936,76171477315259724014436486),(942,16242229462),(950,14497112150),(957,9150593984536695742522),(965,355825057190371350),(984,409872651033993247),(989,133605831123122),(991,355825057190371354),(993,8523368657782637453447),(996,12765664863547799822362),(997,1292566082363932698),(1007,1040450275608043655),(1013,136354073329754),(1015,1032515441575152628214060523546),(1016,12987624843756629098584),(1017,136354878177310),(1020,1040455772226789511),(1029,40379722390394228407876655109286101014),(1037,37782289539703984942719001),(1045,292766963208503318),(1049,1585335794821455960),(1050,128657223237738),(1051,16644980966),(1057,1117015863561740384),(1060,75264598262431633162592390),(1063,1094495120471548102),(1064,1117024664017289336),(1065,16644882614),(1066,3383599),(1067,136355549855841),(1068,131951999328286),(1069,3383583),(1070,2629919),(1072,113812742267015),(1073,977349845126225949),(1074,9150621011629736509529),(1075,136353804664890),(1076,19260776508),(1077,8929264587446643253417),(1078,74962256293719262832951494),(1079,1288079525166702614),(1080,16980426934),(1081,932356185218334854),(1082,136354878718048),(1083,29058670648),(1084,126454038732824),(1085,19260776504),(1086,8264979067335235330075),(1087,1094503917638443206),(1088,8412692696941886718105),(1089,58639802126322834567553158),(1090,131956831862896),(1091,4612208489316584456252),(1092,118211392684167),(1093,292766964282376230),(1094,1094475876802961555),(1095,73450766883216111613165715),(1096,1058448728514674830),(1097,136354475212913),(1098,8855419025868775497821),(1099,1094477526137757846),(1100,9298212923638247186507),(1101,113812742398087),(1102,15369650290),(1103,2482463),(1104,873804443132747949),(1105,15101247670),(1106,1094478076094701715),(1107,131956429242426),(1108,136355549724784),(1109,136355549724769),(1110,136353804435486),(1111,64684246675877799494352927),(1112,131954281029696),(1113,1040445325121503367),(1114,16644882646),(1115,1094495670428229779),(1116,157236270161951),(1117,1121514516997619865),(1118,614091710584585833374241325254),(1119,16644489303),(1120,16644751542),(1121,1040440377856114857),(1122,166033436925999),(1123,1044962120431952007),(1124,1094481374629748870),(1125,309519165923766794971609792538),(1126,1053962173465329862),(1127,968374535870169230),(1128,1094498968695120022),(1129,1441220604597854264),(1130,1135043461982617785),(1131,131954281717937),(1133,157233854013465),(1134,123617277192009961460531234),(1135,292766965087682586),(1136,1013416029701980302),(1137,1044962122311065775),(1138,1139547611231568050),(1139,21542199318),(1140,35738154688534),(1141,1013428124329910414),(1142,932341340871843994),(1143,117657543163990),(1144,1441218405574606873),(1145,2892097),(1146,3481935),(1147,1026942225639661710),(1148,9003105606939157643476),(1149,3383643),(1150,3579082731499056414794),(1151,2842939),(1152,3416379),(1153,2580767),(1154,8855491084563197567006),(1155,138548264091772),(1156,129207314800782),(1157,66499000698567076326113426),(1158,878304192523108507),(1159,14765744323),(1160,851216067459276822),(1161,138555109851260),(1162,136353267761230),(1163,117660630564928),(1164,117659959279646),(1165,103915324973103),(1166,138550679928919),(1167,1040432131183337622),(1168,9335079443522806939842),(1169,9150593984536427307062),(1170,3416445),(1171,136351656951838),(1172,842270997188452399),(1173,1013412731167121555),(1174,133606032556210),(1175,16309330098),(1176,436899747295928380),(1177,986391133402873998),(1178,8929174493463661822102),(1179,968374535266123910),(1180,842260551895662682),(1181,8670811988390934077609),(1182,14430003350),(1183,8523413676186657964167),(1184,932341340804694166),(1185,136355683762240),(1186,136352328237120),(1187,136354475720800),(1188,133055269830720),(1189,1094504467595583658),(1190,35738154819622),(1191,3416411),(1192,1094503917571162290),(1193,127008023109774),(1194,1085494515534741673),(1195,1085494517078286505),(1196,35737886253082),(1197,579425459663930110100766834822),(1198,16644874454),(1199,1044962120432017583),(1200,1040432130981970062),(1201,1134992872366907451),(1202,85216513687583),(1203,1982567),(1204,1094475876803010707),(1205,15503745190),(1206,35737886253078),(1207,16309330130),(1208,25841073643542),(1209,1558361475654434842),(1210,8486340030308973068315),(1211,932341340804628614),(1212,842274297670262931),(1213,1117024657037074511),(1214,3481969),(1215,9150688574425945243852),(1217,127007485706375),(1218,94905289007684416478355482),(1219,35737886384166),(1220,113812742463623),(1221,118211392954503),(1222,19194404895),(1223,64987400553562886739443847),(1224,1695939),(1225,130305953980587),(1226,35738154688538),(1227,126454307168284),(1228,113809588076679),(1229,102816753819802),(1230,8634062628076712738963),(1231,1058448728514699406),(1232,9298275992726473170974),(1233,113810661818503),(1234,7158183480145871061126),(1235,175930249584669),(1236,35738154819626),(1237,1053944579131490446),(1238,1008886589873332303),(1239,72846193157825370428661928),(1240,175930249584699),(1241,596756014607177867081553363110),(1242,113811198918791),(1243,131955221332032),(1244,9150639005139001606187),(1245,136903023280262),(1246,990912328639144095),(1247,932333094467453063),(1248,104576695564622343550132250),(1249,1058466322848465038),(1250,131956429406287),(1251,1982551),(1252,7084261359569871495198),(1253,1116999922856960055),(1254,131956429406286),(1255,508966138500472874),(1256,9150593986187239162008),(1257,3481963),(1258,842269349196808334),(1259,96218677321870),(1260,9298140884736309698590),(1261,3416427),(1262,14698438810),(1263,9298239962829606625341),(1264,1058466323049865370),(1265,1982678),(1266,1013428127551529110),(1267,9150688548034176155800),(1268,131954280882240),(1269,1094495120404332698),(1270,1013429223841546390),(1271,842260551895662620),(1272,1058469622188712090),(1273,8634067138824709456076),(1274,1058469622188753101),(1275,7084252354570109820987),(1276,118211594215559),(1277,8412710711340798935190),(1278,113813010833543),(1279,7084265876919165763648),(1280,111230473644551597720403998),(1281,118211594494102),(1282,8080642281020750913695),(1283,117660630016064),(1284,8412728726839155589314),(1285,968389382498336903),(1286,1116998273120706712),(1287,9298276039463033012434),(1288,8855446079355061403737),(1289,123708884123712),(1290,8412728729038447247554),(1291,986402131606552718),(1292,11807051246234491912304),(1293,9298167939323516395550),(1294,113812541137055),(1295,1035929630799093894),(1296,8486326530506415587462),(1297,8265006121920630620221),(1298,1094477526070509718),(1299,1094477526070542490),(1300,968361341394993287),(1301,3394610782210705539094),(1302,1094498968963555482),(1303,129207314800838),(1304,8855419025868774957083),(1305,120410617782426),(1306,1288077324264357913),(1307,1094498968359362743),(1308,1062978719843836079),(1309,1121520016703504534),(1310,8929264565456209174663),(1311,1441220604597829661),(1313,1288161445427413014),(1314,226507516026905),(1315,1597518),(1316,32342381650910976496189482),(1317,32342381650910976496230442),(1318,134702725243050),(1319,1288061931101593622),(1320,123153624793184),(1321,1040449725517127830),(1323,9335146991469098057834),(1324,1013413832088191132),(1325,932353986195153054),(1326,3579082731499056414746),(1327,1139539913509396685),(1328,1099011914909311159),(1329,3947895998738931843119),(1332,1085494518957400233),(1335,100616656593031),(1336,175926222970905),(1337,1288077325875011610),(1338,113261912268854),(1340,113812742332551),(1342,194065882890262),(1343,616567589851418780538657742994),(1344,12765561280205473407007),(1345,824256049930616982),(1346,123159128227894),(1348,13893189767),(1349,118761685926023),(1350,8634116677871190270156),(1351,1135030259722100815),(1352,124806851977367),(1353,614085967264501865862003212471),(1354,1058466873409683661),(1355,116010826260627),(1356,128105386942614),(1357,136354475212879),(1358,8043708243427744768027),(1359,1121523315976364201),(1360,1121529913046130869),(1361,1040450275608510671),(1362,8523368657784717983878),(1364,14020088512500382269497),(1366,1418702609883824188),(1367,8966135536155247419546),(1369,4612095881731566403615),(1370,114856845238965178563526716),(1371,9298240006267967611082),(1372,76171292834334579537576138),(1373,76171182131347190535807180),(1375,873795096478564498),(1376,157784281145373),(1378,932345738918355079),(1379,136351656935452),(1380,118207567044691),(1382,118211594018951),(1383,972895731106177177),(1385,1558361475721683018),(1386,1053962174002225353),(1388,14020088509751939129436),(1389,1085494518957662409),(1390,8966203116541158547657),(1391,623996742166823858302160109778),(1392,1094504467595583690),(1393,1139544311555875029),(1394,972895730301067417),(1395,1139544311555596466),(1396,15571148995),(1397,1094493471136735379),(1398,1085496717980950733),(1399,136901412487222),(1400,1099011915513651410),(1402,4612208489316651565116),(1403,176478126571608),(1404,9297816612368999489627),(1406,981871590655615111),(1408,127008761258150),(1409,1139516821147566234),(1410,157236001693727),(1411,3579082729848245280797),(1412,986391685037965469),(1413,1135043461982617789),(1414,1585335794821431325),(1415,1040450275608019079),(1416,8929066404872709161106),(1417,1094477525197996179),(1418,932346290217803935),(1419,1414228699687387195),(1420,981886983952621703),(1421,1117015865104932943),(1423,76171182131326297667141807),(1424,1094477526137757862),(1425,873799495061749894),(1426,68916926165314924583600285),(1427,8412710713539151020189),(1428,1040450275608092807),(1431,8929061901822569136274),(1432,8707921672962785788108),(1433,1085496717980852429),(1434,1040450275608289415),(1435,131956429209654),(1436,8929070911221921120426),(1437,75264229494205337832972438),(1439,4612208486566060326968),(1440,4612122917624860860447),(1441,562985691508981786),(1442,23689961528),(1443,1288059732078313497),(1444,130306826453197),(1445,1094478076094898330),(1446,1121529911972421813),(1447,73450729886136926427529384),(1450,129206509478086),(1451,13893156939),(1452,9150666051479267893455),(1453,1058466323519676623),(1454,1040451924875927757),(1455,1058470170803519662),(1456,118761685901447),(1457,8523418197380820164758),(1458,1040455772629557383),(1459,85222285762590),(1460,127007486197961),(1461,1058472920723677391),(1462,21476384833),(1463,1094492919233421465),(1465,7896134288640320413774),(1466,13577844094020107509868),(1467,1121529913046376658),(1468,824241204979875926),(1469,1094495119531794579),(1471,1094493471136538771),(1473,4612122917624928018491),(1474,136353335009462),(1475,927841586380546102),(1476,8412728729037172129949),(1477,123707272585270),(1478,1080977172481187894),(1479,13825916982),(1481,1013428126947156118),(1482,131955221250102),(1484,123157516771382),(1485,226507784462395),(1487,136901412266038),(1489,1058448728716075162),(1490,102816485294234),(1492,12953501750),(1493,819754099772031030),(1494,1094503917571096746),(1495,16175120566),(1496,43435205845018),(1497,15436529779),(1498,25841342079002),(1499,1139531114798727325),(1500,123707272953910),(1501,8966158069548157419667),(1502,14020088505352482938909),(1503,133605831155925),(1504,1058449279075868826),(1505,1094503917571219669),(1506,554655172828305338993608933524),(1508,9298240005716868702286),(1509,896312544523829383),(1510,120960977551507),(1511,136901412388918),(1512,1044962122311000233),(1514,1094478076094881962),(1515,6899902026121131114550),(1516,8670987648019868377263),(1517,1094478076094660755),(1518,73450582456301174026977334),(1519,1121529913046163637),(1520,1040428282691272873),(1521,103366643761299),(1522,1080966171660509242),(1523,136354878406714),(1524,6369300612288459074867893543829551),(1525,6369300612288459218998474782474287),(1526,819740354467119158),(1527,10552519497145681133599),(1528,9187446931491174793366),(1529,139098825031710),(1530,7932924208295196155934),(1531,131956429013022),(1533,972895730301157543),(1535,69823878784448976383066262),(1536,9298023808193931870364),(1537,9298023808193931911324),(1539,106664641618054),(1540,1053967119656738962),(1541,8966135548799832473746),(1542,8265118731706551247004),(1543,129204831371294),(1544,8486470663288824971407),(1545,8486470663288824971398),(1546,69521315270132644193656966),(1547,752136875925692458),(1549,1094498968963571890),(1550,1094498968963571893),(1551,73450582456316567458594962),(1552,74961665934849711506137249),(1553,1040432681274695830),(1554,8966140052949014200470),(1555,873794544776364166),(1556,968387731083485319),(1557,8523413684433464967302),(1558,968391031765778567),(1559,127007485845639),(1560,968376734960574611),(1561,1040450824424702118),(1562,118208171532312),(1563,1040455773166624934),(1564,13893132430),(1566,69823804979453883109982342),(1567,1058470171944542378),(1568,599232499111764944048062873734),(1569,125908511481958),(1570,1630414672719790122),(1571,1044962121573064870),(1572,76171182131347190535766170),(1573,76171182131347188388020378),(1574,599232499111764944048062873743),(1575,127008760782983),(1576,1040450275608436886),(1577,131956428914822),(1578,123157785485370),(1579,1099011912359174291),(1580,1040455769877831815),(1581,1094478076094881946),(1582,8523269561548874702994),(1583,8486511180284925698087),(1584,134156727279763),(1585,35737886384170),(1586,1121528813870399654),(1589,56524034363536096271450254),(1590,927847083938684992),(1591,1008919579114479680),(1592,131956428636239),(1593,1008911877231206464),(1595,69521499588903459315114023),(1597,1080987069697146934),(1600,7600896314770914394139),(1601,8855274911783164182555),(1602,1085496717980573866),(1603,119861130215514),(1604,1008893185533534238),(1605,1080987069696950302),(1606,1080987069697228864),(1607,131956429291584),(1608,131956832206950),(1609,927828392241012766),(1611,945838393240854617),(1612,837768498281513018),(1613,986391134678106271),(1614,788217906391597191),(1617,68915893012529460567990440),(1618,123159128260666),(1619,7158183480145401471146),(1621,131955221053470),(1622,1094503367748239538),(1623,37783101309053012338475037),(1624,864790096045736000),(1626,113262583488576),(1627,9298276039463032791218),(1628,601696894284332867983982583872),(1630,7158151948349799022735),(1631,72844938756707060769087634),(1632,113262583357504),(1633,123159128309824),(1634,7084391984856363483200),(1635,8523413693231168536710),(1636,1080950778497720350),(1637,1094503917571063974),(1638,1094503917638443174),(1639,102816753819818),(1640,9298276039463032750258),(1642,101716571013289),(1644,837765749569536142),(1645,16108003425),(1648,136355548954703),(1650,1139539913509134509),(1651,123157785206842),(1652,968370137823658119),(1654,1013397337601654926),(1655,131951194325071),(1656,968375087236645023),(1657,131955220955270),(1658,73146875099735434166681735),(1661,138552827887740),(1662,73450730012249808406995078),(1663,8080642278820653785222),(1664,1053962723422486682),(1666,15033983055),(1667,968374535870103686),(1668,837756402579759239),(1669,16107962574),(1670,4612122917624928157722),(1671,75264155684704447117074579),(1672,7600842272125008134278),(1675,136353267253345),(1676,136355548954721),(1677,113259899133976),(1678,7195099482442733838508),(1679,123155101302897),(1680,1058470170803527855),(1681,9298212975316300472413),(1682,131956026753114),(1683,13826023521),(1686,65289927304997658451706002),(1687,1040455770549117063),(1688,96768768532615),(1689,8892141388779454971934),(1690,1053944579802652841),(1691,132501754994718),(1694,990912328639144093),(1695,1117024664621359272),(1696,131957033476281),(1699,1026919682966642856),(1700,1094503917571219657),(1701,614090803558139179633424580776),(1703,5030631863957386563715866889134251),(1704,76171477324287816272371897),(1705,65894353330339971014918343),(1706,131951999180830),(1707,132501755133982),(1708,1121524412602171542),(1709,119861063303371),(1712,8929061902373466046630),(1713,1058472916629209118),(1715,129203220455454),(1716,128104850071694),(1717,64986920929204273545330822),(1718,7932942225441410891910),(1719,4746653365566915461932288912244870),(1720,113262784815201),(1721,70730536080009972552138919),(1722,7158183480143924879494),(1723,73449327915570176206094400),(1725,103916131229846),(1726,599232500292500697545736077446),(1727,824246703410618515),(1728,1094475325906346131),(1730,9150666051479267508390),(1731,136355549855950),(1732,126458870505574),(1733,131956429406321),(1734,968376736504135827),(1735,824246703410593945),(1736,8707921672960638042284),(1737,842273747041992851),(1738,7158165463547801493650),(1739,7158160955549053804686),(1740,124808999657623),(1741,71032730672954528108855430),(1743,1116991675178483832),(1744,136902083346496),(1745,107214665932886),(1748,129207314800775),(1749,981871590655615127),(1751,103366643605651),(1752,968375087236792473),(1753,76171477315281164759933111),(1754,68917073748281861346967709),(1756,124806650757288),(1757,8412557571359201657000),(1758,1026919682631073959),(1759,8412526040113757872262),(1760,1040445326933483655),(1761,1099011914909573335),(1762,1094495120471548039),(1763,990912328102273181),(1764,1094478076094898346),(1765,9150639005135377129515),(1767,1094477526137757831),(1768,68915671629080378624761991),(1770,1044962121572728967),(1771,8634121186418619629703),(1772,101167351849095),(1774,711651764051501086),(1775,9298240006267967250602),(1776,136354073067610),(1777,711653963410227230),(1778,136899801874462),(1780,1040432681274720431),(1781,73450656238788712510881960),(1782,337600322000798704219003710184697560744082),(1783,968375087236694151),(1784,1040437628540108969),(1785,66195846802871445708161179),(1786,1040418382992457758),(1787,8671010152272834715817),(1789,8375664084311025746090),(1790,1121521114201645228),(1791,873798944500736151),(1792,123705259589656),(1793,100615985487896),(1794,810742502202212376),(1795,846779546028318867),(1796,8855491099955487432747),(1798,927840490828922958),(1799,8486430115490425069607),(1800,828762948898177171),(1801,1288149350664855583),(1804,1139516821147631786),(1805,138555109589116),(1807,8633913996085943459883),(1808,1008905284121591904),(1810,7896044219949998620695),(1811,409860004838195231),(1812,69520318997307479908802582),(1813,128658296430698),(1814,9150620988537844391975),(1815,481935191867514911),(1816,8966144560948835467414),(1817,1094502817254269129),(1818,1094502817254269082),(1819,7969961829224152457350),(1820,1139544311555645621),(1821,8966176086144348250259),(1822,9298253512116429856951),(1823,8966176069101918019757),(1824,1121529911972405426),(1825,1135043461982658745),(1828,1441187618913443865),(1829,1099011912090706067),(1833,109412398870107956040917039),(1834,138555110088899),(1835,1099011913835569335),(1837,569517707998458322523526422662),(1839,136351924568119),(1840,136351925583930),(1842,136353804828750),(1843,70730425570672415227732015),(1844,136355548889143),(1845,136355549462640),(1846,126456052252696),(1848,15053106169082507141186),(1849,8523368657783107010706),(1850,9150422813660022513722),(1851,1094503917571096749),(1852,9298275991627162722397),(1853,6369290704535133481679323430084634),(1855,1094498968963342483),(1856,126458468679770),(1857,8296446400106602086429351135739938),(1858,136353804419100),(1859,8966067982160903987351),(1860,911200040096166714914433204321),(1865,8965959893569615552647),(1866,8966158065148769001607),(1867,9150427321111833264248),(1868,9298276039463033053394),(1869,927821796580663393),(1870,72544183234950541930258463),(1871,9298140900131283918875),(1872,136355548913776),(1874,932353985121140783),(1875,131956831314032),(1877,1040450275608486038),(1878,74961665925842512922214550),(1879,74961924184764791938760824),(1880,136349643333656),(1881,824246153520562329),(1882,1753209),(1884,117658348314654),(1887,940906974040123966614305194044),(1888,126458467917914),(1889,131956832125040),(1890,138553901154425),(1891,138555109982332),(1894,1080987069696852102),(1895,136353804828785),(1896,69823399006950930005614726),(1897,76171182140359338062487722),(1899,1094495120403849351),(1900,873801144329461894),(1901,74962256293718160435437736),(1902,1040432681274704047),(1903,4612231007314788229179),(1904,15237573604870793191453),(1905,9150666047630171045977),(1907,968376736571383955),(1908,136354475171936),(1911,74962367019223547506737286),(1913,1085468127255675049),(1915,73450656243292862095245459),(1917,623996742166760796359484498067),(1918,133605830647955),(1919,1013397337870090382),(1920,76171477315281164759916679),(1921,330794342172799683370721218246018749218966),(1922,1094498968694874259),(1923,14497276099),(1924,74960559017599352578392198),(1925,68917073739274662092333259),(1926,71032804631086303169601739),(1928,8634116679520659103951),(1929,8966171583096624423118),(1930,74962256293718161173397638),(1932,76171182131343341439697042),(1933,601708682971479263127449272524),(1935,8855279415932480438384),(1937,133603750527158),(1938,136355146809450),(1939,118761685377159),(1941,12765561280206010277919),(1942,136354878570574),(1944,126456723587136),(1952,2398346975798534291481),(1954,1135030266232520905)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577747 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x71c111c5990ec1 0x15043b786dd009a 0x153c3b187010eae 0x1b740e7812b179e) (w 0x71e2a785410ede 0x2a5c46a86c70439 0x13843dd848500aa 0x73e1068a61146e)) (q (w 0xa9e0c8829d182d 0x110c035880b0d65 0x271c1068dcf049a 0x1b540b98442866b) (w 0x152c19a8dfd1072 0x271c2bb81cf0a82 0x25b437d4335877a 0x289412a8dfd00d6))) (q (q (w 0x73c2a083351642 0xcd61de89c70aee 0x1ac16988e70df5 0x2c8451282551bfa) (w 0x6144cd873e8683 0x90c153812a8763 0xa741a083b1049a 0x11fc19a8b4b144e)) (q (w 0x39c0e3820d039e 0x10042a089c7077a 0x12602480bb0aee 0x14bc2ba8e4b14fd) (w 0x37f40b484911b72 0x39e2cc8c548177 0x1e220e3c5410f1a 0x15043c681c70b2e)))) (q (q (q (w 0x166440a40498092 0xef445a854b1682 0x1f1a0e3c54b0de6 0x14408d41cf8952) (w 0x365a153c03311da 0xa6a19ac033143a 0x71c41d434183be 0x226a0e3c54b1d02)) (q (w 0x19520bbc1770a16 0x24941438f2b0a12 0x3242e38901129e 0x9421e1c41f1172) (w 0x1ac4b84247848e 0xf5a1edc15b078b 0x1246190839b0122 0x318472583b104a5))) (q (q (w 0x2d2c51381bf041a 0x2892254ce5700b2 0x5da284c01f003a 0x2182285c16702da) (w 0x142c12945338a12 0x142e74a820d0a66 0x3cb2299c0171d25 0x6fc70688c304f6)) (q (w 0x2dc5138b4b1336 0xb5c2ff885b146a 0x24c34d87d50dce 0x83451280870132) (w 0x1e546e782550a12 0xafc36145818bae 0x1fa45b984c31c7e 0x163c3ec8e0d17f6))))) (q (q (q (q (w 0x1664138857104fa 0x95428480091e5a 0x5cc0b387951b9e 0x130e2eb850b0b02) (w 0x11dc28b85651e59 0x142c2c081730986 0x522261c20d1b9e 0x9c42b28dbf0952)) (q (w 0x1f743d684c31e5a 0x1c9c388450b830a 0x16065308e5708de 0x142c48f84c30aca) (w 0x16022dbc245041a 0x1606122820d123e 0x1c9c44783d71cc9 0x130c388820d123e))) (q (q (w 0x38fc0e6894a8b7f 0x8bc6df85bf0352 0x61428585b70b02 0x9163ee84c3048a) (w 0x142e26281bf1b5d 0x4aa2c0c4c50e21 0x16040c882431116 0x175c3ca84c3053a)) (q (w 0x834122824d02b6 0x16fe6d787108b6f 0x834122824d0b6e 0x24473242458986) (w 0x26a409545b78e22 0x383413d85b68bdf 0x16fc1168581037e 0x130c1228a251642)))) (q (q (q (w 0xec46dc892c848b 0x6141068a27037e 0x161c71e4581845a 0xd22dbc20d0a2e) (w 0x1fbc37e45bf923e 0x216c08786eb0d66 0x171a308c5ff0c02 0x1e643d4810f0fde)) (q (w 0x184416986e10d7a 0xafc05b80dd01ae 0x95414e85810b0e 0x504254822f1b72) (w 0x94c126818508fe 0x16fc1ba4611841a 0x381c452835b092a 0x12a41178db90c22))) (q (q (w 0x9340c2847f0282 0x4ea2dfc20d04a6 0x16dc1798b4b1dfa 0x94c12685bf146e) (w 0xbcc51b45bf841a 0x36bc308c13d0282 0x16dc74346219b92 0x132443945b7946e)) (q (w 0x13140468243035e 0x18842db81410a16 0x15043d344c58b7e 0x216c2ff82d30993) (w 0x142c08888ac8a17 0x23426282550aca 0x36640a080270952 0x188414e85b708fe)))))) (q (q (q (q (q (w 0x130c12285bf00d6 0x16045a542458bae 0x12a6106824d04a6 0x92a261c3dd08b9) (w 0xbc08e4247848e 0xb4049811c898b 0xfa419c450b81b6 0x9ec1234339861e)) (q (w 0x120c089458182ce 0xe5c5b184768227 0x59c0bb45b79836 0x16fe1618b0882ef) (w 0x18321d9c5490765 0xf9c292460d810e 0x18c629585148a4b 0x30522fbc0050bed))) (q (q (w 0x3c1c5fd4689800a 0xc76181831c8d8b 0x35ba0acc1590e8d 0x3c0c52947278066) (w 0x1f560d581e28e8f 0xc7216dc55305b5 0xc843a3431d860e 0x60604581808e8f)) (q (w 0x3712199c3331bd9 0xfdc6e247e587e2 0x212e0c6849c9017 0xb0616082bd1b71) (w 0x18f242fc3251311 0x272436e4861809a 0xb4c47984c290e7 0x502169c6e10dda)))) (q (q (q (w 0x38c41eb80d9064e 0xc9c3a0488b872e 0x313c4a9489b9652 0x3c9c0a448a5987a) (w 0x2e43e548c3835e 0x1cc34f47cb8c2e 0x23b61c088a891b3 0x3472479c53d0df5)) (q (w 0xda44e241e983d2 0x152c0e38784925b 0x1a7c038875e838f 0x3fe07f81009303) (w 0x21044078e2f0f1d 0x9a43c641018dfa 0x62c5f049898d2a 0x3243bc49c597a2))) (q (q (w 0x2fba4e3c6e70fae 0x84428e49c99c26 0x60c5414a418736 0x2996002803694ab) (w 0x20ea44cc899101d 0x9a4350427f84fe 0x21ce43986fa94cf 0x24521fcc3f90ea5)) (q (w 0xed429d4a6b86fa 0x1d6c46d869a94db 0x1d4c2a6878491b7 0x29ee1528f4094ef) (w 0x1e0473a88611065 0x154c3be87050eea 0x24ec0c48b2090c3 0x107c3f4493b82c6))))) (q (q (q (q (w 0x182416b894494ff 0x29ec3cd4a838c7a 0x1aec158878e950f 0x291435846bb92c6) (w 0x291653f87d692c7 0x7924d7c1ef135d 0x26bc09f816d159a 0x1464102820f0b46)) (q (w 0x143c2ce896f1caa 0x37a2287c5910bae 0x13524b7cc23180e 0x1e6a089c4cb0226) (w 0x50428e44cb8b5a 0xf4420a8c0700a2 0x11722d6c3971516 0x106c55a4a7f9ce2))) (q (q (w 0x2a9e1cb8e35082a 0x2aae34582690df5 0x2ac65458de307a1 0xd6a55ac1af1b91) (w 0x156c168435b9b9e 0x1a14340860912fa 0xe6c2488cac8ab7 0x1b042204681841e)) (q (w 0x1e52220c4490d96 0x1f82224c6c30546 0x392435746c18332 0x29a445a46c38f4e) (w 0x142419446cb9182 0x5a44258b20957b 0x265e4cb86d49097 0xf8637d83e10d15)))) (q (q (q (w 0x22d2561cb611549 0x33f2565c83719fa 0x14448f4ad1800a 0xb47774ad7841e) (w 0x32fc0f081e50362 0x32f46cb891e95e7 0x2bcc0f78277040a 0x15043e783a9197e)) (q (w 0x22d4460816f004e 0xea445a88c115ae 0x2bee2378efc95e7 0x2bec4dc85a70511) (w 0x3a1412982a302b6 0x22d410780cb00a2 0x1e9c43380b70752 0x23042eb80270a82))) (q (q (w 0x2d0c42645a78256 0x1e9c43380b70b22 0x2bcc4dc88c10bae 0x17c257fc0270a82) (w 0x39946768b0986fe 0x127c10283250502 0x24c0b98c4f04a6 0x11bc3658eef18ba)) (q (w 0x22d457985a715fe 0x15043e785d70752 0x36122d3c8c1004e 0x169c62e85798af2) (w 0x36122d3c8b51182 0x127c00e8ccd1532 0x11bc32f88c102e6 0x2a6645a83a915f6))))))) (q (q (q (q (q (q (w 0x6441b585f50515 0x19cc0898c85066e 0xe4c3dd853503f6 0x2a643658aed061e) (w 0x219c73285a701ca 0x127c1888509064a 0x2bec32f81731602 0xea445a88c108de)) (q (w 0x3963e780b712ba 0xa2e1c783eb07a1 0x197c78285931635 0xd1c45e87e7064e) (w 0x2b84237882f0606 0x1b145804393908a 0xfae237831b1a92 0xc043dd8bbf1c6d))) (q (q (w 0x66411b4535871e 0x2d6c0dd830e8b4f 0x1b2e55682888beb 0x1d524aec54d0ea9) (w 0x6a41d84a998a92 0x2ac6878a0c955b 0x11d40d78d11154a 0x36340ef8a1f155a)) (q (w 0x1e4c3ce813d1dce 0x141454c8365022e 0x1e9a50fc11d0802 0x14f42ed4a998a7a) (w 0x27fc04b84a90f4a 0x2a622edc8cf1b26 0x3c9c3844af384f6 0x36ec0d4861d09be)))) (q (q (q (w 0x94257fc2010f3a 0x45c57f809715e6 0x94412984a90f4a 0x2bce46780970bba) (w 0x177457983650e11 0xd9604b84a9119e 0x3b9c1058aad0535 0x1e741b280170e12)) (q (w 0x10f40824365919e 0xeac50680650672 0x2b346ec80ab09be 0x5340e087091186) (w 0x6bc1058201051a 0x287c3cc8a050e46 0x45c3d283650bb6 0x1e7404b88cf0952))) (q (q (w 0x1a744ff41c18f26 0x152c3cb4201800a 0x64665879f0673 0xfbc1954365802e) (w 0x332c1b2801507aa 0x33021d5c0170032 0xeae1d5879b0062 0xee1d582010075)) (q (w 0x25721d5cb570f61 0xec1d587730a66 0x1e641b28acd070e 0x332c10086e10f3e) (w 0xce201dc0170032 0x332c3cf803b1dae 0x1c2201dc0170032 0x23245d1420181a6))))) (q (q (q (q (w 0x1c242d889168673 0xef42a5879f08de 0x2bec71843658076 0x11bc60d870900a6) (w 0xd943cb803b0f3a 0x1c24344895c8757 0x1e5c1cb803b13c2 0x137e1d5879f06ca)) (q (w 0x1e6c3d482ab15e9 0x157c4fa89210836 0x147c1ec85f50376 0x1dcc28c84551822) (w 0x1af406e805700a2 0x1e7426f82010e12 0x1e5c1cb803b0f26 0xcaa01dc3ab06ca))) (q (q (w 0x165c19541bb8b32 0x6ee0dd879b1162 0x2f52100c2b318b5 0x9f41ae42ab8566) (w 0x125c2b687408567 0x2f0c6a4830e86bb 0x5cc6ac874486cb 0x152c3cf83ab8776)) (q (w 0x1e5c2eb85410f4e 0x1ec226fc5d70e12 0x13122edc7990712 0xda4122469d8126) (w 0xda412289e28f4b 0x230e2b782469163 0x36ea490c0151331 0x12041288253031a)))) (q (q (q (w 0x1cc45c1871892bb 0xf7c2cb858f1576 0x381464c8db90616 0x1426f80071c42) (w 0x22c44d58cd9004e 0x1702185c03102da 0x1c6636b86bb1262 0x1c642e083851421)) (q (w 0xd8c1b845c18d76 0xb2458c85c101fa 0x163c09781fb1386 0x7bc6ca824b03ee) (w 0x242eb830b0312 0x26ac66c800509be 0xc40b681e51162 0x7942eb81f881fb))) (q (q (w 0x165c0b6814f0062 0x3f4018816d19b2 0x3f60b682b31162 0x2b12159c34716bd) (w 0x191c41d42c9823e 0x2174437430b8f0a 0x1467a436391a6 0x71e0e3802686e3)) (q (w 0x17061d585970be5 0x3fa2f9c32314f1 0x117420d89c90b1e 0x17fc303885b0c72) (w 0x95413882d700ca 0x4bc1ec8c2d000a 0x16642eb858907ee 0x282c1cb85f31632)))))) (q (q (q (q (q (w 0x942032c7a50132 0x17cc42c806502ee 0x152c4b380270132 0x17040e885970756) (w 0xc444480fc80cb 0x5c5f840fd8b32 0x4be04c83231112 0x2054097854b0fd9)) (q (w 0x3f4095859900ca 0x166419840658756 0x282a032c0650bae 0x15425440fd8132) (w 0x83451b84e100b2 0x5de523813c825f 0xeae02a805113c1 0x1706252857115d5))) (q (q (w 0x1b442cc83850d91 0x156c55447198b2e 0x1e9638c89968ab7 0x7943f6c5010931) (w 0x2b1a42ec171189e 0xe6c74249678e32 0x83c4b349978e32 0x2a2a4b3c9970a3a)) (q (w 0x6c62c49979d32 0x1c640b98ac69333 0x127c1938e849387 0x259c32287191386) (w 0x5c40fe47a58f4a 0x15e412841fd989e 0x6346c2457982e6 0x223c1eb49678932)))) (q (q (q (w 0x1374128488f8736 0x19146048b35064e 0x1b346cc846f111e 0x13e429f8ac71d0a) (w 0x13763d287190daa 0x366434881731849 0x1b5429f8e850d9a 0x3a1227cc7a50e32)) (q (w 0x1b363d287191b32 0xb6c366888f1d09 0x1c6436a84f90c8a 0x1374368859d0d92) (w 0x297226ec719158e 0x14f436944f98dae 0x137638c86d509ba 0xb40b68c6b0239))) (q (q (w 0x1b3676984cc8c8b 0x1b4e04a808f0cbd 0x222c06c80db183d 0x214c41786d31c62) (w 0x153c01385490046 0x345a38cc543046a 0xffc59447a58a86 0x30ac1e68c0a9117)) (q (w 0x160c2c883929387 0xc3c1cd8af115be 0x313c1f585350cbe 0x9c2a1882f0f9e) (w 0x1524011846f0a9e 0x4721c9c23510a6 0x222a2c1c08f1dfa 0xfac32f8123023e))))) (q (q (q (q (w 0x160c08d811d01c6 0x302c1c786d308de 0xe4c2c187190a86 0x1524011885308de) (w 0x160e11a854f004e 0x115e3f3859d08ad 0x153c01385430da5 0x251c1c384f89117)) (q (w 0xf6423183d70b22 0x33459483271136 0x46c08e80b71d2e 0x11bc1c985831116) (w 0x8c2a780270a86 0x1c646f088530a92 0x32c32f4393846a 0x214c4a987a489f3))) (q (q (w 0x160e11a854f004e 0x8d42c1859d128d 0x1e962c98e1a8b07 0x1e9c12f8ac7195e) (w 0x9c09488eb0246 0x8d438c8de10a9e 0x160c4228393107e 0x160c68c43938a86)) (q (w 0x150c11a8393128e 0xe4c369811a8727 0xe4e2a1854f004e 0xbc3698bbb0cbd) (w 0x214c1c984570b07 0x153c01385490046 0x338422bc2350a86 0x214c1c985830fce)))) (q (q (q (w 0x153c01385430df6 0xe4e2a48023046a 0x115a2c1c56315e1 0x36e463244578b2e) (w 0x106c3f846d39b7a 0x378451984151412 0x181c05b80c90c72 0x153c01389b1026e)) (q (w 0x150c41787cf046a 0x164470d471987b2 0x7c43d387190fe3 0x150c2cb86fb046a) (w 0x167c4a2471988ae 0x8d42c88e1b0b4e 0x11bc2cb812b107e 0x169e2a185490046))) (q (q (w 0x1fc2445ce271bc1 0xe5c6f080c9026e 0x169c0f887190f4e 0x1bec11a854f004e) (w 0x165c2a4802308ae 0xc6c59245a78a86 0xe5c4278a33082a 0x2e406486d51bc2)) (q (w 0x7c43d38137016e 0x115c37d854f004e 0x1524011882f0f9e 0x164470d85a70a86) (w 0x222a38cc597046a 0x3c6c7a247f1964e 0x1fc418183050b3a 0x8c11a854f004e)))))))) (q (q (q (q (q (q (q (w 0x2fa441787cf0a92 0x1bec46285e51202 0x115c2cb8543107e 0x104444547f18506) (w 0x276c26083370fe2 0x4ac4dc88c50bca 0x20fc2d385910e32 0x153c013846708de)) (q (w 0xa0c2a48023046a 0x115c2a185970df6 0x64427f89b88b4f 0x389c60e8de089ff) (w 0x25140fa81f31b3e 0x164470d84ff046e 0x8c11a854f004e 0x165c37d82830a92))) (q (q (w 0x4ac2d384570a86 0x13941528e1a83e7 0x3784064810f0b22 0x7c46cf87a7183a) (w 0x169c0f981ef03d6 0x8c11a854f004e 0x150c2cb86fb0a92 0xa9427241f388ae)) (q (w 0x1bec06488b903eb 0x1e9a11bc5430f4e 0x164470d859f026e 0x1bec11a8de10192) (w 0x139622b85430b2e 0xe5c60f8efd0829 0x8d42a7802709ca 0x139614185490046)))) (q (q (q (w 0x27cc2478b490a05 0x11bc02886b707ae 0xffa27fc397082a 0x2244908f130b3a) (w 0x27e424e83d71c66 0x13fc32f83271b8a 0x150c2a78027072e 0x13fe2a4802308de)) (q (w 0x167c2c882371c35 0x7cc27284ff1bc2 0x8de11a84570b2e 0x2b0c7888d490c99) (w 0x1396021832106de 0x249428c8b17154d 0x18f431b851f0b72 0x386c152845d15ea))) (q (q (w 0x16742c887a7128e 0x106c0f983d90b3e 0x20bc11b84e5072e 0x9c2a185970f9e) (w 0x152401182350a9e 0x1e9c5608a4e83e7 0xc6c593859f158e 0x7cc22a884f00d6)) (q (w 0x8dc27284570df6 0x150c2cb87cf105e 0x8c11a854f004e 0x7ce11a8baf0a92) (w 0x214c0f985991921 0x294a11bc54d046a 0xbc0a0839b011e 0x7cc685445792a6))))) (q (q (q (q (w 0xe4c22b83ef09cb 0x15240118237020e 0x254a27fc54f004e 0x8dc27285a78066) (w 0x9c083839307de 0x191c38444e58a9e 0x342a2dcc907001e 0x7cc27f84e5114a)) (q (w 0x41c1c983ef046e 0x139611a854f004e 0x2dfc2cc8aa51d99 0xe4c272876d1652) (w 0x8c11b81f3020e 0x13fe2a780270a92 0x1464247805307ad 0x8946a3448f8a2a))) (q (q (w 0x50401689aa8c9b 0x94c52a864c8e33 0x48c6bf464d9b2a 0x222e0938d8e8fe3) (w 0x193244dc62f0805 0x48438641db83b6 0x48604a811b023a 0x2c7a326c2c31b91)) (q (w 0x1c360d586cd1bbe 0x2c32462c0930c89 0xbc09043dd87ba 0x23ae21f8dc68243) (w 0x272600d80151121 0x17ec4ffc9030c2d 0x28162c98d0a8bf7 0x247a50fc27d0499)))) (q (q (q (w 0x5bc2ee4a47844a 0x1d2e2b6874a949f 0x60e0c581830939 0x70252ec1c51bf5) (w 0x32c20e0c5d7198a 0x25540f58de9199e 0x7842eb879d1366 0x297414a4a7982de)) (q (w 0x29760b781e11bd2 0x82c3c984bb1969 0x6ac53c87a302de 0x3ac3844a798bae) (w 0x29e448f8ba300a2 0x1c22075c5d70356 0x176c0114a798bae 0xcdc01b894b0756))) (q (q (w 0x176e37085570392 0x32c411785191291 0x15404887970bb6 0x78466a8a79011a) (w 0x3ac3b9816f12c2 0x176e48f8de90bae 0x5bc05189511291 0x176c384879300aa)) (q (w 0x25222edc5d7123e 0x176c00e86d91996 0x176e0b785d7123e 0x35da53cc5d71291) (w 0x175c76e8d2f031a 0x32c40e4894a831b 0x8140c6818b1a8e 0x175c3ce8ccd08de)))))) (q (q (q (q (q (w 0x301a0e4c5db02de 0x80c1128b2f1bb2 0x5bc3ce87930ce6 0x175c07581c90bb6) (w 0x16c5298cb4954f 0x358410b87a30b76 0x2584553815303d6 0x19042eb85db02de)) (q (w 0x2cba10bc0eb0392 0x85c6a382030b0a 0x5bc2eb879d0c82 0x3ae0e485db01d6) (w 0x69c339827b1285 0x3ac76e81e1044a 0x1e742ed81c914f2 0x3ae2eb873702de))) (q (q (w 0x250c4a4857307a1 0x6c40a48c0700b6 0x1e4c0ee8c4f1dba 0x1cdc075847511c6) (w 0x3ac0b789ab0bae 0x34c202dc5d70e6e 0x36ec4ae8d75058e 0x16c0d2828d0526)) (q (w 0x238c0b7879d0f26 0x175c39b80eb08ea 0x52403e8a0c80b7 0x25220d3c5d70362) (w 0x16c0b787930146 0x252202dc5d70e6e 0x24fc38485d70122 0x1cdc02d80eb08ea)))) (q (q (q (w 0x30dc4a441b18bae 0x26bc3d183810f2a 0x6c4611891f044a 0x1e7423a805b03c2) (w 0x175c075873702de 0x175c1c28da080b7 0x1a043cb85410f4e 0x16c018870901d6)) (q (w 0x13220d8c5d70e6e 0x1e5c0d887a30b2e 0x1cdc01887090d02 0x3ae02d80eb0bae) (w 0x32e20d8c015006d 0x15043cb41c98bae 0x634289850f0407 0x6c448f8225135e))) (q (q (w 0x16c0e480eb0f3a 0x175c3d3873702de 0x257c00c8036831b 0x5bc02d81c9031a) (w 0x6362eb80eb0e6e 0x37a476e8205135d 0x6c42cb818c8363 0x175c02d87370f3a)) (q (w 0x175c075879513d2 0x37a40fb8c0681d7 0x29540c5818912be 0x25840de879303f2) (w 0x1cdc0b780eb03ca 0x28c101418d8bae 0x32c410285970f4e 0x7940de818d03de))))) (q (q (q (q (w 0x5bc3c980eb12c2 0x16e2eb805b0e6e 0x3ae2eb8479034d 0x1e5c04c80910e11) (w 0x6362eb87a70a82 0x63413d84b1031d 0x15944f3418d82d2 0x14fc357418f8a32)) (q (w 0xd1c33a8878834f 0x1abc35286991412 0x69a0dec69b07de 0x2d620d3c6a707de) (w 0xfbc28284750b3a 0x1a2a0e4c69b034e 0xab4617812b1c5e 0x91424886950d1e))) (q (q (w 0x85e34f869b0d52 0x8c10b85430d25 0x69c33a83450392 0x1a6c1f786af1412) (w 0xe040de86a50d32 0x14f401141a79c02 0x35b40198d1a837b 0x1aac34980970c8a)) (q (w 0x166408383930b3a 0x85e4a08d1a8393 0xf5423cc3231a35 0x1a3c0d3859d0d56) (w 0x17da287cc3501ae 0x3c9c5bc80390ba6 0xecc01c4565877a 0x1594349800516fe)))) (q (q (q (w 0x72461a850f023a 0x3c9c34741c9834e 0x143c08e81c90767 0xe20e4cc35034e) (w 0xf541e88721088e 0x8c2a486931e4e 0x30d40e481a70d32 0x2dfc1d941c983a2)) (q (w 0x72410b812a8767 0x167435581a70766 0x72661a811d186a 0xf4402c84790d1d) (w 0x30d42ce86ab07aa 0x3ac20e4c1c9034e 0x115210bc0230b32 0x22e4088869f00d6))) (q (q (w 0x1ac44d885ff10b6 0x72434586970b26 0x69e0d382170d2a 0x6f435583810489) (w 0x166435785430d26 0x16840d3c59d034e 0x85e66580228393 0x10f421c83e91e35)) (q (w 0x111e60d80228767 0x1eb223cc3650b59 0xbc4690450f9a0a 0x1c40e4457385ea) (w 0x1474011458580ea 0x174e47280228a3b 0x175c46086b70cbd 0x2db45f145db90be))))))) (q (q (q (q (q (q (w 0x214c12288368c83 0x1e9a347c48706d2 0x216c2ed85ff0c82 0x247c3fd876f14e6) (w 0x1bec34788390d6e 0x2dc028805701ae 0x19064da865e8bb7 0x1a3e5138961106d)) (q (w 0x17c4598b130cbd 0x363432f469590a6 0xea441b803102de 0x1a3e34a8a270d1e) (w 0x176e34785db0c81 0x1b6432f80911595 0x214c41b88b5041a 0x2b5c299865e8c83))) (q (q (w 0x26cc5c98d0a8d1f 0x376436c8dfb141a 0x197c00c8c4f0132 0x5bc34783a91b1a) (w 0x190441785d712c2 0x34fc79346958bb6 0x149c0f385010316 0x1f3c32f8abf02e2)) (q (w 0x1a661da8b0a8317 0xf4428c86a58b0e 0xe6c028805717c6 0x1a5402f88c10316) (w 0xf5a0c5c5db0c82 0xc9c0f38513002a 0xa6c32f81710c56 0x62c02f88c11626)))) (q (q (q (w 0x2f0234ac5db0c82 0x11d452a8dbb038a 0x197c31580990db2 0x5bc1d481e11b1a) (w 0x20bc3208695144e 0x62e0d5818b0bb6 0xdfc422859d1039 0x8a320c7e70702)) (q (w 0x363402f46959626 0x2b4401146a78752 0x14643528dae8d53 0x8441cd83cf07ae) (w 0x3b7403e80ea8d4b 0x22d4527868f1096 0x62c3e786a51182 0x176c0ef86a703ba))) (q (q (w 0x3ae32080310cbe 0x1a9c07582451709 0x197c2ed81df06d2 0x2c2a075c6410062) (w 0x1eec5ed81dd8b0e 0x19061088efd0a2e 0xa1a347c25f147d 0x36e2352c0c9054a)) (q (w 0xa941e146a78576 0x1c864a580228787 0x8a1cbc3970045 0x81c0114205840a) (w 0x8261048022840f 0x8a297c52f0045 0x145401145178a2e 0x146628c80228a2b))))) (q (q (q (q (w 0x8a237c46f0045 0x141423a47379192 0x144e289802288eb 0x8a295c52b0045) (w 0xe3c01140b18162 0xe561ca8022871f 0x8a1cec39d0045 0x834011439b8736)) (q (w 0x14b62968022841b 0x8a108c2110045 0x2344011420f841e 0x1fee4f580228f3b) (w 0x8a239c50508e5 0x28b40114839946e 0x2326507802290f3 0x8a468ca250045))) (q (q (w 0x2b7c01148e594ae 0x250e5718022927f 0x8a4a4cadd0045 0x25a4011487f90fe) (w 0x1cbe39780229297 0x8a3ddc7bb0045 0x213c011496995c2 0x26d62828a3c909f)) (q (w 0x8a47cc8f90045 0x2d3c01149e795d6 0x283e5bd802293d7 0x8a45ec8bd0045) (w 0x1cac0114a25977e 0x28b65e180228e57 0x8a1d0c5050741 0x307c011473b8e76)))) (q (q (q (w 0x28f62828c40946f 0x2cba52bcc1d0045 0x2ae40114a798a0a 0x2aa65ef8022954f) (w 0x8a556c5051899 0x2f6c0114ab997ba 0x2b1662b80229577 0x8a565ccb70045)) (q (w 0x33440114ad19b66 0x2b7e6e2802295bb 0x8a570cdc30045 0x29840114ae39b9e) (w 0x2bae6e4802294c3 0x8a579cb210045 0x39540114ae795ce 0x2c4e72b802295ff))) (q (q (w 0x8a58bcb4d0045 0x225c0114b1b9816 0x2abe5578022912f 0x8a58ece3f0045) (w 0x38d4011445588aa 0x2c867188022963f 0x8a592ce390045 0x38ec0114b2b9c7a)) (q (w 0x2cbe73f8022965b 0x8a59ecc610045 0x13840114aa19542 0x138e271802289c3) (w 0x8a5a1cbad0045 0x107401145518aa2 0x22364468022883b 0x8a0cfc19f0045)))))) (q (q (q (q (q (w 0x14141d44b4d96de 0x1d76282875c8753 0x20da5a7ce770045 0x141411f48378a0a) (w 0x2bc65788022847f 0x8a2f6c5050bd9 0x3c140114b519df6 0x16c62d8802296a7)) (q (w 0x8a298c5310045 0x141449a44a5894a 0x2d5e7778022926b 0x8a1d1c5050745) (w 0x14146be47478e8e 0xcce282833296b7 0x8a5b0cf010045 0x3bdc01147518ea2))) (q (q (w 0x21ae282886a96c7 0x17a5b6cefd0045 0x10c011405f8a0a 0x11f623e80228087) (w 0x8a331c6630045 0x10440114b6f9e26 0x17a62f480228823 0x8a31dc63b0045)) (q (w 0x3c6c01145e38bc6 0x2dce791802296e3 0x8a5bdcb7f0045 0x289c01148b7916e) (w 0x5ee282817a944f 0x8a0c0c5050301 0x141459c4b7d9bd6 0x2dfe72080229673)))) (q (q (q (w 0x8a10ec21d0045 0x50c01146318c62 0x212642480228287 0x8a121c2430045) (w 0x2d2c0114b81999a 0x91612280229697 0x8a05dc0bb0045 0x184401147ef8fde)) (q (w 0x12a625480228c23 0x2c42310c6210045 0x14141964b118a0a 0x16de2db8022865b) (w 0x8a405c80b0045 0x24bc01145338a66 0x12462488022925f 0x8a284c5090045))) (q (q (w 0x14144f14b7796ee 0x212e425802293c7 0x8a2d6c5ad0045 0x1a040114ab5956a) (w 0x290652080228d03 0x8a1adc35b0045 0x24ec0114abd957a 0x159e2b380229277)) (q (w 0x8a326c64d0045 0x80401143eb87d6 0xaae15580228403 0x8a57dcafb0045) (w 0x223c011448f891e 0xd961b28022911f 0x8a22bc4570045 0x270c011403b8076))))) (q (q (q (q (w 0xdc628283709387 0x8a3f2c7e50045 0x14d401143398672 0xa2e14580228a6b) (w 0x85256bcad70045 0x170401142158a0a 0x265e4cb80228b83 0x8a097c12f0045)) (q (w 0x360401145838b06 0x2e5e76b80229723 0x8a0d8c1b10045 0x2544011418f831e) (w 0x6f628281bc92a3 0x8a1d9c3b30045 0x1904011447988f2 0x141639a87888047))) (q (q (w 0x3400283e91549 0x3ab41e480208c83 0xf2604a86448043 0xd9c5d9879d061d) (w 0x149c6eb8353063a 0x35a44c781310052 0x69427981f902a2 0x240f381e51122)) (q (w 0x114c2cb80950236 0xb42c785990272 0x114e67480db0792 0x7c36283f70261) (w 0x46c09c859908a6 0xbec1c9802d012a 0x167c00fc3c9020e 0x7c4708c291a16)))) (q (q (q (w 0x1c3200fc02d012a 0x4fc0a081f11c32 0x15cc0d580d7157e 0x37dc23983388273) (w 0x2e942b988a11b72 0x1c3219cc1ab0272 0x4e458183390b3e 0xa6209cc01f0356)) (q (w 0x250219ccabb027a 0x7c50e80331ad6 0x33ca1e4c59f1a16 0x46409480331862) (w 0x4662cf801f0792 0x7c2eb854917ad 0x2bfc0a541298232 0xf260a085951552))) (q (q (w 0x147408a829303c5 0x50417981e9127a 0x46406b81290792 0x109435a41e9803e) (w 0x386428b89070a3e 0x3c7c0f4813d027e 0x25dc38881290b3e 0x27bc49c8141001e)) (q (w 0x4e408c80b701ae 0x14ac1c94119803e 0x145c5eb82950596 0x33408c81071a0e) (w 0x52c09f813d0282 0x4a606b801f0292 0x2d6c5fa854d17ad 0x36c4bb81070c7e))))))))) (q (q (q (q (q (q (q (q (w 0x7c06b8129027e 0x4a42c78d848253 0x33408c82cb0b22 0x4ec0a3814b0282) (w 0xa5406b801f0292 0x7c06b813d027e 0x45608a893c8233 0x2ba4783850106b9)) (q (w 0x50408a81e302f2 0x464177801f01ae 0x45600f80d71a0e 0x45414985490a39) (w 0x2f5c08c82f30282 0x45600f80d71a0e 0x1a208cc3971a01 0x2a41db80f70462))) (q (q (w 0x2aec1cd83d100ba 0x1a60478c310422 0xe4c03489771375 0x45400f81070a92) (w 0x3de68387028153 0xbec10583410bb9 0x2a407b808f023a 0x2ffa00fc115003e)) (q (w 0x412054c0d90732 0x3624753406380c6 0x108436a41058a8a 0x15243b54115903a) (w 0x4e62cb8b8c8253 0x27420f4c5f5170d 0x106c22e42318606 0x1dbc1f789e28527)))) (q (q (q (w 0x2e7c02f43418a7a 0x14621a0c3410ec2 0x166402f43b780ae 0x114e21a80428793) (w 0x1d4c17d88b90db9 0xe5c4c684148beb 0x10d417d86dd004e 0x17d43af88bf0792)) (q (w 0x1d4c3aa85a90b32 0x1c322facbb90b42 0x1364236464588de 0x198c14e86450ed2) (w 0x1dbc3b8875910be 0xf242fa85930b32 0x16743b585a10eaa 0x1da21e4cb8b0eb6))) (q (q (w 0x2d5423383370c52 0x2b0c50487410cea 0x13432b88c1170a 0x14fc3b383c90e66) (w 0x1c043b18b8b0eb6 0x1b743ac87650eae 0x16843aa877105f6 0x16742cc876f0ed6)) (q (w 0x7cc73043c98b26 0x1106220858c8beb 0x1ad636a80bf1019 0x30ca399c0890e39) (w 0x14fc3b34735865e 0x1dac0f4876516e2 0x1d9421b843b0b22 0x2c820f4c76f0eb2))))) (q (q (q (q (w 0x28dc2238b6d00a6 0x1e761f48852886f 0xe5c51987650eb2 0x10cc2cc88c8917f) (w 0x1cac3ad837f0ec2 0x1054519830f117e 0x11dc1cb875910f2 0x164c46448bf8eca)) (q (w 0x2386512839707de 0x16543aa825f01d9 0x2dc03586310dba 0x105455c8089137a) (w 0xe5c1eb8765086e 0x1dc453e8b0c81db 0x1ae405b86dd01da 0x1ac69e8415137a))) (q (q (w 0x1d841ec839707ae 0x1d9421b884f11c2 0xfa456f870281db 0x8441cb87591466) (w 0x18c63b28437088e 0x18d406d885b03fd 0x2ae456f83d908ba 0xe5c4648631016e)) (q (w 0x1cbc20d8765086e 0x27ec2e7810883ff 0x7fc22e843b0c7a 0x2b7c1ec88e10ec2) (w 0xe5c06d8ab90dba 0x42620d8765086e 0x7424d81e9117d 0x1d945908b1f13f2)))) (q (q (q (w 0x18c446484330ec2 0x84438183970e5e 0x7a63b28437088e 0x4260f480b70211) (w 0x2b7c19188e11509 0x10dc08480ed1572 0x170c1ff40ed8eca 0x1a3c3aa410988b6)) (q (w 0x2ee4314876b0b3e 0x171c42d89db0bfe 0x4243b083ef021a 0xc9c1eb806b0112) (w 0xd243ad876908ee 0x119c1818309068a 0x2dc208833701da 0x34f435c8adf082a))) (q (q (w 0x4261cb89bd0dba 0x7a6237898313e5 0x18d42c88b0d0ee1 0x4441be885b0ed6) (w 0x7a423b834b0eb6 0x2e5c20880ed00d6 0x1b7469e86b907b2 0x28243b08397137a)) (q (w 0x2b7c3ac87650212 0x7fe3df875a8213 0x4241eb8a0b0622 0x104419b89bd0dba) (w 0x4261cb8415016e 0x11dc219c3490f39 0x1d943ac83d7064e 0x2b7c20880ed072e)))))) (q (q (q (q (q (w 0x1d6410b84328b87 0x2b7c4fc84110eca 0x10ce1cb85c3003a 0x7a44c181390461) (w 0xf243b0843308ee 0x170c04480951216 0x145cb8adf0212 0x7fa084c39701da)) (q (w 0xcbc1da830f068a 0xf5c22a85190622 0x36402880570dba 0xcdc05b81090e06) (w 0x1d943ac8411082a 0x17445cc4109872e 0x1d6c08487590eca 0x1ac04786128273))) (q (q (w 0x3b42068b210282 0x1d8422e863d0b9e 0xf643ac87650ba2 0x7a65cb81090836) (w 0x43c0a080d90db9 0x2e5c0f487fb016e 0x18f42e780ed11ee 0x1d942e8876108ba)) (q (w 0x42420d83d90eb2 0x2fb44f041098272 0x3b41cb8aa308ee 0x4e6084845515be) (w 0x42422a8adf17d9 0x23c3c586dc83d3 0x7a43fd83370282 0x213c1888adf01da)))) (q (q (q (w 0x1d6c084845500d6 0xbec36e40ed8272 0x4e65cf87608213 0x331a0f4cd6902b1) (w 0x1ac0b041ff8282 0xcbe307881c82c3 0x1ea2168c25d05a1 0x1f22206c6bb13ee)) (q (w 0x14f44174433884a 0x121453085990b87 0x1104418460f88fe 0xc1c14e82a50546) (w 0x298a183c483090a 0x20bc41284d90ab6 0x164c2cc8d910e62 0x120423f88e30256))) (q (q (w 0x32c43c183070906 0x183c0aa815702a2 0x1664162859d1052 0x68e0dc81a2858b) (w 0x166441785430ec9 0xfc456741b9858a 0xc1e2cb85c2858b 0x29843b2859701dd)) (q (w 0x3be242847f060e 0xc1e2cb853f105d 0x107c19d889b0bf1 0xe1c40187dd050a) (w 0x22745708c4303f6 0x66429e8277125e 0x12140958d91104a 0xa940dc88130906))))) (q (q (q (q (w 0x1cc465880ef0f06 0x20bc0ab815502a2 0x54623f83070b2e 0x54447181f30ec9) (w 0x120423f83071046 0x3be2c880ef0f06 0x5ea0a8c0990745 0x556045827d07ee)) (q (w 0x6e440980ef19b5 0x3bc2cf8cda81df 0x55c2d0881282af 0x10d448740ef81de) (w 0x1546ee4157921a 0x6e6490809c82f7 0x15404e80651159 0x5ec1ba42858c1a))) (q (q (w 0x211a0bdc285079a 0x162c59142858b1e 0x32439443078e12 0x1ac18343a390de) (w 0x5ec2eb805505e6 0x6e20bdc3cb0b12 0x18fa0bdc17b00aa 0x21c29481b98a96)) (q (w 0x5020bdc05502f6 0x1540bd849f0776 0x39ec433417b8bb2 0x5240a38276860f) (w 0x9f459141478296 0x7404e82f3028e 0x51e02a817b079a 0x51c02a89210141)))) (q (q (q (w 0x103435d87728143 0x9de2a686f282f7 0xf2c56143bb8dba 0xe8c3c7440d85e6) (w 0x8dc53b43a3901e 0x11fe2a6863e8883 0x51c02a89210e06 0x108a050c0a1081a)) (q (w 0xe4a0a3c5930b3a 0x1664050840d820e 0x3c22240c0a105f6 0x175c02a82f30b32) (w 0x120605084810126 0x314a241c64b0141 0x284049848100aa 0x92e12a824a890b))) (q (q (w 0x1ac18885cd078d 0x92c24183df070e 0x25c26f82f3180e 0x28404985d91c06) (w 0x127c0dc43c780aa 0x17645488483078e 0x6e602a80a10126 0x6e424285971085)) (q (w 0x27a0dcc4810142 0x2b0c23f409f9242 0x15417980950796 0x6e402a809f0142) (w 0x15404a8702878f 0xf1c04f81b90142 0x2b0a02ac1b900aa 0xe14442409f85e6))))))) (q (q (q (q (q (q (w 0xf2e1c982fa878f 0xf7e013854f05f5 0x28402a80850372 0x2162a7802680ab) (w 0xc52050c3c7074d 0x2c2c28c41b980aa 0xc3e077830e862b 0x28221e3c0ef1101)) (q (w 0x3bc436447f81de 0x120e077893e8903 0x1a005c0ef0015 0x3bc1f4400781de) (w 0x12160778b2687d3 0x19ca26fc0ef1179 0x3bc5ff452981de 0x162e0778dba8ab7))) (q (q (w 0x3742096c0ef0259 0x3bc65145c381de 0x176607789fa8b9b 0x1cfa2fcc0ef1641) (w 0x3bc234460f81de 0x184e0778b6288d3 0x3c32318c0ef1e15 0x3bc31d464b81de)) (q (w 0x19ce0778b708c77 0x36d2347c0ef1429 0x3bc5c446bb81de 0x1cbe077874c8e53) (w 0x2df20acc0ef02b1 0x3bc171473f81de 0x876077821c85c7 0x351a30ec0ef0c39)))) (q (q (q (w 0x3bc0e5474d81de 0x1d960778dbc8397 0xec23c1c0ef1365 0x3bc4d743b181de) (w 0xd9607783648f3b 0x76a369c0ef0da5 0x3bc23c41db81de 0xece07783b288f3)) (q (w 0x19020d8c0ef0361 0x3bc054464181de 0x10de07784368153 0x7a22e8c0ef0ba1) (w 0x89456540ef81de 0x175c2cd894683d3 0x1f762cf8d0a8f93 0x91a30cc61905a1))) (q (q (w 0x200e0a982710b86 0x254a409c53d0f99 0x27c5514823972e 0x20962cb87cc813f) (w 0xfa404f48298a86 0x20c61bf87aa905f 0x210e2378b3306c9 0x2b8418783b908f1)) (q (w 0x11e6237894915da 0x1132427c41f11f9 0x1f42226c2eb05d2 0x5ac10b486d8b1e) (w 0x226e1be87b69103 0x27a44ec46f09dd 0x11bc45248bd87de 0x23de1c287c4917f))))) (q (q (q (q (w 0x163c38648299052 0x1f142c9889a921b 0x27143b28d84925f 0x6ac2c78b2519ca) (w 0x2782322c46f0c8a 0x1b8a49ccafb073a 0x16643db493f8f62 0x20a62a187cd1052)) (q (w 0xd143718bb10f55 0x28cc20880b719fe 0xe5c172847f0ba2 0x17f21a2c8290eae) (w 0xe5c34883450cba 0x1f321a2c8290eae 0x16643e649498a82 0xd143d785411307))) (q (q (w 0x1ef429f8982868b 0x14fc3e64345868a 0x263629f87bc9307 0xd2c5a185b10279) (w 0x20a43ab82e508de 0x19b63368656931f 0xbb417482a50c52 0x20a43ab85d70f22)) (q (w 0x263c3e0886d0f8a 0x1eac03282450eea 0x15043e688290eae 0x263e3d7854b0f7a) (w 0x263c4d7c3451135 0x26bc3e2498f8f8a 0xf6431a845c935f 0x17f408789e710b6)))) (q (q (q (w 0x106c05b8cff0dc6 0xd2c2af89e10c3e 0xd143db88290eae 0x26bc3d5898f072e) (w 0x1a0407e85fc8c3f 0xe5c4d787ab0c3e 0x187e4148757131e 0xd243de83e91305)) (q (w 0x187c17284790b5a 0x3f441849838822 0xd143db88290eae 0x223c3444831872e) (w 0x20c42fe86810122 0x1a2641487571306 0xf643ba8b070d7d 0x279c30980dd01a6))) (q (q (w 0x20a43ab85d70f22 0x1afe20d83450f6e 0x23442ec843d01bd 0x17f44fc80990bf2) (w 0x1a241cb88290eae 0x46a06fc6890d7e 0x33c00c81f7181a 0x17e422a83d719fe)) (q (w 0x175c1cb80df012e 0x33e1a288290eae 0x187a06fc0db0951 0x13ac2aa41f78b2e) (w 0x13547798db8868b 0x15043d74345868a 0x1f32067c0cf0aab 0x792067c0cf03ee)))))) (q (q (q (q (q (w 0x107c0a241f783de 0x279c59a85fc8c3f 0x1f342aa88290eae 0x16743db45558b2e) (w 0x154235fc41f0d13 0x5cc10b4831840a 0x2b7410786770bfa 0x165c24184651062)) (q (w 0x20a43ab846f145a 0x2922232c555019e 0xbac17682e90d7e 0x1f0406787b30fa2) (w 0x1afe0c8855588ca 0x1a22418cdfb15a1 0x234c2ff88fb089a 0x9540f588310eea))) (q (q (w 0x1e440b781b103c2 0x1ecc41487570bae 0x912226c7d1019e 0x102431688f506d6) (w 0x6643ba8a27016e 0x1afc22687390aaa 0x1d5c17582e905ce 0x1f0406787b31052)) (q (w 0xb9e2c8859708ca 0xb9e173898d1049 0x113614e80b71695 0x1f1412285991135) (w 0x1196414875705ce 0x11bc3e045559292 0x274c29f86290f7a 0x154405b84090c5a)))) (q (q (q (w 0xbac17682e90952 0x1d5c10682e70f8a 0x1f4423287cd1052 0x1b8a204c0cf0f66) (w 0x26404b86210c92 0x15543d7840900d6 0x20a43ab85d70f22 0x1024173892e8813)) (q (w 0x20a412287568813 0x11bc2f044098812 0x17f45c8893e88cb 0x33c3d982eb05d2) (w 0x1d5c03284090eea 0x20a43ab816f1052 0x15463d7854b0f7a 0x427d84d910d9))) (q (q (w 0x1a1c2f5866103a6 0xba40cc84c10cae 0x1dd417c82f705da 0x1f1441487cd0812) (w 0x83c3dd42ed85ce 0x44c1a385fd061e 0x11bc55083f3153e 0x154439c82ed0f82)) (q (w 0x1f34032854b0f7a 0x1d5c17287af0a82 0x17f2172c7ab1052 0x20a43ab80650b82) (w 0x1ef2176c2e50f56 0xb943d5853f12a6 0x1ec2176c2ed0f9a 0x33c3d982eb05d2))))) (q (q (q (q (w 0x2882067c4090eea 0xbc2fe820f0922 0x33c37180970066 0xb943d588290eae) (w 0xb9c3e2838105da 0x1f342cb88f6819f 0x213a172c0cf0a7a 0xb943db42e787b2)) (q (w 0xba6325867485cb 0xb9406785991025 0x366c06e813a819f 0x183a172c16d0ae6) (w 0x120a175c8030b02 0x137c3628305073e 0x11bc2ce859906ba 0xbb62c98005042e))) (q (q (w 0x85c2ce835d0d89 0x16ac26642f788de 0x2a9c47c834d12fe 0x164c25b8303060a) (w 0x21fc0c3859d0b32 0xbb42378c2b042e 0x164c56e42f785ee 0x4ec0d6820f02a6)) (q (w 0x12dc36282fd025e 0x21fc0c3846f0e82 0x85c17b816f05da 0x4ea17cc5990b3a) (w 0xc0618087bb041e 0x1d3c561897f11f1 0x2f4178834d06ca 0x166417c87211686)))) (q (q (q (w 0x21fc17682f70602 0xd32176c46f042e 0x2f45a1830f062e 0xbde17682ef08de) (w 0x13dc0a686791b09 0x167417cc2ef08de 0x11bc17680bd0e42 0x5346a543018b32)) (q (w 0x167427b8ddf03c6 0xc04107834d06da 0xbb405e8b430e42 0x11bc17b87bb060a) (w 0xc3a17bc5930b32 0xc061778317068e 0x2b74193839b0295 0x166424186771aa6))) (q (q (w 0x11bc1808b310606 0x25a42c982ed05de 0x183c0778bd08603 0x83c1048d4f035a) (w 0xc9439b81470b32 0x1eec598859d06da 0x25a418083050612 0xbdc17682ef08de)) (q (w 0x51e2ce8aa681df 0x3bc26385930612 0xe6c09e430185ee 0x120c6a983270813) (w 0x164c17682ef0b32 0x51a266c30105ee 0x3bc26385930606 0x166429d414785ee)))))))) (q (q (q (q (q (q (q (w 0xacc0978175029e 0xc3c192859303be 0xdcc237832111f2 0xbb41778147099a) (w 0xc0417b80ef098e 0x53c258853a82eb 0x12c410e8d848963 0xc840ba88f90932)) (q (w 0x51c18784cd1666 0x164c07781c30602 0x11bc17682ef05ee 0x51e0b281f681df) (w 0x1a0bac6a70c75 0x366445a41c38b02 0x2b440b3846f11a2 0x7de57181c3000e))) (q (q (w 0x2de4125806b059d 0x138417983bd0276 0x110c31987090a3a 0x33406a80d1016e) (w 0x22b2125c20d0bae 0x11f4035818d11d2 0x59c0c4847711a2 0x70c00381f715a2)) (q (w 0xaec15f824b15c6 0x334575864d053a 0x6a42e1813c82cf 0x11a41a4830e831b) (w 0x1a440b98735071a 0x36c51441f7966a 0x27545d281588497 0x1fea176c1ab133e)))) (q (q (q (w 0xeb42ec42f78696 0x198c5114301889e 0xe3614e87b9103e 0x13c21d6c06b0c91) (w 0x27d423f444f8122 0xd92234c3970b5a 0x11bc49e845514be 0xc3c1b28c508963)) (q (w 0x2c3c20444c7927a 0x386a204c93d07a2 0x251c6f088fd083e 0x137c2748969066e) (w 0x15b426f859101de 0xf5c0b98387072e 0xf641b2887f042e 0x24f4587832707d6))) (q (q (w 0x36440b2860e87d7 0x353a266c5911a9e 0x342a26fc3030b22 0x2e0426f860f095a) (w 0x2d4c28e8209099a 0x163c09e839b1482 0x2f42768969068e 0x12c426380ef0606)) (q (w 0xfac237893d1286 0xe6c29a8482895b 0xe3c1e8448388de 0x12c649e8365098e) (w 0xfac49e84830279 0x120e23784b1017a 0x4f4204839b0b05 0x2f41f5893d0906))))) (q (q (q (q (w 0x1026256846f0962 0xc9c1ae851307ad 0x3340244483961e 0x2d2c2c789df108e) (w 0x151c2a788a90ed6 0x1e2414e87f7059a 0x12b640181c2859b 0x3b42238b53027d)) (q (w 0x152c2a2854d004e 0x68670881a08963 0xfac00d8327042d 0x1e8c5188f4087d7) (w 0xae614e82b90586 0x131e3b5858f1cd1 0x2b4c54544cd88fa 0x127440c856d083e))) (q (q (w 0x253c73583270b32 0x13344238a430b8e 0x6c1ba87e30676 0x20240358015012a) (w 0xfac41e832708fa 0xb9c26388468037 0x39aa173c8090676 0xb9c40c84c787de)) (q (w 0x2c3c1f5883d08fa 0xc9c00d83d7070e 0x1aac07c87a285cf 0x1bdc73583f70b36) (w 0xb9c3f18953005e 0x11f43b5801b161e 0x1e8c07c86f68037 0x1aac61e859b08ae)))) (q (q (q (w 0x2d62173c76b07ee 0x2fc2266c09f07ee 0x137e19381730132 0x13a62a48ea70ed6) (w 0x20644048d0d108d 0xfbc1c383970bc6 0xf5c0e180b707b2 0x26440184a907aa)) (q (w 0x13a41f588850a12 0x13a606e86428387 0x185a276ce090981 0x1b443c486f710d2) (w 0x3643d180dd0a0a 0x166c735453581a6 0x14d629a853b8bae 0x1b2c4af8e090255))) (q (q (w 0x211c18b84af054a 0xee428f852b061e 0x22a4237834f0836 0x28cc20c84150a32) (w 0xe7410786130b62 0x1e8c3c48535001a 0x9b42ad43b98bae 0xee42a387f70732)) (q (w 0xd3a1dcc5350ed6 0x1fec519846f0c82 0x39ac3fb839d086e 0xee411a854f0a92) (w 0x3a9c309434f8a6a 0xee629a8ec3110a 0x257c34384ed0255 0x15fc18b84af0cf6)))))) (q (q (q (q (q (w 0x340420d8485066e 0x119c006873b0832 0x16c4237883d0a3e 0x14ac42382a50772) (w 0x22a41ce820f0a32 0x175c3d185350c26 0xecc39d44af8f12 0x1dac735854f0fee)) (q (w 0xece1dc800d095e 0xe641368a530431 0x151c750876b0fee 0x320c1d9826d8a92) (w 0xd3e08383b9069e 0x1c8a136c26d0771 0x28cc32043b38482 0x39ac2a787f70232))) (q (q (w 0x147423783b30ed6 0x141368737073a 0xece1dc8535001a 0x153c2728b7b0fed) (w 0x287c363818e8773 0x184c2d88a911152 0x1dac2eb894b041e 0x1e2429a839d0772)) (q (w 0x9b41d9834f0dee 0xd3e2cd87a284db 0x1fda1d9c6030985 0x157436844af8a9e) (w 0x13b62c9884689cb 0x1daa295c1231a15 0xfdc5bd44af895e 0x12bc08383930a92)))) (q (q (q (w 0x3b9c28245358ed6 0x1e8c1ec80ab1262 0x215a2a6c26d112a 0x15344f38eab0302) (w 0x19fc42341819032 0x3b641c487890b1e 0x1450f81fb041e 0xe261368809001a)) (q (w 0x24c414e89a50a09 0x1e8c00680051dc6 0xe241368819112a 0x1ec09281810fee) (w 0x3acc44a86d10e92 0x9b429a888b1032 0x49629a888b1a16 0x1e2444a8c970631))) (q (q (w 0x21142eb85050f46 0x206416288a88303 0x32c02b8a1f0302 0x49405b80591e3e) (w 0x1ee03d800504da 0x14d2092c54f0ed5 0x15241dc407b80f6 0x2e42162c76b0303)) (q (w 0x23c204431982de 0xee63f786008713 0x18a29ac89508b9 0x169c75340639af6) (w 0x9540ad89868a9b 0x294c54b89350aa3 0x1e8c2a6812b1d4e 0x153614181290bae))))) (q (q (q (q (w 0x12e42e088e51c85 0x252c10786810a32 0x22142aac39b16f6 0x15362a6839b14a6) (w 0x48c40c8a111705 0x1ec13688091afe 0x1c2a2adc5d70f46 0x156c36880bf0772)) (q (w 0x83c4238255054a 0x22a42a3858f1296 0x9b440485d70f46 0x1fdc092854d0fee) (w 0x284429a43b98a9a 0x234092454d9032 0xee61dc808f0fee 0x6043b58d7f0a56))) (q (q (w 0x14d456484208303 0x1b4440488190a9a 0x2d401c88ce8843 0x279c1e88ea700b2) (w 0xa0c28283b9000a 0x1b442eb87a3017e 0x9b40c0808d1012 0x20f4531812a8773)) (q (w 0x3a8413484090632 0xee41f788450b8a 0x143431786390842 0x1e8c05f82830a0a) (w 0x202435586d10bae 0x9b403d8181011a 0x4ac70489a88773 0x3b0c2a3831901de)))) (q (q (q (w 0x18e421083b90fee 0xa0c282850d0c5e 0x1b442eb87a3017e 0x1ec0c0808d1012) (w 0x1a203dc2c504da 0x1ec3c480d70a92 0x36342a881c080d3 0x4ac034876b1dce)) (q (w 0x1ec3c48005003e 0x2342a384a880d3 0x1fdc03d878901ae 0x1a43fb812500d2) (w 0x1ee2cc8e6a80d3 0xfc41e84125846a 0x12946a885188303 0x1664107839b13ce))) (q (q (w 0x1dac2cc88a90b26 0x14e453d4125824a 0x9a44ac41c18f12 0xa942f48788858b) (w 0x1e8c0068005053a 0xd5c37b43b98bae 0x1e24136880900d2 0x492210c5d70f46)) (q (w 0x154477344a58a8e 0x4ac25287f71b1a 0x175c3d184210482 0x12964ac86f68843) (w 0x494094842109d9 0x211c1dc89de824b 0x1e8a094c5d70f46 0x95403485d7094a))))))) (q (q (q (w 0x4a430f43b9911a 0x21147568531108e 0x20241cd80910b82 0x175c3d1820f04da) (w 0x4a61dc81251032 0x20cc423858f1151 0x284451a885b0c6a 0xee435581290fee)) (q (w 0x1a437b826d1012 0x12bc094c1251032 0x10860948e6a8773 0x101a252c07f07a1) (w 0x171c1c5894f06aa 0xf8c20f810d1456 0x1fc2e986ab108e 0xf641e8806b00a6))) (w 0x1bdc4048827007a 0xef4092881900d2 0x108413683b90736 0x7b)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,36271648864107700827897895),(1,14647012050793696149510),(3,98967590600839),(5,98967590600851),(7,128652659441770),(9,15238852613418722279455),(13,594281042366814069657065898096),(15,118210050777247),(16,41210611666414574669019477041283711111),(17,1117016964952383602),(19,1753174),(29,8670956108524597166144),(30,8855099247205487943706),(33,995415378846400626),(35,7464223873909382567510261274869794),(36,7084261361771176714298),(38,130869909619371662761017375),(39,954879131560116373),(42,14161666199),(45,127005874454574),(47,16644489331),(49,544748932320243194737175191692),(50,136903090692231),(51,136353267761265),(52,131952066846832),(58,963870386419859479),(61,131956496318576),(66,1753143),(79,127008090284239),(80,131956832207030),(81,64986920965243517535608998),(84,8523382168580378509459),(86,309519165923793816569373777949),(87,131956831363169),(88,1139545409791606890),(89,554662426678488026638034608278),(90,571983612963129057768741756954),(93,5050891988221999788667149110009970),(94,129207784546474),(96,123615100291544634567647238),(97,122407096840658888262115334),(103,67),(111,8080516178031087370354),(114,1117021914566713464),(115,136901680832570),(117,1116995523670302840),(118,986406528108871734),(119,1058472921126355058),(120,136354475810912),(123,968361340858056758),(124,35737819144217),(125,25841342078998),(126,968389382498607239),(127,5111711971772808855189187672096916),(128,76170960693835118029013039),(129,8855473083357954695207),(130,131956832206963),(132,12214255646),(137,1058470170803470504),(138,856729468851143229779579912251),(140,8634062633025789968498),(144,65894390201300223350005895),(146,131956496031856),(148,8855261394934149546010),(149,1425454),(150,6899906535768945041562),(151,8338910223695779127410),(155,562985691508891674),(156,136904231534646),(157,106663836270726),(158,106664104706182),(159,106664641577094),(160,15234908294),(161,16376160370),(162,4612231007314788229180),(163,1085494515534733454),(164,106664238923910),(165,106664775794822),(168,8043748803868984664179),(170,9187523502030688821363),(171,8302021228702559617179),(172,810744151738220686),(174,1022604971449958754996294475818),(176,1950159248327827479),(179,6899906535768206827634),(186,562081301574764766021884788850),(187,94018043166798),(188,8486322025257252274310),(189,1135012671697158205),(192,1013428127752462486),(193,127006882013353),(197,1117021912754937976),(198,581890458266291085233161035922),(199,63475689912756135013843058),(201,1121523315976298665),(203,70729244407042865610743839),(205,2170465435547780508135207559380998),(206,13355924648406880313355),(207,9187537021625127215218),(208,6863017558367844589683),(209,10994750418568285085706),(211,1013428126544494616),(214,102266259734699),(215,128654538801323),(216,8892371076209278574706),(217,128655344124075),(218,1139539912234213546),(220,972895730905194647),(221,15436611648),(222,991347),(224,4868318102953192130084776423186457),(225,75264487766630169192751216),(227,9298194960925039476894),(228,123709487775768),(229,76473229078270016700874946),(231,136904701403248),(236,211692274780987414),(237,480376050129910541992489828498),(238,136355885252797),(244,9298276030114432458866),(246,10552618557642832797727),(249,16173719607),(250,10588994084000791715866),(251,4766938251352913992966193431134343),(254,9150666051479267565703),(255,8523359645634909061254),(256,869297544567668850),(257,117660630065216),(258,100617462112370),(259,102816485367922),(260,99517816004722),(262,102816619585650),(263,100617327632498),(264,102816350888050),(265,837769598330101906),(266,950359589014364275),(267,1058472919313989746),(268,16712073422),(269,819742553758810166),(270,616562451916671906465533198450),(272,562985691509022762),(273,136901412257846),(275,103916131229862),(276,4543799551110257259754182165364767),(277,950309554120777759),(280,1117015867454496920),(283,15435522103),(284,31339772764191),(285,35737819275295),(286,1360145915297783846),(287,136353267212366),(288,1080966727188471920),(289,56524071293057989585592434),(290,102816619053134),(291,102816686727334),(293,8080642281019676934279),(299,1117015860944183375),(300,1058466873409659027),(303,1116998272919207993),(305,126458468417626),(307,986395533261389980),(309,614054529363309102598229131288),(310,131956093378672),(313,131955757572208),(314,698093680397115414),(315,126454440845342),(319,138553901629564),(322,136905304801392),(325,968391028141899890),(329,193528878342232),(339,932341340871843987),(340,1139533864853045312),(341,869297544567799922),(342,8634008573885799587975),(345,8670987641972487307438),(346,1288112510515535901),(347,8634058098081557733406),(348,5132043906836160480282465047666713),(352,1139535512979595432),(354,544971291120320537),(355,1040455771018895529),(356,7637776292669274923143),(358,72543444887794488577597498),(359,2398346976348290105366),(360,1441218405574606903),(361,4543735167950094162212434165039134),(365,1035928528602734689),(367,76169484837217280086655110),(368,856725236946700783730016108570),(369,65893357062023359596052636),(370,71032730817071915745009831),(371,338961118978902206493694522268603397324912),(372,8671010169867034353871),(373,9187320822454533054599),(374,1058448728514576526),(379,8670956121173276180594),(380,41875712499089411993539918368284491890),(381,12215115830),(384,76170591772482038731997334),(387,6369290704536166553420337533911066),(389,76170812975723905808867375),(390,136355549659318),(391,116561924391106),(394,76171477175660780352585842),(396,8523220017003560591474),(398,118210990121095),(399,409863304245633055),(404,963883583378350214),(405,136354878455872),(406,981904029939548275),(407,9298276029017134923869),(408,136904231616576),(409,41210936224587150240700897138117329011),(410,932345739924988055),(412,7158183480143924740210),(415,15052948530999511834634),(416,119309226369078),(417,12175328519691929477130),(418,72846451511323793389117610),(422,119860593524939),(423,136905304703040),(424,128657491853515),(425,128657491869899),(427,562999985562935327),(428,1040432130981044275),(429,69520134538887693346193522),(430,1080990919330308294),(431,194067493543961),(432,131955221282874),(433,37782289463144991978414102),(434,8671010165468115255410),(440,6863013050369096867955),(452,8671010164365583343730),(454,623989486730122048892658516029),(455,118211795902578),(457,16643448862),(458,117112149532786),(459,120410953375858),(461,118211661160562),(462,120410684416114),(463,981902380739747986),(464,623994324019996184869802205299),(465,623987673119747942697870286870),(466,4206308057702352912402),(467,126458871070816),(468,16644751475),(469,1058466322848080019),(470,103913982795807),(471,1013412731167154326),(472,6899915544067912818842),(473,1292599620019126359),(475,1098993768202395762),(476,8855401006522598031386),(477,126456052301854),(480,3579082731498989117471),(481,37783175050993310903001119),(482,83016282325023),(483,977399330331181209),(484,123707273224246),(485,136351656960030),(493,91819354742815),(494,12987070844371909402653),(495,14362787999),(496,9150296712869919252510),(500,1121515618656944322),(501,1058472920454586482),(505,1121523315976560841),(508,9150449853955188408377),(509,123709622239385),(510,1117015867454570701),(516,1058472920454709362),(517,121510397894811),(518,16644300855),(520,990912328974811250),(526,990912327095312498),(528,9150666005292262490138),(529,9298240006265819512966),(532,932345739992227975),(537,104576695600647841765367834),(539,8338914727845095194738),(544,126456320933943),(545,1022419930287661190),(546,8855256894083166642233),(547,1017933926738837618),(548,7600923335263932358715),(549,14020088509750529499165),(550,842273743283134491),(551,8523382168583600005267),(552,968375087236817043),(553,8302030246898272804978),(554,986407080079573106),(555,8523418197380618772594),(559,123314123386405014953541657),(560,562985689629827094),(562,614090803705735646922770079858),(564,71032693928104962286960754),(565,194621209362531),(566,4612231016111954993212),(567,129208120270962),(568,68613440138143526198296711),(569,15436898419),(570,15705333875),(571,15705358563),(572,72846451641947976141127794),(573,4612208495362153349176),(574,8523364138790316728434),(575,1013429227600052418),(576,9150666051479267770566),(577,72544072541012140537995378),(578,995415927595483293),(583,73753072219680453824766066),(584,8523364149785433104498),(593,83017490432031),(594,972895731106128019),(595,197920146923559),(596,842273745968218226),(598,1121499123834781831),(600,1017933925329191015),(601,1080992019110232231),(602,1117020816129196200),(603,1117024664621220008),(605,62569069307998211073687698),(609,1585333595798208599),(610,932332544376094855),(611,8855450584608184647792),(612,136352327458880),(613,74961887327292797154803776),(614,8855477611153751400601),(615,8670987641972487217325),(617,1035941176207614049),(622,1277980),(623,1121523315238166663),(624,8338910223695174844530),(625,1032495794575179479632694444058),(626,8855139778499468288031),(627,1139543212648317098),(628,8855423546513719083120),(630,131956495843440),(631,8670987648569691291822),(632,8523382168583599734931),(633,1135039063399415980),(634,1080994218401956011),(635,1135039063399170220),(636,9150301219222755262584),(639,10670792759),(643,131956429471830),(644,896319142465953906),(645,8080516178032161185927),(647,15034073283),(648,134704335896755),(649,124808731189362),(650,134155586912370),(651,134155586650226),(652,134154512908402),(653,1117024662809133153),(654,124258908258418),(656,1040455772629491847),(658,1013429227600052344),(659,1044962121572802695),(660,98968060395688),(662,136905641074802),(663,136905640812658),(664,1139528917520367730),(665,842273745229897842),(667,76473708738656327737770163),(668,8855419042361449373723),(669,16107708528),(680,101716033282095),(682,7933032297433958342770),(683,129206173704365),(684,126457663111246),(686,35738087579677),(687,1058466873409683663),(688,481920898283561007),(690,65289927201415417851723919),(691,37783138157505163483897887),(692,1117015867252736089),(700,74962256293718160435232903),(702,132504037032000),(704,1121499123834757255),(706,68008792679818029053501463),(708,972895730905047175),(709,842273747646120104),(722,14351864145614343323654),(723,1040449725315539103),(724,157788307726395),(727,15089887040847405711394),(728,1017933924591100018),(729,3383611),(730,128658296979562),(731,70730241089731879131857010),(732,76170960576719535873679407),(733,102266997989527),(734,3449113),(735,1139531114798792861),(736,1121514516997365874),(738,136355549855856),(742,7121294495597609738408),(743,3547423),(744,8302030249098034733250),(745,1139547609016713330),(746,3187043),(747,1581239),(749,9150517408498885935224),(750,842273746773524627),(752,74962256293718161173700783),(753,9335110950026084720754),(755,3481903),(756,58639839069354975934070898),(757,3547439),(758,6863017558368448749683),(759,95661874184234),(760,136354475982944),(761,118211392823431),(762,1117025211222769719),(763,8486470650642897944723),(764,986406526230118514),(765,562982392370028573),(772,3547457),(773,1080977173152276544),(774,100615582834718),(775,98967590625448),(776,6899906536317224271986),(777,8080642278820318175346),(778,76169411027718040785748122),(779,157234122448925),(780,4464503914743447609375),(782,8080516178031825715357),(783,4612231007314721120316),(784,6936818045460558168178),(786,1121523314097250473),(787,131955220676705),(789,1040455773166362759),(792,8302021240799134081227),(793,86871217586206),(796,3514721),(797,6936818041063652671602),(799,126453636186214),(801,131951194325104),(802,8855495628299160641650),(803,563008781655957551),(804,103908211154966),(808,4169450608248966889514),(809,2973999),(810,14020088509750865256508),(812,932341341542989959),(813,4612167953620597465117),(814,986407080079843475),(815,136349240836216),(817,7158183480144126066802),(818,71032730821593108833255558),(819,10551947485560669921311),(821,1139533863912595520),(822,24361050172),(823,9298240005718076661856),(824,23689682966),(825,69823546729544850863652978),(826,127008023109834),(830,65289927304997659861041304),(832,8634044614227690414194),(833,15436791990),(835,3383659),(839,1013431426891710658),(840,1040449725516931207),(842,842266599142613106),(844,1135043461982658749),(846,932345738851205255),(850,94905288935630121780789279),(852,8486470661086043594866),(854,13825998912),(858,9150566931048664883227),(859,1040449725315375251),(861,8302030247998388715677),(864,8634004010904221769771),(865,96723216019005593306497079),(867,1121496924475957398),(870,9298240006267967348906),(873,9187564043223227007144),(875,1135030266030686301),(876,968374537145409671),(877,1139531116342124698),(888,136354475917432),(892,1040455772025577647),(895,27917541402),(897,100065357119542),(899,102264380375098),(900,105562915258432),(902,9298240006267967332527),(904,113259496652878),(906,1747451636638908482),(908,70730536107031019956461714),(910,123155101302880),(912,1062978720179241074),(913,1053945129088696474),(915,579425459663930110099156361350),(916,1013431425616593053),(917,8080646800015688802418),(919,72846451475293346767110286),(920,1135006073687965820),(921,8265109703064537940064),(923,873801144060657778),(925,990912325082046578),(926,1116992773347090489),(927,8043744285425212391538),(928,9150666051479267909830),(929,824246703410585742),(930,1044962121035997319),(931,4868350298766709493825410859974770),(932,824246703410593939),(933,131957033476273),(934,98967926169768),(936,76171477063055943375306866),(942,15436791923),(946,98967590600871),(950,14497112150),(957,9150593984536695742522),(961,72844680538322124993282214),(965,355825057190371350),(974,1085466478256726191),(978,136354542829692),(984,409872651033993247),(989,124259109585010),(991,355825057190371354),(993,8523368657782637453447),(996,15033966688),(997,270248416054075421),(1002,1058448728581857422),(1006,15034073281),(1007,1040450275608043655),(1010,8302021239695461113970),(1013,136354073329754),(1014,1085494518957351078),(1015,1032495794575179479080858001434),(1016,1013410532143898771),(1017,136354878177310),(1020,1040455772226789511),(1025,1121499123834855559),(1029,9187464955233519591538),(1037,37782289539703984942719001),(1041,8523382168583599612018),(1045,292766963208503318),(1047,9187518998432672481474),(1049,1585335794821455960),(1050,128657223237738),(1051,16644882547),(1052,1017928977057505394),(1057,72846451641946876092629106),(1060,75262790449983911955054706),(1061,8523287577596651708530),(1064,1117024664017289336),(1065,16644882614),(1066,3383599),(1067,136355549855841),(1068,131951999328286),(1069,3383583),(1070,1085494518957334663),(1071,127007485976711),(1072,36225235789696792086495108052008951839),(1073,977349845126225949),(1074,9150621011629736509529),(1075,136353804664890),(1077,8523413677836462268531),(1079,1288079525166702614),(1080,16980426934),(1081,9150449851754554531870),(1082,136354878718048),(1083,29058670648),(1084,1017933926604423282),(1085,19260776504),(1086,8264979067335235330075),(1087,1058473471284658290),(1088,8671010155020405497970),(1089,58639802126322834567553158),(1090,131956831862896),(1091,4612208489316584456252),(1092,118211392684167),(1093,1013410532143874201),(1094,828762947018973298),(1095,8523364136589078978674),(1096,1058448728514674830),(1097,136354475212913),(1099,842274297670189170),(1100,9298212975317508284491),(1102,71032915284523648158122098),(1103,2482463),(1104,873804443132747949),(1105,15101247670),(1106,8523413693780991590574),(1107,131956429242426),(1108,136355549724784),(1109,136355549724769),(1110,136353804435486),(1111,64684246675877799494352927),(1112,117661637238967),(1113,1040445325121503367),(1114,16644882646),(1115,990912325216264306),(1116,157236270161951),(1117,1121514516997619865),(1118,1121523315909517519),(1119,71032915266509249380204658),(1120,16644751542),(1121,1121524412870746278),(1122,842273747377578119),(1123,1044962120431952007),(1124,9298276030116244635762),(1125,309519165923766794971609792538),(1126,1053962173465329862),(1127,968374535870169230),(1128,842273746773524594),(1129,1441220604597854264),(1130,1135043461982617785),(1131,131954281717937),(1132,8043465012764586795031),(1133,10552465451750861160479),(1134,123617277192009961460531234),(1135,292766965087682586),(1136,8338941751643963318386),(1137,1044962122311065775),(1139,21542199318),(1140,35738154688534),(1141,1139531115805499549),(1142,136355549724751),(1143,117657543163990),(1144,1441218405574606873),(1145,136350045986846),(1148,9003029041347177382002),(1149,3383643),(1151,2842939),(1152,3416379),(1153,2580767),(1154,8855491084563197567006),(1155,138548264091772),(1156,129207314800782),(1157,66499000698567076326113426),(1158,9187559541825710022831),(1159,14765744323),(1160,851216067459276822),(1161,138555109851260),(1162,136353267761230),(1163,117660630564928),(1164,117659959279646),(1165,103915324973103),(1166,138550679928919),(1167,1040432131183337622),(1168,13892771975),(1169,9150593984536427307062),(1170,3416445),(1171,136351656951838),(1172,842270997188452399),(1173,1013412731167121555),(1174,16107962447),(1177,986391133402873998),(1178,7785363769252576936051),(1179,968374535266123910),(1180,8671010166567827824754),(1181,8670811988390866919538),(1182,14430003350),(1184,932341340804694166),(1185,1139534964968824946),(1186,136352328237120),(1187,136354475720800),(1189,828762947421626482),(1190,35738154819622),(1191,3416411),(1192,1058472920119394418),(1193,127008023109774),(1194,1085494515534741673),(1195,1085494517078286505),(1196,35737886253082),(1197,579425459663930110100766834822),(1198,8597025012095827361942),(1199,1044962120432017583),(1200,1040432130981970062),(1201,15201252107413974097985),(1202,85216513687583),(1203,9150666051479267647654),(1205,15503745190),(1206,35737886253078),(1207,8523269561548874834054),(1208,25841073643542),(1209,1558361475654434842),(1210,8486340030308973068315),(1211,932341340804628614),(1212,842274297670262931),(1213,1117024657037074511),(1214,3481969),(1216,8043600154838469697559),(1218,94905289007684416478355482),(1219,35737886384166),(1220,9150422813657874776121),(1221,118211392954503),(1224,1695939),(1225,130305953980587),(1226,35738154688538),(1227,76171477238713925323776114),(1228,127008760848519),(1229,102816753819802),(1230,8634062628076712738963),(1232,9298275992726473170974),(1233,113810661818503),(1234,7158183480145871061126),(1235,175930249584669),(1236,35738154819626),(1237,1053944579131490446),(1238,1008886589873332303),(1240,175930249584699),(1242,8523233532200489115763),(1243,131955221332032),(1244,9150639005139001606187),(1247,932333094467453063),(1248,104576695564622343550132250),(1249,38386042735230309766337391595998986354),(1251,8043708259925788049435),(1252,1058448728514551943),(1253,1116999922856960055),(1254,131956429406286),(1255,508966138500472874),(1258,842269349196808334),(1259,96218677321870),(1260,9298140884736309698590),(1261,3416427),(1262,14698438810),(1263,9298239962829606625341),(1264,1058466323049865370),(1265,1753203),(1266,1013428127551529110),(1268,131954280882240),(1269,69520134538887693346340978),(1270,1013429223841546390),(1272,1058469622188712090),(1276,118211594215559),(1278,113813010833543),(1279,173177041051677),(1280,111230473644551597720403998),(1281,118211594494102),(1282,16980508878),(1283,117660630016064),(1285,968389382498336903),(1286,1116998273120706712),(1287,986399381619105906),(1289,123708884123712),(1291,986402131606552718),(1292,11807051246234491912304),(1293,9298167939323516395550),(1294,113812541137055),(1295,1121496924475826326),(1296,8486326530506415587462),(1299,842273747041992818),(1303,129207314800838),(1308,1062978719843836079),(1309,1121520016703504534),(1310,569508639874179046496250413171),(1311,1441220604597829661),(1312,1017931725836279922),(1314,9298140911124588765262),(1315,8523229028602338467990),(1317,32342381650910976496230442),(1318,134702725243050),(1319,8523238035801190350995),(1320,123153624793184),(1321,1040449725517127830),(1322,100617193595030),(1323,1017933926738862194),(1324,1013413832088191132),(1325,932353986195153054),(1326,69823841746828046554751146),(1327,1139539913509396685),(1328,1099002566443196530),(1329,3947895998738931843119),(1330,113260302065807),(1331,8264825958692135903289),(1332,1085494518957400233),(1333,1117005969500282977),(1334,1135043461982658740),(1335,100616656593031),(1336,175926222970905),(1337,1288077325875011610),(1338,113261912268854),(1340,6863013045421294633075),(1343,123323420671525002857349186),(1344,12765561280205473407007),(1345,1589907020790022200),(1346,123159128227894),(1347,4543735157975533664551676160458777),(1348,13893189767),(1349,118761685926023),(1350,8634116677871190270156),(1351,1135030259722100815),(1352,124806851977367),(1353,614085967264501865862003212471),(1354,1058466873409683661),(1355,116010826260627),(1356,136352327688256),(1357,136354475212879),(1358,8043708243427744768027),(1359,1121523315976364201),(1360,1121520564311597170),(1362,8523368657784717983878),(1364,1121520564580032626),(1365,9150296712868308394014),(1366,569508639874179046496250486899),(1367,8338770595064497520754),(1368,7969961829221736341534),(1369,4612095881731566403615),(1370,70729097265501268822294642),(1371,9298240006267967611082),(1374,64685132308770368613965938),(1375,873795096478564498),(1376,157784281145373),(1377,1040450275608486082),(1378,1098981675721973874),(1379,136351656935452),(1380,118207567044691),(1381,9298276030114432434290),(1382,118211594018951),(1384,76171477238698530483658866),(1386,1053962174002225353),(1387,8523220017003292156018),(1388,14020088509751939129436),(1389,1085494518957662409),(1390,9298276030114096889970),(1391,986407080079450226),(1393,842274297670066290),(1394,972895730301067417),(1395,1139534962686836850),(1396,15571148995),(1397,846779546565165170),(1398,1085496717980950733),(1399,136901412487222),(1400,1099007517198532722),(1401,842274297670320242),(1402,4612208489316651565116),(1403,176478126571608),(1404,9297816612368999489627),(1406,981871590655615111),(1407,138555109695602),(1408,127008761258150),(1410,157236001693727),(1412,136354475982927),(1413,1135043461982617789),(1414,1585335794821431325),(1415,1040450275608019079),(1416,6899902032168378056819),(1417,1098993770350174322),(1418,932346290217803935),(1419,1121511768487010418),(1420,981886983952621703),(1421,8338874179505261527154),(1422,8670816494190054449266),(1425,873799495061749894),(1426,1139534963089514610),(1428,1040450275608092807),(1429,9298176929482153582706),(1430,8670956105778502721650),(1431,1017933924859535474),(1433,1085496717980852429),(1434,1040450275608289415),(1435,131956429209654),(1436,6936818044912748806259),(1437,75264229494205337832972438),(1438,134150553231474),(1439,4612208486566060326968),(1440,4612122917624860860447),(1441,1058472919582457970),(1442,23689961528),(1443,1288059732078313497),(1444,130306826453197),(1445,846779546565034098),(1446,968374537346556018),(1447,1058472919582482546),(1448,623996741355054502675345465458),(1450,129206509478086),(1451,74962293205203111694614642),(1452,9150666051479267893455),(1454,1040451924875927757),(1455,1058470170803519662),(1456,76171477238698530349047922),(1458,1040455772629557383),(1459,85222285762590),(1460,127007486197961),(1461,1058472920723677391),(1462,124255217016946),(1463,8634067138824910782578),(1465,107214867447922),(1466,13577844094020107509868),(1467,1121520566325100658),(1471,1121511768352768114),(1473,4612122917624928018491),(1478,1080977172481187894),(1479,13825916982),(1480,824250001945419890),(1481,1013428126947156118),(1482,131955221250102),(1483,986406525491798130),(1485,226507784462395),(1489,1058448728716075162),(1490,102816485294234),(1492,12953501750),(1493,819754099772031030),(1495,16175120566),(1497,15436529779),(1498,25841342079002),(1499,1139531114798727325),(1502,14020088505352482938909),(1504,1058449279075868826),(1506,554655172828305338993608933524),(1508,9298240005716868702286),(1509,896312544523829383),(1510,120960977551507),(1516,8670987648019868377263),(1521,103366643761299),(1522,1080966171660509242),(1523,136354878406714),(1525,6369300612288459218998474782474287),(1528,9187446931491174793366),(1529,139098825031710),(1531,131956429013022),(1536,9298023808193931870364),(1537,9298023808193931911324),(1539,106664641618054),(1540,1053967119656738962),(1543,129204831371294),(1545,8486470663288824971398),(1552,74961665934849711506137249),(1553,1040432681274695830),(1555,873794544776364166),(1557,8523413684433464967302),(1558,968391031765778567),(1559,127007485845639),(1563,1040455773166624934),(1564,13893132430),(1566,69823804979453883109982342),(1567,1058470171944542378),(1570,1630414672719790122),(1571,1044962121573064870),(1572,76171182131347190535766170),(1573,76171182131347188388020378),(1575,127008760782983),(1578,123157785485370),(1583,8486511180284925698087),(1585,35737886384170),(1590,927847083938684992),(1591,1008919579114479680),(1592,131956428636239),(1593,1008911877231206464),(1595,69521499588903459315114023),(1597,1080987069697146934),(1600,7600896314770914394139),(1602,1085496717980573866),(1603,119861130215514),(1604,1008893185533534238),(1605,1080987069696950302),(1606,1080987069697228864),(1607,131956429291584),(1609,927828392241012766),(1611,945838393240854617),(1613,986391134678106271),(1614,788217906391597191),(1618,123159128260666),(1619,7158183480145401471146),(1621,131955221053470),(1624,864790096045736000),(1626,113262583488576),(1633,123159128309824),(1636,1080950778497720350),(1639,102816753819818),(1642,101716571013289),(1644,837765749569536142),(1648,136355548954703),(1650,1139539913509134509),(1651,123157785206842),(1654,1013397337601654926),(1655,131951194325071),(1656,968375087236645023),(1661,138552827887740),(1663,8080642278820653785222),(1667,968374535870103686),(1668,837756402579759239),(1669,16107962574),(1671,75264155684704447117074579),(1676,136355548954721),(1679,123155101302897),(1680,1058470170803527855),(1681,9298212975316300472413),(1682,131956026753114),(1683,13826023521),(1686,65289927304997658451706002),(1688,96768768532615),(1689,8892141388779454971934),(1690,1053944579802652841),(1691,132501754994718),(1695,1117024664621359272),(1696,131957033476281),(1706,131951999180830),(1707,132501755133982),(1709,119861063303371),(1713,1058472916629209118),(1715,129203220455454),(1716,128104850071694),(1720,113262784815201),(1721,70730536080009972552138919),(1725,103916131229846),(1730,9150666051479267508390),(1731,136355549855950),(1733,131956429406321),(1734,968376736504135827),(1736,8707921672960638042284),(1738,7158165463547801493650),(1739,7158160955549053804686),(1740,124808999657623),(1741,71032730672954528108855430),(1745,107214665932886),(1748,129207314800775),(1749,981871590655615127),(1751,103366643605651),(1752,968375087236792473),(1756,124806650757288),(1760,1040445326933483655),(1765,9150639005135377129515),(1770,1044962121572728967),(1776,136354073067610),(1778,136899801874462),(1780,1040432681274720431),(1783,968375087236694151),(1784,1040437628540108969),(1785,66195846802871445708161179),(1786,1040418382992457758),(1789,8375664084311025746090),(1791,873798944500736151),(1795,846779546028318867),(1796,8855491099955487432747),(1799,8486430115490425069607),(1805,138555109589116),(1807,8633913996085943459883),(1808,1008905284121591904),(1810,7896044219949998620695),(1812,69520318997307479908802582),(1813,128658296430698),(1814,9150620988537844391975),(1815,481935191867514911),(1833,109412398870107956040917039),(1837,569517707998458322523526422662),(1839,136351924568119),(1840,136351925583930),(1842,136353804828750),(1843,70730425570672415227732015),(1845,136355549462640),(1846,126456052252696),(1848,15053106169082507141186),(1849,8523368657783107010706),(1852,9298275991627162722397),(1857,8296446400106602086429351135739938),(1858,136353804419100),(1860,911200040096166714914433204321),(1867,9150427321111833264248),(1869,927821796580663393),(1870,72544183234950541930258463),(1871,9298140900131283918875),(1872,136355548913776),(1874,932353985121140783),(1875,131956831314032),(1879,74961924184764791938760824),(1881,824246153520562329),(1882,1753209),(1884,117658348314654),(1887,940906974040123966614305194044),(1888,126458467917914),(1889,131956832125040),(1890,138553901154425),(1891,138555109982332),(1895,136353804828785),(1896,69823399006950930005614726),(1900,873801144329461894),(1901,74962256293718160435437736),(1902,1040432681274704047),(1903,4612231007314788229179),(1904,15237573604870793191453),(1907,968376736571383955),(1908,136354475171936),(1913,1085468127255675049),(1919,1013397337870090382),(1923,14497276099),(1924,74960559017599352578392198),(1930,74962256293718161173397638),(1932,76171182131343341439697042),(1938,136355146809450),(1939,118761685377159),(1942,136354878570574),(1944,126456723587136),(1952,2398346975798534291481)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577747 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x216c31a88330509 0x1292029c071021a 0xf402986ab07ee 0x1dac1dc839b0842) (w 0x1bdc13688090252 0xf6092881900d2 0xa029c0cf0335 0x33c38a4003819e)) (q (w 0x4a606785a4821b 0x302061c0cf0185 0x33c73840c1819e 0x136067804c8337) (w 0x4a1c5c0cf08bd 0x33c53f4013819e 0x91c0df80ba819f 0x2dc12a82970536))) (q (q (w 0x1e8c16684e305b2 0x1dac2eb820d025e 0xa0c3fb8ec30a9e 0x18f4304841f0802) (w 0x2ee14288330c6e 0x6fe14e82d5069d 0x24b43f182e7013d 0x1e8c16a89df0bd2)) (q (w 0x1f1c00d81bf0b36 0x6fe2bb840108b6 0x11dc2fb81c30281 0x19520dfc1bf110a) (w 0xe1c28f8405089a 0x70e20f883914c2 0x70c44288a50c4d 0x23ec31e8609037e)))) (q (q (q (w 0x20cc31b89250c6a 0x7b205dc0bb050a 0x7c04f86f707ee 0x18f42e7854f0fee) (w 0x9043b582851066 0x2ec12088850176 0x180416a40bb8c4e 0x59e0b38a26837f)) (q (w 0x1ac04c89110c41 0x7b627485f88387 0x106c142c67108b9 0x17e420a806b059b) (w 0xd3e56f83d9072e 0x18d405380e908b9 0x2d1c2e4885b0b7a 0x29e12d80711e82))) (q (q (w 0x834074c09904a5 0x22450586268773 0x35436880a70d56 0x14ec3d1834f016e) (w 0x1dac56f83d91032 0xd3e1cb89f90772 0x2e5c1a7824b0ded 0x1f8a125c26d0c86)) (q (w 0xf3c39583110f16 0x105419b85d10d1e 0xe5c12587c70832 0x2b7c04c84c6869f) (w 0x1ac125834f09d2 0x1bdc04a8642869f 0x11da1a7c26d069e 0x23842e8832708d2))))) (q (q (q (q (w 0xd3c0f6845507ae 0x7b63e383970496 0x7b42e2801b0c85 0x221200dc3ef024a) (w 0xd3e1b4824b848a 0x1ea1dcc1250c85 0x6c1ea83b90a12 0xda404f824a8037)) (q (w 0x342a03dc01b1a16 0x914735424b8036 0xf6405d824b06d2 0x20640f6880900f6) (w 0x262c095401b8036 0x2ee490801a80f7 0xda412282e71cd5 0x92e1a7809f0176))) (q (q (w 0xfdc2b18b3d0135 0x36bc15c85a285cf 0x1dac355809b024a 0x1fc32142b98dee) (w 0x92c00f82e70572 0x91405d834f013e 0x6c0f6853b06d2 0x1f8c2cc8c708177)) (q (w 0x1bda05dce6b0176 0x26404b86210c92 0x1e8c00d806b0176 0x8d4220401b8a76) (w 0x7b611a85f48177 0x1612125c091111d 0x175c78442b9820e 0x27c1968a5285cf)))) (q (q (q (w 0xee60b98a78869f 0xef63cd89950dd9 0xf8e3d489950df9 0xb4e43982d30df5) (w 0x1992203c5970df5 0x9665e6814104b2 0x10da20ac3970829 0x1c41d144199482)) (q (w 0xf5c35886fd070e 0xc9c0b883f70e32 0x9fc70d8b0f0c56 0x1a42210c0050ee2) (w 0x3c9a220c4770a26 0x14fc42689ab0ae2 0x1104128862b1076 0x1082220c6d902da))) (q (q (w 0xc9c1eb83971132 0x262c3f4844104fe 0xe5c44c83a28843 0xfbc54743a3870e) (w 0xdd43f483a3079e 0x1dc470d81f3108e 0x5400e80990dfa 0x1e3c210806b012a)) (q (w 0x9ec66c852883e7 0x2fc410282510032 0x26436c816d109a 0xfac41d827f0a7e) (w 0x9544ac41f383e6 0xf3e13d87308747 0x83412a89651251 0x10863c785d70f52)))))) (q (q (q (q (q (w 0x108444b83db15e5 0x3b1a1edc12b0f1e 0x341a210cad108de 0x244c0c28d8d08fa) (w 0x11dc55a822d0e62 0x37fc48f444195a2 0x35c604444d94ba 0x283404188d10952)) (q (w 0x175c3e9844d0882 0x11065688477041a 0x8341ed81a514b9 0x110437e8ad108ee) (w 0x28c48943db8f1e 0x8343e98a5d02de 0x70c468444d88ee 0x8b43988913030a))) (q (q (w 0x1bf41ed844d156a 0x9542eb87a90882 0x1e3c210878f15a2 0xf6e0ad894c8387) (w 0x24c3ea88d10256 0x1ea406b89070a66 0x1bf2210ca270bae 0x17fc42d8421021e)) (q (w 0xa740e280b705b2 0x1ea40d48b1d144e 0x2dc1f144218bae 0x8340a982bf0c2a) (w 0xf8e14e81070bae 0xf3e0e1822d079d 0x934220c06b11d1 0x83414e83e3079e)))) (q (q (q (w 0xf3e14185d70f52 0x83457186210499 0x175c63187a887c7 0x2bac12a81910256) (w 0x289a1e7c3cf07c6 0x1ac121829d04ea 0x1ea4106824d07c6 0x25ca121c3cf0bae)) (q (w 0x16dc609880f1132 0x234448f87fd02da 0x17fc035807311f6 0xa7405b82d9059e) (w 0x6942108295144e 0x9f413d87310d62 0x90c12a81c304e2 0x1ea4106828306d2))) (q (q (w 0x90e12283cf0bae 0x2984097856b07a9 0x35c4838c090a12 0x90c37e88d10952) (w 0x9ec13887310842 0x70e12a82830386 0x9d60468093120d 0x1bf413a80df0385)) (q (w 0x2b8c48340df8486 0x90c37e80df1296 0x12dc181834c81bf 0x29544ae85990aae) (w 0x784239849d0b3a 0x5b45ec81ab0a66 0x70e01880150032 0x90e00283b901dd))))) (q (q (q (q (w 0x9d600a81c306e1 0x13c23180ff09b9 0xf5402185fb071e 0x1fcc0f983d71726) (w 0x7ec10288b517ce 0x9d412985990b26 0x175c0e18b190486 0xb400a801902da)) (q (w 0x166445a404f8062 0x2e5c0e1c21701ff 0x29e4027801902da 0x5600a816d000a) (w 0x14cc2cc853d0315 0x6240ac4015802a 0x235a027c1e504a2 0x336402781e50bae))) (q (q (w 0x16740b680151122 0x5404c89e2802b 0x2640b6801d0386 0xcf40ce4015802a) (w 0x6761c588328317 0x4f20e1c46f1635 0x2d7c0d941f396e6 0x5042a487590df2)) (q (w 0x90e09e82f105de 0x1be40d98b4f0359 0xbbc0a0824303e6 0x368a0d6c13d05e2) (w 0x1ac0ec41b38a8e 0x30dc52981f382b6 0xbbc37c812b05e6 0x14944d681ce8487)))) (q (q (q (w 0x1ac0de83d30f9e 0xbfc17782f303b2 0x90c388896b02b6 0x1be4095854711de) (w 0x6cc319814105de 0x4f40d686110322 0x6940c387648367 0xbbc6158ae9093e)) (q (w 0x1524103851c830f 0x4f41798141030e 0x61e0d98703035a 0x14543b685630f9d) (w 0x1514179854b0a7e 0x27720d6c63f0282 0x6b409e415782ae 0x10fc1334187830e))) (q (q (w 0xfdc58741ad921e 0x22618e8089096e 0x61a054c08f0151 0x28e05186d9001a) (w 0x308a0decc230255 0x3b7409541cf948e 0x90e026863c83b3 0x1dca133c95f0255)) (q (w 0x127a13ac7990192 0x1cca179c173064e 0x14bc28c42ff80fe 0x89428c42098412) (w 0x217c0954225845e 0x7260e486a0863b 0x2b7219ec39b076d 0xd9a1b8c141027e))))))) (q (q (q (q (q (q (w 0xcb41eb436d86da 0x26ac09543b787aa 0x79c0c4874c8773 0x14b428c418983ca) (w 0x6e60dc89e4879f 0xdc21e9c07f0d51 0x22c415644218296 0xa9e153812a889b)) (q (w 0xe001861b0685 0x1b3a1a1c07f0281 0x116e20d842d0e76 0x4aa0f5c1eb0255) (w 0x694095445f9142 0x118e4ea812a834b 0x4aa257c6250255 0xbb409541fd83fa))) (q (q (w 0x5d415f863a85db 0x131e322812a82eb 0x298a274cb451065 0xd7c419450584aa) (w 0x1436690812a86bf 0x3b6a28ac87d0ffd 0x9b4321452b90d6 0xbc40c384d484db)) (q (w 0x348c1e044d5801a 0x58408843c1900e 0x4d409981d282c3 0x14b60c48c22826b) (w 0x199a297c5671099 0x1d821d9c41f0766 0xe1473545358a9e 0x78e0f1812a8a77)))) (q (q (q (w 0x14b22a6c0b50255 0x2132296c16f039e 0x1e342c885578786 0x14f454c880d103a) (w 0x15ae1bf85148ab7 0x11bc20485bb1595 0x15cc42e83288ae7 0x5bc0d886f91602)) (q (w 0x187c4a3432988de 0x25143b78e1b054a 0x16c1d181b08ae7 0x16442b58ce70ae6) (w 0xe8e0f6855b03a2 0x1e3c204808b10c1 0x1dcc3c688671cc2 0x14bc3d345778efe))) (q (q (w 0x160e2b389628a5f 0x1a5c3d483e51065 0x9c204808b0b06 0x14be31a852f0a82) (w 0x2acc04582690391 0x17c440e881f0812 0x15dc2b9852f0f36 0x1dfc4e087868a5f)) (q (w 0x20fc6918ede8ae7 0x15cc71788170f42 0x216c4a7852f0202 0x16442b5810f0b8e) (w 0x41c0f683a30256 0x83c09f41018ab6 0x44088806b123e 0xa1c02082ce8747))))) (q (q (q (q (w 0x62c1d180c10252 0x4340cd85d508d6 0x17fc42d85b30d0e 0xca412a880705b2) (w 0x1c5c1b484870362 0x1df415287b51002 0x106407842b084e 0x1a7c42d85ff11e1)) (q (w 0x436035808b0222 0x4342048561100d 0xa940a280410256 0x1fac6f08591101e) (w 0x1ffc3cc880d0efa 0x2d2020c55b0202 0x1ac05a41018882 0x1062ce8040821b))) (q (q (w 0x4a62968a6514f1 0x24041b183590d49 0xa94086886f0b8e 0x155c3c6418b8192) (w 0x164429e8a99103a 0xb661748ac28337 0x21020cdc59d0335 0x30da174c7a106ae)) (q (w 0x29140a243598276 0xd5c3f443a38fd2 0x164402087790f2a 0xc5c255887e8857) (w 0x2d5c10787bb061e 0x11bc5b28b3315fe 0x11ae15687068883 0x20cc297c59d0efd)))) (q (q (q (w 0x11ac095804d0c7a 0x1e0404f849107b2 0x11043c787730e0a 0x11ae0cd85910856) (w 0x16743bf877b1065 0x219a2abc8770c7a 0x50437c446b88d6 0x8ac549455b855a)) (q (w 0x19d41818309066e 0x1674115c321151a 0x66c2c8842b0882 0x62c489456188d6) (w 0xba22b5c1d100b6 0x15842b5812b1c5e 0x1644215844108d6 0xf6427442e98336))) (q (q (w 0x1dcc3c783f90a5e 0xbfc57c8a8088d7 0x171c529894f00fe 0xc43d888b9070e) (w 0x19d41ba8231066e 0x1674190809f151a 0x66c04f884308d6 0x1fe174842b0b22)) (q (w 0x1dcc3c783f90aad 0x20721fcc2e90b22 0x2d043b044e99682 0x97403c83628a5f) (w 0xd8e48e84e90a5e 0x1ea43d383b30f35 0x16442ce83630eaa 0x1fc1fc82e9004e)))))) (q (q (q (q (q (w 0x294c566834280ff 0xcdc45287b1070e 0x2a3433a83750462 0x167445f8321013e) (w 0x16440cd809f08d6 0x2304174807f0856 0x272c559407f85d2 0x1e4c3bb87590fa6)) (q (w 0x1fe2c882e900fe 0x156a0cdc53d1019 0x1fac174c3210922 0xd0e3eb819b0882) (w 0x4ac0cc85ef0f31 0x66c22088070686 0x1f5c2c8880f054a 0x1fc3cc877d0082))) (q (q (w 0x342c020c07f1bc2 0x66e020836080ff 0x1fa21a1c53d19c1 0xd0c1ab83618b26) (w 0x349403f80410336 0x224c750419b8082 0xd8e02083438a7a 0x9a1d9c0c912b1)) (q (w 0x2d5423a43f9813e 0x27c1908b590a4a 0xd8c215c53d0752 0x66e54c819b0082) (w 0x38bc095818b09d9 0x1fc077883d1cd6 0x66c02087891012 0x62e535894680ff)))) (q (q (q (w 0xd8e0208d8b00fd 0xa02235c38100fd 0x259c69a85130302 0x5bc61181cf123e) (w 0x73e15283608303 0x1ac0cc81810255 0x216c2d9886f0512 0x1f840e782d50bfe)) (q (w 0x11ac3bc89c71cca 0xd8c0778041020e 0x19c0208d250336 0x11bc115406780fe) (w 0x22a404f83210e82 0x135c390407f8f12 0xa7c0ea80470322 0x17fc16a82d70542))) (q (q (w 0x172c42d897d0bce 0x119409588b9090e 0x1fc62a872d0f9e 0x606020819b00ce) (w 0x6042a08b59004d 0x19c0cd804108de 0x19c449807e8303 0x9a0e7c0410336)) (q (w 0x6040e785410456 0x66c020807f18aa 0x1ac3a3407f80ce 0x26244c3896d02b6) (w 0x27c17483f10256 0x21320c0c0ef10ce 0xc7c0e7c2a50b26 0xfc416281a68457))))) (q (q (q (q (w 0x8ac2a08027013e 0x10403f81810192 0x311203fc0670336 0x66402686750cae) (w 0x11bc40382e90256 0x27c190874108ce 0x1c5c400877d0fd6 0x19c0cd804100fe)) (q (w 0x5bc4b5846480ff 0x69e29d89468303 0xfec12f8ab30f49 0x2304730809f034e) (w 0x1fc03380411bc2 0x1fe018864280cf 0x31ca0d3c2a509d9 0x16c71787a101de))) (q (q (w 0x1e544a287730f32 0x10403387a30336 0x2d6423781968457 0x1e640cd8eb500b6) (w 0x10403387a70ee6 0x10603389450456 0x8fa033c07d123d 0x4a203ec53d1536)) (q (w 0xe2c067412982de 0xde413085af032f 0x4aa115c26b0337 0x11e4433426b8a56) (w 0x2f943bb807d0082 0xf6c58042898efe 0x11bc5768879061e 0x4ac15280e50f9e)))) (q (q (q (w 0x11e42c88329109a 0x9c14485410f9e 0x1042c88aff08f2 0x2bfc23c88c100fa) (w 0x39603e80410b22 0xd9475a89430ce5 0x11bc08381ad14be 0x1f44bd85a30082)) (q (w 0x299c4b640e581ca 0x17c4204806b0116 0x1f40728947103a 0x10423c8e6481cb) (w 0x301c22342898f5a 0xa7e237840907d6 0x1f407282891a15 0x29e402b89e081cb))) (q (q (w 0xa260b7891f126a 0x3940208b6b0751 0xb161d581408543 0x13bc290893902ed) (w 0xd2c150846f1686 0x39602080e506d2 0x11e475a41779532 0x1e9c3c9804102ee)) (q (w 0x3943cd860b01ca 0x5dc01d83728543 0x10407282a10696 0x5de32e8eae81cb) (w 0x102150c3490a4a 0x2dc09b417782ee 0x17442c98417109a 0x55c3c682a102ee)))))))) (q (q (q (q (q (q (q (w 0x14f4083804101ca 0xa862ce80e482ef 0x5de02f81770751 0x361417c814d1b21) (w 0x108c1a48173042e 0x119423785b116be 0x55c15082178b26 0x396083804101ca)) (q (w 0x10dc460415782ee 0x1040bb846f02ae 0x25140728a9902af 0x95c75040e582ae) (w 0x4aa0abc53d047e 0xdfc11f41778df2 0xbe61e689348543 0x173c088806b0251))) (q (q (w 0x104c19b836b0c46 0x5bc05b831105f2 0x40608381010df2 0x40409589b91351) (w 0x4a62ae878c8203 0x2e405a8ac10569 0x113c1d442b5854a 0x10423a8b650cbe)) (q (w 0x4ea17cc05f01ca 0xc7e5b28c37089e 0x1f417cc53d05f1 0x5bc0d08b228653) (w 0xd865ae83c68343 0xa8c30b8903060d 0x294a183c78d0172 0xd8e1cb831f1b32)))) (q (q (q (w 0x1b5415a83070da9 0x19c0c742b58f1a 0x50469a839d041e 0x8f2033c2ad0362) (w 0xcdc0ad84c10ca6 0xc5c2558b69093a 0x12140ae8b9a831f 0x213415282b5031e)) (q (w 0xd8c41f878d0b22 0x4ac4dc84670f9e 0x63e072804100ce 0xad62d88b650cbd) (w 0xe7456b86db0b45 0x1302183c2ad0282 0x195c06280c1067e 0x273c26d804d176a))) (q (q (w 0x197c00887450942 0x191c426843f0e76 0x1b54183812b1372 0x119c0c788450252) (w 0x10043788369056a 0x1cb441683290082 0x46072883f0f1a 0x214400881ed0edd)) (q (w 0x29c1b086ae8183 0x27c1ec87cf0172 0x18f430486c2814f 0x106c242845d07ea) (w 0x2302062c3d90f9e 0x197a053c76f014e 0x63e21f873b1046 0x105405b81f50215))))) (q (q (q (q (w 0x63c42682a5018a 0x27c1cb8a5300d6 0x29c36a876f1182 0x1e3440e80110182) (w 0xb3a008c0410652 0x6c412a84dd0172 0x16440bd88e8814f 0x18d414984108183)) (q (w 0x43c3df885b066e 0x17e405b8011192e 0x30403583d70622 0x3161948041072e) (w 0x4ac0c7c19911bd 0x3143f08449016a 0x30403585f9016e 0xca40208ca501ca))) (q (q (w 0x25ac1258370816b 0x6c40b78591044a 0x2322060c3970d22 0x3165b7873b0282) (w 0x19cc03583d90509 0x121421c843d1406 0x164457f80c50836 0x2d40fac3970d22)) (q (w 0x2d6194804101ca 0x2612053c10d014d 0x2e4053812b13fe 0x1272053c2a50d92) (w 0x12ac18d8a0303e6 0x31409584850332 0x164440f80a70182 0x1a4405a88170f72)))) (q (q (q (w 0xca402080e5072e 0x29e0088eb5194a 0xe5c12586910281 0x6b42f08eb5016b) (w 0xdf427240b9820e 0x3204224818e8183 0x30608380c10fc2 0x43609f8141088d)) (q (w 0x1a44060843f0e76 0x3ad408381ad072e 0x39402080b90256 0x329400883290b46) (w 0x2d42f840b9814e 0x17e205ac7b90bc2 0x2ed42f8806b016e 0x4aa060c19901f6))) (q (q (w 0x2e440b80c1016a 0x3940208ca5014e 0x150c07640a78652 0x2d405388c0816b) (w 0x29c00883290082 0x2d605a88c0814f 0x19c2d881e906e1 0x2bfa033c2ad0362)) (q (w 0xd8c75a40b9835a 0x29c08380b90183 0x29e00880410652 0x63e35b89210281) (w 0xca400880a70169 0x1f2c35e40118082 0xca42c881f502f6 0x1dcc0cc879b0082)))))) (q (q (q (q (q (w 0x4402d80e50f42 0x182c00887a71d6a 0x2e406080110f36 0x1e9c08380410652) (w 0x4600889450022 0x164442682a50201 0xea423a8adb0d1e 0x14f43c687cf047e)) (q (w 0x26e40e789a8814f 0x1e34053852b0256 0x42053c4750a7a 0x29c00840c18b3a) (w 0x29e54c80e50082 0x19ca080c5930021 0x73e21784310ba2 0xcf42db88d5049d))) (q (q (w 0x23244858d99041e 0x73c5b78415018a 0x31605c83970d22 0x40406288ed1cc9) (w 0x29c00880e50182 0xbe4053c1070082 0x15040948e84818b 0x4421a8129804e)) (q (w 0x29c08380b906c6 0x26e20f4c041018a 0x17fc0a0815d089a 0xa9416a873b08ce) (w 0x219c094883f056a 0xd8c01385411226 0x3140f481070172 0x40402080e5014e)))) (q (q (q (w 0x2e41b180270992 0x10406280a7020e 0xc32062c05f014f 0x1152060c0c1014e) (w 0x18c420840e587e2 0x4a607688c08203 0x40604f81cf0201 0x41c06280b91182)) (q (w 0x30405380110082 0x10622488de8023 0xb6a053c25d12b1 0x4441b40c19112) (w 0x1ca435d81b8818b 0x73e0088be682bb 0xb6a0f4c5931039 0x7d62fc81f38132))) (q (q (w 0x622127c3c90ec1 0x5b436c8251040a 0x34640f442858132 0x20520f4c84d0b22) (w 0x4429f80af0b26 0x7a476281e90b22 0x4fc22340af8022 0x7a62d8839701fa)) (q (w 0x1efa149c2ad0255 0x12141888411066e 0xab66848a0307ae 0x41c16d81f503e6) (w 0xd5c40641f3872e 0x3b0215ac0af0f1a 0x2f9a064cbe70192 0x2bc15a80c9026e))))) (q (q (q (q (w 0x10a409540c98022 0xd540128002826f 0x574229400386d6 0x7d429f8975102a) (w 0x17e420a80990cbe 0x9605b80b90c26 0x22d2001c0770005 0x3240628011004a)) (q (w 0x16a40854025820e 0x17e41568c1280ef 0x2e41b4807700d6 0x2bd203bc397020e) (w 0xcf420d83d90a3e 0x197c17b855f08aa 0x7a407e84771b32 0x41c05c80770fce))) (q (q (w 0x15fa03bc397054a 0x11dc28f84690836 0xa1c0fd84470a32 0x5761cb8901124a) (w 0x2e403b881d0dfe 0x3cb203bc2a5020e 0x2e416d80fd03e6 0x72207ec397020e)) (q (w 0x42c134806b01ca 0x57430085c711a6 0x2e429f80fd102a 0x22d403b82a5020e) (w 0x31400881cf004a 0x4442980c9015e 0x10145648832804b 0x171c42d894f0c6a)))) (q (q (q (w 0x30203bc10f083e 0x1d92057c2db0062 0x159c3af40b9844a 0x8140b185288183) (w 0xcaa062c24d04a2 0x165c008c011004a 0x17ac09a804c804b 0x3960128d0a8193)) (q (w 0x1aa207ec27108a1 0x5cc6ea410b8122 0x57613d85ec826b 0x24f478383f70135) (w 0x1f720e4c009001a 0x5ac3b241cf8b42 0x7d60a0835883e7 0x7ee2a485d71751))) (q (q (w 0x7d2102c5d71181 0x38bc19b812b1b82 0x1da41c3839b0f62 0x3b42048a530ebe) (w 0x7ec0e7806b040a 0x8162eb87530eb2 0x117420f85951c35 0x9a604f83d90bae)) (q (w 0x9a4143c5a101e1 0x1d7c437885b0c6a 0x73c10288c101da 0x73e2eb875303f6) (w 0x73a102c24f0d71 0xb3420a41cf8b36 0x1ac04f83d9031e 0x34620c7c39714a6))))))) (q (q (q (q (q (q (w 0x73c0f682870a86 0x24f40fa41cf8b36 0xff41b241ed89e2 0x154603851c849f) (w 0xbf4177848084d3 0x2f2c0bc428785ea 0x166c429417986ee 0x13520e7c1cf0bae)) (q (w 0x115c61e42ad8012 0x2fda090c5d70242 0x169c09042b5839e 0x20bc2cb8b5d056a) (w 0xe4c2a78549004e 0xfe2090c1cf0176 0xb361a082b58a8e 0x73c2eb81210211))) (q (q (w 0xe1403441219a16 0x73e1cc84a480d3 0x35c2090c59f0241 0x4843e387b91322) (w 0x27c43241218b3e 0x10b45de42f787b2 0xbdc2b442f989b2 0xbf60a08f1485ef)) (q (w 0x4aa0b1c1630255 0x5b409541ab8356 0xc6018812a82db 0x4aa0b8c1710255) (w 0xb40954307918e 0xe60e88038805b 0x4aa01ac1d10069 0x79409541e183c2)))) (q (q (q (w 0x7be0f7812a83cb 0x6ba0f8c1f10255 0x79c09541af83a2 0x5be0b7812a83cf) (w 0x4aa0efc1df0255 0x59409540338066 0xc36267812a82cb 0x296a188c9d70255)) (q (w 0x7444f5431b83a2 0xcde4ab812a8653 0x28f219fc4710255 0x744510435583a2) (w 0xd66613812a86af 0x2ab21b0c1d11855 0x74461e436583a2 0xdde50e812a86d7))) (q (q (w 0x4aa1cccca70255 0x336409543cd9a66 0xfd655f812a87b7 0x4aa1fcccd50255) (w 0x224409543fb97b2 0x101636c812a87fb 0x4aa208c9410255 0x365c09544139b2a)) (q (w 0x107e58a812a882f 0x4aa214cd310255 0x35a4095442d92c2 0x10c62e6812a885f) (w 0x4aa21ac7270255 0x238c09544379ae6 0x10f6703812a8873 0x4aa224cdfb0255))))) (q (q (q (q (w 0x7446c8444d9be6 0x67e0cf812a889f 0x4aa228c6590255 0x7442fb44539db6) (w 0x11a60e884ee88cb 0x3b42235cef30255 0x366c095447183a2 0x1306441812a88f3)) (q (w 0x4aa267c63b0255 0x74439141938326 0x136e3e1812a89ab 0x4aa272c5270255) (w 0x1cbc09540a38146 0x5660ac812a89d3 0x4aa276cbc10255 0x247c09544ef9746))) (q (q (w 0x906120812a89e3 0x2672292ca390255 0x2554095452783a2 0x14be459812a8a57) (w 0x4aa285c50b0255 0x1e0c095453f9bd2 0x156e0e888a48aaf 0x4aa19ac3350255)) (q (w 0x12ec095455d92de 0x157e3ce812a8977 0x4aa1adc1d106b5 0x7444e145619276) (w 0x76e0ed812a8ad3 0x4aa2b5cad70255 0x74415945738e1a 0x15de462812a8567)))) (q (q (q (w 0x4aa2c1c85d0255 0x293c09545859392 0x169e52e812a8b4b 0x4aa075c0eb0255) (w 0x6c409545a98bb6 0x15960e885648363 0x4aa290c5210255 0x7c09545ab92ee)) (q (w 0x16b60e888be803f 0x4aa2d7c90d0255 0xb940954345868a 0x51e0a3812a85cb) (w 0x4aa0bac1750255 0x13c09543198632 0x6260c4812a809f 0x4aa2d9cdf10255))) (q (q (w 0x74472d45bb993a 0x5600a812a8b7b 0x4aa0e8c1d11139 0x574095407f80fe) (w 0xa26144812a82bb 0x4aa296c52d0255 0x68409540c5818a 0x170e6e0812a8343)) (q (w 0x4aa0bcc1790255 0x19c09542e985d2 0x2be057812a80cf 0x4aa0c0c1810255) (w 0xbd4156412b850a 0xab62498374850b 0x232a090c5a10241 0x4846474425884a)))))) (q (q (q (q (q (w 0x36a455b82588b93 0x1d2c0f245cd8696 0x2ca40b8802d09ca 0x15a2054c0a905fa) (w 0x11bc1f584090712 0x15a606c84108713 0x2dda26bc4d7008d 0xc3418745d1872a)) (q (w 0x9a420485d1043a 0x17340cf85210846 0xc3a0cfc46f07e6 0x113a10ec5d10566) (w 0xe7c0a9830909ee 0x8740e184e10426 0x163c2e683f3033e 0x73a0a9cb7308de))) (q (q (w 0x166400841c387ee 0x48400889a08427 0x1364157804684d3 0x1e240738e5e808f) (w 0xace22b855a81cf 0xc2609080110725 0xc22186c3f7013d 0x2d740e043938b1e)) (q (w 0x394186882f0d56 0x7241c288470dee 0x2ec27f854f004e 0xe4c07382350242) (w 0x2a1a05dc5c90612 0x20bc3508b5d0a2a 0xc240738121061a 0x3941c9881f0f72)))) (q (q (q (w 0x9c27f82370dda 0x8d409080bb0a6a 0x3e437e40bb81ce 0x8d418682b30d62) (w 0x2ec2cc830881cb 0x2ec2cb83088177 0x39e242873a8177 0x4dc1ed88d7009d)) (q (w 0x48406585ab02da 0x2cda027c4110066 0x443f940cb8176 0x11420e4c1210383) (w 0x140b6813703b6 0x76e42b8874826f 0x157211bc0bb05f5 0x95455581bd010e))) (q (q (w 0x446b386fa837b 0xcd429643098242 0xc2401982370727 0x9ac02f430983b6) (w 0x9ae0ed830908ea 0x6060c082fb1ac5 0xc26090801117ed 0x5bc1dc43db846e)) (q (w 0x604184803307b6 0x48400881db04d6 0x76e2c781818176 0xd62135c04f0261) (w 0xddc01984170ad2 0x1a0c07680c08613 0xf6e13e888c8183 0x17041b9834b038d))))) (q (q (q (q (w 0x194082858f0846 0x105e61c80cb0302 0x113e61c85b106b1 0xf4425985110ae9) (w 0x9f404583f704a2 0x1a041ac42519176 0x105c0328c3908a3 0x71c0658181020a)) (q (w 0x19420b8477089e 0x60408280cb0b1e 0xe745bf824c882f 0xa14211820f0756) (w 0x347a227c58f00ca 0x9b422784770b62 0x17040e3444f80ca 0x113c03282850846))) (q (q (w 0x60408280cb0b1e 0x71e34081c6890b 0x71c03fcd1f00fd 0x163c20b844f090a) (w 0x60408280cb00ca 0xa9a20bc237038f 0x108c19a83db04d6 0x1942c783770242)) (q (w 0x2b54128813084d7 0x48404b811b009e 0x9ac03283090066 0x194184826b086a) (w 0x60408281c7082e 0x1d3413881a0809f 0x25ac0ae842d03ca 0x24d4529410582de)))) (q (q (q (w 0x1b7c4b6806b1c4a 0x311c0488b3a8237 0x1945528c3703ea 0xa220aec16f12d6) (w 0x23620e3c3a1058a 0x2fdc02d896d0766 0x46c0ae8027038e 0x1940d0825504fa)) (q (w 0x32c0b7896b00b6 0x46e0ed8181009e 0x11d424c856f0341 0x1940b7896b0236) (w 0x46e0c0804f0196 0x194082415d846e 0x13c08d803302ba 0x67c1dc41058302))) (q (q (w 0x32c2c7816f12d6 0x46e0c08105009e 0x14fc27882550945 0x46c5fb807f041e) (w 0x604082805b00ca 0xee203fc04f0196 0x67c03f811b8066 0x32c0b7858f12d6)) (q (w 0x13e0c0804f020a 0x42402781210425 0x1664027407f8176 0x16640e04105906e) (w 0x2e20aec04f0242 0x2e4402c8a0d030a 0x164c2cc8421083e 0xcd42088ced020a))))))))) (q (q (q (q (q (q (q (q (w 0x540ae803306ee 0x2e6027812100fe 0x16aa0c0c95b06e9 0x4140ae80ff0aaa) (w 0x2e4027807f0526 0x48400888ac8173 0x5bc4b5804f05b2 0x13c2cc80b900fe)) (q (w 0x416019839281ff 0x3fe03f80b901fe 0x1bf448282a508d9 0x1bec36f86f70b26) (w 0x16c02781210022 0x166407f80b900fe 0x5bc07f811b009e 0x1b72027c0b900fe))) (q (q (w 0x2ec0278121004a 0x3ad2012c0bb05f6 0x4437d8025015e 0x4840088d570242) (w 0xf0c3da407f809e 0x2be3c987d30dca 0x1fe027859700fd 0x13c05cc597106d)) (q (w 0x30e4228818081ff 0x6061ca83ce82bb 0x2e44112816309d1 0x4dc5ab841f00b2) (w 0xddc01983350822 0xa4c184815c826f 0x165c019804f026e 0x9402780ff00fe)))) (q (q (q (w 0xeac306809c8067 0x2dac1a582890b86 0x286a03fc0250066 0x1bf41528b3f0b3a) (w 0x1b7c134807f037a 0x440b7896b00b6 0xcc02785910242 0xcc0128105004a)) (q (w 0x11d461b83a880ff 0xcc012816f00fe 0x358a03fc04f0b2e 0x20cc6ab409d826e) (w 0x83c278860d07c2 0x164437e86eb0c66 0x1bf446986070c72 0x6c412a805b0dbe))) (q (q (w 0x19c17480270526 0x2740b7896b0b22 0x13c03f81210022 0x27408d8033004a) (w 0x1fc0b781210022 0x165c012804f0066 0x2ec0844025809e 0xd52019c1210022)) (q (w 0x25c467835700ae 0x2341078356809f 0x940e482e700af 0xce41b82850066) (w 0x72401985f31169 0x22d42aa80f68067 0x214c41b81c90176 0x841a889fc80cf))))) (q (q (q (q (w 0x38c08f81230462 0x22d42c48c2d03d2 0x24c01784c5137e 0x20dc03380050012) (w 0x214c01984770392 0x3a9449087468043 0x22b4190809f0636 0xce36e86fb0a7a)) (q (w 0x164437e89d91dbd 0x1b7429e88ad06c6 0x1b8401986e50df6 0x48400880210dbe) (w 0xcc6ab80bb004a 0x4405d8021004a 0x16b446040338242 0x8401280bb059a))) (q (q (w 0x23e41ca82e680cf 0x2d945ac80b115e2 0x48423781d10b46 0x844c884b9004a) (w 0x19e03383430066 0x1fe05d82fb0065 0x28bc4f084951269 0xbd454882e701b2)) (q (w 0x844da802508d2 0xac031409d8066 0xc040988a0d0502 0x5a408b8b550156) (w 0xd3c49a8a9700b2 0xc8404f809714a6 0xcc01085910242 0x13e4759402b813a)))) (q (q (q (w 0x842c8844080c7 0x27401583a8813b 0x1d22015c06700fe 0x2a5c1c880591842) (w 0x2b6c18f83d7069e 0xc8404f809716b2 0x11d429e83a90f9e 0xcc03f80210056)) (q (w 0xe745a888b680cf 0x36461782e681b3 0x24da06cc59115fe 0x25c3408953005e) (w 0x18e164806281c7 0x19c07188ab0be1 0x84019802b00fe 0x2fac47f811481ef))) (q (q (w 0x941df82f700c6 0x15040198021090e 0x36448987eb1706 0x15043d380f70b22) (w 0x38c01385f110ce 0x484015807f00ce 0x3ba015c0330042 0x274071406383a2)) (q (w 0xbc22b848106d6 0xc8404f895307da 0x9429e8541004e 0xbe01580330042) (w 0x9416c83a900c5 0xbc3e7802b0042 0x38c110891280c7 0x372c2ce842b0b26)))))) (q (q (q (q (q (w 0x1e343b787a700c6 0x2ec090802b005e 0x860198021004a 0x2ecc2c780c10ee1) (w 0x1d5436e87530042 0x54a015c0bb0242 0xac166802f8b5a 0xae05d80250042)) (q (w 0x1dc4019c58f0041 0xac3b486470176 0x2ec09087530eaa 0x2ec0108223004a) (w 0x18e2cb80208057 0x15143c2402b8056 0x4842a2879e80cf 0x20141e1883a80ff))) (q (q (w 0x9423984690a8a 0x3062a286f2813b 0x27406cc5451029 0x19c03f80330182) (w 0x64446f803a80cf 0x11645a484d106e6 0x278405b80d302f6 0x108c107839d0302)) (q (w 0x194090834b04b2 0x6ea04ec2850042 0xa941de40d38242 0x4841c28515103e) (w 0xac453809d01a6 0x202207bc0670066 0x3dc40c88470ace 0xac033809d01a6)))) (q (q (q (w 0x19e5fb8033114e 0x19c1a5867513c5 0x2be05787b8813b 0xc840578b55105d) (w 0x840908547004e 0x229c04e803300ce 0x20bc09f84e0813b 0x2a8410e8113068e)) (q (w 0x7441428a9f07e6 0x94033809d08de 0x19e010802b00ca 0x19e03385990041) (w 0x27671585450615 0x19c012807f0066 0x16e40d684b080ff 0x4842d887070c7e))) (q (q (w 0x840158065004a 0x1fe03f806708ee 0x74c245848d0ca1 0x229c1c28e66815f) (w 0x3a74012806700fe 0x19c012807f114e 0x227c11e407f97ee 0x30dc13a815b021e)) (q (w 0x9423a8a07063e 0x4843d087930ee6 0x1af420d873a81a7 0x1a1c33d82f915b2) (w 0x14643d4851f1ca6 0x16c41ce84670ba6 0x3de0328709041e 0x34c07b8e2f0f31))))) (q (q (q (q (w 0x1dcc3d187a10f36 0x19c01580210242 0x11a069c07f004a 0xd44a94047843e) (w 0x840328547004e 0xd6015807f004a 0x50c0a0813f0a2d 0x249422d857e81ef)) (q (w 0x210415289b10c02 0x18435840ff902e 0x5ec15280b700ba 0x26a45da806b00e6) (w 0x3fc0cc812101f6 0xe7401385190a3e 0x4842dc8491041e 0x176012802100ca))) (q (q (w 0x6645da86471d3d 0x84032800f00c3 0x3154019805d004a 0x19c03f80d3006a) (w 0xf0440b400f8056 0x3c248802700c2 0xac62a803300ba 0x34c03f802500ce)) (q (w 0x14e401e400f806a 0xd4007864304da 0x3e010802b00ca 0x1b8437a86471bc9) (w 0x84090800f0dbe 0x842cc802500ce 0x16f2007c0210b2e 0x13c5c1836507b2)))) (q (q (q (w 0x1e7c402883b012e 0x163c2a2875d102a 0x4842348bb300ca 0x11cc0078021004a) (w 0x2743cf402b914e 0x48401580330a8a 0xe6c104402b804a 0xf611b800e806b)) (q (w 0x1942c780570845 0x3c0128991007a 0x2bba01ec0210056 0x1d543a987690c8e) (w 0x8401280bb0242 0x194383404f807a 0x4842dc804f0042 0xcc0108065004a))) (q (q (w 0x19402b803d009e 0x84012802b009e 0x2ec166402b801e 0xac0108025005e) (w 0x9544c38c8e805f 0xedc49a8a9702b6 0xc8404b81ed14a6 0x940908547004e)) (q (w 0xbc032800f0056 0x874211403d8042 0x163c01e846f07e6 0x944c8802f00ca) (w 0x294a017c02b0042 0x16e4383403d812e 0x9401780330242 0x13e01080cb00ca))))))) (q (q (q (q (q (q (w 0x15e0278069001d 0xf423a8d0f152d 0x14144a5405d81c6 0x205c40f8547054a) (w 0x9c02b877f0f36 0x32c027803300ba 0x94090802b005e 0x1664031800f0042)) (q (w 0x86685800f8042 0x10400786c10ef1 0x3c0908779153a 0xae016812a804b) (w 0x14b4278802d027d 0x17e43488cfe805f 0xba019c097072e 0x3c6554041812e))) (q (q (w 0x32d2027c1210022 0x16ea02bc00f0242 0x48c3f882e70126 0x16640078d8680c3) (w 0x85c07740638042 0x1532033c0630042 0x2a404b82a30d6a 0x14f41d4878d0daa)) (q (w 0x13c030806300b6 0x25c76740618042 0x8dc0308319005e 0xbe0278063001e) (w 0x1dac09280411151 0x8405d804f005e 0x2fc46f402f80c6 0xe24151875f1c3e)))) (q (q (q (w 0x17c46086b901da 0x4843aa87530792 0xe0411f40418176 0x19c0204061801e) (w 0x18c017804f00c2 0xe0401240678042 0x94c289849a804b 0x6400b86911a82)) (q (w 0x3bfc2388cf11e4e 0xcc04b80250246 0x19c76780630042 0x3c020805700c2) (w 0x13c01780630042 0x38240d389a8804b 0x3a84454803301de 0x943b587a30f12))) (q (q (w 0x2ec090802f009e 0x842cc80630042 0x842cc8063050e 0x3c3738d370043) (w 0x842cb81210022 0x962cb80208023 0xbe090800f1985 0x2a12020c379032d)) (q (w 0x1c72027c00f0176 0x3c150405785b6 0x94010859d1dd2 0x1e6c1ee87a8804b) (w 0xdfc79640618f4e 0xac1734063801e 0x21d2015c011004a 0x18e010859d00c6))))) (q (q (q (q (w 0x3c033cb091cc9 0x18c012803300d3 0x19a019c011009e 0x9400783190056) (w 0xae027801100c6 0xe8a033c0970811 0x1de43f387e9054a 0x205a039c37f001e)) (q (w 0x1cc3bf881f0c8e 0xac017806900ce 0x8403180250b22 0x16740198011009e) (w 0x4601085970042 0x443dc800f1a4d 0xa0c007c0210b3a 0x143401881408023))) (q (q (w 0x6ac1a58179141e 0x14342398245001e 0x8600783690696 0x264c29b40259a16) (w 0x23ac2df843f0db6 0xae00780d50586 0x3a017c207001d 0xaec0074033857a)) (q (w 0x18e0d4800e809f 0x3a033c1ab001d 0x37400740698e6e 0x1fe06a800e80e7) (w 0x3a04ec0db001d 0x33400740a9851e 0x2fe06b800e8177 0x3a065c0d1001d)))) (q (q (q (w 0xa6400740cd852a 0x34e14b800e81a3 0x3a06ac2c3001d 0x83400740d78536) (w 0x3760d2800e81b7 0x3a071c211001d 0xa3400740ff8416 0x42615f800e820b)) (q (w 0x3a08ac291001d 0x2344007411b9256 0x486526800e823f 0x3a091c329001d) (w 0xcfc0074125941e 0x4c634a800e8257 0x3a09bcbe3001d 0x2aa400741439896))) (q (q (w 0x5762ee800e82a7 0x3a0bcc399001d 0x2b14007417b87f6 0x6161fe800e8303) (w 0x3a0cbc463001d 0x266c0074199976e 0x686667800e833f 0x3a0d2cad1001d)) (q (w 0x4b400741a78b16 0x6a66d7800e825b 0x3a0d5ca61001d 0x2bcc00741ad95d6) (w 0x6f6218800e8377 0x3a0e0cb13001d 0x2abc00741c7962e 0x74658e800e8393)))))) (q (q (q (q (q (w 0x3a0edc43d001d 0x2cac00741e9964a 0x81e224800e83db 0x3a104cb2d001d) (w 0x1134007420b965e 0x83e20e800e841b 0x3a108c465001d 0x2d8400742139dce)) (q (w 0x8763a8800e842f 0x3a110c479001d 0x25e40074237934a 0x94674b800e847b) (w 0x3a12cc47d001d 0x110c00742698cc6 0x9b6260800e84d7 0x3a13ac5e9001d))) (q (q (w 0x13540074281899e 0xa166c6800e8507 0x3a143ca27001d 0x2ce4007428985c6) (w 0xa3e276800e851b 0x3a148c4ef001d 0x212400742938c3a 0x906120800e852b)) (q (w 0x3a14bc525001d 0x149c00742999696 0xa8622f800e8537 0x3a024c0110091) (w 0xb040074245848a 0xa96672800e8547 0x3a153c581001d 0x91c00742bb8a16)))) (q (q (q (w 0xaf62ab800e848f 0x3a15fc3b1001d 0x2c4400742c18952 0xb16286800e8587) (w 0x3a164c533001d 0x212c00742cd8a12 0xb8e520800e85b7 0x3a174c35b001d)) (q (w 0x158400742f5957a 0x806100800e85ef 0x3a155c2ab001d 0x15cc00742f992ba) (w 0xc26461800e8603 0x3a185c577001d 0x22c4007412f825e 0xcd62c2800e8653))) (q (q (w 0x3a19fc5a5001d 0x169c00740238046 0xd1e5d2800e8687 0x3a075c0eb001d) (w 0x16a400743518bc6 0xd5e64d800e86ab 0x3a1adcae3001d 0x440d143638aca)) (q (w 0x68e19c800e8023 0x3a00fc01f001d 0x200c0074339875e 0xdae2d7800e86cb) (w 0x3a1b9c4c7001d 0x3b6400742e585ca 0xbae175800e86ef 0x3a0bac175001d))))) (q (q (q (q (w 0x59c007437f895a 0x6360c6800e82cf 0x3a1c4c933001d 0xe3400742ed85da) (w 0x37e06f800e871b 0x3a00dc01b001d 0xc440ac400f87c6 0x1a20cbc1970623)) (q (w 0x268a1c8c44700f6 0xe4e03484bb0062 0x9423b83910d05 0x265c1b843919766) (w 0xdc61cb841914ae 0x2ecc00d84d3074d 0x9121c8c6830722 0x21d4120883706fa))) (q (q (w 0x58c12343958722 0xe1406c427b84f6 0x374175813d0b62 0xe54012824108ee) (w 0x1cc16f40258722 0xddc2c780cd01ae 0x9ec14985d700ca 0xe441ca80251a16)) (q (w 0xb7e15184e6804b 0xf3465880a71755 0x92053c1ef03e2 0xb920f7c8530b2e) (w 0xa4414382bd08e6 0x5b412441f180ce 0xb2c0d0814b066a 0x7ac0d380cd05be)))) (q (q (q (w 0xa4c0f88073041a 0x5b62eb806708d6 0x68614282bf0425 0x164406d81c915b9) (w 0x5b423b88370b2e 0x69e0f780250b2e 0x9202bc0570cbd 0x164410b40b98172)) (q (w 0x69c03980570172 0x7bc2cb816d08ee 0xc40cb4025804a 0x4c41a380d7027e) (w 0xb8c03d813c8063 0x33409b839280f7 0x36ac19a826a8173 0x9fc03b8262826f))) (q (q (w 0x4dc05b88590d06 0x94033803106d6 0x5b64298bb310e2 0xc3a03dc07b0d05) (w 0xc441ea8ad506da 0x4242b1805509e6 0x13843dd80f501e6 0x2a407085170a3a)) (q (w 0x54c01880b916da 0x5b423b807b0063 0x21c442980251766 0x1565d783a71a16) (w 0x8b446a8d5b0689 0x36ac02c824d0382 0x5ec15185a316ae 0x6b40b3836915fa)))))))) (q (q (q (q (q (q (q (w 0x91406d828705ee 0x175c0128067106e 0x42c02b407b80aa 0x36c0978369080a) (w 0x1ec23b8837048a 0x90203dc055004a 0x15403d8597070a 0x183c138824681e7)) (q (w 0x3d613d80dd03be 0x4f206cc0f301b1 0x6fa0b6c0dd05d6 0x137405b829d0fde) (w 0xa440d6816701be 0x69e06d80670b1e 0x388408584050291 0x69c23b8153025e))) (q (q (w 0x9407987ff0f36 0xda406d827b0bae 0x15403d80d9048a 0x15600f88b4804b) (w 0xb41bb407b804a 0x1a0a016c2ed0522 0x278a06cc025003e 0x37fc1c440f3803e)) (q (w 0xddc1ab410b81ea 0x4ba085c2bb0216 0xb400f84770eba 0x364012807b0216) (w 0x69e11e8412805b 0xfd20dfc01f0eb9 0x6fc0d6873f038a 0x2fc0d3816d04e2)))) (q (q (q (w 0x42c13d801f005a 0x96012807b01b2 0x145a016c347032d 0x1674180407b9616) (w 0x42e2c9802481b3 0xf2435c89a70ee1 0x41403d416d8eaa 0xfd409b86a880f7)) (q (w 0x115209bc17b00ce 0x65e035807507de 0x69e012859910a5 0xa240b183f90491) (w 0x33406a80331b56 0x3340e680d900ce 0x11cc14b83770442 0x541b48021048a))) (q (q (w 0x8603381a7004a 0x9400a83770521 0xdc1ac4033834e 0x9400a807301b3) (w 0x560198021034e 0x1ac3f9882b0655 0x4dc0e28207018a 0x6b42cc829d116a)) (q (w 0x175c00a817b08e6 0x8403381a7004a 0x1ea00ac033016e 0x20dc06d82990f76) (w 0x42c00a8477034e 0x8441b82868043 0x860128599034e 0x20dc10b8b6d0439))))) (q (q (q (q (w 0x5423b81a70216 0x15401285990042 0x123a00ac0250b32 0x27c623839b14da) (w 0x80416e84371182 0x8c06982910b2a 0x14641cd88c08043 0x34c01085a30b0e)) (q (w 0xf9c18a4021802a 0x164c460809f0736 0xc7409e802101a6 0x8606e801500be) (w 0x146c3e440259a16 0x19b425f40338b42 0x46426c8de10676 0x39ac70d8f25122a))) (q (q (w 0x942c988c1128a 0xcc069829d0522 0x860c8802100be 0x96084804f0ec9) (w 0x10a2010c02101ad 0x230424183270306 0x41402f80690502 0x4ea019c021002a)) (q (w 0x4c40e281e102e2 0x54019805f01a2 0x59425d8a0480ab 0xbc02a85290262) (w 0xcc00a805f0042 0x30042a183c880f7 0x14a42d9807b0b46 0x344010802f00aa)))) (q (q (q (w 0xcc02f802d01d6 0xb740de4021802a 0x18d41ee40338b66 0x216c3d486bd0f36) (w 0x79202acb050c32 0x1a6428c407b855a 0x1644460839b013e 0xc7409e81a300d2)) (q (w 0x316010801500be 0x42e0a38019066d 0x19c06281191181 0xd9c187413180be) (w 0x139425584fd0052 0x14641cd838f027a 0x37400a804f0466 0x51c08580368053))) (q (q (w 0x5402180290c1e 0x17c06980dd0042 0x4c4460806706a6 0x42c1404029818a) (w 0xa400a810500d2 0x1a2014c02100be 0x35c2af81e102e2 0x8402f8029068e)) (q (w 0x253c2194021802a 0x10e35b88c08053 0x54010831d027a 0x130c1c682d0809f) (w 0x216c2ff863500c2 0xac4443406194e6 0x1d7c3aa89230ec2 0xac427140c58ee2)))))) (q (q (q (q (q (w 0x171c3d3884d101a 0x34fa030ca7300c2 0x2b7c5cb84e5085e 0x13c0c5801a820b) (w 0x42e460805f0b26 0x5403981050279 0x3c9426c8650820b 0x139423384a11c36)) (q (w 0x4c6033819103fa 0x3c9448a80ad1bc1 0x137423389271c36 0x4c409e826916da) (w 0x8408a801b020a 0x17c027801500ce 0x4aa027c8c10216 0x160c5cb84e50a02))) (q (q (w 0x84039813d1182 0x2b600a805f009e 0x386c6f08077128d 0x13942808429124e) (w 0x8408a80b704d2 0x17c02785910b3a 0xffa03bc0ad002a 0xf441da88d5178a)) (q (w 0x16402581811406 0x45403b80e11b56 0x16442ce859f0042 0x2304056805f009e) (w 0x1cc0a082c48097 0x354146404f8696 0x1de065814b0846 0x2b600a852f0845)))) (q (q (q (w 0x35603982fd0029 0x41600a80cb05f9 0x64085c501060d 0x524053412b83ce) (w 0x2dc039820d0296 0x1ae2053c0150a5e 0x171c3b8875f0052 0x332014c10f0a9e)) (q (w 0xaac15080330a52 0x1462019c0150b66 0xbf405c80590b0e 0x17c025852f00d2) (w 0xfd2098c021002a 0x5402580210086 0x2e40e28a588087 0x4c42d1804311ae))) (q (q (w 0xcc010852f020a 0x10e00a805f0096 0xac42124131940a 0x3c9448a8de1128a) (w 0x13740988e6b1c36 0x8405b810501aa 0x541b9804b0066 0x2302021c05f0086)) (q (w 0x6424e874b1e4e 0x140b883f503ce 0x10e00a804b0086 0xb4c030851f0189) (w 0x9c26e86d70a32 0x1adc0658059053a 0x29c03484210172 0xcc05b852f06aa))))) (q (q (q (q (w 0x5402185910b3a 0x186010804b00be 0x147c01380550189 0x125428c83d7124e) (w 0x14402c84dd053a 0x5e40758b6d01c6 0x7840f183f504da 0x16442ce8033041a)) (q (w 0x12c02f80150086 0x16406c40338042 0x56401781210a32 0x14ac01981eb006e) (w 0x12c02f80150086 0xfd2010c0610042 0x5400281710256 0x8602580430042))) (q (q (w 0x114c4b382c703b1 0x14f4075402f82de 0x5bc0178475030a 0x2cf2019c0150042) (w 0xbd40d9830503ba 0x183c0c482db0592 0x6ec08f8299033e 0x28c06e824506d2)) (q (w 0x22b201bc16f01b6 0x37c26e82b1059e 0x13d41cf858d00fe 0x12dc2058303060a) (w 0xb6c24e8225045e 0x6cc16482cd0312 0xdc05b856b022a 0xd0c03582550146)))) (q (q (q (w 0x11bc06d811f0376 0x5bc02d802f0066 0x52a017c0150042 0xbe400e82270352) (w 0x29a424c81770c1e 0x5bc03380dd08ea 0x7600a8021005e 0x7ac29f82070fd9)) (q (w 0x5bc00e81e1057a 0x7600a8021005e 0x6cc166810b0851 0x6941a180370ad6) (w 0x7406d81b1023e 0x840b7802f0b22 0x77c03d401d802a 0x11d400a8497093e))) (q (q (w 0xc844f1402180ce 0x31ea010c0150042 0x742cc80210a92 0x183c2cd88d68043) (w 0x7401080dd0326 0x8600a806708ea 0xbe1a784cd0135 0x8546038a5313c5)) (q (w 0xd72019c0150522 0x11d400a809f0642 0x841a3803313c6 0xde2a48b948067) (w 0xa45fb40338066 0x166405686b7004e 0x742c78077009e 0xcc05b8021002a))))))) (q (q (q (w 0x5242cd82ca8053 0x163c03f8073051a 0x278c35b802e8087 0xa423a8043005f) (w 0xcc0108015003a 0x12e039814a8087 0x12c0148475005d 0xdc01980150086)) (q (w 0x235c0e2828c8053 0x64257859b03f2 0xa40b881e703c2 0x8600a801d0042) (w 0xa667d8049190d 0xc5c190802701ce 0x74257859b0b1e 0x72017c0150042))) (q (q (w 0xbc10c40338432 0x163c09e81a30596 0x37430780210b36 0xc94685402f803a) (w 0x37430784af005e 0xbe00a801d0b32 0xde013854f18f5 0x84017806901ad)) (w 0x12bc0e28db88087 0x5c400c8c4f03c2 0xbc068802d0086 0x16c015003a))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,36271648864107700827897895),(1,454634856302950227096738079994153219055634),(3,98967590600839),(5,98967590600851),(7,103366442541170),(8,1342132619454013450),(9,1860211499386290207),(10,15436628014),(13,131955824672880),(14,136352462258222),(15,14429708334),(16,8855310953774456922158),(17,136354609651826),(18,103915124482205),(19,1753174),(20,76170370380013660959653975),(21,9335169514414970069149),(22,72542707333332448620789806),(24,2810232856133898287552632553442830913085784110),(25,1080977173286993966),(26,1121514516863148146),(27,1080987070234214582),(28,113259295326255),(29,8670956108524597166144),(30,8523364151436311453855),(32,123323420671525002857275417),(35,61147023404446352143336132103339712546),(36,864777998263083095),(38,15975330763532491046943),(41,264949393471234821048244518918),(43,9150621011631817244806),(45,127005874454574),(46,616564870247930982491917377683),(47,16644489331),(49,15772000427),(50,136903090692231),(52,106664641478770),(57,14698111123),(58,963870386419859479),(62,136354475917427),(63,14698127515),(66,1753143),(68,72544146400065821831536775),(78,14698143899),(79,127008090284239),(80,131956832207030),(84,12685041819),(87,91278068831512751589679146),(88,1139545409791606890),(89,554662426678488026638034608278),(90,1117013116325929074),(93,10671595675),(94,129207784546474),(95,10671579283),(96,126454441336862),(97,14942272545964605792262),(100,1950113618595274783),(102,12617924778),(103,15054128499942016950360),(104,12617859226),(105,12617924762),(107,11946770586),(109,12282388594),(110,11611234350),(111,138550747037810),(114,41875732759209444812566014132010541103),(116,968374537145335943),(118,986406528108871734),(119,1058472921126355058),(120,136354475810912),(121,10671251502),(122,1121496924005982254),(123,134150217580658),(124,35737819144217),(125,25841342078998),(126,1121514516997644435),(127,12282388627),(128,69823768103984533924757618),(129,8855473083357954695207),(132,12684992669),(134,8080642284867095150706),(137,1058470170803470504),(140,8634062633025789968498),(141,123705729687699),(143,100616455241842),(145,8486331036854419079215),(146,120410080436338),(148,1117013116325871670),(150,824252201572737178),(151,1017933376915955826),(154,1044962121572868231),(156,136904231534646),(158,106664104706182),(159,106664641577094),(160,15234908294),(161,9298240006267967193242),(162,4612231007314788229180),(164,106664238923910),(165,106664775794822),(168,8043748803868984664179),(169,136904365744242),(170,9187523502030688821363),(171,1117024664017289331),(174,100616455241875),(176,15976168497935576064031),(179,100616723734642),(182,11807051237988154916918),(183,127005875298350),(186,8375578500523533156398),(195,11476811910),(196,833264898251276334),(198,71031550067823011547111570),(199,571996912770751109220832911391),(203,616562149721966346079426199575),(204,139102919147677),(205,479138343840596640478417246265181223534617),(206,1010265462141132823407605940249),(207,12416622746),(208,7932924204996392861843),(213,134155586691186),(214,103366375325810),(215,128654404575279),(218,1139539912234213546),(220,1013428677844263113),(221,101167352037490),(224,134154512949362),(225,1121516718168154259),(227,136903292002418),(229,76473229078270016700874946),(231,986407080079597715),(232,1058449278807416946),(237,103365704048686),(240,96768433111086),(244,139103388999794),(245,132503030833198),(246,1135031363327942770),(249,1040430481513177223),(250,8523364149786171293830),(251,4766938251352913992966193431134343),(253,1581171),(255,8523359645634909061254),(257,117660630065216),(258,100062001020956),(260,1058466321237434482),(261,124259511984242),(263,120960977100914),(264,1035946124077326383),(265,118209849516179),(267,9298276030114297864306),(268,16712073422),(269,819742553758810166),(270,9298276006472314830962),(273,136901412257846),(276,4543799551110257259754182165364767),(277,263420325755663203587176585871987283332944964496982050),(280,1117015867454496920),(283,873801694085070982),(284,31339772764191),(285,35737819275295),(287,136353267212366),(289,13023851711738962788383),(290,12281856078),(291,12349530278),(293,1040449723704696946),(295,614089292400855663495697940594),(296,1116980129165262968),(299,1117015860944183375),(300,1040449723704598642),(303,1116998272919207993),(305,126458468417626),(307,1044962120432017454),(308,873801692340076658),(309,124805107114118),(313,131955757572208),(314,7158183477945102811250),(315,126454440845342),(317,136901479964718),(319,138553901629564),(320,846769099258085422),(321,128654807089199),(323,100616723710066),(325,968391028141899890),(327,129205233991726),(328,129204562903086),(330,9187352346551271866482),(333,1053962723153567791),(335,8671010166568365080690),(338,139103993348269),(339,136901479964807),(340,1139533864853045312),(345,69823399115041719041540143),(346,127008090218611),(347,8634058098081557733406),(348,8301854571868054609943),(352,100615649935474),(353,819748601005752435),(356,100614911615090),(358,109413688991858),(364,8671010169866900070594),(368,856725236946700783730016108570),(369,124259243548786),(371,9150458859503632924806),(372,8486331036853211119663),(377,1040455773166428295),(381,12215115830),(382,9150666051477119844486),(383,1008924524299870304),(388,136904835522726),(389,100615985356846),(390,1121523315238363289),(391,116561924391106),(396,8523220008206661992494),(397,932353985725317167),(398,127007485648942),(399,69823804997472681343860919),(404,14362992823),(405,136354878455872),(406,981904029939548275),(407,9298276029017134923869),(408,136904231616576),(409,41210936224587150240700897138117329011),(412,123705729720470),(414,1098996516981465202),(415,1040432129304059950),(416,119309226369078),(419,12148097178),(422,119860593524939),(423,69823509831548701609443443),(424,1139539910623338610),(427,120408470012063),(429,101167351783538),(431,37782510941183409656160281),(432,8523413684433464639535),(433,7969961814377792397359),(434,136901480063111),(440,623996741539562493403622457458),(441,1080993118688264238),(443,106664910282886),(447,136901479989383),(453,15052993577442018426905),(455,118211795902578),(459,120410953375858),(461,118211661160562),(462,120410684416114),(466,4206308057702352912402),(467,126458871070816),(468,16644751475),(470,103913982795807),(475,8043748798918967836787),(477,126456052301854),(482,83016282325023),(483,977399330331181209),(484,123707273224246),(485,136351656960030),(489,8486470661086244921458),(495,14362787999),(500,1121515618656944322),(501,1058472920454586482),(515,132501755330590),(516,1058472920454709362),(518,16644300855),(522,990912328974418034),(528,9298276012519628783730),(529,9298240006265819512966),(533,9150666051479200718963),(540,1044962122311065646),(546,8855256894083166642233),(547,1017933926738837618),(549,14020088509750529499165),(554,986407080079573106),(560,562985689629827094),(567,129208120270962),(569,15436898419),(570,15705333875),(571,15705358563),(573,4612208495362153349176),(575,1013429227600052418),(594,972895731106128019),(595,197920146923559),(599,1121523314097201198),(602,1117020816129196200),(605,62569069307995462026018862),(610,932332544376094855),(612,136352327458880),(613,74961887327292797154803776),(619,7464513553994379998260925821190178),(621,8523368657782637125678),(622,1277980),(623,1121523315238166663),(626,1044962121572474926),(643,131956429471830),(647,15034073283),(652,134154512908402),(660,98968060395688),(663,1040445324785672238),(664,1139528917520367730),(669,136355549462625),(680,101716033282095),(684,126457663111246),(685,8523413693780991590447),(700,74962256293718160435232903),(702,132504037032000),(726,71032915266509249379713071),(730,128658296979562),(731,70730241089731879131857010),(738,136355549855856),(743,3547423),(747,1581239),(755,3481903),(773,1080977173152276544),(774,100615582834718),(775,98967590625448),(793,86871217586206),(796,3514721),(799,126453636186214),(813,4612167953620597465117),(815,136349240836216),(821,1139533863912595520),(823,9298240005718076661856),(830,65289927304997659861041304),(833,15436791990),(846,932345738851205255),(854,13825998912),(859,1040449725315375251),(867,1121496924475957398),(870,9298240006267967348906),(873,9187564043223227007144),(875,1135030266030686301),(912,1062978720179241074),(926,1116992773347090489),(929,824246703410585742),(942,15436791923),(946,98967590600871),(989,124259109585010),(1007,1040450275608043655),(1010,8302021239695461113970),(1013,136354073329754),(1016,1013410532143898771),(1017,136354878177310),(1020,1040455772226789511),(1029,9187464955233519591538),(1037,37782289539703984942719001),(1047,9187518998432672481474),(1049,1585335794821455960),(1050,128657223237738),(1051,16644882547),(1065,16644882614),(1066,3383599),(1069,3383583),(1073,977349845126225949),(1084,1017933926604423282),(1085,19260776504),(1088,8671010155020405497970),(1093,1013410532143874201),(1097,136354475212913),(1105,15101247670),(1110,136353804435486),(1111,64684246675877799494352927),(1114,16644882646),(1117,1121514516997619865),(1118,1121523315909517519),(1120,16644751542),(1126,1053962173465329862),(1127,968374535870169230),(1130,1135043461982617785),(1131,131954281717937),(1133,10552465451750861160479),(1134,123617277192009961460531234),(1139,21542199318),(1140,35738154688534),(1143,117657543163990),(1145,136350045986846),(1149,3383643),(1156,129207314800782),(1162,136353267761230),(1163,117660630564928),(1164,117659959279646),(1165,103915324973103),(1170,3416445),(1171,136351656951838),(1179,968374535266123910),(1186,136352328237120),(1187,136354475720800),(1190,35738154819622),(1192,1058472920119394418),(1196,35737886253082),(1203,9150666051479267647654),(1206,35737886253078),(1208,25841073643542),(1214,3481969),(1216,8043600154838469697559),(1219,35737886384166),(1226,35738154688538),(1228,127008760848519),(1235,175930249584669),(1243,131955221332032),(1254,131956429406286),(1260,9298140884736309698590),(1261,3416427),(1265,1753203),(1268,131954280882240),(1270,1013429223841546390),(1272,1058469622188712090),(1280,111230473644551597720403998),(1283,117660630016064),(1286,1116998273120706712),(1289,123708884123712),(1291,986402131606552718),(1292,11807051246234491912304),(1293,9298167939323516395550),(1295,1121496924475826326),(1309,1121520016703504534),(1311,1441220604597829661),(1317,32342381650910976496230442),(1320,123153624793184),(1321,1040449725517127830),(1324,1013413832088191132),(1333,1117005969500282977),(1335,100616656593031),(1336,175926222970905),(1337,1288077325875011610),(1338,113261912268854),(1345,1589907020790022200),(1348,13893189767),(1349,118761685926023),(1352,124806851977367),(1354,1058466873409683661),(1355,116010826260627),(1356,136352327688256),(1365,9150296712868308394014),(1368,7969961829221736341534),(1379,136351656935452),(1386,1053962174002225353),(1390,9298276030114096889970),(1391,986407080079450226),(1394,972895730301067417),(1395,1139534962686836850),(1403,176478126571608),(1406,981871590655615111),(1408,127008761258150),(1413,1135043461982617789),(1414,1585335794821431325),(1425,873799495061749894),(1434,1040450275608289415),(1435,131956429209654),(1446,968374537346556018),(1451,74962293205203111694614642),(1452,9150666051479267893455),(1454,1040451924875927757),(1459,85222285762590),(1461,1058472920723677391),(1466,13577844094020107509868),(1478,1080977172481187894),(1479,13825916982),(1483,986406525491798130),(1495,16175120566),(1497,15436529779),(1508,9298240005716868702286),(1529,139098825031710),(1531,131956429013022),(1536,9298023808193931870364),(1537,9298023808193931911324),(1543,129204831371294),(1563,1040455773166624934),(1567,1058470171944542378),(1572,76171182131347190535766170),(1583,8486511180284925698087),(1585,35737886384170),(1590,927847083938684992),(1591,1008919579114479680),(1595,69521499588903459315114023),(1597,1080987069697146934),(1602,1085496717980573866),(1604,1008893185533534238),(1605,1080987069696950302),(1606,1080987069697228864),(1607,131956429291584),(1609,927828392241012766),(1621,131955221053470),(1636,1080950778497720350),(1655,131951194325071),(1661,138552827887740),(1667,968374535870103686),(1669,16107962574),(1686,65289927304997658451706002),(1706,131951999180830),(1713,1058472916629209118),(1725,103916131229846),(1748,129207314800775),(1752,968375087236792473),(1756,124806650757288),(1776,136354073067610),(1783,968375087236694151),(1786,1040418382992457758),(1791,873798944500736151),(1799,8486430115490425069607),(1805,138555109589116),(1812,69520318997307479908802582),(1813,128658296430698),(1814,9150620988537844391975),(1845,136355549462640),(1846,126456052252696),(1849,8523368657783107010706),(1852,9298275991627162722397),(1857,8296446400106602086429351135739938),(1860,911200040096166714914433204321),(1869,927821796580663393),(1872,136355548913776),(1875,131956831314032),(1884,117658348314654),(1887,940906974040123966614305194044),(1904,15237573604870793191453),(1932,76171182131343341439697042),(1938,136355146809450),(1939,118761685377159),(1944,126456723587136)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577747 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xbe013854f166d 0x7425785990642 0x3743078033002a 0x1fc13580308087) (w 0x163c03480cd0596 0x54297801d0b36 0x12e08482688063 0x245a027c6b703e9)) (q (w 0x171c4928cfb0896 0x1b5c5fb851f021e 0x52402c80730a32 0x166c2cc858f0152) (w 0x8402584dd016e 0x12e00a801d009e 0xc402581db0291 0x5401083730a5e))) (q (q (w 0xb60198043005a 0xe74014c029004d 0x166c2c78141006a 0x740168153038e) (w 0x206c34d40318042 0x8a41be87d70fd2 0x1bac52586e68067 0x1b5c63d80331bea)) (q (w 0x6c27280890232 0x1374140829d06e6 0x644018831d006e 0x16642c7834702ea) (w 0x119c00a814f0b36 0xb40e3838702a6 0x136a018c021003a 0xa4272856d11ae)))) (q (q (q (w 0xc414a858f00fe 0x5400e859b005a 0xe5c01b40338042 0xa5418e803301c2) (w 0x71c2cc803100b2 0x54010801d005a 0x300a010c01d0b2e 0x175c148828f025a)) (q (w 0x94c25d8218805b 0x28044b6806b067e 0x128416b860512fa 0xa1c01684750872) (w 0x95413d805b0b1e 0x9c40c480f503c2 0x540b7801d048e 0xc24133402d8042))) (q (q (w 0x2d9c19f86330032 0x16c01680b712b2 0x91c138818904aa 0x54010816f003a) (w 0xb40f586d2805b 0x9c40c480f503c2 0x840b7827b048e 0x3cc00ec015003a)) (q (w 0x7400f83de8043 0xda418581fe805b 0x5bc01082450632 0x5400e801f005a) (w 0x7616c8bf6802b 0x2ecc15a8549171d 0x4d200fc5490682 0x5cc04c8b350666))))) (q (q (q (q (w 0x662010c0ff06ee 0x163c0ab402b8056 0x125402c8142805b 0x2c1ea83d100c6) (w 0x84c07e86c70ae2 0x108c1bb809102ba 0xb42d1800b89be 0xc64f1801f0bae)) (q (w 0xce211817301d1 0x67c0b480630ec9 0xd6126825301ae 0x1664021c5d71531) (w 0x84a025c01f0062 0x13e048815d0aa2 0x16642c980210065 0xc400a804b009e))) (q (q (w 0xc42cc83a9003e 0xc62eb8c8c8043 0xfa41a6840f1515 0x44c0318143017a) (w 0x108c153836506fe 0x8410884730b1e 0x8441b801f002a 0x582010c0210eba)) (q (w 0x14f412b40338b9e 0x11c4c3404b847e 0x237423d4047929a 0x91c291864f04aa) (w 0x56c00084a702fe 0x19a427d837b008e 0x19bc40b881f0192 0xc41be871b1022)))) (q (q (q (w 0xc62438553046a 0x429184270af5 0x1a1474480470706 0x2f24028c0c90cd2) (w 0x1f8411a87db0fb2 0x1c3c3f485d70f2a 0xc400a8553090e 0xb40108015003e)) (q (w 0x205426c80508063 0x151438f88211076 0xc464682351c56 0x5400f85d70aa6) (w 0xc6025802d0042 0x9f40aa8493048d 0xe2c1ec86ab07aa 0x14640c8827019e))) (q (q (w 0xe2c028808b0d55 0x20641bc8827019e 0x22c24983d480a3 0x91c35583f702aa) (w 0xb5c46e825504ca 0x14400985ff05aa 0x209c00a80c90c7a 0x1e8c42387e30e4a)) (q (w 0x9cc7508ea70bae 0xb600f802d0062 0x432785231d05 0x13ec1bd84a702fe) (w 0xb2000c4d9008e 0x7c02180318b32 0x164c000884c8087 0x1a1441f872d105a)))))) (q (q (q (q (q (w 0x8d4019853d0cd2 0x7c2438043047e 0xc40168021002a 0x3a82000c031106e) (w 0x32ac01680010b32 0x8aa010c5970003 0x75c10f82af02fa 0x17fc31a82d705aa)) (q (w 0x8d42e5885b0bce 0x20b439685d71532 0xb62c8853d109a 0x39e419781f70cbd) (w 0xf647394031903a 0xc4019863d08ba 0x1ac05b803501fe 0x540168111021e))) (q (q (w 0x20742eb8a990752 0x197a016c5910a7a 0xb423a82f3009e 0x175c29e83a91532) (w 0x5400f80010042 0x8fa000c0010b3a 0x8441b80010042 0xfc18980028003)) (q (w 0x401088f28007 0x165c2c7800a8003 0x844211400b803e 0x165c2a380270016) (w 0x403280150b1e 0x22f4198400b803e 0x15142eb8a070f3e 0x56c1e2834e8043)))) (q (q (q (w 0x5418f8c37009e 0x13640ad8b74805b 0x1ff43fa8713008e 0x540198669005a) (w 0x842a285470aa6 0x1fda018c58f08ea 0x842a38031005a 0x7c000800b08ea)) (q (w 0x84431f400b8b2e 0x7c2a2801500ca 0x2e005875d0002 0x14f4750842b1125) (w 0xa0a010c00b0002 0x8441b402d86ee 0x20cc42640218016 0xf64121881d101a))) (q (q (w 0x1cb4416809f16d6 0x5429e83a91532 0xc62ce85910bae 0xea4190831b186d) (w 0x7c00a803108ea 0x7e00080210016 0x20da010c5d70995 0x2005c00b003e)) (q (w 0x2c75c800b003a 0x7e2cb88f2803b 0x2c060800b003a 0x2d641f78bf6803b) (w 0x7423a800b013e 0x60058eb90002 0x304000800b003d 0x9f412340018016))))) (q (q (q (q (w 0x7609e82c28017 0x34a00fc327076d 0x472018c3571236 0x5401c801d011e) (w 0xd0404f40338002 0x342c2a38549004e 0xd402e403f9766 0x25c68383770422)) (q (w 0x141a021c065002a 0x342c00080430a8e 0x151c4774043807e 0x19402180bf1a0e) (w 0xfe0008d0b007e 0x10e12885430435 0x2a62023c03f00bd 0xddc018404f807e))) (q (q (w 0x3a8401f804a8063 0xc400a404b807e 0xcb407f80348063 0x2d6404f809708ea) (w 0xc441b83a9007a 0xfc000804f0096 0x13146854031808e 0x11c00080310126)) (q (w 0x342c0a883288063 0xc404e80bf05ce 0xc601f8001008e 0x1f201ac05f0b2e) (w 0x34201ec0310b2e 0x6841d4403f835e 0xb9c1bb80d700c6 0xb401880010b2e)))) (q (q (q (w 0xd434e8035002a 0x7a016c001007a 0xea404a80bf013a 0x165c173801f906e) (w 0x401680bf0062 0x2eca016c1fb006a 0xe446740318ab6 0x278c00080150066)) (q (w 0xddc09e80d68067 0xb416c8bb2806b 0x296201cc03313c6 0x1fc404680631af6) (w 0xddc11b803501ae 0xd601680010072 0x5201cc5990059 0xcc01a84750062))) (q (q (w 0x27b41b1403193c6 0xb400a8097119e 0xe41d440338002 0x3c9a018c0310066) (w 0x25408e805f07de 0x278c018802d0002 0xedc4f8847e8067 0x474016801506c6)) (q (w 0x6400283a90002 0xcc2cc8093023a 0x16000802d0062 0x164c5068c01007d) (w 0x5c19c8def04a6 0x141d48093023a 0x5401880330b32 0x72002c02d0002))))))) (q (q (q (q (q (q (w 0x49c08d81170102 0x14000802d1116 0x142d0802c800b 0x52c16580cc800b) (w 0x2ec09f8149027a 0x5e0008005017e 0x1405f82e70085 0x5e00b858f0002)) (q (w 0x1400b8039003d 0x601685a10002 0x11bc20482e30135 0x42c78853000b) (w 0x5c1f58852802f 0x163c46080010b1e 0x161f58004802f 0x8c17e89990af1))) (q (q (w 0x66000859108de 0x25640c880b7050d 0x41228c8918c6 0xeb4007401d802a) (w 0x7412a8aab05d2 0x32342e28001002a 0x1ac05b82c0803b 0x7e0008111021e)) (q (w 0x72011c9e90489 0x5c2c880190b26 0x135c39040178b1e 0x6440db821f12fa) (w 0x3ec47485cb0266 0x121c000811112e2 0x96c3ad401d802a 0x74222402d8d36)))) (q (q (q (w 0x1d46b18c8d115e 0x154c2cb8001000a 0x228c00080051182 0x261a002c001000a) (w 0x17fc42d88db18ee 0x4c020403185ae 0x3cc40188c8a8027 0x400d8015000a)) (q (w 0xce03f84148063 0xd60008c6f0035 0x5411c8b8d074d 0x1a2c12d86dc8073) (w 0x1401880350072 0x1a5c0388e288063 0x4a01ac6e10eaa 0xb5c06485ff0c7a))) (q (q (w 0x39b403887010ec6 0x544b6827f074e 0x57c4c340138ab2 0x5400986dd0de6) (w 0x4c2cb873c8027 0x5c00280350062 0x4e0028683002a 0x1b843aa82b91c51)) (q (w 0x28fc35c4031802a 0x17fa01ac7710792 0xe1c01cc6b91dc2 0x28ec1e4803504c6) (w 0x25b403582b9032e 0x4429827f0d06 0x140098031002e 0x166439e403d981e))))) (q (q (q (q (w 0x4c0028031007a 0x1b3464286d2800b 0x6340b482331616 0x1eec54b81bb001e) (w 0x11bc4a881ab03da 0x6a009c00101b6 0x165c3cb803186fa 0x1e6c3cf832b0a96)) (q (w 0x140098001048a 0x21ec00f403d802e 0x74c0c88166807f 0x53c0a6815b0596) (w 0x409181bb001e 0x95401f4041802a 0x7c2e585e70082 0x1bda021c013007f))) (q (q (w 0x9141be8541080e 0x165c01840478002 0x91402386e90fe6 0x10c37680130002) (w 0xf600b8005007a 0xe0412240439426 0x42ce86f7008f 0x4c021803f0097)) (q (w 0x16002803d002e 0x1e6c4a285970c15 0xf612f896c802f 0x163c11d8b8d128d) (w 0xfe00b8591002a 0x10e00a823b18f5 0x1d7c1f28a831065 0x8ec34980ed0ede)))) (q (q (q (w 0x165c12f89471c36 0x5c00a80010086 0x6540cd4043807e 0x25b407d863504ca) (w 0x1a4c3b0811110b6 0x153c38087630eb6 0x9c03a8cfb106a 0x54002803f0086)) (q (w 0x4018403f802e 0x2ac443186b28063 0x10e1cb811900fe 0xb8420180450749) (w 0x1bac50d82b71066 0x23ec31c83790086 0x1bf416b85ff0c0e 0x1400089270b1e))) (q (q (w 0x96c37686e70dde 0xfc34580170dba 0x25b200bc03f1232 0xb63ad802d0572) (w 0x251201fc593002d 0x8ec00a40438b32 0x1d7c32d86b8808b 0x1da43b880ed0792)) (q (w 0x10c0168001008a 0x1600b8005007e 0x216c2ff858f02d9 0x1d4460854f0222) (w 0x1600b8005004e 0x14016c599124d 0x32245f94005802e 0x56c0dd4017848a)))))) (q (q (q (q (q (w 0x5416b81d704aa 0x17fc154803f8002 0x7c2e5885b0bce 0x5c0024043800a) (w 0xca00bc0430002 0x117435e87990836 0x1e9c1f28b0d1066 0x1e6c34b860b0b2e)) (q (w 0x18d4000801701be 0xce002801f10b6 0x179c42d85ff007d 0xcc021c01f0b96) (w 0x15f46464033800a 0xfc01987970a82 0x172c2f3885b0bfe 0x912019c005003e))) (q (q (w 0x1bb42cb80010062 0x964125821c8063 0xc600080310fe6 0xc445685971991) (w 0x91400b80330dda 0x6a00bc001000a 0xc6000859d008e 0xac412c82750d65)) (q (w 0xc40024033853a 0x8c0024031802e 0x1e5c26485970002 0x166400b40238062) (w 0x8c0218004802f 0x1400b88ac800b 0x37fc16040058062 0x406d809d06ae)))) (q (q (q (w 0xc3c3fc860e802f 0x21e41a48063030e 0x31240a181530416 0x6a011c00108de) (w 0xdc4e680010702 0x41c1e540318b2e 0x16640028031006f 0xc420680048063)) (q (w 0xfe07788528063 0xc6002803105f5 0x11e08f85510499 0x406d8015012e) (w 0x4bc5488046809f 0x5406d8017009e 0xc435680050002 0x16b41c283a6800b))) (q (q (w 0x400d8369048a 0x3cc200bc005002a 0xda412280150b5a 0x6e418740318002) (w 0x7540c881b508fe 0xf9c33e4047802a 0x2154023838f0a62 0x5c01882d70bfe)) (q (w 0xda4122858f04be 0xd8200bc001000a 0x72c18b8b0103e6 0x11bc57387bb054a) (w 0x41b48245002a 0x14a419288808063 0xc40f482a500d2 0x1a0a018c00108de))))) (q (q (q (q (w 0x41b48245002e 0x5e2c880050062 0xc61b482451289 0xdd41078b9703e9) (w 0x18e422e841b119a 0xc416b89470c0e 0x27c1ec83210462 0x141b4824504be)) (q (w 0x5c2c785930002 0xda41228f30802f 0x214a018c001000a 0x40028369048a) (w 0x230200bc0170b1e 0xda412280170b1e 0x1ea200bc001000a 0x1d543cd879906be))) (q (q (w 0x20ca023c6e10d2e 0x1a3434f804f8486 0x39407c86a10d46 0x20bc5ae88bd002a) (w 0x14604f83d90002 0x1d7c3b0804f0ee1 0x5402887010ec6 0x2d7445e8369048a)) (q (w 0x27c1ec8001105e 0x1bb457b8a7080a3 0x14434586dd1436 0x27c5ae83d9008e) (w 0xda412288bd105e 0x11e00b8001000a 0x41b48245005d 0x1ae2017c005008e)))) (q (q (q (w 0x153c1e4877108c2 0x24640008369048a 0x9c00b802f122e 0xda4122804700ea) (w 0xbe2cb8001000a 0x11e1a581251e31 0x14600280170002 0xfa41918b97142d)) (q (w 0xb8c2238d2d00d2 0x41b48245072e 0x91402884770d06 0xbc000800506d2) (w 0xbc01840518b2e 0x91407c8e6c8063 0x67202ac00106d2 0x13446e863d0706))) (q (q (w 0xac4102405991d2 0x25b413288e900b2 0x98c02a87010ec6 0xda4122827f1cda) (w 0x75202ac0150002 0x215427d85df0022 0x17fc24580c70186 0x4616b898712b2)) (q (w 0x4405288330445 0x1d9c026863d0cd2 0x1bc03887010ec6 0x1544c0827f1cda) (w 0x14400b8369048a 0x400d80050972 0x303c00a802f0062 0x40028369048a)))))))) (q (q (q (q (q (q (w 0x99402c87608023 0x5447382d702da 0x261a02ac7630e02 0x18144be84fb0916) (w 0x13ea02cc4d905ae 0x276c33084bd0912 0x14c05785e510aa 0x1b402c826504c2)) (q (w 0x1d8c3b3805500de 0x39b413184d901f2 0xda412285b504fe 0xeec00a8001000a) (w 0xc4341801b0022 0x40028369048a 0x165c028802f002e 0xda412289450023))) (q (q (w 0x2072017c001000a 0x156c05a8101031e 0x41b482451182 0xf40174031802a) (w 0x440008369048a 0xf2401c403d800a 0xe3c1ff82b9006a 0x1ac5298ad5070e)) (q (w 0x27c0188de1007a 0x544608e1b0b5a 0x914008825f002e 0x14000802f06d2) (w 0xda41228011124e 0x444298001000a 0x40028369048a 0x5415980848023)))) (q (q (q (w 0xda4122801105f6 0x282008c001000a 0xda412285970b32 0x214c0008011000a) (w 0x141b482450022 0x383c4b840058002 0x175c29d80f08023 0x142d0859b0b3e)) (q (w 0x5e000829e800b 0x25c2017ce9b05fd 0x42018c6ed18be 0x1e44b8401186fa) (w 0xd600a86f70206 0x1440581c30219 0x2b7c01740398002 0xbe000800508aa))) (q (q (w 0x25b412e8e2d12e1 0x1e40188c6d007b 0x2862028c027002a 0x7630582d7003a) (w 0x743cd89a714a1 0x1e4539885b0bfe 0x2dc03f8c7b09ba 0x154c0008d630046)) (q (w 0x7601c80270b1e 0x1e401a80110061 0xe463d8027002a 0x2ca008cc8b003a) (w 0x1c4cc816b12ce 0x82c15281e905fa 0x42378017049e 0x762d1802b000a))))) (q (q (q (q (w 0xbc1e3843b1529 0x41cb801b07a6 0x14401a4023800a 0x8c63d87f3004e) (w 0x4600885a3003a 0x3da00ec001008e 0x49400e80b11512 0x12e400080110696)) (q (w 0x5e00b88c08023 0x165c42980110b2e 0x21c21140118022 0x36c002858f143e) (w 0x9bc003401d8002 0x6402b835b14de 0x400e85a306a2 0x12d42814007800a))) (q (q (w 0x103c0e08b0b060a 0x13ac0e884d1038a 0x9bc1608db900c6 0xd6c0438a6f042e) (w 0x16442cb8b570026 0x40088209000e 0xb8c2114007800a 0xa4000846f07d6)) (q (w 0x46050858f000e 0x251c73585ad14d5 0x4400080151182 0x3232008c01110a6) (w 0x412283690086 0x4412283691916 0x662cb80118002 0x23041f582e316ad)))) (q (q (q (w 0x423780190022 0x8200cc01910a6 0xb5c143816715fa 0x9bc0f68db900c6) (w 0x17fc020825504f2 0x7c2e5885b0bce 0x4c2cb8007000a 0x6400880010b22)) (q (w 0x16442cb80130fe6 0x1664003c0110032 0x1e401e80148023 0x662c980068027) (w 0x1a00bc011002d 0x401d89091426 0xfc40e78420803b 0x8600280010fca))) (q (q (w 0x23a44ca86230005 0x1d6c35c82b1009a 0x1d8c3b883c90ece 0x100400a80130e02) (w 0x61c0a08c3e8007 0xc1a581251b52 0x5c00e8021004e 0x1c25c80010032)) (q (w 0x1c000803f0022 0xe6c25240038022 0x303a008c001000a 0x23a44db40038006) (w 0x6b408f829d00d6 0x7540eb819102b6 0xda400f85cb0bce 0x540008013848a)))))) (q (q (q (q (q (w 0x914003859d1aaa 0x245a001c0010006 0x165c002860b061a 0x4e40228f310f36) (w 0x24641868c92800f 0x1c37680050dee 0x1c36e82770b2e 0x5411d8c8e800f)) (q (w 0x251200bc591166e 0x6600380150476 0x7600380010252 0x29d404f83d9009d) (w 0x543af87630e02 0x1d543b087711182 0x1c00b801d0032 0x1c493800710a6))) (q (q (w 0x43358244800f 0x2c8a00bc0070086 0x1450f827d010e 0x47a00cc00101b6) (w 0x36c002808b0b6e 0x80c3d3401d8002 0x9541ad8b228043 0x6400e802105ae)) (q (w 0x216c2ff83690536 0x540008245003e 0x8602480268033 0x942cb86d71d7e) (w 0x3c0208169053a 0x1413e800b1176 0x179c2e3892501b6 0x37c00c801f0b96)))) (q (q (q (w 0xc0038001002e 0x5cc19e89368017 0xb0414588d508ee 0x22c6d88add023e) (w 0x406d8005169a 0x3c01087ea801f 0x5c06f80190016 0x2e00080070006)) (q (w 0x36c002860d143d 0x74456400f8002 0x9141be8bf2802f 0xcc0a240198002) (w 0x37c4ec87f3115a 0x3c37d80170032 0x1c00586e10dda 0x164c003c0030002))) (q (q (w 0x3e2cc80068017 0xdc43ef80110281 0x2304002800107e2 0x46007800b000e) (w 0xf2200bc00f1289 0x245432d8ac70476 0x27c7928de11c36 0xc002801507e2)) (q (w 0x44007800b000e 0xe00788c1002e 0xb4001800f10a5 0x40098003800e) (w 0x2e003859d002a 0x2c003804b0005 0x342c15983de8007 0x1e0018001002a))))) (q (q (q (w 0x1c0018597006d 0x1c5d780a1000f 0xdc00140078b32 0x2b9445a4007800e) (w 0xb340b987430156 0x287c05f82e70592 0x20c08f82c1049a 0x4001800701b6)) (q (w 0x162cd8003800a 0x1400d838501e1 0x175c46080010006 0xc2cf80050006) (w 0x24000c0030b42 0x1617780008007 0x2003c00d0001 0x33bc3d6400985e2))) (q (w 0xe0008003000e 0xc2ce850f0001 0x4002836e8003 0x12) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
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
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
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
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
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
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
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
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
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
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h6 h7 h8 h16 h24 h59 h69 h95 h128 h136
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u136 := negOk (f:=f) (i:=136) (fun eq => h136 ((endpointIff z 7 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u4 := (R (R (R (R u8 (R (R Z374 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u40 := (R (R (R (R u8 (R (R Z377 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u36 := (R u40 (R u34 (R u4 Z1812 4) 34) 40)
  have u104 := (R u40 Z2011 40)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u68 := (R u4 Z141 4)
  have good : Claims4 f s2577747 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z4125,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1262,Z2276,Z3615⟩,⟨Z543,Z1446,(R u98 (R u82 Z2583 82) 98),Z3877⟩,⟨Z720,(R u98 Z1732 98),(R u128 Z2903 128),Z3983⟩,⟨(R u18 Z985 18),(R u40 (R u8 Z2021 8) 40),(R (R Z3201 u61 61) u64 64),Z4057⟩⟩,⟨⟨⟨(R Z139 u68 68),Z4141,(R Z139 u68 68),(R Z139 u68 68)⟩,(R u18 Z1303 18),Z2333,Z3684⟩,⟨Z564,Z1502,Z2647,Z3931⟩,⟨Z806,Z1789,Z2966,Z4006⟩,⟨Z1046,Z2114,(R u128 (R u127 Z3300 127) 128),Z4074⟩⟩,⟨⟨⟨(R u1 Z420 1),Z4161,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1369,Z2367,Z3767⟩,⟨Z630,Z1535,(R (R Z2726 u55 55) u61 61),Z3948⟩,⟨(R u82 (R u65 Z866 65) 82),Z1875,(R u63 (R u59 Z3024 59) 63),Z4024⟩,⟨(R u82 Z1108 82),(R u59 Z2180 59),Z3452,Z4093⟩⟩,⟨⟨Z486,Z1406,(R u128 Z2477 128),Z3826⟩,⟨(R Z666 u69 69),(R u128 Z1651 128),Z2768,Z3966⟩,⟨Z941,(R u98 Z1937 98),(R u128 Z3108 128),Z4041⟩,⟨(R (R Z1177 u95 95) u119 119),Z2233,Z3525,Z4109⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4129,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1271,(R (R Z2302 u47 47) u61 61),Z3619⟩,⟨Z547,(R (R Z1471 u31 31) u61 61),(R u59 Z2596 59),Z3918⟩,⟨(R (R (R Z745 u7 7) u16 16) u31 31),(R u98 Z1739 98),Z2922,Z3988⟩,⟨(R u82 Z1007 82),Z2076,(R u128 Z3217 128),Z4061⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u69 69) u72 72),Z4146,(R (R (R Z294 u66 66) u69 69) u72 72),(R (R (R Z294 u66 66) u69 69) u72 72)⟩,(R u82 Z1322 82),Z2342,Z3733⟩,⟨Z604,Z1509,Z2678,Z3935⟩,⟨Z813,Z1794,Z2989,Z4011⟩,⟨Z1058,(R u34 Z2131 34),Z3321,Z4078⟩⟩,⟨⟨⟨(R u65 Z434 65),Z4165,(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1388 u95 95),Z2371,Z3774⟩,⟨Z634,Z1548,Z2745,Z3952⟩,⟨(R u82 Z902 82),Z1886,(R u63 (R u59 Z3031 59) 63),Z4029⟩,⟨(R u82 Z1115 82),Z2198,Z3463,Z4097⟩⟩,⟨⟨(R Z511 u66 66),Z1413,Z2511,Z3832⟩,⟨Z690,(R u34 (R u1 Z1666 1) 34),Z2782,Z3970⟩,⟨Z952,Z1958,Z3112,Z4045⟩,⟨Z1210,Z2252,Z3542,Z4113⟩⟩⟩,⟨⟨⟨⟨Z88,Z4133,Z88,Z88⟩,Z1280,(R (R Z2323 u111 111) u125 125),Z3635⟩,⟨Z554,Z1481,Z2624,Z3922⟩,⟨(R (R (R (R Z749 u7 7) u16 16) u31 31) u47 47),Z1746,Z2948,Z3994⟩,⟨Z1023,Z2094,(R u128 (R u127 Z3292 127) 128),Z4065⟩⟩,⟨⟨⟨Z345,Z4152,Z345,Z345⟩,(R u82 Z1331 82),Z2357,Z3741⟩,⟨(R Z615 u68 68),Z1516,Z2682,Z3939⟩,⟨(R Z829 u72 72),(R u98 Z1828 98),Z2997,Z4016⟩,⟨(R Z1074 u69 69),(R u98 Z2152 98),Z3331,Z4082⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z1392 u95 95) u123 123),Z2377,Z3801⟩,⟨Z650,(R (R (R Z1628 u24 24) u31 31) u64 64),(R (R Z2750 u119 119) u125 125),Z3957⟩,⟨(R u82 Z909 82),(R Z1903 u69 69),(R u59 Z3042 59),Z4033⟩,⟨Z1129,(R (R Z2219 u111 111) u123 123),Z3488,Z4101⟩⟩,⟨⟨Z518,Z1424,Z2537,Z3860⟩,⟨Z704,(R u98 (R u65 Z1692 65) 98),Z2789,Z3974⟩,⟨Z962,(R (R Z2006 u104 104) u111 111),(R u128 Z3116 128),Z4049⟩,⟨Z1217,Z2256,Z3582,Z4117⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z4137,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1288,(R (R Z2328 u111 111) u125 125),Z3661⟩,⟨Z558,(R (R Z1497 u95 95) u125 125),(R (R Z2642 u119 119) u123 123),Z3927⟩,⟨(R (R Z774 u95 95) u111 111),Z1779,(R (R Z2961 u123 123) u125 125),Z3998⟩,⟨Z1038,Z2103,(R u128 (R u127 Z3296 127) 128),Z4069⟩⟩,⟨⟨⟨(R (R Z349 u69 69) u72 72),Z4156,(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,(R u59 Z1350 59),Z2362,Z3762⟩,⟨Z621,Z1530,Z2700,Z3944⟩,⟨(R u18 (R u1 Z840 1) 18),Z1854,Z3016,Z4020⟩,⟨(R u18 Z1083 18),(R u98 Z2160 98),Z3339,Z4086⟩⟩,⟨⟨(R u65 Z450 65),Z1399,Z2381,Z3813⟩,⟨Z657,(R (R (R Z1632 u16 16) u24 24) u64 64),Z2755,Z3962⟩,⟨(R u82 (R Z916 u66 66) 82),(R u40 (R u34 Z1916 34) 40),(R u59 Z3075 59),Z4037⟩,⟨(R (R (R Z1155 u7 7) u31 31) u55 55),Z2223,Z3498,Z4105⟩⟩,⟨⟨Z531,Z1428,(R u34 (R u18 Z2557 18) 34),Z3868⟩,⟨Z713,(R u34 Z1716 34),Z2859,Z3978⟩,⟨Z967,(R u40 Z2013 40),Z3197,Z4053⟩,⟨(R Z1234 u72 72),Z2266,Z3595,Z4121⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4126,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1264,(R (R Z2297 u47 47) u61 61),Z3616⟩,⟨Z544,Z1447,(R u98 (R u82 Z2586 82) 98),Z3878⟩,⟨Z721,(R u98 Z1735 98),(R (R Z2908 u104 104) u119 119),Z3984⟩,⟨(R u82 Z997 82),(R u40 Z2025 40),(R u128 Z3214 128),Z4058⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4142,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1306 18),Z2335,Z3688⟩,⟨Z565,Z1503,Z2652,Z3932⟩,⟨Z807,Z1790,Z2971,Z4008⟩,⟨Z1048,Z2115,(R u128 Z3316 128),Z4075⟩⟩,⟨⟨⟨(R u1 Z423 1),Z4162,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1370,Z2368,Z3769⟩,⟨Z631,Z1536,Z2732,Z3949⟩,⟨(R u18 Z894 18),Z1877,(R u63 (R u59 Z3025 59) 63),Z4025⟩,⟨(R u82 Z1109 82),(R u59 Z2184 59),Z3458,Z4094⟩⟩,⟨⟨Z491,Z1407,(R u128 Z2480 128),Z3827⟩,⟨(R Z669 u69 69),(R Z1653 u95 95),Z2776,Z3967⟩,⟨Z948,(R u98 Z1938 98),(R u128 Z3109 128),Z4042⟩,⟨(R (R Z1179 u95 95) u119 119),Z2236,Z3536,Z4110⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4130,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1273,Z2309,Z3620⟩,⟨Z548,(R (R Z1473 u31 31) u61 61),(R u59 Z2603 59),Z3919⟩,⟨(R (R (R Z746 u7 7) u16 16) u47 47),(R u98 Z1740 98),(R u59 Z2927 59),Z3991⟩,⟨(R u82 Z1009 82),Z2088,Z3222,Z4062⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u72 72),Z4148,(R (R (R Z296 u66 66) u69 69) u72 72),(R (R (R Z296 u66 66) u69 69) u72 72)⟩,(R u82 Z1323 82),Z2343,Z3735⟩,⟨Z610,Z1510,Z2679,Z3936⟩,⟨Z816,Z1795,Z2992,Z4012⟩,⟨Z1064,(R u98 Z2145 98),Z3325,Z4079⟩⟩,⟨⟨⟨(R u65 Z437 65),Z4166,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R Z1389 u95 95) u123 123),Z2374,Z3793⟩,⟨Z645,Z1552,(R (R Z2747 u119 119) u125 125),Z3954⟩,⟨(R u82 Z903 82),Z1892,(R u63 (R u59 Z3035 59) 63),Z4030⟩,⟨(R u82 Z1119 82),Z2200,Z3464,Z4098⟩⟩,⟨⟨Z512,Z1418,Z2512,Z3848⟩,⟨(R Z694 u16 16),(R u34 (R u1 Z1668 1) 34),Z2783,Z3971⟩,⟨Z953,(R (R (R Z1984 u7 7) u47 47) u55 55),Z3113,Z4046⟩,⟨Z1212,Z2253,Z3543,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4134,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1282,(R Z2324 u111 111),Z3637⟩,⟨Z555,Z1490,Z2630,Z3923⟩,⟨Z752,Z1763,Z2958,Z3995⟩,⟨Z1025,Z2096,(R u128 (R u127 Z3293 127) 128),Z4066⟩⟩,⟨⟨⟨Z346,Z4153,Z346,Z346⟩,(R u82 Z1332 82),Z2358,Z3756⟩,⟨(R Z616 u68 68),Z1527,Z2696,Z3940⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1839 98),Z2998,Z4017⟩,⟨(R Z1075 u69 69),(R u98 Z2154 98),Z3333,Z4083⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z1393 u95 95) u123 123),Z2378,Z3803⟩,⟨Z651,(R (R (R Z1629 u16 16) u31 31) u64 64),(R Z2751 u125 125),Z3958⟩,⟨(R u82 Z910 82),(R Z1904 u69 69),Z3071,Z4034⟩,⟨(R (R (R Z1151 u24 24) u31 31) u55 55),(R Z2220 u123 123),Z3489,Z4102⟩⟩,⟨⟨Z519,Z1425,Z2538,Z3861⟩,⟨Z705,(R u98 (R u65 Z1694 65) 98),Z2801,Z3975⟩,⟨Z963,(R (R (R Z2008 u104 104) u111 111) u119 119),Z3117,Z4050⟩,⟨Z1223,Z2257,Z3589,Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z128 65),Z4138,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z1290 18),Z2329,Z3665⟩,⟨Z559,(R (R Z1499 u95 95) u125 125),(R Z2644 u123 123),Z3928⟩,⟨(R (R Z775 u95 95) u111 111),Z1780,(R Z2962 u123 123),Z3999⟩,⟨Z1039,Z2106,(R u128 (R u127 Z3297 127) 128),Z4070⟩⟩,⟨⟨⟨(R (R Z350 u69 69) u72 72),Z4157,(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,(R u59 Z1351 59),Z2363,Z3763⟩,⟨Z622,Z1532,(R (R Z2721 u55 55) u61 61),Z3945⟩,⟨(R u82 (R u65 Z859 65) 82),Z1866,Z3017,Z4021⟩,⟨(R u18 Z1094 18),(R u98 Z2161 98),Z3341,Z4090⟩⟩,⟨⟨(R u65 Z452 65),Z1400,Z2435,Z3816⟩,⟨Z660,(R u128 Z1645 128),Z2756,Z3963⟩,⟨Z917,(R u40 (R u34 Z1917 34) 40),(R u59 Z3080 59),Z4038⟩,⟨Z1156,Z2224,Z3505,Z4106⟩⟩,⟨⟨Z539,Z1429,(R u34 (R u18 Z2560 18) 34),Z3873⟩,⟨Z716,(R (R u34 (R Z1729 u2 2) 34) u36 36),(R (R (R Z2881 u24 24) u55 55) u64 64),Z3979⟩,⟨Z970,(R u40 Z2014 40),(R (R Z3198 u61 61) u64 64),Z4054⟩,⟨Z1235,Z2268,Z3596,Z4122⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4127,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1265,(R (R Z2299 u47 47) u61 61),Z3617⟩,⟨Z545,(R (R Z1469 u31 31) u61 61),(R u98 (R u82 Z2587 82) 98),Z3879⟩,⟨Z722,(R u98 Z1736 98),Z2912,Z3985⟩,⟨(R u82 Z998 82),(R u40 (R u8 Z2031 8) 40),(R u128 Z3215 128),Z4059⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4144,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1316 82),Z2339,Z3697⟩,⟨Z575,Z1504,Z2665,Z3933⟩,⟨Z809,Z1791,Z2977,Z4009⟩,⟨Z1051,(R u34 Z2119 34),Z3317,Z4076⟩⟩,⟨⟨⟨(R u1 Z424 1),Z4163,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1375,Z2369,Z3771⟩,⟨Z632,Z1538,Z2733,Z3950⟩,⟨(R u18 (R Z900 u2 2) 18),Z1880,(R u63 (R u59 Z3029 59) 63),Z4027⟩,⟨(R u82 Z1113 82),(R u59 Z2186 59),Z3460,Z4095⟩⟩,⟨⟨(R Z509 u66 66),Z1411,(R (R Z2483 u104 104) u111 111),Z3829⟩,⟨(R Z670 u69 69),Z1659,Z2778,Z3968⟩,⟨Z950,(R u98 Z1948 98),(R u128 Z3110 128),Z4043⟩,⟨(R (R Z1180 u95 95) u119 119),Z2242,Z3538,Z4111⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4131,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1274,Z2311,Z3632⟩,⟨Z550,Z1478,(R u59 Z2609 59),Z3920⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R u98 Z1742 98),Z2946,Z3992⟩,⟨(R u82 Z1011 82),Z2091,(R Z3228 u125 125),Z4063⟩⟩,⟨⟨⟨Z343,Z4149,Z343,Z343⟩,(R u82 Z1325 82),Z2345,Z3738⟩,⟨(R Z612 u68 68),Z1513,Z2680,Z3937⟩,⟨(R Z827 u72 72),Z1796,Z2994,Z4013⟩,⟨(R Z1070 u69 69),(R u98 Z2148 98),Z3327,Z4080⟩⟩,⟨⟨⟨(R u65 Z440 65),Z4167,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R Z1390 u95 95) u123 123),Z2375,Z3794⟩,⟨Z647,Z1606,(R (R Z2748 u119 119) u125 125),Z3955⟩,⟨(R u82 Z906 82),(R Z1900 u69 69),(R u63 (R u59 Z3036 59) 63),Z4031⟩,⟨(R u82 Z1120 82),Z2211,Z3465,Z4099⟩⟩,⟨⟨Z513,Z1421,Z2513,Z3852⟩,⟨(R (R Z695 u6 6) u16 16),(R u34 (R u1 Z1669 1) 34),Z2787,Z3972⟩,⟨Z960,Z1997,(R u128 Z3114 128),Z4047⟩,⟨Z1213,Z2254,Z3553,Z4115⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4135,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1285,(R (R Z2325 u111 111) u125 125),Z3639⟩,⟨Z556,(R (R Z1495 u95 95) u125 125),Z2636,Z3924⟩,⟨Z761,Z1777,(R (R Z2959 u123 123) u125 125),Z3996⟩,⟨Z1027,Z2100,(R u128 (R u127 Z3294 127) 128),Z4067⟩⟩,⟨⟨⟨(R (R Z347 u69 69) u72 72),Z4154,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,Z1341,Z2359,Z3758⟩,⟨(R Z617 u68 68),Z1528,Z2697,Z3942⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z1850 u68 68) u104 104),Z3001,Z4018⟩,⟨Z1076,(R u98 Z2157 98),Z3335,Z4084⟩⟩,⟨⟨(R u65 Z447 65),Z1394,Z2379,Z3806⟩,⟨Z654,(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),(R (R Z2752 u119 119) u125 125),Z3959⟩,⟨(R u82 Z912 82),(R u40 (R u34 Z1906 34) 40),(R u59 Z3073 59),Z4035⟩,⟨(R (R (R (R Z1153 u7 7) u24 24) u31 31) u55 55),(R (R Z2221 u111 111) u123 123),Z3495,Z4103⟩⟩,⟨⟨Z522,Z1426,Z2539,Z3864⟩,⟨Z707,(R u98 (R u65 Z1695 65) 98),Z2802,Z3976⟩,⟨Z964,(R (R (R Z2009 u104 104) u111 111) u119 119),(R Z3121 u123 123),Z4051⟩,⟨Z1226,Z2258,Z3591,Z4119⟩⟩⟩,⟨⟨⟨⟨(R u65 Z129 65),Z4139,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z1297 18),Z2330,Z3670⟩,⟨Z560,Z1500,(R (R Z2645 u119 119) u123 123),Z3929⟩,⟨(R (R Z776 u95 95) u111 111),Z1781,(R (R Z2964 u123 123) u125 125),Z4000⟩,⟨Z1043,Z2109,(R u128 (R u127 Z3298 127) 128),Z4072⟩⟩,⟨⟨⟨Z406,Z4158,Z406,Z406⟩,(R u59 Z1356 59),Z2364,Z3764⟩,⟨Z625,Z1533,(R (R Z2722 u55 55) u61 61),Z3946⟩,⟨(R u82 (R u65 Z862 65) 82),Z1868,(R u63 (R u59 Z3019 59) 63),Z4022⟩,⟨(R u82 Z1103 82),Z2170,Z3434,Z4091⟩⟩,⟨⟨Z455,Z1401,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3817⟩,⟨Z663,(R u128 Z1647 128),Z2762,Z3964⟩,⟨Z922,(R u34 Z1922 34),(R u59 Z3081 59),Z4039⟩,⟨Z1158,Z2229,Z3517,Z4107⟩⟩,⟨⟨Z541,Z1430,(R u34 (R u18 Z2561 18) 34),Z3874⟩,⟨Z718,(R u98 Z1730 98),(R u128 Z2896 128),Z3980⟩,⟨(R u18 Z972 18),(R u40 Z2019 40),(R (R Z3199 u61 61) u64 64),Z4055⟩,⟨Z1236,Z2270,Z3613,Z4123⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4128,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1268,(R (R Z2300 u47 47) u61 61),Z3618⟩,⟨Z546,(R (R Z1470 u31 31) u61 61),Z2594,Z3881⟩,⟨Z724,(R u98 Z1737 98),(R u59 Z2914 59),Z3986⟩,⟨(R u82 Z1000 82),Z2064,(R u128 Z3216 128),Z4060⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4145,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1319 82),Z2341,Z3716⟩,⟨(R Z588 u16 16),Z1507,(R Z2671 u36 36),Z3934⟩,⟨Z810,Z1792,Z2978,Z4010⟩,⟨Z1053,(R u34 Z2126 34),Z3318,Z4077⟩⟩,⟨⟨⟨(R u1 Z426 1),Z4164,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1381,Z2370,Z3773⟩,⟨Z633,Z1540,Z2736,Z3951⟩,⟨(R u82 Z901 82),Z1881,(R u63 (R u59 Z3030 59) 63),Z4028⟩,⟨(R u82 Z1114 82),(R Z2192 u47 47),Z3462,Z4096⟩⟩,⟨⟨(R Z510 u66 66),Z1412,Z2488,Z3830⟩,⟨Z671,(R u34 (R u1 Z1663 1) 34),Z2781,Z3969⟩,⟨Z951,(R Z1955 u104 104),Z3111,Z4044⟩,⟨(R (R Z1181 u95 95) u119 119),Z2250,Z3540,Z4112⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z4132,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,Z1277,Z2320,Z3633⟩,⟨Z551,Z1479,Z2623,Z3921⟩,⟨(R (R (R (R Z748 u7 7) u16 16) u31 31) u47 47),(R u98 (R Z1745 u66 66) 98),Z2947,Z3993⟩,⟨(R Z1021 u68 68),Z2093,(R u128 (R u127 Z3291 127) 128),Z4064⟩⟩,⟨⟨⟨Z344,Z4150,Z344,Z344⟩,(R u82 Z1329 82),Z2356,Z3739⟩,⟨Z614,Z1515,Z2681,Z3938⟩,⟨(R Z828 u72 72),(R u98 Z1827 98),Z2995,Z4014⟩,⟨(R Z1072 u69 69),(R u98 Z2151 98),Z3328,Z4081⟩⟩,⟨⟨(R u65 Z441 65),(R Z1391 u123 123),Z2376,Z3800⟩,⟨Z648,(R (R (R Z1627 u16 16) u24 24) u31 31),(R Z2749 u119 119),Z3956⟩,⟨(R u82 Z907 82),(R Z1901 u69 69),(R u63 (R u59 Z3037 59) 63),Z4032⟩,⟨(R u82 Z1121 82),(R (R Z2217 u111 111) u123 123),Z3467,Z4100⟩⟩,⟨⟨Z517,Z1423,Z2525,Z3854⟩,⟨Z701,(R u98 (R u65 Z1689 65) 98),Z2788,Z3973⟩,⟨Z961,(R (R (R Z2005 u104 104) u111 111) u119 119),(R u128 Z3115 128),Z4048⟩,⟨Z1215,Z2255,Z3559,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z4136,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1286,(R (R Z2326 u111 111) u125 125),Z3641⟩,⟨Z557,(R (R Z1496 u95 95) u125 125),(R (R Z2641 u119 119) u123 123),Z3925⟩,⟨(R (R Z773 u95 95) u111 111),Z1778,(R (R Z2960 u123 123) u125 125),Z3997⟩,⟨Z1032,Z2102,(R u128 (R u127 Z3295 127) 128),Z4068⟩⟩,⟨⟨⟨(R (R Z348 u69 69) u72 72),Z4155,(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,(R u59 Z1345 59),Z2361,Z3759⟩,⟨Z618,Z1529,Z2699,Z3943⟩,⟨(R u18 (R u1 Z838 1) 18),Z1852,Z3015,Z4019⟩,⟨(R u18 Z1081 18),(R u98 Z2158 98),Z3337,Z4085⟩⟩,⟨⟨(R u65 Z449 65),Z1395,Z2380,Z3809⟩,⟨Z656,(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),Z2753,Z3960⟩,⟨(R u82 Z914 82),(R u34 Z1910 34),(R u59 Z3074 59),Z4036⟩,⟨(R (R (R (R Z1154 u7 7) u24 24) u31 31) u55 55),(R (R Z2222 u111 111) u123 123),Z3496,Z4104⟩⟩,⟨⟨Z530,Z1427,(R u34 (R u18 Z2551 18) 34),Z3866⟩,⟨Z709,(R u34 Z1715 34),Z2805,Z3977⟩,⟨Z966,(R (R Z2010 u111 111) u119 119),Z3177,Z4052⟩,⟨(R Z1231 u72 72),Z2259,Z3594,Z4120⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),Z4140,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1299 18),Z2332,Z3682⟩,⟨Z562,Z1501,(R (R Z2646 u119 119) u123 123),Z3930⟩,⟨Z804,Z1782,Z2965,Z4005⟩,⟨Z1044,Z2112,(R u128 (R u127 Z3299 127) 128),Z4073⟩⟩,⟨⟨⟨(R u1 Z417 1),Z4160,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u59 Z1361 59),Z2365,Z3765⟩,⟨Z628,Z1534,(R (R Z2724 u55 55) u61 61),Z3947⟩,⟨(R u82 (R u65 Z864 65) 82),Z1874,(R u63 (R u59 Z3023 59) 63),Z4023⟩,⟨(R u82 Z1107 82),(R u59 Z2173 59),Z3451,Z4092⟩⟩,⟨⟨Z460,Z1404,(R u128 Z2473 128),Z3823⟩,⟨(R Z665 u69 69),(R u128 Z1650 128),Z2767,Z3965⟩,⟨Z935,(R u98 Z1936 98),(R Z3097 u64 64),Z4040⟩,⟨Z1167,Z2230,Z3524,Z4108⟩⟩,⟨⟨Z542,Z1442,(R u98 (R u82 Z2577 82) 98),Z3875⟩,⟨Z719,(R u98 Z1731 98),(R u128 Z2900 128),Z3982⟩,⟨(R u18 Z974 18),(R u40 (R u8 Z2020 8) 40),(R (R Z3200 u61 61) u64 64),Z4056⟩,⟨Z1259,Z2275,Z3614,Z4124⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
