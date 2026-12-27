import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s2334977 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 1646791) (lf 68727597867123) (lf 141838208024582)) (node (lf 188435) (lf 132505178595529) (lf 3391773) (lf 188435)) (node (lf 6912532487) (lf 1008923978503880856) (lf 3539297) (lf 6912532487)) (node (lf 170428060712982) (lf 1892455) (lf 119860592590926) (lf 170428060712982))) (node (node (lf 1812062219) (lf 7315497035) (lf 1135043461982863540) (lf 1812062219)) (node (lf 745499) (lf 63228026200147) (lf 3309867) (lf 745499)) (node (lf 163830185680906) (lf 53332555817037) (lf 3342709) (lf 163830185680906)) (node (lf 172627352502314) (lf 132506789404873) (lf 131956025983066) (lf 172627352502314))) (node (node (lf 1171471) (lf 61028331806791) (lf 139104127525053) (lf 1171471)) (node (lf 1288081172622163982) (lf 7852499029) (lf 3440961) (lf 1288081172622163982)) (node (lf 1450033) (lf 121510733389981) (lf 3473791) (lf 1450033)) (node (lf 4094107681) (lf 138554371571884) (lf 2031736) (lf 4094107681))) (node (node (lf 5570256915) (lf 1712209) (lf 1056865) (lf 5570256915)) (node (lf 2214830097) (lf 15101255893) (lf 3408215) (lf 2214830097)) (node (lf 12081062034) (lf 778331) (lf 119856968712216) (lf 12081062034)) (node (lf 12027736546106405347334) (lf 132507057660081) (lf 12027736546106405347334) (lf 12027736546106405347334)))) (node (node (node (lf 9799024774) (lf 1908937) (lf 68727597867061) (lf 9799024774)) (node (lf 118207768879251) (lf 132505178595473) (lf 3490079) (lf 118207768879251)) (node (lf 126455112851590) (lf 51133398278219) (lf 3211625) (lf 126455112851590)) (node (lf 466985) (lf 13208364209916567142438) (lf 131955220676686) (lf 466985))) (node (node (lf 5033517067) (lf 14832738507) (lf 1693423836756607080) (lf 5033517067)) (node (lf 119857170497674) (lf 12470512451469814947858) (lf 3408183) (lf 119857170497674)) (node (lf 7315234859) (lf 68725718605853) (lf 3449251) (lf 7315234859)) (node (lf 1548349) (lf 136905372803273) (lf 1835104) (lf 1548349))) (node (node (lf 5301723147) (lf 61028197556239) (lf 139104060407996) (lf 5301723147)) (node (lf 2214830105) (lf 1810645) (lf 3178821) (lf 2214830105)) (node (lf 7583703081) (lf 139103322218701) (lf 85771570872336) (lf 7583703081)) (node (lf 1441222253529661472) (lf 1974385) (lf 138555109113976) (lf 1441222253529661472))) (node (node (lf 12013756563) (lf 53331750412305) (lf 3227907) (lf 12013756563)) (node (lf 88521223381137) (lf 16711950551) (lf 3359067) (lf 88521223381137)) (node (lf 12416622771) (lf 1843297) (lf 131951596797976) (lf 12416622771)) (node (lf 127008023060679) (lf 132506990543024) (lf 127008023060679) (lf 127008023060679)))) (node (node (node (lf 2617434119) (lf 120410416455883) (lf 139104933028083) (lf 2617434119)) (node (lf 10268876937) (lf 132506252353737) (lf 3227941) (lf 10268876937)) (node (lf 3825606697) (lf 12765570287405265141786) (lf 3342701) (lf 3825606697)) (node (lf 3825639449) (lf 127558852591782) (lf 119861129461846) (lf 3825639449))) (node (node (lf 11476787339) (lf 15906513101) (lf 16712114409) (lf 11476787339)) (node (lf 8117414157133615939732) (lf 133605361377491) (lf 3359035) (lf 8117414157133615939732)) (node (lf 15906218155) (lf 105181121517887267174711324) (lf 3391869) (lf 15906218155)) (node (lf 1024061) (lf 1941613) (lf 138553498501216) (lf 1024061))) (node (node (lf 13892722831) (lf 100949364644900102929432590) (lf 8658067577) (lf 13892722831)) (node (lf 2214797329) (lf 1761367) (lf 3342663) (lf 2214797329)) (node (lf 16174686377) (lf 139103053652125) (lf 126453501706256) (lf 16174686377)) (node (lf 1745097) (lf 62129856716849) (lf 1745097) (lf 1745097))) (node (node (lf 117108525703317) (lf 62128917192777) (lf 3350935) (lf 117108525703317)) (node (lf 88521156264080) (lf 16711868569) (lf 3539291) (lf 88521156264080)) (node (lf 12685090997) (lf 12987084341976450596896) (lf 119857237147676) (lf 12685090997)) (node (lf 127008023044231) (lf 1666395641519816754) (lf 127008023044231) (lf 127008023044231)))) (node (node (node (lf 11208351879) (lf 119860593524939) (lf 139104664576181) (lf 11208351879)) (node (lf 6107144219) (lf 8265082710607389065360) (lf 3162407) (lf 6107144219)) (node (lf 15637749927) (lf 990912328639266970) (lf 3424627) (lf 15637749927)) (node (lf 136901614280857) (lf 66528037642313) (lf 131955757547606) (lf 136901614280857))) (node (node (lf 13624500363) (lf 8707854109071898132620) (lf 68727329235005) (lf 13624500363)) (node (lf 2214813719) (lf 981902380739747986) (lf 3522875) (lf 2214813719)) (node (lf 1450151) (lf 123709890977949) (lf 3359103) (lf 1450151)) (node (lf 139100905906333) (lf 139104396091597) (lf 136354877866086) (lf 139100905906333))) (node (node (lf 97317584773263) (lf 114363102478534) (lf 8658034785) (lf 97317584773263)) (node (lf 6509830161) (lf 12617996332616565440534) (lf 3178833) (lf 6509830161)) (node (lf 434227) (lf 6510338127) (lf 138548129792016) (lf 434227)) (node (lf 56630687899719) (lf 111225898279995991999184944) (lf 56630687899719) (lf 56630687899719))) (node (node (lf 1677910023) (lf 123709085573325) (lf 3547567) (lf 1677910023)) (node (lf 1482925) (lf 16711950537) (lf 3408225) (lf 1482925)) (node (lf 3825623063) (lf 23757373539) (lf 131951865233436) (lf 3825623063)) (node (lf 5436416071) (lf 134156727894194) (lf 5436416071) (lf 5436416071))))) (node (node (node (node (lf 1138823) (lf 15638012103) (lf 66528306159701) (lf 1138823)) (node (lf 188423) (lf 114912858284177) (lf 3359007) (lf 188423)) (node (lf 1324114368224616454) (lf 1117010369560772760) (lf 3162467) (lf 1324114368224616454)) (node (lf 170427658059798) (lf 61029942616103) (lf 123159127523406) (lf 170427658059798))) (node (node (lf 2885804043) (lf 6241787981) (lf 1117027414004367540) (lf 2885804043)) (node (lf 120407060603027) (lf 63228026216531) (lf 3326251) (lf 120407060603027)) (node (lf 11544125578) (lf 68725987057755) (lf 3252619) (lf 11544125578)) (node (lf 172627352502298) (lf 132506789404841) (lf 136354072559706) (lf 172627352502298))) (node (node (lf 1140973579) (lf 44535523106831) (lf 139104597410012) (lf 1140973579)) (node (lf 1288081172622131214) (lf 1745107) (lf 3506497) (lf 1288081172622131214)) (node (lf 3288702993) (lf 139103053766813) (lf 3506559) (lf 3288702993)) (node (lf 3825606689) (lf 7584211047) (lf 2064508) (lf 3825606689))) (node (node (lf 10403094675) (lf 53331750412365) (lf 3162371) (lf 10403094675)) (node (lf 6509830173) (lf 16711868629) (lf 3424599) (lf 6509830173)) (node (lf 1482805) (lf 6376054863) (lf 123155503644696) (lf 1482805)) (node (lf 118211393167559) (lf 132506789224625) (lf 118211393167559) (lf 118211393167559)))) (node (node (node (lf 1543626759) (lf 1663051) (lf 13724918087124272185396) (lf 1543626759)) (node (lf 118207768879239) (lf 132506252353741) (lf 3522847) (lf 118207768879239)) (node (lf 3288670247) (lf 51133398278171) (lf 3309929) (lf 3288670247)) (node (lf 466969) (lf 128108608413863) (lf 133054732320846) (lf 466969))) (node (node (lf 10403029131) (lf 15906480331) (lf 13872528070710125199416) (lf 10403029131)) (node (lf 85837127663781805736280076) (lf 120410953392339) (lf 3424567) (lf 85837127663781805736280076)) (node (lf 4094042157) (lf 68725987057749) (lf 3539321) (lf 4094042157)) (node (lf 499765) (lf 136905372803241) (lf 131956428636256) (lf 499765))) (node (node (lf 5301723143) (lf 61028197523471) (lf 1139544861982818492) (lf 5301723143)) (node (lf 2214830097) (lf 2007253) (lf 3227973) (lf 2214830097)) (node (lf 7583703057) (lf 123709890863261) (lf 113259361976336) (lf 7583703057)) (node (lf 1441222253261226016) (lf 62129856946225) (lf 1441222253261226016) (lf 1441222253261226016))) (node (node (lf 14161240211) (lf 62127843434513) (lf 3285391) (lf 14161240211)) (node (lf 123705863938201) (lf 15101255833) (lf 3391835) (lf 123705863938201)) (node (lf 12685058227) (lf 12987084341976450695248) (lf 136349643374616) (lf 12685058227)) (node (lf 127008023109831) (lf 132506722107568) (lf 127008023109831) (lf 127008023109831)))) (node (node (node (lf 4764917767) (lf 113813212455051) (lf 136905641320661) (lf 4764917767)) (node (lf 1269787) (lf 123709085524113) (lf 3260709) (lf 1269787)) (node (lf 7046832169) (lf 120960977617098) (lf 3375473) (lf 7046832169)) (node (lf 8120639541) (lf 127008761233574) (lf 123159664394326) (lf 8120639541))) (node (node (lf 13624270987) (lf 14027432077) (lf 136905574121656) (lf 13624270987)) (node (lf 8117414157133615939724) (lf 120410953375891) (lf 3391803) (lf 8117414157133615939724)) (node (lf 12685025453) (lf 123709890978005) (lf 3416479) (lf 12685025453)) (node (lf 8389107741) (lf 68727060930637) (lf 1884262) (lf 8389107741))) (node (node (lf 13892706443) (lf 100949364644899552838074382) (lf 8658067553) (lf 13892706443)) (node (lf 270361) (lf 1540282755446358086) (lf 3359055) (lf 270361)) (node (lf 16174686353) (lf 8265136760400524181660) (lf 1179664) (lf 16174686353)) (node (lf 1745101) (lf 62129722695729) (lf 1745101) (lf 1745101))) (node (node (lf 954862087250813074) (lf 53331750363153) (lf 3449251) (lf 954862087250813074)) (node (lf 123156108083344) (lf 16711950549) (lf 3244381) (lf 123156108083344)) (node (lf 12416622741) (lf 15101305041) (lf 123155772080156) (lf 12416622741)) (node (lf 963883583378350214) (lf 1666395641519685682) (lf 963883583378350214) (lf 963883583378350214)))) (node (node (node (lf 13355835527) (lf 113263389532298) (lf 139104933028053) (lf 13355835527)) (node (lf 221203) (lf 8855446076609772716176) (lf 3309863) (lf 221203)) (node (lf 12416589993) (lf 120410617757850) (lf 3539315) (lf 12416589993)) (node (lf 101716906541208) (lf 66528037642281) (lf 123159932829786) (lf 101716906541208))) (node (node (lf 95118293082253) (lf 1695823) (lf 14020102025498824900668) (lf 95118293082253)) (node (lf 2214780943) (lf 1089988771796639890) (lf 3350935) (lf 2214780943)) (node (lf 11879637135) (lf 139103053766869) (lf 3383707) (lf 11879637135)) (node (lf 103915929829532) (lf 139104396091565) (lf 138553901154406) (lf 103915929829532))) (node (node (lf 7674638256168252833928) (lf 114363102478478) (lf 1056889) (lf 7674638256168252833928)) (node (lf 794657) (lf 14430134471) (lf 3244369) (lf 794657)) (node (lf 7717953587) (lf 794719) (lf 85772107743256) (lf 7717953587)) (node (lf 56629748359175) (lf 111225898279995991998988336) (lf 56629748359175) (lf 56629748359175))) (node (node (lf 204823) (lf 132505178595533) (lf 3383707) (lf 204823)) (node (lf 12081004712) (lf 15101141145) (lf 3440993) (lf 12081004712)) (node (lf 3422871575) (lf 23757471843) (lf 136349911810076) (lf 3422871575)) (node (lf 4899528713) (lf 134156727763122) (lf 4899528713) (lf 4899528713))))) (node (node (node (node (lf 1204359) (lf 1712329) (lf 66528306159669) (lf 1204359)) (node (lf 5838659591) (lf 132506252353743) (lf 3408159) (lf 5838659591)) (node (lf 15503532199) (lf 1117015867118911640) (lf 3342691) (lf 15503532199)) (node (lf 1515577) (lf 13208364209916567371846) (lf 126457662455886) (lf 1515577))) (node (node (lf 5033287691) (lf 7315628109) (lf 1135043461982617780) (lf 5033287691)) (node (lf 120407060603019) (lf 50033618214931) (lf 3211569) (lf 120407060603019)) (node (lf 3288703019) (lf 53332555816989) (lf 3375481) (lf 3288703019)) (node (lf 172627352436762) (lf 136904835915977) (lf 138553095848026) (lf 172627352436762))) (node (node (lf 1140973575) (lf 61028331806735) (lf 139104597409980) (lf 1140973575)) (node (lf 1288081172219478030) (lf 14832804051) (lf 3522881) (lf 1288081172219478030)) (node (lf 7583703085) (lf 139103322218709) (lf 3539327) (lf 7583703085)) (node (lf 1441222253529727024) (lf 7584211023) (lf 136355548954736) (lf 1441222253529727024))) (node (node (lf 10403111059) (lf 53331750412361) (lf 3187075) (lf 10403111059)) (node (lf 6509830169) (lf 14430150809) (lf 3490135) (lf 6509830169)) (node (lf 7852171315) (lf 778327) (lf 126454038577176) (lf 7852171315)) (node (lf 127007486189767) (lf 132506990739664) (lf 127007486189767) (lf 127007486189767)))) (node (node (node (lf 2617368583) (lf 50033081294923) (lf 13724936101522781667380) (lf 2617368583)) (node (lf 83573018345606) (lf 123709085556881) (lf 3178789) (lf 83573018345606)) (node (lf 3825541159) (lf 12765570287955625000986) (lf 3178861) (lf 3825541159)) (node (lf 991289) (lf 127558852821190) (lf 136353267253326) (lf 991289))) (node (node (lf 11476770955) (lf 13758980237) (lf 1693423836756607032) (lf 11476770955)) (node (lf 103914654638235) (lf 133605092925651) (lf 3506487) (lf 103914654638235)) (node (lf 7315267629) (lf 68725987057741) (lf 3187075) (lf 7315267629)) (node (lf 499757) (lf 1117020816129196200) (lf 133055940280416) (lf 499757))) (node (node (lf 9961593089371192508422) (lf 100949364644900102929465414) (lf 1056879) (lf 9961593089371192508422)) (node (lf 270365) (lf 1745045) (lf 3293509) (lf 270365)) (node (lf 11216124826914660876304) (lf 139103322218653) (lf 119856431841296) (lf 11216124826914660876304)) (node (lf 178126521466952) (lf 62129856913489) (lf 178126521466952) (lf 178126521466952))) (node (node (lf 14161436819) (lf 62128917192781) (lf 3293443) (lf 14161436819)) (node (lf 123705863938193) (lf 16711868617) (lf 3440987) (lf 123705863938193)) (node (lf 12148170901) (lf 12987084341976450695200) (lf 138548666662936) (lf 12148170901)) (node (lf 118211393151111) (lf 1990771) (lf 118211393151111) (lf 118211393151111)))) (node (node (node (lf 4765048839) (lf 120410282221707) (lf 136905641320629) (lf 4765048839)) (node (lf 237595) (lf 132505178546321) (lf 3309861) (lf 237595)) (node (lf 11879653543) (lf 120960977617050) (lf 3457393) (lf 11879653543)) (node (lf 8120639529) (lf 1908841) (lf 126458199326806) (lf 8120639529))) (node (node (lf 11476885643) (lf 15906611405) (lf 2072701) (lf 11476885643)) (node (lf 8117414155484147122316) (lf 133605092909203) (lf 3440955) (lf 8117414155484147122316)) (node (lf 15906250925) (lf 123709890977997) (lf 3441021) (lf 15906250925)) (node (lf 8389107765) (lf 68727060930605) (lf 131956831289446) (lf 8389107765))) (node (node (lf 13892706439) (lf 114912858267791) (lf 1056893) (lf 13892706439)) (node (lf 6509830169) (lf 1540282755446358038) (lf 3490127) (lf 6509830169)) (node (lf 132503030833297) (lf 6510338139) (lf 131951059927056) (lf 132503030833297)) (node (lf 14228750536) (lf 62129722499121) (lf 14228750536) (lf 14228750536))) (node (node (lf 1237015) (lf 62128917192721) (lf 3482023) (lf 1237015)) (node (lf 160532187676712) (lf 15101239449) (lf 3318163) (lf 160532187676712)) (node (lf 16443220149) (lf 15101206689) (lf 126454307012636) (lf 16443220149)) (node (lf 1035945575462789254) (lf 1666395090623021106) (lf 1035945575462789254) (lf 1035945575462789254)))) (node (node (node (lf 13355901063) (lf 119860459298954) (lf 139104933028021) (lf 13355901063)) (node (lf 221195) (lf 1728595) (lf 3162411) (lf 221195)) (node (lf 15637815465) (lf 1810525) (lf 3277173) (lf 15637815465)) (node (lf 4094058523) (lf 13282160193960348811304) (lf 126458467762266) (lf 4094058523))) (node (node (lf 112710479126669) (lf 61028331806795) (lf 14020102025498824769596) (lf 112710479126669)) (node (lf 1812127759) (lf 6241820755) (lf 3375425) (lf 1812127759)) (node (lf 1450127) (lf 121510733455517) (lf 3408255) (lf 1450127)) (node (lf 138551150149804) (lf 132507057627309) (lf 1966192) (lf 138551150149804))) (node (node (lf 1204243) (lf 114363102445710) (lf 8657969249) (lf 1204243)) (node (lf 2214830105) (lf 14430036119) (lf 3277139) (lf 2214830105)) (node (lf 417811) (lf 6376087639) (lf 113259898847256) (lf 417811)) (node (lf 56630687948871) (lf 111225898279995991730552880) (lf 56630687948871) (lf 56630687948871))) (node (node (lf 5838675991) (lf 114912858316945) (lf 3244303) (lf 5838675991)) (node (lf 1368103) (lf 16711950489) (lf 3490145) (lf 1368103)) (node (lf 170428060811302) (lf 1884387) (lf 138548935098396) (lf 170428060811302)) (node (lf 7047094345) (lf 133605831098546) (lf 7047094345) (lf 7047094345))))) (node (node (node (node (lf 1204363) (lf 15638077641) (lf 68727597867093) (lf 1204363)) (node (lf 712727) (lf 123709085573265) (lf 3440927) (lf 712727)) (node (lf 15503515783) (lf 1794139) (lf 3424615) (lf 15503515783)) (node (lf 466997) (lf 13208364209916567371814) (lf 1687630) (lf 466997))) (node (node (lf 2885902347) (lf 14027432139) (lf 2039929) (lf 2885902347)) (node (lf 85772310036618) (lf 63228026183699) (lf 3359031) (lf 85772310036618)) (node (lf 4094009387) (lf 68725718605909) (lf 3424633) (lf 4094009387)) (node (lf 172626681348122) (lf 136904835915945) (lf 126458870415456) (lf 172626681348122))) (node (node (lf 5301739535) (lf 61028197556295) (lf 139104597278908) (lf 5301739535)) (node (lf 1318945) (lf 16443416787) (lf 3547567) (lf 1318945)) (node (lf 3288670225) (lf 123709890928797) (lf 83572547584016) (lf 3288670225)) (node (lf 1441222253529727008) (lf 7449927759) (lf 138554572243056) (lf 1441222253529727008))) (node (node (lf 12013723795) (lf 62128917192783) (lf 3219847) (lf 12013723795)) (node (lf 6509830161) (lf 15101255881) (lf 3539287) (lf 6509830161)) (node (lf 7852204085) (lf 778319) (lf 1245208) (lf 7852204085)) (node (lf 113812943986823) (lf 132506990739632) (lf 113812943986823) (lf 113812943986823)))) (node (node (node (lf 4764852231) (lf 50033081278475) (lf 13724936103172250435636) (lf 4764852231)) (node (lf 10330428900450345598984) (lf 132505178579089) (lf 3195173) (lf 10330428900450345598984)) (node (lf 7046766631) (lf 12765570287955624935450) (lf 3244397) (lf 7046766631)) (node (lf 8120639513) (lf 127558852821158) (lf 138552290541646) (lf 8120639513))) (node (node (lf 13624254603) (lf 14832771277) (lf 1693423836756508728) (lf 13624254603)) (node (lf 8117288054694580748428) (lf 133605361361107) (lf 3522871) (lf 8117288054694580748428)) (node (lf 7315234829) (lf 68725987057693) (lf 3375485) (lf 7315234829)) (node (lf 499741) (lf 1117024664621220008) (lf 136354475212896) (lf 499741))) (node (node (lf 113809185431687) (lf 100949364644900102929465358) (lf 210015311741022) (lf 113809185431687)) (node (lf 6509830173) (lf 16443482325) (lf 3342661) (lf 6509830173)) (node (lf 16174686381) (lf 139103053717661) (lf 123154966773776) (lf 16174686381)) (node (lf 1679561) (lf 62129856913457) (lf 1679561) (lf 1679561))) (node (node (lf 99516339626131) (lf 53331750395921) (lf 3326211) (lf 99516339626131)) (node (lf 123705863905425) (lf 14430052505) (lf 3490139) (lf 123705863905425)) (node (lf 16443154611) (lf 106390194929471084095471648) (lf 113260167282716) (lf 16443154611)) (node (lf 127007486173319) (lf 64329148424243) (lf 127007486173319) (lf 127007486173319)))) (node (node (node (lf 10134610055) (lf 120410416439435) (lf 139104664576213) (lf 10134610055)) (node (lf 6107144219) (lf 132506252353681) (lf 3326245) (lf 6107144219)) (node (lf 12416524455) (lf 120960977551514) (lf 3391859) (lf 12416524455)) (node (lf 8120639513) (lf 66528037642343) (lf 1753174) (lf 8120639513))) (node (node (lf 13624369291) (lf 15906480269) (lf 68727329366109) (lf 13624369291)) (node (lf 8117414157133615890572) (lf 133605361344659) (lf 3506491) (lf 8117414157133615890572)) (node (lf 15906349229) (lf 139103322218715) (lf 3539325) (lf 15906349229)) (node (lf 139100905971869) (lf 1639371844329504812) (lf 133056342933606) (lf 139100905971869))) (node (node (lf 44533509398543) (lf 113813078204559) (lf 8658034801) (lf 44533509398543)) (node (lf 270353) (lf 1540282755446259734) (lf 3539279) (lf 270353)) (node (lf 1466419) (lf 6510338135) (lf 136349106503696) (lf 1466419)) (node (lf 1630279) (lf 62129454063665) (lf 1630279) (lf 1630279))) (node (node (lf 1677910035) (lf 101553901283135817486237712) (lf 3514795) (lf 1677910035)) (node (lf 1417385) (lf 16711852185) (lf 3375457) (lf 1417385)) (node (lf 3825623079) (lf 123709823778976) (lf 1277980) (lf 3825623079)) (node (lf 1646665) (lf 134156727894226) (lf 1646665) (lf 1646665)))) (node (node (node (lf 13356032135) (lf 1679437) (lf 139104664330421) (lf 13356032135)) (node (lf 6107127819) (lf 50033618231379) (lf 3244331) (lf 6107127819)) (node (lf 1400875) (lf 53332555817045) (lf 3309941) (lf 1400875)) (node (lf 1414163271698956314) (lf 136905372803303) (lf 1785946) (lf 1414163271698956314))) (node (node (lf 918828891648401546) (lf 44535523139599) (lf 14020102025498287898684) (lf 918828891648401546)) (node (lf 1288081172622163990) (lf 7852433491) (lf 3408193) (lf 1288081172622163990)) (node (lf 96768433111182) (lf 139103053766861) (lf 3441023) (lf 96768433111182)) (node (lf 4094107697) (lf 131957301805228) (lf 1982578) (lf 4094107697))) (node (node (lf 5570224147) (lf 113813011087502) (lf 1056881) (lf 5570224147)) (node (lf 53328528777241) (lf 118211594469526) (lf 3359063) (lf 53328528777241)) (node (lf 942131) (lf 6376087631) (lf 117657945423896) (lf 942131)) (node (lf 47834057990151) (lf 132507057856721) (lf 47834057990151) (lf 47834057990151))) (node (node (lf 5838675991) (lf 123709085573321) (lf 3424537) (lf 5838675991)) (node (lf 6912548903) (lf 16711753881) (lf 3514795) (lf 6912548903)) (node (lf 170428060811286) (lf 1982691) (lf 117661569302606) (lf 170428060811286)) (node (lf 14027399367) (lf 2007157) (lf 14027399367) (lf 14027399367))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x172e1e183c50b09 0x96a2e6c20503a9 0x120a2e7c25f03fe 0x174625e84838a76) (w 0x14ec25e45d3817e 0x175e05080be8bab 0x1766028827d04b5 0x149a262c4790989)) (q (w 0x177626085db8a52 0x7522efc1cb0856 0x14a427d42ef85de 0x10b41b885278a4e) (w 0x178e1ad83708bc3 0xe5c21445e581b6 0x17a6050859c8bcf 0x113a2f5c48309ed))) (q (q (w 0x149223dc47b0a72 0x14ec27b45ed8a76 0x17c629d85388bdf 0xdc42f9c44f09ee) (w 0x12c629d84b08beb 0x129a2f8c5f10a49 0x4641d745ed8bda 0x173611385cc875f)) (q (w 0xa0c0ea45f784ba 0xdc004428384fa 0x17ee23c848a8bf3 0x15122fec543089d) (w 0x122e245844f08f2 0xd5c06d80870bad 0x17fe0d7857886af 0x15c2300c1d704b9)))) (q (q (q (w 0x302301c1c7035e 0x181e06d86058142 0x153a2fbc5f704bd 0xdc2304c0db01ae) (w 0x6340be460b89ee 0x183e0d881c48c1b 0x3d2308c4b10979 0x1732235c46b0926)) (q (w 0x127409044938586 0x10441fd449d88ca 0x14c429984f88c27 0x185e27f84fc8c2b) (w 0x13fc26a46198986 0x11ce23984aa89ab 0x12fa255c5eb06dd 0x13a230dc5310a66))) (q (q (w 0x14cc25944e98a76 0x16c230ec4850967 0x11842cd461f88aa 0x3d424e848c8c43) (w 0x73423884ce893b 0x7ac12c4623892e 0x189e15980088c4b 0xdda29fc53f089d)) (q (w 0xbd40ea834904f2 0xd140ea462985f6 0x84418b462b8692 0xb94177462d867e) (w 0x18be13c81d485df 0x18c61bb82fb05ea 0x10b2253c53b094d 0x129c25e46338bba))))) (q (q (q (q (w 0x18de0ab81a28c6b 0xc4a31cc4770959 0x18ee19b83770b9a 0x121c271c52909c5) (w 0x137a31fc2d70c7b 0x11cc24344df8a76 0x190e19f81d48c83 0x14c2322c4df09ed)) (q (w 0x11dc24446478a66 0x19260c685ae8913 0x11de23b84fd06dd 0x125a27ec4c90399) (w 0x3d2238c0f508e2 0x722233c467091e 0x10441fc448f8c32 0x13dc29d84d2892f))) (q (q (w 0x14ee29984ea89a7 0x116c2d744e189c2 0xe8c1c8464b88c2 0x85c189464d820a) (w 0x16dc151859c8c9f 0x6c40d7857c8b6f 0x7242ea85388ca3 0xe5c1c445d5889e)) (q (w 0x19561ad85a88ca7 0xfa41f382070759 0x19661e185bc8caf 0x150a32dc0950ae9) (w 0x122c061454389fe 0x81410483ea8917 0x814113829a8cbb 0x145214dc25d04be)))) (q (q (q (w 0xca42cd447588ea 0x97228ac5730b62 0x14a428c465f83de 0x87225ac4b50a33) (w 0x8c41e04661844e 0x19961f583e70cc7 0x71a333c3ad07d5 0xaac0ea46698c36)) (q (w 0x145c29984a88cd7 0x19be292842e8cdb 0x118a338c26104b9 0x424686738a5a) (w 0x100c216467581ea 0x145e29985168cef 0x170233cc14107d1 0x118c000467b831a))) (q (q (w 0x7412e446388ca 0x119620083f2803b 0x19f60c5818d0ad5 0x12e233fc28103a9) (w 0x6340e5447988f2 0xffc0d484468973 0x190e19d86428d03 0xb2c21146838626)) (q (w 0x11240ba84428d0b 0x110c0ba84228d0f 0x57c0d146898892 0xf861f083be8d17) (w 0x163a346c2cf0891 0x106c223468f8802 0x1a4e0f2825c8d23 0x141a34ac2b10635)))))) (q (q (q (q (q (w 0x7ac12f45078a52 0x1a6619a81d48d2f 0x81434dc2c903a9 0x78c12c469d845e) (w 0xfa408e83ac8d3f 0xb2c0ea411d87ca 0xb8417381d4875b 0x1a8e0f682de8d43)) (q (w 0x752352c2f903a9 0xec433c46a78402 0x1a6619986988cf3 0x111c354c137077d) (w 0x18ba356c4430d57 0xa1412c462f84fe 0x433984c88d5f 0x57433a44c9839a))) (q (q (w 0xa440ea415d82b2 0x73c0e983028523 0x188e31180f48ce7 0x110a33ac20506ed) (w 0x8040f946b18596 0x123e247836c8d67 0xfda35ac27506e1 0x1ade1578315059e)) (q (w 0xb7a35cc337088d 0x17ac1b646bb8402 0xc6c11483148d7b 0xd9403e80be8d7f) (w 0x1b0e29984848d83 0x17c622785f10859 0x14f22f9c5f306d9 0x83c26446c58a76)))) (q (q (q (w 0x4dc22146c7841a 0xc4c01b821a8d93 0x190406146cb862a 0x18cc0e346cd82fe) (w 0x8d41e0463388b6 0x1b461cf83ea8d9f 0x1322275c6c309d5 0x75214fc2a5053e)) (q (w 0xfaa361c2fb05ea 0x10bc369c141072a 0x1a9236ac1970396 0xa2c14846a585e6) (w 0xf9409a86ce8523 0x17ac1b846cf87d6 0x11c13480c10daf 0x1b6604a80be84d3))) (q (q (w 0x32e2a380cb0ab5 0xc3a36dc1eb05bd 0x18e427246dd8646 0x5fa36fc17f0c73) (w 0x1b5c05f46e18c82 0x21c31f80be8daf 0x1b8e13283708c7f 0x150e227854309c9)) (q (w 0x14f422746e585ae 0x1ba619185f28dcf 0x113c29885330a79 0x133e26781cc8a63) (w 0xdaa29ec61b087d 0x139229cc5390bde 0x21c37244e589fe 0x186e23c85448bdf))))) (q (q (q (q (w 0x12ba0d3c44f034e 0x5fc2a284af898e 0x3942f944c7889e 0x96c00d82588dcb) (w 0x7d2375c2850037 0x30200dc2590036 0x2fa2f5c36f0bd6 0x13d428f46ed810e)) (q (w 0x1bbe0e6840d099a 0x7ca265c4cb0399 0x7ce1c6838f003e 0xe4a378c1ef0725) (w 0x110a1d7c38d075e 0x28418746f38822 0x73626681cc8deb 0xfdc1fe816f0849))) (q (q (w 0x13362938428884b 0x13ba29cc539089d 0x186c22744ef89fe 0x186e043817e89ff) (w 0x68a37bc33b0885 0xd1422144ff89fe 0xc3237dc4170df3 0xdda362c44f0d8a)) (q (w 0x18ac22146fd8592 0x1c061cf83e48dff 0x179a381c0470181 0x11842f245e788ae) (w 0x175e1b085d68bcb 0x1ad236ec3550db9 0xd6c30346b588ba 0x123e230848e8c0f)))) (q (q (q (w 0x1ba2134c36704d1 0xd6c36b46e986aa 0x182e22d860a8daf 0x2236c46d0001) (w 0x11a4000446f88de 0x11a624680f48003 0x3d2246c49101e9 0x151422740f5892a)) (q (w 0x113e2a0844e8923 0x11fa240c5330901 0x14b4281447f8a52 0x12662968498892b) (w 0x1232000c5230001 0x148c265448d8a46 0x11b627a846c8997 0x128a0e6c4f50399))) (q (q (w 0x12ec23744a38976 0xf8611883e088df 0x1bb225dc4550c1d 0x36413444f586ca) (w 0x140e22986e884d3 0x199a291c3650bdd 0x14a61e0813501ee 0x10ec296c1bf0855)) (q (w 0x11d4323852507b2 0x113e22786e708f6 0x12f223ac1af038d 0x84400d453388f6) (w 0x151604b84f48a83 0x8722f7c3b90239 0x97412c860f8066 0xfac09a83c08ccf))))))) (q (q (q (q (q (q (w 0x1aac37c43c187ca 0x14f629e81c88d57 0xdda15cc06d0571 0xd2c14686e981da) (w 0x1be629981ca8ddb 0x1c160e585dd085d 0xfa41f28141072a 0x1c2614e83fa8e0f)) (q (w 0xe7c367470b82ae 0xec40a0853c8e1b 0x1c3e1cf83e507d6 0x1c462fe8489017d) (w 0x71a153c2a70d8d 0x14cc0e346c7898a 0xc0fa825c8a67 0x6400447138066))) (q (q (w 0x71c340842c8033 0x139c26f84c50a4a 0x119c284839c8e2b 0x180602086008a13) (w 0x120c2ed84bd0da9 0xecc3114717890e 0x106c35643b3876a 0x25c194830c876b)) (q (w 0x2cc03180728e33 0x38c2474073816e 0xf1413385388e37 0xd3c1a881d48a73) (w 0x1ac616486b08e3b 0x3940e3471f8d12 0x143e28783b68e43 0x1c8e0f483a10719)))) (q (q (q (w 0xf9a0f4c1e90719 0x1032103c3e9040e 0xfda206c42f02ce 0x10a2392c417055a) (w 0xe841e0440d881a 0x13cc1984727839e 0x126c08143318996 0x1c6a279c46d0937)) (q (w 0x12ac05f471b835e 0x1ca625e81ca8957 0x22604580890011 0x22e18b806b0575) (w 0x18da395c29106ed 0x1cb618a83fb0126 0xb4a397c1b10ba9 0x5240e2473183ba))) (q (q (w 0x102420383b3032a 0xc5a203c43f087a 0xaec003806b0436 0x1a040e3421b8d96) (w 0xcf40ea42bb8be2 0xffc21943418682 0x191c0e3843d030a 0xdbc28084f9098a)) (q (w 0x482204c70f04c2 0xe7c204449f893e 0x11de23b85fc8813 0x752340c3b90885) (w 0xb8c0ea470f8752 0xe941c6473385da 0x7a61d281e88e6b 0x7ce1c6820103e5))))) (q (q (q (q (w 0xbfe17f82f703a9 0x71a045c08b0625 0x28c18a43a58362 0x1cde0d881c88147) (w 0x1ce60db81b901f5 0x1cc2150c2a1054d 0xa9e1e385430546 0x10222a1c6690879)) (q (w 0x81439344098362 0x8d411583128cd3 0x1cee19f86f28e63 0x1cf615887310e65) (w 0x1cea39fc22f03a9 0x111239dc7330e7a 0xee4379473d8776 0xae41fc474183aa))) (q (q (w 0x7ac1c642b987ee 0x964100801a8e87 0x1d1e34e84428e8b 0x12923a4c2110115) (w 0x7520a6c14d08ce 0x74c3a443b5876a 0xb4c00981e088cf 0xc412d401385aa)) (q (w 0x10bc1e781ca8063 0xf3e200843c83c3 0x11c2252c52706d9 0x5fa293c1450292) (w 0x21c06143ef87de 0x73428f840a8e93 0x1d36114869a8e97 0xf923a7c41307ed)))) (q (q (q (w 0xe7c31287518456 0x9ec33f475384f6 0xa041d483c08cff 0xa0434f475583aa) (w 0x1894307825c8d3f 0x21c2eb460f83d6 0x1d660f186668eaf 0x582294c22b0a51)) (q (w 0x1d441e0475b82d6 0x14a6294811c8ea3 0x147a24fc001093d 0x75c338451f839a) (w 0x28e15b80a28ebb 0x19603580650db5 0xebe1c68209075d 0x1a22266c4cd06e1))) (q (q (w 0x1cd23afc1d30772 0x8c40ea473583ca 0x110c11886a88ec3 0xf5c0e546a9888e) (w 0x176c25e8371085e 0x17f429f847b0c2e 0x79e0f3825c87af 0xb4a3b1c2a305a9)) (q (w 0x80433347658546 0x18ca3b4c1cf0ecf 0xbe431546338802 0x1b323b6c3770ed7) (w 0x8d41f2476f80f6 0xb0c365477183aa 0x110c21883e48ee7 0x9f410e47758772)))))) (q (q (q (q (q (w 0xb0c2fb427d84be 0x1a8e35181ed0eef 0xe661cc839b0765 0xe6e04d809d08dd) (w 0x6d40e381670879 0xd2c1a381d482cf 0x1c6e192871a836b 0x6460d58191038d)) (q (w 0x3ea348c34f0d21 0xb0c1fb477982d6 0x14c12f477b8596 0x1dfe0b584468efb) (w 0xc4a322c6450bc9 0xe3a3c0c31700d6 0x13841694783820a 0x147c20644e18622))) (q (q (w 0x147e1438376881b 0x17f23c2c6ed0d85 0x18c05b478788c2 0x46408440638166) (w 0x1e2609983e88233 0x1e2e04b83610181 0x158a3c6c1e503a9 0x1e3e0c5864905e2)) (q (w 0x223c8c6430629 0x42409f479380aa 0x1e560dd80f70266 0x1e5e07b814f0cad) (w 0x1cfa3ccc2270531 0xb1618d8317058a 0x972330c66104b9 0xac41fe44938926)))) (q (q (q (w 0xfdc0b783fc8e7f 0x5841fe479b8562 0xb7a3cdc2b10f36 0x8241c847778eee) (w 0xc5435f869a8f3b 0x7ac1c946bf8d76 0x96c0ff82c48727 0x8d41a941ff84be)) (q (w 0xfca162c447088a 0x57c0be479f82be 0x1a5c24986da8f43 0x18b40ea449383d6) (w 0x73c10287588c5b 0xf04101825c8eb3 0xe7c1c747a38502 0x1e9e0f2879c8f4b))) (q (q (w 0x7d23d4c3ed06fd 0x21c16a41f58406 0x1eb604a856e8f57 0x10b2366c0870d99) (w 0x1a3421144a5894a 0x1a361dd87968847 0x15f2210c4230841 0xfaa211c323064a)) (q (w 0xcbc2d247af8522 0x162a197c4230ae2 0x104422244238d1e 0x83c106829e8b17) (w 0x111411a83be841b 0xffc384429f888e 0xcbe19785148e13 0xa36146829303a9))))) (q (q (q (q (w 0x544149c14f01f5 0x18ac32183528a2b 0x1ec6167871d045e 0xf6214cc1d30531) (w 0xa4439343d9872e 0x1ec422447b383a2 0xe7c1f347b1888a 0x1ede01b80a68f6b)) (q (w 0x110a372c4610dc9 0xa540ea47b9883a 0x1ef60db84468f77 0x2a23dfc3a7071d) (w 0x14412d40a9806e 0x118430f47c1850e 0xd141df844a8c3f 0x73c36143bf83a6))) (q (q (w 0x1e8e0e787a28897 0x1f0e0e7821d0b9d 0x179c1e1847b0a49 0x107e20f81d48f8b) (w 0x1ec422382310759 0x1a623e3c2050d3a 0x74c18047c985ce 0x4d41f047cb839e)) (q (w 0x1bde20b86f687c3 0x1bd239bc4550e6d 0x11441e746f586c2 0x1eae1b287aa879f) (w 0x1c623b1c35d0ec5 0xd9c381471986c2 0x18161b086048e07 0x1d223b4c2050ed1)))) (q (q (q (w 0xd6c3c3474986ca 0x1c8623087208f0f 0x1f12153c35f054d 0x73c2a047c588ae) (w 0x14e622e85388a83 0x13822a1c4550a85 0x11540b344e186ba 0x133622c84cc82cf)) (q (w 0x1c1a227c451089d 0x116c38a470788b6 0x1c5e22d87168e2b 0x1d9236ac45b0da9) (w 0xd5438d435d86ba 0x14e61ac85388e37 0x1022397c4550e5d 0x11f4026440988c2))) (q (q (w 0xc7418a40018002 0x7c1c58118809b 0x4660988122803f 0x1382098c50506f5) (w 0xe2e12d81d70416 0x11f6339869b06ed 0x164a0bac1750865 0x13862d6859b0ec6)) (q (w 0x8de1f282370781 0x10861dd84210e79 0x1d122c9c2110d49 0xa7402645ad86ea) (w 0x114429883ce809b 0xc34384843c879f 0x11ec277852f0a63 0xe64214469b8bfa)))))))) (q (q (q (q (q (q (q (w 0x57c0bf439988a2 0x1b26364844688a3 0x1814384c0950ae1 0x2542bb47658182) (w 0x1f3e20884328f9b 0x157a384c0a10e11 0x15da2afc08700f6 0xac01f47d1864a)) (q (w 0x17d2015c0b70162 0xa241f5403f88b2 0x1f4e15886be8163 0x71a3eac0870301) (w 0x13823ebc18b01a6 0xa8c3cf44e189ca 0x117c22d85c48f3f 0x1f6e1a586c28fb3))) (q (q (w 0x1be23eec0d30ac9 0xf1c12846f9831a 0xcac267425183ba 0x41c37844cf865a) (w 0x460088102820f 0x118a027c04f0cbd 0xe7c21946f1813a 0x1efe08287be8fbf)) (q (w 0x722246c48d0a1d 0x14ca287c43f0cf2 0xa42299c35b01b6 0x14ec298467985e6) (w 0x9e42a045318c8e 0x1f8e04184628fc3 0xd6c05083230955 0x81c38e435b88a6)))) (q (q (q (w 0x190a255c3bb0892 0x128409047e5840e 0x103e15f840e8943 0x1eba3f3c49908d1) (w 0x49424e47e98752 0x1fb6179872a8fd7 0xa323f7c2cd016d 0x111a3f8c37705ea)) (q (w 0x12c434547f38822 0x8d40ea47f5897a 0x1bc23fbc3e90cba 0x1fe623486f18136) (w 0xdda3f1c0810fc5 0x1a9237ec6fd0fee 0xdec1c347fb866a 0xe1e1a586a486f7))) (q (q (w 0xee40ea47fd86ee 0xfc420783f48fff 0x11c424a852106f2 0x1b40b0437988d2) (w 0xfc620b844680db 0x1ba21fac29706ed 0xb243fb440f852e 0x12563f1846888e3)) (q (w 0x14c2374c28507d5 0x28431b83230142 0xfac1de870e8a63 0xa3c3dd43bd87d2) (w 0x1ec21dec3bd051f 0x1c7231bc3e9040e 0x1c3e3e787f30412 0xa561d0829507d5))))) (q (q (q (q (w 0x116c1cb852d07b1 0x1ec607787f08a5b 0x168a3ddc6590b65 0x10b23f8c5c90646) (w 0x10e629281c70872 0x1b8604386e109e9 0x1eaa3fbc18708d1 0x4cc3da480189be)) (q (w 0x5541de4803826e 0x20161d38390877b 0x10cc16482090601 0x201e168855e8603) (w 0x16fa404c18b0acd 0xaf4198480b8822 0xae620882b88663 0x15162a283250d79))) (q (q (w 0x168235ec18d0aad 0x1432406c579012e 0x1e2a231c3b708c6 0x284388450d8bf6) (w 0x204623085a8901f 0x13fa409c1af0aed 0x21c2cb481582ae 0x16460438590902f)) (q (w 0x18e11c80630151 0x12aa054c3a307d5 0x18c05942398372 0x2ce0af84fe80c7) (w 0x12ae07180e70a91 0xa8618782a10619 0x2066230818d085d 0x163240dc18d0af5)))) (q (q (q (w 0x38c2b7481d831a 0x170c191859e903f 0x1e663cc87009043 0x1c0218cc29d0631) (w 0x143427848238772 0x33e06785448a1b 0xcc2072c0e50ad1 0x7742da43318446)) (q (w 0x209605085a28a8b 0x175a206c2c10819 0x17d2413c7630c7a 0x2842d2482984ce) (w 0x189411583e89057 0x74c182482d8c1e 0xebe0f583ae860b 0xe5c337c47b0cdd))) (q (q (w 0x9b4138840c905f 0xfc2f987c50a4a 0x1572136c39708f6 0x175c2b8427184ce) (w 0xd8c128440d8db2 0xd661ac86e284a3 0x1aaa1b1c45707b1 0x3e421043d9868a)) (q (w 0x1aae1b286cc8843 0x18fa366c1d10fd1 0xd54067463f86ca 0x178622c85e0819f) (w 0x14b2299c4610a65 0xd54298452d8786 0x101e22f840686ab 0xd8a1acc45906b1)))))) (q (q (q (q (q (w 0x105c1ec43638786 0x14c622d86f887b3 0xd52150c35f0541 0x74414c435588a6) (w 0x15dc192859e8533 0x1b8e20085c286bf 0x152237cc3470fdd 0x173404540d181a2)) (q (w 0x324068408b86ee 0xbd439540c98196 0x19cc3b3847c8197 0xbd619b837681a3) (w 0x172c2da83c70b11 0x172e1e1882e88fb 0x68a339c2b10625 0x7520d9c1b3012a))) (q (q (w 0xccc19a87678f66 0x36606c86b48667 0xcd618a85f90625 0x7822fcc1e30c59) (w 0x140427d84c50bb6 0xf441e6870483c3 0x7861eb81e106e2 0x2d21b8c3430629)) (q (w 0xe4018416d82da 0xe617785668063 0x170a1e6c5ef03a9 0x54407d43d78a06) (w 0x73c115811c8c5b 0xf3208ec66704b2 0xaea382c1d304f6 0x1f9215dc47b097a)))) (q (q (q (w 0x5bc3bf44418882 0x16cc1e3858682df 0x1f96079802a8eff 0x1a6034806b07f9) (w 0x165a035c2c303a9 0x6ec223436586ca 0x164c18b43fd8d92 0xd9e1b385868fd3)) (q (w 0x15723f7c0d70aa5 0xd842cf482f81a6 0xce019825c86c3 0xf3210ac2150625) (w 0xa1417482e105ce 0x20ce19b83329063 0x1c7a10ac2150d95 0x20d617486a10462))) (q (q (w 0x1a8225ac4b50d15 0x1ec2b348378422 0xb8431786549073 0x20f641b86549077) (w 0x20f418982db04b1 0x195441d836506ce 0xb6e1b0836506ce 0xa1413c83d90c5d)) (q (w 0x19543e482da84f3 0x1b0c2b342db86ca 0x1894114860e86cb 0xb6e16d836086cf) (w 0xd860e982af0d95 0x7ca317c2e90b2d 0x1a641b041f3873e 0x86611482188cab))))) (q (q (q (q (w 0x11aa34cc3c50b79 0x59c09284dd0222 0x10f415f82a90e6e 0x11542874167838e) (w 0x12f424286470ca2 0x3342a442a98906 0x284186443d81ae 0x36c2c144dd85b6)) (q (w 0x20ee06d85a88a1f 0x1532073c0e70aa5 0x1c24154870302a6 0x54c2a9483d8b4a) (w 0x2842e182a90e06 0xb9c23881b5107a 0x15da154c31d06e6 0x15c206ec56701ba))) (q (q (w 0x3342bb4373819a 0x16a417381b5107b 0x69402f8166907f 0x2842eb84dd0362) (w 0x17ec23c84e90c8e 0x140427b84f9098a 0x167c41d82db06da 0x205434d416786d2)) (q (w 0x1ec2e944dd85b6 0x1cba27cc2db0fae 0xb6c2f945d385b6 0x1372397c5a90d37) (w 0x1a642c344dd8362 0xd5625983548d33 0x20fc1544815890a 0x1372154c3690b0e)))) (q (q (q (w 0xc7405082a90d32 0x16a2154c59f08aa 0xfb418e82d102ce 0x16820b3c2a90c3e) (w 0x170a154c58104ce 0x35c2a5416782ce 0x187e22d85c089bb 0x157223dc2db08f5)) (q (w 0x54c14a46e58dca 0x20fe0c98468852b 0x18aa420c0a10345 0x1c6c2b742e785ce) (w 0xc3c39787650492 0x140427b85fb09d2 0x20ec32585a906da 0x1c1a38dc2db0142))) (q (q (w 0x20ec38d85a3031a 0x1a7418e84710282 0xb9c1648353046a 0xd342d4471b82ce) (w 0x210e0b3871b0e5f 0x1dfc23881390721 0x80434e80db0be6 0x192c18e871d0412)) (q (w 0x59c42182db069a 0xb9c2d442098e36 0x38c2bc42e782ce 0xb6c2f9881f0a72) (w 0xc7417387d90d32 0x59c39780e38412 0x39429c86e485cf 0xb6c34c85f305de))))))) (q (q (q (q (q (q (w 0xd4410487d9063a 0x38e173816701c6 0x11c2104c2e90b51 0x125c0b581bb0266) (w 0x1044162870106fa 0xd4c11a822f02ce 0x6ee07182e90592 0xdac40f826701c9)) (q (w 0x39616d846106da 0x284420870b0619 0x13dc274850108f2 0xbc40dd80e505b6) (w 0xb2416281a90412 0x59c07182e90822 0x62c39040e5863a 0x18841b68501098a))) (q (q (w 0xb2416281a9063a 0x15c406f81670822 0x3942cd82f10ac2 0x1c7416d80e305d2) (w 0x37e07182ed02ce 0x15f2071c2db0ba9 0x11542e140e5819a 0xd1c1a5876682cf)) (q (w 0x82608288048377 0x11ba162c0d70e05 0xb9e024804b0102 0x1632186c2db0d89) (w 0x8f42f543478846 0xdba11ec2db0492 0x17ec27b80c1048a 0x8f418784f109d2)))) (q (q (q (w 0x3f409f423d85b6 0x30c0c081410082 0x13142fd84af0396 0xb6c252434b85b6) (w 0x2fe16d80be86a3 0xb4a061c2db0185 0xb6c1b642d385b6 0x30616d80c086a7)) (q (w 0xc3a062c2db0189 0xb6c1b7430f85b6 0xb5e16d82d686d7 0xb5216cc2db05b1) (w 0xb6c18842d585b6 0xdb616d860a8623 0x932127c2db049d 0xb6c129424d85b6))) (q (q (w 0xdbe16d848a84a7 0x1ad2211c2db091d 0xb6c36c448b85b6 0x129616d84c6891f) (w 0x113a263c2db0be1 0xb6c248444f85b6 0x14e616d853e8923 0x17f229fc2db0dcd)) (q (w 0xb6c0d345d585b6 0x17ae16d8710834f 0x4a204c2db0811 0xb6c2fa401385b6) (w 0x133616d84cc8be3 0x11da2f0c2db0bc1 0xb6c3e2447785b6 0x17d616d87648be7))))) (q (q (q (q (w 0x13fa1e7c2db079d 0xb6c29844ff85b6 0xfe16d803e8a63 0x2ca2fec2db0edd) (w 0xb6c13640b385b6 0x172e16d85ca84db 0x19ba206c2db0819 0xb6c414460b85b6)) (q (w 0x78616d81e08c43 0x362325c2db101d 0xb6c15d40d985b6 0xb6e27282d68577) (w 0xba414285930e89 0x19be36f82d48b27 0x15fa16cc63d05b1 0x1aac2ca457f8d56))) (q (q (w 0x18f610886248b2b 0x1ad6352828b1045 0x1b1630285d10749 0x30236cc4bd0e6d) (w 0x18426446df812a 0xeec3c442bd857a 0x134e269836a8993 0x4d638081350da1)) (q (w 0x101a372c5fb0921 0x124423d84c50a5e 0x14fa203c4550362 0x24402d46e78c8e) (w 0xaf201ec03d015e 0xa1409a405b801e 0x2be151830c8123 0x1b82062c2d90189)))) (q (q (q (w 0x1b82385c15f012a 0x13941ae471182be 0x1a1c26480fa86bb 0x117e22f85bc8e37) (w 0xc4225ac4b50f3d 0x17ec06044eb89d6 0x1c6c22444d789ae 0x1c8630e84f48e37)) (q (w 0x1fcc1fd88030ef1 0xe341c8837f022e 0x187a08bc7df073e 0xa2c1bfc8110d4a) (w 0xd243ba43919022 0x187c1c8816706fe 0x57c33741679022 0xe46146837686ff))) (q (q (w 0x60a0b3c16708bd 0x89c365445f82be 0x19be1dc86ca8c3f 0x112226bc4d7049d) (w 0x1812397c3bb0372 0x1ca23b2c0a109d6 0x190c223472988f6 0x59c23a85728ecf)) (q (w 0x1de618e836a8edf 0xb5227cc0d309f1 0x52c1ed478980fa 0x1e7e066856e87b7) (w 0x12423e2c28907d1 0x6d406546c78d8e 0xc8c1a940cb8896 0x5d60b881748897)))))) (q (q (q (q (q (w 0x96c12e82110f19 0xbec315478d8506 0x107414f47b18f62 0xec4296429f81f2) (w 0xe843d7452d87fe 0x14221a2c62b068a 0x3ac06543a18226 0x5041ca85de8197)) (q (w 0x972284c3e907ca 0x138c3d5413b8276 0x10fa276c2a309da 0x59c30145df8dce) (w 0x12f429286d48c07 0x1b9e16d85d48dab 0x18823ecc3c703ba 0x6c42ef4621878a))) (q (q (w 0x50c0a3883e8bbf 0x13f2402c1c9038e 0x1d32137c26f04e6 0x9ce12d825d0402) (w 0xcdc2d0880d061d 0x2036242853b063a 0x1ede18987b70629 0x14fa407c0cd08e9)) (q (w 0x144139453f82ce 0xa1c1bb828704e7 0x180e1b986029023 0x15ea40fc2110d85) (w 0x2842d0457b819a 0x3dc1dd86569053 0x20fe0af81a68caf 0x11420d9c61d0365)))) (q (q (q (w 0xe9231cc2d70c72 0x462420c4510c6a 0xb5a018c13f0062 0xb0420541198496) (w 0x14bc0d885df0876 0x7c018424b88f6 0x14405887c504ba 0x302018c28902a6)) (q (w 0x61c0c481ad0ff2 0x1ca407185fb0106 0xb060b3849106de 0x1f8c0d181ab08d1) (w 0x1bc43fb47c5817a 0x5743e285eb094a 0x1f160b3849108f2 0x6243fbc0490096))) (q (q (w 0x7240e582c1035a 0xb060b3847b097a 0xdda421c07b0c95 0x17f2422c34d01d6) (w 0x1a9a2fec18b01a6 0x1a4a20dc4330836 0x1a7423846938506 0x1a6c02682d488e3)) (q (w 0x1a92353c53909c6 0x16dc16a48478dda 0xdd414d45b78fb2 0x1b94302437584ba) (w 0x1f7c17b819a8dcb 0x3dc07c83bd0826 0x212633c8134877b 0x1ff607682870ff9))))) (q (q (q (q (w 0x212e12f822704b9 0x18aa0d9c1b3091d 0xa1417a83770ed2 0x213e14e82d2909b) (w 0x752233c33f08cd 0x84412f465d8cba 0x1e420f6c05503da 0xfaa12fc1d10556)) (q (w 0x20d404543ab8756 0x159a045c2f50596 0x89c34142cb8bfa 0xfae14e8800844f) (w 0xf621fbc41107ed 0xcfc3af43d983a6 0xe9622a83a4867f 0x194a225c4530895))) (q (q (w 0x193c10a45fd8786 0x3be0778810842b 0xd42327c7130035 0x1154362435188b2) (w 0x1b1622a88408ca7 0x1122349c1d10d25 0x3a401e47138772 0x78623081e0807b)) (q (w 0x142211ec44d0479 0x116c15d446188b6 0x116e0b381c88577 0x14260618483097a) (w 0x177a22bc4570b95 0x1174310445588aa 0x1b441de866288bb 0x1c5416a43bd8f6a)))) (q (q (q (w 0x17041a885a88b97 0x111c11a858a8bbf 0x18863d8854c846b 0x198e2e7876104b5) (w 0x1dca38ac0990ae5 0xa2e17a872b0516 0x8f2395c2a308c9 0x15da3afc59f0142)) (q (w 0x1d7c41083250472 0x167c34c814f1076 0x205430343258b52 0x1ec2b0475f8362) (w 0x1dce05085808ec3 0x158a400c0a10b3d 0x1712408c59b1086 0x12240604815831a))) (q (q (w 0x1fcc09b86f2906b 0x21060c683a48de7 0x21462c088430ab9 0xb4a3dec4190f79) (w 0xbc42b3485383ba 0x14f60d8853c90ab 0x1dc22a2c5450b11 0x153a3b8c2c90d3a)) (q (w 0x386255857301c2 0xfea1d5c1510755 0x3ec20c816f00d6 0x178c13284ce80d7) (w 0x9c3f544ab86a6 0x1a7a3f5c1a30342 0xce0f1867f0066 0x1c4e38e871303a9))))))))) (q (q (q (q (q (q (q (q (w 0xeb242bc6ed0d41 0x9ca1d6c34d0cea 0x9ce23e862b04fe 0x13c426281af0391) (w 0x167c2bb8097061e 0x18ac10186e90282 0x1eec10c884d018e 0x113419b834d063a)) (q (w 0x78c2cb41c98416 0x4f437442038c56 0x80c12d82d103ea 0x1eec0e482850dd6) (w 0x143418741c98efe 0x25e2ce8575012e 0xd243bf82850ccd 0x1e2a101c1c9066e))) (q (q (w 0xf0c2bc85a1101a 0xcdc1a6831d012e 0x97402082590416 0x11f40e4862b04fe) (w 0x18a406440978406 0x11f41398097018e 0x170204bc34d0406 0x162c2df40c98972)) (q (w 0x80e0c684608393 0x158210cc1af0add 0x35c2a642738316 0x77e0ef82d684ff) (w 0xf6a168c0cd0af1 0x9042f2426b84d6 0x13dc24384e305ae 0x8c436842418906)))) (q (q (q (w 0xd3c1f843498f6a 0x94e26a8252869f 0x104417f86a50601 0xf6e06b85548603) (w 0x34c06b80cb0a8d 0x155c395855887e3 0x17c4270444d8a9a 0x34c2b544618baa)) (q (w 0x8d620882348973 0x13861d285d10bad 0x47200bc0170039 0xf5422a401d8cfe) (w 0x10e208ec5d308ee 0x10e627384df098a 0x11560e283d30875 0xf4421f861506d5))) (q (q (w 0xdfa1e5c4530796 0x52c2a9437f8546 0x13c61a4873288a7 0x1d0c1c983e30275) (w 0x212c0ea413b83d6 0x1a741b380de87c7 0xfe415a875a86cf 0x5b21fcc41107ee)) (q (w 0x1fca0b6c1610eb6 0x7ac1f143f987f2 0x149c290824a87c7 0x2fc02286f08497) (w 0xec1df44118186 0x1bb414683ad0df2 0x1fe201dc34d06ee 0x1fec3f641918322))))) (q (q (q (q (w 0xc74269824e875b 0x93e18d83150416 0x82c27b87790625 0x24c06084d70906) (w 0x6740bf424f849e 0x1244257807b0bd6 0xedc25185108637 0x4b424641218242)) (q (w 0xede18e82ba825b 0x13dc16b875d0bc5 0xefe243848309c6 0x185c195826f0bc5) (w 0x1cdc0d884c30846 0xa4110812084df 0x13a429e830f0252 0x1292014c737097a))) (q (q (w 0x59c2f586c7033a 0x4a60e785ee8243 0xca0dec8030379 0x35c2e9403383a2) (w 0x54c058448d8296 0xc7c19084fc8163 0x8d611a85be8947 0x16fa269c73f0b7d)) (q (w 0x11642f1435586aa 0x135e14e87aa88b3 0xa2a1bfc07f06fd 0xc52145c84d066e) (w 0xa1412d44fd866e 0x144632a85be8a1b 0x16fa0aec15d0341 0x4643a445218c26)))) (q (q (q (w 0x140427b85fb09be 0x35c2a84119810e 0x2dc119802a8a7b 0x151a015c17302e2) (w 0x68a0b8c0d701a6 0x1faa119c0a10362 0x15ae088815f030e 0x16fa158c2b10b7d)) (q (w 0x10642df4415882a 0xfee1fd85be8833 0x7120e5c1670395 0x59c2f141c582ce) (w 0xd4e0b383528af3 0x10b220bc4170b7d 0x59c217442d82ce 0x10a60b38428885f))) (q (q (w 0x16fa215c1670855 0xabc2df42ad855a 0xade15b85be855f 0x10fa15ac2b50b7d) (w 0x59c21d443f82ce 0xdae0b3836a8877 0x71a209c4130b7d 0x59c1ee41c782ce)) (q (w 0xdbe0b3836e87bb 0x1a122c5c6950b7d 0x59c33b45e387da 0x184e0b3869a8bdf) (w 0x16fa30ac6b70b7d 0x59c1344425884a 0x12960b384a484d3 0x16fa32ac1670dad)))))) (q (q (q (q (q (w 0x59c29146758df6 0xf661ec85be8a47 0x16fa33bc3ed0d11 0x59c23d46858e4a) (w 0x131e0b384c688f7 0x14e2248c1670921 0x59c2ea453982ce 0x69e0b381a68bab)) (q (w 0x17aa344c6f70b7d 0xfb410d45eb82ce 0x1a5639d85be8437 0xa9a34dc72d0b7d) (w 0xfb438f42a782ce 0x1b5e3bd85be8d6f 0x16fa051c0a30b7d 0x59c2f846f78f36))) (q (q (w 0x125e24b85be8be3 0x108223bc16708ed 0x1f3c2df442187da 0x13fe0b384fe8df3) (w 0x16fa37dc1670fad 0x59c071471f8fa6 0x1c963f985be81c7 0x33a387c70f0b7d)) (q (w 0x59c05940cf82ce 0x9b60b3826c8167 0x192a305c1670c15 0xfb419f464b82ce) (w 0x1a603485be867f 0x16fa27cc16709f1 0xd842df40df81be 0x19ce33985be86c3)))) (q (q (q (w 0xc321a5c1670695 0xfb41a3430d82ce 0x2be0b380ae868f 0x16fa394c1670e51) (w 0xfdc2df42b98572 0x1cae3a085be87ef 0x20fa396c167101d 0x59c421473b82ce)) (q (w 0x11d60b384748e7f 0x1f623a0c1671009 0x59c353475b82ce 0x59c1f685b68d4f) (w 0x1b9e0b386e68b6f 0x119a1dec3bd0b7d 0xfb4045446787da 0x1d3e3a785be8117))) (q (q (w 0x16fa379c6f30b7d 0x59c363475d8f7a 0x9ae0b3826a8d8f 0x12aa372c1670dc9) (w 0x59c42844ab82ce 0x1dee0b388108ef3 0x16fa035c06b0b7d 0x59c064475f8ebe)) (q (w 0xd9e1b385be8193 0x16fa1fcc3f90b7d 0xc042df434f869e 0x4760b3811c8603) (w 0x64222ac16708a9 0x9e42df419182ce 0x92e0b3824a84f3 0x118221cc1670871))))) (q (q (q (q (w 0xc6a1f6c16707da 0x59c127431b82ce 0xefe0b383be849f 0xa2137c16704dd) (w 0x49422d402982ce 0x5e423481ad033e 0x11e42628189030e 0x1a641cf877e82cf)) (q (w 0x11860c586c6833f 0x16fe25e84a708a1 0x112422383b9083d 0x1be03780b4883f) (w 0x19c23c5c647087d 0x57c25246718082 0xc160e783048f37 0x1d8e3b184e30a71))) (q (q (w 0x187e33982b10c3d 0x5823dec32308ed 0x53c31b47cf82de 0x80e10185c08fa7) (w 0x1bcc0e481330881 0x16a40c683508883 0x38422283ff0b82 0xc741dd81550266)) (q (w 0xeec10383370686 0x4cc32b41558c86 0x170426685a88faf 0xa3c148839501c2) (w 0xffc26483e704c2 0x112439786c90266 0x11041dd868902aa 0x1a741f240e18776)))) (q (q (q (w 0x5561dd86430752 0xc621d4c43107cd 0x4cc1d443198126 0x55436483bb0892) (w 0x5543eb842082ab 0xa2c41d443181c2 0x1c842cb4441818e 0x1b2c04980650d16)) (q (w 0xb1c22087910f6e 0xcfc32186c90cee 0xeec10381b90352 0x55421084310266) (w 0xeec3e9415581c2 0x10c614883e8840f 0x6e610381b91079 0x8e2103c14f0f69))) (q (q (w 0x6bc3fa4239829e 0x167c2bb809908ea 0xea43a383e88883 0xea61dd814f0f2e) (w 0x81a266c6490edd 0x1c542cd42078776 0x12c430b868b06d6 0x19de0e384bd0986)) (q (w 0x206c0c680990b45 0xdac28084790d16 0xc741a286770c92 0x6a409984c904c2) (w 0x55411c82070842 0x71a04cc1b90752 0x1ada0aac42b0bba 0xeec1d482070132))))))) (q (q (q (q (q (q (w 0x17040c681548133 0xeec1f383950372 0xeec26481c882ab 0x55437982078d3a) (w 0x4cc3e941558132 0x20620aac3bb02aa 0xdac27d85c10bb6 0xe5413081b9063a)) (q (w 0x1cf409983e907ce 0x5541ff83bb0886 0x81c22142398b52 0x5541ff82390776) (w 0x1dac37941558132 0x81c1a28656840f 0x53e0a7809902aa 0x53c22481330861))) (q (q (w 0x2640aa83bb0cea 0xffc0dc82028267 0x112422282cf0522 0xeec09981a90392) (w 0x72433d414f8132 0x2641dd81330352 0x55418e85de82ab 0x11140e483ff029e)) (q (w 0x26409981a90892 0x5f204cc3bb0372 0x1e72008c17f0022 0x19c38f41338402) (w 0x19e37b84d300d2 0x1a60fe81d90709 0x18e20a7c1530691 0x1fc42d7415580fe)))) (q (q (q (w 0x6e6316869882fb 0x16a20e4c18d038d 0x712101c5c30796 0xd4a0e2c491098a) (w 0x782103c1c90c32 0x2842754239831a 0x138c16a42cf8bae 0x191416a43458a72)) (q (w 0xb7417285f6870b 0xea611786ce85bb 0x21c39685d1091d 0x1d4c39943bb819a) (w 0xcee19d83b487cf 0xed640586810e65 0xb860f582e10bed 0x27e024809f0181))) (q (q (w 0x71a1dac0df0769 0x1542210c0bf0ba2 0x1ca2162c585058a 0x72a218c14b01ae) (w 0xe82222c0c10ba2 0x123e217842d080a 0x29e18b8781014d 0x1326309864b0b35)) (q (w 0xae2269c2bd05a9 0xc7c37742b98dae 0x148c2cb43218642 0x124a275c1d703d6) (w 0x7ca2efc59700ea 0x1f8c25145f78f52 0x1224132809f0c33 0x18b62ea85f10c26))))) (q (q (q (q (w 0x19060bf8641017d 0xeba322c6610d2d 0x4bc231465785e2 0x17c0058221004a) (w 0x1c6418780ab087e 0x13a42408647017e 0xca425e84bf0906 0x17e2ff86c6804b)) (q (w 0x17ac02f817909fd 0x90c2f8405f8bfe 0x34c36240ab8dce 0xdba097c18b00f6) (w 0xc2442940ab8156 0x175426a84e5049a 0x16242da847d0a8a 0x7242e887488443))) (q (q (w 0xc263ed8630849b 0xca641481b109f1 0x1902184c0eb0611 0xa74290446382be) (w 0x6a40d187ab02ae 0xc7419185c70e4a 0x138c24284b30b42 0x120c27b8353090e)) (q (w 0x12062cc85ab09ea 0xd4c22581650641 0x7e42ed84f7085a 0x195437084870906) (w 0x13a604384f50c7e 0x15162e2881501b6 0x112c0b281fd0641 0x13dc216842f06a6)))) (q (q (q (w 0x190424384830bb6 0x9da0b2c0bf0caa 0x1f8c26d809f0086 0xc7e18f84a30996) (w 0x171c39281a909f1 0x13dc1a9844b063a 0x35403d80bf0906 0x3560ab817e817f)) (q (w 0x1b6c15a80530011 0xf1413542b58926 0xae07c802a84d7 0x10f207cc23b0649) (w 0x1122190c60907e2 0xaac33186870f2a 0x2942e786830c86 0xc10b8697006a))) (q (q (w 0x1eec059432580a6 0x4e400f80f70cca 0x85200fc0030212 0x19fc15581098d3a) (w 0x4fc0a080e30f76 0x24c12d877d003e 0xd441e83250ca2 0x29402982170d2e)) (q (w 0x8561be8066803f 0x14c10b8697003e 0x71c0a586bc803f 0xaae24884c501c6) (w 0x14c10b801f03fd 0x4261618108803f 0xa7404382d909e9 0x4240ea822f0626)))))) (q (q (q (q (q (w 0x96c3be81d70b9e 0x85c029801f0b2e 0x7fc052883d0126 0x170200fc21700a6) (w 0x1314052c5c31082 0x7fe15883148213 0x1a8a10bc3ff07f5 0x88c15e42d980aa)) (q (w 0xfbc216432583f2 0x9c0d143ef831a 0x1e142b440278342 0xf6c06d80d30b56) (w 0x5e42f541a185a2 0x1fd422d417989fe 0x6b4011849c8347 0x57c27f873b0dca))) (q (q (w 0x1f8a168c1870312 0x1341a943f18086 0x130c26f861705aa 0x99c127404d897a) (w 0x77412985d4849f 0x1b8c2164253878e 0x168221ec4a70a4a 0x1902251c581078a)) (q (w 0x63e0af818f00f6 0x132e34586110391 0x185c04f83590c31 0x1c7420f44db8912) (w 0x12c15041b7836e 0x17ac060831f0182 0x1224131826504ce 0x532131c5d509de)))) (q (q (q (w 0x18340d581ad0216 0x124a132c1c90a62 0x1cc417742a185ba 0xdf421242dd8562) (w 0x96e141825a863f 0x1e6a20fc8571079 0x5c20e0c0b30382 0x107e41d841f05d6)) (q (w 0x10aa212c14908d1 0x35c35e442b88aa 0x166630985a888ab 0xc02781ef04f9) (w 0x13e1b4883a8007 0x192a0f7c25d0b0d 0x11742c3427d8c5a 0x16a1b4c5bd009e))) (q (q (w 0x18e43d5857903f2 0x1b843558021010e 0x186c256861709ca 0x9840f7405b82be) (w 0xb5c2bc81d70486 0x121c24184e309ee 0x15e20f7c041009e 0x90e26782d703f2)) (q (w 0x129c3a4800d0305 0xfea243c0870906 0x14041ff84af01aa 0x72206ac35306a2) (w 0xffc26284470352 0xd462bc85e10a02 0x32421782610da5 0x185c25e852508b2))))) (q (q (q (q (w 0x109c22884ad094e 0x16d602781e10b7a 0x1e8408783830739 0x7f411181cd0a16) (w 0x185c21785ef08b2 0x130426184a70bb6 0x43e02781e1097a 0xbba0e6c04f0149)) (q (w 0x159c2cb81cd0772 0x109c383807b010e 0xd442e141cd809e 0x73413085e10802) (w 0x16d40f085bd063a 0x188a087c04f021e 0x100c0fe81130256 0x1b1c3948223080a))) (q (q (w 0x43c01f84c70c16 0x1d6c2ce403f809e 0x44e0d88460821f 0x18ca0e6c3b70c25) (w 0x1d7407d41fd8362 0xe7618e83528707 0xd7e18e875d06bd 0x1a20b2c0a102c9)) (q (w 0x1a6106846f0262 0x46406182450af1 0xfbc16a41198482 0x4c62ed847309c6) (w 0x3c010822309a5 0xdbc30984e503f2 0x166c2ea86e70bd6 0x17c2106c76307da)))) (q (q (q (w 0x840078613064a 0x139416a85eb06de 0xabc3a742418baa 0x166c2378242864b) (w 0x185c264882b0616 0x17ac16a80610042 0x175427282d7001e 0x90416b402186de)) (q (w 0x17543ad84e50b06 0x161405585a680c3 0x2842cd406180c2 0xc2e0df856a8483) (w 0x15c00043b788a2 0x26c04e81cb08b2 0x190426084fb001e 0x20742bf81310c72))) (q (q (w 0x165c04381190b1a 0xc641c2400f82be 0x121c1cd41318caa 0x149c39b81a3097a) (w 0x1cda18cc1b102be 0x13142578479076e 0x10bc2f687a0870b 0xe7c05843b7872a)) (q (w 0xfb6043845e8163 0x1821f7c087104d 0xd5c2cf4403810e 0x174c18583a486af) (w 0x14fc259847b097a 0x10be3ab85a4880b 0x12d222fc1b10995 0xfac27b44618362)))))))) (q (q (q (q (q (q (q (w 0x63427440d581aa 0x7e400a82bc87d7 0xb5c3d5818108b2 0xcb404e84a70c2e) (w 0x108425e84c30872 0x6340d88841040e 0x6060fc8330802b 0xb5c3d5845906a6)) (q (w 0x17aa0fcc4e70a02 0x4242484207810e 0x170404380148213 0x463f38010802b) (w 0x8fe23b823f061d 0x131406084cd0fa2 0x1754248853b0912 0xaf6384883b0a7e))) (q (q (w 0x15c426281af0391 0x20ec15e84910b46 0xcb631685ea857b 0xcb42d7815f04c9) (w 0x12241e480a10e06 0x124425784c50baa 0x8fc26d817c865b 0x175424480c10bd6)) (q (w 0xcc642085b0847f 0xd640e4812b091d 0x166c2d182c1031a 0x185c1e48381065a) (w 0x149424884c50baa 0x1c4a196c83b08f6 0x72414a81a9069e 0x1c0c13e85af0a9e)))) (q (q (q (w 0x175424482bd0142 0xa561968491098a 0x8fc32483a50b61 0x131429f853b0142) (w 0x167c41d82950922 0xa563d88838847f 0xaf62e481b10d15 0x20e4196c2eb0b2d)) (q (w 0x192c237c7570873 0x11de11f85d50912 0xa5c1bb834d0375 0x11dc0638321107a) (w 0x32c2b041bb847e 0x11de1b980d3047f 0x8f20ddc1bb0b3d 0xfa247c5a91042))) (q (q (w 0x2842d4823d031a 0x4201fc1bb0b82 0x91c062410b8216 0x21c27683110492) (w 0x107c2cb82a30142 0x159a01fc1bb007e 0x19ec0c784410196 0x31601f80a10b82)) (q (w 0xa5c123c1530df9 0x314124c0c70642 0x9841a8403f807e 0x31607d81b90152) (w 0x8f433d831d06be 0xfc2e080f90b52 0x123c050823b0376 0x11ba07cc1bb0142))))) (q (q (q (q (w 0x1cb421084bd0906 0x1eba11ec0a1035e 0x13e41d181a9069e 0x1d742b380fb0372) (w 0x8f42bb834d0196 0x15da11ec0a10132 0x194c41c80250196 0x170c05281b109c2)) (q (w 0x3e433d80a1047a 0xfc0dd823b0792 0x16a414b86fc804b 0xc840a980c7009e) (w 0x161c012c59f004a 0x1634420858e807f 0x111c0db85e2809f 0x165c3d487230e3a))) (q (q (w 0x132c37081a90432 0x1dcc2c6881d02be 0x11c434340f9804a 0xe8c04c83df01f6) (w 0x1ea409d8743105a 0x6ee1c5825c8277 0x4ec11ec3ef0b2d 0x117c2c740f981f2)) (q (w 0x177a09dc7730b1a 0x175c3ab83118082 0xaf425b84890c0a 0x63437042bd8142) (w 0xd462cb80a102be 0x3f40c6843d0c19 0xd443d4815f0726 0x9407c813b057a)))) (q (q (q (w 0x4ee397838281f3 0x1ac21a8c7690e39 0x19fc3e3806b026e 0x4f4416413784f6) (w 0x1da4326813704ba 0x18fa09bc1eb06ce 0x33c2bb435f83ae 0x4f41f440cf8b52)) (q (w 0x4f6333825d0772 0x18fa054c1510151 0x75c09b85970142 0x4f607c803f027a) (w 0x213a067c0cf0b2d 0x5b425b83fb09ca 0xd401681a5000e 0x95409f811f0246))) (q (q (w 0xf84082864d03ae 0xd3c22180fb0352 0x33c1a881b70e5e 0xa14140867f082e) (w 0x4dc2cb80a1027a 0x1b6a016c0f9007e 0x1043b2829d0112 0x97418282130416)) (q (w 0xd60f5860f0c4a 0x1d432a84e10b61 0xbbc156867d0db6 0xd4130827b0cfe) (w 0x50422240358142 0xbac41680410cfa 0x28401a828505c2 0xd601f802d01f2)))))) (q (q (q (q (q (w 0x22638486510841 0x1922067c3eb0b61 0x5f406786530dba 0x1814242853b0dea) (w 0x97412c80410416 0x33c2e441058142 0x2841af8104819f 0x224065856c820b)) (q (w 0x120c0c680870daa 0x1382044c5c9085e 0x41404480870cf6 0xfc01a8597005a) (w 0xd6c324408981f2 0x284067808709c2 0x165c0448261050a 0xfc01680f9006a))) (q (q (w 0x1774214402d8b3e 0xf940a083950e6e 0x10a201ac40107d2 0x13142ed87370da6) (w 0xec421d85370a6a 0xd620081b1006a 0xe4c3a180fd076d 0x143c065879e807f)) (q (w 0x3bc0684089905e 0x94044883b0512 0xb4063841f0642 0x8c0a48494804b) (w 0x1b9432581ad0356 0xf1427f81a70582 0xb605085c502be 0x1174067c0250b79)))) (q (q (q (w 0x163440e81e081a3 0x34601280d10b12 0x12407cc1490f89 0x6b404186e50a62) (w 0x57c2658641078a 0x160c32485af0b56 0x34601280a101a2 0x1684082c45d0b35)) (q (w 0x34601280d10b02 0x3e201dc0ed0075 0xaac07cc531035a 0x12c07c80b2823f) (w 0x33c1e286e50092 0xb601280a1005a 0x63c370832d0ab9 0xb42c6881d02be))) (q (q (w 0x1d82016c0d10142 0x114421885a50c42 0x1314257818d1082 0x128c2d185a10922) (w 0xb601280d1005a 0x175a068c27506d9 0x146c2fd860507e2 0x3e60af846906f2)) (q (w 0x1b8432083110889 0x6b40d580f90312 0x2841c0814b0346 0x7842a740f982be) (w 0x1d42498816826f 0x12f402084830bae 0x4dc0a581cb088a 0x118a09bc0a1031a))))) (q (q (q (q (w 0x63411e849300ea 0x2842e0813700a2 0x166a09bc02d019e 0x4dc2d185a10472) (w 0x20e43204137804a 0x155c3d8867d027b 0x2840af843501f2 0x4f209fc18d057a)) (q (w 0x165a09ec2eb02be 0x28409f813d0e22 0x167c09b802d019e 0x158209bc83b005b) (w 0xdcc09ec27f0f0a 0xd1c230858e827f 0xf1441784dd0f62 0x165c04380a10382))) (q (q (w 0x6343cd414b883e 0x21c0a584a30b46 0x165c01280cf026e 0x11320a5c02d083e) (w 0x115431484510cda 0x107c2cb80c702e2 0x1440dd415182be 0x21c0508151050e)) (q (w 0x107c06b85970546 0x4fc09b814b005a 0xb601680d3026e 0x1f8c0d681ab0849) (w 0xda432486c70e52 0xf14372864b0092 0x4de2c38025019e 0x33c09b81050b01)))) (q (q (q (w 0x4de01d854c820b 0x170408f82950149 0x27c372864b0096 0x47e24885fb098a) (w 0x180c2d281a9026d 0x63442081c90862 0x33c24884c50b46 0x4de01281050d32)) (q (w 0x13c21887b10a95 0x4dc08f881d0ef2 0x41434c8491098a 0x232082c025019e) (w 0x124c1508645000e 0xad2001c0510006 0x59414d807500aa 0x16ac2e281eb0006))) (q (q (w 0x1c2a28596800f 0xb401285ab102a 0x16a2003c0a1020a 0x1c2e0818d03c2) (w 0x11140018452800f 0x7ac170818d0082 0x114c0e540038142 0x170c0d484bd0076)) (q (w 0x138421084830aee 0x63404387570776 0x33c2e080030b2e 0x41401280a1000e) (w 0x1e142b340038b3e 0x1e069883d0fde 0xe00180259076 0x1224016c7e30821))))))) (q (q (q (q (q (q (w 0xc2c0c384b708d2 0xdaa046c1470286 0x12c122839b099e 0x6ac0a48010819f) (w 0x5243fb4011835a 0xf14160836f028a 0x15f404386c4820b 0x634090411f9036)) (q (w 0x31c1fa8320826f 0x52e0ad8398827f 0x11ec25e86130999 0x56e00785a882a3) (w 0x10042a1416d82a2 0x19442e085c3031a 0x1ea40b687230c86 0x5420b6c003063a))) (q (q (w 0x54618e816d0d32 0x2ae2d780870155 0x13c05583530661 0x56c23d84bd09ee) (w 0x13e3d487230b2e 0xd0402786990b31 0xc7400181510686 0x19ac365404f9076)) (q (w 0x2ae3d48723067e 0x12f40278003014a 0xb0c10d415188f6 0x29419f815b8d96) (w 0xc23d84bd02a2 0x6ac0854151809e 0x724085c7a1035a 0x12f440a815f0a62)))) (q (q (q (w 0x5b629c847308f6 0x420bec38108ba 0x207429981cb02be 0x11cc23d84bd02fa) (w 0x5f61c0816d0a72 0x14c40af80110391 0x17040b6817d0c92 0x11ec29c84bd08e6)) (q (w 0x170a008c38102a2 0x63400780ab03fa 0x4434c85c10b52 0x3e41d804f0006) (w 0xfb2008c18d007d 0x129c243846d0936 0x116c0d184bd013a 0x21c2da403f82be))) (q (q (w 0x165c33d804f8b52 0x1ea400785c10022 0x6bc0bc872c801f 0x4623d84bd012a) (w 0xd0c337861f07d1 0x193409d41518562 0x28c19a416d8686 0x156a0bec2b10686)) (q (w 0x6a40a8863705ba 0x14cc008814100f6 0x5460c685310242 0x185c36f824508b1) (w 0x11d425e84c30906 0x5b20dbc18d0aee 0x1c1a0b6c17d03e2 0xb7435d82ef044e))))) (q (q (q (q (w 0x13e4210855d00ea 0x63415887ad0432 0x6ec0db81508377 0xe84305415182da) (w 0x6ac30b858f06b2 0x14cc3c3812b0362 0x30a0b6c18d0a62 0x33c1cd80c38106)) (q (w 0x108417380c0819f 0x6341ac84ab019e 0x185c25e84830362 0x170c2c388410986) (w 0xf241c0815102da 0x165c0438136819f 0x3c2e080cf026f 0x1d7406241518006))) (q (q (w 0xeec08c856f0686 0x5440c6808701c2 0xc00780cf0b2e 0x542e140c58b82) (w 0xc0678597018a 0x165a00ac5c1001e 0x542d440c58e3e 0x7840be805e802b)) (q (w 0x1c7c16f809303e2 0x634158812100ea 0x17040078003026e 0x1a6408480150d32) (w 0x40a00ac5a9002a 0x524234849903be 0x175427281c5028a 0x5641d801480bf)))) (q (q (q (w 0x33e2f580930d4d 0xfec280839d02dd 0x48c03a84190696 0x63407086db01f6) (w 0x7c0f582b10c9a 0x48c1a581f88207 0x63407080870776 0xc1c21a81030b2e)) (q (w 0x5a070c003003e 0x19432a800904c2 0x1c9a00bc0750126 0x162c0ff874d0d3a) (w 0x7c15886db002e 0x21c06a8352802f 0x154051800880cb 0x13d421083bf0ca2))) (q (q (w 0x197a06ac087003e 0xabc00480550cfe 0x3540498315056e 0x19418e818d003e) (w 0x3840c680170b2e 0xc00785c1002a 0x21c067400f8b52 0x170411c85bc802b)) (q (w 0x20ec2d4800f002f 0x22c35482f4801f 0x4fa045c3370516 0x9e417a40cf8666) (w 0x3c419800281ab 0xcfc055815a81c3 0x206a081c0e10006 0x132a08cc6c70022)))))) (q (q (q (q (q (w 0x40c32885c10f9a 0x5462df81c68207 0x1ae436582c70435 0x170a055c33f0156) (w 0x6a4055815b8d8a 0x32c33e883902a2 0x38400780030206 0x41414a85488157)) (q (w 0xec410c81af04d6 0x4640d485ff0892 0x2ac34c847b0a26 0x3860078003066e) (w 0x19f4081c8390f35 0xc04580e101d6 0x2940558699001e 0x2ac34c847b097a))) (q (q (w 0x75409c8132814b 0xee438d40ab8cba 0xd8414880a90156 0x1eac2cb40ab866e) (w 0xa7415884df01c3 0x1c1c4208731097a 0xa442e085c3031a 0x2ac3d9851103aa)) (q (w 0x2ae00180a5001e 0x1ec415581bf0581 0x46640e867d102a 0x20e422482dd0b2d) (w 0x1b1c09081a9010e 0x29400783370232 0x42405586990006 0x1aaa052c0ab0d32)))) (q (q (q (w 0x20e40af86390c02 0x1a8436185970cfa 0xc0528285067e 0x114c06440ab801e) (w 0x15dc25380ed097a 0x63438584510b7a 0xebc2cb80870b82 0x2943d4808b0156)) (q (w 0x3c2055c00f0006 0x29e00f80a7103e 0x9e401880a90276 0x2ac001833701aa) (w 0x1e32054c0a5001e 0x20dc33940c980a2 0x1e9c00c837481db 0x28c076830303ca))) (q (q (w 0xf6406480a70612 0xcdc05580d50152 0xc052801f001e 0x5fc31a81c68033) (w 0x18fa053c67d1072 0x96408f81d7012a 0x1b0c17582110b2e 0x57c1428651014e)) (q (w 0x3c05280030032 0x172436a856c814f 0x20e40bf86c5094e 0x57c05380cb0cfa) (w 0x64052800f050a 0x21c33d815a814f 0x1ea405383af0b2e 0x3b2053c019014a))))) (q (q (q (q (w 0x1f3421040a98f92 0x135c18a40ab8ca2 0x12f421084df0126 0x17042e188410362) (w 0x21c33d80ab0672 0x6405380a90b2e 0x66052800f0006 0x191c25e85250855)) (q (w 0x12a425384010362 0x16f42e084510b86 0x107c2cb80870cf6 0x64063808b019e) (w 0x1eaa052c003001e 0x18ec2ea829d09ca 0x29e06a83d90d32 0xf6c2ac81b100bd))) (q (q (w 0xe4420f859709ba 0x129423987d502b2 0xe0434c83610a72 0x29c33d80d7010e) (w 0x29441e8339027e 0x64063841f0b2e 0x5c202fc003001e 0x29606383090a3e)) (q (w 0x6441e833900be 0x167a001c003001e 0x1c0c132400f84fa 0x161c00782410b5e) (w 0x122423d84bd02be 0x1dfc29c84730baa 0x442bb400f8006 0x6a433d86c68033)))) (q (q (q (w 0xa741f983ff088e 0x1dfc29c85190d96 0x17c1a1801880bf 0x1dfc007833f02be) (w 0x752007c3c90006 0x159c34f870505ca 0x7200cc0a1031e 0x2d202fc2e504ae)) (q (w 0x754017803700e2 0xbe382871d043a 0x17c01780330f85 0x6a40c785670032) (w 0x6bc2bb80a10996 0x165c2cf80a10996 0xc2e0859f07de 0xacc3c94019801e))) (q (q (w 0x19fc2fc837104ba 0x24c04a825f0aee 0x63c01c402f803e 0x6340278597005e) (w 0x3c00c85c1067e 0x3e2e185a9002e 0x6c42e0818d0c65 0x32c2b2400f801e)) (q (w 0x10c06040178aea 0x1e403b819108da 0x3d4234814d0822 0x17d419f86c28033) (w 0x1b0a019c0cb008e 0xcc2b782850252 0xce06587b10a92 0xc2ea84890ace)))))))))) (q (q (q (q (q (w 0xe63d88548806f 0x6bc0078197006d 0x12240198102806f 0x3c0d780370baa) (w 0x12f40e480030b82 0x13f2019c5c108f6 0x28416a859f053a 0x1b0403e84df0126)) (q (w 0x1dfc14286d50e2e 0x1b0c2cb8567006f 0x1dfc14281291062 0x170400780030066) (w 0x10c401c40338b86 0x28416240398bfe 0x11e2ce87b10612 0x16841848221015d))) (q (q (w 0xe5c1ee404f9052 0xbac2cb8047009e 0x3ac422808b04c2 0x65c0df85670aee) (w 0x1754244847b0a26 0x51c00c405f835e 0x662b4803b0aaa 0x10c422b803b0aa1)) (q (w 0x11ec25e85770032 0x6bc0d485d50912 0x17c39481ad0356 0x115c02785968033) (w 0x22c130804705d6 0x6401c80eb108a 0x175424481af00be 0xcc2e0800f0392)))) (q (q (q (w 0x170c001847b097a 0x6600180330f76 0x64c21d82250259 0x1b1c1e7852f0222) (w 0x10041e4847b0ba6 0xce00c85c10362 0xcc3bf82850069 0x6400780030b82)) (q (w 0x6c40c686c6801f 0x1eec00c80338b82 0x111a007c003001e 0x165200cc4490a5a) (w 0x4840ce81ff017a 0x196c0c681c90686 0xd623d84bd0126 0x6b40ec874104ed))) (q (q (w 0x1364234885305a6 0x65418a86f1053a 0xc7411180850326 0x17c41a986a7039a) (w 0x24c01a82150b2e 0x139423d84f7097a 0x15ca01ac3c90baa 0x48201cc4fd06e2)) (q (w 0xac4070403b810e 0xc01a8039053a 0x139404a8093001e 0xcf418f40358baa) (w 0x1a9a023c2b103fe 0x11c027c597010e 0x1e242cb40478126 0x15b418a81ff053a))))) (q (q (q (q (w 0x11c2d880cb0672 0x139404a80350afa 0x200404985c10baa 0x184a01ac003001e) (w 0x24c02781ff063a 0x4da023c00f1002 0x25402380390562 0x3c40080930b82)) (q (w 0x171c13685ba8073 0x94c05e875a808f 0x84417d81d4809f 0x1e242b6804f0b1e) (w 0xa74157820b0b2e 0xce418a831703fe 0x16ec2be80470b62 0x175427280350072))) (q (q (w 0xc40080950b82 0x31201ac093001e 0x6201cc075010e 0x78c1e640198352) (w 0xdf4342867f003a 0x5240a287c4803b 0x59a023c2c10092 0x124421880430fc6)) (q (w 0x1ec42a840498bd6 0xaea027c5a70aca 0x165a02fc0df031a 0x122402f807189ea) (w 0x1c202fc00f0baa 0x1754244805f003a 0x168202fc00f0006 0x161203bc45d04fa)))) (q (q (q (w 0x1de03b858904da 0x11c2d582950aa9 0x1224060800b0e06 0x161203cc5eb0baa) (w 0x72403c85890032 0x149428984bd01be 0x1754244807108f6 0x17c007800300ee)) (q (w 0x18a00cc0350b82 0x8ac116822901d2 0x96c2ba85650352 0x4403d81c90506) (w 0x9b423d84bd0aa2 0x344020875903aa 0xdf434285bd08f6 0x642e0805f001e))) (q (q (w 0x175424480c10bd6 0xd403880350006 0x13a031c5d50912 0x3042f5807b0092) (w 0x69a027c5d50912 0x1240bd80010046 0x1ddc0eb85fd0102 0x2c02080750476)) (q (w 0x175424480c10b7a 0x13c29c85070bd6 0x122403180710b7a 0xc02f80190baa) (w 0x62e185c1006a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1117012562677710880),(1,2031847),(3,1843233),(7,16643940384),(8,7382237213),(9,103375185313601849316196424),(10,986348798043938848),(11,8892366595144202551320),(13,8486466158589753508040),(14,626472622171585117411285262450),(15,14698537099),(16,76170591758911857630642198),(18,33),(19,172627352502283),(20,309518863138905041861486051354),(21,66498631651092862805975184),(22,1752057487357517834),(23,9335137989218182750235),(24,16174932113),(25,136347831353376),(26,1116960884691042331),(27,5132046386344344378222086442975257),(28,120406858940439),(29,60478978457632),(30,544756488992145071750031548561),(31,284757039854041347464821473298),(35,4169459600050226323462),(38,97024377391585950821515286),(45,34760196401153487627812896),(48,69521499696988201641312278),(50,36574212337891085541376032),(51,124259512541298),(52,32702370427496626141899870971053987423418547519494),(53,76472675576862014193336434),(54,14161445043),(55,66497856869814173953056908),(56,157244524331034),(57,544757697290793403921059741836),(68,132504976212001),(70,4243007869072139493386),(72,9187564043226247192749),(75,1139537164663234671),(76,16980517037),(79,1288079526508888075),(81,990912325082046578),(82,1013430876330237985),(85,1134992871762690070),(87,4243246583495850123290),(88,1121528813870243985),(89,63229301063706),(95,616566679319658359946710564889),(96,157232310468622),(97,157232310370311),(100,1040451924674601105),(101,132506251927705),(108,193521630584849),(110,10470228001),(111,995415378846400626),(113,60477166452768),(114,138548935098401),(115,9664471073),(119,123708950913169),(124,4685749163100928159972903654522897),(130,62127708831766),(131,127008761307271),(133,93695994230671415091544113),(135,8486484108109022879766),(137,68726858973209),(139,626472924513770032253898473670),(142,4612194985664930611232),(144,60476897886230),(148,9335169526511208890573),(151,8389550105),(152,544759813427112724679568392214),(153,15503794342),(154,1121528813870252205),(158,8302016704205767843864),(159,132506252443681),(165,7626495532557135630416611285565491),(167,1121528813870227601),(170,517961790601494553),(174,94902890647218711393550342),(178,36574212337890533704990742),(183,139102986346675),(184,10201727009),(186,136904768463029),(188,495428948185055258),(192,37480131907820816024789020),(207,136904835711087),(208,16107044897),(209,517946945717927962),(217,562977443359727638),(218,123709890822301),(220,927840491164500079),(222,9298280541963484111028),(227,175925887434784),(229,175925618933792),(243,936862535436583047),(244,1121523315976626377),(246,986406529787338887),(247,1292586425207930895),(249,9187564043226314358990),(250,1049465171377447046),(257,623989483815194188581500756000),(259,60478978261018),(260,136904701427881),(262,554663031952743798428643098646),(266,126458535796850),(267,115460667252850),(281,172631714914354),(282,1139547608681250930),(283,1135039612819472525),(287,8892344073301466497048),(289,8276094731445308140653526317793302),(291,1085491219214368913),(292,16175079457),(293,309521281802300123644080586801),(294,544983387694432270),(295,542281209981985938386473713678),(296,12322888959833724805134),(297,463918595677175822),(305,284759458074755087930369507354),(308,53331615760401),(311,14315236404481568800785),(312,7600743167640612773912),(313,119856968712249),(319,119856431841313),(326,123709286916241),(327,132505379938449),(328,132506252378321),(329,132503232192680),(332,1008923428546789520),(335,1139547611030061237),(339,517970588104056911),(340,8855419053355559501905),(343,120410819158130),(344,120410953375858),(348,9335174021863693795442),(357,10200956942),(359,409872651033772054),(360,4243246582943812157466),(362,188022327492630),(363,188022327394326),(364,118211392749703),(365,235851083202582),(383,16711778457),(384,76473745564587181741637746),(388,123708950945945),(389,172631043547185),(390,495446542653210650),(391,1558296054712582170),(396,123617277259590345895084064),(397,495429497873760281),(400,16174415905),(402,1121520566727778418),(404,1080983765725872153),(407,1135030266030686301),(413,76473745650158324044890312),(418,60478978670614),(420,1121528813870227632),(421,1950152100898144278),(425,193520556802080),(426,15385147570105860448316),(427,157244793299031),(430,1932107468168159302),(432,990912328840626290),(433,13577348635934797389872),(434,15101165592),(439,60475287191566),(441,119857237147681),(444,7504798598752878630140239046606888),(445,108211921663784335138676774),(447,517963990765600793),(450,1950127365845942294),(451,136904298963101),(461,27447746566),(466,175930249510944),(468,1135039612819579085),(469,136905372598441),(470,1121528813467689120),(473,37783101318056363772248104),(474,76473745654661374050680946),(477,5838929949),(478,76171514199764860964839538),(480,1135039612819472588),(485,309519166071363266107903713312),(491,1134967585747197984),(494,13577312605488242360368),(497,8523364152535823220878),(499,1121528813870309583),(502,170432020537382),(503,63228026216480),(507,1139547610090717298),(508,9335174021863828021362),(510,1139544860908748956),(513,8486511193480005083168),(514,68727195156512),(515,4612231016112089432136),(516,75264524642054434038972448),(518,1288149350664634390),(519,1085491220019650705),(520,1752057487357558801),(521,136905641074802),(522,136905640812658),(525,9335174025161289031864),(527,1761313),(528,270246766115504150),(529,436899745416740896),(534,206716307144760),(535,10552672637123050528800),(540,15100198935),(541,1711436585663037500),(543,1711436585126035516),(549,1585335794821455904),(551,37783396497502685985865832),(552,170432020283414),(553,9664602161),(555,66528037625912),(557,175925887369248),(558,62128917176352),(562,13651153631026661179442),(563,9335038907277064642675),(564,213308745809960),(565,220455571390504),(566,222652312666118),(570,175925618802717),(571,1085491219884884001),(572,3547451),(573,3383406),(574,131956832059503),(575,3449113),(576,5050914270236012560763188234420250),(577,3383583),(580,3514655),(581,1585329197751205905),(582,68727060938769),(584,3539054),(585,1040449725315334286),(587,1139547610090455154),(590,234211372765085706),(591,198182024312340486),(592,222104301953034),(595,3383607),(599,3547447),(600,3383611),(604,136349643374625),(605,175930249510960),(610,3547457),(618,3514703),(622,113259361976353),(623,3383639),(624,562999984958734358),(626,3514711),(629,127007486173294),(631,3514715),(632,1121528813870309552),(633,3763315956463528132614),(634,157236001505306),(636,4026744857),(641,563010433071144992),(643,3449191),(644,270242368068960270),(646,1085491219147604110),(650,16174710961),(651,3416435),(652,3449203),(656,1139547609016713330),(657,7382687814),(659,224857711607857),(660,76171477306276165937881288),(665,60479649579064),(668,3440750),(670,126453501706273),(672,8486488679886492393677),(687,14362542103),(700,193520556703776),(701,136349911810081),(712,119861129461783),(713,9187564042676491477199),(726,8486515701484189466785),(731,103371644061172647355605014),(741,626464155262985147792593518614),(742,14228791499),(745,68726859104288),(746,3506286),(748,113813212446865),(754,23623114832),(755,1693419988130340967),(756,126458467762203),(760,60479649742880),(761,66528239034471),(763,9187564043225508986995),(765,3547423),(770,157236269940750),(771,157236673077262),(772,15033565217),(778,1017933926604423282),(779,3514721),(781,170430141235250),(782,2580767),(787,986406530055225478),(789,139103322218696),(791,16711950422),(792,1013430876330262681),(794,2629943),(798,8523382168583667310797),(799,47833453690906),(801,139103053766856),(803,3416445),(805,60479246696470),(807,8486466158589753491595),(808,16912711741),(809,562999984958734350),(810,436893146467745814),(811,8855477611153751400601),(812,16107036775),(818,1135039612819210412),(820,138554640228553),(824,113812741693455),(825,990912328974811250),(828,136905372737745),(831,132505379938511),(833,1139531116342493384),(837,172631043571738),(838,1139547061341700269),(839,9298086821201158496334),(840,1139547609218121885),(841,1040445326866129038),(842,1139547609620996210),(844,16107815023),(845,94909679841768689114169404),(850,16711950540),(854,1139544862251253964),(855,1085491219147604166),(857,117661570228358),(858,1139547611097522401),(863,986406529988247702),(865,15101165721),(866,563013179098267670),(867,60477166518304),(870,1121528813467541680),(872,1121528813870252208),(876,226507784323104),(882,60479246696462),(884,1085495068646301872),(885,1085491219147604103),(886,123708816728209),(888,26105569286),(889,1139547609687761010),(892,1139547610493157490),(893,21475328025),(895,1139544861982859464),(896,1121528814205984976),(902,9298280541963484373200),(903,9335174000970690699378),(905,9335137985368885264541),(910,139103053611165),(914,1139547609687883890),(916,60476898017312),(917,76473745654662473360932978),(920,130306826453197),(921,16711868620),(922,1121523315976560841),(923,175930249445408),(924,139100905865373),(925,63229300916250),(927,60479246696473),(930,1035945575999725770),(931,139104597410001),(932,157236001505294),(933,36272091640008665385730100),(936,1135039612819472587),(938,9298280541962209190092),(939,157236270391328),(941,56630687948822),(942,1139531664151781490),(943,563012632094400526),(944,119856968712215),(947,1139544860841803964),(948,14631428297),(949,139104932864221),(950,1139547610023592096),(952,132506722214088),(953,119860592492571),(954,9335174030110165172429),(957,8265123213310912364576),(959,15436726383),(961,127558852821161),(962,123705595469969),(965,1878069771338743868),(967,123159731503161),(972,5050916749743348250800121921994896),(976,170432020283430),(977,1135039611141693582),(978,1121528813870399654),(980,1859699),(981,22951944274),(984,139103321661585),(985,1135039612752502985),(988,1139547610761887925),(989,16108011631),(990,4612181467718820167712),(991,136904701657257),(992,123708951314577),(997,123159665287320),(999,139102986330258),(1002,170430141235238),(1006,126454038577185),(1007,1121530463808970936),(1008,8486515704233438339277),(1010,4543804506497413293108400376414352),(1012,9187491979584492658842),(1014,1121528813467697312),(1020,234211372563652614),(1022,1121520016166199441),(1023,1139543212782420168),(1024,1785883),(1027,10201260055),(1028,1245241),(1029,139104933027954),(1033,1278013),(1035,1753111),(1040,138553095626845),(1041,9335174030110903369933),(1042,136354072559643),(1044,131956025983003),(1045,138553095847963),(1047,113259898847265),(1048,9335137995266167857359),(1050,235847391854606),(1053,1835041),(1054,1277985),(1056,175930250043424),(1059,136904298438801),(1060,1121528813870391469),(1065,1540287703248683087),(1066,16711868440)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2334977,get4 s2334977 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2334977 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x1754244821500e1 0xc0078001006a 0x1e8c294850c8003 0xf43614019850a) (w 0xabc246854b051a 0xce406583150b12 0x165a01ac56f0aba 0xcc000403d840e)) (q (w 0xce12685968003 0x3c000801d0efd 0x6340b2401d8006 0x165c2d4859f010e) (w 0x16b200ec00f003a 0xddc418864f043a 0x1dfc14287690252 0x4001801d012e))) (q (q (w 0x400187ba803b 0x762e185c1003a 0x2024c0930099 0x85a026c0030efe) (w 0x172c2168161053a 0x15dc29580a30eba 0x1941dd834b063a 0x19c0c68597010e)) (q (w 0xdc1b2404f86fa 0x16a403385970fc2 0xdf43468123009e 0x42e0804d003e) (w 0x1eec007801d0006 0x762e180030002 0x16a44208355097d 0x6c400785c10b3e)))) (q (q (q (w 0x6343294037803a 0x17042cf80190082 0x7421a804d006e 0x400187bb0006) (w 0x1260248420806f 0x21040c68597010e 0x17041be85a900ce 0xdc00e81b10006)) (q (w 0x19c019404d801e 0x17043bf80190082 0x3c001804d06fa 0x740d884350002) (w 0xc00087bb006e 0x1dca00cc83b001f 0x13942cb80b90b6e 0x163200ec41f0baa))) (q (q (w 0x165c2dc85a3054e 0xc2d94033883e 0x13620085f2806f 0x15842d087b10b4a) (w 0xa9c027c47704fe 0x107c0698597006e 0xc00780190066 0xe5c0a5844e80bf)) (q (w 0x1a3c2c78465064e 0x1ec415180af0b12 0x13742c085850112 0x74019805f105e) (w 0x11ec29280190b2e 0x3c20f85390a32 0x134415401d8006 0x9fc2b085a10f62))))) (q (q (q (q (w 0x17a441280a108ee 0x3c001801901a6 0x15ec18484b88067 0x15d43c287dc809b) (w 0x37202fc0cd0a7a 0xc740638631014a 0x13c20f8597015e 0x74019804d00be)) (q (w 0x6400780d30006 0x2241e38016803b 0xce06980cd08fa 0xcc29e80ef0fb9) (w 0x15a41438246809b 0xc82027c0c702e2 0xf0c02785bd01de 0x6400e8033009a))) (q (q (w 0x7600780d30006 0x115c21b81c306c5 0x1a4128405f8bce 0x1d6c10780bb010a) (w 0x14e428385d509aa 0x18e20f8597054a 0x82c03187450111 0x103c18e830d061e)) (q (w 0x13bc41e8321052e 0xf72031c41f0baa 0xddc13084570386 0x170c1cb80c7069a) (w 0x11ec289883d0342 0xdc2e080a100c6 0xc007801d0032 0x101c0ec852280cb)))) (q (q (q (w 0x1494289859700be 0x1942de841f08f6 0x742e080a100c6 0xc00780370032) (w 0x3c41e80d3027a 0x32c2de401d8032 0xcc02683c3009e 0xc41e8019003a)) (q (w 0x214a00ec00f01a6 0x94c1058313053a 0x165c0ee82d70176 0xce42ea84e5083e) (w 0x3342bb80370b0e 0x29400e800f0032 0x33400c85770672 0x1eea00cc01d001e))) (q (q (w 0x16a42bb8339027e 0x33406d801d0032 0x9a2007c00f0006 0x16c42c785591056) (w 0xd240a085d30033 0x76102829903aa 0xce00782e3051d 0x8bc08a87b90525)) (q (w 0x1ccc1a488230772 0x1b4201bc00f0f4a 0xdc00e804d8272 0x3c3d487a503e6) (w 0xde0a986d0803b 0xcbc32884230b51 0x3c01b801c809f 0x1ea400e81f30066)))))) (q (q (q (q (q (w 0x1dc4035401d801e 0x208c026811b0266 0xe7c37c81350da2 0x1d1c10287fe8067) (w 0xce40580330532 0x12fc19786510f15 0x6140b984bb016e 0x13620a81750866)) (q (w 0x1340de8073009d 0x50411b870d01e6 0x74c38083b10da2 0x1361cf80330782) (w 0x13e20a81990865 0x13402783ab01f5 0xcc1cf81350032 0x50439b404d801e))) (q (q (w 0x7542808349098a 0x16a433480190bca 0xcc02682610532 0x3a00cc00f003a) (w 0x1aca019c019006e 0x148408b87cf000a 0x6140a08728800b 0xb0c2198005077a)) (q (w 0xa3c20982e30592 0xe7c00e80190066 0x98c2c44005801e 0x11a00cc2a91052) (w 0x7608286e50016 0xaa400c873f04e1 0x1400782f10ef6 0x165c043820c8033)))) (q (q (q (w 0x742d540198032 0x642f885830b36 0x5240e54019800a 0xbc405f8568803b) (w 0x13e42ae40338902 0x37c39282f10352 0x2840198267007a 0xce2d485f10552)) (q (w 0x161c13385030b8d 0x62400e40378552 0xf602580c2803b 0xcc01b87bd0b85) (w 0x3c00280190b3e 0x164408740058b52 0x11b40d684a08033 0x27c39d868b0102))) (q (q (w 0x192c372800b0b0e 0x11e42ea84890142 0xf5a005c59f0922 0xce1be80df07f2) (w 0x175424482b9085d 0xdf401985970a06 0x44c17885608067 0x165a01bc3b50b4a)) (q (w 0xcc2c080370032 0x2c019859e8033 0x165a002c005001e 0x1dec325808705e2) (w 0x1600780050b36 0x1ea43d2813909e1 0x2e00785f7001e 0x179432182610ee9))))) (q (q (q (q (w 0x11ec27b82ed0e66 0xcc20185968067 0x2e00780050016 0x2c019c4050b85) (w 0x161c22e85bc8017 0x53c3cc400b8016 0x1ccc1d487310ce6 0xbb434a82b1073e)) (q (w 0x16f4023824e806f 0xac42ea8489007a 0x2c00280370b0e 0x54c1de403d801e) (w 0xf400a8596808f 0x4342794015800a 0x49c011849e807b 0x20439d80b30182))) (q (q (w 0xf40c140238106 0xf60af84510136 0x13ac1b786710be1 0x10430287608097) (w 0x21c2cb849305e2 0xb8c1f1404d80ea 0x4c0fb81d480bf 0x1344108829d055e)) (q (w 0x24c1cd8317062a 0x21c21c40138476 0x844117867280c7 0x1b41fb40658c7a) (w 0x343fc4069892e 0x1ae3a483ed09ea 0x61c18580e3035a 0x11e425785fb0076)))) (q (q (q (w 0x1b601d81890922 0x1a940b886ed1079 0x1bc4011407185fa 0x4ac0d5808308d2) (w 0x17ec29987290242 0xe1c05240238922 0x18741194073907a 0x185c22540778eae)) (q (w 0x21c3ad4079896e 0xc6c37d407d8b76 0x11ec25e856d0316 0x71c31a861a8103) (w 0x21604381b28107 0x5e008875b002d 0x12bc363810b0e51 0xde2044c15f0922))) (q (q (w 0xc8c204408b803a 0x26e0e8833a812f 0x1a0a04fc1ed0e65 0xcc39981cf0422) (w 0x3c3dd809f0c4e 0x1540f3409f803e 0x9740fa841a80ab 0x1d2430d8041030a)) (q (w 0x75410280550b2e 0x12bc2fd84670136 0x27c00787bb0922 0x1eec019405582be) (w 0x2c2d4405580aa 0xb4202ac0550f76 0x74011859f0142 0x16a43dd847b097a))))))) (q (q (q (q (q (q (w 0x7641d80550b7a 0x1eec007806d0c5d 0x1ac2cb4055803a 0x154003801c80d7) (w 0x274006803c803b 0xfb4043874909ea 0xf610585d8801b 0x15a4028848b0a8d)) (q (w 0x7a432b805f0f1e 0x154005878e80ab 0x2240c5847b09ee 0x7400187a90702) (w 0x3600685968017 0x124425785fb0016 0x32005c01d0702 0x124425785fb05d2))) (q (q (w 0x741c080030016 0xe001801c8017 0x195c02f80410595 0x363d486990e6a) (w 0x6b428b84bd0115 0x20c25484a70356 0x154a020c15f0c36 0xa8c07c82cf007a)) (q (w 0x1a6421a84670b3e 0x342cb8087084e 0x2c00e815f0006 0x62c17f8566807b) (w 0x10d41c08041007a 0xc0068597084e 0x16f4005801d02be 0x1060c5837e807b)))) (q (q (q (w 0x80a012c0250079 0x139c280803f0486 0x241c2831900ba 0x20c0c481870b52) (w 0x159a01ec15f0362 0x7c2de803d0612 0x21403b85770b3e 0x340978597010e)) (q (w 0xe043d4800f020e 0x942e18699003a 0x20ec005c00b02be 0x35c4238558801b) (w 0x1c4001401d81ca 0x159a001c00b001a 0x5ac14f400b85fa 0x36001849700d2))) (q (q (w 0x1ab4221822b0bb1 0x9602886930e3a 0x4842cb86950099 0x341be80030076) (w 0x1ce201ec4910bf6 0x61437c870f074e 0x130c30b80d8807f 0x154c229803f0396)) (q (w 0x341be880b004a 0x1a6400a40258006 0xbc440b804a802b 0x4401e818b0ab6) (w 0x195201ec00d06fa 0x120c25e845b07a2 0xbc42cb808709ea 0x2540d784f90ace))))) (q (q (q (q (w 0x54012803d0aee 0x16a4007800d06fa 0x32200ac83b0b7a 0x542e1402585ee) (w 0x19c03e8596807b 0x76c1c4403f8b1e 0xecc1e985b30202 0x92c195849d02ba)) (q (w 0x124423c811d028a 0x6c42e985390a0e 0x12f41d28189030e 0x5dc1bd404b88f6) (w 0x9c1e985050b66 0x11e4025824b0a4e 0x174c29c85070922 0x12f41d281870362))) (q (q (w 0x1eec01e85bd08f6 0x9e00784270006 0x109c12583d50be1 0x1b1c0c385bd0ba6) (w 0xf40d8800f0006 0x1ec270859e8097 0x1ccc2b380650316 0xe92026c69905e2)) (q (w 0x1042024c1b10092 0x154c284826f03de 0x1a640d8802508a6 0x12c0268597010e) (w 0xc0078027007a 0x120c1e586d8804b 0x1460d883571042 0x942b3818b0091)))) (q (q (q (w 0x165c00a808700a2 0x9c01e804b009a 0x16a42de8003001e 0x200431f40159076) (w 0x3ec18b820903ae 0x1bcc1be875d015a 0x67c14e8344804b 0x5bc0ba87c10a42)) (q (w 0x1db401283fd01e2 0x1bfc11a82310456 0x1a942cb855f0c56 0x202c17482f905fa) (w 0x54001800f001a 0x3c17e8014801b 0x2040898566804b 0x4a012c00d004a))) (q (q (w 0x12f4022859f09be 0x1bec27c850909c2 0x159c22985530316 0x170c0d886590d32) (w 0x13e404987e88027 0x6d400985690652 0x170c0d882f90ffa 0xba42cb808705fa)) (q (w 0x3400780250d32 0x2aa001c003002a 0x21c17e80031012 0x3400a82e90b2e) (w 0x1c00a4003801e 0x1ccc18040038006 0x5a40b5816f046a 0xed2006c49700d2)))))) (q (q (q (q (q (w 0x16a2009c3e70d2a 0x1e8404480ff0046 0x1aa00ac491095e 0x159c07181ad05e2) (w 0x11e425785fb0616 0x6240c581870922 0xdf4006800f002a 0x6143ef4015801e)) (q (w 0x3ec07e841d0f42 0x2643d487bf071e 0x5042784023873e 0x9601d87290b2e) (w 0xe7c01186f9030a 0xc24884af002a 0x21542cb4015801e 0x57c228861b00f6))) (q (q (w 0x165c017859e804f 0x15c02d80c10c0e 0xd4c2bc81cb0446 0x129c2448617097a) (w 0xc42a98027095a 0x3c1be800d0efe 0xfbc2cf40278006 0xbc417f859708ce)) (q (w 0x34013818b0ace 0x3c1be85a90efe 0xd742b0400d802a 0x165c0118155095a) (w 0x1dc43dc83b90e66 0x8040c281990ece 0x3ec20e81750fbe 0x1ea41c6878303ae)))) (q (q (q (w 0xc007839f0132 0xb0c3b8872a802b 0x55c07e85210266 0x1be40c2861b0faa) (w 0x8e0098597073e 0xb5c1a981810af1 0x139430b87570f56 0xeec01184ad0912)) (q (w 0x16a40c28435010e 0x5437c80130b2e 0x3c001800d073e 0x1b343488712801b) (w 0x11d40d481410aee 0x3400186c70e52 0x4e007847b097a 0x159c07180cb1025))) (q (q (w 0x62c24884790616 0x4e009800d0006 0x167c2cb80410acd 0x1dfc2c982e905fa) (w 0x3400780030026 0x125c0b780688027 0x3c1be80130ed6 0xc00686b5001a)) (q (w 0x1c41d800d801e 0x360198007801a 0x24c00f86270d7d 0x165c345859f05b2) (w 0x1d404384b10466 0x1dfc1d286c5097a 0x57c00385c30362 0x120c016826e8027))))) (q (q (q (q (w 0x1cdc0d184bd013a 0x10c41a40158362 0xc2c04684b7013a 0xc40098553002a) (w 0x1dfc00385c30006 0x4e41d800d0b52 0x8cc42383ad06e5 0xc007801d0642)) (q (w 0x1c24884790026 0x560af800d018e 0x164c2cf80770c5d 0x57c00385c3001e) (w 0xc00980150efe 0x543bf80310642 0xcac20540138006 0xec428e843f0876))) (q (q (w 0x5040a183e908d6 0x109c23d852f01c6 0x15040438020802b 0xbfc13d82f10b2e) (w 0x6200ec003000e 0x16c4040801d007e 0x3c009837d000e 0xbc400d40198006)) (q (w 0x73c13d83e90456 0x542b1401b85fe 0x151c13986150cfe 0x6240c380310036) (w 0xe40308596802b 0xdf400a800500ce 0x50408980130006 0x5e405080930ba6)))) (q (q (q (w 0x11ec25e83a50362 0x15f2002c00f0032 0x158200ac0810196 0x165a00cc5930036) (w 0x18c0338035002e 0x44009837d0006 0x24c2e981410226 0x12f41d281b102f2)) (q (w 0x8fc2b8401788f6 0x5040508019002e 0x44c2e983a502f2 0xc00880150362) (w 0x3c003847b097a 0x1c2e14005800a 0x19fc2a087548023 0x44089800a802b))) (q (q (w 0x20ec00240018002 0x4412480048023 0xc9400a40058006 0xdf4003800300ce) (w 0x3c002877f0026 0x1274021875e8023 0x6940148125028e 0x1e411980a102b2)) (q (w 0x154c008859f1042 0x1c2e181b10792 0x143bf80310026 0x13e400540118006) (w 0x16a42c9859f0142 0x170c0d8877f0022 0x3c0018005000e 0x39c03985a88017)))))))) (q (q (q (q (w 0x1dfc00780310016 0x1822002c003000a 0x3420f81f30162 0xc00780050f52) (w 0x1401280028017 0x14541a4400d801e 0x19a4209841503aa 0x1c00681850fbe)) (q (w 0x2c0028003001e 0x340238608801b 0xc00280070016 0x6000800b801e) (w 0x31c3f686790e19 0x1c007800b0002 0x12b2000c003000a 0x3f404383ed05b6))) (q (q (w 0x1ea41c681d70f4a 0x3c1f38597073e 0x1f2a005c003000a 0xeac1e080fb009e) (w 0x1f92006c39f026a 0xac0de819b01ee 0x3c00280070006 0x1a6c206401181e6)) (q (w 0x71c25e84830962 0x201c0c280110ca2 0xbdc16682c30fbe 0x9ec33f84130592) (w 0xc42cb800b001a 0xc007800707ce 0x21540f9400b800a 0x1400787a9025e)))) (q (q (q (w 0x4600385c30006 0x21c13085cd0261 0xdc1b08597001a 0x10242cf831d0022) (w 0x2c2e185a9012e 0x3c00280070006 0x24c31f400b9076 0x3ec004817500de)) (q (w 0x2441d580f100a6 0x31c11b83e70b2e 0x143402c82fd0dd6 0x75c374870d06ee) (w 0xa141cf87510d5e 0x1400180070016 0xba40f94009801e 0x7ec3a5400d8f52))) (q (q (w 0x10ec04782d7057e 0x137c323847f05aa 0x1cdc25e84bf0982 0x62c03f80c70362) (w 0x58c1d885970ace 0xddc10f82e905fa 0x5040dc87010e1a 0xbcc332829103aa)) (q (w 0x242e1800d1092 0x109c1cf800b0f66 0x1c0028001001e 0x6) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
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
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h53 h59 h61 h95 h108 h117
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u44 := (R u108 Z2223 108)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4007 u53 53) u117 117)
  have u81 := (R (R Z4008 u53 53) u117 117)
  have u87 := (R (R (R Z4029 u23 23) u53 53) u117 117)
  have u33 := (R (R Z4093 u53 53) u117 117)
  have u97 := (R (R Z4094 u53 53) u117 117)
  have u50 := (R (R Z4143 u53 53) u117 117)
  have u114 := (R (R Z4144 u53 53) u117 117)
  have u96 := (R u127 (R u95 (R u87 Z1588 87) 95) 127)
  have u93 := (R u127 (R u95 (R u87 Z1594 87) 95) 127)
  have u91 := (R u127 (R u95 (R u87 Z1597 87) 95) 127)
  have u79 := (R u127 (R u95 (R u87 Z1599 87) 95) 127)
  have u15 := (R (R (R Z3976 u53 53) u79 79) u117 117)
  have u27 := (R (R (R Z4045 u53 53) u91 91) u117 117)
  have u29 := (R (R (R Z4060 u53 53) u93 93) u117 117)
  have u32 := (R (R (R Z4074 u53 53) u96 96) u117 117)
  have good : Claims4 f s2334977 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u108 (R u98 Z1827 98) 108),Z2966,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u27 (R u15 Z524 15) 27),Z2043,Z3452,(R u27 (R u15 Z524 15) 27)⟩,⟨(R u27 Z937 27),(R u108 Z2271 108),Z3764,(R u27 Z937 27)⟩,⟨(R (R (R u27 Z1366 27) u31 31) u59 59),Z2594,Z4104,(R (R (R u27 Z1366 27) u31 31) u59 59)⟩⟩,⟨⟨(R u1 Z205 1),(R u34 Z1911 34),(R Z3013 u114 114),(R u1 Z205 1)⟩,⟨(R u29 (R u15 Z634 15) 29),Z2070,Z3524,(R u29 (R u15 Z634 15) 29)⟩,⟨(R (R (R Z1046 u17 17) u23 23) u53 53),Z2331,Z3849,(R (R (R Z1046 u17 17) u23 23) u53 53)⟩,⟨(R (R (R u29 Z1469 29) u31 31) u61 61),Z2679,Z4129,(R (R (R u29 Z1469 29) u31 31) u61 61)⟩⟩,⟨⟨Z300,Z1964,Z3223,Z300⟩,⟨(R (R u15 Z748 15) u31 31),(R u34 Z2134 34),Z3616,(R (R u15 Z748 15) u31 31)⟩,⟨Z1182,Z2364,Z3884,Z1182⟩,⟨(R u32 Z1618 32),(R (R Z2804 u114 114) u117 117),(R (R Z4160 u53 53) u117 117),(R u32 Z1618 32)⟩⟩,⟨⟨(R u1 Z424 1),Z2011,(R u63 (R u32 Z3274 32) 63),(R u1 Z424 1)⟩,⟨(R u32 Z791 32),(R u108 Z2250 108),Z3718,(R u32 Z791 32)⟩,⟨(R (R (R Z1282 u81 81) u91 91) u93 93),(R u63 (R u15 Z2398 15) 63),Z3930,(R (R (R Z1282 u81 81) u91 91) u93 93)⟩,⟨(R Z1769 u33 33),Z2901,(R Z1769 u33 33),(R Z1769 u33 33)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u108 (R u98 Z1839 98) 108),Z2978,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z542,Z2047,Z3465,Z542⟩,⟨(R (R Z967 u81 81) u91 91),Z2281,Z3794,(R (R Z967 u81 81) u91 91)⟩,⟨(R u32 (R u27 Z1399 27) 32),(R Z2619 u59 59),Z4110,(R u32 (R u27 Z1399 27) 32)⟩⟩,⟨⟨(R u1 Z213 1),(R u98 Z1936 98),(R (R Z3092 u44 44) u59 59),(R u1 Z213 1)⟩,⟨(R (R Z670 u79 79) u93 93),(R Z2088 u33 33),Z3574,(R (R Z670 u79 79) u93 93)⟩,⟨(R u18 Z1083 18),Z2339,Z3861,(R u18 Z1083 18)⟩,⟨Z1500,Z2690,(R (R Z4136 u53 53) u117 117),Z1500⟩⟩,⟨⟨(R u15 Z315 15),Z1974,(R (R Z3227 u125 125) u128 128),(R u15 Z315 15)⟩,⟨(R u15 Z778 15),(R u108 (R u98 Z2154 98) 108),Z3632,(R u15 Z778 15)⟩,⟨(R u32 Z1200 32),Z2369,Z3896,(R u32 Z1200 32)⟩,⟨(R u32 (R Z1630 u31 31) 32),Z2859,Z4167,(R u32 (R Z1630 u31 31) 32)⟩⟩,⟨⟨(R u65 Z449 65),Z2020,Z3321,(R u65 Z449 65)⟩,⟨Z814,(R u108 Z2255 108),Z3733,Z814⟩,⟨(R u82 Z1316 82),Z2435,Z3936,(R u82 Z1316 82)⟩,⟨Z1780,(R (R Z2909 u119 119) u128 128),Z1780,Z1780⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1880,Z2992,(R u1 Z102 1)⟩,⟨(R u108 Z606 108),Z2054,Z3491,(R u108 Z606 108)⟩,⟨(R u18 Z981 18),(R Z2302 u61 61),Z3817,(R u18 Z981 18)⟩,⟨(R u32 Z1406 32),(R (R Z2645 u119 119) u123 123),Z4114,(R u32 Z1406 32)⟩⟩,⟨⟨(R u65 Z232 65),(R u98 Z1943 98),(R u108 Z3111 108),(R u65 Z232 65)⟩,⟨Z720,Z2102,Z3589,Z720⟩,⟨(R u82 Z1109 82),Z2354,Z3874,(R u82 Z1109 82)⟩,⟨(R u32 (R u29 Z1504 29) 32),Z2753,Z4140,(R u32 (R u29 Z1504 29) 32)⟩⟩,⟨⟨(R u87 Z336 87),Z1983,(R u63 Z3265 63),(R u87 Z336 87)⟩,⟨(R u15 Z782 15),Z2170,Z3651,(R u15 Z782 15)⟩,⟨(R u87 Z1215 87),Z2375,Z3912,(R u87 Z1215 87)⟩,⟨(R u98 Z1736 98),Z2869,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩,⟨⟨Z498,Z2028,Z3328,Z498⟩,⟨(R (R Z824 u79 79) u96 96),(R u108 Z2259 108),Z3741,(R (R Z824 u79 79) u96 96)⟩,⟨(R u82 Z1325 82),(R Z2460 u44 44),Z3951,(R u82 Z1325 82)⟩,⟨Z1792,(R (R Z2934 u59 59) u61 61),Z1792,Z1792⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z1899 u97 97) u117 117),Z2998,(R u65 Z126 65)⟩,⟨(R u29 Z628 29),Z2059,Z3498,(R u29 Z628 29)⟩,⟨(R u82 Z1000 82),(R Z2327 u125 125),Z3837,(R u82 Z1000 82)⟩,⟨Z1436,Z2664,Z4120,Z1436⟩⟩,⟨⟨(R u65 Z239 65),Z1955,Z3196,(R u65 Z239 65)⟩,⟨(R u15 Z725 15),(R Z2112 u97 97),Z3596,(R u15 Z725 15)⟩,⟨(R u95 (R u87 Z1160 87) 95),Z2359,Z3880,(R u95 (R u87 Z1160 87) 95)⟩,⟨Z1546,Z2793,Z4156,Z1546⟩⟩,⟨⟨Z387,(R (R Z2005 u111 111) u119 119),(R u63 Z3270 63),Z387⟩,⟨(R u15 Z786 15),(R Z2196 u59 59),Z3689,(R u15 Z786 15)⟩,⟨(R u29 (R u27 Z1236 27) 29),(R u63 Z2390 63),Z3917,(R u29 (R u27 Z1236 27) 29)⟩,⟨Z1754,Z2881,Z1754,Z1754⟩⟩,⟨⟨(R u15 Z517 15),Z2039,Z3339,(R u15 Z517 15)⟩,⟨(R u82 Z910 82),(R u108 Z2266 108),Z3759,(R u82 Z910 82)⟩,⟨(R u27 Z1344 27),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3957,(R u27 Z1344 27)⟩,⟨(R u34 Z1800 34),(R (R Z2960 u123 123) u125 125),(R u34 Z1800 34),(R u34 Z1800 34)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u98 Z1828 98),Z2968,(R u65 Z24 65)⟩,⟨(R u27 (R u15 Z529 15) 27),Z2044,Z3460,(R u27 (R u15 Z529 15) 27)⟩,⟨(R (R Z940 u17 17) u23 23),(R u108 Z2273 108),Z3765,(R (R Z940 u17 17) u23 23)⟩,⟨(R (R (R u27 Z1367 27) u31 31) u59 59),Z2601,Z4105,(R (R (R u27 Z1367 27) u31 31) u59 59)⟩⟩,⟨⟨(R u1 Z206 1),(R u34 Z1916 34),(R Z3015 u114 114),(R u1 Z206 1)⟩,⟨Z651,Z2076,Z3525,Z651⟩,⟨(R (R (R Z1074 u81 81) u93 93) u117 117),Z2332,Z3854,(R (R (R Z1074 u81 81) u93 93) u117 117)⟩,⟨(R (R (R u29 Z1470 29) u31 31) u61 61),Z2680,Z4131,(R (R (R u29 Z1470 29) u31 31) u61 61)⟩⟩,⟨⟨(R u15 Z302 15),Z1965,(R (R Z3224 u125 125) u128 128),(R u15 Z302 15)⟩,⟨(R (R u15 Z749 15) u31 31),(R u108 (R u98 Z2145 98) 108),Z3618,(R (R u15 Z749 15) u31 31)⟩,⟨(R u32 Z1196 32),Z2365,Z3885,(R u32 Z1196 32)⟩,⟨(R u32 Z1623 32),(R u63 Z2811 63),(R (R Z4161 u53 53) u117 117),(R u32 Z1623 32)⟩⟩,⟨⟨(R u65 Z437 65),Z2013,Z3317,(R u65 Z437 65)⟩,⟨(R u32 Z793 32),(R u108 Z2252 108),Z3719,(R u32 Z793 32)⟩,⟨Z1288,(R u63 Z2399 63),Z3931,Z1288⟩,⟨Z1777,Z2904,Z1777,Z1777⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1852,(R Z2989 u50 50),(R u1 Z99 1)⟩,⟨Z547,Z2051,Z3467,Z547⟩,⟨(R u18 Z971 18),Z2283,Z3799,(R u18 Z971 18)⟩,⟨(R u32 (R u27 Z1400 27) 32),Z2630,Z4111,(R u32 (R u27 Z1400 27) 32)⟩⟩,⟨⟨(R u65 Z225 65),(R u98 Z1937 98),(R Z3093 u59 59),(R u65 Z225 65)⟩,⟨Z695,Z2091,Z3575,Z695⟩,⟨(R u18 Z1087 18),Z2341,Z3864,(R u18 Z1087 18)⟩,⟨(R u32 (R u29 Z1501 29) 32),Z2691,Z4137,(R u32 (R u29 Z1501 29) 32)⟩⟩,⟨⟨(R u15 Z318 15),Z1977,(R Z3229 u128 128),(R u15 Z318 15)⟩,⟨(R u15 Z779 15),(R u108 (R u98 Z2157 98) 108),Z3635,(R u15 Z779 15)⟩,⟨(R u32 Z1202 32),Z2370,Z3906,(R u32 Z1202 32)⟩,⟨(R u32 (R Z1631 u31 31) 32),Z2863,(R u32 (R Z1631 u31 31) 32),(R u32 (R Z1631 u31 31) 32)⟩⟩,⟨⟨(R u65 Z450 65),Z2021,Z3324,(R u65 Z450 65)⟩,⟨Z816,(R u108 Z2256 108),Z3735,Z816⟩,⟨(R u82 Z1319 82),(R Z2456 u44 44),Z3938,(R u82 Z1319 82)⟩,⟨Z1789,(R (R Z2910 u119 119) u128 128),Z1789,Z1789⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1882,Z2994,(R u1 Z103 1)⟩,⟨Z618,Z2055,Z3493,Z618⟩,⟨(R u18 Z983 18),(R (R Z2323 u111 111) u125 125),Z3826,(R u18 Z983 18)⟩,⟨(R u32 Z1407 32),(R (R Z2646 u119 119) u123 123),Z4115,(R u32 Z1407 32)⟩⟩,⟨⟨(R u65 Z233 65),(R u98 Z1944 98),(R (R Z3119 u123 123) u128 128),(R u65 Z233 65)⟩,⟨Z721,Z2103,Z3591,Z721⟩,⟨(R u82 Z1113 82),Z2356,Z3875,(R u82 Z1113 82)⟩,⟨(R u29 Z1510 29),Z2767,(R (R Z4153 u53 53) u117 117),(R u29 Z1510 29)⟩⟩,⟨⟨(R u87 Z342 87),Z1984,(R u63 Z3267 63),(R u87 Z342 87)⟩,⟨(R u32 (R u15 Z783 15) 32),(R (R Z2191 u44 44) u59 59),Z3680,(R u32 (R u15 Z783 15) 32)⟩,⟨(R u87 Z1218 87),Z2377,(R (R Z3913 u53 53) u117 117),(R u87 Z1218 87)⟩,⟨(R u98 Z1739 98),Z2872,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩,⟨⟨(R Z509 u66 66),Z2029,Z3333,(R Z509 u66 66)⟩,⟨(R (R Z828 u79 79) u96 96),(R u108 Z2261 108),Z3745,(R (R Z828 u79 79) u96 96)⟩,⟨(R u82 Z1328 82),(R u108 Z2472 108),Z3952,(R u82 Z1328 82)⟩,⟨(R Z1794 u97 97),(R (R Z2935 u59 59) u61 61),(R Z1794 u97 97),(R Z1794 u97 97)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z1901 u97 97) u117 117),Z3003,(R u65 Z127 65)⟩,⟨(R u29 (R u15 Z630 15) 29),Z2063,Z3505,(R u29 (R u15 Z630 15) 29)⟩,⟨(R u82 Z1007 82),(R (R Z2328 u111 111) u125 125),Z3841,(R u82 Z1007 82)⟩,⟨(R (R Z1441 u91 91) u96 96),Z2665,Z4124,(R (R Z1441 u91 91) u96 96)⟩⟩,⟨⟨Z287,Z1958,(R Z3199 u61 61),Z287⟩,⟨(R u15 Z729 15),(R Z2114 u97 97),Z3613,(R u15 Z729 15)⟩,⟨(R u87 Z1161 87),Z2361,Z3881,(R u87 Z1161 87)⟩,⟨(R (R Z1547 u93 93) u96 96),Z2794,Z4157,(R (R Z1547 u93 93) u96 96)⟩⟩,⟨⟨Z405,(R (R Z2008 u111 111) u119 119),(R u63 (R u32 Z3271 32) 63),Z405⟩,⟨(R u32 (R u15 Z787 15) 32),(R u108 Z2198 108),Z3691,(R u32 (R u15 Z787 15) 32)⟩,⟨(R u29 Z1242 29),(R u63 (R u15 Z2392 15) 63),Z3918,(R u29 Z1242 29)⟩,⟨Z1756,Z2883,Z1756,Z1756⟩⟩,⟨⟨(R u27 (R u15 Z518 15) 27),Z2040,Z3341,(R u27 (R u15 Z518 15) 27)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u108 Z2267 108),Z3760,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u27 Z1355 27),(R (R (R (R Z2513 u17 17) u33 33) u50 50) u53 53),Z3959,(R u27 Z1355 27)⟩,⟨(R u34 Z1803 34),(R (R Z2961 u123 123) u125 125),(R u34 Z1803 34),(R u34 Z1803 34)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u108 (R u98 Z1836 98) 108),Z2969,(R u65 Z25 65)⟩,⟨(R u15 Z530 15),Z2045,Z3462,(R u15 Z530 15)⟩,⟨(R u87 Z950 87),(R u108 Z2275 108),Z3774,(R u87 Z950 87)⟩,⟨Z1394,(R Z2615 u59 59),Z4108,Z1394⟩⟩,⟨⟨(R u1 Z207 1),(R u34 Z1922 34),(R Z3017 u114 114),(R u1 Z207 1)⟩,⟨Z653,Z2077,Z3546,Z653⟩,⟨(R u18 Z1077 18),Z2333,Z3858,(R u18 Z1077 18)⟩,⟨(R (R (R u29 Z1471 29) u31 31) u61 61),Z2681,Z4132,(R (R (R u29 Z1471 29) u31 31) u61 61)⟩⟩,⟨⟨(R u15 Z305 15),Z1968,(R (R Z3225 u125 125) u128 128),(R u15 Z305 15)⟩,⟨(R (R u15 Z750 15) u31 31),(R u98 Z2148 98),Z3619,(R (R u15 Z750 15) u31 31)⟩,⟨(R u32 Z1197 32),Z2367,Z3886,(R u32 Z1197 32)⟩,⟨(R u32 (R Z1628 u31 31) 32),(R u63 Z2814 63),Z4163,(R u32 (R Z1628 u31 31) 32)⟩⟩,⟨⟨(R u65 Z443 65),Z2016,Z3318,(R u65 Z443 65)⟩,⟨(R u32 Z796 32),(R u108 Z2253 108),Z3722,(R u32 Z796 32)⟩,⟨(R u18 Z1297 18),(R u63 (R u15 Z2401 15) 63),Z3934,(R u18 Z1297 18)⟩,⟨Z1778,(R (R Z2906 u119 119) u128 128),Z1778,Z1778⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1854,(R Z2990 u50 50),(R u1 Z100 1)⟩,⟨(R (R Z559 u79 79) u91 91),Z2052,Z3488,(R (R Z559 u79 79) u91 91)⟩,⟨(R u18 Z972 18),(R Z2299 u61 61),Z3810,(R u18 Z972 18)⟩,⟨(R u32 (R u27 Z1401 27) 32),(R (R Z2641 u119 119) u123 123),Z4112,(R u32 (R u27 Z1401 27) 32)⟩⟩,⟨⟨(R u65 Z226 65),(R u98 Z1938 98),(R (R Z3094 u44 44) u59 59),(R u65 Z226 65)⟩,⟨Z700,Z2093,Z3578,Z700⟩,⟨(R u18 Z1089 18),Z2343,Z3866,(R u18 Z1089 18)⟩,⟨(R u32 (R u29 Z1502 29) 32),(R Z2697 u114 114),Z4138,(R u32 (R u29 Z1502 29) 32)⟩⟩,⟨⟨(R Z323 u23 23),Z1979,(R u63 Z3234 63),(R Z323 u23 23)⟩,⟨(R u32 (R u15 Z780 15) 32),(R u108 (R u98 Z2158 98) 108),Z3639,(R u32 (R u15 Z780 15) 32)⟩,⟨(R Z1205 u23 23),Z2371,Z3908,(R Z1205 u23 23)⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2865,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩⟩,⟨⟨(R u65 Z452 65),Z2025,Z3325,(R u65 Z452 65)⟩,⟨Z818,(R u108 Z2257 108),Z3737,Z818⟩,⟨(R u82 Z1322 82),(R Z2458 u44 44),Z3939,(R u82 Z1322 82)⟩,⟨Z1790,Z2912,Z1790,Z1790⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1887,Z2995,(R u1 Z104 1)⟩,⟨(R u29 (R u15 Z621 15) 29),Z2056,Z3495,(R u29 (R u15 Z621 15) 29)⟩,⟨(R u82 Z997 82),(R (R Z2325 u111 111) u125 125),Z3829,(R u82 Z997 82)⟩,⟨(R u32 Z1412 32),Z2647,Z4118,(R u32 Z1412 32)⟩⟩,⟨⟨(R u65 Z237 65),(R u98 Z1948 98),Z3177,(R u65 Z237 65)⟩,⟨Z722,Z2106,Z3593,Z722⟩,⟨(R u82 Z1115 82),Z2357,Z3876,(R u82 Z1115 82)⟩,⟨(R u32 Z1513 32),Z2768,Z4154,(R u32 Z1513 32)⟩⟩,⟨⟨(R u87 Z345 87),Z1991,(R u63 (R u32 Z3268 32) 63),(R u87 Z345 87)⟩,⟨(R u15 Z784 15),(R (R Z2193 u44 44) u59 59),Z3686,(R u15 Z784 15)⟩,⟨Z1224,(R u63 Z2385 63),Z3914,Z1224⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2875,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩⟩,⟨⟨Z512,Z2031,Z3335,Z512⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u108 Z2262 108),Z3756,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u82 Z1332 82),(R u108 Z2479 108),Z3955,(R u82 Z1332 82)⟩,⟨(R Z1796 u97 97),(R (R Z2938 u59 59) u61 61),(R Z1796 u97 97),(R Z1796 u97 97)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z1903 u97 97) u117 117),Z3004,(R u65 Z129 65)⟩,⟨(R u29 (R u15 Z632 15) 29),Z2064,Z3517,(R u29 (R u15 Z632 15) 29)⟩,⟨(R u82 Z1009 82),Z2329,Z3847,(R u82 Z1009 82)⟩,⟨(R u29 Z1453 29),(R Z2670 u50 50),Z4127,(R u29 Z1453 29)⟩⟩,⟨⟨Z288,Z1961,(R Z3200 u61 61),Z288⟩,⟨(R u15 Z735 15),(R u34 Z2122 34),Z3614,(R u15 Z735 15)⟩,⟨(R u95 (R u87 Z1163 87) 95),Z2362,Z3882,(R u95 (R u87 Z1163 87) 95)⟩,⟨(R (R Z1548 u93 93) u96 96),Z2795,(R (R Z4158 u53 53) u117 117),(R (R Z1548 u93 93) u96 96)⟩⟩,⟨⟨Z406,(R (R Z2009 u111 111) u119 119),(R u63 Z3272 63),Z406⟩,⟨(R u32 Z789 32),(R u108 Z2205 108),Z3703,(R u32 Z789 32)⟩,⟨(R u29 (R u27 Z1247 27) 29),(R u63 Z2394 63),Z3928,(R u29 (R u27 Z1247 27) 29)⟩,⟨Z1763,Z2884,Z1763,Z1763⟩⟩,⟨⟨(R u15 Z519 15),Z2041,Z3385,(R u15 Z519 15)⟩,⟨Z917,(R u108 Z2268 108),Z3762,Z917⟩,⟨(R (R (R u27 Z1363 27) u31 31) u59 59),(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),Z3960,(R (R (R u27 Z1363 27) u31 31) u59 59)⟩,⟨(R u34 Z1811 34),(R (R Z2964 u123 123) u125 125),(R u34 Z1811 34),(R u34 Z1811 34)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u98 Z1837 98),Z2977,(R u65 Z28 65)⟩,⟨(R u27 (R u15 Z531 15) 27),Z2046,Z3463,(R u27 (R u15 Z531 15) 27)⟩,⟨(R u87 Z962 87),Z2276,Z3787,(R u87 Z962 87)⟩,⟨(R u32 (R u27 Z1395 27) 32),(R Z2616 u59 59),(R (R Z4109 u53 53) u117 117),(R u32 (R u27 Z1395 27) 32)⟩⟩,⟨⟨(R u1 Z211 1),(R u98 Z1932 98),Z3071,(R u1 Z211 1)⟩,⟨(R (R Z665 u79 79) u93 93),Z2083,Z3572,(R (R Z665 u79 79) u93 93)⟩,⟨(R u18 Z1081 18),Z2335,Z3860,(R u18 Z1081 18)⟩,⟨(R (R (R u29 Z1473 29) u31 31) u61 61),Z2682,Z4135,(R (R (R u29 Z1473 29) u31 31) u61 61)⟩⟩,⟨⟨(R u15 Z309 15),Z1970,(R (R Z3226 u125 125) u128 128),(R u15 Z309 15)⟩,⟨Z777,(R u98 Z2151 98),Z3620,Z777⟩,⟨(R u32 Z1199 32),Z2368,Z3895,(R u32 Z1199 32)⟩,⟨(R u32 (R Z1629 u31 31) 32),(R u63 Z2823 63),Z4164,(R u32 (R Z1629 u31 31) 32)⟩⟩,⟨⟨(R u65 Z446 65),Z2019,Z3320,(R u65 Z446 65)⟩,⟨(R u32 Z797 32),(R u108 Z2254 108),Z3724,(R u32 Z797 32)⟩,⟨(R u18 Z1303 18),(R u63 (R u15 Z2402 15) 63),(R (R Z3935 u53 53) u117 117),(R u18 Z1303 18)⟩,⟨Z1779,(R (R Z2907 u119 119) u128 128),Z1779,Z1779⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1867,(R Z2991 u50 50),(R u1 Z101 1)⟩,⟨(R Z590 u44 44),Z2053,Z3489,(R Z590 u44 44)⟩,⟨(R u18 Z974 18),(R Z2300 u61 61),Z3813,(R u18 Z974 18)⟩,⟨(R u27 Z1404 27),(R (R Z2642 u119 119) u123 123),Z4113,(R u27 Z1404 27)⟩⟩,⟨⟨(R u65 Z227 65),(R u98 Z1942 98),(R (R Z3096 u44 44) u59 59),(R u65 Z227 65)⟩,⟨Z719,Z2096,Z3579,Z719⟩,⟨(R u18 Z1095 18),Z2345,Z3873,(R u18 Z1095 18)⟩,⟨(R u32 (R u29 Z1503 29) 32),(R Z2699 u114 114),Z4139,(R u32 (R u29 Z1503 29) 32)⟩⟩,⟨⟨Z333,Z1982,(R u63 (R (R (R Z3247 u31 31) u59 59) u61 61) 63),Z333⟩,⟨(R u15 Z781 15),(R u98 Z2160 98),Z3641,(R u15 Z781 15)⟩,⟨(R u87 Z1212 87),Z2374,Z3909,(R u87 Z1212 87)⟩,⟨(R u98 Z1735 98),Z2866,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩,⟨⟨Z491,Z2026,Z3327,Z491⟩,⟨Z821,(R u108 Z2258 108),Z3739,Z821⟩,⟨(R u82 Z1323 82),Z2459,Z3949,(R u82 Z1323 82)⟩,⟨Z1791,Z2922,Z1791,Z1791⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1893,Z2997,(R u65 Z125 65)⟩,⟨(R u15 Z622 15),Z2057,Z3496,(R u15 Z622 15)⟩,⟨(R u82 Z998 82),(R (R Z2326 u111 111) u125 125),Z3835,(R u82 Z998 82)⟩,⟨(R u32 Z1413 32),Z2652,(R (R Z4119 u53 53) u117 117),(R u32 Z1413 32)⟩⟩,⟨⟨(R u65 Z238 65),(R u98 Z1950 98),Z3194,(R u65 Z238 65)⟩,⟨Z723,Z2109,Z3595,Z723⟩,⟨(R u82 Z1120 82),Z2358,Z3879,(R u82 Z1120 82)⟩,⟨Z1545,(R (R Z2776 u50 50) u53 53),Z4155,Z1545⟩⟩,⟨⟨Z363,Z1997,(R u63 Z3269 63),Z363⟩,⟨(R u32 (R u15 Z785 15) 32),(R (R Z2195 u44 44) u59 59),Z3688,(R u32 (R u15 Z785 15) 32)⟩,⟨Z1235,(R u63 Z2388 63),Z3916,Z1235⟩,⟨Z1746,Z2878,Z1746,Z1746⟩⟩,⟨⟨(R u15 Z513 15),Z2034,Z3337,(R u15 Z513 15)⟩,⟨(R u82 Z906 82),(R u108 Z2265 108),Z3758,(R u82 Z906 82)⟩,⟨(R u27 Z1343 27),(R (R Z2485 u111 111) u128 128),(R (R Z3956 u53 53) u117 117),(R u27 Z1343 27)⟩,⟨Z1799,(R (R Z2959 u123 123) u125 125),Z1799,Z1799⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1905,Z3010,(R u65 Z130 65)⟩,⟨(R u15 Z633 15),Z2065,Z3521,(R u15 Z633 15)⟩,⟨Z1023,Z2330,Z3848,Z1023⟩,⟨(R (R u29 Z1468 29) u31 31),Z2678,(R (R Z4128 u53 53) u117 117),(R (R u29 Z1468 29) u31 31)⟩⟩,⟨⟨(R Z296 u66 66),Z1962,(R Z3201 u61 61),(R Z296 u66 66)⟩,⟨(R (R u15 Z747 15) u31 31),(R u34 Z2125 34),Z3615,(R (R u15 Z747 15) u31 31)⟩,⟨(R (R u87 Z1178 87) u119 119),Z2363,Z3883,(R (R u87 Z1178 87) u119 119)⟩,⟨(R u32 Z1617 32),(R (R Z2802 u114 114) u117 117),(R (R Z4159 u53 53) u117 117),(R u32 Z1617 32)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z2010 u111 111) u119 119),(R u63 (R u32 Z3273 32) 63),(R u1 Z421 1)⟩,⟨Z790,(R (R Z2222 u111 111) u123 123),Z3716,Z790⟩,⟨(R u29 (R u27 Z1248 27) 29),(R u63 Z2396 63),Z3929,(R u29 (R u27 Z1248 27) 29)⟩,⟨Z1764,Z2897,Z1764,Z1764⟩⟩,⟨⟨(R u27 Z522 27),Z2042,Z3434,(R u27 Z522 27)⟩,⟨(R u27 Z926 27),(R u108 Z2269 108),Z3763,(R u27 Z926 27)⟩,⟨(R (R (R u27 Z1364 27) u31 31) u59 59),(R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117),Z4103,(R (R (R u27 Z1364 27) u31 31) u59 59)⟩,⟨(R u98 Z1826 98),Z2965,(R u98 Z1826 98),(R u98 Z1826 98)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
