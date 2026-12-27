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
private def s2574519 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 1450033) (lf 1089990970954121427) (lf 3506487)) (node (lf 927828394321764486) (lf 12416639143) (lf 139103053766813) (lf 3383707)) (node (lf 50031738707979) (lf 9298023808194401697964) (lf 131957301805228) (lf 131953610063926)) (node (lf 160532187676712) (lf 1486230763086635018) (lf 14020102025498824769596) (lf 160532187676712))) (node (node (lf 13355901063) (lf 106114751733905) (lf 1540282755446358086) (lf 3547567)) (node (lf 10403094675) (lf 35737953443865) (lf 1810593) (lf 131951059927056)) (node (lf 51131384569877) (lf 11806492703664571285536) (lf 132506990739632) (lf 1572928)) (node (lf 100066833784966) (lf 15906611405) (lf 8658067521) (lf 100066833784966))) (node (node (lf 10403029131) (lf 133602945179827) (lf 16711868569) (lf 3490139)) (node (lf 47830836387863) (lf 1414163272303001626) (lf 128108608413863) (lf 136349643374616)) (node (lf 10551960966121102950414) (lf 56630687948871) (lf 134156727763122) (lf 126458467762266)) (node (lf 1400875) (lf 14027448525) (lf 3383707) (lf 1400875))) (node (node (lf 43432789811215) (lf 4094074901) (lf 120960977617098) (lf 3359091)) (node (lf 10330428900450345598996) (lf 68723839311925) (lf 132506789404873) (lf 105563719991326)) (node (lf 35736342732825) (lf 1035941177416278150) (lf 1117027414004367540) (lf 138554572243056)) (node (lf 15906349229) (lf 8855378520966094717072) (lf 3162411) (lf 15906349229)))) (node (node (node (lf 9799024774) (lf 7583703081) (lf 6241820755) (lf 3440955)) (node (lf 7674566190327676371080) (lf 828762948696850582) (lf 14832738461) (lf 3506559)) (node (lf 120409073885339) (lf 1581215) (lf 925807) (lf 113262180548666)) (node (lf 12081004712) (lf 120410416439435) (lf 139104127525053) (lf 12081004712))) (node (node (lf 110512261177481) (lf 864788446778294416) (lf 14430134471) (lf 3342667)) (node (lf 14161207443) (lf 136901614297257) (lf 23757373539) (lf 85772107743256)) (node (lf 8117414157133615939732) (lf 12953526449) (lf 1990771) (lf 117661569302606)) (node (lf 3288670217) (lf 100949364644900102929465414) (lf 3162371) (lf 3288670217))) (node (node (lf 13624369291) (lf 133602945163411) (lf 1646745) (lf 3162467)) (node (lf 47832446984211) (lf 12685107371) (lf 1044962122311188646) (lf 102265050841116)) (node (lf 10805829787) (lf 12027736550504451858438) (lf 68727597867093) (lf 138553095848026)) (node (lf 1417261) (lf 132505178595529) (lf 3359007) (lf 1417261))) (node (node (lf 2080497671) (lf 12685090997) (lf 120410617757850) (lf 3252619)) (node (lf 6789122479188201341064) (lf 106115557187757) (lf 136905372803273) (lf 1294366)) (node (lf 10805829789) (lf 14027399367) (lf 13872528070710125199416) (lf 10805829789)) (node (lf 7449485355) (lf 50033618214931) (lf 3408175) (lf 7449485355)))) (node (node (node (lf 2617368583) (lf 35737416605713) (lf 16443416787) (lf 3277117)) (node (lf 7674638256168252833928) (lf 35737953558569) (lf 9298154428528259072156) (lf 86871082516496)) (node (lf 120409073868947) (lf 105565600006302) (lf 1974385) (lf 1523770)) (node (lf 56628540153895) (lf 7315628109) (lf 139104060407996) (lf 56628540153895))) (node (node (lf 1138699) (lf 63225610018867) (lf 1761493) (lf 3359063)) (node (lf 7748434236364146507923) (lf 7084382990303170461848) (lf 1892455) (lf 105563317338136)) (node (lf 1302559) (lf 869298094524989600) (lf 1666395641519816786) (lf 131955220676686)) (node (lf 11342766217) (lf 113813078204559) (lf 3285391) (lf 11342766217))) (node (node (lf 112710479126669) (lf 1089971177462849682) (lf 50033349713947) (lf 3457383)) (node (lf 47832446984199) (lf 1548349) (lf 1908841) (lf 119857237147676)) (node (lf 1318945) (lf 127008023060679) (lf 136905641320661) (lf 136354877866086)) (node (lf 4094042157) (lf 132505178595473) (lf 3490079) (lf 4094042157))) (node (node (lf 87420906365063) (lf 9002857885867424759956) (lf 14832853205) (lf 3539321)) (node (lf 50029859676187) (lf 139100906021021) (lf 1117024664621220008) (lf 138549069316126)) (node (lf 10805813401) (lf 1712329) (lf 136905641238713) (lf 10805813401)) (node (lf 2886000655) (lf 133605092925651) (lf 3522863) (lf 2886000655)))) (node (node (node (lf 10134610055) (lf 62126769446929) (lf 1745045) (lf 3440961)) (node (lf 3422740499) (lf 66524279136297) (lf 6376054863) (lf 113259361976336)) (node (lf 8043618172539944263818) (lf 35738221944865) (lf 111225898279995991730552880) (lf 113262583201856)) (node (lf 56628540137479) (lf 13758980237) (lf 909407) (lf 56628540137479))) (node (node (lf 2885902347) (lf 63225610002451) (lf 2040023) (lf 3490135)) (node (lf 1237015) (lf 33539064487979) (lf 13208364209916567371814) (lf 126454038577176)) (node (lf 17044242358287) (lf 1745101) (lf 134706483716307) (lf 126458199326806)) (node (lf 15637815465) (lf 114363102445710) (lf 3449251) (lf 15637815465))) (node (node (lf 1171471) (lf 4094074931) (lf 121510733439179) (lf 3285391)) (node (lf 118209782145171) (lf 68723839311931) (lf 66528037642281) (lf 136349911810076)) (node (lf 18144022437905) (lf 127007486173319) (lf 139104933028053) (lf 2031736)) (node (lf 12685025453) (lf 16174948553) (lf 3260709) (lf 12685025453))) (node (node (lf 113810124955783) (lf 1396146674501828630) (lf 139103053766869) (lf 3416479)) (node (lf 32437673615371) (lf 139101174472861) (lf 1639371844329504812) (lf 117659958689846)) (node (lf 12953329817) (lf 15638012041) (lf 70926889558077) (lf 12953329817)) (node (lf 1360147563826987046) (lf 133605361377491) (lf 3309875) (lf 1360147563826987046))))) (node (node (node (node (lf 1138823) (lf 4362477613) (lf 981902380739747986) (lf 3522871)) (node (lf 1187857) (lf 12282388647) (lf 16980353237) (lf 3408255)) (node (lf 120407194837147) (lf 9298010295745849426076) (lf 138554371571884) (lf 136351656640566)) (node (lf 1417385) (lf 120410416455883) (lf 14020102025498287898684) (lf 1417385))) (node (node (lf 13356032135) (lf 132504104607913) (lf 1540282755446358038) (lf 3178821)) (node (lf 12013707411) (lf 66524816023593) (lf 14832771233) (lf 133050571571216)) (node (lf 85837127663781805736280076) (lf 11806492703664302850080) (lf 132506990543024) (lf 131954281152576)) (node (lf 126456052383911) (lf 14832738445) (lf 8658034801) (lf 126456052383911))) (node (node (lf 13624254603) (lf 133603213615283) (lf 2040021) (lf 3539291)) (node (lf 47832447000599) (lf 1414163272302936090) (lf 127008828350631) (lf 138548666662936)) (node (lf 10551960965571011592206) (lf 47834057990151) (lf 133605831098546) (lf 1785946)) (node (lf 3959791659) (lf 132505178595533) (lf 3391763) (lf 3959791659))) (node (node (lf 5301739535) (lf 12416622771) (lf 990912328639266970) (lf 3391859)) (node (lf 10330428900450345598984) (lf 68723839311917) (lf 132506789404841) (lf 113260301500446)) (node (lf 35736342732817) (lf 1035945575462789254) (lf 1135043461982617780) (lf 136355683172466)) (node (lf 15906218125) (lf 1728595) (lf 3244331) (lf 15906218125)))) (node (node (node (lf 1105927) (lf 4362477585) (lf 7852433491) (lf 3473723)) (node (lf 7674638247921714299016) (lf 1515577) (lf 16980353181) (lf 3539327)) (node (lf 120407194820755) (lf 1532087) (lf 7449927759) (lf 117660227125306)) (node (lf 1368103) (lf 113263389532298) (lf 139104597410012) (lf 1368103))) (node (node (lf 900812294115631238) (lf 1080961228892078224) (lf 14430134423) (lf 3457359)) (node (lf 12013756563) (lf 136902151184565) (lf 23757471843) (lf 86871619387416)) (node (lf 8117414157133615939724) (lf 12953526433) (lf 64329148555315) (lf 119860592590926)) (node (lf 7046897705) (lf 100949364644900102929465358) (lf 3187075) (lf 7046897705))) (node (node (lf 13624500363) (lf 133603213598867) (lf 2039961) (lf 3309923)) (node (lf 30238650327047) (lf 103916399648923) (lf 1044962122311188646) (lf 105563585773596)) (node (lf 10805829775) (lf 118211393167559) (lf 68727597867061) (lf 1884262)) (node (lf 3288703019) (lf 114912858284177) (lf 3408159) (lf 3288703019))) (node (node (lf 5301723143) (lf 16443187381) (lf 1810525) (lf 3375481)) (node (lf 1269787) (lf 139101174472891) (lf 136905372803241) (lf 131951999451166)) (node (lf 10805829785) (lf 1646791) (lf 1693423836756607032) (lf 10805829785)) (node (lf 3288653839) (lf 63227757748243) (lf 3440943) (lf 3288653839)))) (node (node (node (lf 2617434119) (lf 62126769446957) (lf 14295916693) (lf 3350935)) (node (lf 1204243) (lf 35737953558553) (lf 6376087639) (lf 100065222246416)) (node (lf 120409073868939) (lf 1581121) (lf 62129722695729) (lf 131953878499386)) (node (lf 3691307015) (lf 14027432139) (lf 1139544861982818492) (lf 3691307015))) (node (node (lf 1812062219) (lf 63225878454323) (lf 16711868629) (lf 3408215)) (node (lf 86321931657363) (lf 9150418326558640242840) (lf 57731273252903) (lf 113259898847256)) (node (lf 18144022454295) (lf 178126521466952) (lf 1666395641519816754) (lf 133054732320846)) (node (lf 15637749927) (lf 114363102478534) (lf 3293443) (lf 15637749927))) (node (node (lf 774704907479523466) (lf 1089973376620322962) (lf 12765570287955625000986) (lf 3309929)) (node (lf 100615582834835) (lf 35738222026805) (lf 66528037642343) (lf 126454307012636)) (node (lf 18144022470681) (lf 118210990497927) (lf 136905641320629) (lf 138553901154406)) (node (lf 7315267629) (lf 16174948557) (lf 3522847) (lf 7315267629))) (node (node (lf 113809185431687) (lf 1499191) (lf 14832853197) (lf 3187075)) (node (lf 50031738724379) (lf 139101174472885) (lf 1941613) (lf 102266795671606)) (node (lf 10805813393) (lf 15638077641) (lf 16712016057) (lf 10805813393)) (node (lf 7449436199) (lf 118211795902611) (lf 3244337) (lf 7449436199)))) (node (node (node (lf 11208351879) (lf 91882494649641645356941328) (lf 16443482325) (lf 3473729)) (node (lf 5570224147) (lf 66524279136281) (lf 6376054815) (lf 119856431841296)) (node (lf 8043618171440365453450) (lf 35737953509409) (lf 132507057856689) (lf 117660629778496)) (node (lf 10847144912192706764806) (lf 14832771277) (lf 210015311741022) (lf 10847144912192706764806))) (node (node (lf 5033385995) (lf 63225878437907) (lf 1761433) (lf 3539287)) (node (lf 17044108140563) (lf 33539064422427) (lf 13208364209916567142438) (lf 1245208)) (node (lf 10551681742394114621454) (lf 14228750536) (lf 134706483716275) (lf 1753174)) (node (lf 12416524425) (lf 113813011087502) (lf 3482023) (lf 12416524425))) (node (node (lf 17043571204107) (lf 7852171315) (lf 121510733439131) (lf 3375473)) (node (lf 118208171532423) (lf 33539064504349) (lf 13282196222757367775272) (lf 138548935098396)) (node (lf 35736342749209) (lf 127008023044231) (lf 139104933028021) (lf 2064508)) (node (lf 11879686285) (lf 14027399313) (lf 3309861) (lf 11879686285))) (node (node (lf 711647915559436422) (lf 1396146674501730326) (lf 121510733455517) (lf 3441021)) (node (lf 50029859659787) (lf 139100905971869) (lf 139104396091597) (lf 119858981978166)) (node (lf 12953329809) (lf 1663051) (lf 68727329366109) (lf 12953329809)) (node (lf 1360147563826987022) (lf 120410953375891) (lf 3359031) (lf 1360147563826987022))))) (node (node (node (node (lf 1204359) (lf 7583703085) (lf 1089988771796639890) (lf 3359035)) (node (lf 97317584773263) (lf 12282388631) (lf 14832803997) (lf 3441023)) (node (lf 120407060603027) (lf 1581243) (lf 7584211047) (lf 138550679928886)) (node (lf 1482921) (lf 113813212455051) (lf 139104664527037) (lf 1482921))) (node (node (lf 7305658333200028598407) (lf 132503030800529) (lf 1540282755446259734) (lf 3342661)) (node (lf 14161191059) (lf 66524816023577) (lf 1712289) (lf 136349106503696)) (node (lf 88521223397517) (lf 12953559217) (lf 132506722107568) (lf 136352327729216)) (node (lf 3825541159) (lf 8707854109071898132620) (lf 8658034753) (lf 3825541159))) (node (node (lf 10403045515) (lf 133602810945683) (lf 1745049) (lf 3318163)) (node (lf 30238650327059) (lf 1414162721943142426) (lf 127558852821190) (lf 86871887822876)) (node (lf 88521357615255) (lf 56630687883271) (lf 2007157) (lf 131956025983066)) (node (lf 3959775243) (lf 114912858316945) (lf 3375385) (lf 3959775243))) (node (node (lf 2080497675) (lf 12685058227) (lf 120960977617050) (lf 3424627)) (node (lf 10268876937) (lf 68723839311901) (lf 136904835915977) (lf 119857371365406)) (node (lf 35736342700049) (lf 7047028807) (lf 2039929) (lf 138554706460786)) (node (lf 3288686631) (lf 50033618231379) (lf 3309867) (lf 3288686631)))) (node (node (node (lf 1006706695) (lf 7583834161) (lf 1745107) (lf 3506491)) (node (lf 7674638256168252850316) (lf 35737953558581) (lf 139103053717661) (lf 83572547584016)) (node (lf 120407194820747) (lf 1532063) (lf 909415) (lf 119859250413626)) (node (lf 3691323431) (lf 119860459298954) (lf 139104597409980) (lf 3691323431))) (node (node (lf 900812294652502150) (lf 1466419) (lf 14430036119) (lf 3490127)) (node (lf 14161240211) (lf 136902151184553) (lf 1884387) (lf 100065759117336)) (node (lf 8117414155484147122316) (lf 12953460897) (lf 64329148424243) (lf 126457662455886)) (node (lf 11879653543) (lf 100949364644900102929432590) (lf 3227907) (lf 11879653543))) (node (node (lf 42333143965709) (lf 837769598330101906) (lf 1117010369560772760) (lf 3342691)) (node (lf 47830836371463) (lf 12550824091) (lf 127558852591782) (lf 113260167282716)) (node (lf 10671579279) (lf 127007486189767) (lf 13724936103172250435636) (lf 131956831289446)) (node (lf 4094009387) (lf 16174948559) (lf 3440927) (lf 4094009387))) (node (node (lf 5301854223) (lf 16443220149) (lf 68725718605909) (lf 3424633)) (node (lf 17044376608787) (lf 139100906021045) (lf 132506789159081) (lf 133051511095326)) (node (lf 10805829777) (lf 15638012103) (lf 1693423836756508728) (lf 10805829777)) (node (lf 7449485351) (lf 12470512451469814947858) (lf 3457327) (lf 7449485351)))) (node (node (node (lf 9597689991) (lf 35737416572945) (lf 1810645) (lf 3375425)) (node (lf 1812111379) (lf 66524816023607) (lf 6376087631) (lf 102264245534736)) (node (lf 6862900449933387776138) (lf 35738222010417) (lf 111225898279995991999184944) (lf 136351925076026)) (node (lf 6912663591) (lf 14832738507) (lf 1056879) (lf 6912663591))) (node (node (lf 2885804043) (lf 32439284424723) (lf 14430150809) (lf 3424599)) (node (lf 954862087250813074) (lf 9150449853405299277976) (lf 56631493189671) (lf 117657945423896)) (node (lf 18144022454287) (lf 1679561) (lf 1666395641519685682) (lf 136353267253326)) (node (lf 12416589993) (lf 936862535504150670) (lf 3326211) (lf 12416589993))) (node (node (lf 918828891648401546) (lf 1482805) (lf 12765570287955624935450) (lf 3342697)) (node (lf 118209782161559) (lf 35738222026797) (lf 66527500754985) (lf 1277980)) (node (lf 18144022470673) (lf 127008023109831) (lf 139104664576213) (lf 1966192)) (node (lf 7315365933) (lf 14027432081) (lf 3178789) (lf 7315365933))) (node (node (lf 113810124972175) (lf 31339772698647) (lf 16980353243) (lf 3375485)) (node (lf 32437673615379) (lf 106115557073053) (lf 68727060930637) (lf 105565330604086)) (node (lf 12953329821) (lf 1908937) (lf 136905574121656) (lf 12953329821)) (node (lf 7449436175) (lf 133605361361107) (lf 3162419) (lf 7449436175)))) (node (node (node (lf 13355835527) (lf 132504104607917) (lf 1761367) (lf 3506497)) (node (lf 3422773267) (lf 35737953542169) (lf 6375989279) (lf 126453501706256)) (node (lf 8043618172539877081226) (lf 11806492703664571351088) (lf 132506789224625) (lf 119859653066816)) (node (lf 127005875314855) (lf 15906513101) (lf 8658067577) (lf 127005875314855))) (node (node (lf 5033517067) (lf 11289920813158069854226) (lf 16711868617) (lf 3391835)) (node (lf 17044108140551) (lf 32439015923739) (lf 13208364209366475784230) (lf 131951596797976)) (node (lf 10551960966121102983190) (lf 1630279) (lf 134156727894226) (lf 133055269191766)) (node (lf 15637881001) (lf 1712209) (lf 3514795) (lf 15637881001))) (node (node (lf 1140973575) (lf 4094107701) (lf 121510733373595) (lf 3457393)) (node (lf 118209782145159) (lf 68723570860077) (lf 13282196226605859799080) (lf 100066161770526)) (node (lf 35736342749201) (lf 1035945575865450695) (lf 139104664330421) (lf 133057014022256)) (node (lf 15906250925) (lf 132505178546321) (lf 3326245) (lf 15906250925))) (node (node (lf 927820697673220230) (lf 1396146124410372118) (lf 139103053766861) (lf 3539325)) (node (lf 50031738740763) (lf 139100905906333) (lf 139104396091565) (lf 126456051843126)) (node (lf 7084274890716363292816) (lf 50033081294923) (lf 68727329366077) (lf 7084274890716363292816)) (node (lf 1360147563826954254) (lf 133605092909203) (lf 3408183) (lf 1360147563826954254))))) (node (node (node (node (lf 1204363) (lf 4362477609) (lf 1089990970819895442) (lf 3391803)) (node (lf 97317584773261) (lf 12282290327) (lf 16980353229) (lf 3473791)) (node (lf 120407060603019) (lf 1581239) (lf 7584211023) (lf 105565599039546)) (node (lf 1482925) (lf 120410282221707) (lf 139104664395965) (lf 1482925))) (node (node (lf 84122371432583) (lf 132504104607889) (lf 12617996332616565440534) (lf 3342663)) (node (lf 12013723795) (lf 136901614297269) (lf 14765654176) (lf 138548129792016)) (node (lf 8117288054694580748428) (lf 12953559201) (lf 1085497268139327664) (lf 138551351017536)) (node (lf 3825606697) (lf 1695823) (lf 8657969217) (lf 3825606697))) (node (node (lf 13624270987) (lf 102816619585683) (lf 2040009) (lf 3514795)) (node (lf 47830836371475) (lf 12685107379) (lf 127558852821158) (lf 100066027552796)) (node (lf 88521357615247) (lf 12027664488512367419398) (lf 68727597867123) (lf 136354072559706)) (node (lf 1342104577746755594) (lf 14027448521) (lf 3522845) (lf 1342104577746755594))) (node (node (lf 5301723147) (lf 16443154611) (lf 120960977551514) (lf 3342709)) (node (lf 10805780617) (lf 95509714830349899516968988) (lf 136904835915945) (lf 126454441230366)) (node (lf 88521357631633) (lf 7047094345) (lf 1693423836756607080) (lf 138555109113976)) (node (lf 3288686607) (lf 63228026216531) (lf 3359023) (lf 3288686607)))) (node (node (node (lf 1543626759) (lf 7583703057) (lf 14832804051) (lf 3522875)) (node (lf 7674638256168252850312) (lf 31339772813337) (lf 139103053652125) (lf 85771570872336)) (node (lf 120409073901723) (lf 1499295) (lf 909391) (lf 126456320278586)) (node (lf 6912548903) (lf 7315497035) (lf 139104597278908) (lf 6912548903))) (node (node (lf 900812294652559497) (lf 32439284441139) (lf 118211594469526) (lf 3277139)) (node (lf 14161436819) (lf 136902151184537) (lf 1982691) (lf 102264782405656)) (node (lf 8117414157133615890572) (lf 106115557105825) (lf 63228563054643) (lf 1687630)) (node (lf 12416524455) (lf 100949364644899552838074382) (lf 3260675) (lf 12416524455))) (node (node (lf 95118293082253) (lf 1089973376620331187) (lf 51133398278219) (lf 3424615)) (node (lf 47832447049751) (lf 846779546229620890) (lf 127008761233574) (lf 117658213859356)) (node (lf 720663361889681550) (lf 113812943986823) (lf 139104933028083) (lf 133056342933606)) (node (lf 7315234859) (lf 14027448465) (lf 3473695) (lf 7315234859))) (node (node (lf 113809185431691) (lf 16443154581) (lf 68725718605853) (lf 3449251)) (node (lf 32437673631771) (lf 139100906021037) (lf 1117020816129196200) (lf 136350046027806)) (node (lf 12953329823) (lf 13490512009) (lf 16712114409) (lf 12953329823)) (node (lf 7449485327) (lf 120410953392339) (lf 3506479) (lf 7449485327)))) (node (node (node (lf 13355786375) (lf 62126769446953) (lf 2007253) (lf 3408193)) (node (lf 1812127763) (lf 31339772715033) (lf 6376087583) (lf 105562780467216)) (node (lf 8043618172539944263826) (lf 35738222010401) (lf 111225898279995991998988336) (lf 138550948364346)) (node (lf 6912532487) (lf 15906480331) (lf 1056863) (lf 6912532487))) (node (node (lf 5033287691) (lf 63225878470707) (lf 1761481) (lf 3473751)) (node (lf 954862087519273109) (lf 1531963) (lf 13208364209916567371846) (lf 119856968712216)) (node (lf 18144022421519) (lf 1745097) (lf 1666395090623021106) (lf 138552290541646)) (node (lf 11879653513) (lf 114363102478478) (lf 3350935) (lf 11879653513))) (node (node (lf 918828892453707914) (lf 3825639475) (lf 12765570287405265141786) (lf 3244397)) (node (lf 118208171532435) (lf 35738222026781) (lf 66528037642313) (lf 131951865233436)) (node (lf 35736342749213) (lf 118211393151111) (lf 139104664576181) (lf 1982578)) (node (lf 15906218155) (lf 132505178579089) (lf 3227941) (lf 15906218155))) (node (node (lf 113810124955787) (lf 1396146674501828646) (lf 14832853149) (lf 3391869)) (node (lf 50029859659795) (lf 139101174472877) (lf 68727060930605) (lf 113261912113206)) (node (lf 10805780625) (lf 1646729) (lf 2072701) (lf 10805780625)) (node (lf 7449403407) (lf 120410819158163) (lf 3277107) (lf 7449403407)))) (node (node (node (lf 11208417415) (lf 132503030833297) (lf 47834326425623) (lf 3522881)) (node (lf 82814444134824463330082835) (lf 66524816023605) (lf 1810641) (lf 1179664)) (node (lf 1286173) (lf 11806492703664571351072) (lf 132506990739664) (lf 126456722931776)) (node (lf 127005875298439) (lf 14027432077) (lf 8658067569) (lf 127005875298439))) (node (node (lf 9597722763) (lf 11289920815357093109778) (lf 14430052505) (lf 3440987)) (node (lf 30238650343447) (lf 1414163272303001642) (lf 128108608643271) (lf 133051108442136)) (node (lf 10551960966121102983182) (lf 56630687899719) (lf 134156727894194) (lf 136353804124246)) (node (lf 15637749897) (lf 62127843434513) (lf 3547567) (lf 15637749897))) (node (node (lf 2080514063) (lf 7852204085) (lf 120410684874907) (lf 3482023)) (node (lf 7895918115861830975622) (lf 68723570860061) (lf 136905372803303) (lf 102265185058846)) (node (lf 18143888220177) (lf 963883583378350214) (lf 1135043461982863540) (lf 136355548954736)) (node (lf 12684992653) (lf 16174948497) (lf 3162407) (lf 12684992653))) (node (node (lf 927828394321764490) (lf 12416639155) (lf 121510733389981) (lf 3359103)) (node (lf 50031738707987) (lf 7084401006900703232156) (lf 132507057627309) (lf 1490998)) (node (lf 368681) (lf 50033081278475) (lf 14020102025498824900668) (lf 368681)) (node (lf 1360147563424301070) (lf 133605361344659) (lf 3424567) (lf 1360147563424301070))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1da6107820d0d2d 0x1dae28285070e59 0xeda3b6c3710675 0x1d323b7c3bb06d2) (w 0x1dce28687718a12 0x18542e4c6810b91 0x17ae33785ea8eeb 0x4f23bbc6810c29)) (q (w 0x16fc30f477981fa 0xc8c2de861c8c3f 0x19bc336461d8ba2 0x15a43bdc6190cdb) (w 0x864191477d8646 0x10fe21f833a8eff 0x159a2f3c6810bcd 0x3f4387478189a6))) (q (q (w 0x19fc2cd47838e82 0x1a0433545c18b82 0x1e1e340867e8f0b 0x1942302c6810c09) (w 0x1e1c33546518b76 0x1e163c285fa8f0f 0x1db23c4c1b309e1 0x1e2e1dc876d8726)) (q (w 0xf161e283cb0675 0x221c2c3850675 0x16fc2e943cb8092 0x1e3e0ca81f88f1b) (w 0x166a3c8c20d0645 0x16fc34547938d12 0x173a2e9c5d30b36 0x1b5a3cac5ed0cbe)))) (q (q (q (w 0xcf41dc479785ae 0x1e6e07e813e8f33 0x223c5c78b0775 0xf3c1dc479d8496) (w 0x175433985f48f3f 0x9da2fac181047a 0xb6418e47a1852a 0x1e9613585628f47)) (q (w 0xda41b083c30675 0x1ea63ca813e8f4f 0x18523d5c2630499 0x17640c047ad8c0a) (w 0x10343b647af8b62 0x119c23284a70f63 0x1ed623a81790f67 0x5023dbc54f0a81))) (q (q (w 0x18aa3dcc3210eea 0x191c316462b8cbe 0x6223ddc5ef0c5b 0x16e42ff47bd85e6) (w 0x185a3dfc27b0b73 0xc843e0c6770cf2 0x181e33c86068f87 0x16dc31247c58b96)) (q (w 0xcea312c5dd0666 0xd541d947c7878e 0x1f1e23987c68f93 0x129a342c6850b35) (w 0x111419d84870782 0x120c19d47cb8892 0xe0c23347cd890e 0x10d421f47cf88fa))))) (q (q (q (q (w 0x1f462dd85ec887f 0x45a3e9c61b03fa 0xcea08bc119000e 0x5e43e541198782) (w 0x112422281188fab 0x223ecc4a70faf 0x17ea3edc10b021a 0x1dec2b545fb8d02)) (q (w 0x1f7e2fd86148fbb 0x8b416047e184f6 0x1f962de86008fc7 0x173431ac66f0c69) (w 0x18c23f4c4250fcf 0x16e42e646318d02 0x17b432f86868fd7 0x197e0fe85ed8b36))) (q (q (w 0xcea2f8c5bf0be1 0x19e433b47ed88fa 0x16f62de85d08fdf 0x176411f85b10bed) (w 0x6042db85dc8b63 0x17461c484668b6f 0x17f22ecc3950715 0x177613e82c10c0e)) (q (w 0x1f322fbc54f0a7d 0x19e431e47f187b2 0x1bc2319c6330fe7 0x1fac09d47f58b3a) (w 0x16842ce87248277 0x17ae2f585fe8fef 0xee41d9804700f5 0xecc1ca833a8bff)))) (q (q (q (w 0x1fee1e087f9894e 0x1d023fec38908c1 0x1b6a3ffc74f07ce 0x19fa400c2d905ae) (w 0x19fe2cd83210eee 0x1dde38782d70da5 0x502401c50f0e31 0x1e540a0461d8c3a)) (q (w 0x1e9c292480583fa 0x201e27f851e8f4f 0x148c290837309dd 0x1b9c07786d29013) (w 0x191c344480b8e1e 0x174e2e981408d13 0x20361b883750a49 0x1d52407c5bb0cb9))) (q (q (w 0xd641dc48118a12 0x60c0c382b29027 0x205610583228567 0x165c10587d30645) (w 0x19bc33247d38b32 0x185434086608ccb 0x14841ce85028cc3 0x13bc29246818a4a)) (q (w 0x11942ec8468902f 0x20660da82288bb3 0xc7a40dc0790011 0xfbc19d47c18f82) (w 0x207e335856c903b 0x16a2410c5eb03fd 0x42ea88238ce6 0x19e433148258302)))))) (q (q (q (q (q (w 0x1d6414a87208cc7 0x16ac2d48000904f 0x16ae1b483628b53 0x15b2414c5470a69) (w 0xeda415c27b0f0a 0x1b022d5c3bb0b56 0xb0a416c293052a 0xf2419d47ad8f5a)) (q (w 0x16fe2df860e905f 0xc8a307c1950979 0x134c2b64831852a 0x19742dd861a9067) (w 0x1514168858e8b77 0x20d614a86e08cbb 0x11843f6c4790fd9 0x20e620b8560906f))) (q (q (w 0x20ee18f87df04f1 0xa6c05f813b04f1 0x44608884648277 0x20f62c8826d0b15) (w 0x16442c5826d0ac1 0x20fe11b82c084db 0x1642420c4e10a3d 0x151c39b48438836)) (q (w 0x1f1e23887c6908b 0x1dfa423c3770121 0x15642c7477f8b2e 0x83410586a09093) (w 0x20ce2cb88329097 0xee2426c29b0e49 0x10c419d484f869a 0xd82428c42f0696)))) (q (q (q (w 0x193a1b0c42f06d6 0xd541dd464f8cde 0x214e239833a8cdf 0xdc442ac4150675) (w 0xd2c1d948578736 0x216e1c9838a90b3 0x147c29181b909dd 0x217e20b833a90bb)) (q (w 0x218621884370675 0x129a431c357085d 0x17ac0fc486582d2 0x219e1e685228bd7) (w 0xcea434c4470675 0x60c15a486b86d6 0x21b6207833a856b 0x1402429c47110a5))) (q (q (w 0x21c62c7886f83c2 0x98c15848738b16 0x4661e381188563 0x21d61e780750769) (w 0x1d0a43bc3cd0765 0x188a43cc72f092a 0xcce19980011046 0x188e11782351049)) (q (w 0x208e39a84950e8d 0x1bda43dc3d90675 0x113243ec6fb092a 0x1d0a43fc3350672) (w 0x126439748818926 0x189631281809107 0x129a441c8830e75 0x105c2c5488586e2))))) (q (q (q (q (w 0x17ae2f5827c910f 0xd7a014c0290675 0x1241dd488986d6 0x14f2445c077029e) (w 0x22361fa84650836 0x10ba447c4750b1d 0x1f7c191489186d6 0x17c349489384f2)) (q (w 0x16c62d88180912b 0x225e234839508c9 0xb2e05582cb0229 0x226624d80c10279) (w 0x129a44dc6790b95 0x15aa44ec17b07aa 0x151c3c3c59b0f0e 0x22863f98682913f))) (q (q (w 0xe2a451c1e10b15 0x229623284610092 0x229e13c87eb0281 0x22a62d082e5063d) (w 0x1f762d287dd063d 0xb2455c3a10a05 0x149200bc01706de 0x226c31e436f89be)) (q (w 0x3f422a87790c7b 0xfa41f283329137 0x1124222833a8667 0x804268852487cb) (w 0xa94191856d115b 0x21a62218868915f 0x22aa43dc3d310f5 0x22c6292851f03ba)))) (q (q (q (w 0x1aa2459c0ef0279 0xb245ac68d02aa 0x56048808d002a 0x17fa45bc355085d) (w 0xeda45cc3b90036 0x18a245dc049008a 0x41c085b50c26 0x9e43f286388703)) (q (w 0x1f963f582788c53 0x1fa606787e90279 0x22f60ce84e3098d 0x1a262cd86890c71) (w 0x1a0c2cd48bf884a 0x19dc33c86829183 0x191c31c46778b36 0x1a0e06788be8c73))) (q (q (w 0xb1445fc5bf0d15 0x188430148c38b36 0x166c13c868b0c07 0x231e061829b118b) (w 0xeca464c17700f5 0xf34465c3b7003a 0x233e301827c919b 0x23461d988cb06c5)) (q (w 0x131a469c0cf0279 0xd7a46ac4e7033a 0xd7e26284c70046 0x133a46bc359099d) (w 0x162a3c4c4c50f12 0x3f422a48d98a9e 0x150c133856291b7 0x191c32048dd8a7a))))))) (q (q (q (q (q (q (w 0x191e08984688c83 0x9e245fc8bf0b35 0x11e42c548df819e 0x22fe45f82c091c3) (w 0x1554471c4830b15 0x166c450845291cb 0x239e20a84a69143 0x147a474c7cd0b15)) (q (w 0x18409f48eb89be 0x23be149832291db 0x1de23c0c5a30f01 0xcd43fd4779892e) (w 0x16ce2d980008ff7 0x22dac5b50001 0x16bc00045ad8b5a 0x27e2e1809e8003))) (q (q (w 0x6022d7c5d50301 0x176c0c045c38bae 0x1756345859a8303 0x27a2cdc6870b35) (w 0x18842e3409f8cf2 0x175e33986488b8f 0x17822edc6730bbd 0x19a42d645df8ce6)) (q (w 0x170e33485c28b5b 0x16ca000c6590001 0x184c2da45b38c8a 0x17862d087a28b6b) (w 0x226a309c49b11a5 0x126c3414621892e 0x192619e83b28c8b 0x140c0ee8183102d)))) (q (q (q (w 0x15a2334c85d0cb3 0x14542bf8673862a 0x170440787ef0cd6 0xc7a33cc59b1182) (w 0xe84291468385ae 0x1a2e2e086148d0f 0x23423d1c5b30bf1 0x3c430948178706)) (q (w 0x234e27d885c9137 0xecc478c0470719 0x77428148f38772 0x238a47ac51f0a4a) (w 0x16ec190487190e2 0xd6400448e385b2 0x2a6054840291ef 0x193247cc0af0805))) (q (q (w 0x5cc25348fb8b6a 0x23fe24483d511fb 0x15b2480c68b0645 0x1344481c3230ef6) (w 0x2416291851f0402 0x1502483c21d0311 0x62c266490987c6 0x243619e890b89a2)) (q (w 0x22c2015c1b10055 0xe5c2c841b189be 0x138c0ec8228921f 0x13ec28f85230b22) (w 0x36406e80089223 0x24561c984609227 0x10ba48bc3fd085d 0x16f409e491986b6))))) (q (q (q (q (w 0x187c18f491b8f26 0xaac1568188923b 0x2486345831e923f 0x11c00183630771) (w 0x24964688923871a 0x11bc17287c30b01 0x6c00447c38a8e 0x24a61118188924f)) (q (w 0x22ba47dc8fb0951 0x17342e4866d0c2a 0x13dc27a86249257 0x1896257878889eb) (w 0x1192496c55910e5 0x16ec28c492f81d6 0x11bc22945bb8646 0x199431f493181e2))) (q (q (w 0x4ac05080b48c7f 0x7421740a1825e 0x24d6268851e9267 0x123e246848f0675) (w 0x622443c415110d 0x24e61128937843e 0x13e249dc88704d9 0x138426244f98cae)) (q (w 0xdcc290435186a2 0xfc429e43738a46 0x24f60ce84cc8caf 0x14fa32bc5550cad) (w 0xa8c0c0493f8aae 0xcd427088f49283 0x25161cb838a9287 0x2462325c64b0951)))) (q (q (q (w 0xd4419d491981ba 0x19562db8654928f 0x131a4a4c0310b51 0xc8a4a5c4cf06da) (w 0x2b4202494d8c2a 0x21ec253494f88ce 0x150407587e292a3 0xa8c2f0495388ca)) (q (w 0xb6433f4955842e 0x25661a0842092af 0x13d415182170639 0x160c2c0854b0a92) (w 0x2576218895092b7 0x1c056838b08cd 0xc7a4afc8a5080a 0xcea4b0c7870cba))) (q (q (w 0x68223fc47f08f6 0x13ec2c540238046 0x131c01184c492c7 0x2596274833a8047) (w 0x10ce21e84330675 0xd7a21ec4e50989 0x1182272c4c506d6 0xb6418f494f929e)) (q (w 0x416082846492cf 0x15d24b4c2d90641 0x14c24b5c55b054e 0x12ea298c6850cca) (w 0xaa40c4496d89a2 0x25c62ad818892df 0x2562471c8e30a31 0x1a26285868907ce)))))) (q (q (q (q (q (w 0x250a3e0c7c10b01 0x2fc09e495986e2 0xe841cb846092e7 0x25de23e88d892eb) (w 0x25e61fc89750865 0x25da4bdc39b0675 0x16324bbc43312f2 0x13ec46c497989fa)) (q (w 0x23e429f497d8676 0xdec32448f98a7a 0x25fe1aa84c48c93 0x26061d9836b11a1) (w 0x224c1c383129d 0xcea4c2c07300de 0x24b419d49878ab2 0x262619c8982925b))) (q (q (w 0x160223fc47f08cd 0xbdc3de498b8a8e 0x263629682788f7b 0x6824c7c0cf0281) (w 0xe5442a49918036 0x265626884cc9327 0xfc44cbc5510a79 0x266e1cb851e9333)) (q (w 0x26761e184df0f92 0x23d2417c3c3105d 0x267e19d83c909d2 0xee24d0c3c910b1) (w 0x23c61aa87c911e2 0x23ca4d1c0cf0ef1 0xe5c32c49a58696 0x269e42e83b70cb3)))) (q (q (q (w 0x23d24d4c2650499 0x196442e499b9336 0x115431e81428cb3 0xe5443649ab81fa) (w 0x26b61fb846490db 0x235a4d7c2371075 0xffc08248d7833e 0x26c61ac84cc820b)) (q (w 0x103420349b3833e 0x13141ba8788936b 0xce427d826c936f 0x10f61a6843c84db) (w 0xcea4dcc1ad0341 0xe7443749bb873a 0x15d2437c58f0b16 0x14024dec4e70552))) (q (q (w 0xd3c1dc49bf8672 0x270e1f384229383 0x23ca4e2c3e70841 0x272619a89c786d6) (w 0x253a4e5c5470fb9 0x2736434843908e6 0xcec3de83a10b19 0x10541ba84eb0ade)) (q (w 0x163c27d8986939f 0x13a427587bd0b22 0x274622387cc930f 0x2fc45349d3894e) (w 0x275e2ab858e93ab 0x24a24ecc5570b19 0x16fc16149db843a 0xcec1d0851e93bb))))) (q (q (q (q (w 0x278627e891e93bf 0xcec4f1c40d1149 0x279e1e0886893cb 0x13ec2c5856f0a3d) (w 0x261e4e7898693d3 0x114a4e7c1dd0b19 0x177c0e349eb81e6 0xa9438145df8b5e)) (q (w 0x27be172870493db 0x1e2a4f8c2df0b05 0x27ce4318357081a 0x27d626b84d909e9) (w 0x27de07a80f90b69 0xb8614f82e1063d 0x27e610182070b5d 0x1eb616c87ad12d1))) (q (q (w 0x27ee07b80fb0b65 0x27f624484850675 0x27fe169829d063d 0x602424c48d1091) (w 0x1b1a500c203040e 0x27be244848713de 0x14f24dcc01b1371 0x163a501c417081a)) (q (w 0x2b42304a0584ca 0x10340544a0788ce 0x2826442844c8153 0xf92505c3cf094d) (w 0x6dc00b4a0d91fe 0x240a507c089011a 0x14fa481c20d09a6 0x148a508c2430aa6)))) (q (q (q (w 0x16244554a1383b2 0x4a40ef8054942b 0x125c09f4a17824e 0xd3419d4a1981e2) (w 0x28763f684649437 0xeec42b804508c5 0x150a50fc3890766 0x17c40fd4a21895a)) (q (w 0x165c149883a9447 0x224a512c2d71077 0x1f8419148938526 0x119c207897a8fc3) (w 0x75c0c4497b88d2 0x1ec63d883b8944f 0x150a514c3f90a85 0x28ae1fc853d04ce))) (q (q (w 0x150a516c1cd1049 0x28ae1fc8a2b049a 0x1c42449c5971125 0xa4c3f04a2f9002) (w 0x133c0d981a08fc3 0x58c19041a1898a 0xff42574a3185ae 0x20ee11b883a9467)) (q (w 0x215251ac3750999 0x225e4488465112e 0x25ea51bc355099d 0xda61dd83b706d2) (w 0x20924bdc3550341 0x1a520c7c197031e 0x8dc29a4197841e 0xda61c483688a6b)))))))) (q (q (q (q (q (q (q (w 0x9da51cc5f103f1 0x8344774a3b846e 0x19bc3d888b691df 0xe1c00447b186aa) (w 0x6c00e84ce947b 0x1f3e3e7833a803b 0x191c202840f08cd 0x70c0e288248c8f)) (q (w 0x10162078404947f 0xf2447a836d0771 0x290e26f84c69483 0x5942cb80c30fc1) (w 0x291e03c8812948b 0x28d2524c993094d 0xd343e64a35869a 0x29364f384a69497))) (q (q (w 0x12ba512c2371449 0xdb41b14a4f8a52 0xd8e1b5836294a3 0xa94191877b1065) (w 0x13a428f4a538b2e 0x18c036869094ab 0x1b8c02f869894af 0xefc28c4a5794ae)) (q (w 0x296e03685d294b3 0x1b3252ec0cf0845 0x297e38486e301de 0x1c4c37580ef0dad) (w 0x229e06788a694c3 0x1c62531c5a70ec1 0x1b43704a65841a 0x16cc2f24a678e32)))) (q (q (q (w 0x116c207840694d3 0x103e4218560880f 0x157a22dc4af0995 0x21ec292440f881e) (w 0x129c1cf812e8997 0xff41b0455f8912 0xfce1f9833a9087 0x1cca535c2ab0311)) (q (w 0x151c3ab4733908a 0x1a9c2a386a294db 0x29be50188dc8d47 0xcca538c54f0b19) (w 0x1402199c37f06fa 0xdf62c7858d0742 0xcea484c5451211 0x1462539c3d507b6))) (q (q (w 0x1cc0044a758a12 0x9ac131853e94ef 0x29ee269851494f3 0x164253ec50d041a) (w 0x137c2904a7f8f9a 0x2a0e02481149503 0x163a1eec3dd0675 0xdd42784a8585f6)) (q (w 0x7f2543c573037a 0xe5447947bb8f76 0xcdc19c83e09513 0x11cc1c3846287c3) (w 0x120c28085929517 0xcd41f24a8d8672 0xf341ef8a56951f 0x290619a8a409523))))) (q (q (q (q (w 0x25ca549c4eb0d01 0x1704335497382a6 0x129a54ac7810a0a 0x3bc3634a978912) (w 0x2a6e23b87b29533 0x129c54ec4310231 0x15762ae833a953f 0x29fc2c7839d10bd)) (q (w 0x214a550c37110ae 0x5b42534aa3886e 0x2a621580a8954b 0x1bfa203c0ad080d) (w 0x15544704aa7860e 0x25a62d0896891c3 0x295246dc49711b5 0x16744c543c98792))) (q (q (w 0x295624d8a5c9317 0x24c24e1c4931385 0x12744764931892e 0x1e6e24b879a91db) (w 0xb824e4c3711391 0x126c4c742e18b3a 0x29662838a58931f 0x1fea52ec5a314f9)) (q (w 0x125434447fb8672 0x28960b08a248d13 0x2a5253ec1831525 0x167444f4a938b46) (w 0x205e19a8816913f 0x1f023e1c59d0f85 0x167c47147c18b42 0x273622189cc91c7)))) (q (q (q (w 0x241233cc59d0cf1 0x169449549058b4a 0x22be2d288ae9257 0x1fe03f80030101) (w 0x1eb2040c4931389 0x169c47744938b42 0x23be24b89aa8f5b 0x240a4abc5a112ad)) (q (w 0x11741c649038b4e 0x64499445d8092 0x26ae17287c09267 0x12aa25dc3410975) (w 0xa9c4b749c58c9a 0x131c4a584f092df 0x2a560bd86909297 0x2aa643f8855094d))) (q (q (w 0x1d6232ac65509b5 0x622555c74b09a6 0xde40164aad84ce 0x13f4207897886f3) (w 0x2ac62448860955f 0x2ace3b085470eb9 0x21a255ac46f0e85 0x134c2b44ab78706)) (q (w 0x2aee1fc853c9573 0x163255ec10908cd 0xdac42a440f881e 0x26fc2b04855885e) (w 0x262a2b0c37d081e 0x160233bc59d0cee 0x19d4484c4531212 0x262e3c985c10c82)))))) (q (q (q (q (q (w 0x159a433c22310cd 0x20aa4dfc59d13ea 0x15d2415c29b0186 0x8dc13c42ad855a) (w 0x15d41568a6a93eb 0x228e451858e855b 0x29ae39681950ded 0x2afe2ba85850a41)) (q (w 0x13ac560caa10a49 0x13ec53f4ac38446 0x261e4c38ac0958b 0x2b1e2c6851b0ae9) (w 0x1b42564c50d0e95 0x4fc3cd8acb81de 0x2b1e5638986959b 0x2b1a567c4df0045))) (q (q (w 0x261c10e8ac312e2 0x1b524c3c7bd12e3 0x153c2ba4ac381de 0x2b2e07e8aca958f) (w 0x261c11184eb157d 0x261e4f0897192e2 0x25e248fc91f12e1 0x8744b885210ae2)) (q (w 0x15c64c3891f05ee 0x1ad248fc2370e21 0x15235ac0cf017e 0x15609781290082) (w 0x25c607980fd0d89 0x1c2a4bcc0f10d91 0x1c2e35786df0182 0x1ad435680c10df1)))) (q (q (q (w 0x2fc35c46b58dd2 0x28e42ea46f9832a 0x1c0c0ca8750930f 0x28e61e8852493c3) (w 0x9ea55fc3f9112d 0xd45164ad1819e 0x25ca569c1fd03f2 0x8341904ad581de)) (q (w 0x2b6611a827c95af 0x2b6e0d2825f0301 0x1e4c16181f304f5 0x17342de86070b72) (w 0xf9c29a4add8b96 0x212c3b487228a6b 0x2b860ca874a95bf 0x1c82571c1fd0dfe))) (q (q (w 0xc72572c75b0bc2 0x1cba531c5e114c6 0x12241f24ae78a1e 0x1ae40ad86e695d3) (w 0x240614a890095d7 0x2034576c4170899 0xd0428583ac95df 0xad60c382b495e3)) (q (w 0x2bce0f181dd0119 0x2bd607e805f027d 0x66a32ac1ab0ca9 0x66e0fc81fb0022) (w 0x15f62b4857d0a29 0x66e2d785db0335 0x204a088c3ff0221 0x189c1a445db80e6))))) (q (q (q (q (w 0xe241db43498b6a 0x3e42d44af780de 0x2bee26f857495f3 0xee227cc5c309f1) (w 0x2bf61e68525097e 0x175257fc3df0a45 0x110c43d49dd93ba 0x1fbc3f989089603)) (q (w 0x11dc0ba87b29213 0x2c161e088169607 0x260e19c84731305 0x1fb2583c0cb0b51) (w 0x2a842534b0986e6 0x102e205854c9617 0x25422a6c4e90995 0x10640974b0d8886))) (q (q (w 0x129c2228a72825f 0x2c462a7858e961f 0x12e425e836509b9 0x20341d0833a89bb) (w 0x63413b4b138a46 0x3d457c4b158532 0x2c1a58bc5af15f3 0x2c4c2534b07818a)) (q (w 0x11cc4344b1991ce 0x64c0c686229637 0x21a258ec1c3038a 0x2c862538b1f8912) (w 0x14da591c559105d 0x199c25485330816 0x102e2d785b70bae 0x1942d945d7831a)))) (q (q (q (w 0x70c0fc466780d2 0x2c9e057824c964b 0x136a594c5550b1d 0x75428b851506ce) (w 0xf7c25344db83a2 0x23f2596c16d1657 0x5ec5054b2f87be 0x2c4e20a8b129663)) (q (w 0x1eca599c3cd0a49 0x1e540fd4b358916 0x149427f89648f2b 0xf5c1ee49658a46) (w 0xdcc53f43d792ca 0xf76120893e86e7 0x24fe284820d12ad 0x1e6a47ec47711f9))) (q (q (w 0x13b419d4b3780da 0x134c3398a7a9673 0x2c6c25346738b4a 0xf6e1ed87cc9677) (w 0x8fa587c177161d 0x138c51c423f8f46 0x28e62d98a008f47 0x1bfa11fc09d047d)) (q (w 0x8541914b3d819e 0x1ee602f87b8967f 0x2a025a0c06d0e5d 0x1b52540c1e103b2) (w 0x87c1eb4b4385ca 0x1ee610587b887af 0x71a52dc50f14b5 0x1a3a2f2c5b30bca))))))) (q (q (q (q (q (q (w 0x154c0c44b4580be 0x143c286872c968f 0x16f44c786fe9693 0x2d3603489fa9697) (w 0x14925a7c2950eb1 0x2d461e884eb044a 0x27b641689ed0d59 0x2136416884d0d61)) (q (w 0x3045a9c06d0281 0x2d5e106867e96ab 0x23e25acc54f0ead 0x65432f4b5b8a9e) (w 0x6b4011465f8a1a 0x96e12d823e8047 0x2d7628785090e61 0x2d7e35282950d25))) (q (q (w 0x25125b0c9390a49 0x18c34b404b8096 0xb943b049458e32 0x1e3450c4b638dae) (w 0x2d9e02f869e96cb 0xc825b4c0fd1235 0x181c30a82c303d2 0x1b520f4c5cb0b92)) (q (w 0x1eec5784b6b85ae 0x8b445f47bb832a 0x2bd657a869e96db 0x124a4a0c6671281) (w 0x7a43cd81ef03ea 0x1e6a249c2d901fa 0x255c4ee85bd03ce 0x3f416c84930f26)))) (q (q (q (w 0x2dbe57c89f88927 0x1efa5b8c0cf0e75 0x1d9a0f6c5cd03da 0x4723dfc6d905ca) (w 0x149208ec003000a 0x8344804b7389c6 0x1e8a5bac5a50a12 0x208413e4225844a)) (q (w 0x124e2d084928f47 0x2d5a410c1c30c45 0x8dc45f4b578b4e 0x2de6106875496ef) (w 0x1cd225dc1950975 0x14da5bdc6f7052a 0x1a0229bc23707ce 0x16ca5bec52103c2))) (q (q (w 0x15d207fc0ff0202 0x13ec47541018aa6 0x2e0617b8aae96ff 0x1d6c3aa85710eb1) (w 0x1c4457a86e89707 0x1d5455c875895eb 0x139c3de4ab98e96 0x1d54107869e970b)) (q (w 0x6140c3822a970f 0x1c2403686de8457 0x65e0cb87129713 0x1bca5c5c0ef11d9) (w 0x3bc3474a999532 0x2bd43a14b8d8d2a 0x2e3e1a0874c95eb 0x2e463a380fd0e29))))) (q (q (q (q (w 0x1b2a5c9c05f0d29 0x297c48d4b959432 0x61c5c04b9794b6 0x130e261842e9703) (w 0x2e6638b80fd0e91 0x23c43e483970a45 0x1a6c07e86949737 0x2e760a0813d00be)) (q (w 0x1d72260c4c10a49 0x26da5cfc761113e 0x2e7c3af4ba186aa 0x207e2e0881e973f) (w 0x1b45c480fd0e55 0xdf25d1c141027a 0x134c40f49cf939e 0x2e9e1aa878a974b))) (q (q (w 0x60c11184e30d01 0x2eae45c8a369753 0x86010842d1111 0x222636480f10e19) (w 0x2eb60ce81b9098d 0x11723d4c7a903f5 0x6fc1bc445d872a 0xde624c8af0837f)) (q (w 0x1e42578c5711701 0x168c53d47918b4e 0x21c6241887094f7 0x229a557c187155d) (w 0xcdc2a648a78936 0x126624c8b548a9b 0x1ee23f4c49b0fd1 0x142c25d47b982ba)))) (q (q (q (w 0x19ce28286728977 0x296a0bfc17f09b5 0x16540f444db893a 0x1eee28587ba83d3) (w 0x29ea4adc5a712b5 0x15544384a5b8a0a 0x29ee5648ae290e3 0x1e02480c5a51201)) (q (w 0x2b8e398872d0e66 0x22ca5aac0f30da9 0x11c443d4b818182 0x1aec0ac869e975f) (w 0x4be242812e9763 0x1b9434d81590d6d 0x2ed60ac868e9767 0x1b5a45ac8b50d55))) (q (q (w 0x253a5dbc6eb02a6 0x214c3b6c4a70eda 0x22d40a98bb49773 0x2eee2228950976b) (w 0x271e43f89c71551 0x1d0200ac8470029 0x129a423c6d301e6 0x142c3984bbd88ea)) (q (w 0x2e923b5c76b0e9a 0x2edc35e45058a0a 0x2ede0ac86a4974b 0xb025dfc3f908c1) (w 0x2f0e16f8bc181de 0x1aea1eac3d510c1 0x11bc3954bc582a6 0xd541e68baa978f)))))) (q (q (q (q (q (w 0x2f264ac833a9757 0x22d4362815f0d21 0x2b2c37248b5976a 0xa9435d4bb592e2) (w 0x11941e584609797 0x11fe083847e8797 0x240a5e6c3070e41 0x1f3a5e7c74b1796)) (q (w 0x2da439547cf8696 0xc3c3744bd18e12 0x2f561f8854097a7 0x2f5e12483ff0a85) (w 0x2cfa345c68b1029 0x234c19d48158546 0xcd41cb885c967f 0x25825ecc8f30766))) (q (q (w 0x2c224b0c5c10c2a 0x99c50245898b12 0x2c2641783b2940b 0x16aa5edc1cb0be9) (w 0x150a2d5c049008a 0xcea056c0ab015a 0xf441dc4bdd881a 0x2bde1e88af697bf)) (q (w 0x163a24dc49b0e75 0x1ba25f0c8a305fe 0x2f8e187849b8936 0x119a5f2c8810e75) (w 0x5d42534be7956e 0xe0c4654be988ee 0x2f8c4308beb8782 0x127624e872e97db)))) (q (q (q (w 0x2fbe374815d0d3d 0x1aca24ec49d0dd1 0x2fb424e4bf182b6 0xb944e54bed861e) (w 0x7f403186a297e7 0x179c2cc8ae30ad6 0xc8c30c866d0c2a 0x1d0a571c84b0b2e)) (q (w 0x2fb424bc6e9092e 0x12543984bed861e 0x125434d4bf58e8a 0x1986330882897ef) (w 0x2f525fccbed0011 0x11c1dc4bd58aaa 0x10c405488dc97f7 0x10e446e40a98872))) (q (q (w 0x4641f8885097fb 0x44c3234bff8782 0xfcc4284647800e 0x281a1f9c383086e) (w 0xfec1b083f31546 0x126c5f68bf901b2 0x46445d4361892e 0x126c3fe846707de)) (q (w 0xcea1f9c3610712 0xe2424d811910b2 0xfcc238847306c2 0xfce1c3846086c3) (w 0xd8624b83610939 0x223a428c2d90d29 0x24ec0c381e11072 0x24ec2808bf988ea))))) (q (q (q (q (w 0x26b2600c98308ea 0x4342e849ad8216 0xce41cb894e9807 0x1d3c3bb89ca980b) (w 0xc3c1b047778ea6 0x10c421b8b3e86c3 0x19a2603c3cd0872 0x2f641a5885d0742)) (q (w 0x19641ba899a8cd3 0x21443ad4c099302 0x1d2424a873690a3 0xe2445d84669817) (w 0x244898916981b 0xc3c5d54917895e 0x1e244ae8b9b010a 0x21844c98383122e))) (q (q (w 0xee40238439086e 0xd845f687c906aa 0x1892023c49d17c6 0x22921b0c3f90852) (w 0xc3c02343f387e6 0x12541df869a808f 0x13cc28b872f0c4b 0x245e5fb86988f13)) (q (w 0x125636684950da1 0x10e4430839d1275 0x2f8e1f781189757 0x126c0238a9d0939) (w 0x165c4d74047861e 0x245648a88a4935f 0xa5411b86610bc1 0x2fb61c188608cc3)))) (q (q (q (w 0x1aea5fbc0470dfd 0x10a41d94c0f817e 0x304624e8bed08c2 0x126a330c2190cc1) (w 0x126c24e8a9d1822 0x191e1c48646893b 0x23c41cb89b90a45 0x30463e48a37174e)) (q (w 0x2e8224ec49d092d 0x1c82608c4af1822 0x5442918905065a 0xf0443881189827) (w 0xe5c6094c15879a 0x10a45fe4c138f92 0x304c2568c0717b2 0x129c43084310872))) (q (q (w 0x304e0bd8a5697fb 0x126e24d8aa30939 0x302224ec29b0d75 0x116443b4c0992b2) (w 0x23d4256836d11ba 0x11c4239847512b2 0x1f241ca88f0982f 0x125a334c6691833)) (q (w 0x1e144fa44978936 0x1e160a484968937 0x1c0c35682a51209 0x24143ac4c1b808e) (w 0x119c1cb8c1b109a 0x1c840a8843b0f0a 0x218424b84a702de 0x1dde3bb87509837))))))))) (q (q (q (q (q (q (q (q (w 0x1d3c3698bf30ea5 0xd843c288968e9f 0x5440ca8ae286c3 0x125c0b7872102da) (w 0x2fdc42687770eb2 0x5bc390816902a2 0x125c1b0830d092e 0x2d8c3ee43618876)) (q (w 0x1c840b481511566 0x119a3bbc49702de 0xd8449d8149072e 0x118a1b0c861092e) (w 0x36c2158145147a 0x218424b836101ae 0x17620a2c4a71836 0x5141fc83f30f0a))) (q (q (w 0x1040294145894e 0x13cc55a858280a7 0x185c3f782e5120a 0x12543908c0b1152) (w 0x6543d043618b2e 0x151416887dc8857 0xd8427d89630b22 0x5bc390816902a2)) (q (w 0x2f1a1b0c497094e 0x165c28b85830c4a 0x15242a584f50b32 0x13d648b821905ca) (w 0x13d4605878911d1 0x15ac26c84d70a8a 0x1fbc336880f0ada 0x1dfc30b86190c36)))) (q (q (q (w 0x21841b08bf50432 0x208c24a8917109a 0x5bc390814510fa 0x129c0a8816902da) (w 0x125c02385990b2e 0x58c34641458876 0x514551887886c3 0xb9453687dc828b)) (q (w 0xfd4452449582a2 0x86452944d98672 0x5160a2888289eb 0x2ae22a4cae10f41) (w 0x125c0b589ed0b2e 0x152437f461b808e 0x186c2a2853f045a 0x185430c85fb0cda))) (q (q (w 0x1f24256884b0646 0x5142cb83950cd2 0x5ac4f6816d02a2 0x280a2a4c047092e) (w 0x15244788491095a 0x15260a2849702d2 0x186e0b081650d1d 0x10a4445881b0769)) (q (w 0x12b405488dd07fa 0x2182054c4970f92 0x152447380a9072a 0xc2424b40a9828a) (w 0x2a4312c7210a93 0x2ff2054c7cd0eb2 0x129c0b7872113da 0x2a4023843b092e))))) (q (q (q (q (w 0x52c5d34789828a 0x1d3240dc431092e 0x1d2a215c7010856 0x14fc116842b1206) (w 0x17ec336856b0a8a 0x212c19186150c32 0x165c3c4881b095a 0x27b40b68151028a)) (q (w 0x125c253816f0e42 0x1d6402380a90876 0x29b45a187c08153 0x19640a583b68f13) (w 0x1a7a3e0c497028a 0x20cc338861f0efe 0x30443a787c10eee 0x5bc39089ed0862))) (q (q (w 0x5440b4816b02da 0x2a40a28497008e 0x21d403a8a0e8eef 0x186c3c4477f892e) (w 0x11ac24883a30efe 0x584481477f8d76 0x1dfc36d87610ea6 0x1dfe35d804713da)) (q (w 0x1dfc3e0c3090e41 0x3044334899313fa 0x1ddc47384a70876 0x2a40a28497008e) (w 0x2f3c3ac46698eb2 0x30443908c070eaa 0x10ec218815102de 0x125c02387cd094e)))) (q (q (q (w 0x2a633480a9028a 0x1af21b0c3610d51 0x1a3a334c6a102ca 0x1a8e35186a71356) (w 0x119c21481470769 0x214c253849708c2 0x2a6054814517da 0x1e14232414597ca)) (q (w 0x2a4226840d028f 0x214c24b84a702d6 0x291c00440a9828a 0xcd44d24145895a) (w 0x220439d80a910f2 0x2d8c55985808eef 0x10dc054477f8ec2 0x15a40dc8830f0b))) (q (q (w 0x208e044808f03b6 0x1e2a43ac0c30e75 0x2a419b836b0296 0x6820a5c4971036) (w 0x125c023834d148e 0x224a43ec81b0152 0x20cc3a7488b8186 0x28d40c581fc8e9f)) (q (w 0x18542f380590b32 0x11dc35d861b0646 0xffc2328c171096 0xecc1c481450216) (w 0xd341dc807510fa 0x11c4f6881b0152 0x1ddc18487210b2e 0x11240544145892e)))))) (q (q (q (q (q (w 0x11d46044145828a 0x1ddc054833712a2 0x179e0a587851036 0x260422c84ad11b9) (w 0x1e1440d80a9066e 0x129a0a2c777028a 0x11d40a244598296 0x1dfa0a2c77708b2)) (q (w 0x1fbc33684c90e9e 0x1f4c30b86190316 0x186c42586a30646 0x1e2c02c8075095e) (w 0x125c2cb837506d6 0x179c40d80a9066e 0x1ddc23b846b028a 0x1326186871488b3))) (q (q (w 0x1d8c36c80c3144a 0x27b422c873f0e06 0x5143c28497008e 0x1f0435d877708ee) (w 0x52e0a584a7092e 0x1e1440d8c010eed 0x52a0a2c1450bce 0x2a605481450892)) (q (w 0x51605484391105 0x1cea0a5c30d092d 0x2a444084598872 0x12840a48be68bcf) (w 0x2a424b81450bce 0x1a8e26f84e4828b 0x5bc39081511115 0x6b453e473f892e)))) (q (q (q (w 0x1d3e56784df098e 0x2cea3b1c853094d 0x2a62f380a9028a 0x1d620a2c4f50e95) (w 0x127c05444f58f12 0x5940a287588bcf 0x1dde54e80a8828b 0xf343aa477f90f2)) (q (w 0x22043bf873a8f0b 0x21ec1f789148eff 0x1dfc05484a30eaa 0xfe442989148f13) (w 0x1f4e3bf80a906e2 0x2a41ec885312b9 0x1a840b189aa9037 0x11c423b8a730dae))) (q (q (w 0x4aa419c0a908d6 0x272c1688b630206 0x2184539839f0cd2 0x2acc419843b0862) (w 0x1c043af875d052a 0x2a424b80471036 0x4ae3c4877f0fa6 0x4ac3b083d310c1)) (q (w 0x206c3aa412b8152 0x1c843bf849702de 0x125436a412b8256 0x27b43ac849702d2) (w 0x125624b816b008e 0x1aec4f6861b09e9 0x11c423b8a73087e 0x2a4023846b0736))))) (q (q (q (q (w 0x1c4221fc7d30efe 0x11c37f869f0cc2 0x13d63d9877e88e3 0x13d408784710eb1) (w 0xf8c1f78a730eae 0x2a424b843f122a 0x4ac3e984950efe 0x43e3ad84970f82)) (q (w 0x11d448a83f91755 0x1ddc3bf80a9021e 0xa4c16c89ae821f 0x43a095c68d0d2a) (w 0x10fe441810f8872 0x26c2238c0a90f0a 0x291400484d10316 0x5140b289ad11c6))) (q (q (w 0x1c4435d81190432 0xf3c1de85990d3e 0x10fc60184710152 0x1cec2f3877f092e) (w 0x152439086ff021e 0x1f5c0544495808e 0x16ea24ac43f092a 0x59452283591216)) (q (w 0x16642cb8219028a 0xf3c3538471077a 0x2a408c89ad0012 0x10fc2f3877f1806) (w 0x1cec3b3829b092e 0x11c24a8705021e 0xf9424a86c30c4a 0xc3421f80a90782)))) (q (q (q (w 0x105c08c4145892e 0xf041e6814510e6 0x51605485e7087e 0x2d8c3ae80c31075) (w 0x11c38086bd0e26 0x11c624b816902a2 0x4ac10c891f0e7d 0x43c39d86bb0186)) (q (w 0x11c3ab86ff02a2 0x1b6c0618a248257 0x1c1436187170eca 0x125c0b484710256) (w 0x11e023810f0e76 0x51a087c85309b1 0x1dfc251811907ea 0x1f1c526412b8152))) (q (q (w 0x1dfc054812b028f 0xf34023412b828a 0x10fc09580a9079e 0x5140a3877e808f) (w 0x10fc023812b8152 0x4ae095843e808f 0x125c023872102de 0x129405440478296)) (q (w 0x27341ce88d8828f 0x51c3d9845f10d2 0x11d40a280a9122a 0x24b20a3c77f008e) (w 0x2a41e083cd078e 0x51c3bf8475028a 0x5ac0954047808e 0x2082023c497008e))))))) (q (q (q (q (q (q (w 0x24043ac40a9838a 0x51630d83608257 0x1bd20a3cb1d04f5 0x16743b0414b909a) (w 0x12743ac43618b46 0x1d0c59b872e8783 0x168419086150b92 0x16742cf875e878f)) (q (w 0x5740ab868e887f 0x1b545e286e888e3 0x174c030869a892b 0x11c5e8804716d2) (w 0x1c8416c83c6892f 0x2c4c10086e90eb6 0x58436a43c7893e 0x13d6390849d8d76))) (q (q (w 0x152637281570da1 0x1b2c35881530dc1 0x1ba40ab86d48b2f 0x27f42ddc5970b33) (w 0x1aa22f3c43b086e 0xa6c40f461b82b6 0x11c36c86a90d8e 0x11c5b6898a8c4b)) (q (w 0x1d6416f859d0cc3 0x2422334c9710daa 0x11c4ab473f8fc6 0x6542f681fe8ebb) (w 0x181439f45ed808e 0x1a1a39fc6150c2e 0xb64390439b8736 0x11c39f46618cc2)))) (q (q (q (w 0xa640c8827a8d0f 0x1cfe0ba8b208323 0x1d9a3b2c59f0ea9 0x3cc343436186c2) (w 0x80416c86250bc2 0x2c4c39089ed09a2 0x1fdc235830f1162 0x298c5aa86868eef)) (q (w 0x1d5416c820d13da 0x143c3bb8721061e 0x1fdc21d849f08d6 0xf1a343c72f0872) (w 0x2d7433043c78bce 0x11ac3438971078e 0x2ac43a184390fee 0x179e0ab861a878f))) (q (q (w 0x2b9c3a183090cd1 0xf1e1e3843908d6 0xf1a30dc59d0eb1 0x1a621e3c75b1562) (w 0x198638c86e302ba 0x19a639085a50eb1 0x16ba2e0c0470b81 0x83418e4687853e)) (q (w 0x1dfe3e282c48eef 0x1e163ac85a30ea9 0x1e2637785a30dd5 0x1f063a885a30e99) (w 0xf1c3e9c4370f99 0x1e5e3cb8722878f 0xab23ebc9ed0645 0x1f8e0c484ad09ce))))) (q (q (q (q (w 0x19fa40dc3070df5 0x1694393467f808e 0x27ba3fbc7f70ece 0x1efa095c0470256) (w 0x1c8433f89ef1202 0xc2c1cd820115ce 0x1aaa3dfc0470fee 0x2b9c2f3862502c2)) (q (w 0xc2c3df84d10b2e 0x1c443fb830d1162 0x105424f843b0922 0x2d744904597878e) (w 0x8340954625808e 0x1c844f6862516c6 0x12445ae87f70616 0x4ae2cb83c70e22))) (q (q (w 0xc3435581610d89 0x1c4409587210bce 0x1c82095c43b078e 0x10c409544918b32) (w 0x1b6c0ab87268257 0xf1e1e387108b2f 0x1aca1b0c43f06c1 0xf1a21fc6cd02a6)) (q (w 0x1d6a095c12b060a 0x166639083c78b42 0x1a4a095c4390255 0x2f22312c69d032a) (w 0x4aa244c4850912 0xc14388412b9562 0x65437c86e68f7f 0x20860ae88ec8fef)))) (q (q (q (w 0x20ce3a681950e01 0x4aa41dc0610d29 0x11c450412b8fa6 0x1cce3998734909b) (w 0x50209ec0470279 0x11c2104141808e 0x4fe023813e8843 0x11520a1c0470285)) (q (w 0x11c2294455808e 0x1096023842488a7 0x108a213c047084d 0x11c22b4423808e) (w 0xeae02383aa88af 0xea21d6c0470759 0x11c1d743a9808e 0x174e02385d2875f))) (q (q (w 0x1872402c0471009 0x11c44f461d808e 0x21f602388b290f3 0x231a440c0471189) (w 0x11c3c34883808e 0x19e602386788f0f 0x1a122eac0470ba9 0x11c4604685808e)) (q (w 0x1e4e02387929117 0x230a2cdc0470b35 0x11c48d4893808e 0x228602389ea913f) (w 0x2a4a298c0470a61 0x11c4b948a9808e 0x23060238acc9167 0x22fa33bc0470ced)))))) (q (q (q (q (q (w 0x11c56e48bf808e 0x23160238ad49187 0x24fa463c0471201 0x11c4c348e3808e) (w 0x197e023865e9203 0x27723ddc0470f75 0x11c3dc4903808e 0x124e02384928f73)) (q (w 0x2752484c04716e9 0x11c5ab490b808e 0x245e0238b76922b 0x1ea248dc04715e9) (w 0x11c28247a9808e 0x247e0238b9e8a0b 0x2e02490c0471739 0x11c40f493f808e))) (q (q (w 0x255e0238b96903f 0x1a2a4b9c0471745 0x11c5b4468b808e 0x262e0238b52930f) (w 0x248a023c04712c1 0xf3429188d1072e 0x25bc0da82b091a3 0x137c57d8525055a)) (q (w 0x10920dac4ff095a 0x23ac25642b18c72 0x14f443d8869036a 0x16620dac44b0a82) (w 0x23ac26f84ff055a 0x25f443d8869095a 0x303447b4923888e 0x137c35184c5079a)))) (q (q (q (w 0x2adc4c048f78872 0x68a4b0c439079a 0x5b418841a38506 0xcb40c482290486) (w 0x4b4186817c8487 0x76410f824d016a 0x90e1968243030e 0x24e403f802f0049)) (q (w 0x90c120830f050a 0x148c27580090346 0xe644cd845f070e 0x2bc4be844b072e) (w 0x111c21c896106ba 0x14a012c869094e 0xe9404381db024a 0x9fc3d5402f8a46))) (q (q (w 0x1b9c25d86e280a7 0x1e34328813d0dba 0x1ad4211863b0c6e 0x13ac0c482410e76) (w 0x13fc029857509a2 0x3ac1668149005e 0x21a40a8802508ce 0x25841f1844b094e)) (q (w 0x6d429f80af11ee 0x21ec21c892311f2 0xbe3148422804b 0x1c8203fc1950f45) (w 0x25f434085531252 0xf1c012856f088e 0x21a4403844712fa 0x96012856f10f6))))) (q (q (q (q (w 0x23e2043c21d12c9 0x110c0124125968e 0x12b409240258eae 0x5263f38426824b) (w 0xe8411188eb0249 0x1664043833b1626 0x10e4221875713a2 0x214c012849f088e)) (q (w 0x2ee2012c025088e 0xc9c2a684430872 0x301419d4087864a 0xcc425284a10a46) (w 0x4941968bb8824b 0x21c2218439088e 0x2c32043c0250a52 0xcac194854d10a6))) (q (q (w 0xc1c36e4087810e 0x228432185bf107e 0xf9c4b8846f05be 0x1b9436286f10dbe) (w 0x20fc40d41258ae2 0x24fc16f85cb0c0e 0x15c436887490d6e 0x5e401281251596)) (q (w 0x21c0a8816f02ea 0x4f43bc89788347 0x173431a89c2836b 0x940438125036a) (w 0x4960a8816f02ea 0x21e04381a30e19 0x21c09283070d69 0x11640bc816f083a)))) (q (q (q (w 0x1d943ad4087860a 0x68e0308140824b 0x2dfa0dac05f0281 0x2d920edc86907a6) (w 0x24c41db864300b2 0x4fa121c3e310da 0x3bc518827f8eea 0xb3603783b8850b)) (q (w 0x4fa195c06d0759 0x1e540a0435d81de 0x37a1d2c05f070f 0x7e206fc003000e) (w 0x69451643c7834a 0x7ec04b80390026 0x17c40a0813f03fa 0x22da009c25d0f1a))) (q (q (w 0x13f4509409787f6 0x23ac0ee836e88b3 0x66e1e3819a83bb 0x187c19180130641) (w 0x38404a813c878f 0xb4c18e40958176 0x7142d98181051a 0x7ec0c681930386)) (q (w 0x2ee30f85f103fa 0x50c250c78d0ba9 0x13ae58e81fc8977 0x256a27fc48b1615) (w 0x17542e0861f0cea 0x15b229fc5a105b2 0x18a630c866d126a 0x1c7231bc5091229)))))))) (q (q (q (q (q (q (q (w 0x564358463b9386 0x1a061e681dc8c87 0x213222ec45d0769 0x18e4040476587ce) (w 0x1dd61f384568103 0x1d52134c2690b1d 0x18f422b47798b4e 0x1e5652588f28c7b)) (q (w 0x149427d84e91249 0x226a3d1c52306de 0x27a231ec0f10c7a 0x21a433447ab9326) (w 0xb0a40dc3d3100f 0x52a0e7c1d5039e 0x121c4f4414b93da 0x19a440d8599100e))) (q (q (w 0xbe11b802e83ab 0x16660b68a73094d 0x1de2334c15b0931 0x9f20eac72103aa) (w 0x8dc1624779846e 0xcdc19c892c900f 0x21b61c988a49037 0x114a44dc4fb1149)) (q (w 0xbf42c8463f8c7e 0x17044a648f789fa 0x248e02f813e922b 0xb0a492c3951195) (w 0x56c3f042c38f8a 0x203c2cd4929817e 0x24d65bd87189263 0x1cda49cc0c10845)))) (q (q (q (w 0x56c44c493f8b3e 0x256e31c8426929b 0x50a4b2c1570d99 0xf44291497980da) (w 0x247648e85d4934b 0x26ae54789fd1775 0x1f2a080c2ab0201 0xe0c50d42ab82d6)) (q (w 0x26b61e283b70772 0x1f3223cc4791035 0x16c240dcb0f0892 0x221419d49af84b2) (w 0x2cc40bd889d09b2 0x61c2ad837c9363 0x151427986728ab7 0x120c27084ca8ce7))) (q (q (w 0x5c44d544e18f9a 0x804268877c9357 0x1e3a3bec5230a3e 0x1fd4377478f8a1a) (w 0x1a4c5c586c68feb 0x5bc0bd81750dba 0x2e1c0fe49cd82a2 0x185433588ae93ab)) (q (w 0xd04158879293bb 0xe7c09342b18a16 0x744130882493d3 0x25407081a9001a) (w 0x360a080e30646 0xc7c10882150d0d 0xdac4c940958642 0x1192070c3b70772))))) (q (q (q (q (w 0xc7a071c4611506 0x754445400d801a 0x7462a4871c8353 0x8463ad846f0da9) (w 0x85636a81570e41 0x98638a82950e0d 0x2922237c0e1094d 0x1b222a4c3cf0892)) (q (w 0x1a1e36286d111b6 0x214a46dc38307c9 0x27be58789eb8892 0x1b543ab81570f85) (w 0x1c843ad86e90eb2 0x4c36247c38e86 0x1d2450c86f08027 0x19fc48a801305ca))) (q (q (w 0x1b62009c5d50f1a 0x2e52172c72502ae 0x7542ea80130f1a 0x8540ea80130e3a) (w 0x90c2a140138dd2 0x62425f8157048a 0x1c843ad86e90012 0x89410f88b10e86)) (q (w 0x1b544088ac90766 0x1f2c1e787c30026 0x28344f785490402 0x164587844b0892) (w 0xedc03a806f00e6 0x2a9a009c549079e 0xcf439d86e90c8a 0x1d440883cf0766)))) (q (q (q (w 0x10ec2258361076e 0xf3c2a48013044e 0x3f438940138f96 0x78450a42438e8a) (w 0x152646785d4848b 0x1f0e0c184fd1011 0x1a923e5c2371125 0x2f0a449c68d0536)) (q (w 0x1f140a148cf8f8a 0x284e5e180ef141f 0xc8250ac2d30301 0xfc02b427f84fe) (w 0x261a02bc08f0122 0x17c3d44a19817e 0x122c0b884a69437 0x15d42ac886a944b))) (q (q (w 0x213e1e2884e90d7 0x6d2516c05f1009 0x215c5894a3182ba 0x1bac52c8690947b) (w 0x291e47f8868948b 0x108a31dc63b0e35 0x1e4a38dc2b10ffe 0x299439847ff83aa)) (q (w 0x1b9c1d2869c9493 0x1b6c1ae86f09497 0x3040a04a4d8e2e 0x1286250879a94a7) (w 0xeb23cdcb0103b9 0xd9c32a4a63877e 0x5cc1e78b208cab 0xa9c2a98afa94cb)))))) (q (q (q (q (q (w 0xdbc20b887a854f 0x30c2124a6d95f6 0x16ae00185aa94fb 0xe4e1dd83930771) (w 0x21f2541c54f139d 0x17c52948cf919e 0x1b1434786a90d9e 0xf3c47387f88d9f)) (q (w 0x24fc39847f982f6 0x186e30d875a91cf 0x504385835d0d9d 0x24fe0778a1a8d9f) (w 0x2ef425389c90f99 0x167439a4a1b879a 0xff406c842e94a7 0x2fc43714a9386aa))) (q (q (w 0x1ba42388720953b 0x262623e898888e3 0xcea559cb390995 0xfbc50e4ab5901a) (w 0x2eac3b64a1d866e 0x12b23b6cbbd082e 0x130e51483f90986 0x2ade2aa83f50a81)) (q (w 0x1092166c2cd0bfd 0xc243744ab98fce 0x2b562a7853c959b 0x21c2043c08703a9) (w 0x11f413648718672 0x16862d0896684db 0xcaa2d3c5a715ad 0x122c432432b8a1e)))) (q (q (q (w 0x141e2838a6292cf 0xfca531c3a11809 0x5dc00943f38ffa 0x1ff62d288148027) (w 0x17b240ac13112e5 0x55c14245ed8a1a 0x213e19b884e850b 0x1642166c0030599)) (q (w 0x168c2be497389f6 0x1df62d2877c8afb 0xeda023c5a5008d 0xc822d2c3cf00ea) (w 0x141256bc31303aa 0x143403f45058b46 0x2b7624f8baa80ff 0x9fe02f820b04fd))) (q (q (w 0x16ba008c01104b5 0xe84538425b9292 0x20d436e49498b1e 0x2b8e1ad89b6906b) (w 0x26ee3b789bb076d 0x86e2e185f30435 0x1c522e1c3df0d4d 0x29842d186d901de)) (q (w 0x168c35045f38262 0xf4c4f14af58d4a 0x1d224f1cbbd12a2 0x1a92585c7470b3a) (w 0x275a589c6a70b3a 0x167438b49d785e6 0x168c36b4b398e2a 0x168c38a4b3b8db2))))) (q (q (q (q (w 0x167c36b4b438e26 0x4ac47c4b478db6 0x2d5643d852296a7 0x7840ec8b010a45) (w 0x2d8e502818896af 0x2d9635782a50e29 0x1c225b4c29b0f0d 0x2db6371872b01fa)) (q (w 0x2dd63a180fd0e21 0x2dde56582c31181 0x200638888010e41 0x22264608889027d) (w 0x92e1fe824b0a85 0x9ec11fc257047d 0x20d4377454384fa 0x98613086f29183))) (q (q (w 0x1c0439182950ebd 0x2dfe2de813e96f7 0x236220bc4170ac5 0x16822b1cb1103c2) (w 0x286435948d9852a 0x1b8c39586f70e12 0x1bac03687309433 0x2a162ab8a849703)) (q (w 0x11a25c5c3410841 0x11fa202c467080a 0x2e3c398447f8712 0x105442b89de971f) (w 0x28145ee854093bf 0x19fa5cac1890aae 0x2fec4d04b979096 0xcea5cec34b105e)))) (q (q (q (w 0x16ea4b9c48f12e6 0x2a6a5cfc2eb05e2 0x23fc43041098212 0x122c442885e9747) (w 0x2eae053825290bf 0x1eea5dcc44b0b75 0x1d623ddc063041e 0x20c639086ff1062)) (q (w 0x1df2538ca710ead 0x25c4364477d852a 0x2b2c38680f181e2 0x2f160aa86d49597) (w 0x1f9c49c4bc78d3e 0x88401480568fcf 0x15e27e88408053 0x1c625e4cacb0dd1))) (q (q (w 0x1a4a5e7c6cd05ae 0x33c2de86f711da 0x2dca476c89f0f26 0x197429a4bd18446) (w 0x14d63318607107e 0x164232ec0fd0e85 0x57434d4bdd85a2 0xf942dd4be58e3a)) (q (w 0x1c6424c86b097cf 0x1bac0ab86d697e3 0x2fd6106851697e7 0x1b2a5fbc087168d) (w 0xa6c15286c7060e 0x2a7654e871897f7 0x12f2134c26b04d1 0x6662ca83450332))))))) (q (q (q (q (q (q (w 0x9ae07982d71205 0x1aa21a2c0051085 0x2c942d744bd97f6 0x210e146829113f2) (w 0x108256cc0c915b1 0x1fcc31a84570c92 0x2ca2324c88b0d0a 0x27f4432448d891a)) (q (w 0xebe31683ae90cb 0x1baa592c3f91265 0x2ca639186a102ba 0x190e34b89ab0c85) (w 0x5745fdc9ab0d19 0x29d2321c64302b6 0x1aea498c5091262 0x17c1e34a75929a))) (q (q (w 0x253435c4bfd8416 0x1ba239cc6e70e72 0x1afa53ac73b14ea 0x1afe376873d129a) (w 0x1b92376c37509dd 0x279c590473d97ca 0x1a8402f86ea97cb 0x212c3b989149803)) (q (w 0x1b040ad86ee9807 0x3026009808e980b 0x24924a4c54f1291 0x2ff42ea492590ae) (w 0x1c2c44f86de9817 0x90c4a686bc981b 0x2c5c44c4c118dd6 0x1bac103820313fe)))) (q (q (q (w 0x187c31b867f0d7a 0x137c4d94c178baa 0x307631c84229837 0x1d6a5f5cbeb10d1) (w 0x172448d4c1f92d2 0x4b416883210c2a 0xa2412080b51096 0xc2c08e8bcd03aa)) (q (w 0x544492844317d6 0xc3c18387fb02fa 0x112c0028c1b150e 0x279c46583990bb6) (w 0x26cc1ac819f10d2 0x12bc4f388130032 0x2d5c5cb401991ae 0x291c09682d10602))) (q (q (w 0x4b6564830703aa 0x28bc5e488bf1819 0x129c5648151025a 0x111c43489930732) (w 0x6418381d5045a 0x112c05a8bcd023a 0x2d608c88cb000a 0x153c05a80191441)) (q (w 0x142a884030aa6 0x64256853c816b 0x110c0028403016a 0xdec4668772816b) (w 0x1fcc39d87570eea 0x7542de87930b96 0x232a08ec019060e 0xf3c320877506f6))))) (q (q (q (q (w 0x248c286868d0ffe 0x47439c86bf1132 0x1cec5e6830701fa 0x291c490411d8032) (w 0x1ffc44f85bd1596 0x2262096c1d50a1a 0x90636186f11732 0x305c100854d11a1)) (q (w 0x16f400582d912d2 0x7542ea861f0ffe 0x111c3d588688603 0x243a190c8cd079a) (w 0x232c22388691326 0xc8460b89e705a2 0x1ffc2de83010482 0x6418381d50016))) (q (q (w 0x2e2258bcd0e76 0x64373811d0e81 0x2a05ac44b016a 0x1c3a005c0b50a1a) (w 0x2c38586df025a 0x2e2258019060e 0x2c0a88be50b75 0x10e4187844b060e)) (q (w 0x6458288688017 0x2e21c830b0016 0x218a00cc82f17b1 0x10ec2dd40b581ba) (w 0x16ea08ec30701bb 0xeca096c3070892 0x2b2c31f42419512 0x91e11682471052)))) (q (q (q (w 0x2c41f188110c91 0x45c4d2809101ca 0xe841d181d11596 0x92409683e510a6) (w 0x1cec0a881d50616 0x4c06983cf023a 0xc0618385bb08e2 0x91c058830b022d)) (q (w 0x74404883e701ca 0x214c1d1840105ca 0x4b41f284450896 0xf3c08e873b02a2) (w 0x206c2cb801301a6 0x11ac18384710b76 0x16ec58783010eae 0x3022048c30708e2))) (q (q (w 0x9e1e78073004e 0x4c0468043076d 0x244013800900de 0x11c42dd8151079e) (w 0x142448a4027860e 0x6f44a54043841a 0x144c2bf4091898e 0x18cc22940e5863a)) (q (w 0xbe1f3802e822f 0x228c2568b850559 0x153c2438b5b0b1e 0x27ca08ec8690886) (w 0x28dc4bd8991003e 0x215c60c812a803f 0x12fc053842e825b 0x2a32123c53d0a82)))))) (q (q (q (q (q (w 0x29cc42f812f009e 0x13e24584a711fe 0x1f92097c0bf0749 0xab605f88b30536) (w 0x21a2180c1551245 0x214c5dd4321913a 0x2c6c5864401951e 0x1f44275893e88a7)) (q (w 0x262a275c35d0b9e 0x120455e4513817e 0xbbc27e85908aa3 0x81c15089148aa7) (w 0x2c3c0098a3c8543 0x227c04d84568b2f 0x26e3c9864101ee 0x9ea025c04b0b21))) (q (q (w 0x1f141ae45c98536 0x13041dc46339786 0x18fe0bc87d88983 0x11a324c1d309f1) (w 0x290c55446bf88d6 0xa940234739879a 0x1f1619a88d28f57 0x148a3f2c0f30d95)) (q (w 0x21ec27d8591064a 0x217e16f86769027 0x2e72431c20b0d19 0xdc442948b3866e) (w 0x8640ae875c9197 0x232e465812a919b 0xafa468c9490ead 0x234e11b8a3b03ca)))) (q (q (q (w 0x1c02487ca290ead 0x1e52490c6bd0186 0xe1c374479588ea 0x174c0778b929317) (w 0x26962e98b45113e 0x2544196817915dd 0x163c58885550f0a 0xb0429a82d10eae)) (q (w 0x14d6303873b01fa 0x47c07183e314a9 0x16cc308809305ce 0x15dc12e81810f5e) (w 0x47e2e686350262 0x3bc3d981750da9 0x1d0c08f82c101d6 0x181c39d83130a6a))) (q (q (w 0x1bfc0e186230b96 0x47e18281c5060e 0x1aec1a187d50e5d 0x223a1a1c29b084a) (w 0x2b1c273811d0f7a 0xa2c1a187590a9e 0x193c0cc8ad10e96 0x173425585b90c6a)) (q (w 0x1d5c2db81430c9a 0x33c11b822f057a 0x64c03481c30e76 0x1b5459a87428333) (w 0x3ac07780fd02a2 0x6621a1c1430282 0x9f456881fd034e 0x17342e785b90fa2))))) (q (q (q (q (w 0x33c03481930686 0x7f20ccc5950e76 0x16e40c68ad1034e 0x12ae2e787d10b9a) (w 0x228208fc475023d 0xfa404f82e70242 0x6043d785b30c22 0x1d0c07e82c104ba)) (q (w 0xc4c31188df023e 0x10740e281c30aee 0x16e42e587f30c0e 0x1f5435d409f8b9a) (w 0x2b4403682970e5e 0x16e404f818d0956 0x1e1204fc5950b9a 0xf3c0bd89d31436))) (q (q (w 0x1b402f872f0d3e 0xa6c0a382ac823f 0x1f4c588412181de 0x102c04f87570e76) (w 0x198c0ca85650eb6 0x172c30382c105a2 0x16bc57c81f10286 0x2c740c981c3031a)) (q (w 0x51e0ea83070dfe 0x15e43aa85330049 0x198c16081470b3e 0x12a40a185cb0c0e) (w 0x16dc2d7864d15f2 0x64c0c681f10386 0xc1c37f8b1d032a 0xc240ea414783aa)))) (q (q (q (w 0x121443d8b20852f 0x10e443a85dc85cf 0xb9c36a80f305be 0x1aec3a58195161a) (w 0x12bc22587430e9e 0x2e0c294823708a6 0x15942b88025010e 0x1d540ea83070dfe)) (q (w 0x1ba44b882ac890b 0x1bfc0ba816f0daa 0xd0a156c1d5060e 0x47c05f89f50fd6) (w 0x12ae0ea83070dfe 0xba257c7d312b9 0x12bc39d802f8186 0x1bfc11b829b055a))) (q (q (w 0x278a156c1d5060e 0x1d0c273ca1b08ea 0x12ac37482ad02de 0x75418386ff0536) (w 0x17342dc8120855b 0x1b5437488c5017e 0xc1c37f817502de 0x27c0a1412183aa)) (q (w 0x1bfc08f80fd0332 0x2b340ea83070e76 0x139c39d87430186 0xc1c37f8121095e) (w 0x1f345dd409f83aa 0x27c35d8179151e 0x12143ac859d0eb6 0xc143aa81d50e22)))))))))) (q (q (q (q (q (q (w 0xa3c0a3409f83aa 0x13ac402890b0243 0x2e1c374811f017e 0x5bc35d86d50d3e) (w 0x5440bc817502f6 0x1c4418386ff0b2a 0x1e142cf875b060a 0x51e0ea809f0a22)) (q (w 0x1d5c4ea887114e5 0x1bfc2ca8237163a 0x7541828711060e 0x14443c2814713a6) (w 0x51e04f859f0eb6 0x51c13e812104f1 0x17342e785b90fa2 0x1bfc08f80bf0686))) (q (q (w 0x1d6c1828711060e 0x27c28887850b3e 0x75435d8acd03aa 0x27c28887850896) (w 0x4865298736813f 0x51e353859f0d41 0xc1c382859f0e01 0x167c375419983aa)) (q (w 0x168c381428f8de2 0xd0e0ea83070e02 0x5e4361859d0d81 0x2a9c0ea44ab83aa) (w 0x14d62ca85ea89d7 0xdac45a84cd1495 0x62c0ca87cd07ca 0x75418485950a6a)))) (q (q (q (w 0x1ad22bcc48b090e 0x75418384af07ca 0x99c2c6851b0af2 0x2a9c5b18189090e) (w 0x8b404f8309065a 0x87411382230402 0xee452b44af83aa 0x98c4ed451b80b2)) (q (w 0x1674381457983aa 0x2c4c1d280bf0e0a 0x5bc04384ab0fea 0x754183859502a2) (w 0x12f448586a88957 0x100454d88b50eb2 0x3ac07780fd1616 0x7ec2f48607058a))) (q (q (w 0x1fd45898b3900be 0x12f604f84ab0b2a 0x1ba431288b50749 0x1ad4253853513fa) (w 0x15d421c84470a3a 0x2a9c25e8afb0896 0x15e425583050612 0x89c10e8aad095e)) (q (w 0x75418385950446 0xe96100822d013e 0x2c84094837113f9 0x263c0aa8b470253) (w 0x17bc21c85bd0e76 0x9340fd80ab0146 0x16540a3822b00be 0xc140cc8201060e))))) (q (q (q (q (w 0xc241478361065a 0x167c361422b83aa 0x2d1c1478153174a 0x1b407088e68957) (w 0x1ad4255838700b2 0x29cc19084390896 0xa3c221822b148e 0x75418385950612)) (q (w 0xe9404f83610402 0x2cec49f8af48457 0x16540a8817502f6 0x55449f44af83aa) (w 0x2bd4110894a897b 0x1e3c180818b0f82 0x18343e885bd03f2 0x2cec2f982c50c16))) (q (q (w 0x14ec5a1878909fe 0x273c133824f1506 0xc14184832d154e 0x165410083a50456) (w 0x8b404f81d5060e 0x65404887c083f3 0x18242dc82770316 0x13fc14585f3058a)) (q (w 0x1e241828b430662 0x2461a181d50612 0x17c35e813b0ebd 0x12bc2f98af5041e) (w 0x5440bc817502f6 0x2d0c3c483430122 0x2460ea8309060a 0x13f427d8ab31559)))) (q (q (q (w 0x1554048887b0a46 0x1e12048c22d0a76 0x14f42c784ad09c2 0x93c12680af0122) (w 0xc140fc809f060e 0x2f645a9409183aa 0x1f34270836d095a 0x1dfc444413b8906)) (q (w 0xc2418282219596 0x1fc373422b83aa 0x146c388822b0dba 0x1f3427086b506da) (w 0x94c5d580af10aa 0x5ec25185250276 0xe6c245815102f2 0x28141be8331111e))) (q (q (w 0x2440c3826304ce 0x7e4116809f060e 0x1fe0ea8309060a 0x93c048c94910d1) (w 0xc1c03f85710ab6 0x2b1203fc1d5060a 0x15cc198413b866a 0x269a133c1d5010e)) (q (w 0x1b409083019482 0x2a4429282670fea 0xabc00b426780b2 0x23c19883b90376) (w 0x239c0a3817b079e 0xd84147806d00be 0x1ce200bc05903aa 0x13040bd8597003e)))))) (q (q (q (q (w 0x17c0908b1315fa 0x2ea41b787f500da 0x5c54882671286 0x5e0ea830700b2) (w 0xcec0c38a03049d 0x2bf41db83970a06 0x227403d408f92b2 0x61c00388ab0a06)) (q (w 0x6ee183824f04a6 0xcec1d0863f0899 0x7c00e81bb1406 0x7541848305060e) (w 0x140c3824c8377 0x1fe41cb85ff0a06 0x23c0dd84bf10ee 0x148c1848305060e))) (q (q (w 0x25640ea8ba90a4a 0x7540bd8b18811f 0xf9445a822a8377 0xc241d0885313fa) (w 0x2efc129426783aa 0x25d41cb844d015e 0x5d411589e50672 0x99c253815102f2)) (q (w 0x8b41838959011e 0xc1459c83090fea 0x23e0dd852303aa 0x8ac0c28a070499) (w 0x5440ba84ef0cb2 0x8b418384a706ea 0xc1459c83090fea 0x2bc46e434383aa)))) (q (q (q (w 0x61c19b824f049a 0x12b41a188ab04ce 0x148c29281bb011e 0xc243fa822d060e) (w 0x23e0ea83051672 0x2ebc4fe8bc70455 0xc1459c83090fea 0x6ee1ef83d903aa)) (q (w 0x1c0558a171169 0xcc402983e50832 0x936184830502a2 0xcc4159841900a9) (w 0x75418381751356 0x1364057825280ab 0x93402a822b114a 0xf341ef887b0376))) (q (w 0x1fd459c808f07a6 0xc24182822d060e 0x98c127405583aa 0x21c01283310a52) (w 0x754182830700aa 0xab 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(5,136903090692231),(6,435608955239042165295211332876884611612682),(8,289712425718690018831466881034),(9,113811332997265),(10,62870636630567371377090700),(11,9298005786647187169295),(12,74962293182698312127078598),(14,127008760782983),(15,8523413693780991590568),(16,13826056343),(17,8560329705972183736487),(18,136905371951218),(19,7637776292119451017247),(20,4300385880692834866341770484220049),(21,900811744359817350),(23,34759975013187610843996185),(33,576522879072927776),(35,76472675203013759916769312),(37,9335043406478376927403),(39,9335133468572433752209),(41,102266997989522),(42,623994624517245452770706014222),(43,9335137995814782705837),(63,139100838846593),(64,1932107468168159302),(72,139104933011644),(74,960738189273935717818408632337),(75,8523382168583599734931),(77,38689684921232599860633619),(79,1056811),(80,544757697290793403921059741836),(84,2176963526717664985094),(86,133605830647955),(90,968389382498607239),(93,8782600304279088732794036334772238),(110,968379483605401633),(111,963857191877664907),(112,121509995208846),(113,66499000698567076326113426),(114,63144820487807105766540395606845128760),(120,6862900449929091866651),(127,1824007880823758854),(128,1121529913448865973),(130,1094495670428213395),(132,120409073909917),(135,1094495120270147784),(136,1094495670428459155),(139,1544785255830536218),(140,14228791503),(142,9335174031209542631617),(143,1139516817254113295),(144,1135043459364692046),(146,16913399937),(148,9187325313408769933460),(149,1094496220117393614),(150,1094501717876883671),(151,272363433143879961483692679185),(157,139104395829436),(158,1288047087694594070),(159,1288047087694594062),(160,1288047087694561294),(161,1288046537603203086),(162,702645114417717281),(163,1135039057157431312),(164,1292580927314640918),(165,1116998272919207993),(191,7464818089662154145023577603678253),(192,222104838832168),(199,3800263490556664102922),(200,11437526317883373985814),(203,1080966174814453809),(204,138554572283958),(205,6125560077941158823912964941512746),(208,1040455772025569414),(209,10551893412126692392977),(212,27918860398),(216,9298280541963484373200),(218,1288047087694561297),(223,128103306305670),(231,1414190210337841178),(232,8043645194137707954209),(234,1572993),(237,139104932995303),(238,1121528813870252205),(244,86744523027300971893227546),(246,10588931028657937719318),(252,103366106947713),(264,138548934844507),(266,105563585519647),(269,33852284366665173325643792),(272,36225235804561439445413737758302920718),(274,1085494517682217105),(287,34456525938062699905761286),(288,995415378376646854),(289,8855419042361449373723),(290,15906611389),(291,73753441163577923699622035),(293,1094498968694907027),(301,5128429063863818928134),(304,9150449853955188408377),(308,139102986379445),(309,38689684921227653870338077),(310,9335169527061702992077),(319,38688024574631287741169681),(322,316932297278558078622482178062),(327,1135039058096955422),(331,1302657),(336,4722861914565535596569),(339,9187573055923462529205),(341,139102113751193),(342,76473450002299703406321689),(344,576517382991372310),(346,1116998273120706712),(353,1292566082363932698),(357,6973675491067398676618),(358,936862535235387531),(368,11806479223652350337056),(370,9150449837458353037343),(371,1121528813198770333),(384,76171477306276165937913998),(400,136903963189393),(405,1504246261309030431),(409,27506272503543844001349638),(418,8966153565948462940307),(420,30830781564451929039388678),(424,1085494518957662409),(430,10551803340134145040398),(431,8560329705974331457736),(432,138555110064257),(433,126458200121478),(436,986402128183541899),(439,1121528813870252208),(441,1139543212715114672),(444,12322888959833724805134),(448,2878034390303264292870),(450,954876934080757899),(451,33247231116002157037535246),(457,113813212414094),(461,132505983885488),(468,12322920481182758551622),(469,12322920481182758551566),(470,12322920481182758518798),(471,15827801854637481967630),(480,136349642858551),(482,116562259992721),(483,1072094763705943442778539417614),(484,1121528814205788361),(485,990912328638808198),(490,14430118033),(491,1121528812594897041),(493,139103053684881),(494,1139544311555612853),(496,1080981022584717456),(498,1671321),(505,120960977617035),(512,132505849299097),(514,8929210537655118545042),(515,133055739748507),(517,7504798598752878630140239046606888),(519,9335169527061367193780),(523,138555110105268),(528,188022327492678),(529,188022327492630),(530,188022327394326),(531,1540278906820018198),(533,767595368392434643754484768818),(537,16711868620),(542,1121523315976560841),(543,7600761203478323535903),(553,136905372688544),(554,1558296054712582170),(555,1558295504352788506),(556,1139543210836074669),(557,1089998668676251814),(558,8154397743114857177230),(567,114363102134414),(568,864778000343892001),(572,1139547611030315221),(575,986402131270672523),(578,136897855619131),(580,1135039612752470173),(582,1139544310683238557),(583,139103053611165),(584,105563720744993),(585,4612095881731566207007),(586,86871888822305),(587,36225641522074530447265575705564667926),(588,10551929466762301792281),(589,13909362977973501091862),(590,85772108046369),(592,38689684921224353523425294),(597,76171181784531531824373793),(605,4722861895872831209486),(606,33247636971398873970090001),(609,8966104026350682955926),(612,136350113136698),(613,132506722140336),(620,1094495670428672206),(621,576504185160458262),(622,7302553858654636839461814853238822),(624,1139543212379840688),(626,1044962122311319758),(627,139104395944096),(629,1056822),(634,105563586494497),(636,4132561606655254822952),(639,139100838690973),(642,66528037625912),(643,12322933991431280402446),(649,10551893424771143295001),(653,936857584748593167),(664,4722888963655721566290),(667,111829881506892948957519927),(671,309521583996848018457052586043),(673,6287829244992428595538186706436102),(676,4722861909068581486614),(678,136905372541104),(680,1139531115805499549),(681,1139543211641364653),(685,1139547611030061237),(686,1139545409590984885),(687,923341288442667156),(688,76473708765688919074701484),(689,1139547611231649965),(696,139104932995265),(702,62481180038146773838042969475033530416),(708,9335137990317962666160),(715,132505043935377),(716,120960507437201),(717,28455207022),(720,11806479192865622130720),(722,113813010768017),(723,1441214007528095776),(724,213856219643910),(725,1035945575932190859),(726,218254266155014),(727,213308745809960),(728,34456525915544702910005266),(729,222652312666118),(730,224851335921670),(732,3449143),(733,864778000343957537),(734,3514655),(735,3547451),(736,27717009518),(737,1135039611275280400),(739,3547421),(740,11437526291493953937430),(744,990912328437547147),(745,4722861896422922567694),(746,28992077934),(747,61479310120983581738122350168600051751),(748,986403780940742794),(749,1040445877024596103),(751,2140056523923073073162),(752,11806479192865622130736),(754,2140020494574620327942),(755,702645109115854879),(758,576517380843585550),(760,3547439),(762,34456378341592113233592338),(763,1139547611231699122),(765,3383607),(767,7674777888648294695046),(769,3547447),(770,3383611),(771,3416379),(775,13208364209366475784247),(777,10551929453568162258970),(781,16913465473),(782,316932297167877614730114940942),(783,3547457),(784,27808651491856696322809878),(786,1035927979517337616),(788,97025189417681389133701176),(789,3481935),(790,3514703),(792,3383639),(793,37781108803955435071840270),(794,3449175),(795,62126769537056),(796,3514711),(797,103371201321342812893478934),(798,225331384312115152915699851293),(799,120960172171417),(800,3514715),(801,8892195420977785741343),(802,4722861926662109847583),(803,8929210537655454359691),(804,4132561606655254863912),(805,27112816739),(807,3449191),(808,3481959),(810,36271648864106050285371436),(811,1139544311555875029),(814,119850727104539),(815,576517380843634702),(816,7600923336367873310753),(818,3449203),(819,222653185146895),(820,10551929466764516384793),(822,3449209),(823,1040449725315760270),(825,7627097208897392872371151748735037),(827,4612231017211601059900),(828,309521584107542003596212895809),(831,4722861914566810796064),(832,1121528813870244013),(833,96718788228419618752167965),(834,28186771566),(835,856720400505552597449374777372),(836,4722884453457749270607),(837,4722861914566542229521),(849,9187564043226314358990),(858,963870386419859479),(863,76469022698138223675637792),(871,47524241745527376853886844539397988366),(886,136355080093864),(892,8486186851288941322263),(901,7896044219949998620695),(909,846824135369770922095814500374),(921,9298276038911934242894),(926,8043645194136902647841),(927,136903157883037),(935,9298280541963484414134),(942,4612181450124486377504),(945,120410483523744),(946,38689869474251629440720922),(948,105562780868657),(949,131956832059503),(950,9335156016261411594400),(951,113813011112078),(952,131956831281254),(953,16108011631),(954,12765664862997775466522),(955,11806492730053185994808),(956,11437499272096353927190),(957,3088705),(958,596758433233301089616807780384),(960,1693419988130340967),(961,8486484160886587252763),(962,16644964481),(963,576527280542433336),(964,1117024659587473438),(965,116562125701262),(966,3547423),(967,1360143716006101034),(968,1441214007528063008),(969,28723642478),(970,9335092954320950911180),(971,8855301932278463569979),(972,114363101986887),(973,136905372786861),(974,1094477525801844870),(975,113812742217870),(976,11437526296992653131814),(977,626472924402985975673557475504),(978,1135043461982617785),(979,72846340956976084891861126),(980,33247231116002157037568014),(981,76472675203013759916572697),(982,11806425149669825052697),(984,1040449725315334286),(985,120960977207450),(986,1139531115201249433),(987,1139547611231568050),(988,4722659249832853684241),(989,34155954825249611701477393),(990,139101174472872),(991,1581114),(993,9335169526511208628397),(994,9335169526511208890573),(995,121510733422799),(996,1040449725382910154),(997,38689869474233485082574874),(998,16980353224),(999,76472638732920062094139546),(1000,3481903),(1001,16980353239),(1002,139102114029721),(1003,792356585258758943291015036960),(1004,120960171901081),(1005,120407194820742),(1006,4464634519132641361952),(1007,2629943),(1008,316932297130984129881297854486),(1009,9187577551823958343852),(1010,7084252335878412132379),(1011,1292580927314321433),(1012,3210048751038095417370),(1013,2547999),(1014,139103053766856),(1015,3416445),(1016,139104395960529),(1017,3416411),(1018,1135043456143466526),(1019,8486213926214093299735),(1021,113813212414112),(1022,11806461178465904492561),(1023,28724166766),(1024,1135012671697158205),(1025,113262583472192),(1027,11585073224686030372890),(1028,9150670557827942449320),(1029,8486340030308973068315),(1030,16174882992),(1031,3481969),(1032,1966191),(1033,9335137989767737221313),(1034,86446239810705903323439126),(1035,8486488679886492393677),(1036,864792845160382608),(1037,16979796113),(1038,986406530055766216),(1039,576527280139731000),(1040,10551893430268634284049),(1041,515044717463179285298995609736),(1042,1918659564040838266886),(1043,136352327213111),(1044,13651153631026661179442),(1045,38690090808156164995727385),(1046,1116976274834137143),(1047,132505379938511),(1048,96723216019022086517686304),(1049,1080990366620844071),(1050,7084369466306188484638),(1051,1139531116342493384),(1052,136355885498548),(1053,6862837357200896417807),(1054,139104060407989),(1055,11585073225236054728730),(1056,1085497268072218825),(1057,960732748443412460455709827110),(1058,9298086821201158496334),(1059,8486484144393913065499),(1060,1139547609218121885),(1061,131951059542065),(1062,4722861929412298424346),(1063,1040445326866129038),(1064,9297996761849504702480),(1065,14832853192),(1066,995413729243398294),(1067,1810641),(1068,968388282987135177),(1069,114912791191690),(1070,9150670557827942711496),(1071,37783396492997435882692637),(1072,1761484),(1073,684626312559992856),(1074,114362632364189),(1075,1085497266461483177),(1076,2040012),(1077,9335174025161289031864),(1078,8117553796213345206475),(1079,1139544862251253969),(1080,139104530333909),(1081,1139544862251253964),(1083,132505044336838),(1084,563016481593212984),(1085,16174973137),(1086,10551803340134145040406),(1087,136353804820632),(1088,4722861909618672943126),(1089,38690090835177762760048665),(1090,14765596832),(1091,16980476117),(1092,86446239720617418101612558),(1093,27918336110),(1094,1094498968963555482),(1095,139104597270716),(1096,118211594494102),(1097,9150269686871960772624),(1098,819734300642762767),(1099,986406529988247702),(1100,10551929440923711389721),(1101,76473450488742895968469198),(1102,120960037953681),(1103,4722861896422922600470),(1105,139104597278893),(1106,990912328639299788),(1107,26296202859679909463449614),(1108,66528239034471),(1110,132505110650929),(1111,931027632500442595833430671385),(1112,1135039612819579088),(1113,1085485721589457035),(1114,711654513233231905),(1115,1040449725517127830),(1116,7674777888648898789520),(1117,114363102093451),(1118,1085494518957400233),(1119,4722861911817964634138),(1120,9150449851754554531870),(1121,710616270389910977938865733654),(1123,4464607497534541529120),(1124,5940563244597837381766),(1125,1094496219916017870),(1126,37783101322549517166567441),(1127,37781108803955435071840278),(1128,1139547608681250930),(1129,777520040665260331767880409137),(1130,1121523315976364201),(1131,1040455772629557383),(1132,96718677800160054364004384),(1133,120410416439449),(1134,9298276039463033012434),(1136,1139544312226996437),(1137,563012080190840864),(1138,139104530301141),(1140,139104597409992),(1141,1121528814205984976),(1142,4178627032052596353806506895073306),(1143,27808651491856696255627278),(1144,8523377664984039940300),(1145,981899081869263046),(1146,1135039612819472588),(1147,1139543211641249949),(1148,9003105606939157643476),(1149,459421589025406982),(1150,120410483171473),(1151,13758603409),(1152,576521228664520742),(1153,4722861911817964568602),(1154,72846488431799445993488416),(1155,1085473625149415592),(1156,544997681681326112),(1158,127000640020519),(1159,1017933926738837618),(1160,626470506182420868841535438992),(1161,118209782145162),(1162,4722861914566542360608),(1163,38689869474234035106930714),(1164,1040449725516931207),(1165,10552519497145816055840),(1166,4722861914566810861600),(1167,76171477310785256680177720),(1168,8855256894083166822423),(1169,1288047087694594065),(1170,121509928083591),(1171,91819019985034),(1172,38688024552122086167142425),(1173,86749319824808418597928985),(1174,9335174029560409325768),(1175,120960977616923),(1176,576522881690370096),(1177,118211594018951),(1178,9150512907648506642489),(1179,1085466478122434705),(1180,1540278906819698713),(1181,1139547061408858332),(1182,1044962120432017577),(1184,299601136654793800024525520911),(1185,1135039612752363721),(1186,927847086018789391),(1187,8892371099301170544844),(1190,10551929459065653248025),(1191,8929215044004330766538),(1192,132505916833952),(1193,777500098112323837167787278395),(1194,96718677800186443045756969),(1195,4178636939805184104245473610817558),(1196,138554640228553),(1197,1932092074401251350),(1198,132505916858528),(1199,73148129640483477639512268),(1200,1121528813803233487),(1201,1139544862318362829),(1202,7600761162795520892959),(1203,139102180860061),(1204,11806479192865622065184),(1205,1139547610493149365),(1206,13208918155969268596774),(1207,136901614297260),(1209,9335137985368885264541),(1210,130306826453197),(1211,1139547611231641815),(1212,1288072926217846806),(1213,8523413693780991590534),(1214,76473745663681218024734920),(1215,1044962122311327951),(1216,1035945575999725770),(1217,1089991520709894349),(1218,113809252556943),(1219,38689684921224353523425302),(1220,9335142492817743012045),(1221,47756628374669942507880462),(1222,93696068076206599713513494),(1223,10551929453568162258958),(1224,100066833784975),(1225,14832722120),(1226,127006881923177),(1227,1121529913046376658),(1228,1121529913046393045),(1229,1135039612819472587),(1230,9187564043225576104141),(1231,9298280541962209190092),(1232,1085485721589465289),(1233,86441553801713007995387935),(1234,460560848034365247256229306390),(1236,851282596369686674),(1237,16174522521),(1238,8523382166934332252302),(1239,34456636623030742931537938),(1240,1094495670428508305),(1242,133055538421906),(1243,1117024664487215302),(1244,100067437764751),(1245,1067469673812541582),(1246,1121530463137489065),(1247,930968692939103469410059976756),(1248,936862535436583047),(1249,1540294300586926102),(1250,27381350499),(1251,74961444560407829555708056),(1252,14631428297),(1253,37783396492972694723559456),(1254,86445317365402086047965238),(1256,16980582621),(1257,139104932724896),(1259,1139544311153041589),(1260,1139544312226742453),(1261,132504104632497),(1262,124528251687765580307496985),(1263,132506722214088),(1264,1117019163639873575),(1267,16711819471),(1268,66498631741153310279942292),(1269,14832853145),(1270,1116992773347090489),(1271,14698094737),(1272,114852675792881974466011165),(1273,968387729405624455),(1275,1842004685268148230),(1276,213309618290737),(1277,1824007878944710662),(1278,14832697501),(1279,96718788228419618550841369),(1280,222105711312945),(1281,16309305557),(1282,139102986346675),(1283,120960977551507),(1284,9150575970139931672728),(1285,120960171901073),(1286,10537345169),(1287,1418650926796947470),(1288,1121529913046163637),(1289,37781108803954885181751310),(1290,14905261979072161218600),(1291,544755278406032920444406988938),(1292,36225641522086016349545748228033069088),(1293,139104395845792),(1294,1139531116678127770),(1295,986403781008212107),(1297,1950119115012521998),(1298,139102180843673),(1299,130304208887976),(1301,73450582456316567458594962),(1302,33247231097987758528053265),(1304,1288065229636419601),(1305,124808999886995),(1306,127007486189734),(1307,1040455773166624934),(1308,2398310943702107897862),(1309,11437499272096421175334),(1310,16175046832),(1311,2176950011520534855686),(1313,1121528813870399654),(1314,7464520993120554812133553014702110),(1315,16711393425),(1316,1080977173152120881),(1318,708177871660773688811612012558),(1319,1859699),(1320,1049465171377447046),(1322,1540278906819895327),(1323,113260302041103),(1324,111225898279992691517685777),(1325,13577348635934797389872),(1326,13577348635934797389889),(1327,7600896314770914394139),(1328,8855274911783164182555),(1329,1090001416650145997),(1330,136903090479249),(1331,927847086958313487),(1332,164378196393990),(1333,1035941176207327271),(1334,1121528813870055600),(1335,1135043461848514770),(1336,1139547610761625714),(1337,14228791441),(1338,10552501467353740484634),(1339,932325396946477194),(1340,133605830893749),(1341,1360213543517290510),(1342,1540278906014588953),(1343,139104060244156),(1344,1121528813870096557),(1346,1139544311152943261),(1349,986403780873633931),(1351,1646745),(1352,132505178193935),(1353,8966158069548157690003),(1354,869283249371987984),(1355,114362967916701),(1356,6863008536317665730587),(1357,120407261946010),(1358,7600923336368410181665),(1359,120960709157024),(1360,16980254908),(1361,14832853207),(1362,120960239001745),(1363,1581110),(1364,9150548945242827260056),(1365,136354877808745),(1367,9335169527061702738093),(1368,14832820381),(1369,1085484072120484009),(1370,132505379897520),(1371,1139544311086096562),(1372,157785757630486),(1373,1099011914909573335),(1375,1094495120403939478),(1376,1139543212446679216),(1377,85765866643483),(1380,1884271),(1381,8043618172539943247899),(1382,1581086),(1383,9187564043226314096808),(1384,11437373169657520111647),(1385,6125560065549484678394083299966982),(1386,1139547611231699154),(1387,1441187618913386528),(1388,11437373171306787553299),(1389,1819518574713471015),(1390,139104463020241),(1391,131954281414705),(1392,15435489319),(1393,9150666051479267893383),(1394,11807051219837286547504),(1395,1687663),(1396,14832345241),(1397,8486213926217247629345),(1398,1117027412125221016),(1400,1139543762806513837),(1401,8744693534779314937998),(1402,1117024658647949328),(1403,1085487920612253835),(1405,1121530463808970936),(1407,132506990280849),(1408,16712081617),(1409,120409476538522),(1410,1035948325181448397),(1411,1751930493697449994),(1412,1085484072322023622),(1414,136905372696736),(1415,14765203601),(1416,1139547611231649980),(1418,1396182408629731369),(1419,17833574498879822037737478),(1420,132505111232672),(1421,16711917787),(1423,16711917725),(1424,136903157612701),(1425,9335174032310597722319),(1426,1094495120403849351),(1427,950361788171845811),(1428,8855301933380123099169),(1429,132505916407953),(1430,132505916399761),(1431,132505916383377),(1432,120960172171409),(1433,132506722099376),(1435,10551947481162623221791),(1436,1135043458022514746),(1437,1117024659453255708),(1438,100061396852759),(1439,76473708761179823500034248),(1440,13824679951),(1441,1117024661466521658),(1443,1135039057962737692),(1444,15436726383),(1445,15828126118205880262670),(1446,1824007878944710671),(1447,136343804387383),(1448,1121528812259319953),(1450,132506990575792),(1452,139104933027954),(1453,76473745663672971553325268),(1454,16107815023),(1455,9150404794861318774800),(1456,1085495067505229969),(1458,9150422813657874776121),(1459,9663930383),(1460,4722911482203613880345),(1461,85766269542459),(1462,8043708259925788049435),(1463,19647221518752542554808326),(1464,117651435413527),(1465,1085494517749383337),(1466,119859249930267),(1467,539789007449265794708884676622),(1468,16106659889),(1469,9150666030035837517881),(1470,1135039612819316912),(1471,1932061834408574990),(1472,1080977170870697999),(1476,927843788423381007),(1477,1540287703248683087),(1478,6862891436128740794384),(1479,8855473096552094556231),(1480,9150566947541339070491),(1482,76473524199149199772975272),(1483,72540862415692208638754848),(1484,9298140900131283918875),(1485,72846304009446391815987376),(1487,9334903784441547784225),(1488,9150666051479267893455),(1489,14429692049),(1490,8855148809893817745441),(1491,1040449725651345550),(1492,1135039612752240809),(1494,1040455771018895529),(1496,83572547657759),(1497,8043492068451037167649),(1498,981871590654828571),(1499,9150233644879191466009),(1500,1121501870935998497),(1502,139102919458976),(1503,1094495670428688586),(1504,11584825526706189361181),(1506,85764121813009),(1507,85771570913311),(1509,83571004416057),(1510,1499200),(1511,7600923335263932358715),(1512,1085494517749522601),(1513,1499166),(1514,1139544310817661106),(1515,1094498968963309715),(1516,74962293182698311858643142),(1517,282266651374322594358569009170),(1518,139104060407869),(1519,1085481322938507406),(1520,76473561092630749182853276),(1521,986406530055807183),(1523,918839887704326177),(1524,120410483466397),(1526,120410953343179),(1527,86871082803233),(1528,708163969235181989925675597855),(1529,8855148809891133005857),(1530,111225898279995991998988353),(1531,9298280497977985343516),(1532,1139547061408719021),(1533,1085453831522942992),(1534,130870942835198173093552145),(1535,1094492920978464918),(1536,1080950781652107279),(1537,72544035327740376324177952),(1538,9150296712871999447073),(1539,1139543212312682703),(1541,4722861914564931608593),(1543,83566574952471),(1544,5801363423756554793225886947270721),(1545,927847636916224015),(1546,139104530079951),(1548,8523391177432659263695),(1550,235851083300886),(1551,11807051150018298118176)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574519,get4 s2574519 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574519 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x83c0cb8a130ec1 0x51c6078087870e 0x5e40ba817b17ee 0xd840ea859502a2) (w 0x12aa047c28f0332 0x10e439d88a70252 0x14c15780ab0146 0xa3c04783310516)) (q (w 0x5c02a83610332 0x7e403f83050612 0x5e116809f03aa 0xdc44fe89e90675) (w 0x55404340539642 0x5202ac595028e 0x15200aca730896 0x77c00a814700be))) (q (q (w 0x14c5a383030306 0x110c21c873b019e 0xc141b08199051e 0x560ea83270612) (w 0xa2029cc1508dd 0x29cc04684a70746 0x75402c805314ae 0x129c243802880ab)) (q (w 0x2dda014c1d514e6 0x2bd459d8b4302aa 0x10e408e407f8f12 0x1ec02985d900fe) (w 0x21c40c480550052 0x28c00a82f905ee 0x1400380ab015e 0xc2419389a9049e)))) (q (q (q (w 0x27c0ea8307060a 0x5c13282d1045a 0x5600b81d5064a 0x942948305049d) (w 0x5c13281d5060e 0x22d43674025802a 0x68429d824707ca 0x2a44090832b067a)) (q (w 0x148c1de83d3079a 0x16f44048b7d15fe 0x182c30687f50c56 0x1405782bf0612) (w 0xbd44d4824f1672 0xc1c0c482e903c2 0xb44116809f03aa 0x9400a801704ca))) (q (q (w 0x26a40578a6e8053 0x7545d484ad060e 0x15618281d480a7 0xa400b830500a5) (w 0x96012801503aa 0xc1c0128055049d 0x276c00b826503aa 0x5400b826503aa)) (q (w 0xa64ed81d4804b 0x1ea2029c47508c9 0x75202ac05f02aa 0x2ddc388407f959a) (w 0x27c43d8445116a 0x13b4226408787be 0x219c2938179068a 0x161c2c28555094e))))) (q (q (q (q (w 0x21c5b984ad0a7a 0x1fc029857105a2 0x29c18480290312 0x26a405782f90156) (w 0x5418382eb049e 0x9940ea802505ee 0x219c6094087802e 0x7542c38585094e)) (q (w 0x2dcc256853d1522 0xa40c480871522 0x26a412780af0612 0x5401282eb05ee) (w 0x5c13281d5060e 0x5e1e68b18802b 0x3bc0aa82c306b9 0xf341db402580be))) (q (q (w 0x75424287be8053 0x1e9a043c61b0a22 0x1e541a7836d065a 0x120c23a8a1b11e6) (w 0x21c24381d50f9a 0xc2425e86e2811f 0x28f410082270d32 0x23c36683050e12)) (q (w 0x122c04f81d50b2a 0x262a047c0870fe2 0x2bb435a836b0a36 0xcbc27d858f10c2) (w 0x5440b7851f0402 0x1f541e68b311666 0x27c18385951436 0x1cbc04381d50ae2)))) (q (q (q (w 0x10c440940a3811e 0x163a057c1d510c2 0xdd40578aed064e 0x28c3978a1b0faa) (w 0x7540438571011e 0x27644838372811f 0xca413840a383aa 0x4ac2a08403014a)) (q (w 0x155c4eb888f0906 0x13f40ea80150312 0x21c04783a70146 0x12b453c8270815f) (w 0x150420184e1014a 0x275c44784830256 0xe9c0ea80150aae 0x2bc0c48087011e))) (q (q (w 0x28e04380a309fa 0x15c43ac82ad0d75 0x1d5c1f281d5010e 0x1c44051808709f6) (w 0x29fa051c1d5060a 0x296051808707b2 0x164428f83750f99 0x1ef404380a3014a)) (q (w 0x149a051c1d5010e 0x9143e6887b09da 0x21c05182230906 0x2ddc37440a583aa) (w 0x2dda057c4a702a2 0x2bc1ef86e9178e 0x2a4454a84a6815f 0x2bc0ea806d00c6)))))) (q (q (q (q (q (w 0x23c04f82970e22 0x75417c82eb05a2 0x1aea052c087014a 0xc9c27340af8a26) (w 0x29604381d5014a 0x88c19881bd1581 0x201c388411d83aa 0x155445287571596)) (q (w 0x120c303858f0822 0x2bc09d8ab30b96 0x88c14b83a7060a 0x7540ba817902a2) (w 0x23c05180a5023a 0x21e275809f010e 0x1ba2047c10f0ead 0x882043c297010e))) (q (q (w 0x2b2c3d48197046e 0x28e043809f0b2a 0x28a011c023098d 0x2274531873f116a) (w 0xcec22584391542 0x16442c784470ab2 0x47c18280910eae 0x27440ea83090dd2)) (q (w 0x274c1ed83208123 0x24427540a582f6 0x17dc2a787e28123 0x3ac3da86ae815f) (w 0x1540aa812f0146 0x1b2434a819700be 0xbac043809f0b2a 0x2bc3ab84eb05f2)))) (q (q (q (w 0x5404882f705e6 0x1a7a00ac13103aa 0x27c00a86d5004a 0x75404882f905a2) (w 0x2940ea401580fe 0x560438785002a 0x961e780e11661 0x5604380150249)) (q (w 0xb0202ac2f909fd 0x1d5a03fc2db0466 0xefc3dd40878f6e 0x27e5bf87928123) (w 0x19fa051c4870f29 0x1c4c391879717e6 0x259438c40a5802a 0x143c036809e815f))) (q (q (w 0x124c384409f802a 0x43e04f87370e56 0x47634e815d0e3d 0x1bfa08fc0150eed) (w 0x56c34641218c26 0x57435541258d22 0x1d52092c12502ca 0x151c29841299556)) (q (w 0xb02097c01507ce 0x152209dc0fd05b2 0x543e5823703e2 0x18940318a6a828f) (w 0x6661fc875682df 0x1d5a0d0c5570ead 0x15043ab41bb8a7a 0x7563ce8756837b))))) (q (q (q (q (w 0x1d5a0efc53b0ead 0x5419141f98a72 0x8ae00a831c8443 0x1d5a122c52904a1) (w 0x542b542478aaa 0x93e00a856c849b 0x15a2128c0150acd 0xfc43ab4253802a)) (q (w 0x9961fa875684c7 0x1d5a133c3ff0ead 0x5428b427187fa 0xa5e00a8582851f) (w 0x15fa156c0150a29 0x542c042af802a 0x92612487568567 0x1462161c015063d))) (q (q (w 0x542e942db802a 0xbae00a861c85d3 0x1d5a179c5291071 0x23743ab42f5911a) (w 0xc0e00a888085f3 0x1d5a18ec0151105 0x54322431f91ca 0xc9643887568647)) (q (w 0x1702193c6570ead 0x543c34329802a 0xcb600a85d48657 0x222a197c0150d09) (w 0x543c94343802a 0xd8600a859a868b 0x227a1b5c8e10ead 0x26643ab437d802a)))) (q (q (q (w 0xe8e294895e870f 0x1d5a1d2c9770ead 0x14a44a743a792a6 0xf4e47c8756877f) (w 0x24ea1ecc0150d11 0x280c3ab43db8a52 0xfd600a89fe87e3 0x1d5a082c1050ead)) (q (w 0x543f043f99456 0xffe508875687fb 0x2962201c529080d 0x17dc3ab4407802a) (w 0x120e55d8756888b 0x20aa242c529155d 0x14a420744a3802a 0x12ae2948560881f))) (q (q (w 0x230a257c015117d 0x2afc3ab44bd802a 0x130600a867e897f 0x1d5a275cb110ead) (w 0x14a44c143dd87ba 0x5fe00a817e89db 0x2402088c1110ead 0x5432f44ef802a)) (q (w 0x136e00a84da8a07 0x1ee228ac0151205 0x5448b4517802a 0x146e294891e8a33) (w 0x207a28ec52915e1 0x544f84525802a 0x14d600a89568a63 0x1d5a29cc0150d15))))))) (q (q (q (q (q (q (w 0x2f543ab453b97ae 0x150600a89868a7b 0x1d5a136c52904d9 0x14a456e454997fe) (w 0x15562948bf88a9f 0x1d5a2abc5290c8d 0x4ac3ab40ad815a 0x158600a85ec8257)) (q (w 0x1d5a2b3c0150fad 0x2efc3ab44d989b2 0x15ae00a884c8ad3 0x1cca24bc015092d) (w 0x541e3456d8a52 0x15ce00a8764878f 0x245222dc52908b5 0x544944579802a))) (q (q (w 0x2ee00a80ba8aff 0x1d5a2c0cb5b0ead 0x25f43ab458395aa 0x161e00a86288b0b) (w 0xa122cac9b10ead 0x543e54285802a 0x167600a86828b37 0x252006c0150019)) (q (w 0x541584095802a 0x40608087568563 0x167e00a85290e35 0x1d5a25dc0150975) (w 0x5452242a7854e 0x16de29489888b47 0x1db22e0c5291369 0x130c3ab45cf8a52)))) (q (q (q (w 0x174e55b87568987 0x1d5a13fc01504fd 0x265c3ab45d59526 0x101629484048bb3) (w 0x23b2294c5630ead 0x275c3ab4563802a 0x17a654287568bbb 0x9aa2f5c015172d)) (q (w 0x5448e426b802a 0x17be00a8b688bdb 0x2862250c0150941 0x92c3ab45f3802a) (w 0x17de5ca87568497 0x1d5a305c0151061 0x12343ab412d825a 0xa8600a82a0891b))) (q (q (w 0x10a306c0151815 0x546014043802a 0x186e00a89308c23 0x2ff2072c01501c9) (w 0x545fa461d802a 0x18a653787568c47 0x1d5a322cc150ead 0x5404d4647964a)) (q (w 0x195e46587568137 0x7f200ac0151349 0x2d7c34b46598ed2 0x198e3cb87128cbf) (w 0x94a33fc8c70eb1 0xa4c2f646838a8e 0x1a264f685788d0b 0x1572345c4410eb1))))) (q (q (q (q (w 0x15762c8858f09f6 0xab2367c179181d 0xc0a147c28f0caa 0xf9c3f34655846e) (w 0x10341df471b9132 0x18d4197473388c2 0x66443647399386 0x2ac0de47578ad2)) (q (w 0x14602883e48ecb 0x1da65588175153d 0xaba3b6c78d0659 0x1cfa30bc6170fde) (w 0xe742c8473f93ce 0xf3c028808c8eef 0x1df43ac40518026 0x21ec22c477d8e42))) (q (q (w 0xdac23a84598b22 0x18c281436b89fa 0x215c28f477f8402 0x13a627e87ed09d2) (w 0x16440ec856f0a41 0x13a627488a309fa 0x1d6414a88d30455 0x1e162df86030c3e)) (q (w 0xa54451854504a5 0x1e1433887590b12 0x13f429084d105a2 0xdac274848503b2) (w 0x1c441b5851d0e42 0xdac274848505de 0x149c0ec848486d7 0x1054243833b06ea)))) (q (q (q (w 0xbcc45184fd10ae 0xbbc20742f3830e 0x8741b94187830e 0x121c19d421d89fa) (w 0x105454784f4882b 0x1634123821d0916 0x105617984fd0b22 0x76427e831f16a9)) (q (w 0x274a179c2f3082a 0xbcc0a88b0d0fe2 0x13f4245859085e7 0x60c56742fd85fa) (w 0xbdc10e4183949e 0xbde268824e843b 0x1cbc2b783c913bd 0x1dfc34f43c989fa))) (q (q (w 0xf2427e837307ae 0xbbc2c8858d0ab2 0x1c1a177c4fd0e22 0x61c13082d10bda) (w 0x1d2a0c3c4fd090a 0xbcc139818705de 0x102a0c3cac9043a 0x16741468291052a)) (q (w 0x182430286650c2a 0x1b4c38f82d7107e 0x7242bb850d108e 0xdac10e82fd05e6) (w 0x1d0a177c187046e 0x16fc16b883f01e6 0xdac0c382ef065a 0xbf436a821d0e42)))))) (q (q (q (q (q (w 0x61e3f2871c81e7 0x60c24281d909c1 0x60c1ed827301e6 0x3ce27e827301e6) (w 0x1f0a0c1c9d10a51 0x766079818309c2 0x13411a805d0701 0x1154281877f038a)) (q (w 0x1a5c3c781230582 0x1c7436581870e3e 0x17c42e385bf0fe6 0x2b2419683430982) (w 0x11ac17e82f306d6 0x8740ec821f0402 0x13402b87cc809b 0x3cc27e831f10f6))) (q (q (w 0x3cc27e831f08b2 0x1c1c2a287dc809b 0x154c2c5871504c2 0x17b202bc18309fa) (w 0x21045648721052a 0xbcc02680570f9a 0x3cc27e831f10f6 0x60c3ac821d04e6)) (q (w 0xbcc3be404d81e6 0x163420d887b0a8a 0x1341688a710b22 0x13610e80f309fa) (w 0x142402bc1470975 0x3ce18c88d280bb 0x45e1f381171385 0x16bc0c6820903f9)))) (q (q (q (w 0x48e2848137160e 0x51e2548adb0a65 0x243c05680a7097d 0xcfc25b40a787f2) (w 0x32447d40ad86ce 0x102a0c1c53701a2 0x187c115418785aa 0xe1458441c5865a)) (q (w 0x18d421141d99166 0x11dc3ec4209865e 0x1b5416b81e8843b 0xd1211ac7210e22) (w 0x6d434f42ef92b6 0x83c51641b58dd2 0x1bfc34f874b032a 0x2304021420f8eaa))) (q (q (w 0x1e2a179c6eb0dc2 0x12ea17ec42d086a 0x12ec374431f81fa 0x288a1b3cb5d14ae) (w 0x2d24277832d02de 0xcd44fe895082df 0x30c2e4436b8672 0xe0623e886886e7)) (q (w 0xd8a1c2c4ad121d 0x9d42bc43c98852 0xfe64ce843287b7 0x177a20ac64f065d) (w 0x258c219441b839a 0xb5c5e0442d96b2 0xd54218878a886b 0xee01d834888b3))))) (q (q (q (q (w 0xd26390815b0d75 0x11f6359894d0e51 0x121639688210d39 0x4521fdc3fb112d) (w 0x208a08ac467140e 0x207442a437786ee 0x2b44019823e896f 0x180c309898f04fa)) (q (w 0x564370423f8f1a 0x13a609286b10d2e 0xcf41aa83230e75 0x147606c809689eb) (w 0x1c4a290c1610b39 0x1c8c380875f11b2 0x2dec2f645278ec2 0x14a619486150b4e))) (q (q (w 0x156639889350085 0x15be196806d078d 0x7f44f088c70dfd 0x1dcc10683610fa2) (w 0x1d9c47184c88b13 0x2424189814b1036 0x16240318b5f0dfe 0x10c106856f1182)) (q (w 0x18e18985590ee6 0x19e03580670b51 0x1ae04f8039160d 0x1c4c035830d0dd5) (w 0x27e403381ff0572 0x9dc463809904b2 0x20cc3af8b7b04f6 0x16e42ac80630e02)))) (q (q (q (w 0x14a41b087d1065e 0x1c4a031c7730626 0x198a033c2b9061a 0x1afc22a406b861a) (w 0x53c29381030e8a 0xcc0358167061a 0x158400785a9006e 0x18443a6807500ce)) (q (w 0xca430a83430fe6 0x2dec13d80b90132 0x10ac12c89f91066 0xc4c294832f0b72) (w 0x1d7c3808773118e 0x7fc01c813e806f 0xdc1798b070cce 0x26412c89f91402))) (q (q (w 0x1f442de842b04f6 0xd1429488c70b72 0x1dcc419832f06c2 0xc4c5bd875f0e02) (w 0x1cc5198008806f 0x22dc5d087b100de 0xba44c780b90e76 0x19e1a285bd0e02)) (q (w 0x9dc58382590b5d 0x19c0f5806504f6 0x16e4101884b040e 0x1c041978529118e) (w 0xdc1898b7b0ebe 0x1cec05c87b0806f 0xde408803680cf 0x15e403481eb047d)))))))) (q (q (q (q (q (q (q (w 0x1ae06782e9065a 0x1ce0a08b4d0279 0x93a0b3ca4f0d45 0x105425c41ff89a6) (w 0x9e43f5813c847f 0x1af414d852484b3 0x1c0421c843b0ebe 0x10560f3835c8687)) (q (w 0xd1405285150b7a 0x198c36b87130dd6 0xe12052c72317e6 0x27bc35040ab8156) (w 0x1b5c3758ba502aa 0x6f42a282b2870b 0x233c2e5822d0fde 0xace16f80cf10fa))) (q (q (w 0x18fa215cb7b0a35 0xb4415f44c988ee 0x3ce18d80f28a37 0x5440a780590176) (w 0xea42278b8a8a4f 0x2e3c1a2862d0c72 0xea6398874d0ed6 0xdca227c2930a41)) (q (w 0x2ba43ec4521832a 0x2834224802a8adf 0x92400280e90512 0x15ba015c0d30166) (w 0x1dcc30640b382e2 0x2d745c084ba81a7 0x121c25340e98dd6 0xa6427c448790c2)))) (q (q (q (w 0xcb4301827a8533 0x15be38087731066 0x3c22c4c1311595 0x4c401340f18262) (w 0x163618389cc804f 0x14d2173c2e71619 0xadc24b45358262 0x1a841e288ba892f)) (q (w 0x1c8c375866304fe 0x10822e3c0eb060e 0xf8c1c483bb067a 0xcbc31a80450e76) (w 0xc1c24885c70a12 0xc2c1878265020e 0x20bc1db44218332 0x9941c480450842))) (q (q (w 0x171e3b6835c8843 0x1b8438386cb0a1a 0x7a419645c98e3e 0x3bc16b835d0f1a) (w 0x1816286860c8bbf 0x1c3a304c68f0da6 0x18242ef86950c0a 0x172624885c90dd2)) (q (w 0x2b5c15dc2bb03f5 0x187c2f8813f0bbf 0x18163ff832d0b7a 0x1724308c34d0599) (w 0x214c1b4805900de 0x119c13284770232 0xc2c183838908d2 0xe243b74469861e))))) (q (q (q (q (w 0x38c4298469008a 0xc3c1858007020e 0x1c82210c4690842 0x11a6374869f04fe) (w 0xd5445b83ef03b1 0x1ba428b80b9080a 0xb64014804500ee 0xc1c003875b0e42)) (q (w 0x1a7c38883890842 0x103450f451795ee 0x145a2e4c35503b2 0x145e21085c90aae) (w 0x1c20e85ab0809 0x11c22abc4210712 0x130439045c98c86 0x200425b839b0402))) (q (q (w 0x50405c847f08ce 0xd142de86e90b92 0x16402280771592 0x1cec4d08af7060e) (w 0xe6e1c485170aae 0xe6c25bc3890051 0x18dc375439b8616 0x43418385178dc2)) (q (w 0x9fc31b86a08aaf 0x9fe390855701d6 0xe6c31b88110149 0xc1c400810d01d6) (w 0x4c0464557979a 0x54423885bb079e 0x114020810d0aae 0x9c5e94041860e)))) (q (q (q (w 0x145e40085168aaf 0x18dc38385c70d95 0x1a822e3c3070a12 0x1c8c38986d7050a) (w 0x1dc56f85170b8e 0x155c1cd805900de 0x1452142c3071002 0xa141b4439b81de)) (q (w 0xdc41d940418082 0xe2423f834b050b 0x10841c48007080a 0x1061858041020e) (w 0x28743f687cf0509 0xe24003840508ce 0x1172003c0410842 0xa163f6834b06e2))) (q (q (w 0xf1453f82d104fd 0x22ec3b789bb105e 0xa1423083ef01ba 0x10418783070712) (w 0x3760038045020e 0x21cc57b8be708d1 0xc3c183858f05a2 0x10442db810701d6)) (q (w 0x3740208461077e 0x37600383890842 0x11406e876f0fd9 0x1e0208389000e) (w 0x184a020c4ad014d 0x37637f80cf0292 0x1c8438888d90eb1 0x187c0a4c75b0dfe)))))) (q (q (q (q (q (w 0x8dc5b3863284ff 0x1bfc38886e90daa 0x104c50442858eb6 0x13a423181270e7e) (w 0x1bc1c4821d08ee 0x5441b48077007e 0x22d44f5863e807f 0x1bc01f8471024f)) (q (w 0x184201fc36900ee 0x22d210ec8530f8e 0xece23b847307ca 0xecc2318be3094d) (w 0x1bc1c48151007e 0x83a01fc36900ee 0x1ba4408873b167a 0x1c1c48877041f))) (q (q (w 0x174410e803f00de 0x83a1d9c36900ee 0x1dc01f821d00de 0x23d42e8800706d2) (w 0x1f1c42983b306da 0x21642e8847508e6 0xe242e888530f8e 0x1be5a58344807f)) (q (w 0x1de01f8045096d 0x16f40678895027d 0x12b405385aa841f 0x29e003803f0226) (w 0x1a2a10ec0070dfd 0x1fc0f38ad3162a 0x6542cd82370a32 0x1d2c38886d50d76)))) (q (q (q (w 0x1cec10e80c5017e 0x16fc09f800f167a 0xdf42de85f10c06 0x3ac0538345065a) (w 0xfc0898ac9020e 0x8e413e421d800e 0xece02e871086d3 0x1b54102807f0245)) (q (w 0xecc09b8a7b0e22 0x29c19685f10b7e 0x1ba410e86ff070a 0x1c0188ac900ee) (w 0x434089810701d6 0xf3c0934031807e 0xedc08681070922 0x1de1c4803f008a))) (q (q (w 0x1fe01f810d0dd1 0x20441a2820f06f9 0xedc07589ad105e 0xe24018866f0e76) (w 0x1dc003803f008a 0xacc36a40a780fe 0x11ac38886ff0eb6 0x29c132883707e6)) (q (w 0x1cec3b78113020e 0x1dc00380450cde 0xc401f838900fe 0x20dc1f180dc814f) (w 0xeec19e876f01d6 0x19bc39d807f00ee 0x1c02283890062 0x2bdc14240dd807e))))) (q (q (q (q (w 0x1bfc067837d1022 0x44c08380eb01ba 0x29c03f8077021a 0xe24018866f0e76) (w 0x1e003803f008a 0x3072018c19908c9 0x17bc18183450a5a 0x93201fc29b0186)) (q (w 0x1c52022c295131a 0x196c33582d90afa 0x16ba03bc329038a 0x13042bc82e30546) (w 0x1fe194861505c2 0x1aba053c4930e85 0x37638486df0cd2 0xb02052ca610149))) (q (q (w 0x1af2086c2bf0072 0x2fcc594815b141a 0xa5a089c7230dd6 0x1aca091c2dd039e) (w 0xb12093c7350536 0xebc1a241cf941e 0x932102c50b0682 0x2fc12c420f8936)) (q (w 0x123c2ae421d8536 0x2fc26d425985f6 0x88c3e486ec852f 0x10dc21c89df1326) (w 0x88e1e6895d1632 0x1a7a159c29b0a09 0x145216ec6d502be 0xcb42df82c10152)))) (q (q (q (w 0x1a9c0af86da8153 0x1b640af86a48583 0x2e8c184849485f7 0xe1455888b4870b) (w 0x2edc37743898612 0x135c0c9803a875f 0x2741d683ab0a0a 0x1a64350827904f6)) (q (w 0x14940ac80bf0976 0x180c1a2862d0536 0x10743748b5d065a 0x10e41de83af14ae) (w 0x1da41c484a712ba 0x1aec1848385116a 0x10ec18386ff02a2 0x1745c484ba8077))) (q (q (w 0x1ec202ecb5d01d2 0x191c09540e985fa 0x9c43b2407d80fa 0xbf62e0842e84f3) (w 0x153c5ae88790581 0x129c4ae814b05f6 0x40c35d84390b32 0x5440a78ba70806)) (q (w 0x1a92160c40d0076 0x2d74292872502ca 0x10e44ae84d10296 0x1e422d86bb1546) (w 0x54416080710036 0xbf4217843b0076 0xc3c00280db06b6 0x1c840b2869e8583))))))) (q (q (q (q (q (q (w 0x21440e242fb8d76 0x7e4474872102ca 0x52c56f8ae3073a 0x10dc430895d152e) (w 0x54435d8ba30872 0x1408d843b0076 0x4ac1878003061a 0x6640a689f315ce)) (q (w 0x36c160835b085e 0xef430d8342829b 0x257425384d115be 0x1e403e84cd15ce) (w 0x53c18780710036 0xec0a882c1029a 0x6e1ad80db0006 0x10ec01d807105f5))) (q (q (w 0x10ac555861a80f3 0xef42a7843915be 0x5444fe886512ba 0x2a8c253407d8076) (w 0xc5d183d50236 0xd4c17e411b800a 0x46c16e810300fa 0xc3c21d80050d76)) (q (w 0x27cc5a4814f061a 0x6c0a880db00f2 0x1a5c0af86ca80f3 0xc3408d407d828a) (w 0x36c0388151029e 0x9dc15c869480e3 0x7c40b282930456 0x59438f4103928a)))) (q (q (q (w 0x40c0fe85030c4a 0xca430a86ff02de 0xc3c19686030be2 0x1aec186801b0ed6) (w 0x152432b895d15be 0xec21d807901b6 0x4aa038c07102a2 0x1e443084a7124a)) (q (w 0xbe206dc15100e2 0x10e42188103895a 0x1c424380db0332 0x6e0a8801b00f2) (w 0x10ec2dd8ba309d1 0x6e00d80718076 0x1e606b810b07f5 0x6c4308a8b0011))) (q (q (w 0x1e600d87db00f2 0x127206bc01b0fb5 0x2a8c55240db8876 0x1aec0af869714e6) (w 0xec06d86cb0876 0x1e41f780d71536 0xeda03cc07102a2 0x6dc01640d7878a)) (q (w 0x1a9a016c089011a 0x1a5416882d909fe 0x185439081650456 0x46456f8b5d0652) (w 0x52c03e8a9706d6 0xce421d84390d76 0x2184187803b02a2 0x1a540b2870680fb))))) (q (q (q (q (w 0x54409584a68113 0x1c9c401885e811b 0x36e38386cb0e4a 0x1b3436d850f0ced) (w 0x200406d81610db2 0x121c552846b1562 0x23421c803b02a2 0xb2046c43b0d76)) (q (w 0x54421b88610732 0x23403a85a50036 0x1f403c83d50876 0x1b240ab86de8037) (w 0xec5d18490805b 0xc5c32a40758036 0x10ec27440798a32 0x6e01d801b00ea))) (q (q (w 0xb3a01dcc050e49 0x3941294075848a 0x197c0ae88c080fb 0x6c1868070811b) (w 0x1c61e3832c8037 0x108a06dc509041a 0x42e23280e587c6 0x4660d681b90999)) (q (w 0x62208dc04d0311 0xc1c37f804d0bba 0x53607b837c828b 0x1d1a0afc2d90d09) (w 0xb644e5416f9386 0x66e16a819a836f 0x2b20dcc5e90311 0x2b619985b5138a)))) (q (q (q (w 0x16e431a80450845 0x9942ec40458cda 0x43e5b6810e8457 0x1a5207fc0ff0c95) (w 0x1140b742458346 0x18d431d80458c6a 0x94e067877882df 0x1d2434d88cd0e19)) (q (w 0xf1c39042c18dca 0x1c82167c32d15be 0x2041a242dd81b6 0xbee06787388103) (w 0xcb217ec0cf06f9 0x2cdc38c427f84fe 0x9640c443098e3a 0xd0e21d873a8667))) (q (q (w 0x2cdc3884353981e 0x12221adc3450b7a 0x12441ef84a70916 0x4c41ad81510b92) (w 0x56c4d586b686b7 0x74638e813103a2 0xd6e287835b0e85 0x206c34a436b8e5e)) (q (w 0x277430686af070b 0xe2638387150652 0xd545cd80851171 0xe661e68459146e) (w 0x1643ba837b0051 0x6a425087f3073b 0xe2407e83990e76 0x293c1b583cd1436)))))) (q (q (q (q (q (w 0x43c38c43898262 0x1aba087c35b0262 0x183449c86950b2e 0xeae1a286390e0e) (w 0x10c41cc8c1912a1 0xe7425043ad879a 0x6a43f983ab01fa 0x293c1d6873b07ce)) (q (w 0x43e1c48131021e 0x2f7c5b341a995ce 0x8d448d438980b2 0x1c6c35d85971356) (w 0xe64388873b01fa 0x4c40d48a1b149e 0xb5450a410f821e 0x16a42d980950ffa))) (q (q (w 0x1c84249875a812b 0x43e08781a98e22 0x17e20dcc8f70371 0x138c49e43998cce) (w 0xee453b8910873b 0xeae1aa88f1059a 0x2a842fb81e1110d 0x4b41d583c3105e)) (q (w 0xd541ce89c90baa 0x148c41e8936825b 0xe7447984fb1222 0x9ac0f384c08757) (w 0x9ae25086d505ae 0x8d448d859714e9 0x1c4409680fd04d6 0x4b6087836b0262)))) (q (q (q (w 0xcec24682d108d1 0x23dc0c482251222 0xeac1a6812d04b2 0x4c438880fd0146) (w 0xdac1e6810f06d6 0x4c4188410f8e42 0x2412087c1a9021e 0xf3443b88f3072e)) (q (w 0x43e0878742825b 0x13444b4877b04a1 0x151c291851f0402 0x25a445682508353) (w 0x19f433d861f0cda 0xb640d484f3055e 0x26ac05741a98a8e 0x1aba057c131153a))) (q (q (w 0x165c4e342259356 0x17241ad80af07a2 0x43c09881510036 0x8d607e809e821f) (w 0x36a027c173009d 0x96604f84db0272 0x43c135c7090e26 0x206c5d1847c86b7)) (q (w 0x187c2d38bcf14ae 0xd1419684a10b7a 0x124c39b80fd0262 0xd6c11a873116ba) (w 0x183434a4235821e 0x1cf450686b686b7 0x1a5450686ae86d7 0x8d611a87428757))))) (q (q (q (q (w 0x1ec439d80c71049 0xa8c16a80590172 0x1a40328541053e 0x10c31b820d0c0a) (w 0x1d5438887591022 0x1c843a18235021e 0x2fbc50686ba821f 0x8d60ad81310922)) (q (w 0xd72087c721021e 0xcb43c6813114ae 0x1a94287860c875b 0x5dc3d943af8e6a) (w 0x1834075870b0d2a 0x143c098809f09b6 0x4c459585c88767 0x8cc4df43bb82a2))) (q (q (w 0x1cdc0368a4c8467 0xd142de87590cee 0x80c12d43bf8262 0x13040cf8009040e) (w 0x2e406380cd0512 0x9541348a0505a2 0x1cec5f0858f0a6a 0x43c1f783f70822)) (q (w 0x67c4a383a2833f 0x293c087826d114a 0xcdc1a883a2833f 0x293c13688f70666) (w 0x9a65bc860484b7 0x235c003851d0011 0x66448988b68667 0xd641ce4351800e)))) (q (q (q (w 0xe7608283ca86b3 0xe9a1d1c1990902 0xaf413e43a784ca 0x16cc05e84da8787) (w 0x1d9c1fa875d1402 0x11dc4d5825b0d82 0x3bc07c80f50db2 0x185438a8735013e)) (q (w 0x2f652788bd0652 0x43c23a825b033d 0xefa07cca4f117a 0x43c23584771002) (w 0x257425288ae833f 0x19ac30a843b0d76 0x3bc36d425b8652 0x1c5c361809f1356))) (q (q (w 0x94415285470ada 0x1344194866b0a4a 0x25640cf825b06be 0x43c52780bd01f2) (w 0x1cd412c875e817b 0x14d45d18a5681f3 0xd142de81310282 0x10ec5e58046833f)) (q (w 0x2c3c359425188ea 0x4c40a084db14ae 0x4fc5b785de84b7 0x1b4587847c86bf) (w 0x3341af8a570272 0x1eac023829f04b6 0x4c423a82510e76 0xd142de83290c2a))))))))) (q (q (q (q (q (q (q (q (w 0x9ac07c832d0be2 0x1cda128c10f017a 0x4c45c0806d11c6 0x4fc5bc85de877f) (w 0x2f41358251077e 0xcb430a85bd0be2 0x1c845738329068a 0x130c15a8288817b)) (q (w 0x38c16582ff01b2 0xe8c41e85910876 0x229448c83f312ea 0x36623a81990062) (w 0x9e426187a50511 0xe7407189130492 0x2a8c26c803107e6 0x1b02071c1991232))) (q (q (w 0x1cd41d786691036 0x9e61d9870884a3 0x1aec1af89ef14ad 0x96c14f80cd04f2) (w 0x17c412889dd008e 0xd1419686150b7a 0x1cec23a81310652 0x136409880d910f6)) (q (w 0x94608780bd08ea 0x834425881b0d79 0xb2e40d847c856b 0x181452b813900da) (w 0x16f43d5825b056a 0x4c41a280f904d6 0x364128810f08ea 0x366098810f017a)))) (q (q (q (w 0x26ac4f783ad0da9 0x23c4298279089a 0x38e09880e312b2 0x38c13583bf04d1) (w 0x1c8408780bd01b2 0x21bc5de40bd95ce 0x36623a84e70b9e 0x2a6c399810710b5)) (q (w 0x2f2071c477094e 0x1b5205ec721046a 0x21f40da80f991fa 0x1c443ac80c11256) (w 0xf3439d81310d76 0x293c19985b707ca 0x41e390810f017a 0xb442c885550a01))) (q (q (w 0x1d5439084750c6e 0x43c19985b7020e 0xa2083c0bd149e 0xce41c1844d1192) (w 0xa940db41b5800e 0x1aec38887590eb6 0xccc46b81b507ca 0x214c1e684a7149e)) (q (w 0x4c4087810712b2 0x1d6a0dac721017a 0x8d61ad81b791c6 0x200411a83cf11f9) (w 0x43c3aa81070c6e 0x1c840da80bd1022 0x129c1e7869e820f 0x9c23b815d036b))))) (q (q (q (q (w 0x43c083872102a2 0x2144d64107817a 0x2412485d3156a 0xe0c1f2817d0bb6) (w 0x11d41e68007022a 0xd64004423589ce 0x1c11a81050372 0x41c09880bd08ea)) (q (w 0xe9c5b24105821e 0xe0c1f2833b15da 0x1c40081150bda 0x6e619685bf10a6) (w 0x3ac4a689230d19 0x23f4226826508ca 0xd142de81b91356 0x214c1e683510e76))) (q (q (w 0x43c083810512b2 0x29d20dcc0bd0262 0xe0c07783e503d2 0x1c09881150daa) (w 0x24ac0a041e98e22 0x23f435d8b670182 0x1d6c16c81e91356 0x214c0dc87110eb2)) (q (w 0xd4439d810512b2 0x43c08380bd079a 0x22e451a41058e42 0x2cc47e844d069a) (w 0x4fc2de87fe8373 0x240fc80b101d6 0x26dc143828300b2 0xd3451a884f0bb6)))) (q (q (q (w 0xcec0d0817d016e 0x4541c1887307ca 0x2ef419288110372 0xd4400384750c8a) (w 0x43c08380bd0262 0x169c05240b1820a 0x41409883290c2a 0x41440880b11002)) (q (w 0x6dc05986ae816f 0x1d543c88759054a 0x2dc40883290c2a 0x1c840588105017a) (w 0x2de3228bbc8163 0x57423b81510369 0x2f40588027179a 0x2c60988311021e))) (q (q (w 0x1c08a88db02f9 0x2a8c5f68568817b 0x6f40c28416820b 0x295426683e309e2) (w 0x2b440c58a3509ea 0xc0c31c85b9045a 0x41e0678345065e 0x5440598a0b09d1)) (q (w 0x45616b839a821f 0x5f636989ab0d71 0x184444826d07c9 0x1f141f241859356) (w 0x1a3c0c286cd079a 0x16f435d89ab1036 0x1a3a0c2c0b1068a 0xa940c241a19036)))))) (q (q (q (q (q (w 0x2cbc34f418585ae 0x15e410586d50916 0x1c443ac82d7030a 0x3c11d8824830b) (w 0xd7421a81cb006a 0x16f436a811510fa 0x130419685bf068a 0x6d62f682a3053e)) (q (w 0x122c597820b17f5 0x17b426082a5036a 0x6163ac8711030a 0x108c3a183e300a5) (w 0x30431880eb01fa 0xf344ee892b1132 0xf9439d86bb1692 0x1c441e687c5180e))) (q (q (w 0x1d6405881851692 0x8641c240c18eb6 0x6162f684c116ca 0x68636b82190341) (w 0xd142de84150229 0x2cc07e8484822b 0x15ca0dac7411036 0x90c3a280b30752)) (q (w 0x6e426982da8373 0xef421d873b036a 0x1b540b88a2501b2 0x196c15283150d76) (w 0xb5c1a285bd0652 0x1b54027884a836b 0x6d42bc82d705a2 0x130408a81a0809f)))) (q (q (q (w 0x1cec10681b8822b 0x289406c83bd0876 0xa9435d811502e2 0x1c4402785ed0982) (w 0x1d6c05880c10eb2 0x13e05880c10ee6 0x1922060c6170585 0x69c14f82af0722)) (q (w 0x1d742f686770cea 0xb642a385110652 0x45602787590e22 0x4545a483cd0351) (w 0x13c05887590e22 0x1c3c4548712822b 0x238c27c41a18a8e 0xe442f6829f034e))) (q (q (w 0x19d415781d30cee 0x1d642a382d90652 0x4543ac81a10eba 0x4543b9804f0162) (w 0x11a027c7210162 0x122c38a89ab16ca 0x1644339858e822b 0x29cc4428aa88343)) (q (w 0x122c40d8ba302e6 0x206c05e8708836b 0x1cec3d586af1716 0x11d427383e30332) (w 0x13c098811500a6 0xd1431c870f0e2a 0x19cc44740bd8162 0x11d40c282d10b22))))) (q (q (q (q (w 0x19ac05e81158e26 0x1c5c38783290cb6 0xee205ec0b10e2a 0x206c30441b9905e) (w 0x183434641d38d52 0x11d40e98b2f1356 0xf8c0cc873b1272 0x3ac02780b100a6)) (q (w 0x74e1a2863901de 0x1cea081c47b0205 0x119401883e31272 0x1b6c4d584770d86) (w 0xd1431c80ef03a6 0x13c5ba80eb017a 0x5c4069868c83a7 0x2c45618a9b036a))) (q (q (w 0x66439d893904ca 0x3ac02983e3009e 0x3ac05e83450c72 0xac2029c1d316ea) (w 0xcea0e9c2050272 0x74c39b83830892 0xdec39d89390d86 0x119c01883e304ca)) (q (w 0x1d4c36d847708ca 0x3bc1a2863900a6 0x13c0588b75017a 0x165c385405381d6) (w 0x102431783ed083a 0x26c22a84570002 0x1a541e883b706f6 0x4c44918b8900ca)))) (q (q (q (w 0x4fc00780590c82 0x61be83450b7a 0x1f3404dc2d10341 0x1c5c3878185086e) (w 0x1c4c194866b0cb6 0x61638a870d0002 0x1c2c40d80d30d29 0xdf438b8131030a)) (q (w 0x14c027870d0002 0xd2c59f40018162 0x12b4193882f0032 0x34e04f872e8033) (w 0x61635c881b0d39 0xe340018a5116c1 0xf445ec87c5076e 0x16425683dd0d3e))) (q (q (w 0xd142de813f1246 0x11a001c0d30032 0x34e09586ff052a 0x1cec35a881b0ac5) (w 0xc1be813101a6 0x252069c0b1009e 0x165c349405b80b6 0x1ad430980c700b6)) (q (w 0x3c06980190e76 0xdf430a85bd027e 0x4c40018329068a 0x1cea001c04f0162) (w 0x23fc60040958242 0x34e21b833b014a 0x1f3431b809b0e95 0x12b419380d3086e))))))) (q (q (q (q (q (q (w 0x34e194866b0cb6 0x304402d881b0d41 0xb544a0405b8262 0x48631b804305a6) (w 0x34c39d80c700b6 0x18542de813f001e 0x4c4194834506fa 0x1d64001804f0162)) (q (w 0x63ad80530002 0x2412389c1167d 0x117c29d80038376 0x1c1e883b7095a) (w 0x4c44918b890d2a 0x2202dc13f00b2 0x16c08a40b5816a 0xd1432d866b0b7a))) (q (q (w 0x1c5c38780bd0652 0x402980b10e2a 0x226c42e405b809e 0x66444887ed0eae) (w 0x2e409f8a570596 0xd141be809f0b7a 0xd3c00440bd8262 0xee40018265167e)) (q (w 0x248c02c869f07a2 0x14ec1a285bd027e 0x2f605e8007095a 0x25d41168bdd095d) (w 0x1fb4256838b121e 0x66444888370092 0x2d41be80b9097e 0x224405588370092)))) (q (q (q (w 0xdf405c8199097e 0x1d6409087548093 0x4fc024873b018e 0x2f41a2837d0b7a) (w 0x13c058805b0eb6 0x252024c00100a6 0x14c1a285bd0082 0x2c402780010092)) (q (w 0xb044c280508003 0x26ac0b882430056 0xa9421d86b68057 0xb6407e87470bda) (w 0x8f41cc813e8093 0x12bc2de809904ae 0x1241a285ed06fa 0x9cc000871105b2))) (q (q (w 0xf341804049809e 0x26ac109824280a3 0x69c15880cd162e 0xb843a085890eba) (w 0x18542d082a50d6e 0x2db2029c0fd0652 0xa9435b80530056 0x4c42c480fd0e8e)) (q (w 0xca430a85a10516 0x79c09f402b8aee 0xb643ae802b0a2a 0x1cec1a285bd0e22) (w 0x402780b10092 0xae000857704fe 0x1fa024c4ad0c51 0x19433385a91402))))) (q (q (q (q (w 0x14e194861505c2 0x17b202dc1030db1 0x35402d86bb054a 0x3ac0cc84bf0062) (w 0x4e4066835e8063 0xbd407282f880b7 0xd1431c8577095a 0x17c43ac829f00b6)) (q (w 0xcb42f686150b7a 0xc439d8329068a 0x15dc05880eb01de 0x1c4416c802b009e) (w 0x15dc02440318002 0x95c5ed40498332 0x12bc28a81a7018e 0x1cec3ae85ed06fa))) (q (q (w 0x1c4416c80310092 0x402780b104e6 0x2c402040318056 0xae018804f0056) (w 0xb8c04e8191135d 0xcbc2f683030b72 0x4015873b019e 0x2c43878715009e)) (q (w 0x10601882610de6 0x10401582fd0e75 0x1bfa015c0310de6 0xca430a875911b2) (w 0x2b2400080310056 0x2db2000c7210162 0x1cec09881330b3e 0xae00d83450c72)))) (q (q (q (w 0x1d443a383d90e69 0x1d2a018c01b0e76 0x151c45440418162 0x1d1440d87490093) (w 0x13e0e8873d0d6e 0x56c39d804107b2 0x409880310036 0x8cc33c40418162)) (q (w 0x1cdc414846d09a6 0xf9c2b98731108a 0x1cac39680af1036 0x10454e86610e12) (w 0x19ac39d802b0062 0x4c419786650652 0xae05880010036 0x2040fe84b5025d))) (q (q (w 0x1c4c40d820d1732 0x89434a86af0e1a 0x56c0ae801b0e76 0x2e62018c589026a) (w 0x1adc3a2881b0092 0xc407e81d10e7a 0x17c40ad87831722 0x40588131065a)) (q (w 0xb94059803a8063 0x2834575403b8262 0x4c408e86d30083 0x43c2f3404982ae) (w 0x11ac0a887d90262 0x13c00d873b0ae6 0xac018803b0092 0x4098815b0162)))))) (q (q (q (q (q (w 0x55c0be87708057 0x165c2e4403182b6 0x1434018403b8262 0x4058802b0063) (w 0xee402c81428057 0x296a024c33d083e 0x1e04282857b0636 0xa7c2a5807c809f)) (q (w 0x2c4020811c80b7 0x10600081310922 0xd041028451084d 0x13dc14f818e80fb) (w 0x83452e81fd00ee 0x1c4c40d84d31732 0x3dc11286950d5e 0x57409a80fd01f6))) (q (q (w 0x104098849102b6 0xcb42f883290cb6 0xde203bc7590002 0xdfc09b80cd015a) (w 0x193c1a2862d0562 0x6c39d83e9065e 0x1fc4c080ae80ff 0x11ac2b5845506f6)) (q (w 0x12442e483df165e 0x6c1a286410262 0x1abc40d871680ff 0xc6c16d40818d2a) (w 0x122c25383bd0a0a 0x44c3ad84d302a2 0xca432d81310922 0x1043ac807700fe)))) (q (q (q (w 0x25605880010056 0x16c19f83230be9 0x255409d853f0246 0x15ac1f483ab05b2) (w 0xca433a866b0c2a 0x1cec027832d0b7e 0x19ac32d815b02ba 0x2543aa801b0652)) (q (w 0x12443ac807700fe 0x402081310056 0x12440ad836b0162 0x2c401880010262) (w 0x2a6c36a402b8002 0x3ac099810a8063 0x13e23b801b0e76 0xdec23083e31715))) (q (q (w 0xd042128137040a 0xd1431c801b0e76 0x1b54020872f08ee 0x43c015800102ae) (w 0x55c09886d508ee 0x1dca020c02b0002 0x10436a84770776 0x405881570056)) (q (w 0xa2418840018e42 0x85c110402b83be 0xf5c0c440418522 0x1de220873a80b7) (w 0x10ec35d85130be5 0x4c418383450b7a 0xd142de881480ff 0x1bfc03f873b019e))))) (q (q (q (q (w 0x303c0cf407f860e 0x27bc09340958876 0xc0c17484db14ae 0x2760678131046e) (w 0xfe4f7803f0d5d 0x33c17480610d2a 0x1cec04e87090e2a 0xc1c37f807f012a)) (q (w 0x295c3b6813e80c3 0x2a8c232859501d6 0x1fc03081310332 0x14d40758b0280c3) (w 0x1cec067809586fa 0xc1c37f807f00c2 0x1fe523869480c3 0x295a04ec43900c1))) (q (q (w 0x263c0988535148e 0x16f404e873b019e 0xc1c37f8061068a 0x16f43b4888880c3) (w 0x1cec3d88059068a 0x27603080b9019e 0x25c0048a4f0039 0x1cec3d8809d000e)) (q (w 0x25e03080b9019e 0x17c27a879f0d3d 0x184174809d80b2 0x263a04bcaa7012e) (w 0x1cec5538061013a 0x25c08240ab8eda 0x1492056c0ab00c2 0xa6c27a818b132a)))) (q (q (q (w 0x162405986b706e6 0x1d1c197837d0b72 0x33c05680610a82 0xdca058caa70e76) (w 0x1abc18e85ef0022 0x16e401980f10166 0x1c3419782e906fa 0x1cec06780b10e2a)) (q (w 0x2b4553809700c2 0x2fc21d86ba8023 0xba402c8458812f 0x1840088aa7012e) (w 0x3e2008c0ab0872 0x1864088b67079a 0xf9426683c105ed 0x21dc1dc83831322))) (q (q (w 0xc1c37f8425067a 0x20441e68bd10eb2 0x18204bc6350cda 0x25c2e6898f10fa) (w 0x4418386ff019e 0x7a030c7110e76 0x7e51b897f0366 0x4141838061149e)) (q (w 0x2b9c008406180c2 0x5e4200406180c2 0x2ae0fa82c4812f 0xa12056c8110021) (w 0x1aec3ea89ab0b2e 0x1d0c11b80fd043a 0x4c418387110eb2 0x2c603080ad154e)))))))) (q (q (q (q (q (q (w 0xf344d58175138d 0x12f41c78298816b 0x14c43108123045e 0x1d6c10888cf05be) (w 0x172c3f7860701fa 0x28c0a240bd8daa 0x268a066c3cd17a2 0x1cec05a80cf017a)) (q (w 0x2f63a187590e22 0x844367837b11dd 0x1da411187c90712 0xf3406680bd06aa) (w 0x204428487110e86 0x18400880b10dfe 0x460088ae7060e 0x15c41838a4f0e9d))) (q (q (w 0x622030c011015a 0x4042b88ba90f36 0x44056806109be 0x62c27a84ce8023) (w 0xcbc2dc8a4f04a6 0x4437f801b0e76 0x1c32030c711060e 0x204403040ad8e72)) (q (w 0x1a6c0598bc480c3 0x1b22058c1311766 0x5640aa86af0166 0x28fc0fd40bd8d2a) (w 0xcc2066c32d0be2 0x34e10081e50a36 0x334254825f0a65 0x6344fb864d01a6)))) (q (q (q (w 0x16fc14582530326 0x4d407a85b90cca 0x174197832d0606 0x5442588131046e) (w 0x1cec18386ff019e 0x1845ae80110036 0x6c01f873a819b 0x116a01fc3070dfe)) (q (w 0x141c0c584d1067a 0x65c34a81fd080e 0x1c4c384803f01ab 0x196c09880cd1712) (w 0x17c41a2862d0652 0x1845ae8011065a 0xc1c37f80cf015a 0x2d74008801b0e76))) (q (q (w 0xfe066871500c2 0x1c4a056cb1b0641 0x2b42c440d581aa 0x18b42f880d5148e) (w 0xca41a2832d0cb6 0x1c245c4803f00ba 0x33c0988b5d019a 0x6c39d83070dfe)) (q (w 0x51a01fc0610022 0x27dc0e185b30c9a 0x146408682bf01ea 0x16fc1978665046e) (w 0xaea02ec193065a 0x34c02e8057026a 0x181c055814280af 0x17630085fd0b7a))))) (q (q (q (q (w 0x139c1e689430ec5 0x54402b406182a2 0xa2c19685bf0be2 0x94c11b80cf0606) (w 0x6c39d832f0b72 0x83a02bc3070dfe 0x25c39a856d024e 0x54403084e708a6)) (q (w 0x45a030c3070dfe 0x2cc36840ab81fa 0x2ac3a48bb31426 0x89c23580e100b2) (w 0xf3450d8017094e 0x1cec06781510262 0xc1c37f82370036 0x7cc0fb81ce8157))) (q (q (w 0x8dc067805d04a6 0x143c03080ab16da 0x33c258813100ae 0x6c39d83070dfe) (w 0x23f202bc03f0022 0x54c34a86c907be 0x17604b86af02b2 0x1c3418382fb0dfd)) (q (w 0x1cec02b803f00ba 0x5a02ec0110036 0x1860a880bd044e 0x2ae58c83df0d29) (w 0x174030850f0e11 0xfe008803f00ae 0xf9443483c1020d 0x54405b84f50ff6)))) (q (q (q (w 0x1bfc00d873b1022 0x27425d4057860e 0x1cec37f80cf0cba 0x4402b88110036) (w 0x2f1a02bc307007e 0x4c41b380eb1536 0x6c39d80cf02a2 0x10fc561897880bb)) (q (w 0x1742ca89ef08ee 0xd142de803f019e 0x1bfc00d873b1022 0x17602b83070022) (w 0x1974030c9790e5d 0x1cec1a285bd019e 0x25e421f409d8036 0x17404e40b78b12))) (q (q (w 0x4437f881100ae 0x27f45e34057860e 0x5c2538943044e 0x1760a883cd1436) (w 0x256443f808f0675 0x2f62738453012e 0x33c4d5858900c1 0x1cec57383450b7a)) (q (w 0xc1c02e80bd0dfe 0x54400d803f00ae 0xc7c5d940618022 0x27f45548b2f1522) (w 0x6c39d80cf0262 0x2562066c15105ce 0x18405b80cd00aa 0x2b9c1a285bd017a)))))) (q (q (q (q (w 0x1bfc067815100ba 0xfc008801b0e76 0x46388830700ae 0xfe0ca83c30ac1) (w 0x6c39d80cf026a 0x654034854280ab 0x72c2f240338066 0x4e42b085030072)) (q (w 0x50201cc0c50196 0x1e34301813d0066 0x15e06783528067 0x1ada02ec3070de6) (w 0x90c3c18b910566 0x7fa030c37d0a82 0x1cc43968735024e 0x2f614d824e816f))) (q (q (w 0x32e1ef82271631 0x33c38782b10e11 0xc1c00d86ff0e76 0x13c40540cd8022) (w 0x2b405b82b112f2 0x1cec067813113de 0xd1431c85bd0dfe 0x6c3b583290cd6)) (q (w 0x1b4a027c011060e 0x3ac07780551606 0x4c40278a570976 0x33437f873b019e) (w 0x6c3b5832d0c06 0x1a52027c011060e 0x15638787090122 0x10641be80eb142d)))) (q (q (q (w 0x2214598887f089a 0x132439f876900ae 0xc1c37f817508ee 0x1640124091800e) (w 0x1bfa056c2e9002a 0xc1c05680cd80ae 0x2b600887730122 0x202c01f85210d5d)) (q (w 0x23f402480590eb2 0xcf45d883cf0f3e 0xf94434832314aa 0x1cec37f8b05019e) (w 0x16f409880ad0036 0xcb430183450c72 0x12600883070ee6 0x443b980570129))) (q (q (w 0x13c18386ff0092 0xddc42940498092 0x5ec1e78b3108e6 0x1c174801500b2) (w 0xdd445840158122 0x114c27384a71552 0x13e1e680970446 0x15c363889506b9)) (q (w 0xf345f4801500ba 0xd142de804f02f6 0xc1c00880491592 0x2fa4027817b116a) (w 0x12404b8131079a 0x2b 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,136352328269855),(1,2821381867769768285201828621824797949308256370),(3,14698537099),(5,136903090692231),(6,53174921293809348404454691480333893642),(8,127006546542623),(9,113811332997265),(10,986402130801147935),(11,132505044123808),(12,626472622171585117411285262450),(13,1761313),(14,127008760782983),(15,1040455773166624950),(16,13826056343),(17,1044962122311057585),(18,113812406673550),(19,932345738648887327),(20,132505044336782),(21,4969752435707797175563102612275314),(22,6862900449927347257377),(23,34759975013187610843996185),(24,120407261921308),(25,1072090532207288853195393327126),(27,614090802672497257325397278751),(28,3800290518201205481495),(29,8892262994214253764639),(31,93695551315155561604104206),(32,11806425149669825126432),(33,62126769504288),(34,1042420474522404676401524826134),(35,76472675203013759916769312),(36,1080984320045695007),(37,9335043406478376927403),(38,139104395567159),(40,9298276038363789779086),(41,2535600815193824125284048259112966),(42,569514684613822455750634979383),(43,3691241495),(45,9187564032777866510481),(48,2765619113909768275144919169424661812011589654),(49,74962256289203565623779360),(51,1040445322906222615),(53,2312467067921468126577799649820703),(55,6715110286620191088654),(56,4058576456582307241998),(57,14943150779228091572246),(58,465521978768795551508016021619),(59,16711360598),(60,284759456894019337728144130070),(62,846782120068754462747490697230),(63,1121498572333203472),(64,837737704304345104),(67,1139547609016713330),(68,7084387473003888517145),(70,614076294640216609290952581153),(71,986405430208561266),(75,132505849569433),(77,7627097211314617322301903973392445),(78,65894057722984056651784223),(79,43432857034778),(80,544757697290793403921059741836),(81,1139537714150506703),(82,72542633564358457529598062),(83,8043343401828873404447),(84,33247673914433764719804422),(85,8892168409826455928848),(87,8892258490609593229343),(88,8043712740431107465247),(89,13892821145),(90,74962293128652917239718045),(91,931005871798895170287752036407),(93,1072089321879521192564993703950),(94,1693419987324559385),(96,37783211994006760236449824),(101,132504104468625),(102,12214067223),(107,954876934013198478),(108,139102919065715),(109,508942494168506382),(110,708163969013848118374596878394),(111,963857191877664907),(112,121509995208846),(113,8080637787865477259379),(116,1040449725315358862),(121,777520040665282849765950103585),(127,3763581697431596916742),(130,120410953343090),(132,120409073909917),(134,1414163272303001611),(135,8117499743118789156897),(136,990912327095312498),(140,127006882013353),(141,1139543208956854327),(143,1441214007528095800),(146,711652313672458273),(148,136355549855849),(150,596752993030566115558189105184),(158,1288047087694594070),(159,1288047087694594062),(160,1288047087694561294),(164,96723363845181756778397728),(165,1116998272919207993),(166,4058693541376458670099),(175,37782990439419792874274841),(179,9187564043225508986995),(183,8539508527291192037313336679260182),(190,1085493960878817304),(191,911232676665532743879649370157),(192,222104838832168),(193,7504776310391119793763775733227530),(194,1139537156407230480),(195,503638508511097501599067267999990800597032),(199,3800263490556664102922),(204,120410953375858),(205,411079378194402436672882157461673076981802),(209,10551893412126692392977),(212,596749967690404270427043487776),(216,9298280541963484373200),(218,1139547059394945169),(219,1134969232866893856),(220,1085484072321990798),(222,134154512908402),(223,128103306305670),(226,495431697165647920),(232,8892312533805926981663),(234,842271545871089778),(236,8892299034010014236811),(237,139104932995303),(238,1121528813870252205),(239,134705409581170),(246,10588931028657937719318),(252,134705409843314),(260,60478978670614),(266,105563585519647),(269,33852284366665173325643792),(273,1085485721589391520),(277,1121520566727778418),(287,495453140528414758),(288,995415378376646854),(290,708157922834867706985820971030),(292,100617327632498),(293,1017931725836279922),(294,206716307144760),(295,206716307046456),(300,508950192964501535),(305,118211795902578),(307,120410684416114),(309,72543150073141387529027615),(312,118211661160562),(327,61146921975066266677517461295383052332),(331,355814609279770649),(336,495431695890382873),(339,9187564043223428407410),(341,139102113751193),(342,13577312605488510992432),(344,56630687948822),(345,544997684231462937),(358,936862535235387531),(359,72542633375180876578807822),(366,864753253009842190),(371,136905372205213),(372,495413553277353998),(373,19647110820264355939139598),(375,495443793270063126),(377,74962256118053584033284126),(385,495426749027729430),(388,708167596529329799217442717727),(398,4464607509629169451033),(401,495443792464633887),(402,139104328786034),(403,1139534964968824946),(404,3383406),(405,66528239009848),(406,3539054),(407,3440750),(417,1253462),(418,3506286),(420,105563317084191),(429,56220363769805182005936159),(430,10551803340134145040398),(432,3473518),(433,126458200121478),(435,8855364983774905581590),(436,11437499269896189689875),(439,1121528813870252208),(441,11437526309087280939033),(446,495413553277386774),(448,139104932831451),(451,1121520566459342962),(452,1085481322937573391),(457,113813212414094),(466,1139547609620996210),(479,623994322949359861081496084495),(482,116562259992721),(483,130870278549740190469185550),(484,126457998794886),(489,9003029041347177382002),(490,14430118033),(493,33247858363856254948081687),(496,1080981022584717456),(498,1671321),(504,15168348274),(508,1121528813870309583),(510,19647073926779507122053142),(511,1121520564580032626),(512,132505849299097),(517,7504798598752878630140239046606888),(519,9335169523759611019379),(525,2250764014361141116938),(529,188022327492630),(534,9335174030110165229682),(537,16711868620),(542,1121523315976560841),(546,1139547610090455154),(551,11806208973589176360985),(553,136905372688544),(554,1558296054712582170),(556,127008023109774),(567,114363102134414),(572,1139547611030315221),(577,1099002568590942322),(579,139102651023520),(582,1139527816330846322),(584,105563720744993),(587,539804122121293674883617906710),(588,10551929466762301792281),(593,4464580488031405129753),(597,76473708756653131980701811),(599,495428948319420442),(605,495413003185995790),(608,495431697165582368),(613,132506722140336),(621,43432857034774),(622,7302553858654636839461814853238822),(624,1139543212379840688),(626,1044962122311319758),(628,864778000075456545),(629,1139547609687883890),(630,986405980031524979),(631,60476361097254),(641,56628540211214),(643,12322933991431280402446),(652,4243246565901516333082),(656,11437526317885521584153),(658,66527836307512),(659,39555389699240286043962857525530441146477140254738),(660,614090802119094934014599331872),(666,62266542601570839607631894),(667,111829881506892948957519927),(668,495431696897015825),(670,1139528917520367730),(678,136905372541104),(680,1139531115805499549),(681,1139543211641364653),(684,614090802635648843658031538208),(685,1139547611030061237),(687,923341288442667156),(688,56628540162062),(691,96723215973969593341706272),(692,990912328974811250),(695,8855473083357954768918),(700,495431696897146912),(703,2398324453952576544793),(704,76473745587107379573063794),(705,1139547610090717298),(706,76473745654662473360932978),(707,11843895192588060139576),(708,981886983817388059),(710,10552406893405934149686),(715,132505043935377),(716,120960507437201),(717,4243246565351491977242),(718,11806208973589243494429),(721,911196410293036462894704099358),(724,213856219643910),(726,218254266155014),(727,213308745809960),(728,34456525915544702910005266),(729,222652312666118),(730,224851335921670),(731,9335038907277064642675),(732,3449143),(733,864778000343957537),(734,3514655),(735,3547451),(737,1135039611275280400),(740,8892195421527541555231),(747,61479310120983581738122350168600051751),(749,1040445877024596103),(752,11806479192865622130736),(757,8855085734204428222496),(758,495431697165647904),(760,3547439),(761,4422075381114015667669157511020576),(765,3383607),(767,7674777888648294695046),(769,3547447),(770,475402222943967896214251495438),(773,11807033205447031390240),(774,495431695286394897),(775,13208364209366475784247),(777,10551929453568162258970),(781,62129386946608),(782,15975375799527758094353),(783,3547457),(785,13577312605488510795841),(786,1035927979517337616),(789,3481935),(792,3383639),(795,62126769537056),(796,3514711),(798,225331384312115152915699851293),(800,3514715),(802,139102248362098),(803,986406525491798130),(808,3481959),(812,91280983579209283288743950),(818,3449203),(819,222653185146895),(822,3449209),(831,9150080492256767639584),(832,1121528813870244013),(833,13872514559911175979064),(835,856720400505552597449374777372),(836,74960116115557459970883616),(858,963870386419859479),(871,869283242459783191),(892,8486186851288941322263),(924,517974436394754070),(927,136903090774173),(935,9298280541963484414134),(942,4612181450124486377504),(948,118211393101981),(949,131956832059503),(953,16108011631),(954,12765664862997775466522),(955,1139531666031222972),(960,1693419988130340967),(961,8486484160886587252763),(965,116562125701262),(966,3547423),(967,1360143716006101034),(968,1441214007528063008),(972,114363101986887),(973,136905372786861),(976,11437526296992653131814),(977,626472924402985975673557475504),(982,11806425149669825052697),(984,1040449725315334286),(996,1040449725382910154),(998,16980353224),(1000,3481903),(1001,16980353239),(1004,120960171901081),(1007,2629943),(1012,3210048751038095417370),(1014,139103053766856),(1019,8486213926214093299735),(1023,28724166766),(1024,1135012671697158205),(1030,16174882992),(1031,3481969),(1032,1966191),(1035,8486488679886492393677),(1036,864792845160382608),(1037,16979796113),(1043,136352327213111),(1046,1116976274834137143),(1047,132505379938511),(1049,1080990366620844071),(1050,7084369466306188484638),(1053,6862837357200896417807),(1057,960732748443412460455709827110),(1060,1139547609218121885),(1065,14832853192),(1067,1810641),(1072,1761484),(1073,684626312559992856),(1074,114362632364189),(1076,2040012),(1077,9335174025161289031864),(1084,563016481593212984),(1090,14765596832),(1097,9150269686871960772624),(1112,1135039612819579088),(1114,711654513233231905),(1115,1040449725517127830),(1118,1085494518957400233),(1120,9150449851754554531870),(1123,4464607497534541529120),(1128,1139547608681250930),(1129,777520040665260331767880409137),(1130,1121523315976364201),(1137,563012080190840864),(1140,139104597409992),(1141,1121528814205984976),(1145,981899081869263046),(1151,13758603409),(1156,544997681681326112),(1158,127000640020519),(1159,1017933926738837618),(1160,626470506182420868841535438992),(1165,10552519497145816055840),(1168,8855256894083166822423),(1171,91819019985034),(1174,9335174029560409325768),(1175,120960977616923),(1177,118211594018951),(1178,9150512907648506642489),(1192,132505916833952),(1196,138554640228553),(1198,132505916858528),(1200,1121528813803233487),(1201,1139544862318362829),(1203,139102180860061),(1205,1139547610493149365),(1206,13208918155969268596774),(1207,136901614297260),(1209,9335137985368885264541),(1213,8523413693780991590534),(1216,1035945575999725770),(1223,10551929453568162258958),(1229,1135039612819472587),(1231,9298280541962209190092),(1237,16174522521),(1239,34456636623030742931537938),(1244,100067437764751),(1245,1067469673812541582),(1246,1121530463137489065),(1251,74961444560407829555708056),(1252,14631428297),(1256,16980582621),(1257,139104932724896),(1263,132506722214088),(1276,213309618290737),(1277,1824007878944710662),(1278,14832697501),(1280,222105711312945),(1282,139102986346675),(1286,10537345169),(1293,139104395845792),(1299,130304208887976),(1304,1288065229636419601),(1306,127007486189734),(1308,2398310943702107897862),(1309,11437499272096421175334),(1313,1121528813870399654),(1315,16711393425),(1316,1080977173152120881),(1319,1859699),(1322,1540278906819895327),(1323,113260302041103),(1327,7600896314770914394139),(1330,136903090479249),(1331,927847086958313487),(1332,164378196393990),(1334,1121528813870055600),(1336,1139547610761625714),(1337,14228791441),(1341,1360213543517290510),(1342,1540278906014588953),(1344,1121528813870096557),(1352,132505178193935),(1356,6863008536317665730587),(1360,16980254908),(1364,9150548945242827260056),(1372,157785757630486),(1380,1884271),(1382,1581086),(1383,9187564043226314096808),(1384,11437373169657520111647),(1385,6125560065549484678394083299966982),(1387,1441187618913386528),(1388,11437373171306787553299),(1391,131954281414705),(1392,15435489319),(1394,11807051219837286547504),(1395,1687663),(1398,1117027412125221016),(1401,8744693534779314937998),(1405,1121530463808970936),(1408,16712081617),(1411,1751930493697449994),(1414,136905372696736),(1420,132505111232672),(1423,16711917725),(1424,136903157612701),(1425,9335174032310597722319),(1427,950361788171845811),(1430,132505916399761),(1432,120960172171409),(1433,132506722099376),(1440,13824679951),(1444,15436726383),(1447,136343804387383),(1448,1121528812259319953),(1452,139104933027954),(1454,16107815023),(1459,9663930383),(1461,85766269542459),(1462,8043708259925788049435),(1464,117651435413527),(1468,16106659889),(1469,9150666030035837517881),(1476,927843788423381007),(1478,6862891436128740794384),(1485,72846304009446391815987376),(1487,9334903784441547784225),(1488,9150666051479267893455),(1489,14429692049),(1494,1040455771018895529),(1497,8043492068451037167649),(1498,981871590654828571),(1500,1121501870935998497),(1507,85771570913311),(1511,7600923335263932358715),(1513,1499166),(1526,120410953343179),(1527,86871082803233),(1528,708163969235181989925675597855),(1543,83566574952471),(1551,11807051150018298118176)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574519 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x22144a880e3011d 0x1240ba847712ba 0x2a6409f404f802a 0x32c29a8a57181e) (w 0x16f402480970262 0x4400a8b49068a 0x2e3202ec04f060e 0x4c41be8a5f0346)) (q (w 0x1bda047c3450b7a 0x23c36786f30b1a 0xd142de805d02f6 0xc1c00880151692) (w 0x32c45a4015809e 0x25c027801502a2 0x1c5200ac1310092 0x1c3c38986af0566))) (q (q (w 0x5d41e789c68093 0x1894449827a809f 0x2c407e84bb00be 0x180c0248061009e) (w 0x2cc3b48c0f065a 0x5418386ff0e7e 0xdf2027c0110ee6 0x1762c48307019a)) (q (w 0x17202bc05706f9 0x13c0088773002a 0xf940a986b680bb 0xdec1ca84550d0e) (w 0x11ac191833d076a 0x16409883cf1662 0x33c00a85890976 0xd14320873b0dfe)))) (q (q (q (w 0x1745e383070036 0x13e0088773009e 0x291c35a80610091 0x540988ba3141a) (w 0x4418386ff0ee6 0x17618380cc8093 0x4f424b824516d9 0x54098804900ba)) (q (w 0x1dcc1a285bd009e 0xac43a540498022 0x13c5068a47016e 0x443b983290cd6) (w 0x12400d873b019e 0x1c4a02ec3070dfe 0x6c39d801100aa 0x295c01f878280ab))) (q (q (w 0xcb4301813106ce 0x33c02e80550ee6 0x1bfc024801b0e76 0x13c0088015060e) (w 0x443b98056807f 0x1bfc00a803f0b12 0x1b3c1be4049860e 0x2745c440558dfe)) (q (w 0x1cec06784bb0262 0xc1c37f801b0b12 0xfc02780110ee6 0x32a01fc049002a) (w 0x1da405a404982ea 0x20ea027c17505ce 0x4c42f982e9092e 0x1e0c03e8b6c80bb))))) (q (q (q (q (w 0x6c39d8131026a 0x18452b84ba80c3 0xd1431c805d1766 0x303c024804f1692) (w 0x4409886ff1356 0x12601f8015060e 0x90407083b11301 0x13e1e68223094e)) (q (w 0x2d24024858900ad 0x4400a803f009e 0x295a02ec3070dfe 0x1bfc06784bb0196) (w 0x2d2402e801b0e76 0xc1c0088131009e 0x540248589007e 0x445648054807f))) (q (q (w 0x540248589060e 0x14da008c03f02a2 0x2c9c2c1401581fe 0x2f438a403f888a) (w 0x4456640498d5e 0x13e26984a28023 0x1cea02aca7d0d75 0x24341b9405d8036)) (q (w 0x1abc0248a7d00c3 0xf8c0de40498e2a 0x30c11685450846 0x19ac39d831d049a) (w 0x1aec1a286390652 0x53c02c856080fb 0x712047c0eb057a 0x2642d882e30406)))) (q (q (q (w 0x13542a587a104f6 0x149443c832b0c06 0x1c3c0ca850d065a 0x23c0544091852a) (w 0x1e8413d80b901a2 0x81c1968603032a 0x23e2868295038a 0x12441ef89ab0249)) (q (w 0x5440e282011632 0x122c023409585b2 0x2b640688ad2808f 0xae404bc19504fa) (w 0x1e3c01a841a813b 0x102a054c70f0a06 0x2a411b82d5012e 0x18dc020804304ba))) (q (q (w 0x17c41948615041a 0xcbc332832d0c06 0x71c04c8a68812f 0x9ec01a800f039a) (w 0x140c3c78a3b04ee 0xb4c2eb4099832a 0x1c3c11b82d51476 0x2a6106811f0132)) (q (w 0x2661068099023d 0x21a427488ff0b75 0x3c2d440ad8896 0x6542818ad904fa) (w 0xafc0e1840b0b5e 0xc5c148828d021a 0x8dc02e820d0152 0x1bac47186f0801f)))))) (q (q (q (q (q (w 0x25c03b86c28153 0x18542b288e30f5a 0x32429340b18652 0x16fc301805d0172) (w 0xb40ae807e816b 0x2c7c087402d8dbe 0x34408685a880ff 0x2de421827d15b2)) (q (w 0xb6008802d0e0d 0x27205ec07f0921 0x15e43c7825d0522 0xcb430185f10982) (w 0xc640f880ba813b 0x149c07584af0b36 0x16fc05c80c91476 0x17419683030c06))) (q (q (w 0x234c2f040bb846e 0xb6430f86030b7e 0x3440c9827c8187 0x2ec06186f08193) (w 0x83415640cb865a 0x1041468186819b 0x1c82069c0430c6e 0x437440d58022)) (q (w 0x113c36a40e18022 0xf5424340e38d76 0x291c34f40e582da 0x3be374821502ba) (w 0x1d5435d809700ed 0x159400887730e42 0x1d5448487ad0eb2 0x1dcc39083290c2a)))) (q (q (q (w 0x26204bc5770022 0x1d543a5800f052a 0x180c2f883290c2a 0xcbc332832d0b7e) (w 0x1c442bb80d50ee6 0x2c40a4400f812e 0x185413980110eaa 0x3c06a87730652)) (q (w 0x2dc02e40978e22 0x25c06182d9032a 0x1c4411b875b0e96 0x180c2df80d5001e) (w 0x3e3b9832d0be2 0xba04bc5b71259 0xf40c1402f8526 0x19042cd80790eea))) (q (q (w 0xcbc332805d068a 0x1b7c0168000807b 0x1d54106860a805b 0xca430a827300f3) (w 0x34c3aa40b19022 0x199411b83290c2a 0x2c42b28811065e 0x4406a85770962)) (q (w 0x1d52058c711001e 0x2c405bc0d5036e 0x5401e40b18e22 0x17419786650e86) (w 0x8dc064815101b2 0x1c4402e832d0c06 0x204400784b101aa 0x44016400f8162))))) (q (q (q (q (w 0xb622586ba802b 0x2b945a7803d8526 0x204419486150022 0x3cc38880d5001e) (w 0x16fc05880d50e22 0x3e408832d0c06 0x2c61aa83930865 0xca430a807901a9)) (q (w 0x30e00882731022 0x93a064c3e30411 0x1cec35d805500c2 0x44139831080ab) (w 0xb442f5872080c3 0x111c3e684eb0b32 0x3c0308011064a 0x1c4405b88110186))) (q (q (w 0x1a7c0b186d480c3 0x1a9c0b286c2816f 0x206c0da80e28187 0xc9440883290c2a) (w 0xb443bb83e481a7 0x47c03e848b12ce 0x6c4138759016e 0x1ba440883290c2a)) (q (w 0x3c388800101a6 0x34e06a80610022 0x188c22384f311d1 0x34c5ac89d3077a) (w 0x196c06a8151001e 0x1d5440880610652 0x441068ae4801f 0x3c19486150e22)))) (q (q (q (w 0x1d54007c0d51022 0x3a030c0d5169e 0x1d5403080d5007a 0x1484072873a801f) (w 0x15dc38780810d2a 0x11c36a403d81c2 0xa5429c803d0b3a 0xcb430183290c2a)) (q (w 0x1384596403d81aa 0x1a3a069c69500c3 0x34c2ce804700c2 0x14e430a8201007a) (w 0x3c0708329118e 0x15201ec0d5052a 0x18c433684fb10c2 0x185430c85870bf6))) (q (q (w 0xf34155816901c6 0x2b2457387111436 0x38406a8295007a 0x38a01ec759001e) (w 0x1aba023c0b71036 0x122c4d58b2d0112 0x58c04040618022 0x15dc03086c902c2)) (q (w 0x1f64d5807c80c3 0xca430a80bb008e 0x38401e80610036 0x11e06a8295001e) (w 0x1d62040ca1b15cd 0xf40a88081008e 0x6bc536403d801e 0x137c2638acf0046))))))) (q (q (q (q (q (q (w 0x16a418a810c8047 0x1cec0688ad9013a 0x9f435d88430882 0x16fc30185f1032a) (w 0x1d2c1498237065a 0x9cc5278022808f 0x25ca040c00f007a 0x80436a854d1092)) (q (w 0x17b42bc859d05a2 0xca430a800f01aa 0x1c82044c711007a 0x443888089008e) (w 0xbc35d4047807a 0x10e422587430e76 0x1c843888b4912c2 0xf40078011008e))) (q (q (w 0x1114502803e805f 0x9cc256802f13a2 0xf400781db007a 0x35405d8060805f) (w 0x3c01e8011015a 0x7c453d4047805e 0xafc07580b504fa 0x11c18d83170a32)) (q (w 0x16fc06a8061046e 0x9cc19685f10c06 0x3c01e8011015a 0x1602023cac9005e) (w 0xfc2068a050702 0x12b40238583088a 0xbc00d803d04e6 0x258a01fc081005f)))) (q (q (q (w 0x2d64434833513be 0xf401784df007e 0x440a4402f801e 0xbc194861504e6) (w 0xcf44b6899a807b 0xfe41781b9076e 0x267a023c02f0eb5 0xb2030c82f102e)) (q (w 0x35401e804702be 0x254378402d8e22 0x9cc00880011182 0x5406a800f005e) (w 0x4424882e7005a 0x56007802d02a2 0xbc38b80910e29 0xb64047404781aa))) (q (q (w 0x1740a8875b0eb2 0xbc06a80470e96 0x38a00ac015005a 0x1c440a882e70896) (w 0x3541948615001e 0x56564802d002a 0xa5400d807d016d 0x58c10080aa808f)) (q (w 0x26ac40086c9038a 0x19ac00a80110092 0x18e419686030652 0x544017800f068a) (w 0x35414a803d00ba 0x82c2e18b188093 0xf7c061407d8402 0x71440089ab10ca))))) (q (q (q (q (w 0x25640a886f100fa 0x35414a803d005e 0x3c00a80110002 0x2c641ef804680fb) (w 0x32c03e85e10402 0x4400082950092 0xf40a883290c2a 0x1d64007802f01aa)) (q (w 0x2c3458081b0807b 0xbc01e802d02a2 0x3a016c00f002a 0x1c4400887210352) (w 0x4b201ec02f0eb6 0x161a023c10506aa 0x5ac3ec83e50742 0x19b401e804700aa))) (q (q (w 0x185430c85fb0c62 0x1ba43ac8827079a 0x9cc57387210292 0x5401680110002) (w 0x2da01ec00f005e 0x5c4328aa90026 0x2b9c39086e9079a 0x256401e81510036)) (q (w 0x5401780110002 0xeda009c02d001e 0x137c1b7899b1372 0xa4c2a280c0802f) (w 0x1c4435d8afb05b2 0x21440c875b0e42 0x13cc0a880290896 0x23ac0d884a71336)))) (q (q (q (w 0x4434083cd1666 0x5400984df005e 0x3e0168ae7001e 0x1fb404b40138dfe) (w 0xb61ae86a8802b 0x4a017c3cd08dd 0xf6008800117a6 0x66a024c30f0025)) (q (w 0x18dc02185f105a6 0x200202ac20d065a 0x142431b835b14ca 0xf400887130dbe) (w 0xcec1b6886a80fb 0xf1406b83b90706 0xa2c02c805f0d3e 0x204400880430c0a))) (q (q (w 0xf423c8755041a 0x20637480d50e22 0x241248267010d 0x1b52044c00b000e) (w 0xb5c01e891b14ca 0x1c441a286370b7a 0x20606a88110102 0x3541068c1f00f9)) (q (w 0x1d5404083290c2a 0x10e41e9407d9022 0x2065ac8325095a 0x4c008807f004d) (w 0x9e374807d007a 0x290c262828110d5 0xfe426f85b7149e 0x2a04591859280fb)))))) (q (q (q (q (q (w 0x23540c484fd03ba 0x1f44e489df149e 0x90203ec4df12d6 0xfc41e48585105e) (w 0x2244e484ad0b06 0x9c01e80130016 0x2264cd83b680ff 0xa4047c0850451)) (q (w 0x1f44cd8a4f175a 0x258426f868106de 0x17fa048c3cd08a6 0x21a41b18393010a) (w 0xf3450d84390f46 0x25e05380d4812b 0x9c04880950eb6 0x4401e80130016))) (q (q (w 0x23c58640918e22 0x22c45278bad0052 0x1a041b7807d1336 0x4c008809109be) (w 0x1f601383cd007a 0x25843ad80970e21 0x1f4013803d00fe 0x1ec06f802a80ff)) (q (w 0x22f4154819d137a 0x26ec0c48b0d010a 0x112c4ef8869072e 0x23ac1b78443054e) (w 0x137c1fc8681088e 0x2c008807d00fe 0x9c1e6803d0026 0xf400880bd0dd2)))) (q (q (q (w 0x1cbc005c013061e 0x203c336809a804f 0xd8419784750c6e 0x1b7c37086eb0152) (w 0x4400086ef0dce 0x1b82000c00b0ed6 0x443b58a57059e 0x9ac36f402b8016)) (q (w 0x1814374407b8016 0x2b7c52b802b00f6 0x1dac0008011148e 0xd7436540018016) (w 0x4438386e114ce 0x964362402b8016 0x1ec31b8bcf05ae 0x16f400080a50056))) (q (q (w 0x2c3b58011068a 0x1c1c18486e08003 0x1812015c00b0022 0x1dac0088adf14ae) (w 0x18da03ec07b0016 0x2ed4052809f179e 0x1ec008807d148e 0x1dac1a285bd0056)) (q (w 0x1f600080e10016 0x168c32c84b30a0d 0x1b145238a570d22 0x1bac106863705ae) (w 0x1ec03e86e70dc6 0x1f4431585bd0056 0x3841b08345101e 0x4005876b0022))))) (q (q (q (q (w 0x29ca000c013061e 0x18dc40089d30886 0x15d2015ca470022 0x157c1cf80a104de) (w 0x186c19d89fd09a2 0x112c1de83e106e2 0x1aa203ec1691642 0x295c523802b02ee)) (q (w 0x2c15081a503fa 0x10c10683610fa2 0x29c41df80da80ff 0x13cc03f840b0dd2) (w 0xb5c16a82b9051e 0x1d7402a82d105a6 0x83403d86370086 0x4258800f01aa))) (q (q (w 0x19941b0880f0aca 0x2c5ae803d065e 0x3e0b6802a8003 0x1f43888b6b0c6d) (w 0x10c168828b001e 0x406a820d0c6e 0x63aa800b007a 0x3e24c806d0059)) (q (w 0xf40088a471771 0x112c274402b8002 0xac000803d0022 0x112c07040018092) (w 0xb621c80e08057 0xf6005801117e1 0x12643028a4710c5 0x1ffc2de806d001e)))) (q (q (q (w 0x16f401e80dd004e 0x38400580110ffe 0xb439d800b1692 0x59a007c6e90056) (w 0x3c070800b005a 0x8414440278002 0x2bec0d6811903be 0x4c153896f0312)) (q (w 0x1e6c265843909ca 0x137c00580270886 0x2e000800f01c2 0x440a882e70921) (w 0x124070800b0002 0x1a0a005c2b70003 0x1d643ad8129104e 0x1dcc194866b0dfe))) (q (q (w 0x461768000801f 0x2009c1d50001 0x2c0e3402185e2 0xae1858000804f) (w 0x2016c30d0001 0xb1c000403d860a 0x15616480008093 0x203dc3ff0001)) (q (w 0x424000407d8222 0x2465cf800080ff 0x204ac24b0001 0x154400040978aa6) (w 0x1ae005806a8137 0xe2000c0750001 0x2c4d740398016 0x2e005803280eb)))))))) (q (q (q (q (q (q (q (w 0x8404d84810095 0xce56b87208043 0x271a025c06f0e75 0x54408780b3093e) (w 0x1fc36a406f8036 0x9dc3fb830280ff 0x18a04dc32f0b72 0x2b42031c723006e)) (q (w 0x276375883316f6 0x15420781d70955 0x27e01e800e80ab 0xe409f405580aa) (w 0x6ac066403985d2 0x103c0e484f30302 0x19404985b30956 0x97406d800100d2))) (q (q (w 0x1c84294804305a2 0x18c3b983290cb6 0x15602a803d05e6 0x9f411f852b0f01) (w 0x1c94067819509a6 0xca433586e10e3e 0x18e3b9832f0b72 0x2640a5881b0119)) (q (w 0x1bfc0ae815b030a 0x1bbc41a8098811b 0x16e4031808d0dce 0xd8419786150fa2) (w 0x1bfc02e87730652 0xcbc2dc8063813a 0x1dcc02a805d0dfe 0x1c8202ac09f007a)))) (q (q (q (w 0x1e3c3a5408d807a 0x8341b087d10382 0x6540bf40998ee6 0x16cc56986530302) (w 0x10404c80010126 0xb4430a80550aca 0x1a431b804304ba 0x1f4419683c700ca)) (q (w 0xca432d820d06c2 0x1ba437f808d0ee6 0xa3413b40998eaa 0x2b404c409d8462) (w 0x199a02ac055007a 0x1d6450087a10472 0xd843e885610f1e 0x26619785b9013a))) (q (q (w 0x2b241a285bd0071 0xe40f3867e8073 0x2b843a58ac90132 0xf439086e90dfe) (w 0x6245a8872e8133 0xe4036805f0d3e 0x1de03b86b8813f 0x1cb426d8297019e)) (q (w 0x62430e869d16a2 0x2b24196804d013e 0x26439086e90dfe 0x9ea026c055007a) (w 0x27446389f9160e 0xcbc2dc8a67126a 0x93204cc06500da 0x1cba04ec2950cd6))))) (q (q (q (q (w 0xe402c806d00a2 0xf443cc409f8e96 0x2762a3809c8143 0x15437f809f0dd1) (w 0x10cc39d409f809a 0x9f4053c0cf014b 0x143419785b9032a 0xd1c0d58ad08153)) (q (w 0x183c25c84dd06ca 0x292055c1950a1a 0xee2052c50d05de 0x2fc03b40b39522) (w 0xd142de82e9131e 0x1cb45a8869c80ef 0x29205ac06d00be 0x2ac297869f0142))) (q (q (w 0x199c2da86530c4e 0xce405380a90472 0x19442b28511007e 0x65419785b906c2) (w 0x194036806900b2 0x1b4397803f80be 0x1da050cac90072 0x6fa03bc0a11592)) (q (w 0x4045800501ce 0x78451381e315e6 0xf4410f80890a46 0x2d4396869d0312) (w 0x1dc02c806d00be 0x27c02686e90142 0x86a002c6ff00aa 0x158418d81a70396)))) (q (q (q (w 0x56c0be404d8a06 0x13203bc71f02ae 0x144401e85c90106 0xfc5a8811a809b) (w 0xf42e480af104e 0x9f4118804d00da 0x1bfc067819504f6 0x2b2419785b900ba)) (q (w 0xfc01e8076807f 0x16374800500aa 0xfe286819509dd 0xca026c0c506d1) (w 0x178c013803d039a 0x65402680690b5a 0xfc28186e9006a 0xcbc2dc83290c2a))) (q (q (w 0x1c82013c74b1592 0xe403480651472 0xcbc2dc8255009a 0xf437481951592) (w 0x1bfc3a58005004e 0x2bc1e8846e804f 0x1dc281805900da 0x1ba401e81510b92)) (q (w 0x1c82019c0270dfe 0x1dc0ca8ad10636 0x2b2419785b900ba 0x1bfc019803d0dd2) (w 0x2b40074033804e 0x3e0198027007a 0x4401e855b00c5 0x1dcc19785b9001e)))))) (q (q (q (q (q (w 0x9c02e86ff0066 0x9d45694005800a 0x15a007c041051a 0x1ba400280eb1592) (w 0x3c31b40058dfe 0x1c643988a490f22 0x2e4062873b0f62 0x1a402c837d0c26)) (q (w 0x1e34194861500da 0x2e82007c32d0be2 0x5fc0c040118162 0x8436640278ca6) (w 0x24c076872b0002 0x156c013866700e6 0x18dc020828d05a2 0x1cc42ac87911212))) (q (q (w 0x196c30a806d0e32 0x3ac196878d0652 0x27ec01340018272 0x5414687430043) (w 0x242431b8041087a 0x1d5439080790f22 0x12c400780010022 0x1a402c8a4f000a)) (q (w 0x6194865b0c2a 0x1e341be861300cd 0x7ac4634015865a 0x1b438c87350132) (w 0xd60f5827a8067 0x5409c860b104e 0x180c00080230066 0x14194832d0c2a)))) (q (q (q (w 0x1aea000c059149e 0x2d9c390857f0b2e 0x7dc0f78ae71022 0x25ea000c03d0002) (w 0x460088015803a 0x7601e82dd0ea9 0x1a7a019c3db03f9 0x1c8435d860d1036)) (q (w 0xe601e82e9017e 0x1aec39d801501d1 0xbaa00ac0bf019e 0x5401fc14103da) (w 0xe45738721104e 0x400e8023007a 0x1bfc3748a4f000a 0x199c1f58a548003))) (q (q (w 0xa3431c865b004e 0x18dc1a283290522 0x5648485090086 0xcb434486030069) (w 0x1f7c2b3401d905a 0x740fb81ef04f6 0x2de4019401d905a 0xcb42f882e9011a)) (q (w 0x1d62011cb4115ce 0x1d6c0468329013a 0x8c5738a4f0e9e 0x8e3748001000a) (w 0x20440088b7105d1 0x543904027949e 0x293c008873b0eaa 0x1401184b1004e))))) (q (q (q (q (w 0x17c012869e8023 0x8c008802700b2 0x5cc3654011800a 0x1c7434b83e70c7a) (w 0x241e885da802b 0x209c01f40098d4a 0x1fa2012c2e90e42 0xcec19e840d125e)) (q (w 0x256427683b910a6 0x33c0128059079a 0x293c3a7801f0e76 0x740bb8b66804f) (w 0xa4017837b002a 0x9402c805f004e 0x33c00080110e9e 0x8c527801f0e76))) (q (q (w 0x1bfc374803d000a 0x1a402940018056 0x46063814c800b 0x2340ab815100fd) (w 0xc4c07740158002 0x23400a80450002 0x1bfc0678b5d065e 0xc200ec00100ba)) (q (w 0x33c0a884bb01d6 0x143c0ab805d0dfe 0x23418980af00da 0x742011c01d0002) (w 0x2bc28780230e72 0x33c00e808d0626 0xac000805d0dfe 0x6c0b7832e803b)))) (q (q (q (w 0x204402e86ff019e 0x400e80bd002a 0x1ba00ac03d0056 0x2f425385bb08ee) (w 0x5442e483d10076 0xf400e80150002 0x1e2000c02d0dd2 0x6d200ac32d0c3e)) (q (w 0x12442748091091a 0x303c26d401b8002 0x1ba41a486ff0e5e 0x258c434401d8056) (w 0x8e0008b5913a2 0x9e02189210add 0x13a00ec02d0039 0x1c8c38f8725032a))) (q (q (w 0x52c01386b10dea 0xa6024853c804f 0x10bc37480b905d1 0x1641cb858b03f2) (w 0x116443087d30f92 0xac00f83550c8a 0x7e0008811003a 0x2fc017c00b0659)) (q (w 0x1b8435886f50e3e 0x2342018c0010056 0x120c04040338092 0x400f84ad16b2) (w 0x52c0218720803f 0x7e0158755003e 0x441780291541 0x24440428b9a8053))))))) (q (q (q (q (q (q (w 0x28c2438bed071a 0xa43e482cd0772 0xa600f801d06aa 0x160c1d284290481) (w 0x4193882f085a 0xc49980128073 0x640038199121e 0xc9c04a882f0072)) (q (w 0x400f8029095a 0x3240434003803a 0x1ad439d88690066 0x2044000802b0006) (w 0xee403e89268033 0xd3451a88f3059a 0xc94051844d066a 0x7400080190c8a))) (q (q (w 0x64013401f8006 0xac001873b003e 0x1aa00fc0230033 0x46404740238002) (w 0xcdc1a6880d0f16 0x163c02481bc804f 0x9c2268aed081a 0x191450d80a3012e)) (q (w 0x740018001003e 0x2b2401840198032 0x1bfc01186e8804f 0x2b2400f814b004e) (w 0xac001873b0032 0xc056801a8007 0xa4c02187548007 0x1c8401586ff0d76)))) (q (q (q (w 0x6e149806a8033 0x16419e8ab90281 0xf3400b8089099a 0xac1fc873b09be) (w 0x641fc86b50dd2 0x5e001801d0056 0xe0c1da88570ad1 0x4c21983570c8e)) (q (w 0x1840038001121e 0x400c84ad0456 0x1e00b8003003a 0x10a009c0170061) (w 0xbc35c40198526 0x8e0008019003f 0xa74171818f15a5 0x5342f8806900ca))) (q (q (w 0xba415080430c6e 0x1bf437d8705065a 0x8e10680230d5a 0x1be4062829115a5) (w 0x17c403486ff04ba 0xcb4021863700e2 0x8343b9802b0046 0x1aac00c86dc8047)) (q (w 0x1dcc00987550046 0x1c00b80030056 0x1c7c2868012800f 0x16c34e4013802e) (w 0xba40058a31016a 0x303c196878d0002 0x4256807b070e 0x1ec1c3805a8017))))) (q (q (q (q (w 0x1a4c5a884ad0002 0x1c015800b0c1a 0x1ba400e80170026 0x7a003c0171592) (w 0x439d801b0002 0x7bc0fb83fc8017 0x1ae41498019807e 0x1ad4374800b0a1a)) (q (w 0x4c00386ff0056 0x2ca003c02b002e 0x11c004400b80b2 0x22dc131827103b2) (w 0x1d5400582e90172 0x41aa80430a72 0x1e34032800c8013 0xba435686150b8a))) (q (q (w 0x1ad40358329065a 0x1c0a580090e76 0x1c84000801d0056 0xe2405f803e8013) (w 0xac1aa86bb0dfe 0x1aec00c86fe8017 0x142401b800b0d6a 0xac003814b0012)) (q (w 0x263748721003a 0xdc174805900a1 0x26a005c02b0086 0x1bfc00080c500ea) (w 0x17b410182070016 0x1c840a580030af2 0x7401580070012 0x1ae405f80188007)))) (q (q (q (w 0x52c001850d0dfa 0xac00380090e42 0xb437483490dd2 0x4286802e8007) (w 0xe01e8002800f 0x1bd438f80cf000d 0x2e21d80028013 0xa340348021001d)) (q (w 0x10c06d80410e8e 0x185429484b11212 0x363aa83290cb6 0x1cd449a8035118d) (w 0xcbc2dc84db004a 0x1d42007c72115ce 0x1e003806b052a 0x92009c44b0005))) (q (q (w 0x2c39d80cf16ce 0x1bfc00980031036 0x204400a40178dd2 0x5600181770802) (w 0x2d9c37f80cf0049 0x2c39d80150033 0x3a00ac0130e42 0xc00680cf0b2e)) (q (w 0x2c39d8721002a 0x2042006c6ff0026 0xc0068ae70b2e 0x4c005873b0032) (w 0xc0048342801b 0x406780068013 0x1c1400880048003 0x12c00087030df6)))))) (q (w 0x54004800b0e76 0x5c0068ac90026 0x283424840018dd2 0x1c845f780030002) (w 0xf4016802b0002 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h53 h59 h61 h95 h108 h112 h117
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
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
  have u33 := (R (R Z4093 u53 53) u117 117)
  have u97 := (R (R Z4094 u53 53) u117 117)
  have u50 := (R (R Z4143 u53 53) u117 117)
  have u114 := (R (R Z4144 u53 53) u117 117)
  have good : Claims4 f s2574519 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1182,(R Z2111 u97 97),Z3578⟩,⟨(R Z351 u87 87),(R u95 Z1372 95),Z2365,Z3881⟩,⟨Z638,Z1548,(R (R Z2802 u114 114) u117 117),Z4046⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R Z1875 u33 33) u53 53),(R Z3200 u61 61),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩⟩,⟨⟨(R u65 Z129 65),Z1225,(R (R Z2191 u44 44) u59 59),Z3620⟩,⟨(R u65 Z437 65),Z1411,(R u112 (R u108 Z2474 108) 112),Z3914⟩,⟨Z690,(R Z1630 u31 31),(R (R Z2907 u119 119) u128 128),(R (R Z4074 u53 53) u117 117)⟩,⟨(R (R Z964 u81 81) u87 87),(R u98 Z1948 98),(R u63 Z3268 63),(R (R Z964 u81 81) u87 87)⟩⟩,⟨⟨(R u65 Z225 65),Z1265,(R u108 Z2259 108),Z3739⟩,⟨Z519,(R (R Z1470 u31 31) u61 61),Z2630,Z3938⟩,⟨(R Z749 u31 31),Z1763,(R (R Z2961 u123 123) u125 125),Z4127⟩,⟨Z1023,(R u112 Z2039 112),Z3341,Z1023⟩⟩,⟨⟨Z309,(R u18 Z1305 18),(R (R Z2323 u111 111) u125 125),Z3833⟩,⟨(R Z588 u44 44),Z1513,Z2679,Z3966⟩,⟨Z789,(R Z1795 u97 97),(R Z3015 u114 114),Z4164⟩,⟨(R u82 Z1120 82),Z2060,Z3517,(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u23 Z1189 23),(R u34 Z2122 34),Z3593⟩,⟨Z401,(R Z1391 u123 123),(R u112 Z2370 112),Z3885⟩,⟨Z654,(R u127 (R u95 Z1589 95) 127),(R u63 (R u23 Z2815 23) 63),Z4053⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1893,Z3223,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩⟩,⟨⟨Z186,(R Z1229 u87 87),(R u108 Z2198 108),Z3670⟩,⟨(R u65 Z447 65),Z1429,(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3918⟩,⟨Z720,(R u95 Z1637 95),Z2912,Z4103⟩,⟨(R u18 Z982 18),Z1979,Z3317,(R u18 Z982 18)⟩⟩,⟨⟨(R u65 Z238 65),Z1277,(R u112 (R u108 Z2267 108) 112),Z3765⟩,⟨Z528,(R u95 Z1475 95),(R Z2643 u119 119),Z3945⟩,⟨(R u95 Z753 95),(R Z1770 u33 33),Z2977,Z4132⟩,⟨Z1076,Z2043,Z3460,Z1076⟩⟩,⟨⟨(R u23 Z317 23),(R u82 Z1325 82),(R (R Z2328 u111 111) u125 125),Z3854⟩,⟨Z612,Z1528,Z2690,(R (R Z3976 u53 53) u117 117)⟩,⟨(R u112 Z807 112),(R u98 Z1826 98),(R Z3093 u59 59),(R u112 Z807 112)⟩,⟨(R u23 Z1133 23),Z2077,Z3538,(R u23 Z1133 23)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1196,(R u98 Z2151 98),Z3602⟩,⟨Z405,Z1399,Z2380,Z3897⟩,⟨Z663,(R u95 (R Z1600 u87 87) 95),Z2859,(R (R Z4060 u53 53) u117 117)⟩,⟨Z926,(R u34 Z1922 34),(R (R Z3227 u125 125) u128 128),Z926⟩⟩,⟨⟨Z194,Z1239,(R u112 (R u108 Z2250 108) 112),Z3716⟩,⟨Z455,Z1441,Z2594,Z3925⟩,⟨Z724,(R Z1658 u128 128),(R (R Z2933 u59 59) u61 61),Z4110⟩,⟨(R u82 Z999 82),Z1997,Z3324,(R u82 Z999 82)⟩⟩,⟨⟨Z288,(R Z1285 u81 81),Z2294,Z3789⟩,⟨Z532,Z1500,Z2647,Z3951⟩,⟨Z777,Z1780,Z2994,Z4156⟩,⟨(R u18 Z1087 18),Z2047,Z3465,(R u18 Z1087 18)⟩⟩,⟨⟨Z331,Z1337,(R u112 Z2356 112),Z3864⟩,⟨Z622,Z1536,(R Z2699 u114 114),Z3980⟩,⟨(R u112 Z816 112),(R u108 (R u98 Z1836 98) 108),Z3112,(R u112 Z816 112)⟩,⟨(R u23 Z1141 23),Z2093,Z3543,(R u23 Z1141 23)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1202,(R u108 (R u98 Z2158 98) 108),Z3616⟩,⟨(R u1 Z420 1),Z1403,(R u63 Z2399 63),Z3906⟩,⟨Z668,Z1620,Z2884,Z4067⟩,⟨Z937,(R u98 Z1938 98),(R u63 Z3244 63),Z937⟩⟩,⟨⟨(R u1 Z211 1),Z1251,(R u112 (R u108 Z2255 108) 112),Z3722⟩,⟨Z512,Z1452,(R Z2616 u59 59),Z3934⟩,⟨Z735,(R u98 Z1739 98),Z2946,Z4118⟩,⟨(R u82 Z1009 82),(R (R Z2009 u111 111) u119 119),Z3333,(R u82 Z1009 82)⟩⟩,⟨⟨Z300,(R u18 Z1293 18),Z2307,Z3823⟩,⟨Z554,Z1504,Z2665,Z3959⟩,⟨Z782,Z1791,Z3003,(R (R Z4160 u53 53) u117 117)⟩,⟨(R u82 Z1113 82),(R u112 Z2054 112),Z3493,(R u82 Z1113 82)⟩⟩,⟨⟨Z344,(R (R Z1364 u31 31) u59 59),Z2361,Z3875⟩,⟨Z632,Z1542,(R (R Z2776 u50 50) u53 53),Z4039⟩,⟨(R u112 Z822 112),(R u98 Z1841 98),Z3190,(R u112 Z822 112)⟩,⟨(R (R u23 Z1151 23) u31 31),Z2102,Z3560,(R (R u23 Z1151 23) u31 31)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u23 Z1184 23),(R Z2112 u97 97),Z3579⟩,⟨Z353,(R u95 Z1378 95),(R u112 Z2367 112),Z3882⟩,⟨Z648,Z1551,(R (R Z2804 u114 114) u117 117),Z4048⟩,⟨(R u82 Z906 82),Z1880,(R Z3201 u61 61),(R u82 Z906 82)⟩⟩,⟨⟨(R u65 Z130 65),Z1226,(R (R Z2193 u44 44) u59 59),Z3632⟩,⟨(R u65 Z440 65),Z1412,(R u112 Z2476 112),Z3915⟩,⟨Z695,(R Z1631 u31 31),(R (R Z2909 u119 119) u128 128),Z4075⟩,⟨(R (R Z965 u81 81) u87 87),(R u98 Z1949 98),(R u63 Z3269 63),(R (R Z965 u81 81) u87 87)⟩⟩,⟨⟨(R u65 Z227 65),Z1268,(R u112 (R u108 Z2261 108) 112),Z3741⟩,⟨Z522,(R (R Z1471 u31 31) u61 61),Z2636,Z3939⟩,⟨(R Z750 u31 31),Z1764,(R (R Z2964 u123 123) u125 125),(R (R Z4128 u53 53) u117 117)⟩,⟨(R u23 Z1025 23),Z2040,Z3403,(R u23 Z1025 23)⟩⟩,⟨⟨(R u23 Z310 23),(R u82 Z1316 82),(R Z2324 u111 111),Z3835⟩,⟨(R Z590 u44 44),Z1515,Z2680,Z3969⟩,⟨Z791,(R Z1796 u97 97),(R Z3017 u114 114),Z4165⟩,⟨(R u82 Z1121 82),Z2064,Z3521,(R u82 Z1121 82)⟩⟩⟩,⟨⟨⟨Z88,(R u23 Z1190 23),(R u34 Z2125 34),Z3594⟩,⟨Z402,Z1394,(R u112 Z2371 112),Z3886⟩,⟨Z657,(R u127 (R u95 Z1592 95) 127),(R u63 Z2823 63),Z4054⟩,⟨Z917,(R (R Z1901 u97 97) u117 117),(R (R Z3224 u125 125) u128 128),Z917⟩⟩,⟨⟨(R Z190 u66 66),(R Z1231 u87 87),(R u108 Z2200 108),Z3684⟩,⟨(R u65 Z449 65),Z1433,(R (R (R (R Z2513 u17 17) u33 33) u50 50) u53 53),Z3919⟩,⟨Z721,(R u95 Z1638 95),Z2921,Z4104⟩,⟨(R u18 Z985 18),Z1982,Z3318,(R u18 Z985 18)⟩⟩,⟨⟨(R u65 Z239 65),Z1280,(R u112 (R u108 Z2268 108) 112),Z3773⟩,⟨Z529,Z1479,(R Z2644 u123 123),Z3946⟩,⟨(R u95 Z758 95),Z1777,Z2978,(R (R Z4153 u53 53) u117 117)⟩,⟨(R u18 Z1077 18),Z2044,Z3462,(R u18 Z1077 18)⟩⟩,⟨⟨(R u23 Z319 23),(R u82 Z1329 82),Z2329,Z3858⟩,⟨Z618,Z1530,Z2691,Z3977⟩,⟨(R u112 Z810 112),(R u108 (R u98 Z1827 98) 108),(R (R Z3094 u44 44) u59 59),(R u112 Z810 112)⟩,⟨(R u23 Z1135 23),Z2080,Z3539,(R u23 Z1135 23)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1197,(R u98 Z2152 98),Z3613⟩,⟨Z406,Z1400,(R u63 Z2394 63),Z3901⟩,⟨Z664,Z1606,Z2872,Z4061⟩,⟨(R u23 Z934 23),(R u98 Z1932 98),(R Z3229 u128 128),(R u23 Z934 23)⟩⟩,⟨⟨(R u1 Z205 1),Z1242,(R u108 Z2252 108),Z3718⟩,⟨Z486,Z1444,Z2604,Z3928⟩,⟨Z725,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2934 u59 59) u61 61),Z4111⟩,⟨(R u82 Z1000 82),(R (R Z2005 u111 111) u119 119),Z3325,(R u82 Z1000 82)⟩⟩,⟨⟨(R Z294 u66 66),(R Z1287 u81 81),(R Z2299 u61 61),Z3799⟩,⟨Z541,Z1501,Z2652,Z3955⟩,⟨Z778,Z1781,Z2995,Z4157⟩,⟨(R u18 Z1089 18),(R u112 Z2051 112),Z3467,(R u18 Z1089 18)⟩⟩,⟨⟨Z333,Z1341,(R u112 Z2357 112),Z3866⟩,⟨Z628,Z1539,Z2753,Z4034⟩,⟨(R u112 Z818 112),(R u98 Z1837 98),(R u108 Z3117 108),(R u112 Z818 112)⟩,⟨(R u23 Z1142 23),Z2094,Z3547,(R u23 Z1142 23)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1208,(R u98 Z2160 98),Z3617⟩,⟨(R u1 Z421 1),Z1404,(R u63 Z2401 63),Z3908⟩,⟨Z669,Z1623,Z2898,Z4068⟩,⟨(R Z941 u17 17),(R u98 Z1942 98),(R u63 (R (R (R Z3247 u31 31) u59 59) u61 61) 63),(R Z941 u17 17)⟩⟩,⟨⟨(R u1 Z212 1),Z1254,(R u112 (R u108 Z2256 108) 112),Z3724⟩,⟨Z513,Z1455,(R Z2619 u59 59),(R (R Z3935 u53 53) u117 117)⟩,⟨(R Z745 u31 31),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2947,(R (R Z4119 u53 53) u117 117)⟩,⟨(R u82 Z1010 82),(R (R Z2010 u111 111) u119 119),Z3335,(R u82 Z1010 82)⟩⟩,⟨⟨Z302,(R u18 Z1297 18),Z2309,Z3826⟩,⟨Z556,Z1506,(R Z2671 u50 50),Z3960⟩,⟨Z783,Z1792,Z3004,(R (R Z4161 u53 53) u117 117)⟩,⟨(R u82 Z1114 82),(R u112 Z2055 112),Z3495,(R u82 Z1114 82)⟩⟩,⟨⟨(R Z347 u87 87),(R (R Z1366 u31 31) u59 59),Z2362,Z3876⟩,⟨Z633,Z1545,Z2793,Z4040⟩,⟨(R u112 Z823 112),Z1852,Z3194,(R u112 Z823 112)⟩,⟨(R (R u23 Z1153 23) u31 31),Z2103,Z3572,(R (R u23 Z1153 23) u31 31)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u23 Z1186 23),(R Z2114 u97 97),Z3589⟩,⟨Z387,(R u95 Z1379 95),(R u112 Z2368 112),Z3883⟩,⟨Z651,(R u127 (R u95 Z1583 95) 127),(R u63 Z2811 63),Z4049⟩,⟨(R u82 Z907 82),Z1882,Z3221,(R u82 Z907 82)⟩⟩,⟨⟨Z139,Z1227,(R (R Z2195 u44 44) u59 59),Z3641⟩,⟨(R u65 Z441 65),Z1413,(R u112 (R u108 Z2479 108) 112),Z3916⟩,⟨Z699,(R u95 Z1634 95),(R (R Z2910 u119 119) u128 128),Z4077⟩,⟨(R u18 Z972 18),Z1955,(R u63 Z3271 63),(R u18 Z972 18)⟩⟩,⟨⟨(R u65 Z231 65),Z1271,(R u112 (R u108 Z2262 108) 112),Z3756⟩,⟨Z524,(R (R Z1473 u31 31) u61 61),(R (R Z2641 u119 119) u123 123),Z3940⟩,⟨Z751,Z1766,Z2965,Z4129⟩,⟨(R u23 Z1037 23),Z2041,Z3432,(R u23 Z1037 23)⟩⟩,⟨⟨(R u23 Z314 23),(R u82 Z1319 82),(R (R Z2325 u111 111) u125 125),Z3837⟩,⟨(R u108 Z606 108),Z1516,Z2681,Z3971⟩,⟨Z794,(R u34 Z1802 34),Z3071,Z4166⟩,⟨(R u23 Z1130 23),Z2065,Z3524,(R u23 Z1130 23)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u23 Z1191 23),(R u108 (R u98 Z2145 98) 108),Z3595⟩,⟨Z403,Z1395,Z2374,Z3895⟩,⟨Z659,(R u127 (R u95 Z1595 95) 127),(R u63 (R u23 Z2824 23) 63),Z4055⟩,⟨(R u23 Z922 23),(R (R Z1903 u97 97) u117 117),(R (R Z3225 u125 125) u128 128),(R u23 Z922 23)⟩⟩,⟨⟨(R Z191 u66 66),Z1235,(R u108 Z2205 108),Z3686⟩,⟨(R u65 Z450 65),Z1438,(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),Z3923⟩,⟨Z722,(R u95 Z1640 95),Z2922,Z4108⟩,⟨(R u82 Z997 82),Z1983,Z3321,(R u82 Z997 82)⟩⟩,⟨⟨Z262,(R Z1282 u81 81),(R u108 Z2273 108),Z3774⟩,⟨Z530,(R u95 Z1485 95),(R (R Z2645 u119 119) u123 123),Z3949⟩,⟨(R u95 Z764 95),Z1778,(R Z2991 u50 50),Z4154⟩,⟨(R u18 Z1081 18),(R u112 Z2045 112),Z3463,(R u18 Z1081 18)⟩⟩,⟨⟨(R u23 Z320 23),(R u82 Z1332 82),Z2335,Z3860⟩,⟨Z619,Z1533,Z2692,Z3978⟩,⟨(R u112 Z812 112),(R u98 Z1828 98),(R (R Z3096 u44 44) u59 59),(R u112 Z812 112)⟩,⟨(R u23 Z1136 23),(R Z2088 u33 33),Z3540,(R u23 Z1136 23)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1199,(R u108 (R u98 Z2154 98) 108),Z3614⟩,⟨(R u1 Z411 1),Z1401,(R u63 Z2396 63),Z3902⟩,⟨Z665,Z1617,Z2881,Z4063⟩,⟨(R u23 Z935 23),(R u98 Z1936 98),(R u63 Z3234 63),(R u23 Z935 23)⟩⟩,⟨⟨(R u1 Z206 1),Z1247,(R u108 Z2253 108),Z3719⟩,⟨(R Z509 u66 66),Z1446,Z2610,Z3929⟩,⟨Z726,(R u98 Z1735 98),(R (R Z2935 u59 59) u61 61),Z4112⟩,⟨(R u82 Z1007 82),(R Z2006 u111 111),Z3327,(R u82 Z1007 82)⟩⟩,⟨⟨(R Z296 u66 66),Z1288,(R Z2300 u61 61),Z3800⟩,⟨Z548,Z1502,Z2656,(R (R Z3956 u53 53) u117 117)⟩,⟨Z779,Z1789,Z2997,(R (R Z4158 u53 53) u117 117)⟩,⟨(R u18 Z1094 18),(R u112 Z2052 112),Z3488,(R u18 Z1094 18)⟩⟩,⟨⟨Z335,Z1349,(R u112 Z2358 112),Z3873⟩,⟨Z630,Z1540,Z2767,Z4035⟩,⟨(R u112 Z819 112),(R u108 (R u98 Z1839 98) 108),(R (R Z3119 u123 123) u128 128),(R u112 Z819 112)⟩,⟨(R u23 Z1145 23),Z2096,Z3553,(R u23 Z1145 23)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1223,Z2170,Z3618⟩,⟨(R u1 Z423 1),Z1406,(R u63 Z2402 63),Z3912⟩,⟨Z670,(R Z1628 u31 31),Z2904,Z4069⟩,⟨Z952,(R u98 Z1943 98),(R u63 Z3265 63),Z952⟩⟩,⟨⟨(R u1 Z213 1),(R Z1259 u17 17),(R u108 Z2257 108),Z3735⟩,⟨Z517,Z1464,(R Z2620 u59 59),Z3936⟩,⟨(R Z747 u31 31),Z1746,(R (R Z2959 u123 123) u125 125),Z4121⟩,⟨(R u82 Z1011 82),Z2011,Z3337,(R u82 Z1011 82)⟩⟩,⟨⟨(R u23 Z306 23),(R u18 Z1299 18),Z2311,Z3829⟩,⟨Z558,Z1509,(R Z2673 u50 50),Z3964⟩,⟨Z785,(R Z1793 u97 97),Z3010,Z4162⟩,⟨(R u82 Z1115 82),Z2056,Z3496,(R u82 Z1115 82)⟩⟩,⟨⟨(R Z349 u87 87),(R (R Z1367 u31 31) u59 59),Z2363,Z3879⟩,⟨Z634,Z1546,Z2794,Z4044⟩,⟨Z824,Z1854,Z3195,Z824⟩,⟨(R (R u23 Z1154 23) u31 31),Z2106,Z3574,(R (R u23 Z1154 23) u31 31)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u23 Z1187 23),(R Z2115 u97 97),Z3591⟩,⟨Z393,(R u95 Z1384 95),(R u112 Z2369 112),Z3884⟩,⟨Z653,(R u127 (R u95 Z1586 95) 127),(R u63 Z2814 63),Z4050⟩,⟨(R u82 Z910 82),Z1887,Z3222,(R u82 Z910 82)⟩⟩,⟨⟨Z172,Z1228,(R Z2196 u59 59),Z3651⟩,⟨(R u65 Z446 65),Z1424,(R (R u112 (R Z2485 u111 111) 112) u128 128),Z3917⟩,⟨Z719,(R u95 Z1635 95),(R Z2911 u128 128),Z4078⟩,⟨(R u18 Z981 18),Z1958,(R u63 Z3273 63),(R u18 Z981 18)⟩⟩,⟨⟨(R u65 Z233 65),Z1273,(R u112 (R u108 Z2266 108) 112),Z3763⟩,⟨Z525,(R u95 Z1474 95),(R (R Z2642 u119 119) u123 123),Z3944⟩,⟨Z752,(R Z1768 u33 33),Z2966,Z4131⟩,⟨(R (R Z1048 u17 17) u53 53),(R u112 Z2042 112),Z3458,(R (R Z1048 u17 17) u53 53)⟩⟩,⟨⟨(R u23 Z316 23),(R u82 Z1323 82),(R (R Z2326 u111 111) u125 125),Z3849⟩,⟨(R u108 Z609 108),Z1526,Z2682,Z3975⟩,⟨Z805,(R u34 Z1811 34),(R (R Z3092 u44 44) u59 59),Z4167⟩,⟨(R u23 Z1132 23),Z2076,Z3536,(R u23 Z1132 23)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u23 Z1192 23),(R u98 Z2148 98),Z3596⟩,⟨Z404,Z1397,Z2375,Z3896⟩,⟨Z660,(R u127 (R u95 Z1598 95) 127),(R u63 (R u23 Z2826 23) 63),Z4059⟩,⟨(R u23 Z924 23),(R u34 Z1911 34),(R (R Z3226 u125 125) u128 128),(R u23 Z924 23)⟩⟩,⟨⟨(R Z193 u66 66),Z1236,(R (R Z2222 u111 111) u123 123),Z3703⟩,⟨(R u65 Z452 65),Z1439,(R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117),Z3924⟩,⟨Z723,Z1646,Z2932,(R (R Z4109 u53 53) u117 117)⟩,⟨(R u82 Z998 82),Z1984,Z3323,(R u82 Z998 82)⟩⟩,⟨⟨Z287,(R Z1283 u81 81),Z2281,Z3787⟩,⟨Z531,(R Z1498 u125 125),(R (R Z2646 u119 119) u123 123),Z3950⟩,⟨(R Z772 u111 111),Z1779,Z2992,Z4155⟩,⟨(R u18 Z1083 18),(R u112 Z2046 112),Z3464,(R u18 Z1083 18)⟩⟩,⟨⟨Z330,(R u82 Z1334 82),Z2339,Z3861⟩,⟨Z621,Z1535,(R Z2697 u114 114),Z3979⟩,⟨(R u112 Z813 112),(R u98 Z1829 98),(R u108 Z3111 108),(R u112 Z813 112)⟩,⟨(R u23 Z1139 23),Z2091,Z3542,(R u23 Z1139 23)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1200,(R u108 (R u98 Z2157 98) 108),Z3615⟩,⟨(R u1 Z417 1),Z1402,(R u63 Z2398 63),Z3903⟩,⟨Z667,Z1618,Z2883,Z4064⟩,⟨(R u23 Z936 23),(R u98 Z1937 98),(R u63 Z3235 63),(R u23 Z936 23)⟩⟩,⟨⟨(R u1 Z207 1),Z1248,(R u112 (R u108 Z2254 108) 112),Z3721⟩,⟨(R Z511 u66 66),Z1447,(R Z2615 u59 59),Z3930⟩,⟨Z729,(R u98 Z1736 98),(R (R Z2938 u59 59) u61 61),Z4113⟩,⟨(R u82 Z1008 82),(R (R Z2008 u111 111) u119 119),Z3328,(R u82 Z1008 82)⟩⟩,⟨⟨(R Z298 u66 66),(R u18 Z1290 18),(R Z2302 u61 61),Z3813⟩,⟨Z551,Z1503,Z2664,Z3957⟩,⟨Z780,Z1790,Z2998,(R (R Z4159 u53 53) u117 117)⟩,⟨(R u82 Z1109 82),Z2053,Z3491,(R u82 Z1109 82)⟩⟩,⟨⟨Z341,(R (R Z1363 u31 31) u59 59),(R u112 Z2359 112),Z3874⟩,⟨Z631,Z1541,Z2768,Z4038⟩,⟨(R u112 Z821 112),(R u108 (R u98 Z1840 98) 108),Z3177,(R u112 Z821 112)⟩,⟨(R u23 Z1148 23),Z2097,Z3559,(R u23 Z1148 23)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1224,Z2185,Z3619⟩,⟨Z429,Z1407,(R u112 (R u108 Z2472 108) 112),(R (R Z3913 u53 53) u117 117)⟩,⟨Z671,(R Z1629 u31 31),(R (R Z2906 u119 119) u128 128),Z4073⟩,⟨Z963,(R u98 Z1944 98),(R u63 Z3266 63),Z963⟩⟩,⟨⟨(R u65 Z221 65),(R Z1260 u17 17),(R u108 Z2258 108),Z3737⟩,⟨Z518,(R (R Z1469 u31 31) u61 61),Z2623,Z3937⟩,⟨(R Z748 u31 31),Z1754,(R (R Z2960 u123 123) u125 125),Z4122⟩,⟨(R u82 Z1012 82),Z2021,Z3339,(R u82 Z1012 82)⟩⟩,⟨⟨(R u23 Z308 23),(R u18 Z1303 18),Z2320,Z3830⟩,⟨Z560,Z1510,Z2678,Z3965⟩,⟨Z788,(R Z1794 u97 97),(R Z3013 u114 114),Z4163⟩,⟨(R u82 Z1119 82),(R u112 Z2057 112),Z3498,(R u82 Z1119 82)⟩⟩,⟨⟨(R Z350 u87 87),(R u95 Z1368 95),Z2364,Z3880⟩,⟨Z637,Z1547,Z2795,(R (R Z4045 u53 53) u117 117)⟩,⟨(R u18 Z890 18),Z1867,(R Z3199 u61 61),(R u18 Z890 18)⟩,⟨(R (R u23 Z1155 23) u31 31),Z2109,Z3575,(R (R u23 Z1155 23) u31 31)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
