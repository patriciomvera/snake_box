import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s1871527 : Store4 := (node (node (node (node (node (lf 90119) (lf 9150449853405299277976) (lf 138554908754100) (lf 123158187999296)) (node (lf 1269787) (lf 7181393995) (lf 17249018097) (lf 1269787)) (node (lf 8264866511433774596240) (lf 68725987057741) (lf 3440993) (lf 8264866511433774596240)) (node (lf 132504104607917) (lf 16779165931) (lf 123155503644696) (lf 132504104607917))) (node (node (lf 1140973579) (lf 106115557187765) (lf 1693419988130136120) (lf 128657222615126)) (node (lf 103914386186389) (lf 50033483997203) (lf 3547567) (lf 103914386186389)) (node (lf 3825606697) (lf 1585320401054597152) (lf 3408241) (lf 3825606697)) (node (lf 7852171315) (lf 16175194343) (lf 131951865233436) (lf 7852171315))) (node (node (lf 1812127763) (lf 532535) (lf 16846315739) (lf 136354475212896)) (node (lf 999887088878043286) (lf 1108007568621101206) (lf 3309867) (lf 999887088878043286)) (node (lf 11879686285) (lf 1612345848116068390) (lf 3219847) (lf 11879686285)) (node (lf 135802102669479) (lf 9445818464107210014928) (lf 119858445107246) (lf 135802102669479))) (node (node (lf 118208171548823) (lf 106115557105825) (lf 9445872510601273245884) (lf 138555109113976)) (node (lf 88521357631641) (lf 136354476007576) (lf 3490127) (lf 88521357631641)) (node (lf 62125695688721) (lf 13282196222757367775272) (lf 123154966773776) (lf 62125695688721)) (node (lf 106115288719541) (lf 137455330025650) (lf 131953610063926) (lf 106115288719541)))) (node (node (node (lf 13745036271623) (lf 138001394393243) (lf 16712130775) (lf 1753174)) (node (lf 50031738724379) (lf 183623811153934) (lf 17248952513) (lf 50031738724379)) (node (lf 1482925) (lf 123160135155868) (lf 3539297) (lf 1482925)) (node (lf 8855234388183685070992) (lf 68726792478765) (lf 136349643374616) (lf 8855234388183685070992))) (node (node (lf 3154255887) (lf 139100906021045) (lf 136905641238713) (lf 138552827412566)) (node (lf 1302559) (lf 63228026183699) (lf 3522833) (lf 1302559)) (node (lf 12416524455) (lf 123709890961617) (lf 3506545) (lf 12416524455)) (node (lf 12148170901) (lf 16040911023) (lf 100066161770526) (lf 12148170901))) (node (node (lf 46731190542357) (lf 483375) (lf 16846119099) (lf 133056342933606)) (node (lf 1318945) (lf 53332287348821) (lf 3309875) (lf 1318945)) (node (lf 1433647) (lf 1108016365787996326) (lf 3441021) (lf 1433647)) (node (lf 828762948696850582) (lf 9445818463007429755056) (lf 131953073193006) (lf 828762948696850582))) (node (node (lf 117659959230615) (lf 869298094524989600) (lf 2105567) (lf 117659959230615)) (node (lf 88521357598865) (lf 1558296054712582170) (lf 3424599) (lf 88521357598865)) (node (lf 62126769446929) (lf 136904835915945) (lf 133050571571216) (lf 62126769446929)) (node (lf 106115288719513) (lf 66528306159701) (lf 1523770) (lf 106115288719513)))) (node (node (node (lf 1812062219) (lf 1126003273486450842) (lf 16577880247) (lf 1917034)) (node (lf 120409073901723) (lf 6510223437) (lf 3195139) (lf 120409073901723)) (node (lf 127005338443943) (lf 14967070935) (lf 3408231) (lf 127005338443943)) (node (lf 102816619602099) (lf 139104396091627) (lf 102265050841116) (lf 102816619602099))) (node (node (lf 10604380303) (lf 139101174472885) (lf 9445854497302812360888) (lf 131956025983066)) (node (lf 122606352326811) (lf 47834326425623) (lf 3522845) (lf 122606352326811)) (node (lf 15637815465) (lf 9445746397716005126304) (lf 3506547) (lf 15637815465)) (node (lf 12685058197) (lf 1657386792527921232) (lf 123155906297886) (lf 12685058197))) (node (node (lf 30238247673875) (lf 385055) (lf 1711436585662906428) (lf 133056611369066)) (node (lf 18143888220177) (lf 66526426882073) (lf 3547567) (lf 18143888220177)) (node (lf 131403519221903) (lf 135255904018598) (lf 85771570872336) (lf 131403519221903)) (node (lf 1107986125593821334) (lf 1666395641519816754) (lf 102266795671606) (lf 1107986125593821334))) (node (node (lf 84628054252200188107210772) (lf 1153027619828400288) (lf 2023663) (lf 84628054252200188107210772)) (node (lf 123705863954577) (lf 122060556427418) (lf 3391835) (lf 123705863954577)) (node (lf 132503030849709) (lf 136355549880488) (lf 86871619387416) (lf 132503030849709)) (node (lf 136901614297241) (lf 68727597867061) (lf 126456320278586) (lf 136901614297241)))) (node (node (node (lf 24740957921293) (lf 68723570860061) (lf 9150697582724241866934) (lf 2064508)) (node (lf 33537051025429) (lf 62128917192721) (lf 3326211) (lf 33537051025429)) (node (lf 126455515512999) (lf 1585320401323098192) (lf 3359083) (lf 126455515512999)) (node (lf 133053122248883) (lf 131957302050988) (lf 119857237147676) (lf 133053122248883))) (node (node (lf 88520417992845) (lf 9298023808194401697948) (lf 16980599019) (lf 126458870415456)) (node (lf 87421577519247) (lf 1540278906820018198) (lf 3195173) (lf 87421577519247)) (node (lf 4094009387) (lf 194621209395299) (lf 3408249) (lf 4094009387)) (node (lf 101717107957927) (lf 132507192107185) (lf 102266258800686) (lf 101717107957927))) (node (node (lf 47830433718279) (lf 11806208974138999439392) (lf 139104664395965) (lf 136355548954736)) (node (lf 53330676293661) (lf 136904298930391) (lf 3359055) (lf 53330676293661)) (node (lf 130853696299150) (lf 62129454243881) (lf 105562780467216) (lf 130853696299150)) (node (lf 31339772715033) (lf 138005152948403) (lf 119858981978166) (lf 31339772715033))) (node (node (lf 6789122479188201341064) (lf 5839052807) (lf 17249050873) (lf 6789122479188201341064)) (node (lf 123708011454621) (lf 68725987057755) (lf 3539291) (lf 123708011454621)) (node (lf 106114751783057) (lf 1630361895557480490) (lf 105563317338136) (lf 106114751783057)) (node (lf 136902151184553) (lf 136905641320629) (lf 136351925076026) (lf 136902151184553))))) (node (node (node (node (lf 141838208024582) (lf 1531963) (lf 138555110105268) (lf 126456722931776)) (node (lf 50029859676187) (lf 6107521035) (lf 17249018081) (lf 50029859676187)) (node (lf 160532187676712) (lf 68725987057693) (lf 3473761) (lf 160532187676712)) (node (lf 106114751733905) (lf 1941613) (lf 128653061865496) (lf 106114751733905))) (node (node (lf 1140973575) (lf 106115557187757) (lf 1693419987324829752) (lf 131955757547606)) (node (lf 121508719730843) (lf 63227623530515) (lf 3383707) (lf 121508719730843)) (node (lf 7046832169) (lf 12986944727638820388896) (lf 3441009) (lf 7046832169)) (node (lf 7852204085) (lf 16175194287) (lf 136349911810076) (lf 7852204085))) (node (node (lf 5570256915) (lf 532527) (lf 16846315707) (lf 138553498501216)) (node (lf 999887088878043278) (lf 1108007568621101206) (lf 3211569) (lf 999887088878043278)) (node (lf 15906250925) (lf 1612345298024710182) (lf 3375485) (lf 15906250925)) (node (lf 100617327796375) (lf 9445818464107210014896) (lf 123156980039726) (lf 100617327796375))) (node (node (lf 118209782161559) (lf 106115288670369) (lf 2105595) (lf 118209782161559)) (node (lf 88521357631633) (lf 1794139) (lf 3424597) (lf 88521357631633)) (node (lf 62125695672337) (lf 13282196226605859799080) (lf 126453501706256) (lf 62125695672337)) (node (lf 101717107974297) (lf 137455464243378) (lf 136351656640566) (lf 101717107974297)))) (node (node (node (lf 22541666230281) (lf 138001260109979) (lf 16712130743) (lf 1785946)) (node (lf 85231410240267290920763402) (lf 183623811121166) (lf 17248821441) (lf 85231410240267290920763402)) (node (lf 12081004712) (lf 138553297944732) (lf 3162467) (lf 12081004712)) (node (lf 8855301943827363070096) (lf 68727060930637) (lf 138548666662936) (lf 8855301943827363070096))) (node (node (lf 81604190059559036492267526) (lf 139100906021037) (lf 136905641107641) (lf 123159932829786)) (node (lf 10551681742394114621454) (lf 7852433491) (lf 3473689) (lf 10551681742394114621454)) (node (lf 15637749927) (lf 123709890961569) (lf 3359091) (lf 15637749927)) (node (lf 16443154611) (lf 1080995317913796782) (lf 102265185058846) (lf 16443154611))) (node (node (lf 12080840853) (lf 483359) (lf 2072701) (lf 136354877866086)) (node (lf 53328528793629) (lf 53332287348809) (lf 3277119) (lf 53328528793629)) (node (lf 26941189349391) (lf 130857454854310) (lf 3473789) (lf 26941189349391)) (node (lf 1107986675685277862) (lf 1990771) (lf 133052584837166) (lf 1107986675685277862))) (node (node (lf 1253401) (lf 1153027620096901296) (lf 2056439) (lf 1253401)) (node (lf 106113677910169) (lf 1558295504352788506) (lf 3473751) (lf 106113677910169)) (node (lf 91880723694654925561987088) (lf 136905372803241) (lf 136349106503696) (lf 91880723694654925561987088)) (node (lf 136902151184567) (lf 66528306159669) (lf 117660227125306) (lf 136902151184567)))) (node (node (node (lf 2885804043) (lf 137451571470490) (lf 16577781975) (lf 1966192)) (node (lf 119857371906203) (lf 7584096337) (lf 3227907) (lf 119857371906203)) (node (lf 127005875314855) (lf 14967070879) (lf 3457383) (lf 127005875314855)) (node (lf 133602945179827) (lf 139104127639725) (lf 105563585773596) (lf 133602945179827))) (node (node (lf 11678122127) (lf 106115557073053) (lf 9445854497302812229816) (lf 133055537627226)) (node (lf 88521357582479) (lf 1540279456911474758) (lf 3359007) (lf 88521357582479)) (node (lf 15637881001) (lf 9445746397715736690848) (lf 3342709) (lf 15637881001)) (node (lf 16443220149) (lf 1657386792527921200) (lf 136350046027806) (lf 16443220149))) (node (node (lf 47830433718291) (lf 11732417493144888000542) (lf 1711436585126035516) (lf 136355146301546)) (node (lf 35736342732825) (lf 53332287332377) (lf 3178821) (lf 35736342732825)) (node (lf 131403384938639) (lf 1908841) (lf 95667175669776) (lf 131403384938639)) (node (lf 1515577) (lf 1666395641519685682) (lf 105565330604086) (lf 1515577))) (node (node (lf 84628054252200188107210760) (lf 178126521466952) (lf 2023647) (lf 84628054252200188107210760)) (node (lf 123708011454623) (lf 1126021967399051418) (lf 3440987) (lf 123708011454623)) (node (lf 106114751783081) (lf 1925227) (lf 95667712540696) (lf 106114751783081)) (node (lf 106115288703129) (lf 68727329169461) (lf 128655343566906) (lf 106115288703129)))) (node (node (node (lf 42333143965709) (lf 68723839311901) (lf 2039929) (lf 119861129461846)) (node (lf 85837127663781805736280084) (lf 15034097808) (lf 3350935) (lf 85837127663781805736280084)) (node (lf 126456052383911) (lf 12986944727638820388896) (lf 3457387) (lf 126456052383911)) (node (lf 133053390684339) (lf 138554371817644) (lf 123155772080156) (lf 133053390684339))) (node (node (lf 97316511015053) (lf 9298023808194401632412) (lf 16980599003) (lf 128657893703776)) (node (lf 122606218076303) (lf 122610110881943) (lf 3309861) (lf 122606218076303)) (node (lf 7315234859) (lf 57731273482311) (lf 3424633) (lf 7315234859)) (node (lf 101717107957911) (lf 132507191877809) (lf 105564793733166) (lf 101717107957911))) (node (node (lf 47832447000599) (lf 106115557171377) (lf 9445872513900345131196) (lf 138554572243056)) (node (lf 53328528744465) (lf 136904298930329) (lf 3408207) (lf 53328528744465)) (node (lf 1071953480082833550) (lf 66528037642313) (lf 1179664) (lf 1071953480082833550)) (node (lf 66524279136281) (lf 137455464251635) (lf 123157516910646) (lf 66524279136281))) (node (node (lf 7969714099905612644488) (lf 7047028807) (lf 17249050865) (lf 7969714099905612644488)) (node (lf 106113677861009) (lf 53332555816989) (lf 3318163) (lf 106113677861009)) (node (lf 132504104607919) (lf 137454927315179) (lf 1245208) (lf 132504104607919)) (node (lf 136902151184537) (lf 139104664576181) (lf 138550948364346) (lf 136902151184537))))) (node (node (node (node (lf 1543626759) (lf 103916399648923) (lf 16712130803) (lf 133053792796736)) (node (lf 50029725442067) (lf 100344827939109294114947084) (lf 17249018049) (lf 50029725442067)) (node (lf 1417385) (lf 139103322218715) (lf 3490145) (lf 1417385)) (node (lf 132504104607913) (lf 68727060930667) (lf 131951596797976) (lf 132504104607913))) (node (node (lf 25840603766799) (lf 106115557187741) (lf 136905775554745) (lf 133055269191766)) (node (lf 121506840682637) (lf 63228026216531) (lf 3211535) (lf 121506840682637)) (node (lf 7046897705) (lf 123710025212113) (lf 3457393) (lf 7046897705)) (node (lf 12416622771) (lf 16040943847) (lf 138548935098396) (lf 12416622771))) (node (node (lf 15944596496403) (lf 532511) (lf 16846250203) (lf 128658296356966)) (node (lf 999887088878010510) (lf 135254830145686) (lf 3162419) (lf 999887088878010510)) (node (lf 15906349229) (lf 131407277777063) (lf 3391869) (lf 15906349229)) (node (lf 135801968418967) (lf 9445818464107209818288) (lf 126455514972206) (lf 135801968418967))) (node (node (lf 118209782210711) (lf 141300197695665) (lf 2105591) (lf 118209782210711)) (node (lf 106113677910173) (lf 1558296054712647754) (lf 3359063) (lf 106113677910173)) (node (lf 35737416572945) (lf 136905372803303) (lf 128652524994576) (lf 35737416572945)) (node (lf 136901614297269) (lf 2007157) (lf 138550679928886) (lf 136901614297269)))) (node (node (node (lf 40133852274697) (lf 103366643826842) (lf 16577880295) (lf 1835104)) (node (lf 102815008792731) (lf 183623408467982) (lf 3162371) (lf 102815008792731)) (node (lf 1368103) (lf 138553499295900) (lf 3342691) (lf 1368103)) (node (lf 1466419) (lf 68727060930605) (lf 95667980976156) (lf 1466419))) (node (node (lf 96217938927759) (lf 139100906021021) (lf 136904835801273) (lf 126458467762266)) (node (lf 88521357615255) (lf 102762974726248130400632852) (lf 3522841) (lf 88521357615255)) (node (lf 12416589993) (lf 123709890896033) (lf 3391859) (lf 12416589993)) (node (lf 12685090997) (lf 1974385) (lf 105563719991326) (lf 12685090997))) (node (node (lf 12080873621) (lf 450607) (lf 1711436585663037532) (lf 138553901154406)) (node (lf 53328528793617) (lf 66526963769431) (lf 3350935) (lf 53328528793617)) (node (lf 97318524477583) (lf 135255501365414) (lf 3383707) (lf 97318524477583)) (node (lf 1107986675685277846) (lf 64329148555347) (lf 136351119769646) (lf 1107986675685277846))) (node (node (lf 84626873552489231146975240) (lf 1153027620096901280) (lf 2056431) (lf 84626873552489231146975240)) (node (lf 123705863954585) (lf 138003542139035) (lf 3490135) (lf 123705863954585)) (node (lf 106114751783085) (lf 131957033582760) (lf 138548129792016) (lf 106114751783085)) (node (lf 101717107875993) (lf 68727329415253) (lf 119859250413626) (lf 101717107875993)))) (node (node (node (lf 5033385995) (lf 137451504287898) (lf 16577781943) (lf 1982578)) (node (lf 119859250954395) (lf 6510223377) (lf 3260675) (lf 119859250954395)) (node (lf 127005875364007) (lf 14967038111) (lf 3506535) (lf 127005875364007)) (node (lf 133603213615283) (lf 139104396091565) (lf 1277980) (lf 133603213615283))) (node (node (lf 1187857) (lf 139101174472877) (lf 9445854497302006923448) (lf 136354072559706)) (node (lf 122606352326807) (lf 1540279456911474710) (lf 3440927) (lf 122606352326807)) (node (lf 10994520702001000833034) (lf 63229100089443) (lf 3252619) (lf 10994520702001000833034)) (node (lf 1499191) (lf 1657386792527724592) (lf 138549069316126) (lf 1499191))) (node (node (lf 47830836387863) (lf 1581121) (lf 139105067245789) (lf 138554169589866)) (node (lf 53328528777241) (lf 53332287234073) (lf 3342661) (lf 53328528777241)) (node (lf 96768768655502) (lf 66528037642343) (lf 100065222246416) (lf 96768768655502)) (node (lf 31339772813337) (lf 1666395090623021106) (lf 1490998) (lf 31339772813337))) (node (node (lf 84628054252200188107194376) (lf 5839069255) (lf 1958111) (lf 84628054252200188107194376)) (node (lf 106113677893785) (lf 137453853434010) (lf 3473755) (lf 106113677893785)) (node (lf 97318524493969) (lf 1630362445917470794) (lf 100065759117336) (lf 97318524493969)) (node (lf 136902151184565) (lf 13724918087124272185396) (lf 131953878499386) (lf 136902151184565)))) (node (node (node (lf 10470162573) (lf 68723570810909) (lf 66528306077753) (lf 123159664394326)) (node (lf 85837127663781805736230924) (lf 16107839632) (lf 3449251) (lf 85837127663781805736230924)) (node (lf 1384489) (lf 1585320401323098144) (lf 3285391) (lf 1384489)) (node (lf 1482805) (lf 138554573168812) (lf 126454307012636) (lf 1482805))) (node (node (lf 114909770817679) (lf 9298010295745849426076) (lf 16980598971) (lf 131956428636256)) (node (lf 122606218043535) (lf 135254830153943) (lf 3326245) (lf 122606218043535)) (node (lf 7315267629) (lf 1612345848116297798) (lf 3449251) (lf 7315267629)) (node (lf 135802102669491) (lf 132507057856689) (lf 1425454) (lf 135802102669491))) (node (node (lf 47832447049751) (lf 106115557171361) (lf 9445872513900345000124) (lf 136355683172466)) (node (lf 53330676293657) (lf 123159866687640) (lf 3440975) (lf 53330676293657)) (node (lf 130853629116558) (lf 66528037642281) (lf 117657408552976) (lf 130853629116558)) (node (lf 66524816023577) (lf 1126035163149394098) (lf 126456051843126) (lf 66524816023577))) (node (node (lf 7969822190145161576596) (lf 7047028745) (lf 17249050849) (lf 7969822190145161576596)) (node (lf 123708011454617) (lf 68725718605853) (lf 3375457) (lf 123708011454617)) (node (lf 132503030849681) (lf 137454927315179) (lf 117657945423896) (lf 132503030849681)) (node (lf 9150449853405433594008) (lf 139104933028021) (lf 1572928) (lf 9150449853405433594008))))) (node (node (node (node (lf 4764852231) (lf 138001394393267) (lf 16712130791) (lf 136352327729216)) (node (lf 50029725442059) (lf 183623811153990) (lf 17248952545) (lf 50029725442059)) (node (lf 1482921) (lf 139103322218653) (lf 3514795) (lf 1482921)) (node (lf 132504104607889) (lf 68726792478797) (lf 133051108442136) (lf 132504104607889))) (node (node (lf 2080514063) (lf 139101174472891) (lf 136905775456441) (lf 136353804124246)) (node (lf 6936696433977169445004) (lf 50033618214931) (lf 3326223) (lf 6936696433977169445004)) (node (lf 11879653543) (lf 123710025212065) (lf 3482023) (lf 11879653543)) (node (lf 12685058227) (lf 16040943791) (lf 95668115193886) (lf 12685058227))) (node (node (lf 29139004497941) (lf 483383) (lf 16846250171) (lf 131956831289446)) (node (lf 999886538786652302) (lf 1777753) (lf 3277107) (lf 999886538786652302)) (node (lf 1062952877965025420) (lf 135255904026855) (lf 3416479) (lf 1062952877965025420)) (node (lf 135801968320663) (lf 9445818464106941382832) (lf 128654538260526) (lf 135801968320663))) (node (node (lf 117658348617879) (lf 141300197630113) (lf 2105583) (lf 117658348617879)) (node (lf 123705863954589) (lf 1558296054712647706) (lf 3408215) (lf 123705863954589)) (node (lf 62125695639569) (lf 132506789404841) (lf 131951059927056) (lf 62125695639569)) (node (lf 106115288719529) (lf 68727597867123) (lf 105565599039546) (lf 106115288719529)))) (node (node (node (lf 11275468937) (lf 137451571470514) (lf 16577880279) (lf 1884262)) (node (lf 120409073885339) (lf 1712209) (lf 3187075) (lf 120409073885339)) (node (lf 100617059377319) (lf 15101321375) (lf 3359079) (lf 100617059377319)) (node (lf 11289668611578937106450) (lf 68726792233005) (lf 100066027552796) (lf 11289668611578937106450))) (node (node (lf 95668115996815) (lf 106115557138589) (lf 9445854497302812360920) (lf 128657491050586)) (node (lf 88521357615247) (lf 1761367) (lf 3244315) (lf 88521357615247)) (node (lf 11879653513) (lf 9445746397716005191840) (lf 3424627) (lf 11879653513)) (node (lf 16443187381) (lf 62129722695729) (lf 1294366) (lf 16443187381))) (node (node (lf 1237015) (lf 450591) (lf 1711436585663037500) (lf 131957099724906)) (node (lf 53330676293663) (lf 53332287348761) (lf 3522881) (lf 53330676293663)) (node (lf 131403519221927) (lf 1108016365787996326) (lf 83572547584016) (lf 131403519221927)) (node (lf 1107986675685179542) (lf 1666395641519816786) (lf 138550143057966) (lf 1107986675685179542))) (node (node (lf 84628054144109948558278664) (lf 1153027620096835744) (lf 2056415) (lf 84628054144109948558278664)) (node (lf 106113677910161) (lf 137453853442267) (lf 3359067) (lf 106113677910161)) (node (lf 97318524526737) (lf 136355080093864) (lf 85772107743256) (lf 97318524526737)) (node (lf 136901614297257) (lf 68727597867093) (lf 123157785346106) (lf 136901614297257)))) (node (node (node (lf 15944059559947) (lf 1548349) (lf 16577650871) (lf 2031736)) (node (lf 1286173) (lf 7583965201) (lf 3293443) (lf 1286173)) (node (lf 100067236446375) (lf 1843297) (lf 3211625) (lf 100067236446375)) (node (lf 133603213631667) (lf 138554573168874) (lf 117658213859356) (lf 133603213631667))) (node (node (lf 82209907429036952849072136) (lf 139101174472861) (lf 16980599027) (lf 138553095848026)) (node (lf 122606352326799) (lf 1540279456911376406) (lf 3178789) (lf 122606352326799)) (node (lf 3288703019) (lf 194620672491619) (lf 3375481) (lf 3288703019)) (node (lf 3825655859) (lf 1657386792259289136) (lf 100067235512366) (lf 3825655859))) (node (node (lf 30238247673863) (lf 4362575929) (lf 139105067245757) (lf 133057014022256)) (node (lf 53328528777233) (lf 66526963769369) (lf 3457357) (lf 53328528777233)) (node (lf 130853696299174) (lf 62129454243913) (lf 102264245534736) (lf 130853696299174)) (node (lf 66524816023607) (lf 135806129692851) (lf 117659958689846) (lf 66524816023607))) (node (node (lf 119307817394327) (lf 6912925767) (lf 1153058960071049438) (lf 119307817394327)) (node (lf 106113677893777) (lf 1810525) (lf 3490139) (lf 106113677893777)) (node (lf 132503030849705) (lf 1630362445917274154) (lf 102264782405656) (lf 132503030849705)) (node (lf 106115288604825) (lf 139104933028083) (lf 133053390143546) (lf 106115288604825)))) (node (node (node (lf 1171471) (lf 68723570745373) (lf 1693419988130267224) (lf 126458199326806)) (node (lf 121506840682651) (lf 50033618231379) (lf 3482023) (lf 121506840682651)) (node (lf 3825541159) (lf 1585320401323032608) (lf 3375473) (lf 3825541159)) (node (lf 3825639475) (lf 16175194347) (lf 128653330300956) (lf 3825639475))) (node (node (lf 114909770817677) (lf 532539) (lf 16846315755) (lf 133055940280416)) (node (lf 720663361889681550) (lf 122060287959190) (lf 3162411) (lf 720663361889681550)) (node (lf 12685025453) (lf 1612345848116297766) (lf 3187075) (lf 12685025453)) (node (lf 101717107859607) (lf 132507057660081) (lf 117659421818926) (lf 101717107859607))) (node (node (lf 100615985504407) (lf 141300197728441) (lf 9445872513899808129212) (lf 138554706460786)) (node (lf 53330676293649) (lf 136354006220952) (lf 3457359) (lf 53330676293649)) (node (lf 1450033) (lf 62129453998121) (lf 119856431841296) (lf 1450033)) (node (lf 66524279021593) (lf 1126035163149394098) (lf 128655075131446) (lf 66524279021593))) (node (node (lf 7969822190145161576584) (lf 6107537483) (lf 17249050817) (lf 7969822190145161576584)) (node (lf 123708011454609) (lf 68725987057749) (lf 3408225) (lf 123708011454609)) (node (lf 106114751766673) (lf 16779149547) (lf 119856968712216) (lf 106114751766673)) (node (lf 9150418326558640242840) (lf 136355885498548) (lf 117660629778496) (lf 9150418326558640242840))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12ca287c54d0a1d 0xd5432044b38a9a 0xb5c2c246638c72 0x133a332c6590c7a) (w 0x14f429d44a18942 0x14ec29e8522899f 0x16da334c3b70ccf 0x1402335c2430482)) (q (w 0x19be29d866d8a7a 0x19ce21086718642 0x13f233ac355083d 0xa642b144b38966) (w 0x127c28946778c8e 0x147a33cc3430a27 0x19a433a467b8a9a 0x18c417d85a08cd3))) (q (q (w 0x19fe12485ba8cfb 0x1a0611f82410ba1 0x1a0e121823f0b71 0x31a262c53f0989) (w 0x6bc201468580ca 0x108c33383b28d0f 0x312344c38506aa 0xdea345c30f01e6)) (q (w 0x7cc085468d8722 0x15142a384fe8d1f 0x1a4e25185428d23 0x137a34ac5070a09) (w 0x61413844df8a4e 0x138628384e08d2f 0x12ce05584b3063d 0x13f434cc54d09dd)))) (q (q (q (w 0x17a4047860a8d37 0x1a7e34c85428d3b 0x9b4138813f0479 0x9cc24d84d48d43) (w 0x50c13746a3897a 0x1a3a352c23508be 0x14f4274468f83ee 0x139225ac4b50d4f)) (q (w 0x1aa629b84e58a9a 0x1e60f4805f00f1 0x13f2355c6a709b9 0x151c2a246ad89ca) (w 0x1abe095810a8a8b 0x176c30081d70c81 0x1ac60b9810a83af 0x5b408546b38442))) (q (q (w 0x173a35bc5cf0d6b 0x9ca35bc6b702e6 0x126c25e46b989a6 0x104423b449b8206) (w 0x1aee0b986b4897b 0x1aba35ec223041d 0x1afe219843507f2 0x1b06113847f04d9)) (q (w 0x16ea361c0910c15 0x9042ea45bb849a 0x9aa363c5fd0d8b 0x1a4419146c982f6) (w 0x11fc21d84768d97 0x1b3e2a684d88d9b 0x1b4e14586d189fa 0x139c278c54709e1))))) (q (q (q (q (w 0x13aa36bc2e70dab 0x60413746d98a26 0x102421a46db846a 0x53c0d381ca8dbb) (w 0x92c2dc46df8d76 0x9242d545b98b4e 0x1322dcc5b904a2 0x1e406081b10142)) (q (w 0x3f4136830f00be 0xd3a03cc1e90916 0x18b2050c1150752 0xd020d8c649054a) (w 0x105c162434186aa 0x6a60d4804c8dc3 0xf0a371c12b078d 0x5cc0ad46e586de))) (q (q (w 0x64410746e7821e 0x127c29246e98442 0x190c17e862a893f 0x4b413745258b36) (w 0x109423281fd03fe 0x153428c41fd835e 0x1bb633384228dd7 0x1bbe082810903fd)) (q (w 0x14ba378c08f0425 0x19ec28c452f8a7a 0x1bce12d820e8a33 0x14aa37ac39b0785) (w 0x4cc37a454d8a9a 0x14ae349852a8def 0xdda349c5370845 0x152228cc3b50a32)))) (q (q (q (w 0x127629d8451093a 0x14ee0d281ad0421 0x123229cc5450a71 0xc25b85498a7e) (w 0x151c29646f98206 0x1bf62a685368df7 0xd0c29685470a21 0x1234001451187aa)) (q (w 0x1514290448d891e 0x14b6238815c891f 0x41c0c2823d04d5 0xc0c2284547820a) (w 0x1c0602780c68dff 0x75c0ed80eb0b01 0xf120ebc641036a 0x11c423287038536))) (q (q (w 0xc8c33784228e0b 0x136633d84d88e0f 0x190233dc6ed076d 0x175a376c5db0816) (w 0x146a384c40b0812 0x4fc0ac470b8a4e 0x1c3e0f3826a8e1b 0x1c1a1dfc3bf0731)) (q (w 0x1172383c29906aa 0xe142294711844e 0x110622082f48e27 0x100238ac3850769) (w 0x6be2178435035e 0x10bc219813306d9 0x9c40d6826e8e2f 0x128c2a184528e33)))))) (q (q (q (q (q (w 0xc2a484d28947 0x3400484d384e6 0x1c40398049008a 0x11c4162400d81a2) (w 0x9b409681fe8a93 0xb6415e471b84de 0x1c7e0cb81d08e3b 0x72a390c1970429)) (q (w 0x88c10947238232 0x40a393c46d0e4b 0xc1417746a38d46 0x1cae14c83208e53) (w 0x1172396c5070a51 0x65c1f1472f860a 0xd42399c4430e63 0x77c0394735822a))) (q (q (w 0xa0c26941df8016 0x128c277473784fe 0x1b4418c44a385ca 0xdd2277c2930512) (w 0x1ab41904739870a 0x3d4136473b856e 0xa9c14f84d28e7b 0xa9e2038430853f)) (q (w 0xb9428d852709e9 0x6cc107451b86f2 0x19c4211473f8356 0x1d061aa867185ae) (w 0xc723a1c44308ed 0x3123a2c2e70d36 0x1cb4282474781d2 0xc8436882868a0b)))) (q (q (q (w 0x13a4336831c8e5b 0x19b614983b089d3 0x9c23a4c2d70639 0x49c08c474b8306) (w 0x1d3e11b826c8e9b 0x16da139c4d504e5 0x122c23b44d5849e 0x1d4e24284768ea3)) (q (w 0xc62276c50709d9 0xc7a3aac3b10a0a 0xd5419e47578d36 0x140435382b48eb3) (w 0xec4247844c8eb7 0x1d7e095836c8ebb 0x1d8638b83e508a1 0x1d8e15b86ad0631))) (q (q (w 0xaf4162806305c1 0xf8c0d584028ecb 0x19bc20f476787b6 0xa24368831e8ed3) (w 0xc823b6c0270ed7 0x141c27b46d38da6 0x135626a85a689ef 0x842283c21704d5)) (q (w 0xa1a3b7c08d044a 0x11f422f477184ee 0x1dd61b283c08ee7 0x2823bbc1eb0865) (w 0x104439940a1882a 0x1c7e208871e8e67 0x1d0a397c43b0e5d 0x11fc35247438822))))) (q (q (q (q (w 0x1afe20286be8d4b 0xa36fc4710dbd 0x12640014497892e 0x124624880028933) (w 0xa249c4930005 0x12dc0814003892a 0x12de25c8102892b 0x94a081c4bb0205)) (q (w 0x135c14242538996 0x14f427182ac850b 0xa162938284855b 0x12b2254c4d10951) (w 0x134425844ad89a2 0x12e629f850a8963 0x124225dc53f097d 0x150425b44918a82))) (q (q (w 0x124e29a8492896f 0x125a001c51d0005 0x1334253449789f6 0x12662668498894f) (w 0x1b7a25fc47d0e5d 0xa043b844cb84b6 0x134627884da899b 0x50c082836f078d)) (q (w 0x132624b84c889af 0x138e21086a90569 0xbaa27dc6ab0519 0xe8423b450b8daa) (w 0x100e20183de8a3b 0x149e1da848f089d 0xb9229ac22708bd 0x1a7c173453d89a2)))) (q (q (q (w 0xb9c36a82b48a7f 0x138e02d84e28a83 0x1a7e1c282810945 0xcf417284f70a29) (w 0xa1a354c28104ee 0x2aa355c3b109b2 0x76c27140ab896a 0x86c24e8420896b)) (q (w 0x11da24ec3e705fa 0x13aa271c3a1082a 0xcd415983750e16 0xdd6152828104ee) (w 0x1a8e1c6838b0d45 0x9c4136813f0311 0x604111826e8dbf 0x1dc61c283b08e5f))) (q (q (w 0x9c409f812f0311 0x1e603c81e904da 0xf42097c3850899 0xe941a34779866e) (w 0x1df6348831c8ef7 0xf9c097477f88a2 0x1e0623f8476825f 0x84a3c1c1ab07fd)) (q (w 0x1d6c18e4785844e 0x1e1e0ca83dc8eb7 0x14723c4c2770565 0x9dc15b451d881a) (w 0x1dee206877a8f17 0x1e3620881970395 0x1e3e0f5848504d5 0xc7c3c8c69108a5))))))) (q (q (q (q (q (q (w 0x66a3c9c3030432 0x1e560e881cf034a 0x11da3cbc2c70865 0x1e6e2038799874a) (w 0x1e76240839f08ed 0x11e41fe81e50861 0x1e7e0cc820e83cb 0x12ee24a84bb0269)) (q (w 0x10d23d0c1b30801 0x1e8e203836903de 0x1e961b681070801 0x1e9e2b9805b0b6d) (w 0x1e223d4c44708ed 0xe143aa4789854a 0xfe43c347558526 0x1eae1ca845a8f0f))) (q (q (w 0x1c8a3d6c22304d5 0x12e424a47af832e 0x4c41b643398672 0x12de25b84c28f63) (w 0xc7a261c39308b5 0xed23d9c29901ae 0xf9c22847b58a0a 0x19be337831c8f6f)) (q (w 0x7323dcc1eb04d9 0x131c0c747bb80be 0x1ef61b28346898f 0x1efe1d885050641) (w 0x1ef23e0c2cd0641 0x1da419047c3880e 0x1f1627685308ed3 0x45a3e3c00900dd)))) (q (q (q (w 0x14141db47c9824e 0x1f3614c872b0f97 0xaca3e7c2a50569 0x1b5415c47d1854a) (w 0x14f426647d385ca 0x57c13547d58502 0x1e4418e47d7842e 0x100421847918606)) (q (w 0x1caa3edc40b0fb3 0xe023dac2990f6a 0x1f7e23587dd88e2 0x1dfa3f0c19b0395) (w 0x35c3bf47e38606 0xd54334477f8606 0xa8c0db818e8cd3 0x131419b83cf07a2))) (q (q (w 0x1a8c24d84950a1a 0xe942068476836f 0x110c10742a3887e 0xd741ad81b6866f) (w 0x19d410f821d0432 0x4bc2268421083e 0x13f42a683e708a2 0x140426784ff0a8a)) (q (w 0x12e40cf8778836f 0xd6c1c286b90d46 0x19d422782ff0602 0xf9c2288421083e) (w 0x13fc2a284fd0a9a 0xdea0cfc501099e 0xc7a17fc46b08e2 0xd4c1db43018526))))) (q (q (q (q (w 0xf46205843486f7 0x114a00ec01d028d 0x1a406344358606 0x1436221851c8973) (w 0x1d1235cc09105e9 0x5c40ac477985f6 0x1f4415286d68fcb 0x1dd624087748daf)) (q (w 0x30a3f3c4cf083d 0x1fa6187808d01ce 0xb92349c4e50d25 0x1e223f5c31d0d36) (w 0x1e2227dc27709f6 0x83a285c2a50a16 0x1b4414447ed832a 0x1fc60f9826c8fdf))) (q (q (w 0x178a3f9c22f04d9 0x1c2616b82cf0e12 0x55a3fac12b0235 0xa0417447f78222) (w 0xa6436587128ff3 0x6bc3d287168d97 0x4140b886e4835f 0x19d437e83ce8e2f)) (q (w 0x1e9614d83c68dfb 0x5623fdc3650fe9 0xb5c38347fd8746 0x200608a81ce8fff) (w 0x84c10a82210331 0xdb421848038892 0x4a40cd81cc900b 0x201e3ca8119020e)))) (q (q (q (w 0xc8e38a85050645 0x1eb23ffc1db0ffd 0x11643d048098302 0x1e86224821288b3) (w 0x1b7a29cc539089d 0xe14227480b8262 0x5c00c86f8889f 0x214022809a802f)) (q (w 0x26e21e820e8033 0xf6a37cc40b08ed 0x203e202880d87ee 0x16ee33585bb0ba5) (w 0x16a2335c2930f7d 0xba23dfc251049a 0x13023abc2fb0eae 0x14d209ac135092e))) (q (q (w 0x1752260c43d08fe 0x20460f48535849e 0x204e04884490429 0x175440ac2470bd1) (w 0x17b412385d8902f 0x206e0f488169033 0x5640aa83a90235 0xba42688288903b)) (q (w 0x207e223838089a3 0x1d12410c2cd0e89 0x110c0cc4823854a 0x16ba412c213041a) (w 0x88c13780eb1022 0x7de0fb81f30216 0x1754408c24d0b79 0x7de0fb881a904f)))))) (q (q (q (q (q (w 0x1a3a40dc2470ba9 0x13520fbc1f702da 0x9342ea44d58f7e 0x7a40fb88268f7f) (w 0x83c3b3819883ef 0x118c2ea82470bd2 0x14d42d7482988ca 0x11fc12f88289057)) (q (w 0x7a40f981fb03ee 0x1c5426c828883e7 0x116a0fbc2970502 0x1a1c1ee41fb87fe) (w 0x16bc12285fc87bb 0x55a414c1f309b3 0xa543ab482d8746 0x19bc210482f8502))) (q (q (w 0x20c606b882e8cdf 0x1dae14a82810ed5 0x83a33fc67f0bcd 0x11c40de837d028a) (w 0x6b410741bd888e 0x4b409481569067 0xe4c21c81fa906b 0xa9441041fb8456)) (q (w 0x19e633c84f49043 0x1e7a41bc01f0ed5 0x7cc2fe48398456 0x20ee17d876a83e7) (w 0x11ec1ca83a30e2d 0x20f638682128e2f 0x20fe10a81b902b9 0x11bc23a883d0215)))) (q (q (q (w 0x21060f681e3018e 0x9dc1a980a10c1d 0x1b3c267828b0846 0xb3419084fd0a02) (w 0x183414a80df0143 0x210e18a830f0c12 0x182430682950141 0x30437080c901da)) (q (w 0xb430b855b1086 0x74c2f48841003e 0x7c40f9823f1052 0x210612185bc8143) (w 0x7ca050c0a103e6 0x28605086c58d8a 0x20a4050805f0ba9 0x20ca050c1f30482))) (q (q (w 0x4a40aa4833834a 0xbec2d24843825a 0x20bc36145a585f2 0x156c30885950bd2) (w 0x3b430688458102 0x31406480e101d2 0x312074c475074e 0x17a2423c30f01da)) (q (w 0x37c4224849847e 0x234107855b088e 0x6e4423860d1092 0x5640ae870d02de) (w 0x2840f9823f01d2 0x3a641486c500be 0x21140b7c3a7103d 0x17a406f808d108f))))) (q (q (q (q (w 0x2126016823f0ab6 0xa0426882970c25 0x116c30882f7072a 0x8ac23e81fb08ba) (w 0xb1c24e8619087a 0xffc2ca807b0c2a 0x2340078733009a 0x156c30b85e90d86)) (q (w 0xb405788490c1a 0x8fc0e980e9003e 0x78c050808103e6 0x1b1402f81ed03e2) (w 0x7cc12185bd1052 0x1b140f681e30216 0x1ee1498320809b 0x1642050c1610f69))) (q (q (w 0x15fa074c57701aa 0x19fa0f1c63505ae 0xa5c3a041ed8d06 0x7ce14a86d283e3) (w 0x1b8223ec0db03e1 0x19fe18a849d80ca 0x1a042f382470ba5 0x179e33f88168ba7)) (q (w 0x1a062f782fb0b21 0x46a341c67f0ba9 0x3208dc1570252 0xa0414346d380ae) (w 0x20a61408288850f 0x5e4424c8431039 0x17542ad82410bfa 0x2136016855a9097)))) (q (q (q (w 0x213406280651095 0x3bc2fe484b862a 0x213e2ea855b0482 0x212a428c84b00ca) (w 0xc5442886e1109e 0xc5437086c69097 0x214614a8320909f 0x694198809b0615)) (q (w 0x2114306810b053a 0x3440858833088e 0x96c132817b02da 0x2342bd881d0b2a) (w 0x30c42180650122 0x80c18a804d018a 0xc2e2f3884b006a 0x104c0ff81730235))) (q (q (w 0x104e18a87510812 0x89c26882fd0c31 0x544309826f052e 0x104a3a8c01f0746) (w 0x11ac16244139066 0x183424587510826 0x5bc30888450502 0x234361859501a2)) (q (w 0x80c18a80810172 0x1342bd884b006a 0x104e2f3830b0cfe 0x6b440ec2230215) (w 0x118c08d826f0fee 0x7dc309411b88da 0x182c08d815f02f6 0x111c22486190c22)))))))) (q (q (q (q (q (q (q (w 0x19fc00f884b087a 0x1d9a08dc5e70616 0x664085840f03f2 0x14ec10982150446) (w 0x19fc209811b0f0a 0x19fc363411b8bce 0x209208dc11b0617 0x2124057820d034a)) (q (w 0xc2c131825d0cfe 0x17f208dc5e70236 0x2443d0430b9082 0x14ee22482f48827) (w 0x14f414645e78122 0x170412685d88a7b 0x170c12685da8f43 0x46c33f8826904b))) (q (q (w 0x166418186369083 0xf9c32845a58b4a 0x15b41f385689087 0x214e1dc845a9097) (w 0x21562f0824d0b91 0x175e2eb824d0b7d 0x1f3a42bc3f708b5 0x172c16784e989d2)) (q (w 0x9342b9805b0ae6 0x110c3d085a50baa 0x394064843d0892 0x84c2dd80f3104a) (w 0x175e42085d7009a 0x2166224831305e9 0x216e2a9824d0aa9 0xa7a42ec22104d9)))) (q (q (q (w 0x1aca14fc28304fe 0x9b413886b38446 0x42a430c46910bf 0xe0442248638442) (w 0x119c245860d01ae 0x156c359826d08c6 0x2184061820302f2 0x9c423381588d67)) (q (w 0x1ace41385fd0d66 0x1842432c6c50b2a 0x35c3b5886782de 0xc4c306860b05f6) (w 0x213400f8869861e 0x21b60fb860a90d7 0x218c13684630425 0x1842437c16d02e6))) (q (q (w 0x35c18186cb0702 0x185c30c860d059a 0x11fc24582170c26 0x118c2338489090a) (w 0x1824437827104d2 0x21ac42680c100c2 0x35c417861080c3 0x9c4245860d02de)) (q (w 0x1b0430c486b8102 0x184c0b7861103ee 0x1b0c435815f02f6 0x1b1c426859500c2) (w 0x2194413801f0d8a 0x9bc231821080c3 0x20ee06b883a8d83 0x175412080610af5))))) (q (q (q (q (w 0x89413440619056 0x209c04686c710de 0x1862bd86c500c2 0x20aa362c24f0b5d) (w 0x9042fe406180c2 0x21c6437826890cb 0x304439c46f0425 0x894438884100d2)) (q (w 0x1ac413808d0d8e 0x1ffc307487580c2 0x185c30687f70606 0x122c08586190c26) (w 0x8842338489090a 0x21c41388223044e 0x304034811b10de 0x17542ca80d110d2))) (q (q (w 0x1ac413801f109a 0x1a23ffc87500c2 0x1ffc06180bf062a 0x1ffe363806100d6) (w 0x9b2434c3a702b9 0x219c413486f9066 0xa0414b851890e3 0x1acc42080688a33)) (q (w 0x209c23a8151018a 0x1b1c12a806100d6 0x1aca0a8c8750b2a 0x209c05c80690236) (w 0x1b1c12a806100d6 0x21de3ff88750b2a 0x21e6345882f0c19 0x1e0422e81fd04d9)))) (q (q (q (w 0x122c17b843d044e 0x7dc30684d10c32 0x2ec4228281052e 0x3440a88879003e) (w 0x5e40bd855b0c26 0x1ac413820302be 0xdcc363808100c2 0x182c43a859510e2)) (q (w 0x1ae43b87ff0122 0x88c11088350215 0x1834245826f0ea2 0x21ac0688281105e) (w 0x2443058081109a 0x2ec42486b28177 0x954438859500d6 0x209c43a87ff0d8e))) (q (q (w 0x9042ac406180c2 0x1694292406b8aaa 0x12140fc82708177 0x5461cc845a81a3) (w 0x88421e847f10dd 0xb5c06d87b483fb 0x1346030882a86e7 0x1004292c75f0861)) (q (w 0x1d461aa83b28d67 0xf423ffc22704d5 0xb4425a482f83de 0x13162628494896b) (w 0x8e611c81090475 0x1f4a11dc1eb0f59 0xb442bb486b854a 0xb4430b486f8bf2)))))) (q (q (q (q (q (w 0x105c30448718af6 0xb442ba4875902e 0x21c443a48778bc6 0x102c2ea48758406) (w 0x182243ac24710ea 0x132c13848798cfe 0xbb430b847703d6 0x28c2bd809505a2)) (q (w 0x256163832f0186 0x5ec13881eb10e1 0xccc04a802d053a 0x5e414e4095858e) (w 0x21e404a826f02f6 0xccc40d88750406 0x25612585af058e 0x16ba051c1eb07a1))) (q (q (w 0x2561258095061e 0x9c40d9813f0215 0xbb60f5843304da 0x21ee16682d10b01) (w 0x21ec2c482cf0c81 0x16cc33f862690f7 0x187416b857c90fb 0x16c416b85708afb)) (q (w 0x21ec43e857d0cfe 0x92c163809505da 0x9c204ac81b10ea 0x21f60b982ed83ce) (w 0x8fc2fe881b012a 0x21fe11f85fc812b 0x15f643d857d0c4d 0x1b84304488183d6)))) (q (q (q (w 0xb3c2d780ad0162 0x16ba370c57b0c1a 0x206c12586e101e6 0x16ba370c87f012a) (w 0xbdc17848838496 0x221e03282c4910b 0x160a444c4010eed 0x2202445c63b059e)) (q (w 0xc5416048818236 0xf6444442c180ca 0x6ac135847708ae 0x73c0e6814d02a6) (w 0x5521ecc777018e 0x1aec135488984c2 0x22360e181ab1112 0x9ac386846d07c5))) (q (q (w 0x42a447c6bf02da 0x1acc1d186c90e1a 0x6cc364875e9123 0x223c051810f1122) (w 0x2cc44681cb022a 0xb042be877707b2 0x25407988810dc2 0xb1c43a887f1036)) (q (w 0x115c35a826a911f 0x1d7a35ac3fd08ee 0x45444786b50746 0x2cc44681cb021e) (w 0x15f4051877707b2 0x21d437088810582 0x206c43f809501e6 0x8d413543d9858e))))) (q (q (q (q (w 0xfdc0cd46b582da 0x1c3413546e18356 0x1b8444886bf02da 0x73c0e681150356) (w 0x11d405b80b50dce 0xb042be877707b2 0x80c16380f31102 0x21fc04a881b10ea)) (q (w 0xf140a2810a812b 0x25604a88828583 0x5140ab81150dc9 0xb5c2d843d9820a) (w 0x15c4242848b0b66 0x221c2be45718b5a 0xb0a2d6c469090a 0x180416785ff00ca))) (q (q (w 0x11a416385ad0af2 0xb0c24585fc8587 0x92c11f80950ae2 0x9242de881b10ea) (w 0x314016800e812b 0x17f2161c04d00fe 0x73c08782c301d6 0x11a423285d500be)) (q (w 0x16f4026823f058e 0xb0e1248247012a 0x175402f800f00fd 0x3ac138817302f2) (w 0xb1c2de82c30bfa 0x1341238249047e 0x3e12585af012a 0x11ac3f082070395)))) (q (q (q (w 0x1f3c3e283d480ff 0x10141f14095854a 0x15c61b586f48587 0x31a2bcc43710ad) (w 0x218406245ad90e6 0x32407788468b63 0x18342d6808d0b62 0x1b8634582030442)) (q (w 0x1cea423c203108d 0x16c167873b84ee 0x211c06383150c12 0x39407780eb0af6) (w 0x1754030860f0192 0x42c08781110526 0x18634586130c1a 0x157431486cb0c45))) (q (q (w 0x1b8c03048578c42 0x11d413082230216 0xa6c06385ad08d2 0x32407280ef108e) (w 0x16c4345860d0dc2 0x11bc058821280c3 0x31c423860c8b5b 0x394077825d0b5a)) (q (w 0x16b6030868b0192 0xf8c17d86d70c29 0x183c304859504ee 0x234361860d08de) (w 0x7040dc88810102 0x134405f80c5022a 0x184026811b0b5a 0x6a40e640618d16))))))) (q (q (q (q (q (q (w 0xb3c2bd804d00fa 0x1ccc30a86d7058e 0x18242ca827705f6 0xc3c18a860f0c1a) (w 0x20404686c308e6 0x134405f80c5022a 0x2fe0c8810a80fb 0x9042ea810f039a)) (q (w 0x20f423980610bfa 0x11d403e80b108de 0xcd433c82ea80fb 0x9dc433811b8502) (w 0x45430a860f054a 0x182412085d50e66 0x20436185fd109e 0x20fc36341a9821a))) (q (q (w 0x31c237847500fa 0x2ea030c0610352 0xefa03ec2f705e6 0x102c0f241c18286) (w 0xefe223872483cb 0x18222d6c3a10ee9 0xc5434245b180ca 0x28e24280a28cf3)) (q (w 0x15e2342c47f0ffd 0x10f43c0457988f2 0x1b86244872e8daf 0x1e1a371c48909c5) (w 0x10dc407472f8886 0x1e061d487f68eeb 0x1b223bbc40b0eed 0x11fc35a46c98912)))) (q (q (q (w 0x1e1e20887ae8d6b 0x152233cc6790c11 0x4240fd454988ea 0x1ebe1d185bc83f7) (w 0x1d922b8c1050ae1 0x10143974765882e 0x1e1621e87848e5f 0x15c23bbc4850eed)) (q (w 0xa414545718902 0x13223fbc277052a 0x1640d0818f002a 0xf3c17382e50082) (w 0xcd415287cf07aa 0x1061eb8782802b 0x13261d1817b02b1 0x1c023c1c2a50ef1))) (q (q (w 0x5ec3d24701803e 0x203e0d9810a8fff 0x208a41ec3a902b1 0x9aa41fc00f0112) (w 0x1ebc16048478dde 0x9c4137871903ce 0x1224147881b0492 0x154c14a85c28f5f)) (q (w 0x213a430c3a3109f 0x9243d780ef01e6 0x219e0878156909f 0x21ce0f0823104d5) (w 0x12241ca88670216 0x220614a856c90eb 0x1e42443c2950aa1 0x3c44088870432))))) (q (q (q (q (w 0xe0c42788750c1a 0x3cc0728861078a 0xa3c40d824901de 0x1ebe3d780c90912) (w 0x42c427c1e104d5 0x1ebe3d7888290c3 0x79c446c1e10215 0x224e205836e911f)) (q (w 0x55c44ac10f0215 0x8fc3d785fc912f 0xf1624083c48f5f 0x42c13581a70399) (w 0x9242de4899911e 0x1bd23fec7fd1137 0x73420a87df1126 0x9ac0598231034e))) (q (q (w 0x206c08481e10e32 0x224e43f84890ffa 0x7ac13880f30535 0x55c1e1811506de) (w 0xb440d82c1028a 0x1224449810b0ffa 0xdbc3ff42c190fe 0x9dc326436f8912)) (q (w 0x55c08a836e8fff 0x9bc13580f303d6 0x21fc244881b0582 0x1c12160c7fd005a) (w 0x2cc11e81cf10ea 0x9c413580f301ca 0x41c08281e7021e 0x206c101802d0582)))) (q (q (q (w 0x226c43f84890ffa 0x9c407780328583 0xe8c43f84890ffa 0xf6c403436f8582) (w 0x108415b83e5009e 0xa2c26e84cf0d4e 0x7ac2df85cd04ee 0x17141b781d31082)) (q (w 0x11b423883a10746 0x80c3fe801f0582 0x1ebc40d800f0492 0xf62160c88310fe) (w 0x43c372436f8746 0xc21ecc3a3022a 0x4543af470581fe 0x18323d7c4310396))) (q (q (w 0x1c3442686190efe 0x7ac13880f30b7a 0x25c11e8239090a 0x206c00782490406) (w 0xfdc1f282171106 0x3942ca42398366 0x17f424281eb04e2 0x220c40d823f0472)) (q (w 0x102c08a85248473 0x56c05981ce8ffb 0x16f443ac40b0ffa 0x21fc24281eb04e2) (w 0x206c16082490472 0x1e3c2fe42399106 0x8e640d823f0472 0x224e0e681ab0335)))))) (q (q (q (q (q (w 0x1b9c386880f10e9 0x12140f582710f1e 0xb0412488830b7a 0x1002407c87f1036) (w 0x21d43a981b308ae 0x9c43c7840b016e 0x226c2d7848503d6 0x92c11c887f101e)) (q (w 0x16ba11cc81b0582 0x92c0a981cf0166 0x16f440d81eb0816 0xbec41f44578492) (w 0x170c2e585bf0b82 0x42a2e1c2490b1a 0x43c448880f846a 0x2b417985c30752))) (q (q (w 0x1f84449845900ca 0x7ac23684750406 0x32440d840b08ce 0xbce0d980e501e6) (w 0x1ec22cc2950acd 0x70c16145c38642 0x133431b42c39036 0x215c32686551102)) (q (w 0x13f436780bb08a2 0x170e2e184ff0a8a 0x18342e1830d05dd 0xea41d382c30a92) (w 0xbcc1fb85bd1112 0x11d4007824907ca 0x115c064821708da 0xb0e07280f301de)))) (q (q (q (w 0x1ff40e7806505b9 0x1ddc2de84670816 0x92407580f30586 0x9c4441881b03d6) (w 0xb0411c846703d6 0x8fc2fe881b0f1e 0x102c3fe81ce8473 0xbce18a82c48587)) (q (w 0xd42186c3710691 0x206c20a83718752 0x13c3c585b088af 0xacc1e6833c8a93) (w 0xcf616086128567 0x9dc1aa8693056d 0x16c430b860f079b 0x170e40d800f009e))) (q (q (w 0x42c11a868707b5 0x74c0f385c30f2a 0x80c138826f0e32 0x115c43f82391036) (w 0x55c233847108da 0x7c42ad45c3867a 0x183c2bd86170c1a 0x32419e84570472)) (q (w 0x74c07780eb01e6 0x5520f8c87f0b86 0x206c0f881cf0166 0x16bc2e1815708e2) (w 0x68c19c41f18496 0x14042678675033e 0x67c1be8652833f 0x43411c800f067e))))) (q (q (q (q (w 0x13f4287821703e2 0x7c408a83850c1e 0x48430c83831036 0x9a41db83b1027a) (w 0x9c423f846708c6 0x486281849f10fe 0x67e32683550cc1 0xd5420e86ff0b39)) (q (w 0x8e4090819f0c2e 0x85c23f81f1022a 0x206c43f827104d2 0x10d2090c4ff0a8a) (w 0xfbc1f8859d0d46 0xd741ad819f06aa 0x48430b84230842 0x13fc2808545099e))) (q (q (w 0x7c408a8239001e 0x9c4134821708fe 0x2ea090c81b10fe 0xc640d1c2f705de) (w 0x122c231800f0242 0x21fc138846908fe 0x8bc119810a8243 0x184c090860c8673)) (q (w 0x9c4134848b0672 0x7c4087887f0582 0x11f42bd41219036 0x2134309860f0c2e) (w 0x2134386435d818a 0x185c2bd810b08fa 0x11d413786130c1e 0x18321aec35d08d2)))) (q (q (q (w 0xb7c19943b1861e 0x183424582df853a 0xd741d880c5005a 0x1340f081bf1082) (w 0xb04090835d83a6 0x454087887f0472 0x486441881b03e2 0x122c30682930c25)) (q (w 0x220c090835d04e2 0x43c43f82390582 0x48640d81f1022a 0x3cc1aec2970ac1) (w 0xa4c090887f01de 0xec422c863c8763 0x21fc07780f30582 0xf9c3bf42c18242))) (q (q (w 0xfbe00782190763 0xd0220ec8791035 0x183c27e850f04ee 0x454086800f0642) (w 0x185c30683419036 0x7c40648239083a 0x21fc079833d0582 0x16f412585af0242)) (q (w 0x17c06041218492 0x24011803683e3 0x11fc072874e8473 0x92e12d845a8493) (w 0x1fca12dc12700fd 0xa5c2ad42c181ca 0xcf40bc85fc867b 0xcf644d8121047e))))))))) (q (q (q (q (q (q (q (q (w 0x102c21881ab0399 0x10d620a8800883b 0x105422bc3a90e69 0x64c1fc87ae88b3) (w 0x1a1e3f385228b87 0x18fc32183b707ce 0x91c00786630dda 0x105419e812102be)) (q (w 0x1a4e40d840b0822 0x158c32483ef0b39 0x206c208841506aa 0x1a8c1f687e287df) (w 0x168c1ac83570432 0x67c1f7864b0cba 0xedc1da838308b6 0x3c1908503093e))) (q (q (w 0x11ac19e812102be 0x102c208841508ca 0x9dc15946ff9036 0x139428784cf083e) (w 0x18741db851f0a46 0x198c37686390c7e 0x3c06482610dfe 0x105419e815f048e)) (q (w 0x206c20b840b0822 0x91e44d812102f2 0x14b2159c39d06f9 0x71e23980c5038e) (w 0x68e23584730345 0xfb41ac83570d45 0xfbc228864b0cba 0x15141db83b5033e)))) (q (q (q (w 0xc6428184ff093e 0x85c11886930346 0x57c007824704da 0x102c2088415067a) (w 0x4840bc819d1036 0x220c23282c11136 0x19241aa865c833b 0x19141aa86528347)) (q (w 0x67c1c1871505fe 0x4840af83b7076a 0x206c2058415067a 0x5342a481c8848f) (w 0x226c090881b001e 0xc6607981c685ff 0x139418c82ff0c1d 0x8c40d382470a3e))) (q (q (w 0x226c0ce80f304da 0x206c20a84651106 0x3c41908600833b 0x14a434a81c70192) (w 0x62c1aa802d076e 0x4240ce86030c0e 0x57c11f800f020e 0xcf41d6889b0242)) (q (w 0x206c20584151106 0x3c6090889b0d76 0x62e44d86bb0241 0x3c611f80f10bf9) (w 0x4840af800f0cd1 0x1a1c1db419d867a 0xcf4090815f001e 0xf940ce860e838f))))) (q (q (q (q (w 0x185c40d841501e2 0x19ea078c81b0816 0x3c307861706aa 0x105419e812102be) (w 0x206c07881d30816 0x57c007867a81e3 0x185a0cec33d0242 0x8fc2fe824783d6)) (q (w 0xe143da423f9036 0xb0c056833085ff 0xc0c1f282f10c1a 0x864389852705ee) (w 0x1c54290829d0a8a 0x111430c8611070a 0xeb40af86cd0ea6 0x16541898179067a))) (q (q (w 0x185c242810b0582 0x3c44418173047e 0x48444d887f02da 0x2b40e742199036) (w 0x53c17a826d0587 0x121410c846d0996 0x220c40d83130c2e 0x226c43f823f01e2)) (q (w 0x16c417942198242 0xdb420e42f18c12 0x3cc19842f3886a 0xbdc17d860d061e) (w 0xa94179804f0a82 0x18542ca808905e2 0x182c14e85c30582 0x3c30b84850216)))) (q (q (q (w 0x3c444183ad1036 0x5cc0b68179047e 0x864090889b10fe 0x18ac3e7861c8433) (w 0x35c1a0423f8c7e 0x1a2c2ad85950c1a 0xb040e7814d05e2 0xcf440d818b03c2)) (q (w 0x5e410c80f11106 0x3120c5c89b0242 0x99413381cf029a 0x48440d818b08d2) (w 0x21fc07888831136 0x99e272878a8317 0x3c0c5804f0a3e 0x206c44d81150c1e))) (q (q (w 0xb061aa860e853b 0xcf40af829d076e 0x226c09081150432 0x62c03286091036) (w 0x18a214ec8831036 0x1862178c62507ce 0x71c179c61507ce 0x1b3411f41c78432)) (q (w 0x32407980b50642 0x69c0e3847f04da 0x194027800f0326 0x139443f88830316) (w 0xedc29486950a3e 0x72c19e812102be 0x206c10c819d03a6 0x5b408580f1053a)))))) (q (q (q (q (q (w 0x48444d887f02e6 0x18e43c5861c838f 0xc6606480f30642 0xea418c84cb04d9) (w 0x139434a81c708ce 0x67428f852903a6 0x4840af800f076e 0x13c10c833d1136)) (q (w 0x220c40d818b00ca 0xea4307400f90fe 0x86400783551136 0x864160800e8317) (w 0x5cc14e818b061a 0x3c410c841b10fe 0x3e44d8121075a 0x184a078c28106f1))) (q (q (w 0x48444d887f02f6 0x43c416400f801e 0x20b2090c2210216 0xb5c337418b8ff6) (w 0x71e1cd86e4833b 0x14d444781eb06dd 0x12240bd827104de 0x5ec0df882c8433)) (q (w 0x3c11185e8853b 0x17a2160c29d0d92 0xb040908319801e 0x17540bd829d0d92) (w 0x19c2090c5af049e 0x8ec44c429d852a 0xc40ac42c18816 0xd060bd83a3067b)))) (q (q (q (w 0x135a1b7c22310c5 0x1b241a0888f007a 0x45416083d906de 0x5ec4168159021e) (w 0x16bc10c84890746 0xf618c882b0242 0x48624481810475 0x86621887330801)) (q (w 0xb062d782510b79 0x9442d7403d807a 0xde604188208683 0x1e421cdc1850e1d) (w 0x65c1ee439d85ae 0x65c20883de87b3 0xf7e17b82ee87bb 0xfb62da82510b9d))) (q (q (w 0x19ba1f7c3ff0f55 0x100a20ec2d70606 0x1e343ec44358dd2 0x111608381270262) (w 0x132e3c381270f19 0x7ac221841107b1 0xbce179861689af 0x83a00ec3970039)) (q (w 0x56423681550372 0x9ba291c0310a43 0x16f40b685210e0a 0x149e447848b0446) (w 0x14b620a81150619 0xf4a2a0c16d0f59 0xf9c32b452b8a56 0x43c1b745498cb6))))) (q (q (q (q (w 0x12ea2e1c1570b6b 0x112437844bb8272 0x18060b9826a8b9f 0xe9c1c0460383f2) (w 0x189616883cc8c0f 0x1c4c247c48f0e29 0x5f60be81588cc7 0x19a60bf8183017d)) (q (w 0xcda338c1b70639 0x141438a4337832e 0x180e24286028cf7 0x1a1e08a840b06e1) (w 0x24a345c43d08b5 0x1a2a349c305060e 0xaa424646cd87fe 0xcdc23f81fa8553))) (q (q (w 0xb443e746ed8446 0x1bfe1cc86cc8de3 0x181c1ccc3990d15 0xb6416d80668e0b) (w 0x65c0c884008e1b 0xbf429f87b68e1f 0x50c366474f854a 0x50c1be47538dfe)) (q (w 0x1aa615286a886fb 0x7340e78113017d 0x44c1a84777882a 0xc7434887b68f0f) (w 0x1e561b587d88f17 0xa9a3d5c3810de9 0xa9e0fc83690802 0x1ebe236846b0f79)))) (q (q (q (w 0x100a21fc43f0979 0x61413547bd83d6 0xe5408547e788f6 0x1fee23d826a8fe7) (w 0x20061de81e5104d 0xa414087ef0635 0xcac30682950fdf 0x10cc308860b058e)) (q (w 0x11ac21c843b05ee 0x156c400845b08c2 0x32423d810b0b7a 0x206e19a86a89003) (w 0x1b2423d880104d9 0x1fec0c081870fce 0x200621c868c830f 0x1f9c0c383fd0215))) (q (q (w 0x203a0c3c7fb0302 0xfdc21847e78462 0xbec3f747fb880a 0x16442f785ed0aae) (w 0x9342e847ef8be6 0x89c18c4827801e 0x7d43f94187830e 0xf0a41fc18703f2)) (q (w 0x109c212883f0496 0x61c23d846b08e2 0x7e40fa880e8497 0x1aa43044425830e) (w 0xaf4307860b066a 0x10e417b86110c2a 0x116c25f846108de 0xd4c2148365085a))))))) (q (q (q (q (q (q (w 0xf021b2c57908f6 0x116c230846d0652 0xcba194c47b085e 0x11b422a83c304c6) (w 0x11da197c47b08de 0xcca192c3c1064a 0xcce23a82630776 0xccc137832d0791)) (q (w 0x10ac1978773064a 0x11ec21283650652 0x7d43f9824b030e 0x26a125c18703f2) (w 0xe7c4004325844e 0x7d40fc810a8653 0x89c34541f9830e 0x1f3c356831a865b))) (q (q (w 0x51a18dc05b059e 0xf24137829b007e 0x61c23d845b0852 0x7e411a81810496) (w 0x2940a3403f907e 0xfc21d826f0612 0x8d40c0824b08f6 0xf0a01fc83f03f2)) (q (w 0x117c230846d0852 0x7e40c08235007e 0xfe23d8187107e 0x182a052c8270b79) (w 0x61e2ca860d05f6 0x7e62ca80d70ab5 0x92e06b80d50a9d 0x15dc2d580550bd5)))) (q (q (q (w 0xcbe41485de8537 0x17ba199c0f30079 0x8c41364365801e 0xc5c14a87ee8777) (w 0x35e2c8855701ae 0x9ba212c3490be1 0x7ac0e5442781de 0x10ae12285ae8853)) (q (w 0x1912216c3e50f2d 0xa2c14482770502 0x83c0dc8156885f 0xcb623f832c88ab) (w 0x9ba0bec02d02f9 0x9dc145446182fe 0xc3c07980c28b57 0x63e262818e8d53))) (q (q (w 0x165a262c0bf0395 0x85c11287130606 0x1eee02687ba8fdf 0x1e423f9c0d50fc5) (w 0xb6c219480181aa 0x5c60b8810a85b7 0x562407c081018d 0x6943644827803e)) (q (w 0xfdc22e483f834e 0xa4c3a04857886e 0x203621b880c8e83 0x1aca43ac2f908a1) (w 0xf5243fc5250356 0x1ec43fd4883866a 0x7961b681e48f63 0x22260d381ad0395))))) (q (q (q (q (w 0x1f8225ec4370979 0x65c30a4891821e 0x226616686169127 0x84a44dc295063d) (w 0x14ac3db489d828a 0x196a295c3e7054a 0x10b41e9489f8532 0x228636485bc885b)) (q (w 0x226c18e82cd0ad5 0x168c44387c09137 0x198444087c0910f 0x1f0644d88870606) (w 0x221e14a82930acd 0x42a44dc46f0e49 0x5cc0ab48a38dd2 0xb3432c48a5821e))) (q (q (w 0x229e18f831d0532 0x22a618181b70f65 0x10ca455c47306a1 0x43c0ad48ad85ba) (w 0x8ac109415b82ea 0xc2422f417588de 0x22be0ba810a88bf 0x19b2121c2430bf9)) (q (w 0xc02282c3010a0a 0x18c2336c2930f96 0x157a3e5c65b05f2 0x2272458c56d05f2) (w 0x1b3c3fb489d88de 0x22d608987e09167 0x1cc6239846f0e61 0x42a45bc0bf0e45)))) (q (q (q (w 0x4a41a448b98356 0x4ce23a84730266 0x22a252c4910949 0x10c045c493095e) (w 0x12be04682128927 0x11d445548bb88de 0x16a418985d89157 0x36406f8550917b)) (q (w 0x192e3fb864a917f 0x1bd2460c3e50985 0x18ba1e1c3c3028a 0x73a461c65505f2) (w 0xdec1a348c58232 0x9dc19a851086f7 0xfe61fc84308a23 0x42a463c38306fd))) (q (q (w 0x89c37f88c9830a 0xfbe11a83ee9197 0x158a22ec3ff08b9 0x1fdc2b248cd8052) (w 0xe5422f48cf8c8a 0x424118815091a3 0x11a411087f091a7 0x41c08481888fe3)) (q (w 0x42c0a2870291ab 0x236609381ce91af 0x3ac02f82710dbe 0x236e0f4847308d2) (w 0x1fc413886e11191 0x1fc60f4846901d6 0x236c13886690399 0x11cc23480eb00be)))))) (q (q (q (q (q (w 0x134405248db83d2 0x237e26a80eb11bb 0x4fc0d381270215 0x9b413881cd039e) (w 0x11a42dc80eb00be 0xf20d3c04d08e6 0xd023f8c1a70fe2 0x69c3f885bd11b6)) (q (w 0x116a0d3c30b11be 0x11bc23483911172 0x1fc611184608723 0x118246dc18104d5) (w 0x1c0a230c46901ee 0x11a423083950302 0x153a230c23708ea 0xc7c14a856b05ae))) (q (q (w 0x1d4c1374703863a 0x22bc37680b10e62 0x11bc23488d08e63 0x5fc21348d1846a) (w 0x19cc19b85f8884f 0x50c22d83e507fe 0x394230826f110e 0x109c007846f062e)) (q (w 0x19ba22dc469046a 0x17e434080d71182 0x11bc23483170bda 0x116c4688731001e) (w 0x69c0e981eb0afa 0xc5418983170292 0x116e2348235084e 0x9ac22fc14308bd)))) (q (q (q (w 0x11a411a845b0492 0x116e189831708de 0x17a4230c0bf0649 0x35a22dc00f08b6) (w 0x6441c8803f0afa 0x2d407781cd11aa 0x8c4427824904da 0x3c22d810903c2)) (q (w 0x5240d3847308d2 0x35e18a8313062e 0x9b413580b511b1 0xe460f3847308d2) (w 0x116e23480ef0e95 0x7cc13b87870be1 0x17ac2bb8029059e 0xe4422d82270aae))) (q (q (w 0x11cc00780d703ce 0xc540a481a708ea 0x1cc604688ae81af 0x92c2b780db0aa1) (w 0x1d2e06a85948497 0x1f9c13647878af6 0x92422d824a8fcf 0x1cc42f4424983ce)) (q (w 0x1f9c3c381e10492 0x35c0648249001e 0x17f40a481a708d2 0xb5c33040d78682) (w 0xc0c2d142498b16 0xc7417c88808e63 0xbe412447e78642 0xb3c31448818e06))))) (q (q (q (q (w 0x1cc433048af8b16 0x1f9e44087e68e63 0x862222c1e70889 0x41c239846906d6) (w 0xa4c332421983ce 0x220618b831d063e 0x194a34bc1e70d2d 0x1b2e2b586590d96)) (q (w 0xc8e32c83230ca5 0x157a257c225095d 0x226c3bb48c18052 0x1aca468c0b50162) (w 0x23440e781cd032e 0x86422280d1016a 0x79c083847308d2 0x7ac1b7826c81a3))) (q (q (w 0x8943c3421988d2 0x2d446888c491b3 0xc6423981eb0432 0x2fa10cc3410292) (w 0x2d405881cd1136 0x2316239846904da 0x22740dc83510dc9 0x1b840c080b10422)) (q (w 0x11d4239846f08d2 0xba446082888303 0x18c40db8632913b 0x6de31a85990c6e) (w 0x6dc14088cf0c41 0x20444e837d061a 0xcdc10782130372 0xc5c05d81e10216)))) (q (q (q (w 0x221c27e86990d9e 0x15ac325862686fb 0xbc4014842e8c97 0x6dc325866f1096) (w 0xefc0dc8197061a 0xdf413780b10422 0x13f43678181110e 0x109c45d80bb063a)) (q (w 0x23140e981e10216 0x11d4239846f08d2 0x69c10c857d0626 0xd0418a83170292) (w 0x60618c836f0632 0x223421388bb0495 0x17a446c8469118a 0x3c0a481a70302))) (q (q (w 0x9dc21241818682 0x9c40f981270262 0xb3c07280db0052 0x15dc2f5823d0aae) (w 0x4140838341001e 0x10bc26688cc8433 0x1fbc310423d919e 0x6dc11e86290c46)) (q (w 0x65c3d588870566 0x23440e781cd0256 0x4142378261016a 0x13fc2a284fd0d9e) (w 0x15f418980bb063a 0x864112824b01a2 0x11a42398475062a 0x6040f3845b0722)))))))) (q (q (q (q (q (q (q (w 0xc5c0a481a70682 0x189c178845086fb 0x1cec0d844258c52 0x13c212875b069e) (w 0x4c444381cf0f1a 0xdf41388185024e 0x92c18e84ff0a8a 0x344112857d0176)) (q (w 0xe4422d82170432 0xc4c18a818103ce 0x11d423984690682 0x17f418b8149034e) (w 0x12c05340d181ae 0x29e03381cc8097 0x1ee206bc17f04d1 0x58417f4181890a))) (q (q (w 0xbe445888c30c62 0x4241f742198896 0x89c19b437d88fe 0xdf405f809a87df) (w 0x1336334872288b7 0x1f9c45881e310a1 0x86444f47038e06 0x866190831d1162)) (q (w 0x1e3620881e10f79 0x10440e681eb07b1 0x22d21ecc1970886 0x22da3d5c107082a) (w 0x20223dcc1eb0242 0xd143ec47bd8912 0x12140f584770dd2 0x1fbe233881e8fcf)))) (q (q (q (w 0x1c8c0c8836d0fb1 0x212c33a480983d6 0x19de2b586770ace 0x41c089807f0dc5) (w 0x79c244818504d6 0x79c083879490a3 0x8d446d47958912 0x8d4261489d88fe)) (q (w 0xfdc29244c388fe 0x17d423e855687ef 0x9aa23ec5f90be2 0x227e0e58723024e) (w 0x11723ccc4390f31 0xffc261445d8876 0x1a042f644398872 0x13360c184cc8987))) (q (q (w 0x2fa340c1e708c1 0x1a140e681cf024e 0x22de0f3810a916b 0x61445dc3670de9) (w 0x1ee2461c489020a 0x50c0c447b98f2a 0x233603182c4918b 0x1e3a467c8990c11)) (q (w 0x1f82468c8d50366 0x1c8a46cc40b0d66 0xe14421419b8336 0x113e1f3844e8e47) (w 0x1f32421c1130215 0x65c21a416182c2 0x4c41a444358886 0x4ba46dc4150226))))) (q (q (q (q (w 0x18542ca86110606 0x1dfa470c6190c26 0x158c30f83e7059a 0x167632686490b3a) (w 0x15b43e088b309f9 0xaca459c64d0eff 0x88c06b42b38446 0x238e04f878481af)) (q (w 0x188a1c0c43d0701 0x18c2472c585059e 0x222c31048e78e26 0x1f6446884309117) (w 0x15440b085a091d3 0x15b40b0865a91d7 0x15b632d819f02c3 0x107223ec47d0aed))) (q (q (w 0x17dc2fc859107ce 0x3a400785770bf6 0xb7435f40e9801e 0x17c0f581210852) (w 0x1ba41ec840300ca 0x12242088443032e 0x1ee43d786e280cb 0x13a430541218816)) (q (w 0xb7602786150b62 0x15721ecc0290ad1 0x23041ec84e90052 0x100e2be82dc87b3) (w 0x39405d80eb0242 0x19406486e30892 0xc5c12a80d10632 0x1ef43bb83410292)))) (q (q (q (w 0xbcc0ce441d8632 0x74c0cec57b0c2e 0x484064841d05e7 0x2ec0a4806501d6) (w 0x95406886e30892 0xd0407283170632 0x1afe33f8340883b 0x10761a0867f0839)) (q (w 0xd0418c80ad0a75 0x1ea2371c25501a2 0x9dc0d8439f873e 0x186a0d8c75b056e) (w 0x15742cb86211076 0x13f427283d90362 0x102c21441b1863a 0xf6622183dc856f))) (q (q (w 0x16ba1eec4790ff5 0x17c2bd44298172 0x1ee623c88568f5f 0x94a3fdc8df0b75) (w 0x121411d4253801e 0x5f61d1817c8477 0xdf216dc48305b5 0x42421c437d807e)) (q (w 0xa9e08382a68873 0x1e523d8c4790f61 0xd042934795807e 0x36e06d829c8a4f) (w 0x135214ec40507ed 0x7ac3ec43f78bae 0x111624284448baf 0x523ecc00f1089)))))) (q (q (q (q (q (w 0x12141534015801e 0x1e562058794854f 0x134214ec4790539 0x12142eb43f787ee) (w 0x1116205844488f3 0x19437088511119 0x218c13645d7862e 0x214424485d7108b)) (q (w 0x34418b834100ca 0xc6420e86e104aa 0x1b8c05d81b0883b 0x32420e8489073e) (w 0x4842be80ef01ca 0x954068831900ca 0xd0407583170292 0xec430c41b1809e))) (q (q (w 0x18542ca855b0c2e 0x7160e282148763 0xc641a080ad0362 0x112405d82dc8363) (w 0x15f407280c90362 0x34418c80650242 0x3ac18b814904aa 0x114c45941b18682)) (q (w 0xa5414445d7884a 0x212c14a85aa8dc7 0x1ae220fc41f05e2 0xc641a0825501a2) (w 0x276023809c90af 0x18ca1cfc7df073d 0x11441f3828f047a 0xe0c3bf83530792)))) (q (q (q (w 0x192c2eb859d083e 0x140426784fd0d9e 0xc7427f8545084a 0x9841cf83170176) (w 0x31c00f8213042e 0x6c4077841d0912 0x15f406480e510ae 0x34418c80650242)) (q (w 0x3ac18b814904aa 0x85c1d8423d8682 0x1224464826a873f 0x394374839f0f7a) (w 0x194090857d01de 0x52412a80d10632 0xf261a080eb062e 0x107e12e82130631))) (q (q (w 0x2440cec0bb0339 0xf240e9823d084b 0x19409080e50192 0x52412a80d10632) (w 0x8f61a080eb062e 0x81c13581850231 0x11ac24481cf039a 0x8f422480bb05e6)) (q (w 0x194090841d0362 0xc5c12a80d10632 0x3ac07280c90292 0x2322032c6bf0682) (w 0x122413682710442 0x194370888f0dc2 0x2b410a40658632 0x65c2218411039a))))) (q (q (q (q (w 0x46622181970f1a 0x102c15387e70989 0x19e416782dc8243 0x231c3c841b18f5e) (w 0x22ba103c8eb02c2 0x151410382c70ec2 0xbd405d831f09fe 0xeac2058317110e)) (q (w 0x2024222878f042e 0x23a41a987270242 0x32420584850df2 0x46407580ef01ca) (w 0x3441a0831900ca 0x84a090c14904aa 0x3ac2be8119073e 0x3bc18c80e5062e))) (q (q (w 0x207a090c1210682 0x1c8c2a4420788e2 0x8f6365845108a6 0xa9e2b582990645) (w 0x1912191c2990ced 0xc8c38a83b706aa 0x3243ec42a7854e 0xd0409080ef01ca)) (q (w 0x49c462837e8647 0x7340e7820504d6 0x2b419187ef040e 0xc6403280ef0242) (w 0x193a090c1490682 0x16143118647002a 0x9ac0af82a70cae 0x1514267823d042e)))) (q (q (q (w 0x139434c854d093e 0x140c27f8501036e 0x15f418e856d09fa 0x1e3a103c3170176) (w 0x41c222812b00fe 0x6d410388e91012 0x3ac07780e50192 0x5241a080650232)) (q (w 0x1124223846b08c6 0x1fa103c3190242 0x8f611182211086 0xdec2b3876b0c9d) (w 0x70c063801f110e 0x57c46d830d041a 0x6dc24f823d04d6 0x3242be831d0a06))) (q (q (w 0x11ac23180eb01de 0x2ec223811908da 0x8f618b80e50892 0xecc14c83850ac9) (w 0x2cc0d842a7876e 0x39422480bb0192 0x48418b83190232 0xa9c30941b18682)) (q (w 0xc740b08503093e 0x58433688e482c3 0x6c43bb87ad02be 0x32411e88e906a6) (w 0x11ac23180eb01de 0x3440328119088e 0x112405d814904aa 0xd0407283190242))))))) (q (q (q (q (q (q (w 0x7320b0c207062e 0x11ac0b080ad0416 0x48618c83410242 0x22a43284161883e) (w 0x193c329859f0caa 0x6dc34c87f90aca 0x24405d821909fa 0x58418b857d0102)) (q (w 0x3ac07780e50192 0xd0418c80650232 0x2fa0b0c12103d6 0x5842128211077e) (w 0x79c0e980e50192 0x4840f580eb04ba 0xc5c1a083190232 0x584224819c82c3))) (q (q (w 0x46409081d303d6 0xc5c06480e501d6 0x100a08cc3190682 0x2ec090c0c100be) (w 0x185a0cec31702c3 0x86427f854511c2 0xb3430441b180ca 0x7e446781b0840f)) (q (w 0x95406884af0d72 0x96a0d8c3190682 0x9b413886df0442 0x202c138421988c6) (w 0x8f6205848511d2 0xc640a482190362 0x4820d8c11900ca 0x208430a4121862e)))) (q (q (q (w 0x20436186170c12 0x1eba090c1210433 0x14fa12dc0c10e96 0x182430a88e1054a) (w 0x96c04086c30c2e 0x12bc35c80bb0242 0x96c0b042a7862e 0x11241368209044a)) (q (w 0x58618b82a708c6 0x82611084450215 0x584242818104e2 0x95406881b101ae) (w 0x46403283190682 0x2ec10c819c82c3 0x954068819d862e 0x6c608c83190682))) (q (q (w 0x86611287ef04d9 0x5240fc823d0361 0x111c35c80650432 0xd0418c811902c2) (w 0x183a0d8c25501a2 0x13cc3bb84cf0cea 0xa9406a82e70f5e 0x18542ca82cd07ce)) (q (w 0x185c30986090c32 0x48412d80810d86 0x20220fcc3170176 0x12143cd8271088a) (w 0x6c406b81f90816 0x58422382190d72 0xd0412a80d10292 0x1ccc08c80650632))))) (q (q (q (q (w 0x92c0ce41618632 0x1b040a08188833b 0x894060804b0376 0x7a40f081e7011a) (w 0x7ac0328149033a 0x4642f3816103d2 0x95406883410632 0x2ec3c3812080cb)) (q (w 0x1b02090c5e7062e 0x30402581bb0076 0x48404682250186 0xd0412a80d100ca) (w 0x7ac0f081190632 0x30201dc16103d2 0x12e046876f0376 0xc640b084d70075))) (q (q (w 0xdcc309403b8d7e 0x1962bd855b0c2e 0x1ba436681431195 0x30e21e822708fe) (w 0x2354366838300c9 0x524061832902be 0x3ac077847f044e 0x34601d86850682)) (q (w 0x2b4048845f1169 0x1a14068840b0f0a 0x10f4113847f062e 0x3461a080e50076) (w 0x61c30488230c29 0x46604083170d86 0x15742af88210ad5 0x1e0c2d041418ad2)))) (q (q (q (w 0x58632b86310c46 0x157c2a882fb0281 0x2041ca81610142 0x83c2098213017e) (w 0x7ac366857d0706 0x3ac06881e703c2 0xc5c06480e501de 0x10f423f82270682)) (q (w 0x1bb408540a18076 0x60406181e703c2 0x89c050826d04de 0x155a050c03b08fe) (w 0x1f32061c5f50f6a 0x153400a40d186aa 0x1d2427e84e50d32 0x17e42bb85ed0986))) (q (q (w 0x17cc2f585f10bee 0x5618b857d001e 0xc620a0c43b05e9 0xcd430740a18142) (w 0x42c23f86da82c3 0x8c446a884e8313 0xfbc18c419d88fe 0xbb2050c03b0142)) (q (w 0x7841dd41b18306 0x19fc05041f988fe 0xe1431d40a18682 0x8c6050860c8433) (w 0x10f4394423d81e6 0x8f611e834084b7 0x2172153c3ff097d 0x122c03c42ed83c2)))))) (q (q (q (w 0x8c4245814905be 0x123c0974079847a 0x122c06b8844825f 0xc8e111842685bf) (w 0x8f40d8888d05bd 0x8c424580790646 0xb7e24f875080f3 0x211203cc0790631)) (q (w 0x1a5c370848b111a 0x8c403c83190916 0x82203cc341047a 0x4c423c4209827e) (w 0x118211ec40b020e 0x11fc36687530726 0xca614b85aa8647 0xc21b9c1730b79))) (q (q (w 0x554059806701f6 0xdcc2de810f039e 0x19d21bdc1e700f2 0x16f21cac7510cce) (w 0xdec1b9847110ce 0x14e433a437380f2 0x2ae04180aa86f7 0xe7e08783a702ad)) (w 0x84a1d5c1c30419 0x57423684710586 0x587 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,220453289410566),(6,5679292589441038684265956960772106),(7,59),(10,2765621836833561108707232301728878207447777312),(11,15717511525130361974661126),(12,703177750965524787600633831443),(14,623994323982931536294291144848),(29,1135013221251162159),(30,16174817438),(31,139104932995265),(32,136356019740851),(37,5071152104627931026784840200741021),(38,1515673),(48,6899870505322054598798),(50,74962255937888704862625840),(53,105565331259408),(60,9150584977337911533615),(61,1585329197751664672),(62,76171551016686865574215773),(63,75869024256231153060970662),(69,17530531315172179787726854),(74,34760233285634986286137366),(77,139100838912178),(78,703177749821795129833250037772),(80,106115153797167),(81,1121523865061171383),(82,12483739822),(83,74356833941526190629306520),(85,103668746483508099321872398),(93,1135030266030686301),(95,842273747646120104),(97,4868238862096329502953720594694176),(104,299615645461932316529529192465),(107,7121285486748886106257),(109,4464580493529030270993),(116,623996742129709652536212594744),(120,1630361895557619754),(129,222104838832168),(140,40213568967682161182469587845172101152),(141,284758551601751306392154980378),(144,2810231495336494184109832844577281637547704417),(151,309521584070648513798452412464),(153,127008559800489),(154,17531121683048928624328710),(160,139103120875674),(168,633901773896676373164606324908),(173,8781474434036165386382),(176,126451555590243),(183,15772115119),(184,1085466478122492072),(186,1139533313822007450),(190,132502896500881),(192,1121502422705299616),(195,123159933321309),(196,9335137974922182459552),(197,9187564044322872885423),(199,17531416866987304787705874),(205,4990071994997422693743621322424488),(206,76473413397076021429518480),(207,9298276032309361516649),(209,9150675058121249792105),(211,14966702233),(212,58035339212007522440536214),(215,633901471628336989659062911192),(216,9445602261084029583505),(219,58657297095320941465881648524662882392),(222,9113750021141704401069),(224,130307833077937),(226,9224484528779355701399),(227,42540407646428534201753206248237793448),(235,74961665682618988334882871),(239,693282995252667918627511648273),(241,9150566928848098377817),(242,76473745650164369345388712),(246,12886425774),(248,8191178615430451511449),(249,3579064705551916212238),(251,37783101309053011197304846),(252,1139516820879220896),(253,77380587624863328481271981),(254,1139516821147656352),(259,117655865139289),(260,76171513983568989845381297),(268,8634085101539662078048),(280,123158255820847),(284,82209907429036953385967623),(285,9187347846252058771629),(286,76171514204247570341306537),(287,846824135148410040490903928854),(289,1572911),(291,106115288719480),(292,9298275989428407902297),(293,702645114417979425),(297,1801475038944542750),(301,1139534415682822331),(307,1860043276859138070),(313,224306009833544),(322,128452353245149422426865676),(323,1504261105521393734),(333,7896044219949998620695),(334,76473745663680668939780263),(335,3357699280217485934598),(337,1153055111042097374),(339,76473708765680674817933492),(340,14352084853336527945734),(342,127243722573444371188432916),(345,623997346519066714170046521531),(347,1121502422369714342),(352,1425566),(353,3813556050678546770750020307378318),(365,9187586568371209437337),(366,4908882921255055660476691431227424),(367,15680277460337686274096),(374,9445602263283992535200),(376,9298249001915302977622),(377,623996742129705146733870940192),(383,309519165923789311318398599185),(384,1585329197751697440),(389,1573038),(390,74962477695186041887326374),(396,186),(397,2332717292596215012942302222221337),(401,344406966300796451057163960318324695769256),(402,139101174456498),(404,12322934004626560786446),(406,1139544861982597307),(407,100953939833753197487767566),(409,132506252222625),(411,133603280773303),(412,106115557032093),(414,1071953480082768016),(416,1294383),(430,1008885488952279121),(434,15033909344),(439,106115557187752),(440,135255433797798),(441,74961592134352171284373665),(442,34760602292582301121052759),(444,2454456317570733495200561242562589),(445,309521584107542002496365592636),(446,9335178534260957520045),(448,139104194748603),(456,8228117154968917844127),(458,36574286196933771584536624),(460,633901773675297426579960324268),(461,9445818439364976763049),(462,309521583812322013329930559513),(463,1058446529558601897),(469,6936818045461632073879),(472,623996742129574537946630651964),(481,633901471333153051284107403440),(482,9187564047075276095664),(486,36574175471422336863240214),(488,9445854489604351525047),(492,134156727574711),(494,1139547611231748280),(495,137453853433949),(502,138550143336572),(503,1139544309341053111),(507,6936818046562150498458),(508,77380440041904089104580789),(521,120409141239967),(532,85222285762590),(533,1294401),(534,7505125453915941069381721880412210),(535,100953940049925980071526414),(538,76171477328801309893550263),(540,9335169527061300125869),(543,9445827471306397565111),(544,133605562736794),(551,114852565094406983399596092),(554,619041957665775254447674753199),(555,135255433863343),(556,15503646895),(557,42041906583190285788024128131952992424),(558,633901773822880378674390466740),(574,5030631862444568748933782104916024),(582,213856219643910),(584,216055242899462),(585,25087350714439489479065606),(586,213308745809960),(587,222652312666118),(588,224851335921670),(589,224853617901608),(590,122060220588191),(591,3481969),(592,3547457),(593,37782916774058281973399612),(594,148985033605126),(595,3350799),(596,3547409),(598,3547417),(599,1126006022265364637),(600,3547421),(601,240188175866838093827227697166),(602,4464634531228745654297),(603,167679013257256),(604,67103279014818020576133262),(605,18438258805648117498970122),(606,9445872510051651666103),(608,1139540462862344379),(609,8265123232005697019962),(611,14757656497436332810258),(612,132504104591502),(613,73450729886136926427553966),(614,4990042273253952906669851095187601),(615,3449209),(616,12550848672),(617,3099395317538511470598),(618,12215238814),(620,1573022),(623,3481935),(624,3514703),(625,9445858998152788164791),(626,3383639),(628,284755528881373903497283764246),(630,3514711),(631,4169401060405654667278),(632,3416411),(635,3514715),(637,34760417753075723381850126),(642,4169450606599229636640),(643,1153027619828400189),(645,34760417753075723381850138),(646,9445827472955396571323),(647,3383655),(648,34760565381070958495154214),(649,3481959),(652,34156139382768386577874961),(653,32342381650910976496189482),(654,9445858999252970954974),(656,56826413437437686773571726),(657,465521978879489530049099710608),(658,633900564823282805945486737575),(659,8301904130714134569118),(661,309521584070553929409848901682),(662,74962256325246106606100648),(663,3449203),(666,1490975),(669,122060489056410),(670,3394610782213591580686),(672,9445602263284059594925),(674,3416445),(675,633901471332950362909375275164),(676,9298249016208954138736),(696,76171514199768713148104873),(700,1139547611231781052),(702,1117015867252736089),(722,1135026963334570077),(725,1504258906229702670),(726,1121528814205984976),(728,100615985487958),(730,7121294495598079500455),(732,12483674270),(733,12886393006),(737,71938207561566033974526127),(743,120409141239965),(745,12886425782),(755,122060489056415),(768,9445602263833815408809),(769,1121502422705234089),(771,16779141295),(786,36574175471421785026797590),(817,37783101309053563100954672),(818,9150666047626010296409),(820,7121285486199533084817),(821,4169450606599229603872),(822,4169432588352093552672),(823,36574286124867380446691360),(824,2535600816706752580000926425939997),(825,36574286124865180886564896),(826,13872496542763753201752),(829,13023964328121953026096),(830,8855419025868775497821),(831,14429905055),(832,9334921798841869459628),(833,14429708342),(834,1139516821147680944),(835,136904701305007),(836,309521583996834513706558095408),(837,9445872510601272983739),(838,1139548160853393643),(839,106115288629401),(840,3121505),(841,1139534415615213723),(842,3514721),(844,3383643),(845,2892123),(846,86322065391674),(847,37783101309053563839332412),(848,633901469562031405536086589596),(849,37783101318056363772248104),(850,9335178522163108225184),(851,3449175),(852,1013416029702013070),(853,4169450606598088638534),(854,2892119),(855,128105185640615),(856,869293696008708268),(857,42540407648905925585199459272481996967),(858,1139516820946280621),(859,9298028306845622304814),(860,1126021967331680415),(861,106114953126063),(862,1126006022265520301),(865,102815008776282),(866,1294391),(867,1573046),(868,1085473625686343855),(870,633901773822880387468403105972),(871,3383631),(872,2892111),(873,46524764892700989860755427303318700039),(874,2842967),(875,9335160517662149714107),(876,2941271),(878,9445854489604351779000),(881,1504255606821888014),(882,633900262407333437754310000808),(883,8781519474430888452238),(884,1126006022265561269),(885,3383659),(887,1116994424628682904),(888,103367622207080622914215958),(889,9224241334399612108977),(890,633901471333153051284107296940),(891,5192920853161189796093568453279913),(893,3416435),(894,299616552599090951114170499154),(895,42540427928838440158665487058615042220),(896,999886538785611791),(897,871585959134110364018242494496),(898,5192923331761572848939166179123372),(899,2454451367624149555046293497446417),(900,9113511280876987007001),(901,3481963),(902,1121520016837296279),(903,1135041808822624435),(904,77380587633871626241056955),(905,14020088508102268911676),(906,13577366650333239574576),(907,9335169526511208620205),(908,1153027619627073696),(909,633900260636220797006654996632),(910,1121531562246783191),(911,1094477526070509718),(912,1126033510056255642),(914,1126006022265479322),(917,12987016787981636993041),(918,3579064711052293357600),(919,136905506644149),(920,9298275991627162722397),(921,16308986039),(922,1108016365720494255),(923,3357685765020355543046),(924,13356005721448725102666),(925,31133418919791602235080726),(926,9445602263833815261337),(927,137455396675765),(928,36574175471427282584993817),(929,9445827471305524863159),(930,29319845736440270149648410),(931,8191070525190499868814),(934,126455716888743),(935,309521584070549423609386082330),(937,42540427928838440158665487058615042225),(938,37783101309060161311834200),(939,29319808793404826892607514),(940,13208413754460270772294),(941,29319845722928921511723030),(942,37783212016548400826384464),(943,131957033582759),(945,29319845722928921377816598),(946,1117015867790123191),(947,1135044561695850739),(948,36574286156395326617550880),(950,29319845686892974311727121),(952,13577366650333239771216),(953,9335178530961349116092),(954,16980582643),(955,8523238036351483216022),(956,29319808829438021958082586),(957,133606435258599),(958,1715924790516842528),(960,127005405601961),(961,284755528844466903997535723546),(962,139101174456474),(964,12618090917005437370455),(965,309521584070576447957808676896),(967,1121502422705299632),(968,37782916796574629366071325),(969,37782916796570231252451357),(970,9187568552321285021865),(971,9445854497302811967577),(972,9445872511700717854942),(974,9224493568418096439518),(975,9224462011331243327668),(976,119858982666330),(977,9445854489054595702953),(978,77380144857964064881901712),(979,6715398552734161813527),(980,9445840982105279676603),(981,8929264565456276480169),(982,9445602263284059603117),(983,100615985487896),(984,76473745663680668939780273),(985,12987016787981905403921),(986,34156139337730741036646417),(987,14020088512500852293692),(988,1139547611231649980),(989,1107986125593763993),(990,1085473625619234989),(991,1490991),(992,871585959133831136440144814112),(993,136905372844263),(994,3039575),(995,693273019548548698589418889223),(996,100067437822119),(997,9298239996914467348573),(998,34155991763778151360233489),(999,12618090910408166268950),(1000,12618090910408166268998),(1001,27808651550416138681237526),(1002,32342566118351713927315536),(1003,1153027619827458097),(1004,70728027214718010043146272),(1005,633901471628318969759236808884),(1006,16779239659),(1008,74357866968202067710476454),(1009,37783211944479808718897181),(1010,1085498363825463438),(1012,1013412731167154318),(1013,29319845736440270149992480),(1014,1126033510123397301),(1016,9445602263283321274513),(1017,37783211944479808718872601),(1018,128108541165735),(1019,12322888965331752443921),(1020,1558304301117038618),(1021,12215238809),(1022,633900564749477784462659281063),(1023,1135033558256771143),(1024,37782916796574629366046745),(1025,8929210526109240049818),(1026,633900564823282805945486737576),(1027,74357867166361550826356886),(1030,139104933036275),(1031,999886538518151195),(1032,1425463),(1033,120409074057375),(1034,1523767),(1035,1523894),(1036,119859251167322),(1037,34760565385583354886971479),(1038,869298644482162856),(1039,15973834939),(1042,123157517549664),(1043,130853696299023),(1044,1504261105521393678),(1045,1491102),(1046,132502963740838),(1047,9445854489604351516841),(1048,3948040130967424417809),(1049,137451504345269),(1050,130854300278953),(1051,43223046091354514336776209),(1052,76473782552636076452118701),(1053,3948040130967424344078),(1054,127005405601934),(1055,1085473625216540847),(1056,14429921439),(1059,633900260636220797006386667672),(1060,833265998434263182),(1061,9298248963432396005392),(1062,96217938911248),(1063,9445602263833748349104),(1064,73148904457782165740380329),(1065,633901773896676373714697683121),(1066,131953610571888),(1068,120409073901722),(1069,100067236249616),(1071,9445602263284059594912),(1072,77378373745326066140283048),(1073,869298644482097320),(1074,1572919),(1075,1071957328440713385),(1076,129204361674894),(1077,34760011924705551143452694),(1078,65891069363981302395707406),(1079,9150422813659485626426),(1080,136349643120727),(1081,9445872482560169648304),(1082,14020088509750865256508),(1083,9150404799260976144438),(1084,12282224726),(1085,1117015863091470423),(1086,9445602261084432310432),(1087,42540407648905925585199459272481988775),(1088,106394622792095407274688544),(1089,13651108587333000773682),(1090,122060488786013),(1091,131951059804241),(1092,1107989424464371878),(1093,8634085150470546735193),(1094,869296445190406312),(1096,609139646203511338684223185065),(1097,102816619585650),(1098,824257699600760999),(1099,8781474436785414463660),(1100,136345952133207),(1101,1004408832326475930),(1102,1139543209829400749),(1103,5192905994554511953457273428656302),(1104,1085473625686343726),(1105,9224241334399477842088),(1106,1071962826468614313),(1107,871584749912597875665628561425),(1109,15503974566),(1110,633900564823282797148319973528),(1111,9298122867041077305433),(1112,9298140877039728304144),(1114,626472015937594205542758580374),(1115,869296445190471852),(1116,134702188298408),(1117,5192920853161189796118857220718761),(1118,1004402778501988382),(1119,702640713217089569),(1121,76171219038350535688724649),(1122,8855504605810728960144),(1126,1108007568553730201),(1128,616568195125877223662843969680),(1129,633901773896676373164606365877),(1130,1080963428250927248),(1131,5192893617573114441517752913297552),(1132,42540407648904716585547808162939592884),(1134,12215238816),(1137,9335047902930104754333),(1139,940906973449409311594649436220)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1871527,get4 s1871527 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1871527 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb0c03080ad0755 0x184441b860c8587 0x324161884d0c16 0x542f742c384c6) (w 0x6d400782c3002b 0x2ec07580e50192 0x3c00a42c381ca 0x9ac00e888c802b)) (q (w 0x1e42de83730586 0x2fa00ec0e501de 0x24c10642c382da 0x19ea1d9c2c30757) (w 0x194c2b588a70532 0x190431386610cb2 0x17ac1bc85f6876f 0xecc2f785910bda))) (q (q (w 0x2ec1db800f0b5e 0xde6064815f02f2 0x2fc107846b014d 0xe141f38394814f) (w 0x18f431d8639072b 0x17d21d9c6430c7e 0x30c2f985fb070a 0xecc053800f0187)) (q (w 0x15aa1ddc57d02be 0x198432c865305fe 0x3d42be83bb0c82 0x5b4131817906f2) (w 0x51a17fc0c902be 0x148401cc039072e 0x223406481b5002a 0x192200ac1e90202)))) (q (q (q (w 0x1524383864d07ce 0x68a0a3c66f1096 0x133c211819f07ce 0x1cac14c85010ce6) (w 0x51e0a388b10f96 0xf9c15283350df9 0x18f431d86390c56 0x51c321861d0c7e)) (q (w 0x15417c875a828f 0x16cc2c48635054a 0x197432086270cc2 0x15f400a80f7028e) (w 0xbfc13581d303d2 0x16f41b980c9003a 0x104c061401580f2 0xecc0648101001e))) (q (q (w 0x2fc108401d82be 0x3c0618449011e 0x3242be83b3003a 0x760bc816d02be) (w 0x1124135816d1145 0x9ac0bc815f0186 0xc0c14c875c811f 0x165c2ae838506aa)) (q (w 0x18a431186210c3e 0x5e404782cd05e2 0x16f4306873d04d6 0xdcc064801d001e) (w 0x1e42de826b002a 0x1ed407a887a803b 0x15ac1db83850e62 0x189c33086590ca6))))) (q (q (q (q (w 0x57c0bc801d0c82 0x1e42de80c904d6 0x40420980e8803b 0x173c23e408f83a6) (w 0x23e0e9808f001e 0x11241ef81e905e5 0x3dc0f481d301d2 0x18340f480c9011e)) (q (w 0xc3200ac015003a 0x7620a81150752 0x1e42de8373002a 0x23e22388a2802b) (w 0x17c42ab80d10bdd 0x17ba061c00f0bea 0x3c06185eb059a 0x30e135815f0192))) (q (q (w 0x30c068c00f0bf1 0x9ac0b68179011e 0xe9c40f847c8187 0x6f43d44147801e) (w 0x51c07b810b01d2 0x7840e983a70c1a 0x541b980c303d2 0xe9c29680790b7a)) (q (w 0xdcc03c85bd002a 0x30e00184c6802b 0x16f42938541014d 0x3f4079837300f2) (w 0xb441ca40a7802a 0x17ec2fb85f50be2 0x3c2f985770bd6 0xa6c43783cc828f)))) (q (q (q (w 0x3c2f585f50be2 0x51c0af826b03a6 0x3cc07e80a701a2 0x5bc2de40a7802a) (w 0x19d4133853681a3 0xa6c16883e7028f 0x17ec2fb85f50be2 0x3c2fc85770bd6)) (q (w 0x1e405380d10347 0x5600a80f301fa 0x1e400a801d0b79 0xe143c8401586e6) (w 0x17d42f78591059a 0x3c2f985eb0bf6 0x85c1b783390192 0xf9c3f140a78c2e))) (q (q (w 0x17dc2f78591059a 0x3c1b785eb0bf6 0x111c15940d1842e 0x32406841b5874e) (w 0x3d407281a281a3 0x29c0da861701a2 0x1fe444807e814f 0x105408a83a908ee)) (q (w 0xdcc03c85bd014e 0xdea053c01504ba 0x17c41c2886f07ce 0x17ac2fd85f70bea) (w 0x85c1b7800f0be6 0x6d42de40d18c2e 0x16f2068c0d10346 0x3440d1c41508ae)))))) (q (q (q (q (q (w 0x5405380fd01e6 0x83200ac07906e6 0x20b40ac81b9015e 0x16f4364817b0746) (w 0x3460f488a0814f 0x1e400a80a70079 0x3c07485ee814f 0x1b240e9803d01ca)) (q (w 0x5406880a70b7a 0xe8c2e140a780f2 0x98400a80790b7a 0x20042bb40d1814e) (w 0x3c2fd85ef0b22 0x98410b86e50706 0x15f403c85bd0746 0x29c12e80d10a8e))) (q (q (w 0x45403f40d1802a 0x225a03fc41509c6 0xe8c068822f0466 0x1e42de807f04c2) (w 0x1fe00a80a704ba 0x34610b83b10c19 0x34430488990c19 0x29c03f80fb01ea)) (q (w 0xe8c07f833c80ff 0x1e407985bd02f6 0x9b200ac01500fe 0xdbc0b68173111a) (w 0x88c45b407f82e6 0x1fc38c826f04e2 0xc6403c80150b7a 0x1fe03c85bc802b)))) (q (q (q (w 0x10fa053c4110869 0x29c18c40d1874e 0x12741a04015802a 0x18ea074c015014f) (w 0x18fc31e8643089e 0x6f624e8014836b 0x2252074c0e90b79 0x2fc107422f8322)) (q (w 0xa6e0b9846d04cf 0x185430982f9025d 0x1a7444386110c32 0x80c05f820d0c1a) (w 0x9c0fb412f82be 0x1964329856b0c6a 0x11dc224812f0cc2 0x5e413081010536))) (q (q (w 0x16bc20b815f02e6 0xe141ce412f8a82 0x184430c857b0c26 0x72a101c2170b2a) (w 0xb7c2a542b3912a 0x190c31d81b5070a 0x85c101863d0c72 0xe1416b8800836b)) (q (w 0x85c2ca86110af6 0x5ac1f584b68407 0xa4c08e813d0ed2 0x9240cf810b0cd6) (w 0x52412a82030cbe 0xd601a82250442 0x16142d086650fe5 0x85c01a865b0a92))))) (q (q (q (q (w 0x8940da860d044a 0x1c4c3488880806b 0x198432c86530e62 0x89408080350c82) (w 0x54097826b042e 0x3240748541037a 0x112405f83aa806b 0x5cc130829b08ee)) (q (w 0x15040de8015082e 0x47601a80f901d2 0x2fc087803102a9 0x4bc20b82b2825f) (w 0x3fc08e826b0442 0x15040de8015006a 0xd6074885f01d2 0x15ec30682d70d11))) (q (q (w 0x91c35b86110c26 0x74c0a4815f0c1e 0xe4291411d83c2 0x784137810b0a42) (w 0x2074293811d03ce 0x3a401a81e703c2 0xe9c3d44035837a 0xe421a80348073)) (q (w 0xd600a841701d2 0x233208ec541045d 0xc6400a8035082e 0x4be24e85b8806b) (w 0x224209ec2990ed1 0x5b4135416b820e 0x115c074419f8466 0x5601a8015082e)))) (q (q (q (w 0xf201ac1e70f55 0xd9200ac015037a 0x5aa074c5bd0142 0x6ec16241b583ce) (w 0x1bfc3a987ad064a 0x105c113843d0dd2 0x196032860c837b 0xa9c3c280f90125)) (q (w 0x674366838300ca 0x19fc45a8063099a 0x10e4113815f04c6 0x5403f8417037a) (w 0x18c340868480c7 0x5403f81bd0872 0x9b40f3832280c7 0x89c031826f05da))) (q (q (w 0x541138337002a 0xe6c21e845a80c7 0x89c0318337044e 0x1ba43a94063802a) (w 0x1fe21e822700cb 0x1a143c280af0a41 0x89c21e8065044e 0x1fe03f801480cb)) (q (w 0x185c30683550cd5 0x3242be86130c1e 0x24c182845c833b 0x1e141c1819d01f2) (w 0x1a1442781e90d9a 0x54113806500fe 0x5cc1cf406580c6 0x6f403fc439011e))))))) (q (q (q (q (q (q (w 0x9bc1768752811f 0x1fc113808f00ca 0x2182032c01500c6 0x1fe1cd817b0e2e) (w 0x18c03f833700c9 0x1e2031c015044e 0xc62032c5bd014e 0x4bc03c406380c6)) (q (w 0x9dc3ac407f8b7a 0xc4373408f866a 0x2ae05586f0814f 0xbec180869b0ff1) (w 0x8c42de40898112 0x9bc1f78752825f 0x2aa0cec1f9044e 0x154c2e08055004e))) (q (q (w 0x172c2c685730b4e 0x1e42df825b0b9a 0x10543cc83ef037a 0x3cc064801500c6) (w 0x4bc07f80fd01f2 0x4bc07985b880ab 0x67403f405580aa 0x18c20a879900aa)) (q (w 0x7043b94055802a 0xc1c11b833104de 0x1b5c0da801c80f3 0x105402a83a9097a) (w 0x3a200ec01500c6 0x105400e83a10dae 0x74199801500c6 0x1540fc818880ab)))) (q (q (q (w 0x541d084bd10a2 0xe8439a8063003a 0x560318415003a 0x32c00ec3030ce1) (w 0xb3400e861280ab 0x182430b86150b2a 0x4f200ec4890192 0x183c2ad83e706aa)) (q (w 0x15f430b86150c26 0x32400e80f701ea 0x11fc30c84890916 0x18e2f382dc803b) (w 0x35c134815b10c5 0x1fe2338179005a 0x17c2be824b00c5 0x179c05d806500fe))) (q (q (w 0x18e00a847f0916 0x3140a6820504d1 0x1fe06081cf039a 0x118c03f84af00c5) (w 0x18e032801508ca 0x7403181e90241 0x18c025801508fe 0x12e00a801d08c6)) (q (w 0x9a40b982c3041d 0x1864166805480c7 0x165430b86150c26 0x1224304804b0b5e) (w 0x18a025c01508fe 0x74231804b044a 0x115200ec01500ca 0x118c00e826504be))))) (q (q (q (q (w 0x76032801508ce 0x118c23f84650ecd 0x12c3b2801c8097 0x122c30680150916) (w 0x119c2328735002a 0x5618c8065002a 0x7742bd401d8616 0x1edc2c3404b8bfa)) (q (w 0x1560ee82570b16 0x2132031c08d0231 0x15ea032c5fd01be 0x31203fc5fd01ba) (w 0x196064805f00ca 0x2ae2fe80cf0b5d 0x21d2062c02d0e8d 0x17f2065c2f90efa))) (q (q (w 0xbec27440d7802a 0x12c3a0860e81eb 0x5a43e6404b8af6 0x314307855b06aa) (w 0x9142d7804b00be 0x31633f82068097 0x12c032c06500fd 0x35c12285af018a)) (q (w 0x12e3098015003a 0x165203fc05f0b5d 0x1d9430440d7811a 0x302090c2cd0233) (w 0x3742bd85af00fe 0x5406485fd019e 0x19603280aa80ff 0x1c82067c6d10b55)))) (q (q (q (w 0x12c30b40dd8886 0x38607081f08097 0x164c16680830f05 0x20e12286050bfe) (w 0xec209ec2a51105 0x18642fe85950436 0x16bc16e80c7005a 0xc5c00a80830176)) (q (w 0x212c14a842e8107 0xb402a866f05e2 0x31c3678545003e 0xc7416e84fd09fe) (w 0x186202ac2450b5e 0x20c070805505f2 0x542fe82450b5e 0x17f412285af018a))) (q (q (w 0x1e243044055802a 0x13f4272860f0c2a 0x20e18b8187063a 0x183c1ba83830d15) (w 0x184430a82110082 0x11dc041822d0c12 0xe8c02a843d08f6 0x10aa020c04b003a)) (q (w 0x5402085fd018a 0xe8c40f83170eca 0x182c06e804b003a 0x10612b866e803b) (w 0x219a00ec01d0631 0x72025c3a302ee 0x1043c540558a76 0x17dc2fd888507ce)))))) (q (q (q (q (q (w 0x7402a85fd001e 0x50418b8121002a 0x7600e8441003a 0x1d942fe80630855) (w 0x10600e8317002a 0x10416683170231 0x10404884d88083 0x1ccc18c801d002a)) (q (w 0x10603f801d8632 0x7b42fe80d901ad 0x2ac020801d002a 0x192020c01d002a) (w 0x76020801d002a 0x1b4a020c0f900f1 0x11c03840018002 0x11ac202879e80ab))) (q (q (w 0x19543fc863680c7 0x1c6473862e80cb 0x11da03cc3a308ed 0x86431e407f874e) (w 0x2ae14087388107 0x1db2062c47f11a5 0x41445d40d9852a 0x8c24940f98742)) (q (w 0xa2417287f90022 0xc7c27e86cf0d32 0x193a008c281052a 0xa3414582810526) (w 0x33606680d88233 0xae206cc12d0f61 0x1fd4416412184ee 0xa042178620825b)))) (q (q (q (w 0x56e1fe879e8283 0x1f920c3c43d1071 0x112423b41898746 0x23407180c0837b) (w 0x70623f871081c7 0xb920f4c4470429 0x7120f6c4e709e2 0x6840c741c588d6)) (q (w 0x63e00783d5079e 0xa5418f86d10dc5 0x7e63e282b883e3 0x203a101c8330f3d) (w 0x81e27d850b003e 0x182a108c7c30ac5 0xae20a0c2890282 0x3fc1384219854a))) (q (q (w 0xb020c1c18308d2 0x79c300422f861e 0x11bc133823388d2 0x29a11bc4690a82) (w 0xc6429384750306 0x29e117830f1056 0x42c0c1c221046d 0x149c1178541014e)) (q (w 0xc3c23483191056 0x8be17c831c814f 0xfe2066c2810199 0x15e410141f583ea) (w 0x55a0a1c43d0286 0x1cfc345424788da 0x20ca114c43d0452 0xa041754249887a))))) (q (q (q (q (w 0x13442e8424b854a 0xb2c1394257801e 0x11c41a5425b8592 0xc8435687ce84bf) (w 0xe4c1bf4263859e 0x87410f849484cb 0x81e140820684cf 0x7b63e882a503d9)) (q (w 0xa6e23484850029 0x7ac0c0820904e1 0x11a41b788608413 0x60e0f08182854f) (w 0x15040b6822308a9 0x78623a846f08d2 0x84a159c40d0691 0x1cf2116c08d045a))) (q (q (w 0xb6c03342c38d1e 0x21b430842c985b2 0x21342fe816905ea 0x1832165c01f09b2) (w 0xb2403e86110eaa 0xb2c43e82250166 0xe7c1a982c70802 0x73c1b586130262)) (q (w 0x1f620587db0256 0x1e8c0988685035d 0x102c14d81970f2a 0xba051c0a30376) (w 0x42c3d685410cd2 0xa6c0c880a3005f 0x64401740a38376 0x1f2017c1bb0536)))) (q (q (q (w 0x81430c80670576 0x180c03b8685048e 0xbc160887d02e6 0x6440cb829b0146) (w 0x1f6a017c1c30376 0x19e0c8819706da 0x64402581711059 0xbe01784d88097)) (q (w 0x182c152842d0f9d 0x1de236846705ea 0x120c3e782cf0c19 0x1f617a84770c16) (w 0x1f438a843d0c31 0x1bec353851f00ee 0x1de26d84dd0d9e 0x1dc2d583710c1d))) (q (q (w 0x12c3098169052e 0xc2c42680390c22 0x6ec027818d0816 0x7c0cb86150386) (w 0x16c43d780b9017a 0x1e5c04a40778bfa 0x6f421e860b0e1e 0x13c0c6840b08ee)) (q (w 0x1f60cb86150376 0x183430582cf0129 0x1f4231848305ea 0x102c1a8860f066a) (w 0x18540e1804f031a 0x13b4090407d832e 0xa9419a83d50a62 0x42c3f88076812b)))))))) (q (q (q (q (q (q (q (w 0xd341d483690066 0xbd430580950c1e 0x102c03e846d08ce 0x70c0278191031a) (w 0x2f405981970c2a 0x1f62d887af0172 0x10c41b681b100ed 0x139c37d83d307ca)) (q (w 0x183c01982770572 0x13c0c68467074a 0x182c15280b30376 0x65c30a80b905ea) (w 0x102c05e879d0b62 0x1f430884470c0e 0xbc03e8611103e 0xea40b08610805f))) (q (q (w 0x121426c40338072 0x13642a086b080ef 0x644160807702aa 0x1de01781c30376) (w 0x9b203ec0a10615 0xc2c35480f3040a 0x6ec03e860d0906 0x1f603b85bd005e)) (q (w 0x182c15281f907a9 0xcc30782770d72 0x6340ae846d0752 0x18540e185b1009e) (w 0x119c0ae4033832e 0x1f403b840b0066 0x572019c02f0386 0xbc03e803308ea)))) (q (q (q (w 0x9dc10c402f8386 0x221c1ae863c8067 0x7bc1b587da80ef 0x73c3bb887e80fb) (w 0x102c08581ef00fa 0x1f60178191032e 0x183204ac0b11135 0x78416040a18076)) (q (w 0x78405085bc8147 0x5d4058819c817b 0x11bc1be846903f6 0x48404a81808243) (w 0x65c11180bd0146 0xffc47181c0812b 0x22d4334802f0202 0x79c0d3826d04d6))) (q (q (w 0x89c08582330722 0x65c239846f08d2 0x284051c0950322 0x28411b85bc8143) (w 0x18ac05d852a8143 0x190c18a83130c3a 0x11d4452810a817b 0x2f41a041218322)) (q (w 0x16f401d86410c7e 0x28410b82250242 0x28c04a8197031a 0x1f404a8191116e) (w 0xee23480950146 0x1af409781831129 0xec23981cb08de 0x78437982a6812b))))) (q (q (q (q (w 0x25409781e708de 0x25618c803b8076 0x1852050c0eb04e1 0x3643f040a38ece) (w 0x89c10440bd824e 0xfda06cc29b0302 0x4740e6412184ba 0x1c3208ec29b039e)) (q (w 0x1d7c15b416181e6 0x102c14d819303ea 0x132c11e806682d3 0x7ac14d878f113e) (w 0xff40b081ae80cf 0x1ff408a810b02d2 0x47401781cb021e 0x102c0f580d90a82))) (q (q (w 0xbc0e7411d8536 0x7ac20582b7005f 0x5d6084818682e3 0x72a0c1c3a3078d) (w 0x60a017c40b005e 0xf426c418386d6 0x61e23f8872807b 0x8b20c9c43d0381)) (q (w 0xe941594197887a 0x6c61d088c2833b 0x1ae203cc48900f1 0x110c10941bb8626) (w 0x78611282c28383 0x1362031c40b00c5 0x12242a341a98352 0x106245804083cf)))) (q (q (q (w 0x134209fc13f0285 0x11240dd41218242 0x7620d801c8287 0x42090c1210b75) (w 0xf940c94011819a 0x64e04a8014819b 0x560c980a70029 0x157c31883290c59)) (q (w 0x102c05e41938c36 0x2f6083801503d6 0x7ac1b483dd0069 0x2f605e8035802a) (w 0x102c0f5880d0fc1 0x7920fac015030e 0x54205810706e2 0x5406c831883f3))) (q (q (w 0x8260b081cc83f7 0x85e18c83a5103d 0x8660fd80ff0ab5 0x1c3c08584430d79) (w 0xa6c21888d10802 0xbc08a81130816 0x1e3a112c01503d6 0x8b600a823b10c6)) (q (w 0x9c0de81f70b81 0x29c1f685c90b8e 0x8b40af83410b5e 0x86410b8225068a) (w 0x102c14d8113022a 0xbc0fd80ff01e6 0x9e00a81eb0632 0x54205811d00cd)))))) (q (q (q (q (q (w 0x20ba013c0270632 0x8b403e812b0412 0xbc01382610446 0x102c0f581fb0632) (w 0x20ba013c29b002a 0x8d4085812b02c2 0x9c40fa81870f1e 0x7ac01386850536)) (q (w 0xa740878807002a 0x1a1411a81f50216 0x102c0f5878f030e 0x66a033c015004e) (w 0x2f40f2810b0d6a 0x540f587b10816 0x42c35a874c80fb 0xbc292812707fa))) (q (q (w 0x102c0f5806700fa 0x19e00a80270536 0xcac36b834507a1 0x3fc4628773064e) (w 0x89c21e8127022a 0x102c14d802f01b2 0x19c013801503d6 0x7e408540a78632)) (q (w 0x42a06cc6b5022a 0x61c3428235006a 0x9c03380a70f1e 0x3a4013c01503d6) (w 0xd600a81eb0d0a 0x42c01a880d02d5 0x1e3c0c38685046a 0xd600a81eb0816)))) (q (q (q (w 0x2f400a81eb01b1 0x9c097803500fa 0x11dc0a7812e80cf 0xa6c20580270076) (w 0xd400a81eb005e 0x4ba01ac067087a 0x1a1c00a403b804e 0x6d40d5880480cf)) (q (w 0x7ac205829b11b2 0xadc01d8067006a 0x165203ec01502e2 0x2cc3c9803101ee) (w 0x1aec13881550192 0x184c3088293070a 0x34430686190bd2 0x5c40e7807d02d2))) (q (q (w 0x540f5840b0536 0x9c04a8067006a 0xe143c940318076 0x18442f485950526) (w 0x32430686190c26 0x42c0cf85410d42 0x540f5829b02d2 0x19c018810f006a)) (q (w 0x6ba03ec03b004e 0x156c1c287b5058e 0x183430c86130c22 0x9ac064815f02f2) (w 0x1f435981b30302 0xa6c2058525006a 0x54013806703d6 0xc62018c03b0062))))) (q (q (q (q (w 0x25420580310072 0xec00a829b004e 0x9c2da86c8804f 0x4bc00a81eb005e) (w 0xd601e80268063 0x9c11884c90b79 0x73441f88d68073 0x3940f380390166)) (q (w 0x1b24138803501de 0x8c42de83a302f6 0x7ac205829b0062 0x5600a8027007e) (w 0x9c00a833303f5 0x22bc17c857e802b 0xabc190831f059e 0x136400a882a804f))) (q (q (w 0xd6003848c8063 0x60a01cc01f0519 0xa9425a403b82ee 0x1f618784d880cf) (w 0x16bc03e80150a69 0x542ea407d861e 0x29e1258610812b 0x1f02059c0f309a1)) (q (w 0x52c09a40bd8896 0x1c0438085026e 0xa1c3fc83770e2a 0x1b3c34c86eb093e) (w 0xe1418084fd0a06 0x1584181856700ee 0x1b3c41440d18502 0xc0404484fd01a2)))) (q (q (q (w 0x1584181856700ee 0x1c252802a8113 0x13f43678289050e 0x1d5c18f8087010a) (w 0x210436440d18502 0x2fc426818881b3 0xec167854f0f76 0x2f418e840b0902)) (q (w 0x155c018867f0aba 0xf642b4403b801e 0xb9422882a507ca 0x13f427f86990a8a) (w 0x224147803a817b 0x25c18b88bf01a2 0x19fc2ae80bd048a 0x155c01882430aa6))) (q (q (w 0x156410d806b001e 0x158a01dc28105fa 0xf042d683531036 0xa3c3ea82108113) (w 0x150c3db856b0112 0xb9425186990706 0x121c3a18569054a 0x2262ae82810746)) (q (w 0x1a7c15287330ad1 0x158418780890ace 0x154c33f855d0076 0x90c018806b0aae) (w 0x156410d82fd001e 0x49408f833e8077 0xe94206835080d7 0x2f611087ec8113))))))) (q (q (q (q (q (q (w 0x572068c3e510e9 0x3a605b80b500c2 0x1fa07bc2430345 0x1fe1d4844701d2) (w 0x17f412080f70ba9 0x164141808a821f 0x13a43f5874500a6 0x33c18f4059854a)) (q (w 0x33e17c829501be 0x15a42a782cf00b1 0xc4054800f019e 0x19fc04b860905f2) (w 0x7c07185fd01c2 0x37406080c9018e 0x18340188319011a 0xc6404680c101ce))) (q (q (w 0xe43f440598062 0xbe4275860d09be 0xa04152886b0572 0x1ccc13b86110c2a) (w 0x16402785b102de 0xaa01cc0310632 0x4c002825b094e 0x7b428d8291052a)) (q (w 0xcd43ea886b0a7a 0xa9413b86110502 0x183401880a905f2 0x3740b786090c2a) (w 0x90c33f8039061e 0xae0188319011a 0xac01cc10f0c1d 0x1c043e9402b8d8e)))) (q (q (q (w 0xa9430a40598a7a 0x11bc018828100b2 0xe413b82fd0886 0x96202cc4470c22) (w 0x640c7806b02ca 0x12c4289852f0076 0x13d4279817d0942 0x128c309813b09f2)) (q (w 0xc434f851b05ca 0x34c10d82fd0482 0xee14083350bfa 0x1652035c8790061) (w 0x166035802b00b2 0x21aa046c1a903a1 0x185414085b104ee 0xbf4046804f0c22))) (q (q (w 0xe402c820b01ae 0xc42358443088e 0x1854152803a8073 0x1ebc0b787330c22) (w 0xc4087860f0b62 0xb9201dc02b0b2a 0xa94140853109ee 0x182430a8611027a)) (q (w 0x85402cc18d0c1e 0xc433f80dd02de 0x2342058616812f 0x5bc30a80590e9e) (w 0x2040d486090e3e 0xc433f810f012e 0x86c17e803b0072 0x175401585950bfa))))) (q (q (q (q (w 0xae18c85fd0482 0xd6413983f30205 0xac185403986ae 0xac00a87be8057) (w 0x5c1c382848077 0x10841f881df001a 0xec2de401783b6 0xb3c02d875a8077)) (q (w 0x121403f405981aa 0x1fe00a84d1080e 0x205a04bc16f0075 0x25e04b802b002a) (w 0x4d4172804305d1 0x147c01180210d32 0x1c540fb85190272 0x20c2b082810cc6))) (q (q (w 0xec0a4800f0c76 0xb8c07280bb012e 0x3cc07783ad00ee 0xc400a831909a2) (w 0x134a041c02b0896 0x1d401080510092 0x2c1af803700e6 0x25c30840018002)) (q (w 0xc7c281849f0e2a 0xb8c07280bb0106 0xeb403b815f0192 0xc6426880f301de) (w 0xac2258031002a 0x194c24286dc8043 0x18ec44582d71082 0x87425d4037858e)))) (q (q (q (w 0x4c021808b0246 0xddc1da8453000e 0xa1c41487f905ca 0x1a64375849f0a8a) (w 0x13f428184ff0d9e 0xec0a480a9001e 0x1dc17180e50176 0x134407980ef075a)) (q (w 0x112c01880150632 0x22e1c282810056 0xcec00f883d0c71 0x1c2c14388290156) (w 0xeb403b803b09be 0x22c180802101de 0xc407980e50176 0x134406482e30896))) (q (q (w 0x2ae01580150632 0x123402b800900d9 0x10c043809904ce 0x152c3fc82e508a6) (w 0x59c05584ab09ea 0x15842cd85db0106 0xa041c2808b0602 0x32404b8353006e)) (q (w 0x39405d80eb01de 0x5418c84d101e6 0xb8c015844b0062 0x4c02181348013) (w 0x1fe41728377000e 0x1a6437581631052 0x147c2b080830d9e 0xe143b886ab0a0a)))))) (q (q (q (q (q (w 0xec0a4800f0502 0xb8c07280bb0192 0x3cc07783ad00ee 0xc400a831909a2) (w 0x10ca036c02b0896 0x1214204821d01a2 0x13fc32986a30a8a 0xb5428281671082)) (q (w 0x1ecc33682d705a6 0x167c31d85651116 0x3bc064809700da 0x3cc07280bb01d6) (w 0xc400a831909a2 0xb1c171802b0896 0x114c2428506819f 0xc042a585db03ae))) (q (q (w 0x74c1c2808b0156 0x33c1a98009006e 0x2ec07580c9012e 0xc6426880f301ca) (w 0xac2258031002a 0x1b2004c02105c6 0x16042c1831f0116 0x2ec07580c9012e)) (q (w 0xeb403b82e301ca 0xc6426880f301de 0xac2258031002a 0x123402b87c68043) (w 0x21c04c8267006f 0xb9422981230086 0x166c2ed80830ff2 0x12ac27a854b0ac2)))) (q (q (q (w 0xe1404580ab0602 0x2ec07780c90502 0xc6426880f301ca 0xac2258031002a) (w 0x15e010800905c6 0x1fac02180870069 0xd63ab872d09de 0x4641fa80230551)) (q (w 0xaac139827b06b6 0xda021c533075a 0x10c3bc80850132 0x126c01a827f0506) (w 0x87c10e8123092a 0x3243c887b5089a 0x8400483ad00ee 0x1b3c28484ad0bbe))) (q (q (w 0x1ecc27f854509fa 0x18ec07785650b3e 0x39405d809700ae 0x5418c84d101e6) (w 0xb8c015844b0062 0xfc413e8360806b 0x11c06580750072 0x145c24a826703aa)) (q (w 0x124424684970932 0xa8413e86a2806f 0x144173821d00de 0x3240428019008a) (w 0x12b42ef80210012 0x13f434c85090962 0x3bc2b2859f0f66 0x2ec04b80570c76))))) (q (q (q (q (w 0xc6426880f301ca 0xac2258031002a 0x1d5a00cc03505c6 0xda01cc283010e) (w 0x12b42ef80090032 0xebc11c838b071a 0x1ecc28484a9006a 0x842b282e30176)) (q (w 0x15c2cf863b0072 0xeb403b809701ca 0x112c01880f301de 0x5418c84d10192) (w 0x76400040198056 0xd41c583af0032 0x1ecc28484a9095a 0x177c2cf863b0aca))) (q (q (w 0x2ec064809700ae 0xeb403b82e301ca 0xc6426880f301de 0xac2258031002a) (w 0x1842000c0210012 0x604b800100da 0x1b24329857106dd 0xe8c0bd81d303b6)) (q (w 0x18241b780d88013 0x34329805b0ae2 0x5ec1d1800901b6 0x134407785650c9e) (w 0xaa004c031002a 0x1822006c03b0992 0x13c02d80c7062a 0x640ea80548033)))) (q (q (q (w 0x99c4008389092a 0x1c0408085091a 0xa1c41487f9003e 0x25c01d80390012) (w 0xc407980e50176 0x12b400082e30896 0x13f434c86cf0a12 0xc6426880c9045e)) (q (w 0x156a010c02b002a 0x5418c84d101de 0x3201ac02b0062 0x842f0832f003e) (w 0x25c11784fd0d9e 0x32401a82950002 0xac00a831909a2 0xaf42048616801b))) (q (q (w 0xb5c1678609062a 0x99c04e4021858e 0x1c1c7848d092a 0x1cb40f88285010a) (w 0x3413f801b0eae 0x142425885030072 0xa5401080c9063e 0x3cc07280bb006a)) (q (w 0xc64171801509a2 0x3622580310056 0x462a880110b3d 0x94c00c81d900e5) (w 0x1c04080850006 0xa1c41487f9003e 0x209c0f840038152 0x240bd83a304fe))))))))) (q (q (q (q (q (q (q (w 0x95400185df0c9e 0x4401c800b0292 0x1424256800f01de 0xc7c27e86990d9e) (w 0x3cc07280bb052a 0x134406482e30062 0xd40068021002a 0x25c01d800f0022)) (q (w 0x39405d80ef0192 0x5418c84d101e6 0xb8c015844b0062 0x1344079860d0002) (w 0xac01880150632 0x5ec1d18826800f 0x153c2c2856f1076 0xec00385810b06))) (q (q (w 0x3bc07280f3012e 0x5418c84d101d6 0x1e000802b0062 0x2624483a30f49) (w 0x5c1b1800b0005 0x9ec24880190a2e 0x7c0118081010a 0x20ec41882870042)) (q (w 0x193c2f085850502 0x3ac01d814904aa 0x140c01c80070002 0x1a643678509095a) (w 0xc7c27e8501099e 0x3bc0088035052a 0x3cc07280bb001e 0x324171844b0062)))) (q (q (q (w 0xac00a831909a2 0x5ec0044001812e 0x3cc077803b0002 0xc400a831909a2) (w 0x183400383530056 0x5418c84d101e6 0x4b2000c0310056 0x540c540038362)) (q (w 0x260ee8624800f 0x282005c4470f3d 0x42bf400d82f6 0x211c37a40118b16) (w 0x541d1817b0786 0x5433f84d8802f 0x6e05e810a8033 0x89c135843d106a))) (q (q (w 0x3ac362402188fe 0x8e00a85d50dde 0x183c30983e5028d 0xea41d1805b07b6) (w 0x842bd887108e2 0x1dd430b80230d1e 0x1824135826f0baa 0x11fc113843d002a)) (q (w 0x5cc0b6801a8043 0x1c1200dc43d0042 0x5ec23f8227087a 0x10f40b9810b0e7e) (w 0x84101826a8043 0x11fc113843d002a 0x5400d81750036 0x8600a81748037))))) (q (q (q (q (w 0x1c9403e80410125 0x4fc38d4023887a 0x11fc00a826d04de 0x211a015c109044e) (w 0x5426087b9118a 0xd6082822708fe 0xd418282650045 0x6c21e802b01fe)) (q (w 0x1a4c35240238042 0x89c21e80fd0382 0x1bbc3de40378042 0x5401b8023007e) (w 0x1fea011c0150166 0xc2201bc01b002a 0xd404f81010826 0x6c342889d02fe))) (q (q (w 0xdc392802b0046 0x8e113843d0042 0xdc011877503fd 0x5408481050042) (w 0x10f400a815a8043 0x1e7a011c775044e 0x10f411380150eea 0x3fc3ee88ac8057)) (q (w 0x694342826d118a 0xcb400d802b020e 0x89c010802302a2 0x83c21e847f007e) (w 0xc6a011c227087a 0xae2f086310cfa 0x2c10188d50d09 0x2e113843d002a)))) (q (q (q (w 0x3cc01ac01b09a9 0x92438d4037802a 0x5401b803984da 0xde011822708fe) (w 0xee13688330e35 0x89c21e847f002a 0x6541f040418046 0x1062021c43d07f6)) (q (w 0x9342ee404587ae 0x1fdc3d340478b8a 0x216c36780470e76 0x1ec14980ef09fa) (w 0x1824412885509aa 0xdc2be801b002a 0x14602080c90046 0xa5401487a70e75))) (q (q (w 0x3bc13b885b03e6 0x5401e8825008e 0xbdc06640478192 0x104023805080ab) (w 0x182401b80230afa 0x6ac1cc40478036 0x14621e820f0dfe 0x1cdc02483e90559)) (q (w 0x9e413a80530562 0x176417d82630093 0x140430486150d72 0x50c2ec40578642) (w 0x10f402b82a3065e 0x13f4367828b0bc6 0x1abc04440578642 0x12430a80430ef6)))))) (q (q (q (q (q (w 0xa7c17d832f056a 0x9d413c8057117a 0x1b3c27286e30516 0xa5419084fd0a02) (w 0x65c079858f0bb6 0x11c010847f0152 0x8c2f1860910ee 0x542db80290aea)) (q (w 0x5426a80c90036 0x542aa80390036 0xe6011822708fe 0x10407782510b51) (w 0x6c00a85b70072 0xe8412f834e8073 0x6c07784d48083 0x1542744049802a))) (q (q (w 0x5401a405580ce 0x168c02a8598806b 0x15407a87a080ab 0x15fa02ac197002a) (w 0x65c02a856f01ea 0x5400d8609104a 0x8c2be80c90072 0x104c02180350c2a)) (q (w 0x10201ac227006a 0x6141b3826b0252 0x89c23f80350216 0x15ca01ac0470042) (w 0x182401a805b049a 0x97a01ac0390036 0x6ac19683bd022e 0x11dc08382490d0a)))) (q (q (q (w 0x11fc03e80150742 0x6c1078035008e 0x83c0cc843d044e 0x5401a807d0a3a) (w 0x11c113843d08fe 0x160402d823e806b 0x11fc00580508083 0x8c010801b044e)) (q (w 0x16ba005c0350092 0x4c40ce40518826 0xa8c0998685024e 0x20c42e3405588fe) (w 0x216c12687a10b1a 0x1543c28081104a 0x42c02885af032e 0x6c113800b0086))) (q (q (w 0xe402380150042 0xe2005c0370092 0x8c01d800b049e 0x11fc113843d002a) (w 0x1a1400a87c88017 0x2c00d80210d1e 0x8a41de834a8047 0x61408580430832)) (q (w 0x8c3428015007e 0x1a3c0d3843d08ee 0x11fc005801b0042 0xde21e879e8047) (w 0xe0410780450731 0x10f423b8037081a 0x235421e847700c6 0x69c07d8685002a))))) (q (q (q (q (w 0x89c010868f04da 0x8c23f800b0036 0xee4114810a8047 0x12ca01bc47f030a) (w 0x174012829905ee 0x16bc2ad809305de 0xdc2ea86130c1a 0x10f430480810046)) (q (w 0x1a1400a85bd03c2 0x3ac07d80fd0192 0x84347826d034e 0x2c00d847f044e) (w 0x110c30a400b8f0a 0x8642984768037 0x312011c3e30c29 0x18da012c43707f6))) (q (q (w 0x183a01bc6430636 0x104430a403988b2 0xfe20786148077 0x1852021c40d0c29) (w 0x143430a40458e66 0x1263978614808f 0x1d4a028c3cb1005 0xf2c0db40558796)) (q (w 0x1760e0861480af 0x80a031c0dd0c29 0xf2c3cf40678796 0x1061e5804080db) (w 0x18aa012c0250c29 0x15a037c6430002 0x1a64032800103c6 0x2ec037870309fa)))) (q (q (q (w 0x1ce17082be80cb 0x541b780030785 0x5bc24483a302f6 0x1d608286f68007) (w 0x362003c17b000d 0x1792001c7850006 0x28a03dc5d90002 0x1f63c2803f0036)) (q (w 0x1862028c01500a1 0x144041c60b0002 0x1c7203ec78500fa 0x1342042c409062a) (w 0x1f5c38a4087802a 0x1864000863100e2 0x127c242884100e3 0xc7c27f85450a06))) (q (q (w 0x14405d816f00de 0x214077807701ca 0x324001878500fa 0x432a4089810e) (w 0x144044808b8c5e 0x22a028c78502de 0x13fc24f854500e2 0x2ec037831f0a06)) (q (w 0x3bc03b80e50192 0xc3c28085010e 0x1f4242884102de 0x14418a801b05ea) (w 0x10f400a806c8007 0x2b40394051844e 0x1c618a80f301d6 0x2b403884090589))))))) (q (q (q (q (q (q (w 0x430c805103fa 0x14600186c3062a 0x6c01280490145 0x8144248268804b) (w 0xb1401180b9015a 0x1e401280150d76 0x14401f83150036 0x2194001c16f0006)) (q (w 0x68406140238d06 0xe001800a804b 0xfe2ea800b1029 0xc62024c3530ee1) (w 0xa9402c405189a2 0x17bc26185d10aee 0x2c00788190b22 0x54304830f0626))) (q (q (w 0x16607580e5062a 0x2d405b80611155 0x93403d40718632 0x16403880738b7a) (w 0x5402880150626 0x95a02cc0f700a3 0x1642de85d301d2 0x14423a88650486)) (q (w 0x1a5418e804080a3 0xa04308404189da 0x20405386c280b3 0x1754005886480e3) (w 0x192005c5bd08b2 0x182032c0810122 0x541d4835100d2 0x19425c406981d6)))) (q (q (q (w 0x3ac0b78069080e 0x21c06480f301ca 0x144005817902f6 0x2e1d48159002a) (w 0x14611087810215 0x54028826109a1 0x19c057826c80a3 0x5423584650426)) (q (w 0x9a4231806680cb 0x9aa033c01504de 0x83410981a508c6 0x5340858067015e) (w 0x1941d483510222 0x2e363800b00a2 0x15c2028c075038d 0x134006406582de))) (q (q (w 0xe8c032400d8912 0xf418c800302f6 0x5c07c812c80cb 0x5ec244806502de) (w 0xf418c8003001a 0x2c40234017802a 0x1bbc028800b00ba 0x5bc01183a30292)) (q (w 0x2c00387a48017 0x3cc00b836f0d92 0xc64268800301de 0x541d1817b001a) (w 0x482003c03d0912 0x210401a80730122 0x29446e87fb007a 0x292005c015000e))))) (q (q (q (q (w 0x1cc189800d8bce 0x5e00a803d000e 0x1fec2b9824d0ae9 0x1464088094808f) (w 0x1b3c19786b90bb1 0x1c2419084fd0d1a 0xa54064824d0052 0x3cc41280ef10b6)) (q (w 0xf418a8477008e 0x1fec01a8489087a 0x5400380a511ba 0x26a014c0070b7a) (w 0xa423880211172 0x10f41138685062a 0xf42448017006a 0x2c3de88dd0ff6))) (q (q (w 0x5e00a8007014a 0x614342814300e5 0x1c00580a5002e 0x1352003c03d002a) (w 0x2e1888015001a 0x2c006c0230061 0x1ca005c00f0bd2 0x1b200bc0310046)) (q (w 0x2104077868511aa 0x10f4268800709aa 0x2c18c8017044e 0x2e18c800d002a) (w 0xc62006c015007e 0xd1a00bc0310286 0x101c03f808b0092 0x1cec31685290752)))) (q (q (q (w 0x9c02b8041006e 0x16c16782630056 0x1ec008806f0b4a 0x39403b801700e6) (w 0x32407780eb01e6 0x1824006831909a2 0x1c00a800b0062 0xdbc3ec805c8017)) (q (w 0x3241a383510256 0x10c1d480e501de 0x3cc005816f0c1a 0x1d8a006c01509a2) (w 0x442d2805b059e 0x50c316401180f6 0xc13b87ff0002 0x3600680230c12))) (q (q (w 0x6c00681bb0021 0xc07280eb0016 0x3bc00380f300ee 0x54011860909a2) (w 0x5426880f30c1a 0xe18c80510062 0x2e22c80078616 0xc6400185e709b1)) (q (w 0x34103860a801b 0x3b40b788710c22 0x183c00c86090076 0x102c30b801d0c1a) (w 0x136418c800b08e6 0x152006c0070006 0x64410281570096 0x5bc00081c90c32)))))) (q (q (q (q (q (w 0x3406086c30352 0xc64003800309b2 0xec238846508e6 0xa94305400d8816) (w 0x18440d488590a22 0x5bc086818d1126 0x73c0e686090c1e 0x1c00c800b001a)) (q (w 0x3600184d90632 0x182c1a186d90065 0x11442c8277066a 0x13c2d8860f0c22) (w 0x7a4086800309b2 0x2c00681c30632 0xa9408d86108023 0x183c0b7804504ee))) (q (q (w 0x4404086c30b62 0xc64003800b021a 0x4600184d9001a 0x183c02580090c25) (w 0x17f430b85b10f5e 0x3402780070016 0xc64017800309b2 0xc62004c0110396)) (q (w 0x460068009038a 0x21c40b780590a15 0x20436185b10c1e 0x2401d840b0022) (w 0x2c003800d00be 0x2618c800309b2 0x11401986d500e1 0x6fc21486c310d2)))) (q (q (q (w 0xc6400480a9009e 0x92005c00309b2 0xf3c002801300a6 0xa3407882b9027a) (w 0x137c38586a70a5e 0xa0419a84f509e6 0x15ec3088071054a 0xc64432800f0d86)) (q (w 0x5bc13b800309b2 0x1618c8009009a 0x14449803b0119 0xc2c18c80030016) (w 0xe400340058006 0x13644208609000a 0x23a002c0090006 0x108c03185370a1e))) (q (q (w 0x240e9831906aa 0x2e03582d1000a 0xc64001885909b1 0x7bc05f400d800a) (w 0x1864005822b0c2e 0x184422c80010c1e 0x184c2bd860b02de 0x13410a82130096)) (q (w 0x1c00283190012 0x10f40414001801a 0x618c800d0002 0xa0414783c50325) (w 0x1454270828d0282 0x183c13b83350686 0x22c0858201028a 0x854106843d035a))))) (q (q (w 0xb40a9814d1026 0x45403081e9003e 0x13400184d91082 0x6e4094810d00d6) (w 0x2400081bf00c6 0x600380050632 0x80030d8d 0x0)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2071 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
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
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h31 h55 h59 h61 h67 h85 h95 h97 h101 h103 h105
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := posOk (f:=f) (i:=97) ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mpr h97)
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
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
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R u97 Z3990 97)
  have u81 := (R u97 Z3992 97)
  have u39 := (R (R u97 Z4080 97) u103 103)
  have u50 := (R u97 Z4089 97)
  have u114 := (R u97 Z4090 97)
  have u99 := (R u98 (R u97 (R u65 Z1689 65) 97) 98)
  have u113 := (R u98 (R u97 (R u65 Z1695 65) 97) 98)
  have good : Claims4 f s1871527 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1446,(R (R Z3016 u106 106) u114 114),Z4070⟩,⟨Z618,(R u39 Z1866 39),(R u127 Z3295 127),Z618⟩,⟨Z825,Z2343,Z3760,Z825⟩,⟨Z1223,(R (R (R Z2752 u85 85) u101 101) u113 113),Z3931,Z1223⟩⟩,⟨⟨(R u39 Z304 39),Z1527,(R (R Z3094 u59 59) u64 64),Z4119⟩,⟨Z703,Z2071,Z3339,Z703⟩,⟨(R u18 Z981 18),(R (R Z2460 u47 47) u64 64),Z3827,(R u18 Z981 18)⟩,⟨(R u18 Z1297 18),(R u127 Z2837 127),Z3957,(R u18 Z1297 18)⟩⟩,⟨⟨(R u1 Z417 1),(R u63 (R u31 Z1560 31) 63),(R u127 Z3162 127),Z4139⟩,⟨(R Z773 u95 95),(R Z2219 u105 105),Z3524,(R Z773 u95 95)⟩,⟨(R u82 Z1114 82),(R (R Z2619 u55 55) u59 59),Z3868,(R u82 Z1114 82)⟩,⟨Z1376,Z2906,Z4024,Z1376⟩⟩,⟨⟨Z545,Z1646,Z3229,Z4167⟩,⟨Z804,(R (R Z2275 u100 100) u106 106),Z3686,Z804⟩,⟨Z1192,(R Z2671 u50 50),Z3909,Z1192⟩,⟨Z1421,(R (R Z2963 u105 105) u113 113),Z4046,Z1421⟩⟩⟩,⟨⟨⟨Z146,Z1483,(R u127 Z3050 127),(R u97 Z4082 97)⟩,⟨Z628,(R (R (R u39 Z1982 39) u47 47) u55 55),(R u127 Z3299 127),Z628⟩,⟨(R u82 Z910 82),(R (R Z2377 u102 102) u106 106),Z3764,(R u82 Z910 82)⟩,⟨Z1231,Z2762,Z3938,Z1231⟩⟩,⟨⟨(R u39 Z310 39),Z1533,Z3112,Z4123⟩,⟨Z724,Z2083,Z3399,Z724⟩,⟨(R u82 Z998 82),Z2472,Z3831,(R u82 Z998 82)⟩,⟨(R u82 Z1322 82),(R u127 Z2850 127),Z3964,(R u82 Z1322 82)⟩⟩,⟨⟨Z472,(R u63 (R u31 Z1568 31) 63),(R u127 Z3166 127),Z4155⟩,⟨Z777,Z2224,Z3560,Z777⟩,⟨Z1129,(R Z2642 u113 113),Z3876,Z1129⟩,⟨(R Z1388 u95 95),Z2911,Z4030,(R Z1388 u95 95)⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),(R Z1653 u95 95),(R u127 Z3251 127),(R (R Z562 u67 67) u73 73)⟩,⟨Z808,(R (R Z2300 u47 47) u61 61),Z3719,Z808⟩,⟨Z1202,Z2682,Z3915,Z1202⟩,⟨Z1426,Z2968,(R u97 Z4052 97),Z1426⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z1496 u95 95),(R u127 Z3057 127),(R u97 Z4094 97)⟩,⟨Z660,(R u39 Z2013 39),Z3319,Z660⟩,⟨Z950,(R u127 Z2420 127),Z3786,Z950⟩,⟨Z1262,Z2781,Z3945,Z1262⟩⟩,⟨⟨(R (R (R Z348 u67 67) u69 69) u103 103),Z1539,Z3119,Z4129⟩,⟨Z754,Z2185,Z3458,Z754⟩,⟨(R u82 Z1009 82),Z2485,Z3840,(R u82 Z1009 82)⟩,⟨(R u82 Z1331 82),(R (R Z2880 u55 55) u64 64),Z3972,(R u82 Z1331 82)⟩⟩,⟨⟨Z515,(R u63 (R u31 Z1573 31) 63),(R (R Z3200 u61 61) u64 64),Z4159⟩,⟨Z788,Z2233,Z3620,Z788⟩,⟨Z1165,(R (R Z2646 u99 99) u113 113),Z3896,Z1165⟩,⟨(R Z1393 u95 95),(R (R Z2934 u59 59) u61 61),Z4034,(R Z1393 u95 95)⟩⟩,⟨⟨Z588,(R Z1657 u95 95),(R u127 Z3257 127),Z588⟩,⟨Z812,(R (R Z2324 u101 101) u105 105),Z3735,Z812⟩,⟨Z1212,(R (R Z2699 u100 100) u114 114),Z3919,Z1212⟩,⟨Z1430,Z2978,Z4059,Z1430⟩⟩⟩,⟨⟨⟨Z261,Z1510,Z3068,(R u97 Z4102 97)⟩,⟨Z677,Z2031,Z3327,Z677⟩,⟨(R (R Z966 u67 67) u81 81),(R (R Z2456 u47 47) u64 64),Z3801,(R (R Z966 u67 67) u81 81)⟩,⟨(R (R Z1285 u73 73) u81 81),(R (R Z2802 u102 102) u114 114),Z3951,(R (R Z1285 u73 73) u81 81)⟩⟩,⟨⟨Z381,Z1549,(R u127 Z3152 127),Z4135⟩,⟨Z761,(R (R Z2196 u47 47) u59 59),Z3489,Z761⟩,⟨(R u18 Z1081 18),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3859,(R u18 Z1081 18)⟩,⟨Z1369,Z2889,Z4018,Z1369⟩⟩,⟨⟨Z521,(R Z1632 u64 64),Z3222,Z4163⟩,⟨Z793,Z2255,Z3680,Z793⟩,⟨(R (R Z1179 u85 85) u95 95),Z2654,Z3903,(R (R Z1179 u85 85) u95 95)⟩,⟨Z1402,Z2945,Z4040,Z1402⟩⟩,⟨⟨Z612,(R u39 Z1764 39),(R u127 Z3291 127),Z612⟩,⟨Z819,Z2332,Z3741,Z819⟩,⟨Z1216,(R (R Z2726 u55 55) u61 61),Z3925,Z1216⟩,⟨Z1438,Z2995,Z4063,Z1438⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1447,(R (R Z3017 u106 106) u114 114),Z4073⟩,⟨Z622,(R u39 Z1867 39),(R u127 Z3296 127),Z622⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2345,Z3761,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1225,Z2753,Z3935,Z1225⟩⟩,⟨⟨(R u39 Z307 39),Z1528,(R (R Z3096 u59 59) u64 64),Z4120⟩,⟨Z707,Z2074,Z3341,Z707⟩,⟨(R u18 Z983 18),(R Z2461 u64 64),Z3828,(R u18 Z983 18)⟩,⟨(R u18 Z1303 18),(R u127 Z2841 127),Z3959,(R u18 Z1303 18)⟩⟩,⟨⟨(R u1 Z424 1),(R u63 (R u31 Z1562 31) 63),(R u127 Z3163 127),Z4140⟩,⟨(R Z774 u95 95),(R Z2221 u99 99),Z3546,(R Z774 u95 95)⟩,⟨(R u82 Z1115 82),(R (R Z2620 u55 55) u59 59),Z3873,(R u82 Z1115 82)⟩,⟨Z1381,Z2907,Z4025,Z1381⟩⟩,⟨⟨Z548,Z1649,(R u127 Z3248 127),Z548⟩,⟨Z805,Z2276,Z3710,Z805⟩,⟨Z1198,(R Z2673 u50 50),Z3912,Z1198⟩,⟨Z1423,(R (R Z2964 u105 105) u113 113),Z4048,Z1423⟩⟩⟩,⟨⟨⟨Z158,Z1492,(R u127 Z3051 127),(R u97 Z4084 97)⟩,⟨Z639,(R (R (R u39 Z1983 39) u47 47) u55 55),(R u127 Z3300 127),Z639⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R Z2380 u102 102) u106 106),Z3765,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1234,Z2767,Z3939,Z1234⟩⟩,⟨⟨Z321,Z1535,Z3113,Z4124⟩,⟨(R Z746 u47 47),(R u34 Z2125 34),Z3436,(R Z746 u47 47)⟩,⟨(R u82 Z1000 82),Z2474,Z3833,(R u82 Z1000 82)⟩,⟨(R u82 Z1323 82),(R Z2855 u103 103),Z3965,(R u82 Z1323 82)⟩⟩,⟨⟨(R (R (R Z509 u66 66) u73 73) u106 106),(R u63 (R u31 Z1569 31) 63),Z3177,Z4156⟩,⟨Z781,Z2228,Z3610,Z781⟩,⟨Z1132,(R (R Z2643 u99 99) u113 113),Z3877,Z1132⟩,⟨(R Z1389 u95 95),Z2912,Z4031,(R Z1389 u95 95)⟩⟩,⟨⟨Z565,(R Z1654 u95 95),(R u127 Z3253 127),Z565⟩,⟨Z809,(R (R Z2302 u47 47) u61 61),Z3721,Z809⟩,⟨Z1203,Z2691,Z3916,Z1203⟩,⟨Z1427,Z2969,Z4054,Z1427⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z1497 u85 85) u95 95),(R u127 Z3061 127),(R u97 Z4096 97)⟩,⟨(R (R Z666 u69 69) u73 73),(R u39 Z2019 39),Z3321,(R (R Z666 u69 69) u73 73)⟩,⟨Z952,(R u127 Z2424 127),Z3789,Z952⟩,⟨Z1265,Z2788,Z3946,Z1265⟩⟩,⟨⟨(R (R (R Z349 u67 67) u69 69) u103 103),Z1540,Z3120,Z4130⟩,⟨Z755,(R (R Z2191 u47 47) u59 59),Z3460,Z755⟩,⟨(R u82 Z1011 82),Z2486,Z3849,(R u82 Z1011 82)⟩,⟨(R u82 Z1332 82),(R (R Z2881 u55 55) u64 64),Z3979,(R u82 Z1332 82)⟩⟩,⟨⟨Z516,(R u31 Z1574 31),(R (R Z3201 u61 61) u64 64),Z4160⟩,⟨Z789,Z2236,Z3632,Z789⟩,⟨Z1174,Z2647,Z3900,Z1174⟩,⟨Z1394,(R (R Z2935 u59 59) u61 61),Z4035,Z1394⟩⟩,⟨⟨Z590,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u127 Z3258 127),Z590⟩,⟨Z813,(R Z2325 u105 105),Z3737,Z813⟩,⟨Z1213,Z2700,Z3922,Z1213⟩,⟨Z1432,Z2984,Z4060,Z1432⟩⟩⟩,⟨⟨⟨Z262,Z1516,Z3071,Z4114⟩,⟨Z694,(R (R (R Z2059 u100 100) u102 102) u103 103),Z3328,Z694⟩,⟨(R (R Z967 u67 67) u81 81),(R Z2457 u47 47),Z3806,(R (R Z967 u67 67) u81 81)⟩,⟨(R (R Z1286 u73 73) u81 81),(R (R Z2804 u102 102) u114 114),Z3952,(R (R Z1286 u73 73) u81 81)⟩⟩,⟨⟨Z382,Z1550,(R u127 Z3153 127),Z4136⟩,⟨Z765,Z2203,Z3495,Z765⟩,⟨(R u18 Z1083 18),Z2597,Z3860,(R u18 Z1083 18)⟩,⟨Z1370,Z2895,Z4019,Z1370⟩⟩,⟨⟨Z522,Z1643,Z3225,Z4164⟩,⟨Z795,Z2268,Z3682,Z795⟩,⟨(R Z1180 u95 95),Z2664,(R u97 Z3905 97),(R Z1180 u95 95)⟩,⟨Z1404,(R (R Z2959 u105 105) u113 113),Z4041,Z1404⟩⟩,⟨⟨Z613,(R u34 Z1802 34),(R u127 Z3292 127),Z613⟩,⟨Z820,Z2333,Z3756,Z820⟩,⟨Z1217,(R (R Z2747 u101 101) u113 113),(R u97 Z3927 97),Z1217⟩,⟨Z1439,Z2998,Z4064,Z1439⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z1479,(R u127 Z3045 127),Z4076⟩,⟨Z625,Z1929,(R u127 Z3297 127),Z625⟩,⟨(R u82 Z906 82),Z2358,Z3762,(R u82 Z906 82)⟩,⟨Z1226,Z2755,Z3936,Z1226⟩⟩,⟨⟨Z308,Z1529,Z3101,Z4121⟩,⟨Z712,Z2076,Z3384,Z712⟩,⟨(R u18 Z985 18),Z2463,Z3829,(R u18 Z985 18)⟩,⟨(R u82 Z1316 82),(R u127 Z2843 127),Z3960,(R u82 Z1316 82)⟩⟩,⟨⟨Z460,(R u63 (R u31 Z1563 31) 63),(R u127 Z3164 127),Z4153⟩,⟨(R Z775 u95 95),(R (R Z2222 u99 99) u105 105),Z3553,(R Z775 u95 95)⟩,⟨(R u82 Z1120 82),Z2627,Z3874,(R u82 Z1120 82)⟩,⟨Z1383,Z2909,Z4028,Z1383⟩⟩,⟨⟨Z557,Z1650,(R u127 Z3249 127),Z557⟩,⟨Z806,(R (R Z2297 u47 47) u61 61),Z3716,Z806⟩,⟨Z1199,Z2678,Z3913,Z1199⟩,⟨Z1424,Z2965,Z4049,Z1424⟩⟩⟩,⟨⟨⟨Z159,(R (R Z1494 u85 85) u95 95),(R u127 Z3055 127),(R u97 Z4086 97)⟩,⟨Z647,(R (R (R u39 Z1984 39) u47 47) u55 55),Z3317,Z647⟩,⟨Z917,(R (R Z2381 u102 102) u106 106),Z3774,Z917⟩,⟨Z1235,Z2768,Z3943,Z1235⟩⟩,⟨⟨Z334,Z1536,Z3117,Z4127⟩,⟨Z751,Z2140,Z3439,Z751⟩,⟨(R u82 Z1007 82),Z2476,Z3835,(R u82 Z1007 82)⟩,⟨(R u82 Z1325 82),Z2859,Z3966,(R u82 Z1325 82)⟩⟩,⟨⟨(R (R (R Z510 u66 66) u73 73) u106 106),(R u63 (R u31 Z1571 31) 63),(R (R Z3198 u61 61) u64 64),Z4157⟩,⟨Z786,Z2229,Z3613,Z786⟩,⟨Z1161,(R (R Z2644 u99 99) u113 113),Z3881,Z1161⟩,⟨(R Z1390 u95 95),Z2920,Z4032,(R Z1390 u95 95)⟩⟩,⟨⟨Z586,(R Z1655 u95 95),(R u127 Z3254 127),Z586⟩,⟨Z810,Z2312,Z3722,Z810⟩,⟨Z1210,(R (R Z2696 u100 100) u114 114),Z3917,Z1210⟩,⟨Z1428,Z2971,Z4055,Z1428⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R Z1499 u85 85) u95 95),(R u127 Z3062 127),(R u97 Z4098 97)⟩,⟨(R (R Z669 u69 69) u73 73),(R u39 Z2020 39),Z3323,(R (R Z669 u69 69) u73 73)⟩,⟨Z961,(R u127 Z2427 127),Z3791,Z961⟩,⟨Z1268,Z2794,(R u97 Z3948 97),Z1268⟩⟩,⟨⟨Z353,Z1541,Z3122,Z4131⟩,⟨Z757,(R (R Z2193 u47 47) u59 59),Z3463,Z757⟩,⟨(R Z1044 u17 17),Z2499,Z3854,(R Z1044 u17 17)⟩,⟨Z1341,(R (R Z2883 u55 55) u64 64),Z3980,Z1341⟩⟩,⟨⟨Z519,Z1606,Z3209,Z4161⟩,⟨Z790,Z2241,Z3641,Z790⟩,⟨(R (R Z1176 u85 85) u95 95),Z2652,Z3901,(R (R Z1176 u85 85) u95 95)⟩,⟨Z1397,(R (R Z2938 u59 59) u61 61),(R u97 Z4037 97),Z1397⟩⟩,⟨⟨Z591,(R u39 Z1751 39),(R u127 Z3260 127),Z591⟩,⟨Z815,(R (R Z2328 u101 101) u105 105),Z3738,Z815⟩,⟨Z1214,(R (R Z2721 u55 55) u61 61),Z3923,Z1214⟩,⟨Z1433,(R Z2989 u50 50),Z4061,Z1433⟩⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u69 69) u102 102),Z1519,Z3086,Z4115⟩,⟨Z697,(R (R (R Z2060 u100 100) u102 102) u103 103),Z3333,Z697⟩,⟨Z970,(R (R Z2458 u47 47) u64 64),Z3823,Z970⟩,⟨Z1288,(R (R Z2805 u102 102) u114 114),Z3955,Z1288⟩⟩,⟨⟨Z388,Z1551,(R u127 Z3154 127),Z4137⟩,⟨Z768,(R (R Z2217 u99 99) u105 105),Z3496,Z768⟩,⟨(R u18 Z1089 18),(R (R Z2615 u55 55) u59 59),Z3861,(R u18 Z1089 18)⟩,⟨Z1371,Z2898,(R u97 Z4021 97),Z1371⟩⟩,⟨⟨Z531,Z1644,Z3226,Z4165⟩,⟨Z796,(R (R Z2271 u100 100) u106 106),Z3683,Z796⟩,⟨(R (R Z1181 u85 85) u95 95),Z2665,Z3907,(R (R Z1181 u85 85) u95 95)⟩,⟨Z1413,(R Z2960 u113 113),Z4044,Z1413⟩⟩,⟨⟨Z614,(R u34 Z1815 34),(R u127 Z3293 127),Z614⟩,⟨Z822,Z2339,Z3758,Z822⟩,⟨Z1218,(R (R Z2748 u85 85) u113 113),Z3929,Z1218⟩,⟨Z1443,Z3004,(R u97 Z4066 97),Z1443⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z1480,(R u127 Z3049 127),Z4077⟩,⟨Z627,(R (R (R u39 Z1979 39) u47 47) u55 55),(R u127 Z3298 127),Z627⟩,⟨(R u82 Z907 82),Z2371,Z3763,(R u82 Z907 82)⟩,⟨Z1228,Z2761,Z3937,Z1228⟩⟩,⟨⟨(R u39 Z309 39),Z1530,Z3106,Z4122⟩,⟨Z718,Z2077,Z3390,Z718⟩,⟨(R u82 Z997 82),Z2465,Z3830,(R u82 Z997 82)⟩,⟨(R u82 Z1319 82),(R u127 Z2847 127),Z3963,(R u82 Z1319 82)⟩⟩,⟨⟨Z471,(R u63 (R u31 Z1566 31) 63),(R u127 Z3165 127),Z4154⟩,⟨(R Z776 u95 95),Z2223,Z3559,(R Z776 u95 95)⟩,⟨(R Z1126 u85 85),(R (R Z2641 u99 99) u113 113),Z3875,(R Z1126 u85 85)⟩,⟨Z1387,Z2910,Z4029,Z1387⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z1652,(R u127 Z3250 127),(R (R Z560 u67 67) u73 73)⟩,⟨Z807,(R (R Z2299 u47 47) u61 61),Z3718,Z807⟩,⟨Z1201,Z2680,Z3914,Z1201⟩,⟨Z1425,Z2966,Z4050,Z1425⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u100 100),(R (R Z1495 u85 85) u95 95),(R u127 Z3056 127),(R u97 Z4092 97)⟩,⟨Z654,Z2011,Z3318,Z654⟩,⟨Z948,(R u127 Z2418 127),Z3784,Z948⟩,⟨(R Z1256 u17 17),Z2773,Z3944,(R Z1256 u17 17)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z1538,Z3118,Z4128⟩,⟨Z752,Z2170,Z3445,Z752⟩,⟨(R u82 Z1008 82),Z2484,Z3837,(R u82 Z1008 82)⟩,⟨(R u82 Z1329 82),Z2872,(R u97 Z3968 97),(R u82 Z1329 82)⟩⟩,⟨⟨Z512,(R u63 (R u31 Z1572 31) 63),(R (R Z3199 u61 61) u64 64),Z4158⟩,⟨Z787,Z2230,Z3619,Z787⟩,⟨Z1162,(R Z2645 u99 99),Z3895,Z1162⟩,⟨(R Z1392 u95 95),(R (R Z2933 u59 59) u61 61),Z4033,(R Z1392 u95 95)⟩⟩,⟨⟨Z587,(R Z1656 u95 95),(R u127 Z3255 127),Z587⟩,⟨Z811,(R (R Z2323 u101 101) u105 105),Z3733,Z811⟩,⟨Z1211,(R (R Z2697 u100 100) u114 114),Z3918,Z1211⟩,⟨Z1429,Z2977,Z4056,Z1429⟩⟩⟩,⟨⟨⟨Z249,Z1500,(R u127 Z3063 127),(R u97 Z4100 97)⟩,⟨Z671,(R u39 Z2021 39),Z3325,Z671⟩,⟨(R (R Z964 u67 67) u81 81),Z2435,Z3794,(R (R Z964 u67 67) u81 81)⟩,⟨Z1274,(R (R Z2800 u102 102) u114 114),Z3950,Z1274⟩⟩,⟨⟨Z378,Z1542,(R u127 Z3151 127),Z4132⟩,⟨Z759,(R (R Z2195 u47 47) u59 59),Z3488,Z759⟩,⟨(R u18 Z1077 18),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3858,(R u18 Z1077 18)⟩,⟨(R u31 Z1342 31),(R (R Z2884 u55 55) u64 64),Z4017,(R u31 Z1342 31)⟩⟩,⟨⟨Z520,(R u31 Z1607 31),Z3210,Z4162⟩,⟨Z792,Z2242,Z3675,Z792⟩,⟨(R (R Z1177 u85 85) u95 95),Z2653,Z3902,(R (R Z1177 u85 85) u95 95)⟩,⟨Z1401,Z2942,Z4039,Z1401⟩⟩,⟨⟨Z598,(R u39 Z1763 39),(R u127 (R Z3263 u95 95) 127),Z598⟩,⟨Z817,Z2329,Z3739,Z817⟩,⟨Z1215,(R (R Z2724 u55 55) u61 61),Z3924,Z1215⟩,⟨Z1437,Z2992,Z4062,Z1437⟩⟩⟩,⟨⟨⟨Z300,Z1520,(R (R Z3092 u59 59) u64 64),Z4118⟩,⟨Z701,Z2065,Z3335,Z701⟩,⟨(R u18 Z972 18),(R (R Z2459 u47 47) u64 64),Z3826,(R u18 Z972 18)⟩,⟨(R u18 Z1290 18),(R u127 Z2834 127),Z3956,(R u18 Z1290 18)⟩⟩,⟨⟨Z394,(R u63 (R u31 Z1557 31) 63),(R u127 Z3161 127),Z4138⟩,⟨(R Z771 u95 95),(R (R Z2218 u99 99) u105 105),Z3517,(R Z771 u95 95)⟩,⟨(R u82 Z1113 82),(R (R Z2616 u55 55) u59 59),Z3866,(R u82 Z1113 82)⟩,⟨Z1375,Z2901,Z4023,Z1375⟩⟩,⟨⟨Z544,Z1645,Z3227,Z4166⟩,⟨Z797,(R (R Z2273 u100 100) u106 106),Z3684,Z797⟩,⟨Z1182,Z2666,Z3908,Z1182⟩,⟨Z1414,(R Z2961 u105 105),Z4045,Z1414⟩⟩,⟨⟨Z616,(R u39 Z1854 39),(R u127 Z3294 127),Z616⟩,⟨Z823,Z2341,Z3759,Z823⟩,⟨Z1222,(R (R (R Z2751 u85 85) u101 101) u113 113),Z3930,Z1222⟩,⟨Z1444,(R (R Z3015 u106 106) u114 114),Z4068,Z1444⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
