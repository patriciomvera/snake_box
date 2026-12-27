import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s2394391 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 864779649745617040) (lf 7047028807) (lf 13872528070710125199448)) (node (lf 25840603750411) (lf 15906250925) (lf 5436465169) (lf 3522863)) (node (lf 99516339626131) (lf 4094074901) (lf 972895731106496662) (lf 3244397)) (node (lf 10404098780955983101962) (lf 35738221912093) (lf 62129454243881) (lf 1294366))) (node (node (lf 10134610055) (lf 100616656707719) (lf 1663051) (lf 1941725)) (node (lf 113810124955787) (lf 96768768688270) (lf 941365585509941392) (lf 3473729)) (node (lf 47830836371475) (lf 11437233557518980268054) (lf 136903762043093) (lf 3252619)) (node (lf 1302559) (lf 1581121) (lf 1117024664621220008) (lf 131953610063926))) (node (node (lf 900812294115631238) (lf 11879653543) (lf 7315529805) (lf 3293443)) (node (lf 114909770817679) (lf 106114751783085) (lf 1744981) (lf 3457359)) (node (lf 118208171532435) (lf 66524816023607) (lf 190221015138330) (lf 85771570872336)) (node (lf 18144022470681) (lf 869298094524989600) (lf 131957301805228) (lf 136353267253326))) (node (node (lf 13624369291) (lf 11544125578) (lf 1504246261309063238) (lf 3522841)) (node (lf 5570453523) (lf 7084346957107568115856) (lf 16443416725) (lf 3440993)) (node (lf 119309428072601) (lf 101717107875993) (lf 1585337443753263136) (lf 113259898847256)) (node (lf 35736342700049) (lf 12027736550504451858438) (lf 132506722107568) (lf 35736342700049)))) (node (node (node (lf 9799024774) (lf 160532187676712) (lf 5973286921) (lf 136905641238745)) (node (lf 43433863667727) (lf 8707709976289488486540) (lf 7583965257) (lf 3359031)) (node (lf 954848893111279762) (lf 16443154611) (lf 5973401685) (lf 3375473)) (node (lf 86871888846986) (lf 106115557073053) (lf 66528037642281) (lf 126454441230366))) (node (node (lf 13355901063) (lf 127005338427527) (lf 647243) (lf 25636634686)) (node (lf 113811198697607) (lf 35737416622125) (lf 1728595) (lf 3178821)) (node (lf 47832447049751) (lf 101717107859607) (lf 136903762043033) (lf 3506553)) (node (lf 10551816850933027127318) (lf 96718788228421268288176160) (lf 199018853187626) (lf 1753174))) (node (node (lf 5033287691) (lf 12416589993) (lf 15906480331) (lf 3482023)) (node (lf 114909770817673) (lf 97318524493969) (lf 6241853525) (lf 3359063)) (node (lf 118209782210711) (lf 66524279119897) (lf 761885) (lf 1179664)) (node (lf 18144022437905) (lf 1745101) (lf 62129454063665) (lf 131956831289446))) (node (node (lf 95117487743115) (lf 4094009387) (lf 114912858300615) (lf 3473695)) (node (lf 14161191059) (lf 1466419) (lf 48934106488855) (lf 3539297)) (node (lf 7969822190145161576596) (lf 136902151184565) (lf 57731273252903) (lf 136349643374616)) (node (lf 88521357631641) (lf 127008023060679) (lf 203417436569650) (lf 88521357631641)))) (node (node (node (lf 1543626759) (lf 12081004712) (lf 13490512009) (lf 136905574121688)) (node (lf 96216999387275) (lf 11142112670088899674126) (lf 132505178595533) (lf 3522871)) (node (lf 17044108140563) (lf 16443220149) (lf 5973401625) (lf 3539313)) (node (lf 51129237069845) (lf 12684992669) (lf 132506789404873) (lf 1425454))) (node (node (lf 22541666230281) (lf 1035927981128999046) (lf 113813212455051) (lf 1056881)) (node (lf 7600842271574514024582) (lf 62125695688721) (lf 712787) (lf 3293509)) (node (lf 118207768879251) (lf 101167352135830) (lf 977398781112287384) (lf 3359103)) (node (lf 88521357615247) (lf 106115557171361) (lf 7584194637) (lf 113262583201856))) (node (node (lf 9597722763) (lf 15637881001) (lf 14027432077) (lf 3227913)) (node (lf 7674638247921714299016) (lf 132503030849681) (lf 14564368595) (lf 3490135)) (node (lf 7896026202252887867526) (lf 66524279021593) (lf 14832738461) (lf 126453501706256)) (node (lf 2214846481) (lf 56630151028807) (lf 13577380161131920359472) (lf 2214846481))) (node (node (lf 112711552868493) (lf 7315267629) (lf 936862535504150670) (lf 3195173)) (node (lf 12013756563) (lf 1378131176279400466) (lf 1540279456911376406) (lf 3506535)) (node (lf 1269787) (lf 136902151184537) (lf 1612345298024710182) (lf 105563585773596)) (node (lf 106113677910169) (lf 127007486173319) (lf 8121131093) (lf 106113677910169)))) (node (node (node (lf 4764917767) (lf 56628540203047) (lf 15638143177) (lf 136904768684216)) (node (lf 96217938927759) (lf 97318524477583) (lf 132505178595473) (lf 3162431)) (node (lf 30238247673863) (lf 34638441930791) (lf 5973385241) (lf 3473779)) (node (lf 8117414157133615939732) (lf 4228309039) (lf 136905372803273) (lf 105565330604086))) (node (node (lf 84122371432583) (lf 3825606697) (lf 5436448843) (lf 3187075)) (node (lf 88520417992841) (lf 35737416572945) (lf 14363033811) (lf 3342663)) (node (lf 100615582834823) (lf 1515577) (lf 5570650139) (lf 3473791)) (node (lf 87971601793166) (lf 106115490054320) (lf 16175177933) (lf 136352327729216))) (node (node (lf 10403045515) (lf 3154468875) (lf 8707854109071898132620) (lf 3490065)) (node (lf 1812111379) (lf 106114751733905) (lf 14832836821) (lf 3473755)) (node (lf 84628054252200188107210760) (lf 136901614297269) (lf 5973352481) (lf 86871619387416)) (node (lf 2214830105) (lf 56630151012359) (lf 132506789224625) (lf 2214830105))) (node (node (lf 1171471) (lf 11611234445) (lf 1712209) (lf 3162411)) (node (lf 15944596496403) (lf 1482805) (lf 119311441649815) (lf 3441003)) (node (lf 1946378259) (lf 9150418326558640242840) (lf 127558852591782) (lf 131951865233436)) (node (lf 106113677893777) (lf 1035945575462789254) (lf 16712114357) (lf 106113677893777))))) (node (node (node (node (lf 1138823) (lf 864779649611399312) (lf 5973352521) (lf 13872528070710125199416)) (node (lf 43432789794827) (lf 12684992653) (lf 62127843434513) (lf 3277107)) (node (lf 99516339658901) (lf 12416622771) (lf 118761685827734) (lf 3309933)) (node (lf 87421711769747) (lf 1423171020843745308) (lf 66527500755017) (lf 105563719991326))) (node (node (lf 11208351879) (lf 127005875314855) (lf 5302231115) (lf 1941693)) (node (lf 113811198697611) (lf 96768768655502) (lf 1080978823360118928) (lf 3506497)) (node (lf 47832446984211) (lf 11437260579666835849238) (lf 119311441764505) (lf 3375481)) (node (lf 18144022454287) (lf 35738221944865) (lf 7315677227) (lf 136351656640566))) (node (node (lf 900812294652502150) (lf 12416524455) (lf 7315628109) (lf 3326211)) (node (lf 88520417976457) (lf 97318524526737) (lf 5973385299) (lf 3490127)) (node (lf 118209782145171) (lf 66524279136281) (lf 1810525) (lf 86871082516496)) (node (lf 18144022470673) (lf 178126521466952) (lf 1974385) (lf 126458199326806))) (node (node (lf 13624500363) (lf 11678343306) (lf 1504246261309063182) (lf 3277083)) (node (lf 10134659219) (lf 8855301943827497320616) (lf 9003002018649834406036) (lf 3473761)) (node (lf 119309428007049) (lf 136901614297257) (lf 1585337443484827680) (lf 117657945423896)) (node (lf 2214797329) (lf 118211393167559) (lf 1085497268139327664) (lf 2214797329)))) (node (node (node (lf 1105927) (lf 1417385) (lf 14027399367) (lf 136905641238713)) (node (lf 81605370651179753903570950) (lf 1433647) (lf 5436416017) (lf 3424567)) (node (lf 954862087250813074) (lf 12685090997) (lf 66526426882133) (lf 3457393)) (node (lf 85772310036618) (lf 12953559213) (lf 13282196222757367775272) (lf 131951999451166))) (node (node (lf 13356032135) (lf 127005875298439) (lf 5302214667) (lf 8658034801)) (node (lf 113811198828687) (lf 35737416622121) (lf 5839167571) (lf 3195205)) (node (lf 47832446984199) (lf 100617327796375) (lf 136903762026649) (lf 3187075)) (node (lf 10551816850933027127310) (lf 96718788228421268019740704) (lf 199018852991018) (lf 1884262))) (node (node (lf 2885902347) (lf 11879653513) (lf 13758980237) (lf 3514795)) (node (lf 114910844690577) (lf 132503030849705) (lf 7852466261) (lf 3408215)) (node (lf 118209782145159) (lf 35737953443865) (lf 6241820701) (lf 105562780467216)) (node (lf 35736342749209) (lf 14228750536) (lf 13577380161132188991568) (lf 136354877866086))) (node (node (lf 95118293049483) (lf 3020251149) (lf 114912858267791) (lf 3490079)) (node (lf 10403111059) (lf 3691421747) (lf 47834326425623) (lf 3359079)) (node (lf 7969822186296669536392) (lf 136901614280857) (lf 1612345848116297798) (lf 86871887822876)) (node (lf 88521357631633) (lf 118210990497927) (lf 203417436438578) (lf 88521357631633)))) (node (node (node (lf 2617368583) (lf 1368103) (lf 14564335817) (lf 136905574121656)) (node (lf 113809185431691) (lf 11142112670088899641358) (lf 114912858316945) (lf 3211577)) (node (lf 17044108140551) (lf 9002857885867424759956) (lf 66526426882121) (lf 3359091)) (node (lf 121506572230805) (lf 4362592311) (lf 132506789404841) (lf 105564793733166))) (node (node (lf 40133852274697) (lf 1035927981531652230) (lf 13826097355) (lf 8657969217)) (node (lf 1187857) (lf 35737416605713) (lf 5839151123) (lf 3342661)) (node (lf 87421443301511) (lf 828762948696850582) (lf 1117012018828214424) (lf 3383707)) (node (lf 88521357582479) (lf 106115557105825) (lf 7584194605) (lf 117660629778496))) (node (node (lf 10403029131) (lf 15637749897) (lf 15906611405) (lf 3293449)) (node (lf 7674638256168252850316) (lf 106114751766673) (lf 14832804051) (lf 3539287)) (node (lf 7896026205551422750854) (lf 94300641405253634983526424) (lf 121510263619740) (lf 131951059927056)) (node (lf 4362346527) (lf 56630687899719) (lf 132507057856721) (lf 4362346527))) (node (node (lf 112711552966797) (lf 7315365933) (lf 114363102478478) (lf 3260709)) (node (lf 14161240211) (lf 100617462112403) (lf 1540278906820018198) (lf 3342697)) (node (lf 17044376608787) (lf 136901614182553) (lf 128108608413863) (lf 113260167282716)) (node (lf 106113677910161) (lf 127008023044231) (lf 8121131061) (lf 106113677910161)))) (node (node (node (lf 4765048839) (lf 56628003266567) (lf 14564270217) (lf 2007277)) (node (lf 113810124972175) (lf 96218744414351) (lf 132505178579089) (lf 3350935)) (node (lf 47830433718279) (lf 30239992635415) (lf 8120901705) (lf 3506547)) (node (lf 8117414157133615939724) (lf 4228309023) (lf 136905372803241) (lf 113261912113206))) (node (node (lf 92919001325703) (lf 3288670217) (lf 6241755211) (lf 3195139)) (node (lf 97316511015049) (lf 62126769446953) (lf 117661972979858) (lf 3359055)) (node (lf 118207768879239) (lf 35737953558581) (lf 190221686292554) (lf 3506559)) (node (lf 87971601760398) (lf 106115490054304) (lf 16175177901) (lf 117661569302606))) (node (node (lf 11476787339) (lf 1342097980676988938) (lf 1695823) (lf 3227925)) (node (lf 1812127763) (lf 132504104607913) (lf 16443449557) (lf 3490139)) (node (lf 101715631349911) (lf 106115288719529) (lf 1585337443753328720) (lf 100065759117336)) (node (lf 35736342732817) (lf 56630687883271) (lf 132506990739664) (lf 35736342732817))) (node (node (lf 25840603766799) (lf 15906218155) (lf 5436465229) (lf 3309867)) (node (lf 46731190542357) (lf 4094074931) (lf 118211661586583) (lf 3457387)) (node (lf 1946378251) (lf 9150449853405299277976) (lf 15503769766) (lf 136349911810076)) (node (lf 106113677861009) (lf 1646665) (lf 136355885252788) (lf 106113677861009))))) (node (node (node (node (lf 1204359) (lf 434217) (lf 5436416009) (lf 13872528070710125068344)) (node (lf 25840603750407) (lf 15906349229) (lf 7583965261) (lf 3309875)) (node (lf 117108525703317) (lf 12685058227) (lf 118211594469526) (lf 3342701)) (node (lf 87421711769739) (lf 106115557138589) (lf 66527500754985) (lf 113260301500446))) (node (node (lf 13355835527) (lf 100617059360903) (lf 5302231115) (lf 134156258083004)) (node (lf 96217938911367) (lf 96218677297294) (lf 1080978823360086160) (lf 3522881)) (node (lf 30238650327047) (lf 11437260579116744491030) (lf 136903762043081) (lf 3424633)) (node (lf 18144022421519) (lf 96718788228421268288241712) (lf 7315480619) (lf 1572928))) (node (node (lf 1138699) (lf 11342766217) (lf 14027432139) (lf 3350935)) (node (lf 114910844559501) (lf 132503030849709) (lf 6241820755) (lf 3539279)) (node (lf 100615985488007) (lf 35737953542169) (lf 761941) (lf 95667175669776)) (node (lf 35736342749213) (lf 1679561) (lf 62129722695761) (lf 131955757547606))) (node (node (lf 7453250302387237781643) (lf 1417261) (lf 1504246261309030414) (lf 3359007)) (node (lf 10403094675) (lf 8855234388183685070992) (lf 1761367) (lf 3490145)) (node (lf 6789122479188201341064) (lf 136901614297241) (lf 843875) (lf 126454038577176)) (node (lf 4362346521) (lf 127007486189767) (lf 7852417075) (lf 4362346521)))) (node (node (node (lf 1006706695) (lf 1482921) (lf 14564270279) (lf 136905641107641)) (node (lf 81605370723237347941498886) (lf 11142112670088899674150) (lf 7583965201) (lf 3473719)) (node (lf 954862087519248530) (lf 12416622741) (lf 5973401673) (lf 3482023)) (node (lf 86871821664394) (lf 12953559197) (lf 13282196226605859799080) (lf 136350046027806))) (node (node (lf 7305658333200028598407) (lf 819750800968704134) (lf 5302214667) (lf 1056889)) (node (lf 6420178585566483398790) (lf 35737416622097) (lf 696403) (lf 3227973)) (node (lf 87421443301523) (lf 828762948696850582) (lf 136903761928345) (lf 3219847)) (node (lf 10551816850933027094542) (lf 96718788228420168508112928) (lf 199018181902378) (lf 1966192))) (node (node (lf 5033385995) (lf 15637815465) (lf 14832771277) (lf 3547567)) (node (lf 6493974569610265067656) (lf 106114751783057) (lf 7852499029) (lf 3424599)) (node (lf 6715326495144419672198) (lf 66524816023593) (lf 6241755165) (lf 113259361976336)) (node (lf 2214846489) (lf 1630279) (lf 13577380161132188991536) (lf 136355548954736))) (node (node (lf 95118293082253) (lf 7315234859) (lf 113813078204559) (lf 3522847)) (node (lf 12013723795) (lf 3557187603) (lf 1540279456911474758) (lf 3424615)) (node (lf 7969822190145161576584) (lf 106115288604825) (lf 1612345848116297766) (lf 95667980976156)) (node (lf 106113677910173) (lf 127008023109831) (lf 203416228479026) (lf 106113677910173)))) (node (node (node (lf 4764852231) (lf 56628003282983) (lf 15638077641) (lf 136905573990584)) (node (lf 87420906365063) (lf 11142112669538808283150) (lf 132505178595529) (lf 3326265)) (node (lf 30238650343447) (lf 1499191) (lf 66526426882073) (lf 3391859)) (node (lf 6936696433977169445004) (lf 4362592303) (lf 136904835915977) (lf 113261375242286))) (node (node (lf 9740205152083120300038) (lf 1384489) (lf 13691871370) (lf 1056833)) (node (lf 82209907429036952849072140) (lf 62126769446957) (lf 679955) (lf 3162439)) (node (lf 100615985504407) (lf 101167352037526) (lf 6241804315) (lf 3408255)) (node (lf 720663361889681550) (lf 106115288670369) (lf 7315497005) (lf 126456722931776))) (node (node (lf 11476770955) (lf 1400875) (lf 14832738445) (lf 3211535)) (node (lf 7674638256168252850312) (lf 132504104607917) (lf 16443416787) (lf 3359067)) (node (lf 1253401) (lf 106115288719541) (lf 6241853521) (lf 136349106503696)) (node (lf 18143888220177) (lf 56630687948871) (lf 132507057856689) (lf 18143888220177))) (node (node (lf 918820095555379338) (lf 11879686315) (lf 114363102445710) (lf 3309861)) (node (lf 14161436819) (lf 12081062034) (lf 119311441748167) (lf 3359083)) (node (lf 17044376608779) (lf 7084382990303170461848) (lf 15571148998) (lf 117658213859356)) (node (lf 88521223381137) (lf 963883583378350214) (lf 1675405039931916340) (lf 88521223381137)))) (node (node (node (lf 11208302727) (lf 100617059377319) (lf 15638012041) (lf 2007261)) (node (lf 113811198713999) (lf 792729753094504590) (lf 132505178546321) (lf 3375425)) (node (lf 47832447000599) (lf 11437260579666835947558) (lf 5973286937) (lf 3277173)) (node (lf 8117414155484147122316) (lf 4228243487) (lf 1080992019110232232) (lf 117659958689846))) (node (node (lf 92919001391241) (lf 7046832169) (lf 7315497035) (lf 3227907)) (node (lf 114908697059465) (lf 62125695639569) (lf 14228807826) (lf 3408207)) (node (lf 118209782161559) (lf 35737953558569) (lf 190221686292506) (lf 3539327)) (node (lf 87421510402190) (lf 106115489988768) (lf 132507057627309) (lf 126457662455886))) (node (node (lf 13624270987) (lf 96218878664843) (lf 44535523106831) (lf 3375385)) (node (lf 3422740499) (lf 132503030800529) (lf 14564368533) (lf 3318163)) (node (lf 119307817394327) (lf 106115288719513) (lf 1585317652275527712) (lf 1245208)) (node (lf 2214830097) (lf 12027664488512367419398) (lf 132506990739632) (lf 2214830097))) (node (node (lf 43432789811215) (lf 12685025453) (lf 5436465225) (lf 3440943)) (node (lf 10182981059645553156114) (lf 7852171315) (lf 118761685926086) (lf 3506539)) (node (lf 2080595987) (lf 1548349) (lf 1908841) (lf 95668115193886)) (node (lf 725166411895472272) (lf 5436416071) (lf 2039929) (lf 725166411895472272))))) (node (node (node (node (lf 1204363) (lf 434221) (lf 7047159881) (lf 13872528070709319761976)) (node (lf 43432789794823) (lf 15906218125) (lf 5436448785) (lf 3326259)) (node (lf 117110136348821) (lf 12148170901) (lf 1777753) (lf 3285391)) (node (lf 86871888846994) (lf 12953559221) (lf 66528037642313) (lf 117658348077086))) (node (node (lf 11208417415) (lf 127005875364007) (lf 630859) (lf 1056831)) (node (lf 113810124955783) (lf 1450033) (lf 1080978823225868432) (lf 3547567)) (node (lf 47830836371463) (lf 101717107957927) (lf 119311441666201) (lf 3449251)) (node (lf 17044242358287) (lf 96718788228421268288241696) (lf 199018853187658) (lf 1687630))) (node (node (lf 1812062219) (lf 15637749927) (lf 14832738507) (lf 3449251)) (node (lf 97317584773257) (lf 106114751783081) (lf 7852433491) (lf 3244369)) (node (lf 118208171532423) (lf 66524816023605) (lf 761933) (lf 100065222246416)) (node (lf 2214846493) (lf 1745097) (lf 62129722695729) (lf 136353804124246))) (node (node (lf 86321394720907) (lf 3288703019) (lf 1504245711217672206) (lf 3440927)) (node (lf 12013707411) (lf 8855301943827363070096) (lf 48934106587159) (lf 3514795)) (node (lf 7969714099905612644488) (lf 106115288703129) (lf 1892455) (lf 131951596797976)) (node (lf 4362346513) (lf 113812943986823) (lf 203417436569682) (lf 4362346513)))) (node (node (node (lf 2617319431) (lf 1482925) (lf 15638012103) (lf 136904835801273)) (node (lf 87420906365067) (lf 11142049619144025096206) (lf 101553901283135817486237712) (lf 3506487)) (node (lf 1237015) (lf 16443187381) (lf 8120901719) (lf 3506545)) (node (lf 1286173) (lf 12685058205) (lf 136905372803303) (lf 100067235512366))) (node (node (lf 13745036271623) (lf 1035923583082487942) (lf 614411) (lf 8658034753)) (node (lf 7600842263877932630150) (lf 62126769446959) (lf 5704933395) (lf 3260741)) (node (lf 100615582834835) (lf 101167352135846) (lf 1117012018962530504) (lf 3416479)) (node (lf 10551816850382935736334) (lf 106115557171377) (lf 1941613) (lf 2031736))) (node (node (lf 5033517067) (lf 12416524425) (lf 15906513101) (lf 3383707)) (node (lf 7674566190327676371080) (lf 132504104607919) (lf 6241820693) (lf 3473751)) (node (lf 7895918115861830975622) (lf 66524816023577) (lf 14832803997) (lf 117657408552976)) (node (lf 35736342749201) (lf 47834058006599) (lf 13577380161132188794928) (lf 35736342749201))) (node (node (lf 112710479126669) (lf 4094042157) (lf 114363102478534) (lf 3178789)) (node (lf 14161207443) (lf 3691405331) (lf 1540279456911474710) (lf 3457383)) (node (lf 7969822190145161560200) (lf 136902151184553) (lf 1612345848116068390) (lf 1277980)) (node (lf 88521357598865) (lf 118211393151111) (lf 2007157) (lf 88521357598865)))) (node (node (node (lf 2617434119) (lf 56628540153895) (lf 14027399305) (lf 1121530463204868280)) (node (lf 113809185431687) (lf 97318524510375) (lf 114912858284177) (lf 3277117)) (node (lf 47830836387863) (lf 31339772796967) (lf 8120901717) (lf 3424627)) (node (lf 8117288054694580748428) (lf 4362592287) (lf 136904835915945) (lf 1490998))) (node (node (lf 9740205152083657170950) (lf 3825541159) (lf 1679437) (lf 3162371)) (node (lf 82209907429036952849072136) (lf 62125695672337) (lf 118211795902611) (lf 3211591)) (node (lf 118208171548823) (lf 100617260679318) (lf 6241738779) (lf 3441023)) (node (lf 87971601793174) (lf 869298094524989600) (lf 1639371844329504812) (lf 131954281152576))) (node (node (lf 13624254603) (lf 3154485291) (lf 15906480269) (lf 3244303)) (node (lf 1204243) (lf 132503030833297) (lf 14295916693) (lf 3391835)) (node (lf 84628054252200188107210772) (lf 101717107974297) (lf 6241853473) (lf 85772107743256)) (node (lf 35736342732825) (lf 47834057990151) (lf 132507057660081) (lf 35736342732825))) (node (node (lf 918828891648401546) (lf 12684992683) (lf 113813011087502) (lf 3326245)) (node (lf 1220629) (lf 12215279762) (lf 119311441748119) (lf 3391851)) (node (lf 2080612379) (lf 9150449853405433594024) (lf 15571148966) (lf 126454307012636)) (node (lf 106113677893785) (lf 1035941177416278150) (lf 16712114389) (lf 106113677893785)))) (node (node (node (lf 13355786375) (lf 127005338443943) (lf 8560262142083443769480) (lf 2007229)) (node (lf 96217938911371) (lf 96768768688294) (lf 1080978823360118984) (lf 3440961)) (node (lf 30238650327059) (lf 11437260579666835947542) (lf 8120901657) (lf 3309941)) (node (lf 8117414157133615890572) (lf 11732417495893667069982) (lf 1117020816129196200) (lf 126456051843126))) (node (node (lf 110511187435657) (lf 7046897705) (lf 6241787981) (lf 3260675)) (node (lf 97317584773263) (lf 62126769446929) (lf 14363025554) (lf 3440975)) (node (lf 100615985488019) (lf 35737953558553) (lf 190221686226970) (lf 83572547584016)) (node (lf 1318945) (lf 106115221553312) (lf 15906480301) (lf 131955220676686))) (node (node (lf 11476885643) (lf 11678351531) (lf 43435743043599) (lf 3490073)) (node (lf 5570224147) (lf 132504104607889) (lf 14832803989) (lf 3375457)) (node (lf 119307817394325) (lf 136902151184567) (lf 1585337443753328672) (lf 105563317338136)) (node (lf 4362346525) (lf 12027736546106405347334) (lf 132506990543024) (lf 4362346525))) (node (node (lf 43433863553039) (lf 11879686285) (lf 7583965263) (lf 3457327)) (node (lf 86321931657363) (lf 4094107701) (lf 118761685926038) (lf 3178861)) (node (lf 2080595979) (lf 35738221977629) (lf 66528037642343) (lf 100066161770526)) (node (lf 864779649745649816) (lf 5973286983) (lf 66527500640313) (lf 864779649745649816))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f3e15882bf0f25 0x1f3c3a282af0e95 0x1f4623f84608f9f 0x11ca3e9c4130795) (w 0x1baa3eac4770816 0x1ccc33246eb8e66 0x1f5e28f87648ccb 0x1d9a3ecc7330d39)) (q (w 0x11ca3edc7cd0a3e 0x1a923eec09d0926 0x1f5c3e546a58c9a 0x1f7e39387248faf) (w 0xeac301869f8d3e 0x1f8e20985328fc3 0x1e3a3f2c5270795 0x1b823c7c3950726))) (q (q (w 0x158c392c7250e4e 0x158a3f4c6050fcf 0x15fc30047eb83a6 0x1fbe33286de8fdb) (w 0x193e32787310c51 0x1cc23f8c7330dbd 0x18a436f87f38e66 0x1c8a3fbc5630feb)) (q (w 0x1b7433a47f98dd6 0x1fee1e182090d62 0x15c43fec6490ddd 0x200603d87508fff) (w 0x18a43f9c7f30e45 0xce419847ed8fda 0x201612385a09007 0x1f4a403c02108e9)))) (q (q (q (w 0x202e23a8809888a 0x1cc4406c7330e11 0x124c24b83ca901f 0x204e326866c9023) (w 0xa3232cc6e70cb1 0xabc1d548158432 0x20662a48778902f 0x1cf240dc73b0c51)) (q (w 0x19b633686290c9a 0x19a633f870d0cd1 0xcc240ec3cd08e9 0x78c2b1481f821e) (w 0x4ec2814821891a 0x20961c987969047 0xe5c3c880ab0f01 0x202c23b4827872a))) (q (q (w 0x20a61ca87909017 0x1ebc415c50f0fed 0x7a43ba482d8f52 0x143c28f87630a92) (w 0x20be0df85630ac2 0x158c2ffc5ff0ba1 0x1a7436f87090756 0x20ce0a481bc9063)) (q (w 0x167a41ac3410639 0x177241bc40f0ae6 0x140a41cc5e1089e 0x8ba41dc40b0826) (w 0xf2a41ec02b07d2 0x20fe20583f70922 0xe6c0e681150359 0x210e2c785dc9083))))) (q (q (q (q (w 0x202232dc7210cb5 0x89c2bb480989a2 0x211e2948618908b 0x6ea424c3670421) (w 0x2ac0dc484b826e 0x213e1b08164909b 0x1a8c428c6e70dc9 0x1b0638686c08d47)) (q (w 0x1a2a361c6e70d85 0x1fbc2b046478c8e 0x1b5639986d48d17 0x18d43d248538dbe) (w 0x215e0c2800890ab 0xfb423748598306 0x1cde39b862890b7 0x1f9242ec36d1091))) (q (q (w 0x89c14f47e58a46 0x2186324867e90bf 0x61e0c48007030d 0x1a3a0c4c7330d11) (w 0x1c9c36646898c96 0x1b2639986c88d1f 0x1b362e8864d0e21 0x18a433f870d0e71)) (q (w 0x1934340467f8526 0x1c4634786be8c9b 0xef2431c25d0541 0x219e1c588658582) (w 0x1e8a434c227066d 0x1b7a435c79d0a1e 0x192c335486d8d92 0x21be29486148cd7)))) (q (q (q (w 0x824349872d0ce1 0x192c37285608ce3 0x1a4e05081b88c97 0x1e42438c0ab0541) (w 0x1e5c42e83990582 0x21d635483c290e7 0x191610486450ced 0x6da33bc09f0371)) (q (w 0x2840044877825a 0x21ee04f81bc90f3 0x1e4a43ec8790f61 0x2ac0de487f8732) (w 0x220e16783b89103 0x1b7c442c7330d75 0x1b5a444c465110f 0x1b2e36586d78e5e))) (q (q (w 0xef2445c0a308e9 0x1e02446c38b05aa 0x22463c8888f873a 0xa92449c2270af1) (w 0xfe40318895844e 0x225e051847508e6 0x18a41d487d90e61 0x1e0c1ca877c8fb3)) (q (w 0xe5c1ce87928efb 0x15fc2b7477d8efa 0x19c633883528f27 0xe7414986690359) (w 0x15441c8819c9133 0x227625b84fe9137 0x10542cf489f8a46 0xbd2450c5df0bba)))))) (q (q (q (q (q (w 0xb1c15148a38612 0x1b9c39d48a5843a 0x229e33681ac8e77 0x22a6318862d0f99) (w 0x22ae20984190bc1 0x11dc2098445094d 0x192438548ad88ea 0xf1c1e484a6915f)) (q (w 0x1bd639986f49163 0xde2459c3f108e9 0xeaa45ac20b041e 0x1c9c38b48b7855a) (w 0x1c4e39987128e2f 0x6da399c5af0bb9 0xb8245cc13703d2 0x94420f48bb8492))) (q (q (w 0x22f63918606883f 0x22fe0a381410011 0x18da460c47908e9 0x433788c38e56) (w 0x95c12c88c58412 0x23262f88604918f 0x1e9c3c0809b0e91 0x233628f86049197)) (q (w 0x43238ac72f0e29 0x106c020410d89ba 0x18e431b8000919f 0x18e620583f88c6f) (w 0x11ca468c02908e9 0x98231cc4770c72 0xd043b448d384ea 0x12541e54769867e)))) (q (q (q (w 0x23361a188cc91ab 0x6ea46bc2190ae1 0x192434648d9814e 0x1aee40686ba8d1b) (w 0x192638586490d41 0x1a862bf848d0ba1 0x1bea385c4db0bf5 0x9f415046fb8e1a)) (q (w 0x904150470d84ee 0x1a3634686ee901b 0x11d2377c72f0ded 0x175c2e046f7892a) (w 0x1cbe2c885da8baf 0x178246dc5af0b4d 0xd0c3dc48dd854e 0x29c01381bc91bf))) (q (q (w 0x1bb639386ec91c3 0x1412393c3ed08ed 0xf2a471c0270056 0x2ac23948e589b2) (w 0x1ec4053887c91cf 0x23a602f82a090fb 0x140a475c20f05cd 0x9342cf48099012)) (q (w 0x1412476c5db0bbe 0xba419b48ef87de 0x23ce26983ca91e3 0x1a362b7868d0645) (w 0x167247ac57d0c31 0x23de308861504a2 0xa4247cc6fb0b55 0x2ac23b48fb90c2))))) (q (q (q (q (w 0x1a06366868091fb 0xcdc1988243045d 0x6dc47fc0f10d9b 0xc2c1de4901827e) (w 0x230c3544903877e 0xbc354c3c30002 0x56407d80f90066 0xde2019c1d502ae)) (q (w 0x3ee1de83bb0492 0xfd2461c08f0371 0x12342b14905881a 0x1c3e373870e920f) (w 0x1852411c7e51045 0x13fa484c61104a2 0x157a485c505081a 0x24360d487ef8fde))) (q (q (w 0x1812487c2f30661 0x157a3f9c6290fe6 0x1b5c39a47f58fea 0x244e314853b1223) (w 0xc6018835102b1 0x2456211842b0d51 0x15e620a840b0af1 0x245e27d84f909c5)) (q (w 0x10a48cc2db0bb9 0x93c00fc01f0822 0x246e2c785e0849f 0x2476278886d0ac5) (w 0x1aa248fc1f70775 0x1782255c4b30956 0x181c15389218afa 0x14fa491c34f0756)))) (q (q (q (w 0x842492c42902ee 0x8a410f800904ba 0x147c3f38606924f 0x1d5a494c57f0fcf) (w 0x1412495c73f0386 0x2034152492d87da 0x18402c8472901b 0x14f4429855e925f)) (q (w 0x24ce0f781ba9263 0x1182372c70f0dc9 0x1b42387c563110e 0xe341dd46898d12) (w 0x24de2a487f4926b 0x24e611185930aed 0x157a49dc47d0ac5 0xb641df493d8a3e))) (q (q (w 0x2506120822e927f 0x1cee314873b0da1 0x1cd4314494389e2 0x1ace35983c28e6b) (w 0x18424a2c38d123d 0xd0c30349478ba6 0x1cc43f8855a9293 0x1b4637386d08e63)) (q (w 0x1fc6094839b1285 0x1cf4348c6a70d21 0x13fa4a5c629063e 0x1fd24a6c4fd0052) (w 0x94237494f83ca 0xb6c1dc495188e6 0x25341fb84fc92a7 0x11bc4a883f892ab))))))) (q (q (q (q (q (q (w 0x256623f85ce92af 0xcbc1988027045d 0x2576429856092b7 0x18a24afc1290351) (w 0x15fc2b5480f901e 0x258e124833492c3 0x2596370868f09dd 0x18624b3c0ef0661)) (q (w 0x25a62cb85770486 0x165c4b5c2230aed 0x1ab635683c292db 0x15d42bb802b07e9) (w 0x15d4402857a92df 0x25c62c78610900b 0xcd24b9c02308e9 0x91c2ce497586be))) (q (q (w 0x1ac635883c292ef 0x22398c7310c51 0x221c2b04979812a 0x22242b1497b88c6) (w 0x1b6e37386da9113 0x244631489110a79 0x1f424bec3d508c1 0xfb427e47d187aa)) (q (w 0x26062c785da92ff 0x11924c1c07d0355 0xcfc1d54985879a 0x26261af8614930f) (w 0x227a3f5c6350fd5 0x1cc44d489f8262 0x233631688cc9137 0x20d2410c6311041)))) (q (q (q (w 0xd7443948358726 0x241e318890690e7 0x24a24afc39b12bd 0x18bc41849298c5a) (w 0x190632080009063 0x2321c6430001 0x18f4000463b8c76 0x631f80008c7b)) (q (w 0x82231fc66f0411 0x19d4104466f8ce6 0xe7e34c839e8413 0xf0a339c6ab0785) (w 0x1cf431443c38d5e 0x18a639c86288ceb 0x198232fc6e70cbd 0x1cac35a46618d4e))) (q (q (w 0x19e639586788d33 0x18ea1cfc72b073d 0x1cb4339463b8e5a 0x194639086508ce7) (w 0x1ab231ec7210c79 0x1c1c00046a78e42 0x19be383866e8003 0x194a1e1c7070785)) (q (w 0x1b7432046538dba 0x1aae36e86b08c83 0x1a52343c69b0d0d 0x1a6c32146958d36) (w 0x1a6e12388368c87 0x20ba2ebc44f0bad 0xc44b46ad8c5a 0x1ac61e6846e8d5f))))) (q (q (q (q (w 0x1af235ac42912f9 0x114c2ef46bd8dae 0x160c2c287fa8dbb 0x1407786cc8dcf) (w 0x1c86327869c8e0f 0x119a342c6410d09 0x5dc4af472b8e22 0x1ce62dc88ec8e5b)) (q (w 0x11bc39ec05d0869 0x484321482f88ea 0x1440cb4837824e 0xef244bc1850372) (w 0x3bc25d497d8712 0x263639083aa9317 0x1a7e1d5869f0c0d 0x177c2ed82a70afa))) (q (q (w 0x2646002818a931f 0x264e0a1814b0011 0x6a24cac241065d 0x14ea4cbc81b0cd6) (w 0x1b6c37846bd8d7a 0x10a41ea856b0a76 0xda41b782108de3 0x266e39083a69333)) (q (w 0x17400183f908e9 0x267e4ab8435133b 0x224d0c11d09dd 0xf3c48a49a38046) (w 0x17bc2f343cf87ae 0x169c37d86ce87af 0x10a41ea856509da 0x17400449a58962)))) (q (q (q (w 0x26a604a81ba934f 0x26ae27880791039 0xb924d6c3850421 0x26be1df83bb04fa) (w 0x26c632186b907bd 0x19261d586490ba1 0x247a383c0f50e0d 0x39408549b386ba)) (q (w 0x14124dac19f0336 0x9b42db49b7804a 0x10a448949b98b4e 0x1cc623f87309227) (w 0x13fa4ddc6430d71 0x15441e549bd826e 0x191438249bf8a9e 0xf3425484fc8e0b))) (q (q (w 0x13f407784bc9383 0x16442ba49c38a06 0x271e16f83bc938b 0x176a4e4c3e90ae9) (w 0x17724e5c40f0816 0xf024e6c5df082a 0x10ec23049cf871a 0x4432149d1887e)) (q (w 0x274e23284610092 0x140a4eac44b019d 0x10ec2d349d7879a 0x1914379443b8886) (w 0x15ec207857693b3 0x25964b2855e93b7 0xcc24eec3f30a05 0xf5427649df81e2)))))) (q (q (q (q (q (w 0xf1c20589c293c3 0xf1c1f489c293c7 0x279e0a389dc93cb 0xee24f4c64b1035) (w 0x1e40dc49eb86be 0x15d4015822c93db 0xc0c17a49ef8aee 0x8ac4f8c337066a)) (q (w 0x140a4fac14513e7 0x18521f4c3e90a4a 0x26124fbc3390a0e 0x27e60de850300f2) (w 0xf2a4fdc5990795 0x15d24fec5250a42 0x16544e449ff8b2a 0x15d4206896e9393))) (q (q (w 0x14b429583ca9403 0x14b61b883be8a57 0x1f4e26c844d0fa5 0x186428185730669) (w 0x184a501c365027a 0x96a502c5f906b2 0x179a503c63f0cf2 0x1862504c7370e2e)) (q (w 0x28362cb8a0b86c6 0x842507c03d02d9 0x284e1c78a118722 0x28562af88530a7d) (w 0x1cec50bc4b113c1 0x286637285608e77 0x33250dc7fd0ad5 0x10843584a1d80da)))) (q (q (q (w 0x1b2436a84ed0a76 0x287e126859c8d63 0x6e2510c3ed0ae9 0x10344ab4a238136) (w 0x15942b54a2588de 0xfbc4038502944f 0xf1c2fb88f6900f 0x28ae26a83ca9453)) (q (w 0x25c516c0930011 0x166c2c7822e945f 0x17b417e85f49463 0x17dc1e54a338bce) (w 0x268628889a0946b 0x201c51bc9a708e9 0x173a51cc3ed10b6 0x641ef4a3b8dca))) (q (q (w 0x140a51ec4ef09da 0x25fc1f68a3901de 0xf1c1f189c29473 0x290602d8472947f) (w 0xf72392c7250abd 0x15b4339801b0d6e 0x19ce33986b69487 0xe2c522c3870421)) (q (w 0x29261e38552948f 0x292e15a82bb0c89 0x29362c282170ad9 0x1ac2527c1290359) (w 0x8c11646b18962 0x294e0fc83ba94a3 0x239252ac35f0775 0x50c27f4a57888e))))) (q (q (q (q (w 0x235624888d494b3 0xfb442d873d08e9 0x11dc03081b88e7b 0x29761f1882e94b7) (w 0xbc252fc1350661 0x1b942b146838d06 0x298e287856294c3 0x12f2532c58f1441)) (q (w 0x29a64968a6789a2 0x29ae07980eb1259 0x1852536c4450869 0x10644024a6f8652) (w 0x10bc3214a718aea 0x165c1b98618885f 0xf961f289fe86e7 0xf2a4ffc2410459))) (q (q (w 0x17241d54a73889e 0x1f7c34e85630c0e 0x206c39b864f10a2 0x241c37285d094eb) (w 0x12c427746e5891a 0x29e625884ec94ef 0x20ba53dc13f036d 0x1aca53ec3c5081a)) (q (w 0x1a1e17e82f10d0e 0xee253fca470775 0x188c4cc86130baa 0x1852540c61b0b76) (w 0x1af435a4a838bf2 0x114c2ed46bd8852 0xdbc30c4a858796 0x2a2630485da950f)))) (q (q (q (w 0x28ee2468a3b120d 0x6ea545c1350375 0xd443034a8d8136 0x17421a8c6270b12) (w 0x2a3e31384890b0e 0x9c548c0ef0011 0x2a561f785029527 0x1e8a54bc0cb0405)) (q (w 0x26142814a99869e 0x2a6e02f8008930b 0x2a7623b84930869 0xfbc28184d11015) (w 0x5fc3204a9f91de 0x11042db4aa182fa 0x8c14c89fe9547 0x2a962a4893093ff))) (q (q (w 0xa82553c5d90545 0x28c23b4aa9858a 0x203411882a49557 0xa8c46982a4955b) (w 0x2ac613d8260955f 0x11d2559c21f0aed 0x13444c54ab58156 0x2ade36488bc9317)) (q (w 0x1cae1ea872b142d 0x1b2e2a086cb09d9 0xefa443c88708c5 0xb4c4be4ab986da) (w 0x2aee1c283ba92fb 0x2af61cb86351035 0x1a7e157857f0d3d 0x15fc30387f90add)))))))) (q (q (q (q (q (q (q (w 0x67a55fc34f0ff3 0x8c2560c19b01ca 0x7cc1df4ac3848e 0x2b1e10f829e958b) (w 0xefa564c27d0bbd 0x2b2e1de838b10ba 0x17ea566c1770355 0x7743b54acf89aa)) (q (w 0xfbc04b847095a3 0xfbc04b847495a7 0x13f4549850295ab 0x82c16288a09527) (w 0x1a06340829295af 0x2256cca670a05 0x82c1304adb81da 0x2abc5568add8462))) (q (q (w 0x2b86556805f15bf 0x23f4536ca6d08e9 0x2b961af820295c7 0x2aba573c3b50405) (w 0x11d2574c2a500be 0x10341fb48099012 0x2bb628284ff15d7 0x2aba577c2691189)) (q (w 0x89c19a4af1844a 0x14cc0688ae495e7 0xf242258161049e 0x2b7c21a88d30662) (w 0x2b9a1f1c3e308d2 0xfb447e444b82c2 0xa8412180630462 0x2ab2234c0ab0546)))) (q (q (q (w 0x11d423983ed00c6 0x296e0508a5a95bf 0x15d42bd82470459 0x23bc268850295cb) (w 0xd5417a4ae787de 0x6da57ac337066a 0xfb42bd4af78282 0x2bee208816695f3)) (q (w 0x15c257ec59d0c25 0xfb45724aff879a 0x90c17a83309603 0x2c0e4f8822f041a) (w 0x86e10d82151189 0x23bc57380050979 0x2c1e1588748960b 0x17aa584c67307b9))) (q (q (w 0x19341464b0b8e2a 0x261e1578986961b 0xfb439388091259 0x134427a880a9013) (w 0x10642078502961f 0x13fc0128aea9623 0x8c4f84aeb8a0a 0x141c4eb4b139606)) (q (w 0x17c42f987fa93af 0x8c012857a962b 0x2c6629984fe962f 0x29761e2883b14b9) (w 0x51458dc13f0011 0xc0038150963b 0x2c8658e81bc963f 0xcd4197814515b5))))) (q (q (q (q (w 0x1bde1f386f69647 0x2482592c58f0aed 0x29c459492188f2 0x2ca62b285a8964f) (w 0x10d2478c21311e1 0x103c1fc4b2b888e 0x2cbe1448210965b 0x176a598c40d07f1)) (q (w 0x2243a14b338b32 0x1ec3a64b3580fe 0x1e6259acb350f0a 0x229a3c7c78f10fe) (w 0x4a4277487f8112 0x1e0c0e8874a966f 0x1ec404487829673 0x15244ae853e9677))) (q (q (w 0x190433d495d8c4e 0xb04108467b84b6 0x2940dd4b3d858e 0x1e425a0c133167f) (w 0x143c4984b438732 0xa7c02c89a2968b 0xe6c3cb49a38542 0x1e040f88aca968f)) (q (w 0x21ce439835d168e 0x12f2565cb470f01 0xb144d14b4989a6 0x1e041cb87a49697) (w 0xcda5a7c873169b 0x225a8c2250272 0x12044ae4b53814a 0x27c5a94b558852)))) (q (q (q (w 0x26f40b081ba96af 0x8c055822e96b3 0x1204214897a96b7 0x276c1fa497b8c4e) (w 0x192e325872896bb 0x1ca61248243053d 0x28625afc1ef1351 0x2d742bd4b618a92)) (q (w 0x189c2588b4496bb 0x1b663ff86d8968b 0xcda439c8730f49 0x224c3d54b6381e2) (w 0x181c1e683d50afa 0x1b8444287df08ca 0x1ea428785630dbe 0x1d244de87a70902))) (q (q (w 0x7bc0b080790156 0x189c0db81bd037e 0xd943d78b4f0672 0xcdc07a88731052) (w 0x2d9641488729127 0x15b25b3c5bb15ad 0x1c243758b698aca 0x1eb42bf82bf0ba2)) (q (w 0x1ebc313848116ce 0x209c0de4b6b8f56 0x2dae5b58748904f 0x209c3d381b503de) (w 0x2daa5b6c873169e 0x209c3d38b6d0132 0x84c5b282270422 0xd5c4398b4f1126)))))) (q (q (q (q (q (w 0x6f2413c36106ca 0x21ec0048893814a 0x21cc4148827169e 0x209e43983930f2e) (w 0x2d3c41381350f2d 0xa72413c8730726 0x21ca5b2c2490486 0x12343df4b6b904a)) (q (w 0x8941524b6d8902 0x2d543b74b6f96d6 0x2dc60b887a70e92 0x152450cca190ba1) (w 0x1dbc2bf848d03ce 0x1ebc3d687ab0e92 0x1dba5b9c6270306 0x79c0c285d116c2))) (q (q (w 0x1d24004857f091a 0x189c3d787ad0f56 0xb0c1138b6196e6 0xa8415282a7058a) (w 0xd94413887316de 0x2dc25b7cb4f16d6 0x240c1874903ce 0x2ac04c809f014a)) (q (w 0x2d3c413887316de 0x2d6609a8b5896df 0x8444398b6f1051 0x2dbe5b5836106ae) (w 0x8945b9c0a50545 0xd8410882751052 0x2d3c4398b6b06ae 0x77c5a24b7596de)))) (q (q (q (w 0x1ea43d781710a92 0x60c3b78b6b06ca 0x2dbc02f8b750012 0x2d164398827169e) (w 0xd5c00282f516a1 0xcdc14d8b5896a3 0x2d4400480f101e6 0x2dbc02f8b451052)) (q (w 0x21cc4138b6b026a 0xa6c1314827969e 0x52400480f1066e 0xf8c45888e68537) (w 0x90c1af88a10a66 0x89c1fb82970376 0x9ec2068149066e 0xf8e0a481bb0406))) (q (q (w 0x3441bd849313f9 0x83c13c83e303e6 0xa5c0dd824f0486 0x52419b822707ee) (w 0x60c1318261081a 0xa6c079850509fe 0x524413800901e2 0xf8e168844a8537)) (q (w 0xd643d78abf0f5a 0x189c3ae87ab0422 0x90c1098183104e 0x89c0dd83cd0a0e) (w 0x141427f80f1066e 0x13fa225c14901e6 0x1fe43db43e387c6 0x8441ac87b907c6))))) (q (q (q (q (w 0xce4313844b0f6a 0x141c12182130306 0x3cc28283cd09fe 0xed40788337044e) (w 0x80a1f1c1490376 0xa841da83e30586 0xa6c0048183104e 0x1d121f1c1490376)) (q (w 0x112e3b6879516aa 0x1d1631382b11475 0x112e22587490f5a 0x1d414485e10b5e) (w 0x14cc1e482110942 0xd541da81f30762 0x1e94535857306be 0x6fc1f188290d9a))) (q (q (w 0x60c0b888270376 0x141c07883370486 0x3cc28284ff081a 0xa6e14d81490012) (w 0xf8e5758227015d 0x1eb23cac92d16b5 0x119423c847f0bc2 0x15242af86df110a)) (q (w 0x1e4313876f1196 0x21ce0ec876e8ff3 0x84416987f90eba 0xd5434d80b30a0e) (w 0x13fc0c181a106be 0x1e541f18827079a 0x3c419b829b0486 0x52400480f30a0a)))) (q (q (q (w 0x1fe641487a487c7 0x1e54575822707c6 0x3cc19b82430536 0xa6e0a4800901e2) (w 0x141c1f1c6271549 0xb0c1ac82108f2b 0x80c28f80d10f5e 0x209c3ae81bf07c6)) (q (w 0x93c1fb840b0ede 0x6140b888270a06 0x90c02c81bb00a6 0x1fe41138aed0952) (w 0x1dbc3ca829b0292 0x6140b88aed0952 0xa6c02c81bb037e 0x1e563fc82270292))) (q (q (w 0x1e544978a971345 0x17c00388270ff2 0xa6c02c81bb030a 0xfb436647958292) (w 0x22c410884a11696 0x2a5e02f80070792 0xf8a552c4d10a65 0x1d743b787af0a3e)) (q (w 0x5240dd81bf02e2 0x1dec28f8756968b 0x209c2548b449697 0x1643ca835f030a) (w 0x239c5764b458536 0x112a5a7c149044e 0x2d3c36687270bc2 0x2a5c10882890b5e))))))) (q (q (q (q (q (q (w 0x141c206869b0a66 0xec45a284ff0a0a 0xd7c1aa83b503e6 0x209c12183270f2a) (w 0x614030805f02e2 0x1640dd81bf00a6 0x1c4f881490536 0x25ea14dc1490536)) (q (w 0x6dc0df80790a92 0x1dbc04c87490f4e 0xa6c41981490156 0x167e588859e8897) (w 0x1e5631384811111 0x13fc2828507079a 0x89c19b80f51113 0x5240db81bf00f2))) (q (q (w 0x2643a480ab0f4e 0x6044984a979066 0x245400085450cc6 0xf4444284630856) (w 0x158c3ca86df07b2 0x15c20c0c4810c4e 0xf3435f86ed0aca 0x604283850313f2)) (q (w 0x63c19b82130902 0x1eac22584a901ea 0x1e9c3a48a9715d6 0x6dc0df80790342) (w 0x2406b80ab0132 0x52414d8833013e 0x1ebc28f87948303 0x112e3ae87a70e92)))) (q (q (q (w 0x112a331c0f505e9 0xf3433186cd07da 0x1e40a484ff0a06 0x1e5624689288d7f) (w 0x178407a846b0a09 0x24c60a480a10012 0x24c405780071625 0x167c3d587950f5a)) (q (w 0x1ebc3a481490d9a 0x24b41e6844a9263 0x154c3124a978a0a 0x16bc3ef86050bde) (w 0x1eb441087450dc2 0x134429983c51156 0x1d243d78931152e 0x1afc283875d0f22))) (q (q (w 0xd6c1da81f30762 0x1fe40f6835f06aa 0x6dc03c81bf0302 0xce4313829b1066) (w 0x27d20c0c149104e 0xc0c19b429b800a 0x209c3fc837b044a 0x1f8c2dd85e28d7f)) (q (w 0xac4718a9309a2 0x1e543d68af50006 0xed40f982110e92 0xce42cf86bf06aa) (w 0x209c3ae80050292 0x60414d87ab0f5e 0x2dcc3fc47e3837e 0x24c61ad82490486))))) (q (q (q (q (w 0x2bd23cac1e30f29 0x60449886bf000a 0x1f8c0dd46bf8292 0x24c40a486bf0046) (w 0x8944f846bf8302 0x1afc1af87f90fc7 0x6060a48181000a 0xa8a35fc8250f49)) (q (w 0x2d5c35f81bb076a 0x97400481470302 0x2d5c10882c1053a 0x60435f836906de) (w 0x27d60038aae9263 0x25ee3d3897b0e91 0x25ec54bc5490edd 0x7cc4fa80790156))) (q (q (w 0x9dc1de81bf03da 0x24c40c086bf0582 0xdbc10882c1053e 0x24c60c086bf06d2) (w 0x24013818b0379 0x6f44048b7092f7 0x27d600281410462 0x844150825d12f5)) (q (w 0xda40df81f313ea 0xed449881ed06de 0x15d24bdc1810d7e 0x22144fc860f09ea) (w 0x22242a485610dbe 0x6c411887a70902 0x1e405280ab0366 0x7cc3b7874912f6)))) (q (q (q (w 0xdbc31381bf03da 0x6c60c089310d7e 0x1dbc07981d51111 0x5041088389036e) (w 0x2d5c1de87a70e92 0x1e44ff80ab0132 0xb0443141b38d7e 0x50401382110012)) (q (w 0x1d740d881b30376 0xda41b788271262 0x1e5a0d8c1810d7e 0x6040d881b39686) (w 0xa8403c88888363 0x29412182309113 0x982498c2a1053e 0x27d65a1897b813e))) (q (q (w 0x90c118800304c1 0x2bd44fa82a295eb 0x1e5c5a18827116a 0x16ac2da88c493eb) (w 0x56421280f9005e 0x1bd401981570062 0x158c37486df0cc2 0x6f43d3810f0902)) (q (w 0x984022805f08d2 0xc2c1de81ed0ede 0x90c114837905f2 0x9544fa897b0546) (w 0x22d435f83390c4e 0x147c0c087971686 0x209c3ae81b10f5e 0x245408c8032805f)))))) (q (q (q (q (q (w 0x14ec3b7842b0846 0x1f7c1fd88c9152e 0x14cc0f686610daa 0xef437486df0dc2) (w 0x140c2b184a9096e 0xf3424088890616 0x1e9c06b814106f2 0x2ac5ab82430896)) (q (w 0xbc150829f00f2 0x2d0c35f83390c4e 0x147c05981810f2e 0x209c3ae81b10f5e) (w 0x16cc46487fa805f 0x1f7c54783510b62 0x28ec37186e1115e 0xde43d682f91042))) (q (q (w 0xbc1538249059e 0x2d0c35f83390c4e 0x1ebc28f81810f2e 0xbe413875d0362) (w 0x118a018c42908c1 0x60c57b40b38852 0x1d740f1802e81f3 0x17c130402f904e)) (q (w 0x2208cc1b916ca 0x6e40a0814711d2 0x7cc16680990376 0x1e5c5a1802f0e92) (w 0x224a017c1810d7e 0x23c4bc4181828e 0xd4605781bc8363 0x12f458c442595b6)))) (q (q (q (w 0x154a225c3c50792 0x15943cf446989b2 0x222631389648b6b 0xec0b6810d02c9) (w 0x92c0b2410d8266 0x66422a80769127 0xdbc1df4455832a 0x8401382a29193)) (q (w 0xb2c162821091d3 0x185420c897692cb 0x3c01b49798c26 0x194c104400f8812) (w 0x2d405b826b001e 0xde2fb8614801f 0x2d625183c50949 0x158205bc3c90941))) (q (q (w 0x16c130426b88fe 0x82c39484098546 0x1732251c2490486 0x194e15784a58afe) (w 0x1ca616b82dd0421 0x13b6276871108c1 0xf0612182410781 0x176a388c6990c7d)) (q (w 0xc2c309497b8c42 0x14fa4fac5f90c4a 0x12741e54a8f8852 0x28c0548ada95eb) (w 0x2bde151832f066a 0x12f44e1800507ed 0x94420c85a09633 0x165c2bb4b438c1e))))) (q (q (q (q (w 0x2d3e030818c968b 0x255c1fc8447105d 0x26fc1c8862496a3 0x2d661af832e96ab) (w 0x79431a833f1319 0x15943ff862896b7 0x1ebc28a875c8fff 0x2d9620a85a08a2b)) (q (w 0x1d8a5b5c35f0c31 0xd6c1df47638a3e 0x4fc5b18a7a96df 0x2dd6184866296e7) (w 0x10542ce85d90541 0x14543b187c696ef 0x1d8428887ba8a2b 0x1f1e184832e8ec7))) (q (q (w 0x2de627e840f12a9 0x1c6638c87fd0ad9 0xcc404f80f50011 0x524419818109fe) (w 0xb041c583b88303 0x2df602d829e96f7 0xcd419780ed05e9 0x2e062e0862496ff)) (q (w 0x26b25c1c13d0f0d 0x28c56f49ad8712 0x2df65be82a295bf 0x2e1612682470545) (w 0x2e1e5968b7708e9 0x2e261e284350fa9 0x14525c5c3d51239 0x15025c6c5070c32)))) (q (q (q (w 0x1b6621485650db2 0x2e3e0e981e70e85 0x2e4635980810c85 0x2e4e1e283c90a61) (w 0x262a2ebc2810bad 0x3cc5a4498b89ee 0x2ce65c78b389693 0x278a5afc13316bd)) (q (w 0x104c53e49e38826 0x9ae318826a94fb 0x2b7a329c62b0ca5 0xe4c4c34adf8006) (w 0x436106810c930f 0x1cc23f6c62b0fd9 0x18c451d47318c62 0x2afe3178abe9477))) (q (q (w 0x1a7a5adc39316b5 0x18d44a7469f872a 0x20b6454882c929f 0x248a454c62f131d) (w 0x149451f49238c5e 0x28fe1cd8a4e931f 0x4324c3c633130d 0x2ac571410d800a)) (q (w 0x1a7e319869e949f 0x1702571c80d170d 0x1fc2324b8784f6 0x1a125c7c3d50902) (w 0x46c17e82f1009a 0x179c29e853b01b6 0x15942588a770bda 0x18f432b808c8237))))))))) (q (q (q (q (q (q (q (q (w 0xbc60308434811b 0xeea31ec021136d 0x1a164138657870e 0xf8a4dbc2c71489) (w 0x60c22a43e38962 0x40600383850202 0x184a22ac2730ff5 0xc4c847fb8c3e)) (q (w 0x2b0a5cac1bd1323 0x8425cbc02b0ae6 0xee25ccc5df050a 0x2e761aa8b9b870e) (w 0x2e7e3a084810ee5 0x2ac25d0c0631561 0xee2558c29f16fa 0xd541084ba386aa))) (q (q (w 0x243a5d3c35b174b 0x10a43954ba9827e 0x2407a8aec8e57 0x2dfa5d5c02f0662) (w 0x141174bad848e 0x188c2ee4baf85ea 0x177c235857a9763 0x2ece113829f04f6)) (q (w 0x2b5a1fbc3f70a05 0x217e142827710be 0x2ed6113821d1141 0xa7a5dbc0210669) (w 0x60c53d4bb98812 0x2ef611389789777 0x293c5c4cb8907f1 0x2f060318638977f)))) (q (q (q (w 0x1dc25e1cbbd0669 0x17c4d14bc583b2 0x15dc4ed85a0978f 0x15fc55b84f08b43) (w 0x2e2a55bc62707aa 0x2f2623f8b8b8c4e 0x29ea5e5cba90421 0x6e25e6c13f13be)) (q (w 0xe2c1084bcf830a 0x2f4e09a81b697a3 0x162a49ac1ed1269 0x9045bf458b93b2) (w 0x2aee0f68aba97ab 0x2f5e59182250011 0x184a50ac5491429 0x12c436543118622))) (q (q (w 0x2a405180088d97 0x2f6e179832e97b3 0x2f7630983090661 0x1e524d6c9ad0775) (w 0x5144f843498692 0x277e09f89de97bf 0x2f865eb8b1d1102 0x15025f1c13f0379)) (q (w 0x22c42984be58852 0x2fa621485ac97cf 0xcc250ac6271429 0x80c0dd4beb805e) (w 0x1c96392860697db 0x8425f7c4d509fd 0xe141c4832f043a 0x192c30343b18762))))) (q (q (q (q (w 0x6742be84790a86 0x2ac413c85dd0bbe 0xce45d38329053e 0xec44f588830f5e) (w 0x3b407582cf0c4e 0x1ea428881bf01c6 0x9e6097875d0286 0x1e9c1138b8b0f55)) (q (w 0x11e406084990546 0xe1c5cc43b1837e 0xb3c10e83291106 0x7f41d885df1562) (w 0x1ea4167851104f2 0x4bc08781430eba 0xd7c42f42799596 0xefc1de8b47174e))) (q (q (w 0x2df400443b1859e 0xb3c47483290c97 0xec413c8b7b10bf 0x10740214b998f02) (w 0x2fce290898897e3 0x2df45fac21d1489 0x220c16788e90012 0x1e041d8827910be)) (q (w 0x1f9a13ccacb1732 0x3423f3c6270902 0x2fd4565485f813a 0x2d9a5ccc88316f6) (w 0x89c5cc8ba706be 0x9ec56b4b999596 0xcd41678ba71766 0x2b5e16782a3053e)))) (q (q (q (w 0xa7c441827704c1 0x2ece5cc82cf16fa 0x15f406087e70e91 0x1d7413d85dd0bbe) (w 0x2ecc19c8827174e 0x6fc3d78ad70f4e 0x2b2c13c87810762 0xb3c5cc82a3053e)) (q (w 0x9e45658b9912ea 0x4f419842799122 0x1f9e5c187588763 0x281a03ac0750511) (w 0x19bc34b497584d2 0x2b5e16383b88d2f 0x15fc3014b8386de 0x2e6601584748c07))) (q (q (w 0x5ce0ba81730c85 0xcd20bac2d10541 0x292c3594bb38052 0x2fde02c800897eb) (w 0x239249ec6271279 0x239627f8505081a 0x189c28f848d0fd1 0x17dc26c861497f3)) (q (w 0x2ede0118bb697f7 0x2ff620a84130c31 0x1d625ffc02117ed 0xac43a14c01827a) (w 0x1bc625886f09807 0x2bca602c1430661 0x1b0c2334c078292 0x221c2ae4c099036)))))) (q (q (q (q (q (w 0x1e9a443c07f0852 0x1e43a4847300fe 0x2da43d54c0b8526 0xe64605867d0dda) (w 0x8643d5467d8f2e 0x42233ec67d0f2e 0x1e420afc31302be 0x28c45ed467d8cfa)) (q (w 0x7f2605c0050422 0x303659183350272 0x1e9c3d485650de1 0x254460688e30f56) (w 0x302c25e800905be 0x15f42a182a70cfa 0x26fc52b858f0bb2 0xb545fd86130b32))) (q (q (w 0x189430a895305be 0x19f644183b90776 0x574298814903f9 0xbdc0af46f19606) (w 0xc00382110de2 0x16642c789bf0cfa 0x18945fd86130c2a 0xee416f82d50776)) (q (w 0x184a0afc88312a6 0x57e1dc815f0baa 0x84233ec58f13dd 0x254c0af86f18bf2) (w 0x291c0afc3b905aa 0x57c2cd87fa92a7 0x1cac3d4415f92a6 0x1524443472b8f56)))) (q (q (q (w 0x221e3b787490f4e 0x8424a9c3990f2d 0x26640af4a578b76 0x128405581fc97f7) (w 0x8c45aa82a30182 0x21b42ae4c0b800a 0x157608e851114ee 0x192a479c8f31299)) (q (w 0x15743d488f30462 0x6fc605875d0f2e 0x1e442a1844d077a 0x163c30784790c4a) (w 0x17744e685df0c16 0x57c1b7837106be 0x2a045fd838b05aa 0x1d613180748c97))) (q (q (w 0x23ce3d4855d0eb9 0x1e743cd84b10d79 0x134c4aa88f30f3e 0x150c0fc84990aa6) (w 0x1af60df844d08f2 0x254c3cb82190d19 0x5440de468d8f56 0xbc623b84fd05e2)) (q (w 0xfe4346810f09fd 0x1c05082f1079a 0x12840fe80750006 0x11342a984d30516) (w 0x163c3078b550d7a 0x27342ef83bd0afa 0xd7c19c861d0bba 0xe2c16a815f06e2))))) (q (q (q (q (w 0xbc63258a8117f6 0xbc4312860b0bb9 0x2a045fd82d50716 0xc3c108415f82be) (w 0x177431282d505e3 0x18b44f445539232 0x18b428f87f48c97 0x21244a9868d8eba)) (q (w 0x1af65d287910f5e 0x1dbc0ee81d90e7d 0x1af410883670f37 0x14c03b479d952e) (w 0x842424c19f0332 0xb3c3ce8849061a 0x1e7612483b505be 0x1d72479c62d0fed))) (q (q (w 0x7b413c88f30a3e 0x1af43d78a9703ee 0x147c3d746bd837e 0x23cc3d74a818eba) (w 0xdb41ad89531502 0x1af60df87910d7a 0x7b43d48a970ab9 0x1e5c3fb8acb005e)) (q (w 0x1ebc31681bf0eba 0x984150455d9502 0x15725d2c0030046 0x2e9c251821106ce) (w 0x5dc3b7455d8d7a 0xef423c855c8d7b 0x16ec2dc879d0bc2 0x2ec22a9c15f0aa6)))) (q (q (q (w 0x18b42ad43af875e 0xb545d3455b8a3e 0xebc2a986210bba 0x21442ad875c8abb) (w 0x254c3d7862d1036 0x157410883670f22 0x176c16782d508f2 0x150c31089190bba)) (q (w 0xebe0af83af0aa6 0x154e1d78bb10771 0x45403d82191131 0x1d743a487ab0f02) (w 0x157658686748ab7 0x7743d38481110d 0x1ea23cec76f0e92 0x15d451083cd14f2))) (q (q (w 0x2c4c54f8b02910f 0x1eac08d87a90292 0x1b54389879d110e 0x254c36f8ba90d92) (w 0x1a3428f893d0732 0xe1c1dd81f10eba 0x2a5c108876f03ba 0xb6c0af87af0e92)) (q (w 0xb3c3c882d505be 0xebe1d789350aa6 0x84c10d85770f55 0xa4c0bf817d04ae) (w 0x19ac32681ab0522 0x1ec0e8881b0cea 0x8443c0862d05f2 0xebc13c87af0e92))))))) (q (q (q (q (q (q (w 0xb7c16a82cf0f22 0x57c2a982a705b6 0xebe24c85e08437 0xea2346c1f30779) (w 0x165c5434919855e 0x2a1e044889892a7 0x59c20b80bd0081 0x4b40dd81b701ca)) (q (w 0x16c0288b2e817b 0x33c12582e2961b 0xd044c6424b81a6 0x2cbe16683bc85c7) (w 0xef25d4c09902e9 0xf542324bb185a6 0x302e2a1819a97f7 0xcd249dc51b1275))) (q (q (w 0x2e142d04c0d8272 0x19c0ca4b858aee 0x21de0c18876981f 0x6e2459c0971165) (w 0x1bec2d44c118132 0x304e05182a08b53 0xf8260acb1716b9 0x230a35cc6430d72)) (q (w 0x209c52f4c17830a 0x30662c7861294bf 0x1cca5a2c21f1689 0x1a843a74c1b8afa) (w 0xe141b3891e8d43 0x87c2048ac6923f 0xa76109829c8813 0x2fd2563c1250c6d)))) (q (q (q (w 0x131c2fa4bf5890a 0x3076153898c898f 0x260a60fc1f11571 0x10042c649838cda) (w 0xf2a610c56d0ae2 0x114e2ef88ab08a6 0x2b1a1d7c2df075d 0x74c3c34ac7823e)) (q (w 0x30962fb88d49847 0x131e2f484c70bd9 0x19022bcc5790e5d 0x114a397c0850102) (w 0x16f44fd445389b2 0x2bd22dec5df0bc2 0x2bd62de89fb8936 0xcbc5be88e915b5))) (q (q (w 0x17b2474c22715e6 0x106430a4adb8aca 0x309e50285f90b3a 0x16da128c25112d5) (w 0x13842fd47058e0a 0x1bcc610496b833e 0xc2c1974c298c8a 0x8745bf4c2b860a)) (q (w 0x8445238bb0985b 0x30c616c8a46985f 0x1f02619c3bb077e 0x157c2b0850f0902) (w 0x11c61e68470986b 0xe0a15cc2b90755 0x1a5e17d83838d2e 0x235a406c0a31019))))) (q (q (q (q (w 0x9f44214c3787aa 0x143c3aa4c39850a 0x298a61acc350abe 0x1d4a531c77b173e) (w 0x2db65b6874d08fe 0x243261dc4810ea1 0x1f4453490d82ee 0x1da454c875a987b)) (q (w 0x1da446f875e9533 0xb2410e82a28ed3 0x30fe15787d891bf 0x31062fc836b0c29) (w 0x1cb639685490fdd 0x177a3f7c80f0ba1 0x86433f480f8b76 0x27be12089ee8cff))) (q (q (w 0x130c21c80851721 0x14f429f8acd096a 0x1fd436b84031026 0x152439a89e90cea) (w 0x152448644c382ee 0x1b4429a84ee921b 0x2e4640d87f5132e 0x310e10c83d50ffd)) (q (w 0x298e61a854914c5 0x1d2a4acc2af12b1 0x128261ac7b100fe 0x152c3594c45889a) (w 0x88c5bf454b8a9a 0x84c19c83348a9b 0x1862623c2930756 0x5f43544c498b1e)))) (q (q (q (w 0x31363358acc9897 0x27a436b84390a7d 0x66a627c5470e6a 0x1bc0cb4c5180da) (w 0x31461c88c5098a7 0x59262ac105032d 0xe3c0cc4c578206 0xd845074c598206)) (q (w 0x18bc15782e2941f 0x59420d89be98b7 0x18cc61f4c5d82d2 0x77c0f38740987f) (w 0xd04287860698bf 0x2540da4c618c6a 0xe3c10840958266 0x318e0e38770836b))) (q (q (w 0x2602632c5490ee1 0x15244924c678b72 0xa1614285dc924b 0x1dba13ac2750421) (w 0x71c3b74925924a 0x31ae10c8b6898d3 0x1eac3d686030f5d 0x15243458acc8c07)) (q (w 0x71c0e887408d17 0x6ac601878a98db 0x300e32688130526 0x31be106820f05c9) (w 0x2b466368ad10e85 0x31c63d380890f01 0x1a2a583cb070f59 0x2b343b74c7388fe)))))) (q (q (q (q (q (w 0x1cb60e3872c98eb 0x1d7a63bc2d50771 0x1d6263cc1d3039a 0x2e4263dc1d303ca) (w 0x1dea5c8c511022e 0x71c3ab4c7d921a 0x7643b54c7f839a 0x7f2640cc7f0eb2)) (q (w 0x320e1dd83b905be 0x32163b0851f0f81 0x31ca643c88f18e9 0xd645414c738112) (w 0x322e169868c9913 0x7e44644c8d8716 0x78c3ac4c8f85b2 0x73439f4c9183a2))) (q (q (w 0x1d92648cc910e86 0x7643b94c938a22 0x30ac5bf4c958ec2 0x66c26f810a992f) (w 0x1a3c4d544df832a 0x11e44d5c737114e 0x7e44e34c998fee 0x294e1c68a52938f)) (q (w 0x326e447887f0f4d 0x327e08b8c9d839a 0x45c28881cd1931 0x2bb264fcc9f111e) (w 0x328619a85050056 0x1672651c47f0fed 0xd7c4c486130a4a 0xee413f819c9313)))) (q (q (q (w 0xa0c1dc4ca58712 0x7f2141c2d301a2 0x18242ba4ca5994a 0x11242ef4ca789fa) (w 0x140a654c73d10b6 0x1ac0ce4cab94e2 0x7e44be406b8712 0x93c20d850292fb)) (q (w 0x1ec3a4424f8086 0xe145d1441b835a 0x83c4d782e503fa 0x84424f8282870b) (w 0x7c41e85330792 0x3d4058850509fe 0x7e19882f5000e 0x2012058c3ed1955))) (q (q (w 0xa0e1f68a7113ca 0x20f64f8822b0011 0x193414a804b0355 0x20440d86750cd6) (w 0x2c4c5cc8b0294e3 0x8342a64b9993e2 0x270a655c35b0a9b 0x32b61f6897f09aa)) (q (w 0x31da657c3ed0a05 0x17bc3004c778716 0x1b7c2af85430c4a 0x106c33386650fbe) (w 0x320c1dc8a530baa 0x291410d857d111e 0x32ac0af8c770f5e 0x199e0af87ae8c03))))) (q (q (q (q (w 0x199c45ec64f1179 0x43c3008a458672 0x180610d857d111e 0x320c2ea89bf0c49) (w 0x8441c38ba30612 0x86c2c88c770662 0x86c2be8601148a 0x106a300c88f1956)) (q (w 0xbd41c38ba305be 0x1782522c10f01da 0x256c19782db048e 0x81407e432f8516) (w 0x1b1c328865b006a 0x133c0c880d9091e 0xce40ac8157080a 0x1ec0428a45065e))) (q (q (w 0x43c43f8997114e 0x19ac32f843f0b86 0xd623c888f1036 0xc2431285d50435) (w 0x154a07ec3871746 0x1411782db048e 0xcc419a80fd05ea 0x199c2be88bc8323)) (q (w 0xd40c883390436 0x18043fa87f70a86 0x5540e6888f0516 0xd40af8a80806b) (w 0x31c40d6403582aa 0x5c46014191911e 0x158c03582058dd2 0x223c5b681fd166a)))) (q (q (q (w 0xcbe336841a80d7 0x1dea247c90d0eed 0x154e3e087cd18e6 0x13fc282840d0a65) (w 0x19462bf88bc8c03 0x1eac3d687950e91 0x43c64e465b8f5e 0x12f44c580368ccf)) (q (w 0xc4c5298108806f 0x202a1c2c387070a 0x2f444f546c787da 0x1b1c03c8899054e) (w 0x25fc6538521070a 0x2be4109832b006e 0x43c3d483ed0286 0x1ea201bc54d0516))) (q (q (w 0x168201bc0370506 0xdc1af835b0652 0x327c0e681550cce 0x2fcc25e4037806a) (w 0x7f2195c0f516ea 0x27ac52a889b05a6 0x84430f80f101ce 0x15cc502861305ea)) (q (w 0xcac27f850513fa 0x1ea419a83310a9a 0xdc64f815505a7 0x1f1465187ba870b) (w 0x170426986248ccf 0x112c25e820f070e 0x1e5607a8b7505ea 0x1eee10783871701)))))))) (q (q (q (q (q (q (q (w 0x7c0788ca5135d 0x13643dd82f50422 0x18041e484db09ba 0x8ac198854d09fe) (w 0xcc41c28795066a 0x1ea401b81550516 0x15d200fcc9f006a 0x321a1c2c4f51686)) (q (w 0x25f406880790cda 0xa041de806b09eb 0x8441c58625050e 0x12f424f84d709a6) (w 0x1ae447883d0896 0x16fc31285430fe9 0x223c03584b70796 0x279456782110716))) (q (q (w 0x93c1098355070a 0xd6c1af85a10456 0xe1644784f480d7 0x2cd42b182050339) (w 0xef41c28b6d03fa 0x127c31282870502 0x1c2c1e484dd09b2 0x13fc2828601081a)) (q (w 0x93c108838b00d6 0x223c2d082130456 0x7c1ad835f06aa 0x327c0e681550f52) (w 0x1ea200fc037006a 0x2c6169806b8162 0x7c058835f00d5 0xd464f8155006e)))) (q (q (q (w 0xa9c5438762803f 0x84c2b989eb1386 0xb4c5bf861f021e 0x2dac30a85f90bee) (w 0x7340aa8a810a0e 0xdc1af8a80806f 0x32b43d4403782aa 0xa0c28a406b8c2a)) (q (w 0x1ae283806b0163 0xdc035835f0161 0xd464f8155003e 0xcc41958ca0803f) (w 0x328201bcc9b021e 0x326c08783310f2a 0x15fc3de4037806e 0x321c40c88bd0112))) (q (q (w 0x19ac5b6897d0aa6 0x84440d87f70fea 0xce41aa835f06b6 0xde4478667006e) (w 0x8bc4ad800505e9 0x18542fc8b7f048e 0x1b0c4c2406b96d6 0x21fc23f881b021e)) (q (w 0x1f6c28a8c850112 0xd7c03540b18a0e 0xa2c01b85070162 0x327c0e68155111e) (w 0xbd201bc01f006a 0x2c64ad89890bf2 0x816120861f13d5 0x834127cb7f12f2))))) (q (q (q (q (w 0x229a058c1430162 0x1acc3218113010a 0x206424485eb098a 0x1fdc3fa8a710e2a) (w 0x9044f5838d0e6a 0xbd447780d7045e 0x17bc2fc8b75086e 0xba4109897913fa)) (q (w 0x1ea40588331066a 0x2c614581cd00d6 0x133435981730edd 0x206424784890fda) (w 0x229c529808518fa 0x1fd421f832f132e 0xe3454b41738fee 0x23bc11782410772))) (q (q (w 0x43c19883350f2a 0xa2c3d487f502e6 0x2c60e681550162 0x2c4283806b1501) (w 0x17ea035c28b02aa 0x662058c70b17de 0x1944247417383f2 0xb4e3fa8c7d1032)) (q (w 0xb4c0b9c38d02e5 0x55c197817101ee 0x150c40d865f132e 0x2a5a169c1cd0fea) (w 0x1b3407880e7033a 0x2e641088005050e 0x2c452385430c4a 0x1fd423c82d3021e)))) (q (q (q (w 0xa2c0e687a90fee 0xd7c1ad83550672 0x1ac1af8a8100d6 0x554447801f006e) (w 0x7e3c08035193e 0xd601484f91209 0x29da01bc28105c9 0x4bc487406b8da2)) (q (w 0xb4e015822e850f 0x2dfa195c57f0fdd 0x1d72197c95b175e 0xe344d9801f803e) (w 0x123e15886e4870b 0x223c1c284c30edd 0x6fc6198c6c893f 0x7c1ae8385093e))) (q (q (w 0x7ec49f401f8f02 0x1d042468778870b 0x13160c28692893f 0x13d63ae85110f51) (w 0x154e004822b1645 0x6ea2f5c1451351 0x1d720d8c1b10292 0xa141de465b8cb6)) (q (w 0x29ac004428585aa 0x2dca333c059015e 0x10a349c005045e 0x105e06680d3082e) (w 0x5240db86670375 0x1a4c58981ba8ef3 0x2840de46938292 0x94e1298bf08f2b)))))) (q (q (q (q (q (w 0x305a3ddc14917d5 0xd645ee47db83d6 0x40610781009033 0x129240bc633102d) (w 0xe5445b44a58c56 0x22660a48baa911f 0x2f245bc1e317f1 0xe6433f40bd800a)) (q (w 0x23be1cc8c5a8cff 0x1b923f4c62d0fd1 0xe4c17146e58c62 0x466105811885c7) (w 0x2ffa482c1f11095 0x7b4080490d81d6 0x205e1ca88168203 0x2562487c62d1275))) (q (q (w 0x18bc171493b8c66 0x24fe16b8af485c7 0x310a43fc39d10fd 0x71c34549598732) (w 0x71e0e384c28d17 0x2da261c48117f5 0x9456c40b7878e 0x9ec10849858c7a)) (q (w 0x1fdc2a4849e9313 0x1ac43ce449f8fea 0x1ac62af86df0f52 0x2d45b286c9110d) (w 0x2a5c2af86b10dbe 0x31bc5bf8241065e 0x2a5c35840b58516 0x6fc05a821b0bb2)))) (q (q (q (w 0x7c428a81f303da 0x1d2205ac3b9003e 0x1b92358c7ad1476 0x1d24158879d8afe) (w 0x221e3d687ab0f5e 0x46a4c5c2110a9a 0x1b7c36486d50e26 0x1ebc3ae8a97127a)) (q (w 0x46e28a87a90f56 0x46c389ca970fe9 0x262c49c8515062a 0x145405a83870716) (w 0x7c0f681f303e2 0xe2c1c38211037e 0x162458a40b5816a 0x22dc13285b10b0e))) (q (q (w 0x84415887450dca 0x1eb43d787490eba 0x1c922c3c49f0563 0x1ebc10d8a970afa) (w 0xce41ad83550b0e 0x7cc0f681bf016a 0x2d600f81f10a2a 0xefa1f1c3e30edd)) (q (w 0x8441dd838717aa 0xeec2c3c3870716 0x25ac31245b1816a 0xb9401b827f0e8b) (w 0x150c24f838d077a 0xac614582b10fea 0xac4172cc8d0421 0x78c3ae42b18a2a))))) (q (q (q (q (w 0x1f6c00448b78e92 0xac417288b6927b 0xce41ad835506ba 0xac605a801f0b62) (w 0xefc1c382db0421 0xac45d383bb18ee 0x2d4158888d016a 0x8342a6824e816b)) (q (w 0xa3a127c15f06be 0x1e9c03f84630b4a 0x18642fb853107ca 0x15f432688850c26) (w 0x123424786e90dbe 0x1eb43a486b1120e 0x84c0af81f103e6 0xe2c1dc82a716fe))) (q (q (w 0xa2c127832f0422 0x13d405a835f003e 0x2e8a127c01f03e2 0x93c147c38718de) (w 0x57c00f828b03e6 0x161c52a424f816a 0x6fc12742b186be 0x2dba05ac0b50562)) (q (w 0xd5432b424f85b2 0x7cc0df88868563 0x24b421242e5803e 0xbd400380f101ea) (w 0x10943dd849e884b 0x6fc0a482e50536 0x2d40f9828f03da 0x7c4540828b003e)))) (q (q (q (w 0x2e5457642e5803e 0xd6c5d6448f95d6 0x32822c3c59f041a 0x86a2cfc3310cc6) (w 0x7c0a482e50b0e 0x11a42814587816a 0x84407e869b0896 0xcc463b83351796)) (q (w 0x32ac0f881ed0292 0x2a9428240fd8436 0x109419b869b0a06 0xa6c58880fd06aa) (w 0xa2c17285870436 0x7c40f980b50292 0x81419740fd803e 0xbd4002842512f2))) (q (q (w 0x5241af83350662 0x3f40f9815f051e 0x3f600f80b50516 0x1a4c589835b1799) (w 0x842102c1490376 0xa6c3338c8d049e 0x6dc0dd82b1040a 0x2edc00442058292)) (q (w 0x6dc0dd8059179a 0x3f4102424f8292 0x7e145801f016a 0x154a05ac5b30411) (w 0x51446c40fd979a 0x1ae035881a840b 0x1d620e4c1c90e81 0x7040e4428f9256))))))) (q (q (q (q (q (q (w 0x89c2d041c9851e 0x1eac3ce874885cb 0x143c3d444258f5a 0x1a0a234c4250897) (w 0xe2443240018002 0x154e39287ae8713 0x8422c3c20d1859 0x16c632d85a192fa)) (q (w 0x1dbc3a4807b1599 0x199e1ad85868cc7 0x256a341c01f0f21 0x7543a14693932a) (w 0x7260e4828f0ed6 0x2e720eac4690f5d 0xa3e0ea8211054e 0x199c5bd81bf03e6))) (q (q (w 0x2cf41df44698d06 0x11a634184690562 0xadc15e83490c7d 0x1eb43d5875d0e92) (w 0x7561cf81d50f5e 0x75428a81ed093d 0x6fc234835d03e6 0xe84341828b0342)) (q (w 0x219c10841d5862a 0x11a41aa835b03aa 0xe3456b41d58d06 0x2dec0df81fd051e) (w 0x46a0fec65b0672 0x6fc18a81fd03f2 0x2dec2c3828e8237 0x6fc08d835d03f6)))) (q (q (q (w 0x26aa08dc1d50d06 0x1d3c3a1873f022e 0x1fdc483847916da 0x7e628a881b10a2) (w 0x1fdc08b8c9916d9 0x7e43e2878b0ece 0x7540df811b0a2a 0xe1c16683b883ab)) (q (w 0x2dec2c3821103aa 0x1a843e141d58d06 0x1ebc28787c50a1e 0x8441c383b9054e) (w 0x7540fd81f7093e 0x46c31488af037e 0x7563418b7b0b0e 0x1eb43d786510f55))) (q (q (w 0x75419c835d0a2a 0x112c3d7411b8236 0x7e6333821083ab 0x46c0fec8670562) (w 0xb1c1df411b8d06 0xa9c1668424851f 0x16c454b85528563 0x15fc1088b7b0672)) (q (w 0x2dea15bc7af0f56 0x2e7410882b706ba 0x1a0c33387af0562 0x1a0c0fe87ad037e) (w 0x84c38c85ec83fb 0x13fc19a82e90952 0x15fc09e835d0762 0xac63d5875d0aca))))) (q (q (q (q (w 0xade1e682130f25 0x7f4283851f0561 0x23c42b8411b8236 0x140c25483cd0bda) (w 0x46c3d741fd89fe 0xac65bd82108237 0x2aba08dc11b0f59 0x198c3c042bd8426)) (q (w 0x2d9c5ce81f88693 0x46e08d8683059e 0xb920fcc38b1761 0xd5608d86830cce) (w 0xcdc07a80b70c01 0x30423583f50286 0x203c012800906ba 0x2df41518b7f111a))) (q (q (w 0x89c5ce82110af6 0x32ac2c88683059e 0x30608d83550436 0x93a08dc1d1120d) (w 0x8745be424f805e 0xd6e23f8bfa86ab 0x1e0a1aec34f0d3d 0x7fa1cfcc7918f6)) (q (w 0x7fe06a80d100ce 0x1d2a234c245045d 0x7943ae449f83c6 0x29ea2c8c7a50aa7) (w 0x2e2423a45b183d6 0x2d5c0dd4601813a 0x24ca31fc1bf026a 0x13c43d446638132)))) (q (q (q (w 0x27c2333c10f027a 0x1092350c33701ea 0x24f2212c749057e 0x1ddc3a887891202) (w 0x77c0f381d30656 0x1ac615781bf0ab2 0x98238cc0990405 0xa8c15282c300c6)) (q (w 0x239c1e68abf0426 0x11e423f87a7156a 0xd3c32d89290132 0xe5c3c087ab0eba) (w 0x4d433184248cb7 0xe5c3c087f90cb6 0x2d82212c0c10f4a 0x6043318749057e))) (q (q (w 0x2a040ea8827026a 0x6061cb87810a0e 0x2f4c31f81830edd 0x10940df859103be) (w 0x1e941cb87810302 0x6063d680c10ff2 0x151c24480851895 0x23cc45389970be2)) (q (w 0x6b2212c7ed0fea 0x11fc04488310cca 0x1ac3c3465b855e 0x1ea428a806a8ccb) (w 0x1ae08781810292 0x1a7c1a784250eb1 0x1ac3d287ab1502 0x1140c087910182)))))) (q (q (q (q (q (w 0x32643d3406b821e 0x1e9428786650cb6 0x1ac09a813d0f52 0x6043c880c1021e) (w 0x109653085d080d7 0x12141a6834708a9 0x1c2441888170ca6 0xabc3278c3f0d3a)) (q (w 0x194e4df8c5088ab 0x92e067824b007e 0x1ae003806b1605 0x124c4df8c550795) (w 0x19c049824b092e 0x2f4c461873e8497 0x11fc19587888927 0x2ce43b5824b0f0a))) (q (q (w 0x74c0f28493073e 0x1e9415781df03ce 0x1d7a125c1bf0f22 0x2f4c4618493893e) (w 0x92c035465b837e 0x1e92035c1810182 0x6d40cc424b8182 0xf401f89bf18a2)) (q (w 0x145c2f887ec836b 0xabc195848908aa 0x3fc0fa816488ab 0x1eac22a87908be3) (w 0x6d222ac1810496 0x1dac09785f101fe 0x2453d839f1672 0x15fc0df88bd0672)))) (q (q (q (w 0x29ec3c4832b0ab2 0x6fc0ef81d30012 0x1ac12582af08aa 0x1ae0c087910182) (w 0x141c28784ff0f51 0x4d40ec875e8497 0x6fc0c281bb0ee2 0x318c3c1469f80b2)) (q (w 0x250423480d08e4b 0x11a6075800881a3 0x1e760c281350ead 0x1b443c284710ccd) (w 0xcac40d847908fe 0x1843ce839f0f12 0x1e441578b0300b2 0x11540f281d303be))) (q (q (w 0x1c06081810f4a 0x1ac43c8447180d6 0x6043d2845508e2 0x11fc46544718182) (w 0x74c0f382af0656 0x240c187768ccf 0x77c0df81bb0cce 0x1e44238878108d2)) (q (w 0x1ac3d2845503a6 0x1ae3d680c10302 0x129222ac10f1605 0x292c32287d904e6) (w 0xd341a384cd0d66 0x193c38486510fda 0x121424487ab08d3 0x2a02238c8f30fea))))) (q (q (q (q (w 0x84c4f844a5827a 0x140c1e687ab0f26 0x141c28787a9094a 0x1cdc376800708e2) (w 0x11c60c080c10f4a 0x1fd4242848908d1 0x265c3f3446991e6 0xaf43c944cd821e)) (q (w 0x1d2c04e8475079a 0x328c48384790f62 0x1bb432786df11e6 0xadc35042bd8e6e) (w 0xade0a1824b0a06 0xaf4283850f0f52 0xaf639b86ed0012 0x143c3d482b70011))) (q (q (w 0x1bb415e84690a0e 0x60406087ab0e6e 0x1daa15bc47100d6 0xaf639281df03a6) (w 0xc1c0df88c3181e 0x29da234c2f5060a 0x74c3c244718a1e 0x207c23846678f62)) (q (w 0x143c328833908d2 0x6fc33b8b390f52 0x1942358c81b0da2 0x84c19c856f13ae) (w 0x15fc23489f10662 0x842392c7370dda 0x140c329c5270ca6 0x84c10e856f079a)))) (q (q (q (w 0x4f415e8b39037e 0x4f43924793873e 0x19dc59c839f0d62 0x74c3c446b1837e) (w 0x19dc35887258f6a 0x17c2358c009037e 0x143c3288339036a 0xcd23f3c0ff0f52)) (q (w 0xe7c09782870f26 0x92a3f6c1bf14f6 0xd5c32887930d42 0x1bb43f387ed0672) (w 0xaf459c857f0e6e 0x6fc53d839f025e 0x1ac453d87250182 0x6fc03581810182))) (q (q (w 0x7943ab46b1856e 0x1a7c0c2879383be 0x11c231fc0070c7e 0x1ea440d86d1021e) (w 0xc1c62e819e8fcf 0x6fc19882f5060a 0x1f9c15e839f000e 0x1ea428786510672)) (q (w 0x1f9e5f287b0860b 0x1f9c3f6c1d30f01 0xf3428284770952 0xce419a82130ade) (w 0x15ba3f3c39f027a 0x17441e682a7053a 0x194428385590a06 0x1bb4182813d0fce)))))))))) (q (q (w 0x206c39b87090db6 0x1c941cf857f0c9e 0x14c02c805f0c7e 0x59214ec17100c2) (w 0x2643cd8169119e 0x2eec19681bb043a 0x2407880eb01ca 0x6fc28786510672)) (q (w 0x1ac15b86b1053a 0x123a182c0c10302 0x6ec0798bbb0156 0xcb63d48b1d0012) (w 0x240ef8bbb0eed 0x6fc19683050f6a 0x1ac15b86b1053a 0x182c0c10302))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1992482575180009390086),(7,3033022500816123363345640462213086264139325454),(15,106115154051119),(23,118209916428351),(24,183623811194950),(25,5679292589441038684265956960772106),(26,119310837670039),(27,8855504605810728960144),(53,614090803521052022405155782777),(58,4787153802823830214726680507973770),(70,23575750664013640577925126),(74,5903674260600472608903),(88,1117027412192166038),(89,183623811194894),(90,1819516379179941928),(91,117112015798416),(94,65289705754905495026737299),(96,136352395354240),(104,569515288634114005683500318854),(124,968361891486474387),(125,74960522106096258303393944),(126,8523224525001301680266),(128,7121258451406152687760),(134,55616823422433217888854151),(140,6826083530126795202702),(141,1585329197147217937),(175,16712081601),(185,8117436673482283974801),(186,1085463728873414798),(192,614090803521052000414520516671),(195,10604478619),(196,3383607),(200,86445796872598936122286102),(216,7932924198398517723281),(217,12215238719),(218,48362825755862776975335561),(227,576494840318255133),(228,711654513233231905),(234,16644751449),(252,106114483224721),(254,916183835901998727114280198242),(255,4219216619733198953004432920502408),(258,932345738918355079),(260,222104838832168),(269,16175136961),(293,115458788237401),(295,968374535937318975),(296,127006009647273),(297,128103306305670),(309,1585329197416046624),(314,98967926169768),(316,132504104452159),(321,1117024664487125199),(322,1085495066498539680),(323,828762948898070675),(327,869295894897696928),(333,127005875232903),(334,313091682751276507700264182331887277555745),(344,869295895233290408),(347,5030631862444457987395752072978464),(348,792320313167227027617246085137),(350,105563720744993),(361,1035937327380496551),(369,544971292731113504),(370,9150666051476381884584),(376,134702590951592),(386,5030631862444458099989041761951857),(392,1121523863249158325),(405,38690090848697359413002288),(406,4665407347790670929089656490344534),(407,8486331036855224877224),(420,86444025976213989077934112),(424,510083890325488161882828259462),(426,824255500577480843),(429,12322934004626561294350),(430,299615645461891771488432029721),(441,1121523315305160857),(449,274748167525040156),(450,869295894494912657),(452,869290946961080477),(463,105563720712225),(471,1085495067438227601),(472,968375087236792473),(480,869298093518282912),(481,220457719136328),(487,3210111814629904146450),(491,203426093613138),(497,5755780515597572636698),(498,136904701501641),(500,1121523315238314134),(507,69521204589668203077222534),(516,1040428282691289257),(523,435805674616520401644369838214),(525,86443509043988231910318102),(527,65289669010057027776749704),(530,38689795660251537076518944),(535,224855161192454),(541,199018182058061),(549,14362288217),(553,1085489020795486384),(554,8486326528305513152535),(564,58035043969515205101183009),(568,188024609234966),(585,864774701003046945),(591,864770297587572761),(593,12416573609),(594,1117010917370028121),(597,3210107309380807507974),(609,12322888959833657188366),(610,932333094467510411),(611,13726043988679308247090),(614,3712072192162342312027991060987928),(623,465519862336850895076083253388),(630,26599578134329822517215302),(634,14362542169),(650,136353804386393),(661,136903761952921),(662,1121502421899804825),(677,224306613780509),(678,127005942538409),(681,10201079841),(685,569500176249608451299834454048),(686,4722645732437975711782),(700,1085497268072161446),(707,101167352111273),(709,36271648864101102147436584),(712,12886147105),(719,69521167655635563243274390),(720,869293695404581009),(724,233653469462570),(728,6752224489640446550161),(730,126456051818550),(734,9187564032779745624237),(747,15906513073),(757,824246703410520199),(760,55616380669045303061651592),(767,911162559004888571988586995760),(768,569517103277402185117482434694),(769,113648177709826065356980280),(788,28455206974),(795,213856219643910),(796,8486466158039661658246),(797,216055242899462),(798,118211594018951),(800,222652312666118),(801,224851335921670),(802,224853617901608),(803,3449143),(804,2596428235151315392007591835336736),(805,544986137815924768),(806,3547439),(807,27717009470),(808,38690090848697359949873208),(809,4401815252617165904844101801681041),(811,106115221594272),(812,3514641),(813,58035191565990190557691937),(815,3514649),(816,3547417),(817,788217356233130129),(818,64683361097019088041132054),(819,927847086958428193),(820,2482463),(821,3514655),(822,19261292606),(823,220455571390504),(824,36269877760486248263516184),(825,179775788908616),(826,28992077886),(827,788217906391629963),(828,3186987),(829,1697298636805591089158),(830,9187564043223361241256),(831,4722830383871055749134),(832,2596428235151315378489095767769102),(833,106115154428032),(834,869294244623491135),(835,35364179619045444287881234),(836,2810167),(837,4722726804926775926798),(838,869298093987979409),(839,3449175),(840,3547447),(841,8486331036855090684078),(842,3350841),(843,274747617769226268),(844,3187015),(845,136355079839911),(847,58035191565990740313505825),(848,116010759012502),(849,2892097),(850,3547457),(851,218258695880776),(852,3099395317538511470598),(853,222656742391880),(854,12987471686733138960464),(855,64685206127272410331078795),(856,5030631862444458077471043625099377),(857,224306009833544),(858,1504258906229702735),(860,30830781564451929039388678),(861,3023183),(862,10469236763),(863,12886392895),(864,3481935),(865,3514703),(867,8523373161384681005198),(868,3383639),(869,396364600931041306),(870,8486326530506415587462),(872,3514711),(874,3383643),(875,3416411),(876,3800398617789019242522),(877,3514715),(878,1085489020191482032),(882,4169432583401338306577),(883,36573880323514957748928556),(885,3383655),(886,3449191),(887,3416427),(888,136905640738984),(890,3383659),(891,1085481323139809415),(893,3481963),(898,4132561606655254822952),(899,1035943925054292115),(901,136355885293748),(902,103915594293390),(903,38688873214956512337248288),(904,179773641162792),(905,702631916520063008),(906,3416435),(907,3449203),(908,58034896427094960380248207),(912,21542993982),(914,1035933478015516705),(915,1040449725315760270),(916,132503232192657),(917,1035945567945613326),(918,4722762847469300867101),(919,1823983689688825871),(920,508957341333971006),(921,132506721845357),(922,27918336062),(923,28186771518),(924,9150670554527931408584),(925,4722830402015615115326),(926,1040449725382910156),(930,614089594226320047600206848140),(945,963883580156223566),(948,1116998270905163831),(956,571993284664942018605995917446),(958,105564794503231),(967,105565331505215),(969,85772108046369),(970,932332544376094859),(973,85772108693537),(974,55314223010125689078906904),(989,968374537145278527),(995,1103483076057931942),(999,864786795631353905),(1000,12322934004626561294410),(1001,14832836817),(1002,113813011112078),(1003,1117019161626460249),(1004,4722659250934311682080),(1005,87421711687819),(1006,932357836364963985),(1007,3449209),(1008,2596448045819606860651415803920416),(1009,824254949143756935),(1010,119311441690777),(1012,4464634531778367258656),(1013,1585315452715278367),(1014,10603733025),(1015,4722875446807511941168),(1016,4722762847470307696671),(1017,4722911482202137542712),(1018,576511335744389152),(1019,576509136184262688),(1020,12886327359),(1021,136904768463032),(1022,3481959),(1023,576517381850382374),(1024,8486150848330982481935),(1025,100617260548153),(1026,1117024664487002310),(1027,972895730972352647),(1028,1040449725315334286),(1029,977397681265098894),(1030,932341341543014539),(1031,132505111232685),(1032,116562259992721),(1033,3547423),(1034,91277699689437103546294314),(1035,11806425149669892284448),(1036,1121523862846480534),(1037,28723642430),(1038,114363101986887),(1040,1585329197147168785),(1041,968386083359498375),(1042,12214345791),(1043,12416393279),(1044,11677474879),(1045,4722911466258682069024),(1046,9150666042123619909664),(1047,114363102494918),(1048,1020099166546521173416250572832),(1049,968374535870169230),(1050,11437526296992653131814),(1051,1842020078430904330),(1052,132506722082992),(1053,118211527385238),(1054,1040432129304051850),(1055,8892366588004559020166),(1056,1288059732078305294),(1057,1121528814205984944),(1058,127558852468911),(1059,1121523864993988761),(1060,544755279439118145865691332752),(1061,968361891486441614),(1062,932341340871843994),(1063,55314591967526261657600136),(1064,3514721),(1065,2892123),(1066,1572993),(1067,716158662817759366),(1068,87421711769734),(1069,1040449725382910154),(1070,106115288629401),(1071,62871780364736984255660168),(1072,3481903),(1073,792729753295634571),(1075,106114617548960),(1076,1040432131183337622),(1077,1117010367546597430),(1078,2892119),(1079,1121530462063755417),(1080,932341891634380959),(1081,10469253145),(1082,213310893555784),(1083,720663362091032723),(1084,932332543839166598),(1085,788217356300238987),(1086,7084265876919165763648),(1087,4722722293080878473238),(1088,932341340804694166),(1089,1085473625686343855),(1090,3383631),(1092,27808540869951695685419030),(1093,936862535235526795),(1094,132504104575136),(1095,96718788228417968880746513),(1096,11678236735),(1097,55617118610871343442477204),(1098,1040432130981970062),(1099,8117288055794293702795),(1100,569517405434962017292318195775),(1101,923333041904107668),(1102,972895731307430035),(1103,118211795427475),(1104,9150670557827942449320),(1105,16443138194),(1106,869295345141883022),(1107,4722645723640808783886),(1108,4888645085047202400040100240490528),(1109,132505715417264),(1110,8855414550312466382990),(1111,3481969),(1112,131955691233424),(1113,1040445877024596103),(1114,1116994424628682904),(1115,10201727009),(1116,968361341596418201),(1117,7084382987553988771984),(1118,4722911475605067776056),(1119,118208171532426),(1120,113812742193233),(1121,720663361889640587),(1122,1918659564040838266886),(1123,1918673076490464280582),(1124,1121502421899878560),(1126,1693419988129865753),(1128,936862532081139847),(1129,11879669898),(1130,132505379938511),(1131,13208332681418425950255),(1132,932333094467453063),(1133,199027510231114),(1134,132506722107441),(1135,824254950418817166),(1136,932336942758183047),(1137,118211594215559),(1138,995413729243398294),(1139,936862535503962271),(1140,1040432681274704047),(1141,8855301946026721869968),(1142,9150670557827942711496),(1143,4464621008333423632416),(1145,544983938792669216),(1146,136903694680169),(1147,9187577558973267247304),(1148,233653469265962),(1149,15680011712221449371662),(1150,932356186829086879),(1151,69519986919883712622649478),(1152,69519986919886462005698694),(1153,106115020226720),(1154,968380033428299918),(1155,1585329197147226129),(1156,136905573990569),(1157,118211594494102),(1158,10403111055),(1159,1585333594590093344),(1160,576511335341735962),(1161,576511335341875262),(1162,3099408829990284967942),(1163,73752592532275843088703636),(1164,792320314938127972792055226400),(1165,1121528813870252208),(1166,38688873246482259215908886),(1167,106115020071065),(1168,132502963167313),(1169,62480206769714182103696266515259326489),(1170,190225981235231),(1171,8523206506205483950226),(1172,36574175471417936736157721),(1174,1040449725517127830),(1175,114363102093451),(1176,69520060742900351029821599),(1178,106115221414045),(1179,576509134976057373),(1180,132506654793897),(1181,13577312604387052888111),(1182,716158662213771398),(1183,1121528812594897041),(1184,1035925232752582790),(1185,4722762847470307754006),(1186,106115221397657),(1187,9187577559523492823249),(1188,113643749955250747490099225),(1189,4722645736836559159318),(1190,118761685926023),(1191,414379548592291865),(1192,114363102478471),(1193,1121523315305357481),(1194,8486475169637500305608),(1195,8486466158589753508040),(1196,4722830401465322233903),(1197,8486331036855090659496),(1198,2951812352802717671450),(1199,10551929453568162258970),(1200,13208413754460270772294),(1201,824256049930616982),(1202,132503232192687),(1203,950360688727310483),(1204,136904701575337),(1206,136904701305001),(1207,1044962121505947848),(1208,1121530463808970968),(1209,936862535235461255),(1210,2250736989464842010634),(1211,1080992019110232231),(1212,9187577558973266985127),(1213,132506722214096),(1214,106114483200145),(1215,1040450275608510671),(1216,1121528814205984976),(1217,38688541092472550863355921),(1218,968356393055805575),(1219,96718234826095207838384153),(1220,130304208887976),(1222,4722659250934043246624),(1223,136903627759817),(1224,10470252679),(1225,118209782145162),(1227,4722645723640808816662),(1228,136902151184556),(1229,4722659250934311747616),(1230,69521130771167260804972683),(1231,8486466158589753524424),(1232,1540278906819895321),(1233,792729753094414482),(1234,486445390511136847),(1235,111610229284998),(1236,720663361621205127),(1238,869295894427861149),(1239,72542670448848202592682128),(1240,30830486416546749686562822),(1242,544757697290793403921059741836),(1243,869298643811033260),(1244,110025605532097660049768491),(1245,179771359182854),(1246,972895731106177177),(1247,14832697501),(1248,118761684885575),(1249,118761685942470),(1250,132506654941382),(1251,1085473625686122641),(1252,136904701567177),(1253,132506990485703),(1254,132506990485680),(1255,869295894964732061),(1256,1504253408134668358),(1257,123624987840968476690931730),(1258,62871706699349633019265160),(1259,118207567044679),(1260,198465338834984),(1261,15503794342),(1262,1040450275608019079),(1263,828762947421692051),(1264,12618036865563303231567),(1265,14430118089),(1266,127008090284233),(1267,1040450275608092807),(1268,576511335207518240),(1270,87971601793039),(1271,8560329681782592356519),(1272,100616455241874),(1273,1040432129304051847),(1274,1121526065158389941),(1275,136905572950073),(1276,827009236169709322316370542671),(1277,132505379938449),(1278,136903762043084),(1279,100067437764751),(1280,1044962121707339982),(1281,9187518998982964994201),(1282,136904768413877),(1283,1918668573440794230794),(1284,576524530555174974),(1285,1121523865061089449),(1286,1121523315305275561),(1287,65288746528717261354746001),(1288,103915929796765),(1289,12684951709),(1290,3246960257982070497306),(1291,1540287703315832911),(1292,38689795660253736099774496),(1293,1914087023150121030),(1294,53199119357155448965939336),(1295,1080992019110232241),(1296,127558852731087),(1297,932333094467485841),(1298,8486479672687237652682),(1299,196819561537606),(1300,1121528264047395029),(1301,134704336044232),(1302,932325396946477190),(1303,113809252556943),(1304,9187564044322335940742),(1305,13726043988679308509266),(1306,136905641001160),(1307,7674777891399758135430),(1308,1040450275608494287),(1310,846849518089030855946956030024),(1311,10551929453568162258958),(1312,936862535503929483),(1313,59485062437019035034756677438475403335),(1316,121509726724252),(1317,1842034374364004401),(1318,13208413748962376736809),(1319,932353986262196362),(1320,819750800968704143),(1321,106115221397649),(1322,1121502422705299616),(1323,132507057422504),(1324,972895731106373779),(1325,932353985255563403),(1326,118211393167510),(1327,824256599015235647),(1329,871584748658485019621448146976),(1330,1121528813870309583),(1331,14564352146),(1332,8523373161384344993938),(1333,1040449725315375251),(1334,932356736584630410),(1335,9187577545775973195927),(1337,130306356682952),(1338,316949224232461206070567043104),(1339,188022394642454),(1340,188022394642502),(1341,824246703410593939),(1342,14564319433),(1343,106115221487776),(1344,16644243545),(1345,136903694680245),(1346,8892375600151817486536),(1348,9187582063123053093072),(1349,824246703410585742),(1350,932333094467453073),(1351,190221686267930),(1352,116008611299462),(1353,972895730300936330),(1354,972895730904776839),(1355,1278045),(1356,1116992773347090489),(1357,94018647244934),(1358,7711671376794841366666),(1359,968387729405624455),(1360,222653185220614),(1361,1639371844329545772),(1363,8892380097151891718286),(1364,1085463729074946190),(1365,932356186829086859),(1366,8486322025257252274310),(1367,96218408665226),(1368,130303940485286),(1369,127558852403369),(1370,936862535235526815),(1371,2454451367623817491130021256298518),(1372,869291496448458905),(1373,869295895300268189),(1374,28723126303),(1376,8117414157133615882380),(1377,1049465169229701254),(1378,869295894964723857),(1379,1751930493697449994),(1380,1085497266528559277),(1381,12215107647),(1384,86871888756769),(1385,7933036814230610911367),(1386,968388282986668167),(1388,968389931650171026),(1389,203416564023346),(1390,8486322023058027659398),(1391,7933036814229268979851),(1392,8486322025256245641350),(1393,576949579437753854169768378502),(1394,1040440377788973190),(1395,968391031765778567),(1396,96218408771726),(1398,8486470663288824971398),(1399,18438037404183536125165574),(1400,824254948606820487),(1401,1040432681274695830),(1403,7637780809464317075622),(1404,127008023109798),(1405,65289410746611903719719060),(1406,75264635363109004216041640),(1407,1612398074918617126),(1408,8523364149785366216838),(1409,8486326528305781686406),(1410,118211392749703),(1411,131951059410991),(1412,25995004526041467670028294),(1413,229255959691314),(1414,71333560143779537324466315),(1415,977399330801049742),(1417,8486326528305781686415),(1419,15503319175),(1420,69521204589671502350762184),(1421,824246153117778054),(1422,100615985488010),(1423,963870386017198219),(1424,824246153319137418),(1425,828762947891486858),(1426,136905372786854),(1427,1040445877024710791),(1428,199018853228586),(1429,14832722058),(1430,1049465171377447046),(1431,869298093920878737),(1432,1035947225669755014),(1433,1121528814205796553),(1434,927828394320977935),(1435,12617969311018801094687),(1436,105563720646689),(1437,7600923336362504347663),(1438,106114953126063),(1439,788217906391597191),(1440,788217906391621767),(1441,131957033476281),(1442,136904701239465),(1443,12214329375),(1444,14832787611),(1445,1116978479696125980),(1446,12886196287),(1447,111611034689682),(1448,69521389052606440527167622),(1449,788217355763310730),(1450,1099008064873668765),(1451,96217938935951),(1452,1121502422369714342),(1453,35737819283481),(1454,1040449175492542598),(1455,87421443252359),(1457,824250001677009043),(1458,1117024664621293736),(1459,1117025214175502509),(1460,196819561537574),(1461,1121523865061171383),(1462,131955220938833),(1464,7600761205132020408352),(1465,824250002012627091),(1466,16443400371),(1467,70428415436174596618125454),(1468,8597218685024632193230),(1469,106115221545133),(1470,96768768655499),(1471,101167352152230),(1473,1121502422705234089),(1474,9150666051475844939918),(1475,131957301805227),(1476,69521130766659259036942470),(1477,255042247670913658701652164630),(1478,1044952773643403353),(1479,12322888959833657434129),(1480,4722758330124234645529),(1481,119311374590104),(1483,128106460790951),(1485,106115221594288),(1487,927827294809628700),(1488,15906463915),(1490,792729753228730503),(1492,1085463728873529489),(1497,896317493198766215),(1498,74962293209700666021634215),(1500,96768768704678),(1501,824246703410618515),(1502,75264635363083714307678375),(1503,569517103240364572985693126790),(1504,69521130766643865874161798),(1505,75264635363083714307678358),(1506,864776894657339417),(1507,792729752087707787),(1508,279805581965369832403850493974),(1510,828762947488833683),(1511,720663362090942603),(1513,824246703410593945),(1515,6789226074074862731402),(1516,113811198722191),(1517,828762948898177171),(1519,824250001945411719),(1520,7637780809464249835658),(1521,824246153319178382),(1523,72543556027690973073178768),(1524,199018181943338),(1526,58034306108762754844328078),(1530,34155253821948813988233265),(1531,85221950218374),(1533,12322888959833724805134),(1534,136903225057464),(1536,7932924197298468274200),(1538,968375087236792467),(1539,8523364137141049614495),(1540,4722722307926835838990),(1541,6936696433977169379421),(1542,828762947891437703),(1544,788217906391629969),(1545,932341891634380939),(1546,1040449175492542607),(1548,1121530463808970936),(1549,132502963200105),(1550,6530723898583773806624),(1551,869291496448450713),(1552,891425031574052344718489354278),(1553,963857187447775265),(1554,1121531013564604623),(1555,75264487744095128357609640),(1556,7261399777570449922909246547361830),(1557,103916131229862),(1559,869293695404605585),(1560,106115557105809),(1562,7600923328665922953231),(1563,108202661326189092844003375),(1564,1121528813870096557),(1565,1035907085978181711),(1566,38688541092472550863323153),(1567,4169256928723025125408),(1568,136903694655641),(1570,995410430440046736),(1571,435611611727694491975387501541289779003406),(1572,1121528813870317752),(1574,15827585656013958914062),(1575,576503087662104602),(1576,8117346603139205382289),(1577,66498483964537087903039633),(1579,55617266144289887205113992),(1580,8117382631936224346265),(1583,85771571175457),(1584,13872496536164938293303),(1586,105563586011200),(1587,1121528813870252237),(1588,10469253151),(1589,1612345848115945519),(1592,113260301246479),(1594,10552240205790741520398),(1595,132504104665261),(1596,105563317084191),(1599,85772107784223),(1600,86871888822305),(1602,1117005967486820430),(1604,136903694672053),(1605,869298093786652817),(1606,106114483216529),(1607,1121502421430018193),(1608,86871620321313),(1609,1035911484024758359),(1610,927827295346475041),(1611,103916198355110),(1617,4722875438011351810080),(1620,8892371093253386789040),(1622,1103508916796055759),(1623,1040450275608486038)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2394391,get4 s2394391 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2394391 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x92c39288030ca1 0x2407880eb01e6 0x304358829d060a 0x1eb415b806b0302) (w 0x60604f883280d7 0x1eba14ec13f1101 0x28440e406b80d6 0x1b4423c877314f2)) (q (w 0x143c40d88f30e76 0x1db43bb8775072a 0x7a45e942b78a92 0xe54390888e860b) (w 0xf1c26883f6891f 0xf4c35443f7897a 0x29dc53c81270242 0x15be0318a4087a7))) (q (q (w 0x2b6a31fc09102e9 0x1ffc3da46b18962 0x16bc4ba8b288e43 0x11e415985db075a) (w 0x17cc2be85850dce 0x181430386ad0e92 0x1bec36f87230fb6 0x2a5c2a3834f0d4a)) (q (w 0x1b4c36786c90a8a 0x4d427788890eba 0x7540de84b1021e 0x60404f86770f52) (w 0x1eac14583970f02 0x11406087f90f4a 0x1c22a8a768303 0x1ea4287881b0da2)))) (q (q (q (w 0x1e121d6c06b0302 0x1d721e9ca1707a6 0x1f7c09e87a51246 0x11e4327869d0e6e) (w 0x304581845591e6 0x2c0a2c2c00700d6 0x1c1d68585094a 0x2bb21d6c06b0302)) (q (w 0xf3444543f787ee 0x161602287ff07a6 0x84c051856f0549 0x1b44022858507a6) (w 0x1fd42a385451036 0x43c43d87ab08f2 0x206c47986d114ee 0x1dda2c2c7a90a1e))) (q (q (w 0xbd4183819d0ffe 0xeac1be83390662 0xf3415387210fb2 0x11cc23a82a100ae) (w 0x27c4051856f0426 0x152423c845507ee 0x1c3fa88f30a86 0xc1e327869d0b0a)) (q (w 0x1eaa15cc34d0571 0x27c41e682130ffe 0xc1c28384a50a06 0x1ac0c08585000e) (w 0x8420c0c3ad0182 0x104162816b06ae 0xf2a183c63f0542 0xb2c1aa434d8e72))))) (q (q (q (q (w 0x28241fe868686ab 0x1b442588a790bda 0xeb639b87171036 0x248c1a6889f0eb9) (w 0x50c3838aed14ba 0x151c23c83ad0f52 0xc542af85630a8a 0x193c39186df0d3a)) (q (w 0x35c06087a50ff2 0x161603587ab0aca 0x141c0ea84a503f9 0x1cdc38b86ed0b0a) (w 0x159400480c10ff2 0x1caa252c1810f56 0x4fc0de87a700f2 0x241cb8781053a))) (q (q (w 0x15941d645858f4a 0x35e3d5800901ae 0x11bc1e2844911d9 0x151c06b43ad905e) (w 0xc543fa87f70a8a 0x1ea4287858501af 0x16160608181094a 0xe5c3c0829d1131)) (q (w 0x227c293834c853b 0x11e40fe89230eba 0x1a7439186ed0e2e 0xa7432787370fee) (w 0x50c3d287ab0aca 0x7f603580c10012 0x16121a6c8dd0755 0x7f60c084a503fa)))) (q (q (q (w 0x1e943d5829d0ffd 0x140c3508213079a 0x50c0fe85070496 0x60406085850012) (w 0x12043a44181894a 0x3d607a896683fb 0x11ba14ec7071605 0x24dc3b8446f91aa)) (q (w 0x2aac3758afe894b 0x157c5b882130dbe 0x2a5c31f82a50aca 0x16403087f90f56) (w 0x239c531452780be 0x1ac3d482b70c7e 0x6040c5805f00c2 0x52449783f6856f))) (q (q (w 0x1fdc36f8479056e 0x149c252864f0fea 0x30403581810316 0x1ef215bc18110ae) (w 0x12c41e985410852 0x5c43d485450c72 0x63402c8045169e 0x206c36d86d10302)) (q (w 0x2d343fa87f7087e 0xfda1e9c0c1056e 0x2d3c035847308aa 0x11e40c0818d00b2) (w 0x30415b8b4d0fee 0xc1c10142b787a6 0x1f5431f81bb09ae 0x17c0c284bd043a)))))) (q (q (q (q (q (w 0xfdc581806100b2 0x524004824b13e2 0xc1e28787a90a0e 0x8442eb838f0c49) (w 0x2c0c10e8b671346 0x24bc26a805f13e2 0x92c1fb8b49097a 0x1ea428f8171099a)) (q (w 0x2d340c681870a1e 0x1ac0c082b7060e 0xf8c38942b78182 0x5d410143078f52) (w 0x2d9c055816104c2 0x2bb4366832d09fe 0x3c400384e5180a 0xc1c0c180f301d6))) (q (q (w 0x92c0b8806b0306 0x60415b80eb01e6 0x1cec3d841758182 0x1c06b43078f6a) (w 0x5d45a680f30496 0x1ea40c082b701d6 0xd3439040d78182 0xcdc19c82130d36)) (q (w 0x1a7423c83cd180a 0x3c4035864f0fee 0x3040ba8b4d0496 0x3cc06b80eb0a0a) (w 0x212206bc181056e 0x16431c41758402 0x79439f418180c2 0x4d446182b783ce)))) (q (q (q (w 0x1eca196c1bf0cb6 0xcb4238866503a6 0x308c3d9434d821e 0xc1e0e98306871f) (w 0x143c28a8bd3071d 0x10441fc43d3837e 0x126404983ad019e 0x1e2439d878487c7)) (q (w 0x19c1f18307860e 0x6dc0df8b39057a 0x35c0df806b069a 0x1cdc34787a90a1e) (w 0xd3600480c10ff2 0xeb41fc840d15f5 0x3fc28783070932 0xaf43be838f025e))) (q (q (w 0xd3453d839f1672 0x35c0df806b0182 0x6dc1968008825f 0x2ce2196c1bf14f6) (w 0x11a4199434d8e52 0x34c068834d06ae 0xfdc03384990126 0xaf459c81bf0012)) (q (w 0x346196839f027a 0x59c1ab83610ca5 0x3fc09e81b50be2 0xaf409780d1036b) (w 0x304196839f1672 0x34606b81bf00d6 0x6ec0ef81e50f39 0x4be0df80590d3e))))) (q (q (q (q (w 0x4bc58e88ff0011 0xcce06880d70182 0x103420880e502cd 0x6041d6800907f2) (w 0x143c183810f0932 0xe7c0df87a908e2 0x1df439b868f1672 0xfdc24c892e869b)) (q (w 0xe7c09e8b390012 0xe7c1a6813d11fe 0x1ac06080d10666 0x15945f440d181ae) (w 0x1e121a6c7b10667 0xd340e9856517d2 0x2d3424c87350dde 0x19c048825501a6))) (q (q (w 0x1c9415e81bf0c7e 0x34e0608b3905a2 0xf4c18384990c01 0x2ce40df81b50f52) (w 0x2d3415e839f0012 0x34419680d3065a 0x34e060806b01ae 0x317c3b881dd0e95)) (q (w 0x60c0dd8099036b 0x6fc097800901d6 0xcb65e38008825f 0x20fc0b1809d01a9) (w 0x141427f8aed113e 0xfe20b1c2d1180a 0x126423a80d5007e 0x6fc3d48307013a)))) (q (q (q (w 0x2d3459c82d1073e 0x3ac079824b02c6 0x2ce4168832d01e2 0x304069812f073e) (w 0x1ac06880d7037e 0x2aba069c7af007f 0x35e11280a98152 0x842097c0051309)) (q (w 0x6720b1cb3d10c6 0x9442a6410b8216 0x9460d887788497 0xc1e42d84470e79) (w 0x198a196c1471351 0xc21a434d826e 0x4ce09988d886c3 0x11da1c7c58f1401))) (q (q (w 0x1da43cc43d3886a 0xfe655885de87c7 0x104601280210a05 0x111e0e781c50e81) (w 0x11563d881e70e99 0x1dc43af81c10f05 0x72e0e587568383 0x2322234c3691575)) (q (w 0x113436e447185b6 0x13362cd8a0a894b 0x72a1d8c3650761 0xb1c46441c5838a) (w 0xa3e1b6828e8397 0x2922293c3eb1045 0xabc1d2454d878a 0x124e15b8492874b))))))) (q (q (q (q (q (q (w 0x1daa2c2c2d91191 0x7040e2875903ae 0x7161ca89188383 0x75e1f982290af5) (w 0x1eb2114c1f706f1 0x8643d045f184d6 0x76c3a146018f92 0x74c3c641db8ed6)) (q (w 0x6dc38c81bc8c7f 0x76e22381da8ca7 0x1e5a223cc4d1035 0xac5d9455b8ab6) (w 0x255c0018b2a8cb7 0x8c118466596a2 0x1a6e35e81a88d0f 0x4ba34fc07d0359))) (q (q (w 0x2ec296412f8042 0x7c4482816d135e 0x2ee1b88529026e 0x25c2033c067032d) (w 0x147435946ad8bee 0x1a8c2b146d38a32 0x1b9e2dc88428dbb 0x1c4e1ac87c70c29)) (q (w 0x301238cc09308e9 0x50c44e472185e6 0x158422185ce8e53 0x110e24286df0e12) (w 0x1862242c14b1529 0x1664515474192ee 0x11923b4c6190c2a 0x151c2b0476d8112)))) (q (q (q (w 0x13e430c477388f6 0x1de61f8857a8eeb 0x190a3bec60f09fd 0x9242c3479d8222) (w 0xd643e38c188fcf 0x133c06c86a88f8f 0x5c11b8aee899f 0xa4c14880db0096)) (q (w 0x204c32681ad0356 0x16ec564401785fe 0x2604140891a81b7 0x143838aec8503) (w 0x1b7636e888e9007 0xea22c5c23f0b15 0x5e35283ab002e 0x4440ab80d90351))) (q (q (w 0x1a943268c4681b3 0xe1c1b383ba8223 0x65c3e9816e903b 0x316062819e82df) (w 0x302336c66d035d 0x1c5e3481f96d6 0x215e1ca8c3e9093 0x11da431c1f1036d)) (q (w 0xfc3dc486594da 0x2226113857a910f 0x2442445c0cb094d 0x1b4453c488f8962) (w 0x227625885409133 0x230e218861d08b1 0x2f02465c56f04c1 0x97c13080030146))))) (q (q (q (q (w 0x16e42cc899e919f 0x23762ef891b0bc2 0x175430586650c49 0x199646e85990b1e) (w 0x2892478ca050421 0x20bc4fe8b3106c2 0x23fe25a854086c3 0x18421f1ca9907c5)) (q (w 0x2c6425c490596f2 0x2d542fb893e8973 0x251c31249198b76 0x16e41f283ca9247) (w 0x1ab43d388d51302 0x176c30d86109257 0x24cc2cd8a569267 0x24cc2cd8210926f))) (q (q (w 0xdd426989bc927f 0xf2c2fb86150c4a 0x11cc4ce84311066 0x26324b3c0a1125e) (w 0x25ae42a83391672 0x18542fb88c30795 0x9fc16b82a712d6 0x259c2ef82c50ff2)) (q (w 0x166c49b893f01b6 0x6aa3fcc9330b32 0x1fe400448c380f6 0x296433247f98f4a) (w 0x177c4a08b7f0e0e 0x259e4c687a48e0f 0x13fc0748167037e 0xce41ba86650262)))) (q (q (q (w 0x21542ef82a70b36 0x5ac0e4855a92d7 0x3cc07481bd1136 0x7264e184ff08da) (w 0x11b63d5867f0f2d 0x38c59c889b0691 0x2cb40e4814101d6 0x18741e5845908ea)) (q (w 0x9fc4b586150bee 0x19ac2cc859b0082 0x1e4423680791036 0xb143fc87070f1e) (w 0x24fc06d893305ae 0x215449b85df054e 0x289c40087888393 0x1e7c5ad876488b3))) (q (q (w 0x7a4513855b8f6a 0x116446c81bd0316 0x1e423a83cd0052 0x1e4439b86ed08da) (w 0x24cc2be88550f1e 0x177c16282d7054e 0x24fc0e480050006 0x1994349418b926e)) (q (w 0x177c40382c501b6 0x724002818b05ea 0x36e4998937127e 0x5d664881750691) (w 0x7fc0ba418b8126 0x24bc33587950316 0x245c25b80091036 0x237441784e30f22)))))) (q (q (q (q (q (w 0x83c42a862107f2 0x175435f830b061a 0x8c42cc85b90796 0x17e430a83590b36) (w 0x24cc06d8c4104a6 0x70442a896682eb 0x2ac557418b8d7e 0x1bb451341c195be)) (q (w 0x11d439b855b079a 0x62c0e082e10136 0x177c31282a7137e 0x1994403823102ea) (w 0x83c2cd857d10aa 0xd6435f83391882 0x36c2fc86150616 0x13ca06dc9330b32))) (q (q (w 0x24ac06d41758962 0x62e42a89e881b7 0x2d3424c8b3908f2 0x26fc2fb89228383) (w 0x36a0e4c49511aa 0x284454b41c18382 0x248c30a830b1212 0x31920ffc543184a)) (q (w 0x702129c855074e 0x2c7a0e0c0db03fe 0x6043ca81b902b6 0x94c0c541ff8006) (w 0x84405e8391037e 0x2154327869d08f2 0xe4412940bd86fa 0x193c34e818b0422)))) (q (q (q (w 0x62e1be88550d7e 0x7fe050884b03fd 0x62c0df81330012 0x11e41858375017a) (w 0xdd205ec3390d7e 0x1d6107807503fe 0x1d4108836b0f35 0x7242a189e9037e)) (q (w 0x24242ec80bd1246 0x30944a386110c2a 0x126423c88550516 0x219203ac6bf0922) (w 0x2b0c5cb80bd8006 0x309430885d90546 0x1d603a87910156 0x8441948b5517d9))) (q (q (w 0xf4a0c5c0ab0546 0x28c401581c98006 0x94e0028bde83ff 0x10d431c87290011) (w 0x80c0c081b88693 0x8445818b550292 0x7fc1298349000e 0xd941ac8611099a)) (q (w 0x2d5410141ff8c2a 0x2c6c58982111202 0x62c0ff80a1014e 0x124424a849911aa) (w 0x18442ec8947099a 0x1d430a836506b2 0x24ac06d81c1184a 0x36e0f0848e80eb))))) (q (q (q (q (w 0x19220c5c0750f4d 0x102c2ba41e1855e 0x22bc2ff41ff92de 0x13ca129c629131a) (w 0x2c2c39a43498da2 0x6bc22f84f286eb 0x23e431441af8a82 0xec09c884e87a7)) (q (w 0x102e2c985e08077 0xc4222cc0ff032d 0x1bec31443118616 0xa84343829e88bf) (w 0x12562468560853f 0x3082271c47f0ac5 0x1b0c40d455b862e 0xa9c2be87e08bff))) (q (q (w 0x11d230ec5df0bb6 0x26c23a466593fe 0xf4e21483d28d0f 0xa4a349c3671105) (w 0x14343594707960e 0x17fc35a47298a12 0x9d612482748d6b 0x14442b1886d14ed)) (q (w 0x1e561ea89428f1f 0x23123f0c859036d 0x8ec006826f0602 0x5641d580d902ae) (w 0x89403540d9835a 0xe9a11dcaf3066a 0x2d3439a40d981b2 0x117c2d6430190aa)))) (q (q (q (w 0x1ebc1a087a488bf 0x82c2dd88a08b5b 0x2006157828c8ff3 0x2ac497805f16ed) (w 0x20cc4678ae2900f 0xd645f08003100e 0x201e107820d0156 0xc2b78ac3154d)) (q (w 0x1e3a427c2610156 0x129a450c75d023a 0xe6c3c048c58826 0x242622289d491f3) (w 0x2e60b580b902d1 0x31248bc47f1251 0x22423340c58196 0x11e41e6891c9247))) (q (q (w 0x114e3e984529253 0x5d2495c5110e7d 0xe543d2417587aa 0x1d443ca874e9267) (w 0x2154499881a8e9f 0x24de2a489e88f2b 0x299c30a84d50979 0xc0348416927f)) (q (w 0x105e0f883be80d3 0x1eba4a1c35f16f5 0x99410849478c5a 0x25ae16683be92cf) (w 0x312426d88ab0a61 0x23e433645319832 0x1a143d2466d8342 0x2ab439381510726)))))))) (q (q (q (q (q (q (q (w 0x24424805f167a 0x21340dd80eb0052 0x2ac1c987a5062a 0x474278468591fa) (w 0x264457044f18a22 0x13c43d483ed0156 0x2a5c2b086df0d92 0x239c23c862703da)) (q (w 0x1a140f8875d037e 0xc541e683930f4a 0x1864540496f91fa 0x15ac18c857d0066) (w 0x1d243ae85650ae2 0x1ba4330876f03e6 0xfb43d5802f0dd6 0x1b7c36484f10f52))) (q (q (w 0x189c0f68a970ac2 0x1d740df88e708f2 0xe4c3d2868503e2 0xce3c088fd079a) (w 0x16ac167884f0e65 0xcc21b8427094e 0x13e4004804504ba 0x220412a810f0282)) (q (w 0xfb44b783ef155a 0x1b2437a84f10f52 0x2a5c3ae85610dbe 0x6fc0f981ed03e2) (w 0x1e9418a86270d0a 0xf3405587d50726 0x1e04473847911fa 0xc664cc83b88067)))) (q (q (q (w 0xfb425488c509f9 0x8c429d843115be 0x238436a800902a2 0x15840b886df1102) (w 0x10843138a9712ba 0x1d243d6848d0ede 0xc540df81ed03e2 0x1e9416682cf058e)) (q (w 0x9c00444278726 0x109c42681bb00c2 0x18c46944278156 0x109e0558427054a) (w 0x2ac42680eb0375 0x1a160b8895c8cc3 0x1f7c46686190f5d 0xf34370857d115a))) (q (q (w 0x17bc48e85630dca 0x38c18987a909ea 0x220408780ed0282 0xed41d9875d0d0a) (w 0x12340ee866103e2 0x189c21381010ede 0x2ac59e82a70842 0xb343a482cf0f5a)) (q (w 0x293a080c3930f4a 0x18c15180090056 0xece05581010542 0x11d43d68b970bc1) (w 0x1eba1dac479091a 0x15f4561858f1292 0x109e18a86270bba 0xd0c46685e50641))))) (q (q (q (q (w 0xc541f28adc8643 0x129c19087af00c6 0x11144d08ba1084e 0x2ad434886c90fbe) (w 0xf3437486df0dc2 0x1ea427a891d0ac6 0x1a14440810f0282 0x1d243b7875d076a)) (q (w 0x6fc0f981ed03e2 0x84c1d980050cc2 0x108408082a30542 0x1e0431380ab0066) (w 0x1e9c1c987a5062a 0x7a019c3990f22 0x1e443cb89330c4e 0xcc3cb401f8066))) (q (q (w 0x2cc426d880a8067 0x34c30c81018c26 0xa9444a8ae30652 0x5240a2862700c6) (w 0x239a190c0ab163a 0xc8431388fd1252 0x4d415b87a909ea 0x1e04019810f0292)) (q (w 0x60215bc7a5003e 0x2bcc5f083218006 0x221d9c881104e 0x80c0c2818315e2) (w 0x2ac0dd88810766 0x14a4248823a8767 0x14f425484ff0fca 0x11e42b086df0daa)))) (q (q (q (w 0x6144978a970406 0x189c1d9802f17c2 0x6ec0df888102e2 0x1e0401982b70156) (w 0x2bcc403423b803e 0x40440f42b79032 0x2f8400180ab100e 0x2f9a080c0c106be)) (q (w 0x15bc38987c70faa 0x40444a822700c6 0x58c15b8149026a 0x2294060835f17c2) (w 0x2ac01986270476 0x602080c01f0f02 0xa8a0c0c05f112a 0x2254113856f0196))) (q (q (w 0x8444fa80d28477 0x32c2e086af0a9a 0x21c45718ba90586 0x8ec31c80630862) (w 0x2c743ed8181109a 0x237c31381450292 0x32c49741818156 0x1eec27a423b9092)) (q (w 0x243b780f1142a 0x2215bc171044a 0x233c15243b396c6 0x6ec0df8421056e) (w 0xecc1f780ab1102 0x6ec0df8421056e 0x221d9c0ab1102 0xecc593886901e2)))))) (q (q (q (q (q (w 0xb0c06588e7156a 0x6ec11d81eb0cc6 0xece0c088810156 0x3c421087bb0c71) (w 0x89c1128009056e 0x7ac11d83b30546 0x220433181bb037e 0x1e0405581010302)) (q (w 0x7e3d38033003e 0x2d343138b590181 0x1b92019c01f0342 0x2954283857d037e) (w 0x30ac38986130e92 0x2cf445182a7059a 0x1eb40198af701da 0xd7c44887a704f2))) (q (q (w 0x6845a686270182 0x17e45de4033803e 0x224431380c106be 0x8741588b4d04f2) (w 0x2244060835f0066 0x7c0d08627169a 0xce00f839b0f2e 0xac2080cb47003d)) (q (w 0xcd41988309043a 0x606060835f1786 0x9e401981011122 0x189c00f81a1169a) (w 0xce4a180c0803f 0xd7c10e86f11779 0x1672019c0330182 0xd430984190af6)))) (q (q (q (w 0xb1c59e87130612 0x4060608b5906be 0xcc0808c970771 0xce0c080c106be) (w 0x406108821d1771 0xee464b861f1779 0x15ba11dc0c106be 0xa41f6800917ce)) (q (w 0xac60ae82a5115a 0xac401480ab029d 0x10642ce857b15f2 0x29543898a0502ba) (w 0x2d6464b8b7f01da 0x2cf20aec0c106be 0xd7c0ae8bbd0bf2 0x8ec16382cd0182))) (q (q (w 0x11d2019c1810066 0x2a320aec477088a 0xcc341418183e6 0x137407181088067) (w 0x17e41c38a830626 0x42631887ac81c7 0xb4c4b940338066 0x251c060422f845e)) (q (w 0x25da019c03302be 0x2c7446c40c18ae6 0x8ee0df80031672 0xac63da86b10f65) (w 0x178215bc50f0abd 0x27f403a42d38b36 0x25c37b407588b6 0xd7e15787ac8627))))) (q (q (q (q (w 0xeda1cdc221045d 0x1d2a16cc2d906da 0x76c3b887830386 0x76e13c8b4c8387) (w 0xb6213cc15f0315 0xd5c14342d983f6 0xece0c185b0850f 0x21da0e2c6330389)) (q (w 0xe6440a43b583d2 0xede31884948733 0xfa213c63109c5 0xf14293403f8c5a) (w 0x110e3188442892b 0xae2253c3951001 0x82c03442b98c5e 0x136e4ce895680d3))) (q (q (w 0x7a271cb8b003d 0xe7420d4527956e 0x6460d081908837 0x342212c6310849) (w 0x2f2400f40d18c5a 0x15ce00289008a9b 0x7a2cdc855110d 0x2ac5df45b18db2)) (q (w 0x1a0e0e68b908c4f 0xcaa324c6330c91 0x18d453a432b8c56 0x78631981e08c6b) (w 0x71a071c36901c5 0xe5c00b41c7873a 0x4461ca8110802f 0xea21cbc62f0c39)))) (q (q (q (w 0xfa1cec3a110aa 0x18ac328403f8bfa 0x3462fe80d08753 0x328a30ec359184d) (w 0x50c401462b8c62 0x7861ca81e08287 0x109a0e3c62d038d 0x1b1c54943958a0e)) (q (w 0x2be458b83ed0006 0x29cc239462f9602 0x1c341de46318faa 0x14426f46338582) (w 0x14ec0b88c0a89bf 0x103c06046518a82 0x103e22284328183 0x6340c38053033d))) (q (q (w 0x1d741a787ae80a7 0x5a40fd8040830f 0x7dc1c4443382d6 0x15ec0138500888b) (w 0xd0c3f9450187e6 0x1b1e12089628d0b 0x1b665a687d90f49 0x1e5a372c2bf04a5)) (q (w 0x19ac0d545ad8b5a 0x2d340198aca8dd7 0x1f04642835c8de3 0xd763de87bf0ec2) (w 0x245a37ac0791081 0x14c0cc470d8686 0x6660f585ea80a7 0x1cce648891f15a1))))))) (q (q (q (q (q (q (w 0x1dc616683691735 0x1ece26c87d31509 0x1f1e3db847f0f61 0xb4a3eac1eb0e91) (w 0x10740b542d38596 0x1d641a7878c883b 0x20060a48c008eb3 0x1892401c0ed05ed)) (q (w 0x20562dc88079512 0x15fc5fd86bb0ba1 0x207e0178b4c8d77 0x213e1ea856512c1) (w 0x221e0b6830d02cd 0x3ea448c2db0815 0x1f2207dc033071a 0x15aa3e2c7c50d62))) (q (q (w 0x79c3aa47c99486 0x1fdc2a48b9e8eab 0x11042d348a38fea 0x8dc2b644398872) (w 0x253c5e24441847e 0x1d5c0ef875e8adb 0x15b40f28c648eaf 0x15943d5456d8eae)) (q (w 0x2ab401580bc8eaf 0x133a05ec0ab054a 0x4b454d4405880a 0x198c6088ba91682) (w 0x12c1ec86a8825b 0xff425a84ad17d2 0x159454784670872 0x1b0421480b31226)))) (q (q (q (w 0x206c36d86290df6 0x210c120867c88cf 0x12d435c44cf964a 0x14ec00a80470962) (w 0x1b540598461151e 0x303235cc429110a 0x2ed415146fb86ca 0x12040f187f6914b)) (q (w 0x6fc102839e915b 0x8ac3bc48c58066 0x233601987a48ef3 0x233e156807b002d) (w 0x1e2211dc0330475 0xcac39248d38d62 0x1e2a195c63f055e 0x35a195c32b03a6))) (q (q (w 0x233c33a40d78006 0x185427083ca8c7f 0x574295816b17fa 0x35c1b28139045e) (w 0xac110822b0046 0x263200ec6fb003a 0x1e44019885506be 0x25c32d84748047)) (q (w 0x1fdc41084790e92 0x21543d6875d09ea 0x1e443ca8851003a 0xcc22d801f01ae) (w 0x8ac19c80228457 0x116c00f80d7119a 0x8ae36884ee8047 0x234237dc0050fc5))))) (q (q (q (q (w 0x8bc4f847e38042 0x35c002877906c6 0xe6c19a422f8fc6 0x35c3bc87e3045e) (w 0x116c283818a845f 0x7446287f70066 0x116c00f822f08f2 0x2c120c5c03310aa)) (q (w 0x62c011822f8296 0x8c00e88c48047 0x20444848ad2803b 0xe404b83ef1046) (w 0x8e09c8ae7037e 0x3120c5c35718ad 0x2044082816709b2 0x2874036827d019e))) (q (q (w 0x4141f3852e818b 0x88401d8a0f005a 0xaf40c580c50422 0x25c01c8023040a) (w 0x7401981bf0476 0x23541d640238272 0xee1578424805b 0x11ba011c0231189)) (q (w 0x13f43b484d50862 0x316157898c812f 0x23ca09cc20d11d5 0xabc1d0893304a6) (w 0x205c35184268317 0x8ee09b88628443 0x288457c85d90cc9 0x5741e5425387da)))) (q (q (q (w 0x214c29d435787da 0xeb60f68bce8737 0xf9e113829b16b9 0x116c1f3881f180d) (w 0x196c5ae43ef803e 0x109600f845b0af6 0x11be0dc867716a5 0x7b44c844d994f6)) (q (w 0x14be0a381bb037a 0x2c7a332c1ed01f1 0x5ec4ae46a3805e 0x138a0bdc01f0856) (w 0xc340ca442b823a 0x151423e86b289c7 0x1dcc36987f50fee 0x1b723b4c81b10a2))) (q (q (w 0xd3e0f2834f0a3e 0x5f44cb80df0a81 0x18d206fc81b0db6 0x61433b46dd8a3e) (w 0x82c1238bb88ef3 0x214e1b283309047 0x6be2598121035d 0x7fa259c4e908c9)) (q (w 0x21a2431c2810b1e 0xb3c20b43038606 0x23160ef8936882f 0x233e23b806310c9) (w 0x1ce2369c79d0da5 0x137c0dc4739878a 0xbb425785ec89bf 0x1bfc38086370d4e)))))) (q (q (q (q (q (w 0x8f42e385b70e0a 0x1004024801504e2 0x19345b482950aba 0x1c5431487fd0cea) (w 0x159422f843d0e6a 0x9c629b8462847b 0x21d2176c5ff0061 0x22257c5450a8e)) (q (w 0x15763ed832d01f2 0x5422dbc62d0ac5 0x62432e45ff81d6 0x18b65ba84fe8313) (w 0x82c63b82291119 0x8a60af8033041e 0x86a32ec9ef0aed 0x57c08446a79046))) (q (q (w 0x2aaa084c94710aa 0x17645b2470180c2 0x206a382c57508ea 0x1bae08480890dd6) (w 0x6fc63c83891901 0xb3429643898342 0xe9608483a48f3b 0x6ba3f7c1090fdd)) (q (w 0xf3c23141af82fa 0x7342348784879f 0xeaa3c2c761192a 0x4242b143ab8212) (w 0x157e084855e8ac7 0x181a302c1090c09 0x4242e746078212 0x172e08485ca8b9f)))) (q (q (q (w 0x15822e6c1090b99 0x4241d345618212 0x174608485d0874f 0x1fd23fec109114d) (w 0x42438747f58212 0x2156084894a8e1f 0x193a3f8c1090fe1 0x4243f9464f8212)) (q (w 0x19d608486748fe7 0x1cd239bc1090e6d 0x42440d47358212 0x18a608486289037) (w 0x265a453c1091225 0x42439d48d18212 0x1fde08487f68e77 0x28223ffc1090ffd))) (q (q (w 0x4244f448df8212 0x239e0848c0891c3 0x260a3ecc1090fb1 0x42439648eb8212) (w 0x19fe084867e8e5b 0x313a43fc10910fd 0x42461e48fd8212 0x242608489589203)) (q (w 0x180a341c1090d05 0x42434546038212 0x22f608488bc8d17 0x1aa247c109091d) (w 0x424069406b8212 0x2446084891081a7 0x1dca340c1090d01 0x42400b47738212))))) (q (q (q (q (w 0x223e084888e802f 0x442489c1091319 0x42423641118212 0x36e08480da88db) (w 0x362450c1091141 0x4243c740d98212 0x111e08484468f1f 0xf4a22fc10908bd)) (q (w 0x42435a43d38212 0xade08482b68d6b 0x1d3a336c1090cd9 0x4241ba474f8212) (w 0x228e08488a286eb 0x1b9248bc1091335 0x42435d46e58212 0x1a1608486848d77))) (q (q (w 0x307236cc1090db1 0x42431f491d8212 0xd3e084834e8c7f 0x119a062c1090189) (w 0x42450c44678212 0x62e084818a9253 0x22b23b4c1090ed1 0x42406f48ad8212)) (q (w 0x231608488c481bf 0x8f2415c1091055 0x424176423d8212 0x26242ef87408213) (w 0xa84113832705e6 0x10406380c90172 0x5a40b58005048a 0x2e6076832701ce)))) (q (q (q (w 0x84430f861b0511 0x98c19382f30c2a 0x10406380c30172 0x140b4816b048a) (w 0xc9c07680e7000e 0x4f4294862c8083 0x2e61b2886f0762 0xbd402080e70839)) (q (w 0x1061b28c890c32 0x244a061c1e5093d 0x2ac40440c7837e 0x3b60f687788193) (w 0x1e920b5c6470e6d 0x61443d42458726 0x24031887084c7 0xc8a144c0ab0e4e))) (q (q (w 0x212443d810f02d6 0x84c1228913054e 0x1de409b879282d7 0x27c0b581bf0376) (w 0x17c063867682d7 0x5ac5be82a5054e 0x1d72063c245013e 0x220b5c137067e)) (q (w 0x5040eb816b018e 0x15942d440c78742 0x7c3de816b8c52 0x220c54b85f083af) (w 0xbc41986bf01da 0x1a3c42881750f52 0x43c0df86f90dfa 0x188c43d867717d2))))))))) (q (q (q (q (q (q (q (q (w 0x1eac3ab805f00b6 0x954130825f0de2 0x9542d783d304f6 0x75e2d7825503ae) (w 0xb92176c4b912a9 0x13e44c485d50e26 0x222412582a313e2 0x16c0038227108a)) (q (w 0x21ea193c27b04be 0x23e444186930d46 0x1e9c3cb87a507a6 0x1c12a85af124e) (w 0x75c466862300be 0x15da1c9c27b04be 0x6721d8cab10baa 0xf4c3d34107820e))) (q (q (w 0x16bc1c9882507a7 0x97c1d8822704aa 0x1afa1c9c1d704f6 0x89c14b83d30632) (w 0x97c0eb82550b5e 0x38a18cc62304f6 0x11bc43d80ed03e2 0xf4c00386f10d7e)) (q (w 0xc645ae832705ee 0x9542d78b451312 0x97c02f800303ae 0xee2076c00704f6) (w 0xf4c37886bf005e 0x2014113829707ea 0x2e1c1e280ed170a 0x75c12a85af0726)))) (q (q (q (w 0x9ec12f805b0006 0x3b613d82610c46 0x143c15b886d14f1 0x75e3d7876f0a92) (w 0x9e429588a10f2d 0x1ea408381b503ae 0x116c3938227124e 0x1c2dc86210c46)) (q (w 0x11e4318805500be 0x16c23b83cd0932 0x2df42e9821b1742 0x984076856f0bae) (w 0x1dda0ebc27b04be 0xa5e3d288c50ffe 0x55a15bc7ff0f55 0x1d943eb83230312))) (q (q (w 0xf8c08787ff0f3e 0x135c08281bf09fe 0x66c08080f709ba 0x1d414b8107033a) (w 0x2df410981d70c72 0x174c2eb83cd0436 0x15bc23b863108f2 0xc02f805500b6)) (q (w 0x16e4130825f1742 0x7c13d86230c42 0x232a02ac0ed08b6 0x3b402a8b87089e) (w 0x6340cd405584f6 0x15fc5b4405b9582 0x406126882281ef 0x206a083c20d0c39))))) (q (q (q (q (w 0xf3453c86d1084a 0x6263d485070af6 0x120c10887710e91 0x1eb421484ed16f6) (w 0x206c00f86bf0366 0xf3453c86d10312 0x141c2bb857b0b2e 0x16720c4c7a90962)) (q (w 0x285a080c4190202 0x179c00f871b0da2 0x12c43d5875711be 0x1e4460418d8bde) (w 0x1eac63587968337 0x93639b86ed03af 0x1e441068b7f0366 0x15f420c81010b3a))) (q (q (w 0x141c0c4818d0c26 0x9343c841898f52 0x231c11e816a831b 0x8642c0812305d6) (w 0x1eb43d587970d62 0x1cdc38b8791031a 0x1b442778a790032 0x1ea428384b11036)) (q (w 0x22043808a4e831b 0x1cec59b87a70f02 0x29e41e687ab0f2e 0x63425884ef021e) (w 0x1ea4283881b0da2 0x1d4415f83aa831b 0x234c5b98099037e 0xcdc1748765022e)))) (q (q (q (w 0x43c4f88007155e 0xcdc17485ed0aca 0x45e25884ef021e 0x3140df8573073d) (w 0x1f1415881170f22 0xd9419b89f105d2 0x13bc087818d0066 0x19d436887170d4a)) (q (w 0x12c4283881b0e6e 0x2d0c2bb83390f52 0x171450d41178312 0x27841ea84ed0d9e) (w 0x1eac3ab89a50852 0x15dc08b801f0f5a 0x1ea425881891686 0xbc37841178a0e))) (q (q (w 0x6262448bf4805f 0x8444108c8d0e91 0x141c1b783690eba 0xbc40d88510a52) (w 0x150c3fa418d8f4a 0x16fc3a9862503c6 0xda41088c8d0716 0xf2c3db876706de)) (q (w 0x14a42928507031a 0x45c017860d0a42 0x9362df8b54831b 0x2ac43c880c50f59) (w 0xa9c1be85430c4a 0x9ee48989170fea 0x14a4283818d0aa6 0x45c017860d0672)))))) (q (q (q (q (q (w 0xce4283827a831b 0xe841cf802f0c1a 0x9ee08b8529031a 0xda454b824d0421) (w 0x1e941e587f506de 0x183429085250a0e 0x93608b827b005e 0xe7c64881f91331)) (q (w 0x14a40c6824d037e 0x287c3fd418d822e 0x6fc2c883bb077e 0x1fd20fcc5290a4a) (w 0x1c74263424d952e 0xa5e0838b7e84f7 0x83610685f915f9 0x12245ad85c90f91))) (q (q (w 0x1d743d287970c56 0x1bb43d687ab0eae 0x1fd43fb843f0e6e 0x141c3fa85450d7e) (w 0x45c0fc852909ca 0xac60c682970d7e 0x1d22174c1d70f21 0x1eb4126890714a6)) (q (w 0xc66283881b10a2 0x2dec3fd8b830421 0xac418c81b30202 0x6340fc8297041a) (w 0x1c3a080c1170a4a 0x7c3d6842908fe 0x1eb431587a6831b 0x29fa106c18d03f3)))) (q (q (q (w 0x422106c20d037e 0x1afc2a987b10f8e 0xcd410686bf03f2 0x165c5a183cd006a) (w 0x4042bb857b15f2 0xd628381170a52 0x1cda080c4a91465 0x227208bca770d1e)) (q (w 0x18dc0bf81ab0092 0x23cc3fa83fd095e 0x19ac08b8121024e 0x158a090c81b0db6) (w 0x30c41dd420d8dbe 0x1cc4da4297958a 0xac654b88e080e7 0x178a18cc5bb1665))) (q (q (w 0x1fca193c49d05ae 0xcde12287af0896 0x6542a18171111d 0x9f413f81b50c4a) (w 0x1ea42dd89cd05ae 0xcda0cac1bf111a 0x177a19bc1bf111a 0x2d540da849b05ae)) (q (w 0x16ec10785fb0796 0x1dea1c9c1bf111a 0x22f21d0c7b903be 0x9142ee857d0896) (w 0x6d41d085bb05ae 0x6fc44685bb16aa 0x1ef21dcc3370bde 0x15e4258802d114e))))) (q (q (q (q (w 0x6e403c8a510cfe 0x1e4431285430326 0xb1413e81b51672 0x272c0ca82a705ae) (w 0x17bc1dc83c7139a 0x1ea42dd820b066e 0x6fc4468245062a 0x104c4bd8624805b)) (q (w 0x16ec5aa83910832 0x1ee20c9c20f0e16 0x147c2b641958eaa 0x135c4de43378eba) (w 0x4dc0df87e502d2 0x126c1d0833713f6 0x16ec0da82bd1592 0x83c1c583770722))) (q (q (w 0xc541c582450416 0x26fc4e589c282d3 0x6d40c987450a9e 0x6fc10782d704fe) (w 0x2c34034427f8b76 0x83c4de81410012 0x2b0402940698416 0x2dc03482bd00da)) (q (w 0x13540588cad0a02 0x83c312870b09c2 0x1a427f4141837e 0x134c0da82bd0a02) (w 0xe4c0a0854f08a6 0x9fc40789cd0ff2 0x5a444681bf0b76 0x22342d681bf005a)))) (q (q (q (w 0x1dba016c315037e 0x57c034c7a503be 0x16641934141805a 0x1d220b4c5bb1232) (w 0xb40a0816903ce 0xb6016815f0f4a 0x141c40384790fed 0x16ec0af8245005a)) (q (w 0x5a64f182ec8283 0x5a43d486b50f55 0x19f20b4c47908b6 0x9fe1058843058a) (w 0x1bb4162857d05d1 0x5a439b85df0bb6 0x17dc0a0827904fe 0x57c12283150c4a))) (q (q (w 0x26fa0a0c3910b76 0x23820b4c1410632 0xb40b484790a86 0x5060a0815f048a) (w 0x272c4e241698326 0x4220c9c5bb137e 0x16b43d3839708f2 0x25fc12283150f4a)) (q (w 0x11e40ea87e885af 0xc543d285ad072e 0x17bc1148245005a 0xe440c986250282) (w 0xb5a174c4e50b76 0xba43d484fd079a 0x17bc0b48229005a 0x50410785fb09aa))))))) (q (q (q (q (q (q (w 0x16ec1c881930c4a 0x1e920b4c1410f5e 0x1fe415387af05c6 0x504016822902d2) (w 0x5a619d83828283 0x17ec1e584a50c49 0x64e2dd89cd041e 0x1dbc225872d0f01)) (q (w 0x64a114c7af0f52 0x2c427f862509a6 0x5840f8815b0452 0xb544468c7706f2) (w 0x83c18a815f0716 0x56e0a085bb0416 0x64e2ef84790561 0x83e3d7844b0499))) (q (q (w 0x1e942d6891d0325 0x50401685bb062a 0x131a0c9c15b048a 0x191438e86f30ab6) (w 0x8a619d833d0cde 0x24742ef84791189 0x1cdc37687170452 0x1e943b787ab0eae)) (q (w 0x170c0c985fd04fe 0xb42dd8265062a 0xb60ad82450282 0x23fa0a0c2ab1851) (w 0x12442ef417982f2 0x1ccc59c41938b72 0xb5e0e987a485ab 0x924108891f0eb9)))) (q (q (q (w 0x6fc1c683bd0776 0x25f43a442e9839a 0xba63c081d105d2 0xea2176c28f0421) (w 0xf0411643198a1e 0xba41cf422d8066 0x6da193c1a118fe 0x2cbc45b4337821e)) (q (w 0xdde01981bf0366 0x4741bb8511022d 0x1d74019838d0f2e 0x30a1c9c5910f52) (w 0x6fc1cf875d0aba 0x22fc47240c38726 0x153c33284bd0aa2 0x138c26f43978726))) (q (q (w 0xe5c0c28bcf00a2 0xe4c0df8665126a 0x30e06182e9071a 0x7963ae81e51789) (w 0x30e3ae80c310e5 0x7763b781dd0e91 0xa2c3e78b5f0011 0x1a642588a3c8727)) (q (w 0xbfc1c14397895e 0x71401d8273047e 0x1a9423f893b102e 0x109c37188af0dd2) (w 0xe8627a81f8847f 0xbc662482f112e1 0xe9a165c2cb058a 0x12042b143b98682))))) (q (q (q (q (w 0x1b7c3a4801f116e 0x35c01f43c18d92 0xfd60a586fa878b 0x624470441380d6) (w 0x10661b288468313 0x1d0c31482ad11f5 0x116c00f8a2f0f06 0xce449f441d80f2)) (q (w 0xcc3c1874301b6 0x3443c687911002 0x36e01080ef17b2 0xbfc14982150ce1) (w 0x123c3ec826910c2 0x53c20e81550c52 0x1e43c480d101b6 0x1e441568021062a))) (q (q (w 0x116c00f80ef17b2 0xcc3c1874303ce 0x9a411b871081a3 0xa4c286801b07be) (w 0xbfc27784f30522 0x123c3ec868f10c2 0xab400f87370c52 0x1e0c3a184a903ce)) (q (w 0x43c3c385670066 0x1a0206dc79100f2 0x2884109878b0afa 0x116c00f8af914ca) (w 0x11e4400834f0f1a 0x36c004805d10b6 0x1e0c15680d10042 0x2f643c887430066)))) (q (q (q (w 0x17603c845b01de 0x2be2068c0ef097d 0x1b7206dc8f714de 0x1e2c06d878d0eb2) (w 0x20043c1845b003e 0x135409e8033073e 0x53e06884f7078e 0x1dac2a4839b0ac1)) (q (w 0x15c0308479032e 0x80423b84750842 0x2427d84a900ba 0xe7c07784f7090a) (w 0x134c26b813d0066 0x126438c405d81a2 0x121400484fb00ba 0x53c07780d109ee))) (q (q (w 0x11da02ec0ef097a 0x13dc24280ef145a 0x55627b89c2829f 0x116c00f810f0ff9) (w 0x70a10ac07900ba 0x14410a81bf032e 0x135c0a7803300b2 0x3bc004815509a6)) (q (w 0x53e23b84f7090a 0x1ec22d801f0ff9 0x1740198b390e92 0x1b5c1804155821e) (w 0x80432841c38066 0x70c25485410d7a 0x1b620e1c37d0066 0x15c0e180331672)))))) (q (q (q (q (q (w 0x2403182a1054e 0x1e4407784f7090a 0x53c210813d02aa 0x121407789a700ba) (w 0x2202ec14f09ee 0x4f607784f7090a 0x53e3d680c50f49 0x55657c8a2901a5)) (q (w 0x121423a88110932 0x174049832909ee 0x12140aa413d827a 0x185c069415589ee) (w 0x36c14141c392ee 0x13dc24281550386 0x204424c849709aa 0x174049813d08ea))) (q (q (w 0x3bc27b84850012 0x18423b405d81a2 0x15c030819681b7 0x5561a4881a827b) (w 0x1a6c033c1f500cd 0x85627d80d08387 0xa40e4405d80ba 0xf2402e81530042)) (q (w 0x10d20a9c0ef0976 0x1e020e4c4bb0792 0x233c1524327864e 0x28c4678c128693) (w 0x2ab21a7cb0104a6 0xd3c11980a3119e 0x1af4468434f9526 0x8ce58082328737)))) (q (q (q (w 0xe6c15e82cd1825 0x18c03080670466 0xd3c458809308ee 0x2a4c013814d105e) (w 0x174087845b003e 0x135c1e480ef0f02 0x13dc27d89c309a6 0x28c1a4406782a6)) (q (w 0x28e0e1841a8127 0x65c09e805108ed 0x1af454b853c827b 0x7c05181bf027a) (w 0x16406d40a388b6 0x206c33586db0146 0xc0a680930f22 0x12a4087845b003e))) (q (q (w 0x134c26b80ef0f02 0x19c27b84fb1386 0x11da02ec05d02a6 0x17421a80090042) (w 0x13ec4e183c901de 0x1f8a010c15309ee 0x245c3d2405d91aa 0x3bc0a484be80cf)) (q (w 0x1b2410640938042 0x17426882788147 0x11e4051405d88b6 0x54428a87e309de) (w 0x3bc254810f0f52 0x6745a540a38126 0x158c2b0837d0a92 0x193c34e86df074e))))) (q (q (q (q (w 0x134c21a806100ae 0x11e446a849109ae 0x3bc51b845b003e 0x8405184fb028e) (w 0x116c27b827880af 0xa4536405780ae 0x15c0a88b1f014e 0x15e049802101de)) (q (w 0x24c077805d02a1 0x185404b800880bb 0x1740a384f709f6 0x3bc02b833907c6) (w 0x15e3d280930042 0x17601081471521 0xce41f180ef127d 0x28e0878323012f))) (q (q (w 0x18043b289870f69 0x312051c0a30432 0x28c3cc87a1012e 0x193c34e87370c8e) (w 0x25c5568790812f 0x51c049845b003e 0x25e010805d0142 0x1054144888b0ced)) (q (w 0x25c51c8a211602 0x13dc0a3809301de 0x10c4031802100ba 0x15e02b805d00c2) (w 0x24c02b8b1f0869 0x1741e484ba80bb 0x72202bc0ef00ae 0x17604980ef163e)))) (q (q (q (w 0x17427b84fb1385 0x1fdc2a48b4a812f 0x11d423c815f0a76 0x116c00f881b0db6) (w 0x28c458882e8147 0x1840dc81f303da 0x25c1e484350142 0x8402b84210952)) (q (w 0x12fa02bc05d09f6 0x3bc0108057026e 0x51c43c847680af 0x3bc02b8215097e) (w 0xa443240578042 0xa60108a91014e 0x24c58f84fb14b5 0x840148057037e))) (q (q (w 0xa409b80d08053 0x2841d640218042 0x13e4291880a8053 0x1761e484bc80af) (w 0xefc030c4a30421 0x18cc13040939206 0x10140ac40978542 0x1192051c43f02ae)) (q (w 0x247c17640d1879e 0x1f9206dc1f7088a 0x28e442d85df0892 0x25fc0108cae81df) (w 0x4f609a88528043 0xae471802b15b1 0x536041817f0355 0x215408b85ef13ed)))))))) (q (q (q (q (q (q (q (w 0x66449e415186ea 0x73c48941538766 0x11ec2b04157857e 0x67624c8ad4832f) (w 0x6220e1c2770421 0xaec1c185490746 0x1fc43d44189856a 0xd420e4c3cd07da)) (q (w 0x60c00380050766 0x22400b41cf827e 0x544d841f78cea 0x554286804702fa) (w 0x12c408b87fd11a2 0x494220831e841b 0x169c136867b140e 0x15942f2853908be))) (q (q (w 0x1bb432387350dde 0x8560be817f0e6e 0x29da119c827082d 0x1e5c3ae87a9023a) (w 0x57c0ed82331502 0xe1c353821084c3 0xb3c130802f1106 0x182130c79702b6)) (q (w 0xb3c0f98ac51206 0x2a041e0826080c3 0x56c030815f0466 0x6cc0ed80330f2e) (w 0x26dc1df40618066 0x1ae20adcb7b0776 0x1c340c686070802 0x1e5c3d78a810686)))) (q (q (q (w 0x1d7422d81f316da 0x1b843ef86df03e2 0x7c49a8a9704d6 0x56c03087ad037e) (w 0xcc56581b3005e 0x21d41e887aa831b 0x27f41088437168a 0x18dc40184fd01c6)) (q (w 0xf340de84a9095a 0x1e400a853b02f2 0x2dc405984290062 0x1b7c44286d5031a) (w 0x2db454b817b04d6 0x1dbc0df81f303e2 0xbc49a8b7b02b6 0x116c0d987ad1596))) (q (q (w 0xbe0308033003e 0x1d745b685110855 0xcc59e81b282f3 0x7cc0bc87aa82f7) (w 0x23245a28c1f037e 0x1bc4030801f08b6 0xcc3cb81b30f52 0x6fc24188a082f3)) (q (w 0x2dec4338749104e 0x5e4108838b1916 0x6cc37887a9003e 0xcc3cb80610f5a) (w 0xde20bcc02f02f6 0xcc1058b7b104e 0x149c20487aa831b 0x1d7428a8343023a))))) (q (q (q (q (w 0x1ebc0c68211183e 0x1ea4378817b02f2 0x1e5c03087ad0366 0x22820bcc033005e) (w 0x240c34681bf16da 0x1ea4030801f08b6 0x5e41c380330f2e 0x22820bdc02f0de2)) (q (w 0x120c0bc838706ee 0x1e5c0bd82cd0e92 0x7c01981b30f52 0xbe030802f0f5a) (w 0x6cc41381f102b5 0xbe378802f0066 0x209c01785910a99 0x9143cb824f0f52))) (q (q (w 0x93c27a802f169a 0xbc1228797169a 0x84c2d84061904e 0x243958b7309ce) (w 0x5c403c80a5013e 0x1e9441484d90376 0x93c3d483d50ace 0xbc5a682450f2e)) (q (w 0x1840adc10f003e 0x1e4c0ad878e80c3 0x177423c860b16aa 0xb142dd89cd0bbe) (w 0x1e9441480610f5a 0x1e5c5a6824f0f52 0x209c3ae802f048a 0x1e5c1f78b4c80c3)))) (q (q (q (w 0xbc3d28829048a 0x84c25885b082b7 0x18426c817116fe 0x8440ad87ab07aa) (w 0x1ea43d28829003e 0x9143cb8b4d049e 0x10a43654061805e 0x56c0b887ab07aa)) (q (w 0x1e94414801f09b2 0x1e5c5a6824f0f52 0x3224283802f048a 0xbc122879700c2) (w 0x17c44a803e80c3 0x6ec09f81450012 0x9143cb84d90f5e 0xbc5a687a51052))) (q (q (w 0x3c4434803e82f3 0x29404f890d0012 0x1e9441484d902f2 0xbc5a682450f2e) (w 0x2a5a030c0610f5e 0x158c2af84810faa 0x7c50b86c90dbe 0x1840df802f169a)) (q (w 0xbcc1fb40618f56 0x1eec40f86fb0b3e 0x2d3400f845b0292 0x1e9441482450f2e) (w 0x10419a401f805e 0x141c27a8a5f06ca 0x7c3d4806103aa 0xbc5a682450f2e)))))) (q (q (q (q (q (w 0x27c09a84f4813f 0x7c3d48061169a 0x56c01782450f2e 0x1861b18586803f) (w 0x20a41228797003e 0x1eb204fc02f0f4a 0x61c3d485150a4e 0x43c09a814906aa)) (q (w 0x8745a683351646 0x20a41228797003e 0x5e63d7802f0f4a 0x1e9441484a3003d) (w 0x27c0bc401f805e 0x7e00f815b0f56 0x150402389d10d51 0x142c48a88e70a76))) (q (q (w 0xbe00f84b10a26 0x16da023cc930f85 0x20ac3e0409f8a1e 0x14442b1415b803e) (w 0x1e720bdc48102f3 0x2b1c257418d83f6 0x1fd4335847d029a 0x6ce00f881b0fee)) (q (w 0x155425783ff0211 0x2f6c5bf41db803e 0x842948282843b 0x91614586cc8467) (w 0x2dfa127c01f0c9d 0x1b0c06842618082 0x3042068c01f1036 0x6c14a427783d6)))) (q (q (q (w 0x10f435986430b4a 0x26e45f44289803e 0x7c41642958852 0xa4e00f8292856b) (w 0xa32148c01f0521 0x7c1d5428d803e 0xd2600f839c85e7 0x6b20d4c01f0351)) (q (w 0x7c0d541ad803e 0xc7e00f831e8357 0x20c2191c01f0645 0x7c18e434f803e) (w 0xc9600f8324863b 0x1fd21a8c01f0ff9 0x7c42a4355803e 0xdd600f873086c7))) (q (q (w 0x1cda1bbc01f0ce9 0x7c39a4379803e 0xe6e00f881a86fb 0x229a1cec01f0c51) (w 0x7c45443a3803e 0xeae00f88d0874f 0x1fda1d6c01f0e75 0x7c3ff43c1803e)) (q (w 0xf3e00f88de878f 0x239a1e8c01f11c1 0x7c47943df803e 0x101600f864a87df) (w 0x23aa204c01f0fb1 0x7c47e4415803e 0x106e00f8900882f 0x1a2a20ec01f0d05))))) (q (q (q (q (w 0x7c1d44425803e 0x10ae00f88bc8753 0x18aa21ec01f0c91 0x7c31a4441803e) (w 0x112600f8910888b 0x1a7a225c01f111d 0x7c489444f803e 0x11be00f870688a7)) (q (w 0xae206cc01f01b1 0x7c22342b9803e 0x117e00f845e888f 0x1d3a23bc01f0d69) (w 0x7c451447b803e 0x120e00f891688fb 0x1a12242c01f0dc9 0x7c63a4489803e))) (q (q (w 0x126e00f863e892f 0x312195c01f0655 0x7c23340c5803e 0x127600f88c288cf) (w 0x1fba24fc01f0ed1 0x7c45644a5803e 0x37e00f80de8973 0x8f225dc01f1189)) (q (w 0x7c375423d803e 0x42600f8108897f 0x6ba269c01f1055 0x7c1d241af803e) (w 0xe8600f83a0874b 0xc621dcc01f0771 0x7c0aa4319803e 0x45e00f811682ab)))) (q (q (q (w 0x7e2126c01f0499 0x7c0b541f9803e 0xade00f82b682d7 0x19a1e9c01f07a5) (w 0x7c1074067803e 0x48600f8120841f 0x53a158c01f0561 0x7c0a6414f803e)) (q (w 0x54600f8150829b 0x6220abc01f02ad 0x7c0fb4189803e 0x83600f820c83ef) (w 0x1d200fc01f0429 0x2e945dc407582be 0x135600384de842b 0xb9a26cca690041))) (q (q (w 0x1dd2173c0330fce 0xf4226ec81906b2 0x12743a444df88f2 0x12763c8839b0cd6) (w 0x1386156807f0521 0x13a44e989d10e51 0x179411544e38246 0x47424483630736)) (q (w 0x179418f422b8686 0xfe218fc3410c0a 0x2a7a1a1c22705a2 0x5fc051414b8296) (w 0x21042af8563001a 0x19ac42881590352 0x3608a81cd0cbe 0x28e3a881e30ec9))))))) (q (q (q (q (w 0x56604c80ab0e99 0x6ec00480270151 0x2ae2013c0ab0cc2 0x198400440a985b6) (w 0x1e920e6c4c50266 0x8f40b541e38fda 0x29dc2ab844a847b 0x162a0d1c1a50346)) (q (w 0xbcc21382ff080e 0x69634e86df0692 0xb6e37389fd12e1 0xd2637389fd1891) (w 0xb6e1a4830f05b5 0x1aca181c30315e5 0x14fc00884b5085e 0x111c1d58449082e))) (q (q (w 0x5de1cd86db02ee 0x1ab216ec2dd0815 0x151c36943498a42 0x108c33944078226) (w 0x2214232846307c2 0x44c20385610dbe 0x1464409814d035a 0x692089c47f0a3a)) (q (w 0x6962e885cf04e6 0x11fc08986c50165 0x9c613884048227 0x541ff8637095d) (w 0x5f429b846108c6 0x145c1aa4273829a 0x145c43a43e190ea 0x19ac0a68ac70366)))) (q (w 0xe444343ff8736 0x31a43c044078276 0x1dc4e385c08847 0x225c0cf862508ae) (w 0x3ec45a830d061e 0x6fc0618935071a 0x7643b783270066 0xef))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1992482575180009390086),(6,15827702762800020709401),(7,3033022500816123363345640462213086264139325454),(11,130868618266211813188427790),(14,136903090692231),(15,289709102095041303833324281883),(16,127008090284239),(17,113811735502881),(19,932341340871843978),(20,932351236409368715),(21,968365739173101703),(22,16174653495),(23,7018540703383010556353637383290886),(24,183623811194950),(25,1581239),(26,136905305563302),(27,8855504605810728960144),(29,34155991723241357808361504),(31,126456119214201),(32,75263602088707657959678102),(35,1035945572240769113),(41,66497856775239131735425170),(42,1941675),(43,8006855315719552426126),(45,66497856775239131735359626),(46,14161649810),(48,136901480013993),(51,105557143257120),(52,12886179873),(53,1117024664419754118),(57,4462655061344409536269463927890072),(58,1121528812796502220),(59,1116998820660781081),(70,23575750664013640577925126),(73,869291496851210400),(74,5903674260600472608903),(75,7121235942204310143114),(79,1585333595127021600),(81,1035911486843437089),(84,1085473624411078809),(88,1117027412192166038),(89,183623811194894),(90,1819516379179941928),(91,117112015798416),(92,136903627563161),(93,616566683046265496742223143065),(94,8486434619096563007647),(96,131957033328807),(98,508942495779250208),(99,69823398970913886044692535),(100,8523364149784896331926),(104,3210111815179927961614),(105,136354878382214),(107,113811735830663),(108,435608955238943130092068502454892681674762),(109,106114617417881),(111,40684077965331),(113,75262753529472517571543191),(118,15906488491),(119,72846303995931744575815833),(122,116010826260627),(123,1612355194636263462),(124,968361891486474387),(126,8523224525001301680266),(128,13726044038708564082772),(131,1121528264047124661),(132,5369356358),(133,4462655056206179551408873255616652),(134,55616823422433217888854151),(136,1072111387911702669827462397966),(137,2292164851882425657690260825645070),(139,5906292758),(140,6826083530126795202702),(141,1585329197147217937),(144,4464508430438440894495),(150,8892118861434395500689),(151,14429577351),(153,932333094467477639),(156,1080969475833340048),(158,1121496924475875481),(160,487304290122605574295806762269036482232358),(161,8486470661088258408595),(165,968387731620216967),(166,1288072926284996619),(167,1080969467443666976),(168,9186870406958606073878),(169,100615985537169),(170,47834259308566),(171,508942495779119121),(172,788217355561451536),(173,9150512849917301080096),(174,113813212414094),(175,16712081601),(177,7121253956603356496011),(180,19647295328250134937272348),(181,7248601130),(183,4239479217460481894408915371786376),(185,8117436673482283974801),(186,1540287703248658454),(187,3394579251515822956573),(188,1585314902959194137),(189,12986899684491962556433),(192,932351236409311377),(195,136349642924089),(196,4169342498765279756337),(197,4464621016580431929376),(198,1121502421832638609),(200,10552465377525772836886),(201,132505044361392),(202,1116998270368808993),(203,1585317651671523360),(204,824246153520488583),(205,113812741693455),(206,1085485721588998279),(209,1540278903531364367),(210,560846487607681651635434110033070532198432),(212,1288047087694594070),(213,1288047087694594062),(214,1288047087694561294),(215,104584702257689168431013907),(216,7932924198398517723281),(217,3246982771582160855063),(218,105563586428961),(224,75264524574545525981036622),(225,103915929821352),(226,11806425149670160719904),(227,66523607851037),(228,8523328116583991533599),(229,1121502421832769696),(230,7637740264422146023577),(231,7600882812768327278739),(234,16644751449),(235,1612415122650497071),(237,213311497642063),(238,10470162465),(240,34155991687204313848209440),(241,12886196257),(242,105563586494497),(251,2914878324013321682975),(252,131955220480032),(254,9664340047),(255,1044962121505972430),(258,932345738918355079),(260,222104838832168),(262,3763527647087430983702),(263,136353804419104),(266,96768768704647),(269,16175136961),(270,101167352037523),(272,34155401386890355515187232),(276,61484056204829929571723992932211417132),(277,544983939262373913),(278,7121289984850552684678),(279,118211393020039),(281,1080990918592028825),(285,968380033428308121),(286,463909797436407846),(287,34155401386890354911084572),(290,8486326530504804843567),(293,15503646889),(294,10469703712),(295,413),(296,571993284664942018605995933830),(297,8892371093253319475377),(304,616559428347604643700182032534),(305,788217356501565579),(309,1585329197416046624),(312,100949770410218776846098446),(313,6775032937432938345932275887366171),(314,101716906614955),(315,788217356501598353),(316,136905372663886),(317,14759061656807043137586),(319,9187564045975428710573),(320,1121528813870252205),(321,1117024664487125199),(322,1085495066498539680),(323,100617461899411),(324,50180567831523968849907515283501858826),(326,1360113478899417126),(327,869290946692645017),(328,1360113478899417102),(329,1360113478899384334),(330,13430860050304890167372),(331,869295893890982033),(333,127005875232903),(334,8486452634044761030790),(335,8486322025807343861928),(344,10469638176),(346,1117024663345168416),(347,15435612198),(348,11806461178465904492561),(350,105563720744993),(357,9187564043225642967215),(361,1121528812326477993),(362,99516406693921),(363,12885172255),(364,869298093518168209),(365,9187564043225575891120),(366,1085494517749325969),(369,544971292731113504),(370,9150666051476381884584),(371,8855261411430918094992),(372,106113476567073),(374,7121253956603625078937),(376,9187564043225642926248),(377,1441187618644951072),(384,27918860446),(385,1040432131384664214),(386,824246153520562329),(387,1040453024387563727),(392,136904768463029),(393,1085481323139833991),(396,544997684231725112),(398,1396146674501828646),(399,931024605758134528724196319254),(400,1035945575932190859),(401,1396146674501730326),(402,1396146124410372118),(403,10604445729),(405,5030631862444790136849077864095777),(406,968361891486376071),(407,8486331036855224877224),(409,199018517487658),(411,87971601793047),(417,8892371089403418108049),(420,1121528813870309589),(422,968370137823649937),(423,124523824041323385426673696),(424,17594266599438),(426,6174736416),(427,8523364152535823220878),(429,12322934004626561294350),(430,5030631862445306618660444455690272),(431,131945757810735),(432,9187514495932623872204),(433,30790016974870),(441,1121523315305160857),(442,62128581705807),(443,432),(444,420),(446,416),(449,274748167525040156),(450,869295894494912657),(452,788225052746457119),(455,9187564043225710379214),(457,475417035532276995045563179055),(458,1585386373429977120),(459,103366921131724980882096200),(460,11142297321521979711530),(461,428),(462,424),(463,105563720712225),(464,1080981572138762272),(465,6174687311),(466,11806425149670160793647),(467,596758433233301074223644999712),(468,544997684231733304),(469,17594266632214),(470,56630755123279),(471,1085495067438227601),(472,1085497817827762342),(473,824246153520504977),(474,87421711753363),(475,1585329197415661585),(476,11806461178467179749408),(480,5906235424),(481,220457719136328),(482,1035941726031044729),(483,6912786470),(487,7785431122),(488,6174670880),(489,13825310762),(491,203426093613138),(495,43435675926542),(496,14315218387336159625248),(497,1116998272919207993),(498,136904701501641),(499,8523359645636050149535),(500,1121523315238314134),(503,66526359715872),(506,118209782341767),(507,8486470661086043586694),(508,1085481871218172070),(511,299605368596228804067528531991),(514,66526628151328),(515,65289927174381174294454407),(516,35738154827808),(517,1085494517749383337),(519,14027440331),(520,118761685377159),(521,9150666050928773619887),(522,355801964828901393),(523,5167644698),(524,1121523864993980569),(525,355801964828868625),(526,5838725145),(527,65289669010057027776749704),(529,10604478497),(530,43982545723406),(533,66527433523256),(537,4381495708741934918596408827347078),(540,199018181959757),(541,199018182058061),(542,34155991687204313848217632),(544,62128313196576),(545,1855545174051389472),(546,4464621020978478514208),(549,6174728218),(551,10551893412126692392977),(553,35737886392352),(554,927847086018904097),(556,66496823744058005826723980),(559,6577274922),(563,56631023493134),(564,1121502422235340957),(566,1035927973074952206),(567,11142914363599129722894),(568,1121528811319795872),(571,56630687957071),(573,69521130482871455388450832),(574,927827294809686048),(577,35738154893344),(578,36574175408367542556950545),(583,292764765259038737),(585,105563317993505),(586,118210990121095),(587,1288115257482665998),(589,292759816450072593),(590,783705502147403802),(591,224305673928729),(593,12416573609),(594,62129386946608),(595,11142342363015744405542),(597,3210107309380807507974),(599,26039001160),(601,100948589850123809736286222),(604,48383813427217),(605,5369241629),(607,355810211233259546),(609,12322888959833657188366),(610,932333094467510411),(611,13726043988679308247090),(614,1121528812863414441),(615,9187564045975428710574),(617,66526292607008),(618,465519862336859903924739702923),(620,1040449725315334290),(621,8486466158589753491595),(622,9187523502031762809013),(623,14026506272),(624,11142189240628413808657),(625,826972057051852366034575482903),(632,1540278906014588953),(634,14362542169),(650,136353804386393),(661,136903761952921),(662,1121502421899804825),(663,968380033428209799),(664,75264524642103368145567896),(677,224306613780509),(681,10201079841),(686,968361891486474385),(695,114363102224523),(697,8486326528306452881555),(706,1121502421430042769),(712,12886147105),(717,9150620994039631102016),(720,869293695404581009),(726,136352328237113),(730,126456051818550),(734,9187564032779745624237),(741,1657386792527921232),(742,1657386792527921200),(744,1657386792259289136),(757,824246703410520199),(767,7896026203902222459014),(769,13873068568094002020408),(770,1693419988130136120),(787,69521130766646066038259846),(791,8523364152535823073454),(795,213856219643910),(796,8486466158039661658246),(797,216055242899462),(798,118211594018951),(800,222652312666118),(801,224851335921670),(802,224853617901608),(803,3449143),(806,3547439),(809,58034896418086111723847830),(811,106115221594272),(812,3514641),(813,109413756493959),(814,1044962119358226606),(815,3514649),(816,932341340871843987),(817,788217356233130129),(819,927847086958428193),(820,2482463),(821,3514655),(822,247715023680618510),(823,220455571390504),(828,3186987),(829,1697298636805591089158),(830,9187564043223361241256),(831,463901001410535438),(835,936862535235395729),(836,2810167),(839,3449175),(840,3547447),(842,3350841),(843,274747617769226268),(848,116010759012502),(850,3547457),(852,3099395317538511470598),(853,222656742391880),(854,1121528813870317781),(855,64685206127272410331078795),(856,203416564064306),(857,224306009833544),(861,299615645461887276137289482254),(864,3481935),(865,3514703),(867,100617193595030),(872,3514711),(875,3416411),(877,3514715),(883,1121528813870227632),(886,3449191),(887,3416427),(890,1288108112200589337),(891,1085481323139809415),(898,74961924144223049041117326),(906,3416435),(907,3449203),(908,936862535235281035),(912,968375087236817043),(914,1035933478015516705),(916,224306345467980),(919,1823983689688825871),(924,1117025214175772877),(926,1040449725382910156),(939,1884259),(945,963883580156223566),(950,12322785372643577421855),(953,193519348719648),(956,788217906391654539),(958,9187528005632128393366),(962,75263233198863278546731041),(970,28724166703),(973,85772108693537),(985,1085495068377948360),(995,1080977173152145472),(1000,12322934004626561294410),(1001,14832836817),(1005,87421711687819),(1006,932357836364963985),(1007,3449209),(1008,720663362091008134),(1010,119311441690777),(1013,1585315452715278367),(1028,1040449725315334286),(1030,932341341543014539),(1032,116562259992721),(1033,3547423),(1034,75264524592565423122784444),(1035,11806425149669892284448),(1036,1121523862846480534),(1038,106115020095641),(1049,968374535870169230),(1050,11437526296992653131814),(1051,1842020078430904330),(1052,132506722082992),(1053,118211527385238),(1054,1040432129304051850),(1055,8892366588004559020166),(1058,127558852468911),(1059,1121523864993988761),(1061,968361891486441614),(1062,932341340871843994),(1063,13208413754460270682191),(1064,3514721),(1065,1121496924475826326),(1067,508942496047685664),(1068,87421711769734),(1070,106115288629401),(1071,62871780364736984255660168),(1073,9187564043225508987053),(1074,113812742193290),(1075,106114617548960),(1077,1117010367546597430),(1082,213310893555784),(1083,720663362091032723),(1086,7084265876919165763648),(1087,355810211233259542),(1088,932341340804694166),(1090,3383631),(1092,127006882062511),(1094,132504104575136),(1096,1085494517749522601),(1097,55617118610871343442477204),(1098,1040432130981970062),(1100,235851150450758),(1101,923333041904107668),(1102,190221350682650),(1103,118211795427475),(1106,74962293209700666021634190),(1109,132505715417264),(1113,1040445877024596103),(1115,10201727009),(1116,968361341596418201),(1117,7084382987553988771984),(1119,118208171532426),(1123,1918673076490464280582),(1126,1499200),(1127,113812742430862),(1130,132505379938511),(1131,13208332681418425950255),(1132,932333094467453063),(1133,199027510231114),(1134,9187564033879257505968),(1138,995413729243398294),(1140,1040432681274704047),(1142,9150670557827942711496),(1143,4464621008333423632416),(1144,1121523862846406824),(1146,136903694680169),(1147,9187577558973267247304),(1153,106115020226720),(1154,75264635318065312367788238),(1155,1585329197147226129),(1156,463918595677020207),(1157,118211594494102),(1159,1585333594590093344),(1165,1121528813870252208),(1167,106115020071065),(1168,132502963167313),(1169,12322780866295170981919),(1170,190225981235231),(1172,4169432585602509176864),(1173,684626314170916880),(1174,1040449725517127830),(1175,114363102093451),(1176,69520060742900351029821599),(1178,106115221414045),(1180,132506654793897),(1181,13577312604387052888111),(1182,716158662213771398),(1183,136903359135890),(1184,1035925232752582790),(1186,106115221397657),(1190,118761685926023),(1192,114363102478471),(1193,1121523315305357481),(1194,8486475169637500305608),(1195,8486466158589753508040),(1197,8486331036855090659496),(1199,10551929453568162258970),(1202,132503232192687),(1203,12080971821),(1204,136904701575337),(1205,869295894897623185),(1206,136904701305001),(1208,1121530463808970968),(1212,9187577558973266985127),(1214,106114483200145),(1219,96718234826095207838384153),(1223,136903627759817),(1225,118209782145162),(1228,136902151184556),(1238,869295894427861149),(1239,72542670448848202592682128),(1242,544757697290793403921059741836),(1245,179771359182854),(1247,14832697501),(1248,118761684885575),(1249,118761685942470),(1251,1085473625686122641),(1252,136904701567177),(1255,869295894964732061),(1256,1504253408134668358),(1259,118207567044679),(1260,198465338834984),(1261,15503794342),(1262,1040450275608019079),(1263,828762947421692051),(1266,127008090284233),(1267,1040450275608092807),(1270,87971601793039),(1272,100616455241874),(1273,1040432129304051847),(1274,1121526065158389941),(1276,827009236169709322316370542671),(1277,132505379938449),(1278,136903762043084),(1281,9187518998982964994201),(1282,136904768413877),(1285,1121523865061089449),(1286,1121523315305275561),(1289,12684951709),(1296,127558852731087),(1297,932333094467485841),(1300,1121528264047395029),(1305,13726043988679308509266),(1306,136905641001160),(1311,10551929453568162258958),(1317,1842034374364004401),(1318,13208413748962376736809),(1330,1121528813870309583),(1331,14564352146),(1333,1040449725315375251),(1339,188022394642454),(1340,188022394642502),(1342,14564319433),(1344,16644243545),(1349,824246703410585742),(1350,932333094467453073),(1355,1278045),(1358,7711671376794841366666),(1360,222653185220614),(1361,1639371844329545772),(1364,1085463729074946190),(1367,96218408665226),(1369,127558852403369),(1370,936862535235526815),(1374,28723126303),(1379,1751930493697449994),(1384,86871888756769),(1392,8486322025256245641350),(1393,576949579437753854169768378502),(1394,1040440377788973190),(1396,96218408771726),(1398,8486470663288824971398),(1401,1040432681274695830),(1404,127008023109798),(1409,8486326528305781686406),(1410,118211392749703),(1411,131951059410991),(1412,25995004526041467670028294),(1415,977399330801049742),(1417,8486326528305781686415),(1422,100615985488010),(1424,824246153319137418),(1425,828762947891486858),(1426,136905372786854),(1427,1040445877024710791),(1431,869298093920878737),(1434,927828394320977935),(1435,12617969311018801094687),(1436,105563720646689),(1437,7600923336362504347663),(1438,106114953126063),(1439,788217906391597191),(1440,788217906391621767),(1442,136904701239465),(1444,14832787611),(1451,96217938935951),(1453,35737819283481),(1455,87421443252359),(1460,196819561537574),(1462,131955220938833),(1465,824250002012627091),(1470,96768768655499),(1471,101167352152230),(1476,69521130766659259036942470),(1478,1044952773643403353),(1479,12322888959833657434129),(1481,119311374590104),(1492,1085463728873529489),(1500,96768768704678),(1501,824246703410618515),(1502,75264635363083714307678375),(1510,828762947488833683),(1511,720663362090942603),(1513,824246703410593945),(1515,6789226074074862731402),(1521,824246153319178382),(1531,85221950218374),(1539,8523364137141049614495),(1546,1040449175492542607),(1548,1121530463808970936),(1549,132502963200105),(1551,869291496448450713),(1554,1121531013564604623),(1559,869293695404605585),(1562,7600923328665922953231),(1563,108202661326189092844003375),(1564,1121528813870096557),(1565,1035907085978181711),(1568,136903694655641),(1570,995410430440046736),(1572,1121528813870317752),(1576,8117346603139205382289),(1577,66498483964537087903039633),(1580,8117382631936224346265),(1584,13872496536164938293303),(1587,1121528813870252237),(1592,113260301246479),(1600,86871888822305),(1604,136903694672053),(1606,106114483216529),(1607,1121502421430018193),(1608,86871620321313),(1611,103916198355110),(1620,8892371093253386789040)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2394391 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x30e648897d1331 0x26b207dc96b0f21 0x324464080c3191e 0x1dbc23485a08187) (w 0x6fc03b858503b2 0x6ec5e788be833f 0xe3426a41d9837e 0x11a4097800900b2)) (q (w 0x67c3cd81d901f2 0x1dc06181bf00ee 0x19b203bc75d037e 0xb6461740c398e2) (w 0x3e61c58077037e 0x3e4108836d0709 0x6fc32b40f980ee 0x3e603b80f906ce))) (q (q (w 0x15e40480570041 0x3e607c82e915a1 0x84460f836d1125 0x4cc00440e581ca) (w 0x67e11d884b00b2 0x217410889350219 0x4dc072819f015e 0x43611d884b00b2)) (q (w 0xef405880370c49 0x82c1c5888d0176 0x239201bc137021a 0xdc5a481dd0aa2) (w 0x3e440e81370476 0xbb2058c1bf00ee 0x2205dc81d10ce 0x219c5a080e581ca)))) (q (q (q (w 0x212c02c81370162 0x1dc07c881d0476 0x323407240b1837e 0x4dc40e80b1065a) (w 0x8ec0df884b00b2 0x141202cc07701f2 0x11b203bc50314ce 0x79c3a840b1854e)) (q (w 0x114406640e58f6a 0x4bc0dd40d581aa 0x1e4207cc147037e 0xfac20f410d955e) (w 0x1bc03683cb0422 0xe420880ce80db 0x3e402c8b39037e 0x51e07c8059073e))) (q (q (w 0x67e07c8059073d 0x5b40b3810500d9 0x4ec59c8039080e 0x1640df8147033e) (w 0x3e402c82bd01f2 0x1402e863c80db 0x1bc0df8039019e 0x16459c82bd0fca)) (q (w 0x1641cf80f900da 0x16459c406d81f2 0xe41cf414781f2 0xe607c8059028e) (w 0x51e15182750549 0x12544a6805d0795 0x4ec0b38105000a 0xaf41cf8039037e))))) (q (q (q (q (w 0x2cea02ec05901f2 0xb243c8867f0656 0x5943cb81030422 0xaf41cf81bf0cb6) (w 0x40e39282a71672 0x40c18582490421 0x941f980d504fa 0x4ec01c8479037e)) (q (w 0x27ec40887e50a52 0x2ce41cf805d0a46 0x9602c80f900da 0x3e41cf813b0a09) (w 0x140128a6700b2 0x1f94228805b00ba 0xe7c15e805d0fa6 0x6fc00180f900da))) (q (q (w 0x164034400580b2 0x140df87e0804b 0x1f6c45f8025000b 0x60c22c4039804a) (w 0x1760df80090b22 0x12036c90b0795 0xe402c8493026e 0x2ea43c84005804a)) (q (w 0x16400281e2804b 0xe604e8790800b 0x13fc1e580f318a5 0x16609880ff113e) (w 0x5ba06ac2d10f21 0x103c1248811020a 0xf601e80cf019a 0x1192066c1eb0ab9)))) (q (q (q (w 0x1ec43e3844113ae 0x33e1cd86c3000a 0x3e6157801706ed 0x3fe2818b0f0a09) (w 0xc45983f11539 0x4161b88c488207 0x14b415388f50ba1 0x2484215413186e2)) (q (w 0x2ee43c841378782 0x5960be83aa8277 0x4e0098015078d 0x12e025804d08bd) (w 0x13611c82370519 0x22220b3c2c50f21 0xc7c277416d879a 0x5be3ef86470d1e))) (q (q (w 0x48655e81211131 0x1b4453c83fd072d 0x67e1cd83550782 0x1e420ecc68f06f1) (w 0xb4c3c842379552 0x8ee3478a768473 0x1ca2124c24b05c9 0x67c1068417106e)) (q (w 0x98613088528497 0x1ea43cb81290419 0x9f60ea81f884eb 0xa3c1668903185d) (w 0xa3e2558154851b 0x11da15ec14715e5 0x1f043e687cb08fe 0xb661af829285a7)))))) (q (q (q (q (q (w 0xaf611383030579 0x11e424083430e91 0x1e415e42e58212 0x19ac1d581ab021e) (w 0x5b417242e98736 0x145c04386a882db 0xa9c1ff813706a2 0x16b43d78453121e)) (q (w 0x1e940be87970ee6 0xe6c335814d10a2 0x1e5c48783fe85cb 0xe6c42887730f5e) (w 0x5b417283ab061b 0xf7a0b6c1a103c6 0x10a417c88c70032 0x16bc2dd821107a6))) (q (q (w 0x11e422d85df0816 0x5c13882a70556 0x6443d2817d0f5e 0x1b0c335845b097e) (w 0x5b43c880890736 0x5b60d081e306ee 0x75453c42718f4e 0xf343d4839b0da2)) (q (w 0xb96113888915f2 0x1c6403780bf00b5 0x1cf465483070e0a 0x48202dc49907da) (w 0x16c05fc7a903aa 0x126c3b787491426 0x6843d287af038e 0x9c417287911272)))) (q (q (q (w 0x71e23c83c080b7 0x8412985071952 0x16c3d3856704ea 0x16e3d281d302da) (w 0x1b0c3c8827305d1 0xe6c0c583d10cd6 0x1ebc3d6847f0882 0x6220b6c05b0f4e)) (q (w 0xc34241836305d6 0x16b43d6851705c6 0x7e43d387af0f2e 0x12f426b805284a7) (w 0x7d427f89e500b2 0x16602d87ac80a7 0x5b60b6805b04a5 0x7d615f848d069d))) (q (q (w 0x1d740c38a8101b1 0x83403c87a900ae 0x197c22d856706a2 0xddc352839b0cd6) (w 0x1e4404e82bc80af 0x15c08781a701f2 0x93c0fa874902fe 0x92c3d440578f5e)) (q (w 0x43c03c80811012 0xba41d581ab0f22 0x159c1cd866b00ae 0x840ea405788b6) (w 0x15c3d640d98a0e 0x23a409c8b7e80af 0x55c3c88339044e 0x4e63d687490936))))) (q (q (q (q (w 0x15e0b6805b00ad 0x141c28780210f51 0x926124879080b7 0x94e3d785ad0889) (w 0x159c13a80210a0e 0x16402b816d08b6 0x45a02bc7a505ae 0xc202cc7a90a1e)) (q (w 0x11fc0c5416d9382 0xaf6444879084e3 0x1eb216bc4fb0d41 0x22138c7a704e2) (w 0x6b210ec227043a 0x12cc20d41ad824a 0x1b0c3d3874900fa 0x22943c8407d8736))) (q (q (w 0xba649287a685cb 0x37c00586370dfd 0x10a40a6803f052a 0x1ebc3cb87570ee6) (w 0x19ac12786df0f4e 0xfd401f400b8736 0xc04377800a860f 0x2e2e180570342)) (q (w 0xba61cd86db05d1 0x29341b182670d2d 0xc3417183b90666 0x1ebc2d687ab0eae) (w 0x93c34e83150f4e 0xc0437783790dda 0xba40c780570342 0x1aac2a5819684cf)))) (q (q (q (w 0x65e1bf82090c8a 0xe0c2f982fb0bd1 0x2e133800a8413 0xc4c4ab87390869) (w 0x126c3a48499033a 0xfc00180d70f22 0x5dc3b7419d8f5e 0x63c1044177952e)) (q (w 0x4dc28b851b02ee 0x29341dc82a704de 0x6743cb85ad05c6 0x1a943ab87ab0016) (w 0x1c5c37687af06ee 0xfa005c05706f2 0x2fc3d7414b8296 0x145c2f98188817f))) (q (q (w 0x94c17183b90c06 0x4820bbc7970b5a 0x1aca090c7a90a1e 0x9c43c8419d8a8e) (w 0x15c3d78121060e 0x99c3cb41218016 0x8bc05f41218242 0x48402b800b00d6)) (q (w 0x1ebc0bb87ac817f 0x2fc12787230d3a 0x2c22005c0570016 0x1014260851b0876) (w 0x11e440883c109a6 0xf143c840bf88b6 0x2e00587a48243 0x2a8c28b86ab0e05))))))) (q (q (q (q (q (q (w 0xf441aa84390806 0x11fc139826a82ef 0x123415f843c8413 0x1bdc23c88ec84cf) (w 0x1e4204fc03f013e 0x49c01740d781ae 0xeb41ea81af02ea 0x1b6c36886c30cd6)) (q (w 0x74c005402f8736 0x1401787a8824f 0x6be011859a805f 0x6bc3cc81290475) (w 0x1ed41bc802f0cce 0x1ee428781a100ae 0x2c00287a9024e 0x27f435683ca8017))) (q (q (w 0xa4c3348496805f 0x1e441008b35136a 0x9fc61c82c50832 0xa9c12089f50422) (w 0x319c2dc844d08a2 0x272401783c90dce 0x2c94109858f0342 0xb2c45d402f8016)) (q (w 0x218c1c7891b1892 0xbc093c58f03fe 0x281433e402f8016 0x246c16e821105a2) (w 0x7fa0d7c58f0502 0x163c0d789fb0692 0xbe005802f035f 0x174415f81090e99)))) (q (q (q (w 0x270c1e6824f0e12 0x1f41e041d38afa 0x18542fb81d280fb 0x89c0a341d38016) (w 0x99c3a441ff9912 0x1f43d481d30672 0x1d320e9c7ad0afa 0xe6c0ab86c30062)) (q (w 0x55e19c89c3079a 0x17dc0ab807d0f51 0x1eb40e986190c22 0x1f6005802f16da) (w 0x141c0178b6d0781 0x264c27f407d80fa 0x1e9a048c2d70122 0xbc0abc7ad08fe))) (q (q (w 0x30540a38b7e83a7 0xd211dcc89044e 0x4a408b4241844e 0x2442bd42678f2e) (w 0x2461138b7f028e 0x1eb43ae8113047d 0x13942b384250112 0x672044c0891406)) (q (w 0xd2c1a289290c8a 0xabc132851d0a32 0x1d84108803b03c2 0x322450680890f7e) (w 0x205c3d6403b9406 0x1e9c3b686c50d4a 0xce42fb89c3079a 0xec2be86190c22))))) (q (q (q (q (w 0xee64480910f22 0x1eb41578c71002d 0x141c0d087eb0dd2 0x5e01d82410f22) (w 0xf04274876d0f4d 0xe6c33581910d86 0x90411d403b8f52 0x5e00b803b0f22)) (q (w 0x43c08a80530eb9 0x2a5c13981a91426 0xf4433586c30a86 0x6843cb81f90736) (w 0x87c1648bb88077 0x74c00b803b0416 0x1e9c017800b00fa 0xabc0fb87a68077))) (q (q (w 0xbc3d6803b0f22 0xec28383c08077 0x8244af403b83a6 0x93c36f87ad0f2e) (w 0xf041cd86c30cd6 0x5c01d87a904ea 0xbc2b3800b03a6 0xaec179401780fa)) (q (w 0x21c0d6402f867a 0x96c1ec89228077 0x9b437f86790c6e 0x1dcc0a685a7052a) (w 0x19ac361845f0dde 0x10a418080df0dbe 0x1e9c3ab824f0736 0x14e2e181a10f56)))) (q (q (q (w 0x14a03ec3590e41 0x53431b4053802e 0x19ac0ed83d901be 0xf0408483d10852) (w 0x1eac3d381570736 0x5e0298017010f 0x15ea029c1af024d 0x694204408985ae)) (q (w 0xf5a048c24f0e12 0x37e4aa88f70952 0x1d2424f818d0eb9 0x59422787910c86) (w 0xe6c335814d10fe 0x10cc074893e8227 0xdc44a984ff13ba 0x1ea43ae850707d2))) (q (q (w 0x43c09481150366 0x19ac3d3803b0226 0x7ec14641138736 0x18dc25783e08323) (w 0xec0a6830d02ca 0x1ebc3d3890f0ee6 0xe6c36f866b0226 0x1e5a01dc033049e)) (q (w 0xee01d81138066 0x5fc2a2848b0d51 0x49408f809d0e92 0x6ac1e08355087e) (w 0x202403c839b0cd6 0x1ea40108507021e 0x2b20a6c03b0252 0xd542a1814d02e6)))))) (q (q (q (q (q (w 0x29ac074866b092e 0x1364582839b000e 0x8449685070342 0x4a43d4880900f2) (w 0x11d2056c03b021e 0x841f68507038e 0x1e43d7805901d3 0x166056803b06a2)) (q (w 0x2b61a8819b0781 0x1ea401085290eb9 0x9d20a6c129022a 0x5341a8807901d2) (w 0xec22d85670066 0x14841ab403b80b2 0xec08940598042 0x235407785328077))) (q (q (w 0x84455892d09a2 0x4a406c811681d3 0xec3cb80050f52 0x15f42e540ef8066) (w 0x1864177817f0512 0x5441b8866d0a76 0x1434283850902aa 0xc9c0d185590aae)) (q (w 0x19343d681170962 0xddc38486d10db6 0x4a40d0824f0736 0x143d480330f2e) (w 0x53607787910076 0xb3416082d50421 0x5460df83bf058e 0xdbc1b483890421)))) (q (q (q (w 0x684077815106e2 0x1d22077c14d0076 0x6840e883270322 0x1424068414d8076) (w 0x31c40ab811702fa 0x4a40d080c30f4e 0x143d480330f2e 0x1e42061c0ef0076)) (q (w 0x1d72061c0c3029a 0x4140ea40d18456 0xcc13340ef8a0e 0x68419380ef0f52) (w 0xee01d80050186 0x3fa061cc1b02d5 0x70c14f40ef879a 0x5441de89030946))) (q (q (w 0xec0d08033059e 0x10041ee40ff837e 0x4163d582b716d2 0x14e4103867b08bd) (w 0xc6c2f485ed003e 0x1adc043845b020a 0x4a4092811f0c76 0x1c5c37687970f56)) (q (w 0x7e3ab804b06f2 0x28ca043c03b010d 0x14d42a284af0a36 0x23431b811b076e) (w 0x116c55081650e3e 0x7c1a88013010e 0x1b7c3d587570096 0xcc1bc8717049e))))) (q (q (q (q (w 0x7e14587ad0076 0x63443a890f0f5d 0x1d24264843b158e 0x7e420a826b0106) (w 0x1bbc12786df0f4e 0x19ac0d587ad06fa 0xeac08a875d0736 0x1d5c0198797003e)) (q (w 0x3bc15b404b8076 0x5ac32080b48107 0x2cf412a804505f2 0x85c15182a5155e) (w 0x1eac02580830426 0x47c092810f0f5a 0x1e5c4af87a90756 0x19ac00f81ab00f2))) (q (q (w 0x7e01d80330736 0x49408f89bb07b9 0xbac46340458252 0xd44192808505de) (w 0x211a025c3790c8e 0x4543d4875d06e2 0x1ebc11e804b0252 0xadc07b857d0b02)) (q (w 0x8641bc86ed03ae 0xec3d580330f2e 0x7e3d6801f0f22 0xbac11e83db118d) (w 0xc9415b858105de 0x1e5c3d5821903ae 0x12e1bc86ed0c8e 0x1ebc18c83391289)))) (q (q (q (w 0x1d240258791031a 0x74421183270252 0x1eb400f80050f52 0xcc3cb87ab0342) (w 0x5fc24e401f8076 0x1e5c22d83af008a 0x155405940458066 0x1e9c63881b308ce)) (q (w 0xe6c36181a1008a 0x10042be828b003e 0x1eac3cb8219056e 0xcc1bc86ed03ae) (w 0xb45dc40458076 0x152c02786428107 0x16bc1e8816b0b4e 0x15f42f085dd08f2))) (q (q (w 0x84c15b8b690802 0xb3c06d876f0106 0x47c3ae80450f22 0x1e5c3d58125022a) (w 0xdf437783790dda 0xec3ab801f0066 0x15f41d78748808b 0xcc0eb8c7100f6)) (q (w 0x2da2027c03b0342 0xa8410982550186 0x13c3c882cf0546 0x1eac022835100f2) (w 0x7c01d83790dda 0xc8c19c89ce808b 0x1d243c882df0432 0x74421180ff0252)))))))) (q (q (q (q (q (q (q (w 0x1140df80050f52 0x6841bc8647003e 0xcc3cb803b0f56 0x1eac0ba87a6803f) (w 0x18ec32a403b83b2 0x4600880458116 0x13e04e82cd012d 0x2cbc251830b02c5)) (q (w 0x1e4407d809d009e 0x1ee00f8780809f 0x21644978a9709bd 0x8643d581030012) (w 0x1a4414b83390646 0x43c04d804f06ee 0x1ec0c08a2301d6 0x207407180d8809f))) (q (q (w 0x20340b18ae1049a 0x9c001802900be 0x2ac33081bb05ee 0x1eb2041c033109a) (w 0x1eac3d780f70436 0x1e4401981d70afa 0x2c24087804a810f 0x1e400985450376)) (q (w 0x1eb423783b70886 0x1004043815f160e 0x75c3d588d70ad2 0x93c22d80330eae) (w 0x1bb4326839b10a2 0xddc3c8874906f2 0x2c9c1168af8810f 0x67c23c838d0f52)))) (q (q (q (w 0x159c22d83c1049a 0x13d41b889ae8117 0x364010896902be 0x20c043808b0a0e) (w 0x9a010c07b009e 0x9e42680bd00be 0x1d243d6848d0569 0x860108112809f)) (q (w 0x14ba02fca8103f1 0xc441dd4083825e 0x163c142821106d2 0x1e4425408788e2) (w 0x1e9c0ab805f0166 0x7c3c0839b0d86 0x2412045c02104fa 0xf3a046c5fd0202))) (q (q (w 0x1c7404685ef02da 0x10ec06f83fb0786 0x55c13585070992 0x1b0c3d6875703f2) (w 0xde438b839b10a2 0x1e9c046c37d0dde 0xa3a04bc0210116 0x138c4e8842d0026)) (q (w 0x1f441ad826b0a1a 0x1eb40fc815707aa 0xe6c42886c30f56 0x25c3d487a7013b) (w 0x21644f640978042 0x1b0c4f382b10166 0xe8205ac7a70736 0x55c28380b50262))))) (q (q (q (q (w 0x7c3c087ad03f2 0x84045824f0e12 0xb3c049401f812e 0xefa049c7910117) (w 0x25e01982cf1262 0xe344e3891f006d 0xf441588a810a86 0x2c42f140378782)) (q (w 0x15f401b847908ba 0x25c3c881d711ae 0xccc2d382550b5e 0xde437680330852) (w 0x1e9c03d837d0dde 0xeb201bc7570f56 0x1eac01b87a903aa 0x22a01bc15f0f4e))) (q (q (w 0x2074108408b805a 0x11e43ae8891012f 0x1ea40ea84d30456 0x2c601680870f5e) (w 0x240c08482df03f9 0x164c5728211079a 0xb4058821b0106 0x1ec3d3808b0066)) (q (w 0x7e00f8021006e 0x25a010c81d05d9 0x93201bc02d0152 0x7c3cb40839502) (w 0x263c02c401f8066 0x2a5c1db87488117 0xe6c42880978f5a 0x7c03d81ed03e6)))) (q (q (q (w 0x2a40af80828153 0x7c03d81ed03e2 0x1e9c54084b8803f 0x75a054c75d0e92) (w 0x1eb43d587af0afe 0x2c61bc86ed0066 0x1ea428a80d10f5d 0x30e1128790816b)) (q (w 0x2ba052c0a50f21 0xa8c3c840af8516 0x366145825e81a3 0x1e4206dc28b05c1) (w 0x89c3c840df854a 0x26604c879081c7 0x1e42075c2990f21 0xb0c3c840ab8156))) (q (q (w 0x3fe12e879081df 0x1e42080c6af0f21 0xa2c58141058fba 0x4561458b128227) (w 0x1e4208dcb410f21 0x4643c8411f92ca 0x4965be87908233 0x1e42097c8810f21)) (q (w 0x2ad43c8413197ae 0x54642f8790829b 0x1e420aac8950f21 0x189c3c84163977a) (w 0x5ce571879082db 0x1e420bec8450f21 0x8543c8417f980e 0x646145895a831b)))))) (q (q (q (q (q (w 0xcba0cdc28b0cf9 0xa2c14e419d8516 0x69614585728347 0x1e420d4c28b04a1) (w 0xa2c4a041ab90ce 0x6ce3298790835b 0x1e420e1c3f90f21 0xa2c0a141c7968a)) (q (w 0x74642687908287 0x1e420e9c34d0f21 0xa2c31741d99566 0x786331879083b7) (w 0x133a0f6cb2f0f21 0x2f43c841f18516 0x7ce1f38790817b 0x1e42096c12d0f21))) (q (q (w 0xa2c32e41f78ef2 0x326064879083f7 0x1e42063c0c70f21 0x98c3c841fd8762) (w 0x8265ab8790840f 0x73a105cae90f21 0x9dc3c841cf8516 0x85e1738790842b)) (q (w 0x1e420a3c1470f21 0xc0c3c8421b967e 0x7360e68790843f 0x1e420acc1590f21) (w 0x843c842258826 0x18603087908043 0x1e420ffc1ff0f21 0x9c3c8421d843a)))) (q (q (q (w 0x89e1fa8790804f 0x1e4205dc0bb0f21 0x143d441cb8396 0xed401480088457) (w 0x28e05d80a28053 0x72c10880210f09 0x4641084021837e 0x7b404c80fb070e)) (q (w 0x6fc05140bb8356 0x1eb442787a68147 0x2ec05183790dda 0xcc013822b05a6) (w 0x7c0df81ab0126 0x43c01d40a380f6 0x11fc05980790376 0x24c05180210f5a))) (q (q (w 0x8ac1cd86c30356 0x7c0df807b004e 0x24243d540218066 0x2c401b80b4804f) (w 0x7c0df80050042 0x60403c846e806f 0x864025810f0376 0x9c3d587ad0f4e)) (q (w 0xddc326803302be 0x8ac03d8021006e 0xa2010c01f037e 0x6fc45b81dd0266) (w 0xa60fb8008804f 0x185201bc11b076a 0x1e9a01dc595146a 0x2a5c214885911b2))))) (q (q (q (q (w 0x6dc0b8844b113a 0x8ac0df8117021e 0xdf436b81d50127 0x28e00f807b000a) (w 0x24c058c37109e9 0x1b5c03d8005126a 0x24e00f80a306fa 0x6041b881030bfd)) (q (w 0x9c14b809b1446 0x1ec00281bf0066 0x9e010801f0146 0x2a5c14b80b106e9) (w 0x143d687a703ba 0x6fc010807b010e 0x9c049801f0146 0x460248010803f))) (q (q (w 0x7e019801f0f2d 0x863d583190f59 0x1d22013c1e90399 0x2a04477803383a6) (w 0xea411587a903ea 0x1eb43d58021049e 0xc542d687a50f5e 0x3340ea4021803e)) (q (w 0x1ee43b81b48093 0x7c043c0170f01 0x4740f0875c8127 0x1d241098323021e) (w 0x114c15382bf01a2 0xf2a051c3770d22 0x2c64c789fd1452 0x28c15f80990e91)))) (q (q (q (w 0x216410a40a388a6 0x1a40f3811b0e92 0x6fc00f87a50b22 0x2d60f7812c8167) (w 0x2ee3d58c370f4d 0x17c13e84850065 0x7c3d287af04a6 0x2162019c1570f5a)) (q (w 0x7a445c805f8236 0x40e24c868681f7 0x310208cc6890645 0xec30c411b8a56) (w 0xabc2e6403b8a56 0x4ce25883ce825b 0x21e00f80870f49 0x1e9c0ab82af0121))) (q (q (w 0x21a0afc7a50f5a 0x78a0b8c01f03c6 0x57a059c01f0166 0x2c3c0415f803e) (w 0xcfc0064181803e 0x1e9428385290eba 0x624229400d803e 0xc5c17584ad00ce)) (q (w 0x17bc1e385e9079e 0x344e188f7079a 0xe6c058898f0792 0x1d5c3d583790e2e) (w 0x363d6801f0f4a 0x4c550871f0be9 0x257c1758b370996 0x1ac42588133147e))))))) (q (q (q (q (q (q (w 0xddc409800d0f52 0xde438b839b0da2 0x1e043ab87ab0bfa 0x3605981710302) (w 0x1e9c04e808d0f51 0x114c25d816880cf 0x15ac2e385c50812 0x233c0b583cd0b66)) (q (w 0x19c05580bd04aa 0x1eac1bc86ed062a 0xbc00680210eae 0x1e94127869d0f5a) (w 0x9ea006c0b3003e 0x4c463866f05de 0xcec16c84a704d2 0x8642bf8581038a))) (q (q (w 0x75c3d287ad029e 0xc5400f87ab0eae 0xddc326824f0d3a 0x341bc87170dda) (w 0x8600f87a48027 0x231c2f682fd079d 0x4ac09184a709d6 0x12c10c88d70b02)) (q (w 0x1eac3ab81d70f5a 0x1bb41bb864d062a 0x8400683790e2e 0xca006c0130456) (w 0x1e0405187a90506 0xc5400f80570b5a 0x4e3d68021001a 0x8cc02c86f50eb9)))) (q (q (q (w 0x204c0068781010e 0x275c084403386ee 0x3240fc87a702ae 0x844e48033018e) (w 0x832019c013001a 0x1e04043812908b6 0x12e3d4800d0ace 0x25c29d84210209)) (q (w 0x242013c027152e 0x1e9c0ab87291496 0xec21b802703f2 0xcec19f875d0962) (w 0x1ea402580a30672 0x8400685670066 0xe6c36d824f0dbe 0x4e00985fd0f5a))) (q (q (w 0x6fc104807b0925 0x2cc00940278132 0xdcc4b386448027 0x67c28387291882) (w 0x57c22d81db0f52 0xec21b83c90ace 0x1eb440b85ad0672 0x7c3d2824f0d3a)) (q (w 0x23bc4c3833b0eba 0x1e943d6802f102e 0x1a740068315003e 0x42017c013049e) (w 0x16cc14885ab1276 0x4ac0918383118e 0x18140b785890be6 0x16b40ea8c61074a))))) (q (q (q (q (w 0xde418a801f0f5e 0x93c39187090d3a 0xdf437783770c9a 0xf40324011855e) (w 0x17410880d9011e 0x15440378c5918a2 0x78c2c8809500d2 0x2162019c1bf003e)) (q (w 0xf943d3403d96be 0x150c4df84b10746 0x14ac1b9821118a2 0x4401e80330236) (w 0x6840ef81e70e92 0x7c0f1859100d2 0x1eb41158005037e 0x4c010802f001a))) (q (q (w 0x1acc24383d0801b 0x1dbc15c86450a96 0x74c07d82eb0e92 0x2a0428b851b106a) (w 0x4ec09b821303aa 0x1a7434882a704de 0x93c1bb82e30906 0x1ebc0068021005a)) (q (w 0x2c3c083150b5a 0x4da008c0b3003e 0x123c0c087490092 0x3400882e3054e) (w 0x5aa009c0210682 0x642a588c702ee 0x37417586450b06 0x1d5c3b781d7056e)))) (q (q (q (w 0x1eac10c8323106a 0xd0400685c3062a 0xde437683770d22 0xaac154837d0dde) (w 0x65c3b7401985c6 0x145c28d805b0f4e 0x120c0098019026e 0x7c3ca88510682)) (q (w 0xaac15482a7001a 0x1ebc010801105c6 0x1d241e681028023 0x1d5c0f388d70176) (w 0x4e115800d0f56 0x1d240b7803d066d 0x164403481d503ce 0x140df81810042))) (q (q (w 0x4400f83790456 0x16e41b040118f5e 0x84450985f90c4a 0xd5423c85430472) (w 0x116c0e085070782 0x34008802d003e 0x7c3d28781002e 0xbe17583828033)) (q (w 0x84c118831d046a 0xa9c137813b031a 0xb418a848308a6 0x1a44006801f0f4a) (w 0x7a401b403386ee 0x1d7419f8032806f 0x7c3d28019006e 0x4a40564019831e)))))) (q (q (q (q (q (w 0x299428387a90392 0x1e0400b845b0382 0x7c3d28011001a 0xb6c27887a8802f) (w 0xa9c3688211079a 0x2d6c1cd81c70aea 0x163c00b80370eba 0x1e94008802d0032)) (q (w 0x93200bc00d003e 0x116c0e080198a0e 0x3400f87a50126 0x1632019c011002e) (w 0x2da411a840113b2 0x6341098231056e 0xe041bf82a70276 0xb42e1848308a6))) (q (q (w 0x1eac00f87a50bfa 0x3400883790dda 0xacc3a44037862a 0x1d741c080b50812) (w 0xcc01b833f0452 0xde437687170eae 0x442fe85c30f56 0x1dbc006801f0f4a)) (q (w 0x141c1784033802e 0x5c019824d038e 0x5e008800d005a 0xc7413782ab005d) (w 0xddc348848308a6 0x95c1548398805f 0xbc1bf81408067 0x1d5c114848308a6)))) (q (q (q (w 0x8642fe800d0b86 0xcc1bc87170dda 0x1eac00883770c9a 0x14c2017c01f0f4a) (w 0x25a4121803b13fa 0x7c40cd81fb0b72 0xbc019c58f0aee 0x440068315002e)) (q (w 0x47408c84f0802f 0x16e44fe87a90eba 0xce41b587b313ea 0x17e44b88c19081a) (w 0x76410983cd0422 0xc542bb80330aea 0x34008858f005a 0x2cc00981e2801b))) (q (q (w 0xde4376801f0f4a 0x16f2006c00d002e 0x30c086401182ce 0x4bc05581830012) (w 0x1dfc090878c8027 0x5e00f800b001a 0x6c1e680bf0299 0x3dc2bf856b0e8e)) (q (w 0x1e8c3cf85b503ea 0x3400f87990f42 0x1bbc1bc86ed049e 0x1aa00dc01706fa) (w 0x4a00dc01b01ae 0x21ac0cf4013840e 0x3412482830f52 0x6e00d856708b6))))) (q (q (q (q (w 0x2dfa016c00d0f2d 0xf3415b8213028e 0x26fc039402f82ba 0xe424b82010722) (w 0x2e41e4802f00f2 0x84400f898f0162 0x6c016810700c2 0xd940b18b7e805f)) (q (w 0x10742f3875d0bde 0x1d5c01787a90962 0xddc409802d020e 0x1e0400d83790e2e) (w 0x20440388150805f 0xf24021820301de 0x2e44c781bb0026 0x7400f81490162))) (q (q (w 0x18405581070422 0xca45c681168027 0x37c0b9810f026a 0x18e41908063025e) (w 0x7400987a902da 0x6c016802f0156 0x7c09c87808027 0x32245bf81ff0072)) (q (w 0x2334071801b006a 0x85a00dc013005a 0x3fc0e8856f0196 0x55410580d1021a) (w 0x6c055802d01c6 0x2192009c0b30026 0x26fc40a401b9712 0x11e412683611426)))) (q (q (q (w 0x29f428380610782 0x5c22d801f0382 0x23c200bc013005a 0x6c031823702e6) (w 0x6e00980d70c72 0x844218807d0011 0x1484248801108e6 0x35c009801b00ea)) (q (w 0xb406b80d28037 0x18400d8278805f 0x116c00b80ab005e 0x145200bc02d0026) (w 0x7f408f83a7050e 0x2be446680130386 0x7c005878d01c6 0x5c01682bd08d6))) (q (q (w 0x43410e80090672 0x5c01680e301ae 0x4942ec81008037 0x434055801a805f) (w 0x5f457c89db005e 0xb400b80e30026 0x5c0718013164a 0x8c01f4013805a)) (q (w 0x2cc00940178f1a 0x91407881128027 0x5a00dc1491066 0xb2011c01f0016) (w 0x2d7c027402f80d6 0x8bc00f814f030e 0xbc010802d0026 0x81401740338302))))))))) (q (q (q (q (q (q (q (w 0xb401981bf002e 0xb2005c01f0016 0x1d5c46d401781a6 0x10841cd8851013e) (w 0x1ea4269847912a2 0x60405387af0296 0x5c016837d0dde 0x8c3cb400b8016)) (q (w 0x1dea00bc00d0016 0x77c0ca80090766 0x6e2011c59b007e 0x81401180a10642) (w 0x6fc0028797002e 0x16006801f0016 0xa0c005c19f0f51 0x1402d856708b6))) (q (q (w 0x176419c83a6802f 0x136407485d501ea 0xfb40a48a210a0a 0x6042b3845b0016) (w 0x16c0168021002e 0xc12002c7af000a 0x7c2c8806910b2 0x2a32005c00d0f2e)) (q (w 0x6fc0da81e5026a 0x2eec2628008802f 0x1e5c0df8205002e 0x7c0c08005002f) (w 0x1c7c2634005801a 0x214040872f0002 0x12d406e85ec8003 0x1c5417f800102ca)))) (q (q (q (w 0x53c180885701f2 0x7c3d687810eae 0x4c00285fd001a 0x69c10640018042) (w 0x20404587a90496 0x116c3d680f900f2 0x8400280130ace 0x78a000c7810002)) (q (w 0x60008023803e 0x183c3048c970c49 0x64c2dc81ad0bb6 0xf042a1847906c2) (w 0x4c016801d06aa 0x400f81c10a0e 0x1892017c45b000a 0x16ec1408c39184a))) (q (q (w 0x1ecc4b680338422 0x116c0e08a0514fa 0x1400f802f0b1e 0x60118001005a) (w 0x17a448380e10089 0x141c12c80150bce 0x129c16c85710bde 0x84c12389791416)) (q (w 0x116c0838b7f033a 0xe6c42880010342 0x1c5c37683770c9a 0x1d5c009800506f2) (w 0x1eb43d5814f0672 0x3400f87970f4a 0x277c5f140158026 0x314088833900f2))))) (q (q (q (q (w 0x1d7c17a813c805f 0x67c28385111912 0x7c43e808b0f52 0x54016856708b6) (w 0x24b201ac0050002 0x168c02640378292 0x17bc1a9812d0bce 0x186430a86950afa)) (q (w 0x67c28385110e52 0x24fc01b87a90962 0x215c221833905fe 0x116c00682af018a) (w 0x159c00085fd0026 0xddc326824f0e12 0x1eb400283790e2e 0x5601a8015005a))) (q (q (w 0xabc09f802f06ed 0x1eb401680130042 0x44200ac001002a 0x1b1c06d402f855a) (w 0x3c40c982031136 0x1b404d81a501ce 0x6c08982450346 0x7c0a480b90a42)) (q (w 0x116c13c801d0026 0x2c8a00dc001000a 0x136c0d68b9306ca 0xf0423c88dd06c2) (w 0x141c00e80130036 0x422d827914fa 0x4e00a8005005a 0x25b450287b30065)))) (q (q (q (w 0x9e453e80130b1e 0x14016801508b6 0x3400f8001002e 0x892002c0870003) (w 0x29408640138492 0x1ac001c0030186 0xb4009800103e6 0xf3415b4013800a)) (q (w 0x5241e085070a06 0x3cc419809916da 0x2bb4350821307ee 0x140a482270002) (w 0x2243be4015805a 0x54071817f02fa 0x4c01680050292 0xd9409a8260802b))) (q (q (w 0x6e00087a6802f 0x41c00b8477008d 0x11fc00087a903e6 0x5400d84410a0e) (w 0x4e0168013000a 0x5244f880e307ed 0x1eb200ac001044e 0x7bc3af40138026)) (q (w 0x1e461a851f0376 0x1ec406787b90882 0x5240008013003e 0x1eba00bc02d000a) (w 0x4c00b800104e2 0x44c01589f0802f 0x760a480010286 0x221400d847f0061)))))) (q (q (q (q (q (w 0xcc419c88170d3a 0xf3406084dd05ea 0xae0a489f100ee 0xce427f85070441) (w 0xc60a489df01e6 0x1b14374839513f1 0xc441980790222 0x524015801b08fe)) (q (w 0x4c00b8021055e 0x2db200bc005005a 0x4c0ad835d16be 0x5c3d480050002) (w 0xae016806b0042 0x5c01581d50881 0xabc0c580908057 0xac2b3801b08fe))) (q (q (w 0xd4a015c0210026 0x24439485810d2a 0x11fc22084a502f2 0x31442b82ff0886) (w 0x21443d382af049e 0x8401585fd0f2a 0x3400f80170f52 0x4e3d680010026)) (q (w 0x1aea00bc1450435 0x61403c80270726 0x2db45dd83051516 0x6d4249819501ca) (w 0x6fc000801f08aa 0x3400987970456 0x9c2f5806a804f 0x6040068797037e)))) (q (q (q (w 0xecc49e40278026 0x6fc2f5800a8057 0x3400987970302 0x61414d80088017) (w 0x6d42498bbb060a 0x4c3cb81bf003e 0x2c0138181001a 0x78c009400b8f5a)) (q (w 0x2f345fb4027803e 0xc61b28bd31516 0x17ac018815303c9 0x3f408a4033837e) (w 0xd9409a8a8b0262 0x124c5dd8305030a 0x6fc00f8033036a 0x9c019c00d0f2e))) (q (q (w 0x1e5a005c0130016 0x2c2c7800d02fa 0x1601180048027 0xf8c3ad851f026d) (w 0x2c006801f0f46 0x2c02a82e48047 0x26405a80d50046 0x8e0058005004a)) (q (w 0x9e0f4805f0609 0x11f40ea822701a5 0x9e01680270002 0x8c01380010151) (w 0xd1c0074023800a 0xae4270829307de 0x1fc1568481091e 0x196400087a70e92))))) (q (q (q (q (w 0x93c34e801f0f2a 0x1eaa007c3770c9a 0x9e00087a7075a 0x9a01ac3ad1875) (w 0x743d487af0a1e 0x8e0028023005a 0x87c5b9816106f5 0x540bf82d709fe)) (q (w 0x24e42bd81f30292 0x400f802d01c6 0x9e0058023000a 0x13fc0db80f30361) (w 0x9340a481ef0a0e 0xa6c015820f0106 0xae011802d000a 0x240c283050151))) (q (q (w 0xa6c0138001039e 0xac0028023005a 0x1ebc28f800e8047 0x9c000802308fa) (w 0xa2007c0210056 0x343cb80171776 0x2cc0074017800a 0x27cc0c280ae8043)) (q (w 0x4d41828a8b0f6a 0x8ac0df8493171e 0x1d2c00087b1039e 0x7c006879702a6) (w 0x1400f87950d86 0x2a2a011c00f0042 0x73c0df8135022a 0x9e00687970002)))) (q (q (q (w 0x9c006883d0f2d 0x154c09a8305030a 0x840028001039e 0x8c006800f0f2e) (w 0x7c034800e801b 0x7a4018400d801a 0x1d7c0bd874a801f 0x86000801f0f62)) (q (w 0x1d8439f84c30ec9 0x140c30788388047 0x4441f883b0942 0x1a841088b2101d6) (w 0x1f40c180f5096e 0x52400a820715da 0xc03080130002 0x7ac006800b005a))) (q (q (w 0x28ca008c005002e 0x1514355871f0aca 0x1ef40ac848b0962 0x5e41aa8035087e) (w 0x6f403c80230a22 0x458e80090306 0x3c00b81eb0bfa 0x1b7c3d4802d0006)) (q (w 0x1c5c1ce86c1049e 0x14019801306f2 0x1d9200bc011001a 0x45a013c76102ea) (w 0x81c08780270a22 0x1ea41cd86d1002e 0xb4001800f0022 0x3400280130002))))))) (q (q (q (q (w 0x2dc622810a8023 0x14410882811872 0xfa411181bd1032 0x44c4f881850b1e) (w 0x2c06681490012 0x29da00bc001039e 0x41cd86d10ec6 0x24ac23d40278f52)) (q (w 0x12040bc80228053 0x1f6c013802900fe 0x1b0412786df0012 0x43c3d48001073a) (w 0x5c00081cf0226 0x243ed81268047 0x7c00780170046 0x73c006800b0066))) (q (q (w 0x440028001005a 0x1d4449583ac8013 0x3c03f802e801f 0x1ea436f80210036) (w 0x7a400e824f06ee 0x5140cc81150376 0xb40e780090536 0x1400080330022)) (q (w 0x141c0204009801a 0xcd405a800108fa 0x2c019813510a6 0x34004802d06ca) (w 0x3cc0d9400f800a 0x7c0a4801515da 0x177a001c0030002 0x11e401280d501da)))) (q (q (q (w 0x1d74288817908fa 0x93c36f800b0002 0xb401980030f52 0x3c00680050012) (w 0x672001c00d0026 0x133430a81910612 0x13d4126400f8016 0x64007401186ca)) (q (w 0xc004801d0022 0xcc002802d001a 0x2ba007c00d000a 0x80c0d481bb000e) (w 0x6bc0a48001003e 0x2c14d80010172 0x24001800f005a 0x14a001c005001a))) (q (w 0xc0058001003e 0xd001e 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h29 h55 h59 h95 h97 h112 h125 h126
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u61 := (R u125 Z3124 125)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u121 := (R u127 (R u126 (R u125 Z3151 125) 126) 127)
  have u117 := (R u127 (R u126 (R u125 Z3152 125) 126) 127)
  have u109 := (R u127 (R u126 (R u125 Z3153 125) 126) 127)
  have u93 := (R u127 (R u126 (R u125 Z3154 125) 126) 127)
  have u17 := (R (R Z3985 u29 29) u93 93)
  have u81 := (R (R Z3986 u29 29) u93 93)
  have u33 := (R (R Z4051 u29 29) u93 93)
  have u45 := (R (R (R Z4055 u29 29) u93 93) u109 109)
  have u48 := (R (R (R Z4056 u29 29) u93 93) u112 112)
  have u50 := (R (R Z4057 u29 29) u93 93)
  have u114 := (R (R Z4058 u29 29) u93 93)
  have u53 := (R (R (R Z4060 u29 29) u93 93) u117 117)
  have u57 := (R (R (R Z4062 u29 29) u93 93) u121 121)
  have u47 := (R u63 (R u48 (R u45 Z2385 45) 48) 63)
  have u113 := (R (R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117) u121 121)
  have good : Claims4 f s2394391 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R Z828 u112 112),(R u34 Z1802 34),(R Z3092 u59 59)⟩,⟨Z314,(R u82 Z1115 82),(R u48 Z2020 48),Z3543⟩,⟨Z491,(R u18 Z1305 18),(R Z2220 u123 123),Z3813⟩,⟨(R Z639 u29 29),Z1514,Z2654,(R (R Z3965 u29 29) u93 93)⟩⟩,⟨⟨(R u65 Z125 65),Z951,Z1852,(R u126 (R u125 Z3211 125) 126)⟩,⟨Z341,(R (R Z1179 u95 95) u119 119),(R Z2059 u112 112),Z3617⟩,⟨Z525,(R Z1365 u59 59),Z2252,Z3854⟩,⟨Z724,Z1606,(R Z2699 u114 114),Z4046⟩⟩,⟨⟨(R Z190 u66 66),(R u82 Z997 82),(R u34 Z1917 34),Z3325⟩,⟨Z388,Z1210,Z2117,Z3684⟩,⟨Z551,Z1401,(R (R (R u45 Z2302 45) u47 47) u61 61),Z3896⟩,⟨Z778,(R Z1658 u128 128),(R (R Z2802 u114 114) u117 117),Z4112⟩⟩,⟨⟨(R u65 Z238 65),(R (R (R Z1074 u81 81) u93 93) u117 117),(R (R Z1979 u47 47) u55 55),Z3439⟩,⟨(R u1 Z426 1),Z1229,(R u98 Z2163 98),Z3760⟩,⟨Z610,Z1428,(R u48 (R Z2459 u47 47) 48),Z3928⟩,⟨Z794,(R Z1770 u33 33),(R (R Z2910 u119 119) u128 128),Z794⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u34 Z1814 34),Z3111⟩,⟨Z320,Z1126,(R u48 Z2028 48),Z3572⟩,⟨(R Z507 u66 66),(R u82 Z1323 82),(R u48 Z2224 48),Z3826⟩,⟨(R (R Z668 u93 93) u109 109),Z1540,Z2665,Z3975⟩⟩,⟨⟨(R u65 Z129 65),Z962,(R u53 (R u45 Z1866 45) 53),(R u63 (R (R (R (R Z3247 u47 47) u55 55) u59 59) u61 61) 63)⟩,⟨Z345,Z1184,Z2064,Z3632⟩,⟨Z531,Z1375,Z2259,Z3863⟩,⟨(R Z747 u47 47),Z1630,(R (R (R u53 Z2722 53) u55 55) u61 61),(R (R Z4054 u29 29) u93 93)⟩⟩,⟨⟨(R u1 Z207 1),(R u82 Z1007 82),(R u98 Z1937 98),Z3335⟩,⟨Z397,Z1214,(R u34 Z2128 34),Z3716⟩,⟨Z557,Z1410,(R u48 (R u45 Z2333 45) 48),(R (R Z3902 u29 29) u93 93)⟩,⟨Z782,(R u98 Z1739 98),Z2878,Z4154⟩⟩,⟨⟨Z276,(R u18 Z1081 18),Z1985,Z3464⟩,⟨(R u65 Z441 65),Z1235,Z2179,Z3764⟩,⟨Z614,Z1433,Z2604,Z3938⟩,⟨Z804,Z1780,(R (R (R u57 Z2934 57) u59 59) u61 61),Z804⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1829 98),(R (R Z3118 u123 123) u128 128)⟩,⟨Z329,(R Z1153 u55 55),Z2040,Z3579⟩,⟨Z513,(R u82 Z1332 82),(R u48 Z2230 48),Z3832⟩,⟨Z678,(R u126 Z1546 126),Z2679,(R (R Z4018 u29 29) u93 93)⟩⟩,⟨⟨Z158,(R Z967 u81 81),Z1882,(R u63 (R u48 Z3272 48) 63)⟩,⟨Z352,Z1192,(R u57 (R u45 Z2076 45) 57),Z3639⟩,⟨Z542,(R (R Z1390 u95 95) u123 123),(R Z2271 u112 112),Z3880⟩,⟨Z752,Z1644,(R u53 Z2756 53),Z4067⟩⟩,⟨⟨(R u65 Z221 65),(R u82 Z1011 82),(R u98 Z1944 98),Z3353⟩,⟨Z402,Z1218,(R u98 Z2145 98),Z3722⟩,⟨Z562,Z1414,(R u126 Z2375 126),Z3912⟩,⟨(R u48 Z786 48),Z1752,(R Z2884 u55 55),(R u48 Z786 48)⟩⟩,⟨⟨Z289,(R u18 Z1089 18),(R Z2006 u111 111),Z3489⟩,⟨(R u65 Z449 65),(R (R Z1256 u17 17) u29 29),(R (R Z2195 u47 47) u59 59),Z3791⟩,⟨Z618,Z1439,(R (R Z2620 u55 55) u59 59),Z3946⟩,⟨Z809,Z1791,(R u57 Z2968 57),Z809⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z935,(R u98 Z1839 98),(R (R Z3122 u123 123) u128 128)⟩,⟨Z334,Z1161,Z2047,Z3606⟩,⟨Z520,Z1346,(R u48 Z2236 48),Z3839⟩,⟨Z720,(R u63 Z1571 63),Z2690,Z4035⟩⟩,⟨⟨Z172,(R u18 Z981 18),(R u34 Z1906 34),Z3318⟩,⟨Z384,Z1199,(R (R (R Z2111 u97 97) u109 109) u121 121),Z3651⟩,⟨Z546,Z1394,(R u45 Z2294 45),Z3884⟩,⟨(R (R Z774 u95 95) u111 111),(R (R Z1654 u95 95) u128 128),(R u126 Z2793 126),Z4077⟩⟩,⟨⟨(R u65 Z231 65),(R u53 Z1039 53),Z1955,Z3397⟩,⟨(R u1 Z411 1),Z1225,(R u98 Z2154 98),Z3738⟩,⟨Z590,Z1424,(R u48 Z2453 48),Z3919⟩,⟨(R u48 Z790 48),Z1765,Z2904,(R u48 Z790 48)⟩⟩,⟨⟨Z300,(R u82 Z1108 82),Z2011,Z3517⟩,⟨Z460,Z1288,Z2205,Z3805⟩,⟨(R u45 Z625 45),Z1444,(R (R Z2645 u119 119) u123 123),Z3957⟩,⟨Z817,(R Z1796 u97 97),(R u126 Z3004 126),Z817⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z829 u112 112),(R u34 Z1810 34),(R Z3093 u59 59)⟩,⟨Z315,(R u82 Z1119 82),Z2021,Z3559⟩,⟨Z497,(R u82 Z1316 82),(R (R Z2221 u111 111) u123 123),Z3816⟩,⟨Z645,(R (R Z1525 u29 29) u62 62),Z2655,Z3966⟩⟩,⟨⟨(R u65 Z126 65),Z952,(R u45 Z1854 45),(R u126 (R u125 Z3212 125) 126)⟩,⟨Z342,(R (R Z1180 u95 95) u119 119),(R Z2061 u112 112),Z3618⟩,⟨Z528,(R Z1366 u59 59),Z2253,Z3858⟩,⟨Z726,Z1620,(R u53 Z2707 53),Z4048⟩⟩,⟨⟨(R Z191 u66 66),(R u82 Z998 82),(R u34 Z1922 34),Z3327⟩,⟨Z390,Z1211,(R u34 Z2119 34),Z3686⟩,⟨Z554,Z1404,Z2329,Z3897⟩,⟨Z779,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2859,Z4118⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R Z1075 u81 81) u93 93) u117 117),(R (R Z1982 u47 47) u55 55),Z3446⟩,⟨(R u65 Z434 65),Z1230,Z2166,Z3761⟩,⟨Z611,Z1429,(R u48 (R Z2460 u47 47) 48),Z3929⟩,⟨(R u48 Z795 48),Z1777,(R Z2911 u128 128),(R u48 Z795 48)⟩⟩⟩,⟨⟨⟨Z88,(R u82 Z906 82),(R u98 Z1826 98),Z3112⟩,⟨Z322,Z1129,(R u48 Z2029 48),Z3575⟩,⟨(R Z509 u66 66),(R u82 Z1325 82),Z2226,Z3829⟩,⟨(R (R Z669 u93 93) u109 109),(R u126 Z1541 126),(R Z2671 u50 50),Z3977⟩⟩,⟨⟨(R u65 Z130 65),Z963,(R u45 Z1867 45),(R u63 Z3269 63)⟩,⟨Z346,Z1187,(R u45 Z2065 45),Z3633⟩,⟨Z532,Z1381,Z2265,Z3866⟩,⟨(R Z748 u47 47),Z1631,(R (R (R u53 Z2724 53) u55 55) u61 61),(R (R Z4059 u29 29) u93 93)⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z1008 82),(R u98 Z1938 98),Z3337⟩,⟨Z399,Z1215,(R u34 Z2131 34),Z3718⟩,⟨Z558,Z1411,(R u48 Z2342 48),Z3903⟩,⟨Z783,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2880 u55 55),Z4156⟩⟩,⟨⟨Z281,(R u18 Z1082 18),Z1991,Z3465⟩,⟨(R u65 Z443 65),(R u57 Z1239 57),Z2185,Z3784⟩,⟨Z615,Z1436,(R (R Z2615 u55 55) u59 59),Z3940⟩,⟨Z805,Z1781,(R (R (R u57 Z2935 57) u59 59) u61 61),Z805⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z917,(R u98 Z1836 98),(R (R Z3119 u123 123) u128 128)⟩,⟨Z330,(R Z1154 u55 55),Z2041,Z3582⟩,⟨Z517,Z1337,Z2231,Z3833⟩,⟨Z704,(R u63 Z1560 63),Z2680,Z4019⟩⟩,⟨⟨Z159,(R Z969 u81 81),(R (R (R Z1899 u97 97) u109 109) u117 117),(R u63 Z3273 63)⟩,⟨Z353,Z1196,(R u45 Z2077 45),Z3641⟩,⟨Z543,(R Z1391 u123 123),(R Z2275 u112 112),Z3881⟩,⟨Z755,Z1646,(R u53 Z2757 53),Z4068⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1012 82),(R u98 Z1948 98),Z3357⟩,⟨Z403,Z1222,(R u98 Z2148 98),Z3724⟩,⟨Z564,Z1418,(R (R Z2377 u109 109) u112 112),Z3914⟩,⟨(R u48 Z787 48),Z1754,Z2897,(R u48 Z787 48)⟩⟩,⟨⟨Z293,(R u18 Z1094 18),(R (R Z2008 u111 111) u119 119),Z3493⟩,⟨(R u65 Z450 65),Z1264,(R (R Z2196 u47 47) u59 59),Z3800⟩,⟨Z619,Z1440,Z2630,Z3949⟩,⟨Z811,Z1792,(R u57 Z2969 57),Z811⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z936,(R u98 Z1840 98),(R u126 (R u125 Z3208 125) 126)⟩,⟨Z335,Z1167,Z2053,Z3613⟩,⟨Z521,Z1355,(R u48 Z2240 48),Z3840⟩,⟨Z721,(R u63 Z1572 63),Z2691,Z4038⟩⟩,⟨⟨Z175,(R u18 Z982 18),(R u34 Z1910 34),Z3319⟩,⟨Z385,Z1200,(R (R Z2112 u97 97) u109 109),Z3680⟩,⟨Z547,Z1395,(R (R (R u45 Z2297 45) u47 47) u61 61),Z3885⟩,⟨(R (R Z775 u95 95) u111 111),(R (R Z1655 u95 95) u128 128),(R u126 Z2794 126),Z4103⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1044 u17 17) u29 29),Z1958,Z3415⟩,⟨(R u1 Z417 1),Z1226,(R u98 Z2157 98),Z3739⟩,⟨Z597,Z1425,(R u48 (R Z2456 u47 47) 48),Z3923⟩,⟨Z791,Z1766,(R (R Z2906 u119 119) u128 128),Z791⟩⟩,⟨⟨Z308,(R u82 Z1109 82),(R u48 Z2013 48),Z3524⟩,⟨Z472,(R u18 Z1293 18),Z2211,Z3806⟩,⟨(R u45 Z627 45),Z1446,(R (R (R Z2646 u113 113) u119 119) u123 123),Z3959⟩,⟨Z820,Z1799,(R (R Z3015 u114 114) u121 121),Z820⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u18 Z891 18),(R u34 Z1812 34),(R Z3094 u59 59)⟩,⟨Z317,(R u82 Z1120 82),(R u48 Z2025 48),Z3560⟩,⟨Z498,(R u82 Z1319 82),(R (R Z2222 u111 111) u123 123),Z3817⟩,⟨Z646,Z1538,Z2656,Z3969⟩⟩,⟨⟨(R u65 Z127 65),Z960,(R u53 Z1855 53),(R (R u126 Z3229 126) u128 128)⟩,⟨Z343,(R (R Z1181 u95 95) u119 119),(R Z2062 u112 112),Z3619⟩,⟨Z529,(R Z1367 u59 59),Z2257,Z3860⟩,⟨Z729,Z1628,(R u53 Z2710 53),(R (R Z4050 u29 29) u93 93)⟩⟩,⟨⟨Z194,(R u82 Z999 82),(R u98 Z1932 98),Z3328⟩,⟨Z395,Z1212,(R u34 Z2122 34),Z3688⟩,⟨Z555,Z1406,(R u48 (R u45 Z2330 45) 48),Z3900⟩,⟨Z780,(R u98 Z1735 98),Z2871,Z4120⟩⟩,⟨⟨Z244,Z1076,(R (R Z1983 u47 47) u55 55),Z3460⟩,⟨(R u65 Z437 65),Z1231,Z2170,Z3762⟩,⟨Z612,Z1430,(R u57 (R u53 Z2499 53) 57),Z3934⟩,⟨(R u48 Z796 48),Z1778,(R u57 Z2922 57),(R u48 Z796 48)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u82 Z907 82),(R u98 Z1827 98),Z3113⟩,⟨Z323,(R Z1151 u55 55),(R u48 Z2031 48),Z3577⟩,⟨(R Z510 u66 66),(R u82 Z1328 82),(R u48 Z2228 48),Z3830⟩,⟨(R (R Z670 u93 93) u109 109),(R u126 Z1542 126),(R Z2673 u50 50),Z3979⟩⟩,⟨⟨Z139,(R Z964 u81 81),(R u53 Z1868 53),(R u63 (R u48 Z3270 48) 63)⟩,⟨Z347,Z1190,(R u57 (R u45 Z2070 45) 57),Z3635⟩,⟨Z539,(R Z1388 u95 95),Z2269,Z3868⟩,⟨(R Z749 u47 47),Z1632,(R (R (R u53 Z2726 53) u55 55) u61 61),(R (R Z4061 u29 29) u93 93)⟩⟩,⟨⟨(R u1 Z212 1),(R u82 Z1009 82),(R u98 Z1942 98),Z3339⟩,⟨Z400,Z1216,(R u34 Z2134 34),Z3719⟩,⟨Z559,Z1412,(R u48 Z2344 48),Z3906⟩,⟨(R u48 Z784 48),Z1746,(R Z2881 u55 55),Z4163⟩⟩,⟨⟨Z287,(R u18 Z1083 18),Z1997,Z3467⟩,⟨(R u65 Z446 65),(R u57 Z1245 57),(R (R Z2191 u47 47) u59 59),Z3787⟩,⟨Z616,Z1437,(R (R Z2616 u55 55) u59 59),Z3943⟩,⟨Z806,Z1789,(R (R (R u57 Z2938 57) u59 59) u61 61),Z806⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z924,(R u98 Z1837 98),(R (R Z3120 u123 123) u128 128)⟩,⟨Z331,(R Z1155 u55 55),Z2043,Z3587⟩,⟨Z518,Z1341,Z2233,Z3835⟩,⟨Z718,(R u63 Z1562 63),Z2681,Z4022⟩⟩,⟨⟨(R Z164 u2 2),Z970,(R (R (R Z1903 u97 97) u109 109) u117 117),(R u63 (R u48 Z3274 48) 63)⟩,⟨Z377,Z1197,(R u57 (R u45 Z2083 45) 57),Z3642⟩,⟨Z544,(R (R Z1392 u95 95) u123 123),(R u45 Z2283 45),Z3882⟩,⟨(R Z771 u95 95),Z1649,(R u53 Z2763 53),Z4073⟩⟩,⟨⟨(R u65 Z226 65),Z1023,(R u98 Z1949 98),Z3384⟩,⟨Z404,Z1223,(R u98 Z2151 98),Z3733⟩,⟨Z565,Z1421,(R u48 Z2446 48),Z3916⟩,⟨Z788,Z1763,Z2898,Z788⟩⟩,⟨⟨(R Z295 u66 66),(R u82 Z1103 82),(R (R Z2009 u111 111) u119 119),Z3495⟩,⟨(R u65 Z452 65),(R (R (R Z1286 u81 81) u93 93) u121 121),Z2198,Z3801⟩,⟨Z620,Z1441,(R (R (R Z2641 u113 113) u119 119) u123 123),Z3950⟩,⟨Z814,(R Z1794 u97 97),(R (R Z2991 u50 50) u62 62),Z814⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z948,(R u98 Z1841 98),(R u126 (R u125 Z3209 125) 126)⟩,⟨Z336,(R Z1176 u95 95),Z2056,Z3614⟩,⟨Z522,(R Z1363 u59 59),(R u48 Z2241 48),Z3847⟩,⟨Z722,(R u63 Z1573 63),(R Z2696 u114 114),Z4039⟩⟩,⟨⟨Z184,(R u18 Z983 18),(R u34 Z1911 34),Z3321⟩,⟨Z386,Z1201,(R (R (R Z2115 u97 97) u109 109) u121 121),Z3682⟩,⟨Z548,Z1399,(R (R (R u45 Z2299 45) u47 47) u61 61),Z3886⟩,⟨(R (R Z776 u95 95) u111 111),(R (R Z1656 u95 95) u128 128),Z2795,Z4108⟩⟩,⟨⟨(R u65 Z233 65),Z1052,Z1965,Z3432⟩,⟨(R u1 Z420 1),Z1227,(R u98 Z2158 98),Z3756⟩,⟨Z598,Z1426,(R u48 (R Z2457 u47 47) 48),(R (R Z3924 u29 29) u93 93)⟩,⟨(R u48 Z792 48),(R Z1768 u33 33),(R (R Z2907 u119 119) u128 128),(R u48 Z792 48)⟩⟩,⟨⟨Z309,(R u82 Z1113 82),(R u48 Z2016 48),Z3539⟩,⟨(R Z484 u2 2),(R u18 Z1297 18),(R (R Z2217 u111 111) u123 123),Z3808⟩,⟨(R u45 Z631 45),Z1500,Z2647,Z3963⟩,⟨(R Z825 u112 112),(R u34 Z1800 34),Z3071,(R Z825 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u18 Z894 18),(R u34 Z1813 34),(R Z3096 u59 59)⟩,⟨Z318,(R u82 Z1121 82),(R u48 Z2026 48),Z3561⟩,⟨Z504,(R u82 Z1322 82),Z2223,Z3823⟩,⟨(R (R Z667 u93 93) u109 109),(R u126 Z1539 126),Z2664,Z3970⟩⟩,⟨⟨(R u65 Z128 65),Z961,(R u53 (R u45 Z1860 45) 53),(R u63 Z3236 63)⟩,⟨Z344,Z1182,(R Z2063 u112 112),Z3620⟩,⟨Z530,Z1369,Z2258,Z3861⟩,⟨Z735,Z1629,(R (R (R u53 Z2721 53) u55 55) u61 61),(R (R Z4053 u29 29) u93 93)⟩⟩,⟨⟨(R u1 Z205 1),(R u82 Z1000 82),(R u98 Z1936 98),Z3333⟩,⟨Z396,Z1213,(R u34 Z2125 34),Z3691⟩,⟨Z556,Z1407,(R u48 (R u45 Z2331 45) 48),Z3901⟩,⟨(R u48 Z781 48),(R u98 Z1736 98),Z2872,Z4122⟩⟩,⟨⟨Z275,(R u18 Z1077 18),(R (R Z1984 u47 47) u55 55),Z3463⟩,⟨(R u65 Z440 65),Z1234,Z2174,Z3763⟩,⟨Z613,Z1432,Z2594,Z3936⟩,⟨(R u48 Z797 48),Z1779,(R (R (R u57 Z2933 57) u59 59) u61 61),(R u48 Z797 48)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u82 Z910 82),(R u98 Z1828 98),Z3117⟩,⟨Z328,(R Z1152 u55 55),Z2034,Z3578⟩,⟨Z512,(R u82 Z1329 82),(R u48 Z2229 48),Z3831⟩,⟨Z671,(R u126 Z1545 126),Z2678,Z4017⟩⟩,⟨⟨Z146,(R Z966 u81 81),(R u53 (R u45 Z1872 45) 53),(R u63 Z3271 63)⟩,⟨Z349,Z1191,(R u57 Z2074 57),Z3637⟩,⟨Z541,(R (R Z1389 u95 95) u123 123),(R Z2270 u112 112),Z3875⟩,⟨(R Z750 u47 47),Z1643,Z2753,(R (R Z4063 u29 29) u93 93)⟩⟩,⟨⟨(R u1 Z213 1),(R u82 Z1010 82),(R u98 Z1943 98),Z3341⟩,⟨Z401,Z1217,(R u34 Z2135 34),Z3721⟩,⟨Z560,Z1413,(R u126 Z2374 126),Z3907⟩,⟨Z785,Z1751,(R Z2883 u55 55),Z785⟩⟩,⟨⟨Z288,(R u18 Z1087 18),(R (R Z2005 u111 111) u119 119),Z3488⟩,⟨(R u65 Z447 65),(R u57 Z1251 57),(R (R Z2193 u47 47) u59 59),Z3789⟩,⟨Z617,Z1438,(R (R Z2619 u55 55) u59 59),(R (R Z3945 u29 29) u93 93)⟩,⟨Z808,Z1790,Z2965,Z808⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z926,(R u98 Z1838 98),(R Z3121 u123 123)⟩,⟨Z333,Z1156,Z2044,Z3602⟩,⟨Z519,Z1343,(R u48 Z2235 48),Z3837⟩,⟨Z719,(R u63 Z1563 63),Z2682,(R (R Z4034 u29 29) u93 93)⟩⟩,⟨⟨(R Z165 u2 2),(R u18 Z972 18),Z1905,Z3317⟩,⟨Z378,Z1198,Z2094,Z3644⟩,⟨Z545,(R (R Z1393 u95 95) u123 123),(R u45 Z2285 45),Z3883⟩,⟨(R (R Z773 u95 95) u111 111),(R Z1653 u95 95),(R (R Z2779 u50 50) u62 62),Z4075⟩⟩,⟨⟨(R u65 Z227 65),(R u53 Z1027 53),(R u98 Z1950 98),Z3385⟩,⟨Z406,Z1224,(R u98 Z2152 98),Z3735⟩,⟨Z588,Z1423,(R u48 Z2448 48),Z3918⟩,⟨Z789,Z1764,Z2901,Z789⟩⟩,⟨⟨(R Z296 u66 66),(R u82 Z1107 82),(R (R Z2010 u111 111) u119 119),Z3496⟩,⟨Z459,(R (R (R Z1287 u81 81) u93 93) u121 121),Z2200,Z3803⟩,⟨(R u45 Z622 45),Z1442,(R (R (R Z2642 u113 113) u119 119) u123 123),Z3955⟩,⟨Z815,(R Z1795 u97 97),(R u126 Z3003 126),Z815⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z950,Z1850,(R u126 (R u125 Z3210 125) 126)⟩,⟨Z340,(R (R Z1177 u95 95) u119 119),(R Z2058 u112 112),Z3616⟩,⟨Z524,(R Z1364 u59 59),(R u48 Z2242 48),Z3848⟩,⟨Z723,(R Z1574 u29 29),(R Z2697 u114 114),Z4044⟩⟩,⟨⟨Z185,(R u18 Z985 18),(R u34 Z1916 34),Z3323⟩,⟨Z387,Z1202,(R (R (R Z2116 u97 97) u109 109) u121 121),Z3683⟩,⟨Z550,Z1400,(R (R (R u45 Z2300 45) u47 47) u61 61),Z3895⟩,⟨Z777,(R (R Z1657 u95 95) u128 128),(R u126 Z2799 126),Z4110⟩⟩,⟨⟨(R u65 Z237 65),(R (R (R Z1071 u81 81) u93 93) u117 117),Z1971,Z3437⟩,⟨(R u1 Z421 1),Z1228,(R u98 Z2161 98),Z3758⟩,⟨Z604,Z1427,(R u48 (R Z2458 u47 47) 48),Z3925⟩,⟨(R u48 Z793 48),(R Z1769 u33 33),(R (R Z2909 u119 119) u128 128),(R u48 Z793 48)⟩⟩,⟨⟨Z310,(R u82 Z1114 82),(R u48 Z2019 48),Z3540⟩,⟨Z486,(R u18 Z1299 18),(R (R Z2219 u111 111) u123 123),Z3810⟩,⟨(R u45 Z633 45),Z1512,Z2652,Z3964⟩,⟨(R Z826 u112 112),(R u34 Z1801 34),Z3091,(R Z826 u112 112)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
