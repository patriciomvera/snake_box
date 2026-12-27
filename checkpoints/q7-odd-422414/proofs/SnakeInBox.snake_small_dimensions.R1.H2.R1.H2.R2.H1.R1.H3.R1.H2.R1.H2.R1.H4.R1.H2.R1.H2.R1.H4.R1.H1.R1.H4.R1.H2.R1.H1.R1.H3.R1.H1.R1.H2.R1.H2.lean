import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2404126 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 1425571) (lf 90119) (lf 90119)) (lf 1384611) (lf 1695823) (lf 68727597867093)) (node (node (lf 1215988393071165446) (lf 15435874371) (lf 1215988393071165446) (lf 1215988393071165446)) (lf 133603213631667) (lf 14832836821) (lf 3350935)) (node (lf 100615582834823) (lf 11584825526706189451290) (lf 120960977551514) (lf 3490127)) (node (lf 88521223397525) (lf 127008023060679) (lf 1612345848116068390) (lf 1335440))) (node (node (node (lf 9597689991) (lf 16241279011) (lf 9597689991) (lf 9597689991)) (lf 127005338443943) (lf 6510223439) (lf 1693419988130267224)) (node (node (lf 6420178585566483398790) (lf 15369683030) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 12416622771) (lf 972895731106496662) (lf 3440927)) (node (lf 84628054252200188107210760) (lf 4094074909) (lf 139103322218715) (lf 3408225)) (node (lf 8117414157133615890572) (lf 5436416009) (lf 136904835915977) (lf 86871619387416))) (node (node (node (lf 110512261111943) (lf 15704899690) (lf 110512261111943) (lf 110512261111943)) (lf 1342130965958639626) (lf 47834460741651) (lf 942187)) (node (node (lf 12013707411) (lf 133055940280416) (lf 12013707411) (lf 12013707411)) (lf 101717107957927) (lf 123709622509781) (lf 3162419)) (node (lf 17044376608779) (lf 1499311) (lf 9298167940976408625308) (lf 3342697)) (node (lf 18144022470681) (lf 50033081278475) (lf 129758144315562) (lf 10940022812))) (node (node (node (lf 10403045515) (lf 12482797626) (lf 10403045515) (lf 10403045515)) (lf 11745452199) (lf 1089990970819895442) (lf 139104664527037)) (node (node (lf 17044108140563) (lf 138554169589866) (lf 17044108140563) (lf 17044108140563)) (lf 8120639541) (lf 8265118743802991411352) (lf 3506497)) (node (lf 120407060603019) (lf 1745101) (lf 106994141370980030466244642) (lf 3375481)) (node (lf 123705863938201) (lf 6241755211) (lf 7852679267) (lf 11678236702)))) (node (node (node (node (lf 1204359) (lf 12483584058) (lf 1204359) (lf 1204359)) (lf 1482921) (lf 1504246261309030414) (lf 136905641320661)) (node (node (lf 87420906365063) (lf 16912449603) (lf 87420906365063) (lf 87420906365063)) (lf 8929061901273753084066) (lf 9003002018649834406036) (lf 3547567)) (node (lf 118209782145171) (lf 103916399648939) (lf 53332555817045) (lf 3293523)) (node (lf 103914386186389) (lf 118211393151111) (lf 128108608413863) (lf 1179715))) (node (node (node (lf 10134610055) (lf 16912449571) (lf 10134610055) (lf 10134610055)) (lf 127005338427527) (lf 114912858316945) (lf 136905641238745)) (node (node (lf 7674566190327676371080) (lf 136353804124246) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12685090997) (lf 1777753) (lf 3178789)) (node (lf 119309428007063) (lf 103916399665309) (lf 139103053766861) (lf 3514795)) (node (lf 1288047087694594070) (lf 15638012103) (lf 1049465172316979368) (lf 10201096216))) (node (node (node (lf 110512261243017) (lf 102266795671606) (lf 110512261243017) (lf 110512261243017)) (lf 129205167055019) (lf 120410953392339) (lf 876603)) (node (node (lf 14161207443) (lf 15705350250) (lf 14161207443) (lf 14161207443)) (lf 12282388647) (lf 136904298930391) (lf 3359031)) (node (lf 32437673615379) (lf 499769) (lf 53332287299617) (lf 3342701)) (node (lf 53328528793625) (lf 129207314784459) (lf 8389501005) (lf 113260167282716))) (node (node (node (lf 13624369291) (lf 123157785346106) (lf 13624369291) (lf 13624369291)) (lf 96218677297294) (lf 6241820755) (lf 139104597409980)) (node (lf 47830836387863) (lf 136901614297257) (lf 6241869907) (lf 3227973)) (node (lf 120409073901723) (lf 1630279) (lf 1089999767986790562) (lf 3506553)) (node (lf 1008894837821505688) (lf 7315628109) (lf 7718199347) (lf 113260301500446)))) (node (node (node (node (lf 1335443) (lf 14362632278) (lf 1335443) (lf 1335443)) (lf 1876149) (lf 114363102478478) (lf 134706483601589)) (node (node (lf 113810124972175) (lf 15369617486) (lf 113810124972175) (lf 113810124972175)) (lf 4094074931) (lf 1540279456911474710) (lf 3375385)) (node (lf 6715326495144419672198) (lf 12550824091) (lf 68725987057749) (lf 3473751)) (node (lf 121508719763613) (lf 963883583378350214) (lf 1044962122311188646) (lf 15033565280))) (node (node (node (lf 13355901063) (lf 1425475) (lf 13355901063) (lf 13355901063)) (lf 12416524455) (lf 123709085556881) (lf 136905574121656)) (node (node (lf 936836693155217544) (lf 15369715802) (lf 936836693155217544) (lf 936836693155217544)) (lf 16443154581) (lf 53332287348809) (lf 3309861)) (node (lf 6789122479188201341064) (lf 139100906021021) (lf 123709890928797) (lf 3309923)) (node (lf 88521357615247) (lf 14027399305) (lf 7315742795) (lf 123155503644696))) (node (node (node (lf 1006739467) (lf 119858981978166) (lf 1006739467) (lf 1006739467)) (lf 8633859947400709554314) (lf 120410819158163) (lf 8389566573)) (node (node (lf 46732801187861) (lf 16912449637) (lf 46732801187861) (lf 46732801187861)) (lf 828762948696850582) (lf 136903762043033) (lf 3522871)) (node (lf 50031738740763) (lf 614467) (lf 1585320401054597152) (lf 3457393)) (node (lf 6509830173) (lf 120410416439435) (lf 130307900154029) (lf 15369207836))) (node (node (node (lf 95118293082253) (lf 128655343566906) (lf 95118293082253) (lf 95118293082253)) (lf 63225610018867) (lf 5973385237) (lf 1139544861982818492)) (node (lf 47830836371475) (lf 833265998702641304) (lf 6107586587) (lf 3162439)) (node (lf 8043492070650799079562) (lf 47834057990151) (lf 958565) (lf 3244411)) (node (lf 352291) (lf 13758980237) (lf 133605898215603) (lf 10604027934)))) (node (node (node (node (lf 1543626759) (lf 15033720928) (lf 1543626759) (lf 1543626759)) (lf 1324087979878400006) (lf 53331750412365) (lf 9150688575524852891828)) (node (node (lf 96217938911367) (lf 138552290541646) (lf 96217938911367) (lf 96217938911367)) (lf 7852204085) (lf 119311441748119) (lf 3244315)) (node (lf 48929945346069) (lf 1548349) (lf 68725987057693) (lf 3539291)) (node (lf 8117288054694580748428) (lf 5436416071) (lf 1908841) (lf 16241524850))) (node (node (node (lf 84122371432583) (lf 15033811040) (lf 84122371432583) (lf 84122371432583)) (lf 15637881001) (lf 1008921229187940496) (lf 1024115)) (node (node (lf 5570224147) (lf 136354072559706) (lf 5570224147) (lf 5570224147)) (lf 1396146674501828630) (lf 66526426882073) (lf 3227943)) (node (lf 7969822190145161576584) (lf 1135011022429913260) (lf 139103053717661) (lf 3457383)) (node (lf 10671579279) (lf 8560262142083443769480) (lf 130307900137643) (lf 133051108442136))) (node (node (node (lf 5033385995) (lf 128655075131446) (lf 5033385995) (lf 5033385995)) (lf 15906218155) (lf 133605092909203) (lf 8389369917)) (node (node (lf 117108525703317) (lf 136354877866086) (lf 117108525703317) (lf 117108525703317)) (lf 66524279136309) (lf 136904298930377) (lf 3375425)) (node (lf 120407194837147) (lf 11953940565911115726914) (lf 123709823844512) (lf 3178869)) (node (lf 88521357598865) (lf 1053955576194228362) (lf 7315726417) (lf 136349911810076))) (node (node (node (lf 918828892453707914) (lf 13825065027) (lf 918828892453707914) (lf 918828892453707914)) (lf 92487031319405306755432466) (lf 14564368595) (lf 3260675)) (node (lf 118207768879251) (lf 1531963) (lf 121510733373595) (lf 3342667)) (node (lf 51131384569883) (lf 98531217821732469624815622) (lf 2007269) (lf 3383707)) (node (lf 1400995) (lf 15906611405) (lf 133605831098546) (lf 133051511095326))))) (node (node (node (node (node (lf 155655) (lf 12214255651) (lf 155655) (lf 155655)) (lf 1417379) (lf 44535523139655) (lf 68727597867061)) (node (node (lf 87420906365067) (lf 15704342595) (lf 87420906365067) (lf 87420906365067)) (lf 133602945163411) (lf 16443449557) (lf 3449251)) (node (lf 118207768879239) (lf 12685107379) (lf 990912328639266970) (lf 3539279)) (node (lf 88521223397517) (lf 118210990497927) (lf 1612345298024710182) (lf 1425552))) (node (node (node (lf 10134560903) (lf 16241680498) (lf 10134560903) (lf 10134560903)) (lf 127005875314855) (lf 6510223437) (lf 1693419988130267192)) (node (node (lf 114908697059469) (lf 126458199326806) (lf 114908697059469) (lf 114908697059469)) (lf 12685058227) (lf 118761685926038) (lf 3473695)) (node (lf 84122774184073) (lf 8389107765) (lf 123709890977949) (lf 3440993)) (node (lf 1302559) (lf 7047159881) (lf 136904835915945) (lf 11678187544))) (node (node (node (lf 92919001391241) (lf 16241770610) (lf 92919001391241) (lf 92919001391241)) (lf 129204361732267) (lf 50033618214931) (lf 942171)) (node (node (lf 14161191059) (lf 136354475212896) (lf 14161191059) (lf 14161191059)) (lf 101717107957911) (lf 136903762043093) (lf 3277107)) (node (lf 32437673631771) (lf 1499295) (lf 1843297) (lf 3178861)) (node (lf 2214846493) (lf 99740291233316286277107722) (lf 1062978719843958954) (lf 11678220316))) (node (node (node (lf 11476787339) (lf 113262180548666) (lf 11476787339) (lf 11476787339)) (lf 96218744414351) (lf 1089990970954113170) (lf 139104664395965)) (node (node (lf 47830433718291) (lf 136355683172466) (lf 47830433718291) (lf 47830433718291)) (lf 8120639513) (lf 9150562459341049888920) (lf 3522881)) (node (lf 120409073885339) (lf 1876173) (lf 133606435250403) (lf 3424633)) (node (lf 123705863938193) (lf 7315497035) (lf 7852679251) (lf 100066161770526)))) (node (node (node (node (lf 1335431) (lf 1335363) (lf 1335431) (lf 1335431)) (lf 1876137) (lf 1504245711217672206) (lf 136905641320629)) (node (node (lf 96216999387271) (lf 117661569302606) (lf 96216999387271) (lf 96216999387271)) (lf 8929043885775664726162) (lf 1761367) (lf 3178761)) (node (lf 118208171532423) (lf 103916399648923) (lf 53332555817037) (lf 3342675)) (node (lf 103914386186381) (lf 127007486173319) (lf 127008828350631) (lf 13825605710))) (node (node (node (lf 11208351879) (lf 16912769148) (lf 11208351879) (lf 11208351879)) (lf 127005875298439) (lf 123709085573321) (lf 136905641107641)) (node (node (lf 936828446616682632) (lf 138552827412566) (lf 936828446616682632) (lf 936828446616682632)) (lf 12416622741) (lf 53332287348821) (lf 3195173)) (node (lf 119309428007061) (lf 139100906021045) (lf 121510733389981) (lf 3539297)) (node (lf 1288047087694594062) (lf 13490512009) (lf 1117020815994978472) (lf 113259898847256))) (node (node (node (lf 900812294115631238) (lf 12214362166) (lf 900812294115631238) (lf 900812294115631238)) (lf 129204361715851) (lf 133605092925651) (lf 745531)) (node (node (lf 12013756563) (lf 16241279077) (lf 12013756563) (lf 12013756563)) (lf 12282388631) (lf 123709622509721) (lf 3424567)) (node (lf 50029859659795) (lf 466977) (lf 1585320401323098192) (lf 3285391)) (node (lf 6509830175) (lf 120410282221707) (lf 13429788191944845590604) (lf 117658213859356))) (node (node (node (lf 13624500363) (lf 12483076154) (lf 13624500363) (lf 13624500363)) (lf 1466419) (lf 7852433491) (lf 139104597278908)) (node (lf 47830433718279) (lf 136901614297241) (lf 6241869899) (lf 3260741)) (node (lf 120409073868947) (lf 47834058006599) (lf 827491) (lf 3539321)) (node (lf 1008894837821505680) (lf 14027432139) (lf 134706483716307) (lf 117658348077086)))) (node (node (node (node (lf 89070240874630) (lf 14630469667) (lf 89070240874630) (lf 89070240874630)) (lf 1026919682631073954) (lf 114363102445710) (lf 139104933028053)) (node (node (lf 113811198713999) (lf 128656685744206) (lf 113811198713999) (lf 113811198713999)) (lf 3557187605) (lf 1540279456911376406) (lf 3424537)) (node (lf 7896026205551489900690) (lf 12550758555) (lf 53332555767837) (lf 3490135)) (node (lf 121506572181645) (lf 1035941177416278150) (lf 1044962122311188646) (lf 1876112))) (node (node (node (lf 13356032135) (lf 13825851470) (lf 13356032135) (lf 13356032135)) (lf 11342766217) (lf 123709085524113) (lf 136905573990584)) (node (node (lf 1204243) (lf 126458467762266) (lf 1204243) (lf 1204243)) (lf 1499191) (lf 66526963769431) (lf 3326245)) (node (lf 7969714099905612644488) (lf 139100905971869) (lf 139103322218701) (lf 3342691)) (node (lf 10805829787) (lf 15638143177) (lf 7181459531) (lf 15369175064))) (node (node (node (lf 2885787659) (lf 123157516910646) (lf 2885787659) (lf 2885787659)) (lf 8633913990596238000266) (lf 133604958691475) (lf 8389566557)) (node (node (lf 10182981059645553156114) (lf 16913309820) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 1515577) (lf 136904298930389) (lf 3359035)) (node (lf 85232590957988797898440714) (lf 680003) (lf 12986944727638820388896) (lf 3482023)) (node (lf 6509830169) (lf 129206509461643) (lf 139104127393965) (lf 126454307012636))) (node (node (node (lf 112710479126669) (lf 133053390143546) (lf 112710479126669) (lf 112710479126669)) (lf 32439284424723) (lf 7852499029) (lf 3162371)) (node (lf 30238650327047) (lf 1116994424628740264) (lf 12765561280206010400794) (lf 3162443)) (node (lf 8043618172539877081226) (lf 56630151012359) (lf 1876195) (lf 3342715)) (node (lf 417827) (lf 14832771277) (lf 134156727894226) (lf 15369224222)))) (node (node (node (node (lf 2617368583) (lf 15435874339) (lf 2617368583) (lf 2617368583)) (lf 1324114368157466630) (lf 5436465229) (lf 9298262528114529304756)) (node (node (lf 113810124955783) (lf 119861129461846) (lf 113810124955783) (lf 113810124955783)) (lf 4094074901) (lf 119311441649815) (lf 3391773)) (node (lf 31338296188951) (lf 4094124085) (lf 105181121517887267174711324) (lf 3244381)) (node (lf 8117414157133615939732) (lf 5973286983) (lf 8121032807) (lf 16644178040))) (node (node (node (lf 92918464454791) (lf 1425509) (lf 92918464454791) (lf 92918464454791)) (lf 15637749897) (lf 1728595) (lf 1024107)) (node (node (lf 3422773267) (lf 138553095848026) (lf 3422773267) (lf 3422773267)) (lf 1396146674501730326) (lf 66526963769429) (lf 3309863)) (node (lf 7969822190145161560200) (lf 1532087) (lf 139103053652125) (lf 3506535)) (node (lf 10671546511) (lf 1663051) (lf 129207851638955) (lf 136349643374616))) (node (node (node (lf 9597722763) (lf 133053121708086) (lf 9597722763) (lf 9597722763)) (lf 12684992653) (lf 133605361344659) (lf 68727329235005)) (node (node (lf 954862087250813074) (lf 138553901154406) (lf 954862087250813074) (lf 954862087250813074)) (lf 3825655833) (lf 123709622395033) (lf 3408193)) (node (lf 102814874558611) (lf 1679561) (lf 123709823778976) (lf 3309941)) (node (lf 123705863954585) (lf 1053962173263995018) (lf 860241) (lf 138548935098396))) (node (node (node (lf 1171471) (lf 14362001475) (lf 1171471) (lf 1171471)) (lf 133602945179827) (lf 14832804051) (lf 3285391)) (node (lf 87421443301511) (lf 4094124083) (lf 120410684874907) (lf 3359055)) (node (lf 51131384569877) (lf 118211393167559) (lf 1892455) (lf 10201727000)) (node (lf 1466531) (lf 14832738445) (lf 2007157) (lf 136350046027806))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 12215148598) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1482915) (lf 1504246261309063238) (lf 112434676543674628493180980)) (node (node (lf 96216999387275) (lf 16241279043) (lf 96216999387275) (lf 96216999387275)) (lf 133603213598867) (lf 14564368533) (lf 3482023)) (node (lf 118209782161559) (lf 12685107371) (lf 120410617757850) (lf 3162451)) (node (lf 103914654638235) (lf 127007083520135) (lf 128108608643271) (lf 12214992950))) (node (node (node (lf 11208302727) (lf 16643981347) (lf 11208302727) (lf 11208302727)) (lf 127004935774343) (lf 6510223433) (lf 1693419988130136120)) (node (node (lf 114909770817679) (lf 128657222615126) (lf 114909770817679) (lf 114909770817679)) (lf 12148170901) (lf 118761685827734) (lf 3490079)) (node (lf 101715094462613) (lf 8389107741) (lf 139103053766869) (lf 3473761)) (node (lf 18144022454295) (lf 14027399367) (lf 128108608430249) (lf 100065759117336))) (node (node (node (lf 110511187435657) (lf 16644423800) (lf 110511187435657) (lf 110511187435657)) (lf 129205167038635) (lf 63227757748243) (lf 942139)) (node (node (lf 10403111059) (lf 138553498501216) (lf 10403111059) (lf 10403111059)) (lf 12416639143) (lf 119311441764505) (lf 3309875)) (node (lf 50029859676187) (lf 1433759) (lf 53332555800657) (lf 3244397)) (node (lf 53328528793629) (lf 120410416455883) (lf 129207784521898) (lf 100066027552796))) (node (node (node (lf 13624270987) (lf 117660227125306) (lf 13624270987) (lf 13624270987)) (lf 11745452175) (lf 1744981) (lf 139104127525053)) (node (node (lf 17044108140551) (lf 138554706460786) (lf 17044108140551) (lf 17044108140551)) (lf 136901614297269) (lf 9150593986187708924056) (lf 3547567)) (node (lf 120407194820755) (lf 1876181) (lf 1053968771944571042) (lf 3449251)) (node (lf 123705863905425) (lf 6241787981) (lf 7852679219) (lf 102265185058846)))) (node (node (node (node (lf 1204363) (lf 13825761358) (lf 1204363) (lf 1204363)) (lf 1482925) (lf 114912858300615) (lf 139104664576213)) (node (node (lf 113809185431687) (lf 119860592590926) (lf 113809185431687) (lf 113809185431687)) (lf 8929061900174174208146) (lf 48934106488855) (lf 3293455)) (node (lf 118209782210711) (lf 103916399583387) (lf 68725987057755) (lf 3359063)) (node (lf 103914654638229) (lf 127008023044231) (lf 127558852821190) (lf 14362476630))) (node (node (node (lf 13355835527) (lf 12215238710) (lf 13355835527) (lf 13355835527)) (lf 6715398561535624495238) (lf 114912858284177) (lf 136904835801273)) (node (node (lf 936836693155233932) (lf 123159932829786) (lf 936836693155233932) (lf 936836693155233932)) (lf 16443187381) (lf 66526426882133) (lf 3227941)) (node (lf 101715631349897) (lf 103916399599773) (lf 139103053766813) (lf 3162467)) (node (lf 1288047087694561294) (lf 14564335817) (lf 1925227) (lf 117657945423896))) (node (node (node (lf 900812294652502150) (lf 113261912113206) (lf 900812294652502150) (lf 900812294652502150)) (lf 129205167022219) (lf 118211795902611) (lf 13946297028757492023354)) (node (node (lf 14161240211) (lf 16242221170) (lf 14161240211) (lf 14161240211)) (lf 100617327796375) (lf 136903762043081) (lf 3473719)) (node (lf 32437673615371) (lf 175925887434784) (lf 1585320401323098144) (lf 3375473)) (node (lf 2214830105) (lf 129206375243915) (lf 139104127639757) (lf 119857237147676))) (node (node (node (lf 86321394720907) (lf 15369453626) (lf 86321394720907) (lf 86321394720907)) (lf 32439284441139) (lf 6241853525) (lf 139104060407996)) (node (lf 47832447000599) (lf 136901614280857) (lf 51133398212635) (lf 3293509)) (node (lf 120409073868939) (lf 56630151028807) (lf 860261) (lf 3187075)) (node (lf 1008894837821472912) (lf 14832738507) (lf 134706483716275) (lf 119857371365406)))) (node (node (node (node (lf 1105927) (lf 14631067738) (lf 1105927) (lf 1105927)) (lf 1368103) (lf 113813011087502) (lf 139104933028021)) (node (node (lf 113810124955787) (lf 133054732320846) (lf 113810124955787) (lf 113810124955787)) (lf 7852171315) (lf 1540278906820018198) (lf 3490073)) (node (lf 7896026205551489900678) (lf 102816351084699) (lf 68725987057741) (lf 3539287)) (node (lf 121508719730829) (lf 1035945575462789254) (lf 127558852591782) (lf 15436218470))) (node (node (node (lf 7305658333200028598407) (lf 14362722390) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 15637749927) (lf 1008921229322191048) (lf 1121530463204868280)) (node (node (lf 1812111379) (lf 128657491050586) (lf 1812111379) (lf 1812111379)) (lf 31339772698647) (lf 53332287348761) (lf 3162407)) (node (lf 7969822190145161576596) (lf 139100905906333) (lf 123709890863261) (lf 3359079)) (node (lf 10805829783) (lf 14564270217) (lf 130307900334283) (lf 126454038577176))) (node (node (node (lf 1812062219) (lf 15369420854) (lf 1812062219) (lf 1812062219)) (lf 12684992683) (lf 133605361377491) (lf 8389566525)) (node (node (lf 86321931657363) (lf 128658296356966) (lf 86321931657363) (lf 86321931657363)) (lf 3825655861) (lf 123709622493337) (lf 3277117)) (node (lf 87421711769747) (lf 811075) (lf 123709823844560) (lf 3506545)) (node (lf 88521357631633) (lf 129207314768011) (lf 1067481769849749676) (lf 128653330300956))) (node (node (node (lf 112711552966797) (lf 136351925076026) (lf 112711552966797) (lf 112711552966797)) (lf 63225878470707) (lf 6241820693) (lf 3187075)) (node (lf 47832447049751) (lf 1116994424628740248) (lf 121510733439179) (lf 3244363)) (node (lf 1286173) (lf 56630687883271) (lf 1908965) (lf 3391869)) (node (lf 811043) (lf 15906513101) (lf 134156727894194) (lf 126454441230366)))) (node (node (node (node (lf 4764852231) (lf 15704342563) (lf 4764852231) (lf 4764852231)) (lf 100617059377319) (lf 53331750412361) (lf 9298276040562678857908)) (node (node (lf 113811198697607) (lf 123159664394326) (lf 113811198697607) (lf 113811198697607)) (lf 7852236853) (lf 118211661586583) (lf 3359007)) (node (lf 84626873552489231146975240) (lf 4094124061) (lf 123709890978005) (lf 3318163)) (node (lf 8117414157133615939724) (lf 5973352521) (lf 7047274569) (lf 16912613500))) (node (node (node (lf 92919001325703) (lf 1876142) (lf 92919001325703) (lf 92919001325703)) (lf 1044936279962468488) (lf 50033618231379) (lf 1024091)) (node (node (lf 5570256915) (lf 126458870415456) (lf 5570256915) (lf 5570256915)) (lf 1396146124410372118) (lf 66526963769417) (lf 3326247)) (node (lf 1269787) (lf 1532079) (lf 8265136760400524181660) (lf 3539303)) (node (lf 720663361889681550) (lf 50033081294923) (lf 129758144512202) (lf 138548666662936))) (node (node (node (lf 11476770955) (lf 136351656640566) (lf 11476770955) (lf 11476770955)) (lf 15906349229) (lf 981902380739747986) (lf 14020088509751603462204)) (node (node (lf 954862087519248530) (lf 133056611369066) (lf 954862087519248530) (lf 954862087519248530)) (lf 8120639543) (lf 136904298930329) (lf 3440961)) (node (lf 120407060603027) (lf 1745097) (lf 123709555343520) (lf 3342709)) (node (lf 123705863954577) (lf 1679437) (lf 202317388120144) (lf 10603487262))) (node (node (node (lf 43432789794827) (lf 14630469699) (lf 43432789794827) (lf 43432789794827)) (lf 133603213615283) (lf 16443416787) (lf 3293443)) (node (lf 100615985504407) (lf 4094124059) (lf 120960977617098) (lf 3440975)) (node (lf 85837127663781805736280084) (lf 127007486189767) (lf 1612345848116297798) (lf 10470162460)) (node (lf 1859747) (lf 15906480269) (lf 66528306159701) (lf 138549069316126))))) (node (node (node (node (node (lf 1138823) (lf 12482723875) (lf 1138823) (lf 1138823)) (lf 1417385) (lf 1504246261309063182) (lf 139104933028083)) (node (node (lf 113809185431691) (lf 16643981379) (lf 113809185431691) (lf 113809185431691)) (lf 6863008549520194945170) (lf 16443482325) (lf 3514795)) (node (lf 118208171532435) (lf 12685107355) (lf 1810525) (lf 3277139)) (node (lf 86322065875085) (lf 127008023109831) (lf 128108608643239) (lf 12483428410))) (node (node (node (lf 13355786375) (lf 16644333688) (lf 13355786375) (lf 13355786375)) (lf 127005875364007) (lf 123709085573325) (lf 1693419987324829752)) (node (node (lf 720655664502898824) (lf 133055269191766) (lf 720655664502898824) (lf 720655664502898824)) (lf 16443154611) (lf 118211594469526) (lf 3522847)) (node (lf 101715631349911) (lf 11658900734477227950108) (lf 121510733455517) (lf 3490145)) (node (lf 18144022454287) (lf 14564270279) (lf 136904835670185) (lf 102264782405656))) (node (node (node (lf 110512261177481) (lf 16912859260) (lf 110512261177481) (lf 110512261177481)) (lf 129204227498123) (lf 102158438020455122562727954) (lf 876635)) (node (node (lf 12013723795) (lf 15704342629) (lf 12013723795) (lf 12013723795)) (lf 12416639127) (lf 123709622509769) (lf 3424565)) (node (lf 50031738724379) (lf 102266796621982) (lf 53332555800609) (lf 3309933)) (node (lf 2214846489) (lf 129206509478091) (lf 1941613) (lf 102265050841116))) (node (node (node (lf 11476885643) (lf 119859250413626) (lf 11476885643) (lf 11476885643)) (lf 11745419407) (lf 5973385299) (lf 139104597410012)) (node (node (lf 30238650343447) (lf 138555109113976) (lf 30238650343447) (lf 30238650343447)) (lf 101717107875993) (lf 1794139) (lf 3178821)) (node (lf 120407194820747) (lf 125358554317000) (lf 1089997568963535010) (lf 3473785)) (node (lf 725166411895472272) (lf 5436448781) (lf 64329148424243) (lf 10603749406)))) (node (node (node (node (lf 1335435) (lf 14362001443) (lf 1335435) (lf 1335435)) (lf 1876141) (lf 114363102478534) (lf 139104664576181)) (node (node (lf 96217938927759) (lf 123159127523406) (lf 96217938927759) (lf 96217938927759)) (lf 8929061901273685835922) (lf 1540279456911474758) (lf 3293461)) (node (lf 118209782145159) (lf 12550824107) (lf 53332555816989) (lf 3424599)) (node (lf 103914654638221) (lf 1035945575865450695) (lf 127558852821158) (lf 14630912090))) (node (node (node (lf 11208417415) (lf 12483674170) (lf 11208417415) (lf 11208417415)) (lf 8486322021408760414342) (lf 123709085573265) (lf 136905574121688)) (node (node (lf 936836693155233928) (lf 14630559834) (lf 936836693155233928) (lf 936836693155233928)) (lf 16443220149) (lf 48934106603545) (lf 3260709)) (node (lf 119307817394313) (lf 139100906021037) (lf 139103322218709) (lf 3228003)) (node (lf 1288046537603203086) (lf 15638077641) (lf 7315742819) (lf 119856968712216))) (node (node (node (lf 1138699) (lf 117659958689846) (lf 1138699) (lf 1138699)) (lf 6862972516324592599178) (lf 133605361361107) (lf 2072701)) (node (node (lf 14161436819) (lf 16643981413) (lf 14161436819) (lf 14161436819)) (lf 12282290327) (lf 119311441666201) (lf 3506487)) (node (lf 50029859659787) (lf 581699) (lf 1585320401323032608) (lf 3441009)) (node (lf 53328528777241) (lf 129207314800843) (lf 139104127639725) (lf 123155772080156))) (node (node (node (lf 112711552835723) (lf 126456320278586) (lf 112711552835723) (lf 112711552835723)) (lf 30240126951443) (lf 7852466261) (lf 1139544861982818492)) (node (lf 30238650327059) (lf 136901614182553) (lf 6241869851) (lf 3342661)) (node (lf 6862900449933387776138) (lf 56630687948871) (lf 893029) (lf 3219847)) (node (lf 319523) (lf 15906480331) (lf 134706483585203) (lf 123155906297886)))) (node (node (node (node (lf 1006706695) (lf 15033172003) (lf 1006706695) (lf 1006706695)) (lf 56628540137479) (lf 1712209) (lf 139104664330421)) (node (node (lf 113811198697611) (lf 136353267253326) (lf 113811198697611) (lf 113811198697611)) (lf 3825639445) (lf 119311441748167) (lf 3522841)) (node (lf 7896026205551422750854) (lf 846779546229620890) (lf 53332555702301) (lf 3391835)) (node (lf 6936696433977169445004) (lf 1646665) (lf 127008761233574) (lf 15704653930))) (node (node (node (lf 145140366778374) (lf 14631157850) (lf 145140366778374) (lf 145140366778374)) (lf 12416524425) (lf 941365585509941392) (lf 136904768684216)) (node (node (lf 3422724115) (lf 133055537627226) (lf 3422724115) (lf 3422724115)) (lf 1396146674501828646) (lf 66526426882121) (lf 3211559)) (node (lf 7969822186296669536392) (lf 851282596235411612) (lf 139103322218653) (lf 3424615)) (node (lf 10671579287) (lf 15638012041) (lf 130307900334251) (lf 128653061865496))) (node (node (node (lf 5033287691) (lf 126456051843126) (lf 5033287691) (lf 5033287691)) (lf 11611234445) (lf 120410953375891) (lf 8389501021)) (node (node (lf 99516339658901) (lf 133056342933606) (lf 99516339658901) (lf 99516339658901)) (lf 31339772813337) (lf 136903762026649) (lf 3350935)) (node (lf 87421711769739) (lf 696397) (lf 1013430876934635680) (lf 3539313)) (node (lf 123705863954589) (lf 981897982156300426) (lf 1135037413527748780) (lf 133051376877596))) (node (node (node (lf 918828891648401546) (lf 138550948364346) (lf 918828891648401546) (lf 918828891648401546)) (lf 63225610002451) (lf 7852433429) (lf 3227907)) (node (lf 87421443301523) (lf 1116994424628641944) (lf 121510733439131) (lf 3293515)) (node (lf 33537051025429) (lf 98530627489893313900199942) (lf 1941733) (lf 3416479)) (node (lf 1368227) (lf 14027432077) (lf 134156727763122) (lf 128653464518686)))) (node (node (node (node (lf 4765048839) (lf 15704809578) (lf 4765048839) (lf 4765048839)) (lf 96218610196615) (lf 5436465225) (lf 2039929)) (node (node (lf 113811198828687) (lf 14362124374) (lf 113811198828687) (lf 113811198828687)) (lf 93091568025198314593337364) (lf 118761685926086) (lf 3408159)) (node (lf 84628054252200188107210772) (lf 8389107771) (lf 123709890977997) (lf 3375457)) (node (lf 8117414155484147122316) (lf 7047094345) (lf 13282196222757368004680) (lf 85772107743256))) (node (node (node (lf 110511187370119) (lf 15436464230) (lf 110511187370119) (lf 110511187370119)) (lf 1400875) (lf 63227757764691) (lf 1024059)) (node (node (lf 10403094675) (lf 128657893703776) (lf 10403094675) (lf 10403094675)) (lf 12416639155) (lf 66526963769369) (lf 3309867)) (node (lf 17044376608787) (lf 1532063) (lf 9298154428528259072156) (lf 3211625)) (node (lf 1318945) (lf 43435877294091) (lf 129758144512170) (lf 86871887822876))) (node (node (node (lf 13624254603) (lf 138550679928886) (lf 13624254603) (lf 13624254603)) (lf 15906218125) (lf 1089988771796639890) (lf 139104664527069)) (node (node (lf 1237015) (lf 136355146301546) (lf 1237015) (lf 1237015)) (lf 66524279136281) (lf 136903761928345) (lf 3473729)) (node (lf 102814874558603) (lf 1876169) (lf 1859683) (lf 3252619)) (node (lf 88521223381137) (lf 5436448843) (lf 1990771) (lf 10940039198))) (node (node (node (lf 43432789794823) (lf 15033172035) (lf 43432789794823) (lf 43432789794823)) (lf 133602810945683) (lf 14295916693) (lf 3326211)) (node (lf 118208171548823) (lf 3959840795) (lf 120960977617050) (lf 3457359)) (node (lf 85837127663781805736280076) (lf 113812943986823) (lf 1612345848116297766) (lf 10604380190)) (node (lf 160535408967714) (lf 8707854109071898132620) (lf 66528306159669) (lf 1425443))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x172a474c455093d 0x108420248eb8ade 0x7bc0fa857e91db 0x23c61d6836691df) (w 0x23ce20a83a50821 0x1a7247ac7790e69 0x23de36c869d8ef2 0x10a43c148f98352)) (q (w 0x22f42cd88c291f7 0x23fe0a881a891fb 0x24c480c4290821 0x1b8e34486e29207) (w 0x1b74482c7650ec5 0x1d3a484c623120f 0x1392485c7630eca 0x158c2c6490d875a))) (q (q (w 0x24462678366921f 0x1c8a489c69d0ec1 0x154448ac7630eca 0x154248cc625122f) (w 0x166c310491b8396 0x247e34e871e923b 0x1892490c7790ec1 0x1c7a491c6830ec6)) (q (w 0x23d43b049258ef2 0x166c48e857d124f 0x1b4e3bc86d29253 0x4a495c6850e71) (w 0xf3c27e492d8506 0x24c611a85aa925f 0x104a499c45509f9 0xfac47849358052)))) (q (q (q (w 0x1d3249cc413126f 0x10b41b3493b8ef2 0x1a24353493d8852 0x1ba43af87448d13) (w 0x10523a2c3590b96 0x9243f2493f86d2 0x40c25249418fc2 0x191c32488669287)) (q (w 0x251e0a881aa928b 0x1e4249cc9390829 0xa1400949498396 0x1db4360494b83f6) (w 0x253616e82b68d83 0x253e1d283ad0949 0x25462ee893b0e69 0x254e0e480e70359))) (q (q (w 0x19a24aac2a1050d 0x24da4abc25504b2 0x15642ad895988f2 0x18da4adc50109fe) (w 0x181c2fb495d89a2 0xb9e173813092bf 0x1b844b0c7290e4d 0x1bfa4b2c54f12c7)) (q (w 0x1ca438046ff8ea6 0x1a0e34186ca8e03 0x4a365c91f0a9d 0x21da4b3c15d02c2) (w 0x219a4b4c8670c7a 0x4a4b5c80912ce 0x56c0af8815902a 0x23124b5c96b02c6))))) (q (q (q (q (w 0x20ac009496d8a5a 0x206640c801292df 0xd9a404c8090025 0x14cc29789718856) (w 0x103a4b9c5590aba 0x147c4b84975870e 0x14cc297836692e3 0x14a41e285008a67)) (q (w 0x2446262891092ef 0x15dc2bc83370cd1 0xaea4bcc20f0422 0x109c1b3497b85a6) (w 0x25fe3bc86c892fb 0x1b624c0c9070c49 0x1a1c367498392fe 0x199a4c2c6a50576))) (q (q (w 0x24dc4c3c5770af2 0x2626290855b09fa 0x1a844c5c7650e1d 0x1c324c7c493131b) (w 0x264e3b089918ef2 0x4a4cac6830d41 0x262c37e4805900a 0x213c16e88a8932f)) (q (w 0x266e29483669333 0x214c42784b310b9 0x267e4c8871e933b 0x1a923bac7770ee9) (w 0xb7446146878d0e 0x19ec36149a190a6 0x84a33dc6af04f2 0xd62408c8a11022)))) (q (q (q (w 0x20ac10949a38dce 0x1a04359482b91a6 0xa5c377868183fe 0x181c319429786b2) (w 0x15cc2bc85f48d67 0x269e0658012934b 0x4a4d4c6070be9 0x158c2df49ab80ce)) (q (w 0x26be3bc86fa935b 0x1ddc38b49b18e3e 0x26ce1bd84128e2f 0x1a8a4dac6070c5d) (w 0x24ac38849b78dfe 0x103c03280a09373 0x192c45a49bb8826 0x1bf24dec94510e2))) (q (q (w 0xf4427e49bf8eca 0x270e11385949383 0x271618f831d0fb5 0x271e3eb831d10e5) (w 0x27263e18325108d 0x4a4e5c8010025 0x15e42f9480d901a 0x113425149cd8ae6)) (q (w 0x1a143a8444d898a 0x20d425988448d0b 0x95412e85c0939f 0x15dc1fa85d693a3) (w 0xd741b0843893a7 0x1774485862693ab 0x27661c5841293af 0xbd617b820905e9)))))) (q (q (q (q (q (w 0xbca17bc3890825 0x154a4edc207041a 0x8e41dc4553922a 0x277e3b0862693bb) (w 0x278608581070025 0x19ca4f1c4170825 0x1435489e58eda 0x166431149e783fe)) (q (w 0x17f62fe862493d3 0x3724f5c4bf0c49 0x19cc0024485890a 0xe941ca46738cea) (w 0x27b601884128ceb 0x19d620a86750821 0x1eea4f7c47b0a81 0x20b24f8c2db05ba))) (q (q (w 0x5a427f49f385ba 0x259c04e824e93eb 0x225a4b3c06302c6 0xb7c4f549f785ba) (w 0x154e25f855313d7 0x159e0fe85730acd 0x27e603380690b89 0x17124fdc3cf0829)) (q (w 0x189a4fec06300ca 0x24ec37d49ff8b36 0x28062fd86669277 0x280e2fd83190cd5) (w 0x13f44cdc5251335 0x260e4c182b8940b 0x3e42504a07869a 0x171c5004a099222)))) (q (q (q (w 0x282e2fd866a9403 0x266a506c16b09fd 0xabc3334a0f86f6 0x113c27e4a118cda) (w 0x285623e845e9427 0x1c122c8c2210b21 0x1db437947058eda 0x25c628e89708de7)) (q (w 0x27e04d809f1395 0x1d3250bc3cf0a09 0x13041b34a199322 0x286e25384a306f6) (w 0x2876263837b0949 0x1cda50fc4550a09 0xe1c20a4a218eca 0x289628f83669447))) (q (q (w 0x289e0178033094d 0x128c514c48106cd 0x128a515c3f3129e 0x248437d4a2d818a) (w 0x28be24183669243 0x28c626084c706cd 0xd9a519c389094d 0x155425283eb074a)) (q (w 0x28de26c8366946b 0x186a51cc47b06cd 0x186e3178637055a 0x289251dc2a3066d) (w 0x12e43124a3d8a3a 0x29062cc823c947f 0x18bc31982390b51 0x29161ea85049487))))) (q (q (q (q (w 0x25f2523c22d0b1d 0x1a0c15c442b8856 0x144f286e692fb 0x9cc4f349e586b2) (w 0xabc30e427384da 0x80400946638cc6 0x29262cc86308403 0x292e2ad83ad0ab1)) (q (w 0x1e8a526c4830ccd 0x1592527c82d05b6 0x11c1b345658ae6 0x1ca43aa40478416) (w 0x294e22a84a294a3 0x140252ac1dd0f05 0x250a52bc5290792 0x121c2f949439222))) (q (q (w 0x296e22784ff14b3 0x190c4208a45106d 0xf3c2074a458c82 0x4f429184fe94bb) (w 0x1a841a681a91392 0x12d42a64a5f8dba 0x298e290866a94c3 0x29962d384cd0c5d)) (q (w 0x299e23d836708ba 0x29a631782390c65 0x29ae25383a70945 0x196c536c66b108d) (w 0x7fa32dc5070bf6 0xfec055467b8cf6 0xc143344a6f87e6 0x6a44c6849094e3)))) (q (q (q (w 0x424087801294e7 0x29de48f854c94eb 0x4f42838a798352 0x29ee22a8a1f09fa) (w 0x29f628283ed09fd 0x159a53fc0e90351 0xe942ca458b8b16 0x158c2f94a81875e)) (q (w 0x13f403483d89507 0x26540d64a8589fe 0x9741094a878572 0x18cc53486670552) (w 0x2a2e192834c9513 0x10da4c0c9810699 0xd742aa855903c6 0x17ec3104a8d86c2))) (q (q (w 0x2a3e2c685f30b32 0x1542548c9b10a95 0x2a562498a93933e 0x2a5e221843d13c9) (w 0xd9a54cc2190b05 0x28da54dc4db09aa 0x247c2a84a3789a6 0x2a7e0a181a8953b)) (q (w 0x166c25f89170c4d 0x3a425a898e922f 0x840264aa194fe 0x129a026c0b1015a) (w 0x1842084aa3870e 0xb8c3134aa580d2 0x2aa62e685bc954f 0x7fa528ca510e4d))))))) (q (q (q (q (q (q (w 0x10942ee4aab8d62 0x115441b4aad8b3a 0x2abe31c863d1086 0x17da558c6090b55) (w 0x26c42024ab384d6 0x143c3e14ab58aa2 0xae42fd8ab2956f 0x7943c14ab38c4a)) (q (w 0x2aee4ca82b89573 0x1cec55ec59b0af9 0x6a42788490957f 0x1de4353870d1583) (w 0x2b0e395871f0dca 0x1772562ca9d0351 0x263c0d44ac78842 0x1f0a564c0f5131f))) (q (q (w 0x10742a84acb83a2 0x2b3e0e287c2959b 0x2b4639885610af9 0x20ba569c1c90f45) (w 0xcc43e14ad58c96 0x2b5e286850f108e 0x29b6283850d14da 0x1e0a56cc1cb0fc1)) (q (w 0x29442ee4adb8156 0x2b7e31e884695bb 0x10842a74ae18c1a 0x1bbe377835895c7) (w 0x46c0df81350f45 0x4d6210854a8237 0x4f40b18acf0351 0x2b964f98624959f)))) (q (q (q (w 0x1634573c0330b1d 0x18342eb82071562 0x2ba61b085630be6 0x130c2fb82cb0945) (w 0x157c2e24aeb8c12 0x175c494824715db 0x2afa577c83f107a 0x6fc2af81a90d0e)) (q (w 0x54416585590bf2 0x12fc41c833b105e 0x29d43d187e115de 0xda406f8105021a) (w 0x1834243849f0946 0xd8440085fb0906 0x1e8a53ac83f108a 0xa0456a4aef820a))) (q (q (w 0x29d4579c5f715e3 0x20f45214a7595d6 0x8242d4863495d7 0x290a57ac28712aa) (w 0x2bb257bc6090986 0x20f42eb892904b2 0x2be64f9862295db 0x15f439a87790ec2)) (q (w 0x166c12c85c50abe 0x183424f83690bae 0xd8441e85fb0906 0x249c3134afb907e) (w 0x249e41f859b0afa 0x249a364c9250d91 0x249616f84a706d2 0x4c08880950829))))) (q (q (q (q (w 0x1e8c49280c70936 0x20b440084a9098a 0x2bec2f9855f0bee 0x24964f989268937) (w 0x6b257ec49f06d2 0x105c2a4841100f6 0x1a943bc874d0bba 0x2afc2be87290e6a)) (q (w 0x1f8441f85c70b36 0x2bf425f87a301fe 0x127c251836901be 0x2bec2f9855f0936) (w 0x29d441e8af7108a 0x27cc15c449b906e 0x15f439c87530d9a 0x37c41f882d0b36))) (q (q (w 0x1a964a8857c8a93 0xda42a449518b36 0x20e45188a1b093e 0x17dc2af826b0936) (w 0x2bdc4228afb0be6 0x20dc1b0883d14ea 0x15262698a428937 0x1e0a50dc94b15a9)) (q (w 0x286e50d8a75810e 0x17da53aca750025 0xe5420a8ae11436 0x2afe21787829437) (w 0x126e41b849b1435 0x275e2cd842113ad 0x1e8c2e3882d05be 0x20e42fb884515e2)))) (q (q (q (w 0x28c424184c50986 0xd8441e849f0952 0x135c5214a1b907e 0x12a45214af78f46) (w 0x3b40e98a9495f7 0x2bde41e8af715fb 0x1824416842106de 0x182441e8afb107e)) (q (w 0x152441c4afb95e2 0x20f430485f715f6 0x166c21086a48a93 0x2bfe394871295f7) (w 0x2c062e3836f15f5 0x2b842f9855f15f5 0x252a581c5c706de 0x2c0c41a4b05849a))) (q (q (w 0x18345764b03908a 0xdbc576c3610bf6 0x157c4924b079066 0x20cc1b78b070be6) (w 0x2bb45794925907e 0x1524422836f124a 0x20cc1c98a1b106a 0x249641f88370936)) (q (w 0x7942ab852f15bd 0x1d342ee84170f06 0x166c2be87350ef2 0x2b842f9855f0952) (w 0x171c49284b90f46 0x2c0c41c884506de 0xe4c50d88350a92 0x20fc41b849b1066)))))) (q (q (q (q (q (w 0x152631f882e8937 0x2004065801302da 0x149424388470bee 0x126e24d850509fa) (w 0xe4c06383d30025 0x1f82492c49f0946 0x18f441b4a1b867e 0x1834579c84715db)) (q (w 0x13fa581c5b50be6 0x121c58183d5134e 0x16d440085f30bf2 0x242c2ee449b8936) (w 0x269e41f859b123a 0x2c0e39586e31515 0x1772368c6e50da1 0xc42514b07882e))) (q (q (w 0x105c2074b09893e 0x1044016840e9617 0xe240148414961b 0x43c2534b0f9466) (w 0x2bec16f8369105a 0x20e43d1884513ae 0x28c426284c31066 0x20f45848b0f0952)) (q (w 0x254442249d786c2 0x23420a836915ee 0x171c58684170872 0x254641c883f06c2) (w 0x2c042108af71089 0x20b44a8883306de 0x17dc5788839107e 0x17cc2af89d7106a)))) (q (q (q (w 0x171c41f849b0c1a 0x2bc61818ad492a3 0x2bde41e85330cd6 0x25442548a43139d) (w 0x17dc41e8af71072 0x18342f9855f13ae 0x211c41f85c70936 0x17ca4a8c83715da)) (q (w 0x20dc4a885b515c2 0x275e581854c92a3 0x1f82580c3110a91 0x2c044234b1181ea) (w 0x13f429284870bee 0x269a589c9510a0a 0x21144e78b158842 0x2c5e2e385fb0c12))) (q (q (w 0x1d9407a81c314bd 0x58c3b187e10f86 0x27cc143862302d2 0x152252fc801105a) (w 0x20e42cd8a5f0502 0x21144238835162e 0x120c304860d1612 0x296c41985fb0c22)) (q (w 0x16d41e785f30bf2 0x2441f89511626 0x29442a5449b8936 0xc5412749518bba) (w 0x163c166822c94bf 0x175a589c5631562 0xd842518b13040e 0x120c400883d15d2))))) (q (q (q (q (w 0x158c2f9860d0bf2 0xf4c4964b138936 0x16342c78391045a 0x81c12c8ab10b8a) (w 0x1b4415e492d8ac6 0x2c4c49685d69563 0x200441e8ae906c2 0x158c2f9860d0bf2)) (q (w 0xe4c24f449b8936 0x2b43c1492d9612 0x1f82574c07b037e 0xe52589c7830122) (w 0x29d258bc40f161a 0x29d64008411161a 0x2c663c1809115b1 0x2b7a58dc2e90c6d))) (q (q (w 0x2c7e1b38b1d8b9a 0x93a590c83d0936 0x1552591c063160a 0x19c52f4b258992) (w 0x2c8427e883694bf 0x126c1b383f907de 0x10844a8449b907a 0x2c9e23e8a429643)) (q (w 0x20f458e836708f2 0x28642474b298936 0x2866210836f0bba 0x154416980df0235) (w 0x1c4439286270922 0x17743a887530ece 0x20cc58b84170237 0x11e441a89cf1432)))) (q (q (q (w 0x2c741b3844b08fe 0x20f459488450b36 0x20fc24d843b0b8e 0x11e45754b1d9072) (w 0x1812575c49b08fa 0x158449489270532 0x104c398875b06d2 0x1e0c376808d0e3a)) (q (w 0x105c212842306b2 0x20fc41d87ff1062 0xf4c009863d0236 0x273c2cd8a191066) (w 0x177c4008aeb108a 0x119421d85c70b5a 0x20d423c847f08a6 0x20f41f783670896))) (q (q (w 0x20e458e883f0936 0x154457484088237 0x1de43b2871f0dfa 0x1084247870d0e1e) (w 0x2bae07a81a895d3 0x1b9439d86a71532 0x153c393872b0e52 0x1f0c00a8519038a)) (q (w 0x5a40b180130fc2 0x158431f882f02da 0x1bb438e87310d76 0x2ba425884ab06b2) (w 0x2c5c419842106de 0x20ec40087ff1062 0x116c21d85ad0bbe 0xf7422a8835107e)))))))) (q (q (q (q (q (q (q (w 0x140409e83fd07ea 0x173442383f907de 0x46c41b844f06ce 0x46e41c883d0936) (w 0xd9c1fc83f50aa9 0x2a6622584c90d4f 0x2ba61b38a37164d 0x5a409e8a7f0fc1)) (q (w 0x18fc41b882f0a02 0x1c3c3b286a10c7a 0x2c5c419836f091e 0x6fc25484dd0f46) (w 0xfd4423855b0aaa 0x2ba41f785cd07f2 0x46c54c88350876 0x1c3e41f883d0936))) (q (q (w 0x138a54cc761154d 0x7943d14aa79572 0x1cb43b686e695d3 0x18042b086e786b2) (w 0x177448e857d083e 0x1ca43a687610e76 0x123c38687130ef2 0x1e8a389c36f0b36)) (q (w 0x12e42ab8b1d9572 0x2c5c41987130952 0xfd44238aaf106a 0xf741f785cd07f2) (w 0x177c41d87ff1062 0x126c21d85c70b5a 0x20fc38788450236 0x11e423d85548e27)))) (q (q (q (w 0x46c389883d06ce 0x12dc3734b278936 0x1a9424783bd0ac2 0x2afc419836f080a) (w 0x1d4c3bc87110df6 0x105c2ee87510e9a 0x112c41b8835164e 0x1c4c1b38465089e)) (q (w 0x20ec3ff88310b36 0x171c2d685df107a 0x211408d849b0876 0x1d6a08dc83f0e1e) (w 0xd6430286ed0e3a 0x1c8c4c584908e1f 0x2c9e15f86328e27 0x168c2c782310c6d))) (q (q (w 0xd9c2e882129653 0x17d2595c47d0c16 0x16645904b2d857e 0x168c111858e9643) (w 0x182c13d85f4965f 0x11ec544866a9663 0x1734303836708f2 0x116c4d585009513)) (q (w 0x1714112863d106e 0x168c1f783f90b1e 0x181c5958367108e 0x126c41e880108fa) (w 0x14024d5c11b0ac6 0xfe42e885c514be 0x158c227836707de 0x18f42fa883714bf))))) (q (q (q (q (w 0x211c08d85631356 0x200441e849b1512 0x1ba637483589357 0x2a261118b05050d) (w 0xe4258fc83d163d 0x163c019801307a6 0x9642d585c50b1a 0xe2c1164b2b840e)) (q (w 0x84c2c6858f04f6 0xe2c5444b338b56 0x8242b1858d0b1e 0x105c38f854a9513) (w 0x123c3868a750ef2 0x2a2411a859706d2 0x171441e88011666 0xcc1c84a758ac6))) (q (q (w 0x2cde2c68b358b1e 0x10844a88b398b32 0xe2c2cb4b3b9066 0xf4c0098225167b) (w 0x2cec5998a75167f 0x273c41a843b0b8e 0x112c595847d0bea 0x26ac24d8b1f08a6)) (q (w 0x200441e811b0ac6 0x1c7c0df855094eb 0x1743bc84170332 0x4c386841100ce) (w 0xda41c5848f1646 0x171454482350b2e 0x158c5998b3f0ac6 0x1d4c388848e9513)))) (q (q (q (w 0x17742cb875106d2 0x2cdc2cc85ab046a 0x1f0c54488330842 0x17d45958a750a1e) (w 0x11f423d8835139e 0x2c7c229844b08fe 0x10ec2e3883d1002 0x26ac08d85630936)) (q (w 0x163449885968ea3 0x29d62cc85dc9263 0x4c3108b0d1671 0x14042fa80670bf6) (w 0xfe422d845514be 0xd9c1f785c507ea 0x1de43b08563089e 0x20d44e7848f0e1a))) (q (q (w 0x20043a8883708aa 0xda4422849b0876 0x46c2b189ab1262 0x125c3534751907a) (w 0x1a9e24d883d0896 0x2cac2fa8af70bad 0x2c7c1b0845308fa 0x20e4353849b1002)) (q (w 0x20f42b189310ea2 0x2b9a353c9ab0236 0x19c10480130b56 0x17d42e285010c3a) (w 0x297c1f785cd07f2 0x20dc227845b06ce 0x20044d589310d4e 0x46c2b1849b107a)))))) (q (q (q (q (q (w 0x126e25c8b1c8237 0x2b7a353c9c90699 0x181c33347518c0e 0x17041268ad49357) (w 0x2a2656987e094bf 0x200400989e101f2 0x19a457885f693c3 0x46c31e88470c0e)) (q (w 0x1704189854895a7 0xf2427e899b108e 0x46c569883714fa 0x2c5a569c83d06ce) (w 0x2c5a47dc3c711f6 0xd9c2158ae7878e 0x2c7619f882e95ef 0x2c7e1e4851f09f9))) (q (q (w 0x2b42591c63d106e 0x2a5c33e859d0e3a 0xf042218019000a 0x23b4204848f0926) (w 0x1de439d86fb0e1a 0x152c393871f0e52 0x15221e0c42106de 0x78c3c144438676)) (q (w 0x1c3621887828b3b 0x17da54bc4a90aaa 0x15f2568c60b04f6 0x3a43d14b2b8abe) (w 0x152a59cc4931667 0x187259dc493133e 0x32c12785f7041a 0x29f4033801302d6)))) (q (q (q (w 0x2c3c2e0863d106e 0xd9c08d8801078e 0xd6259fc64f107a 0x1c741b686ed8dda) (w 0x7fc2af86b10afa 0x17ec30086030be6 0x1ca43b4873b123a 0x10842cd854b0e4e)) (q (w 0x20dc1e484fc86db 0x12a41b685070a1a 0x20e459f8833125a 0x20fc41d87ff1062) (w 0x211441e836707ba 0xb8c3d1460395a6 0x17ec2af85f28d63 0x17e4153861c8e4f))) (q (q (w 0x2c8c3014b3f8be6 0xdb2301c83d06ce 0x2c5c41c8833139e 0x13f428383f30a3e) (w 0x180c31e88370792 0x20fc41d87ff1062 0x211441e836707ba 0x17ec57c436d95a6)) (q (w 0x2b5458285f70676 0x180e39a87790ec2 0x10a403180ff0141 0x129c207841509ca) (w 0x180c2be8369093e 0x2c3c2e085bd0abe 0x20f41b3811b078e 0x13ac47640a1908a))))) (q (q (q (q (w 0x1c7c37e84eb8a96 0x1cd439b87790eca 0x1d0c2e546038842 0x1cb42fd876d162a) (w 0x20c42af85610be6 0x16b42ef883b0ffe 0x166c301857c8b97 0x1c7c48d4735907e)) (q (w 0x4c1e68a5e8e87 0xda4253810301f2 0x12a427285cb0e6a 0x20e40508833125a) (w 0xd9c1ee811b1002 0x2b4c422859b107a 0x93a050c36d107e 0xffc208830500b6))) (q (q (w 0xf1c21385c113a2 0xb8c0e6834c80b7 0x20bc19887c314bf 0x1d8c3b286dd0c96) (w 0x12a426586210f46 0x17ec18c805b125a 0x28429986670cda 0x20f41b3811b1002)) (q (w 0x20fc56988450b36 0x281202dc36d108e 0x172c39a40a18792 0x273c47d883306de) (w 0x20dc42283dd107e 0x20f442380a1106a 0x17e418485be8b97 0x20bc54b89290abe)))) (q (q (q (w 0x19b41b785fb0c96 0x2bdc29988330cce 0x16c41a85cb1072 0xdb442380a1106e) (w 0x20f41b3883f0236 0x1d1202dcad3108a 0x1d0c2ee84bd0976 0x166c41d88310e9a)) (q (w 0xdb648a86208143 0x1e8a2e5c9f30699 0x12a425f84a301f2 0x1d0e4d8854e8e6b) (w 0x290c24089ab15bd 0x16c08d8609107a 0x23ee0b685048ec7 0xb1c492801315ea))) (q (q (w 0x128c5848633018e 0x2c9c57a49258986 0x13f418780cb0902 0x13fa54bc5c10a0a) (w 0x2bd62408ad39602 0x3d457bca1b105d 0x1d4c36682b90c7e 0xafc2be882d0e72)) (q (w 0x18bc319859905a6 0x26aa39cc26b15ea 0xdbc39c47538a4a 0x20d454b83cf1066) (w 0x20fc41e8801124a 0x1d8c41b8753108e 0x17cc2af85f70236 0x23b239cc05b0c12))))))) (q (q (q (q (q (q (w 0x3d415c47539522 0x2496570805a8ec7 0x248647689211239 0x24b441a89cf06de) (w 0x13f41dd83cf1066 0x1ce44228925106e 0x121c24185fb107e 0x13f4576492580b6)) (q (w 0x155424f892d081a 0xb8c4e489809523 0x10dc0f287a30972 0x6fc2aa8361151a) (w 0x2a2c3e14a978ab2 0x20d455f8a9695c3 0x249441c85551522 0x120c2fd8739108a))) (q (q (w 0x16c3068847090e 0x18f45698836924b 0x120433388470bee 0x2a4608d892500b6) (w 0x19a254bc0d90911 0x46c31e884715e2 0x5ba569c9250bee 0xf540c081b30622)) (q (w 0x13f42ac84ff0182 0x24a20d9c51d0912 0x166c21086a50ca2 0x20fc422836f107e) (w 0x6cc41c89cf106a 0xd0c10682868367 0x19c065816f049e 0x149c2e08505061e)))) (q (q (q (w 0x199a328c92f079e 0x6cc42389298a4a 0x20dc3288833125a 0x46c4008a9115a6) (w 0x157c2fb873900b6 0xf5a02dc9250be6 0x6ce2df85bd00d6 0x2bba328cabd107d)) (q (w 0x104239cc9f305c6 0x26fc39b49259632 0x199a39bc65111da 0x2a4630689bf8a5e) (w 0x2b4e2ad84810ab9 0x20cc1b784210ea5 0x13fc1dd83cf0a0e 0x14cc33347538a0a))) (q (q (w 0x2bc61b788ec95df 0x2c2410385ab166d 0x32c18a8013049e 0xc5603583d709fe) (w 0xa0c10385ab148d 0xe2c4a58013049e 0x18244988315148f 0x17cc1b08483090e)) (q (w 0x93a18ac06b0bf2 0xc5257ac30904aa 0x2cda18ac83d1002 0x2cfc59285550c52) (w 0xfb41e383eb0cda 0x17cc41e831506ce 0x17e42de806b15ea 0x46c02d89ad0ac6))))) (q (q (q (q (w 0x166431043159002 0x2be64228b37139e 0x128c58480c70025 0x1bec3bc876115f2) (w 0xeec400883311da 0x291c41e893106d2 0x1ac41e88011262 0x2c061c3849e948f)) (q (w 0x26b42418609148d 0x16f42f985f90bf6 0x20e402d811b0ac6 0x67c55b4a47862a) (w 0x1cd406580c10a96 0x1d8457c838d0026 0x23b437d87790e3e 0x2004422893106d2))) (q (q (w 0x1d444198421107a 0x17e457a85f30bf6 0xf1c1f888371002 0x291c1b383c907da) (w 0xeec41e83151072 0x26b42b185bd00d6 0x123a02dc11b00b6 0x2afc2aa43159326)) (q (w 0x11f45778af287e3 0x16c08d883d06ce 0x15960fe85648df7 0x8b2146c1fb0519) (w 0x15e430c422d83ee 0x15a60fe85688c33 0x93a145c1fb0515 0x7e4129424f83f2)))) (q (q (q (w 0x9460fc825084a7 0xa3a117c1f7045d 0x7ec144428f83f6 0xa1e0fd82868513) (w 0x175230ec5790c39 0x15d42d445d58aee 0x16ae2ba85aa8b53 0x25522ebc5770bad)) (q (w 0x25404f475183f6 0x27e2438662812b 0x902331c1fb15e9 0x15c430241f183e2) (w 0xde61a783788483 0x167a1e1c3510785 0x7cc13c459f8ada 0x8660f7821884f3))) (q (q (w 0x86a223c353088d 0xd3c1bb421b83de 0x15860fa856086ef 0x196a226c0f90899) (w 0x7e44b346058632 0x1de62988a8c8cb7 0x299a400c4b515f9 0x19f400249558416)) (q (w 0x19fe33f80048cfb 0x1233bc6770009 0x1aa40ff40058cf2 0x1aa635581fe8cf3) (w 0x7fa355c6ad03fd 0x1b1c14f41ff8d5e 0xd663758358853f 0x1932356c7710c99)))))) (q (q (q (q (q (w 0x1ddc34d464d8ee6 0x1a4e3b286928d37 0x1a5214fc765053d 0x1b9434b46958e52) (w 0x1abe3b6872c8d2f 0x1ad2363c76d0de1 0x1dbc35446b58eda 0x1b963af872e8d53)) (q (w 0x19da35cc75f0d71 0x1d7c35546778ebe 0x1ba63af86e88d57 0x7fa002c74b0009) (w 0x1d2c1ac41ff8e96 0x1a3638e868c86b3 0x1bda347c71d0d1d 0x1c7438446eb8e3a))) (q (q (w 0x19f638e867c8de3 0x1af2376c71d0dd9 0x1b5c33f46bd8dae 0x7de0fb80128cff) (w 0x4a102c2050025 0x7e400941fd83fa 0x7ee0fd801283f3 0x4a101c2030025)) (q (w 0x1f7c00946d79016 0x1c2641180128def 0x4a38ec7c10025 0x207c0094729904e) (w 0x4e3c080128e5b 0x84a005c00b0425 0x44109400f801e 0x15ac1aa85608023)))) (q (q (q (w 0x15862b985688427 0x2a8204fc579013d 0x26e42be45698392 0xd9c22786fa8e5f) (w 0x2b7a37dc83d00b6 0x1d2e08d883d15de 0x20bc42383050cd9 0x16fc1f6864b0c7a)) (q (w 0x46c3a585eb0b7a 0x1bb23a5c05b0df6 0x20da256c4b7095a 0xc5448e44b78e96) (w 0x95c38683fe862b 0x14040338313049e 0x12dc1e485c10a3e 0x117225bc6fb0236))) (q (q (w 0x1bee06781fb071a 0x12dc3a5c6471081 0xb0e16187508ebf 0x21043b2c647106d) (w 0xd261a486228edb 0x7ea3b7c63b108d 0x1f823b8c00f0016 0xc741a6477394aa)) (q (w 0x117406785f48eef 0x1f0604a84128f03 0x3b43f083431059 0x19f436247df81d2) (w 0x18944c984909017 0x208e324882e903f 0xae2413c3c5162d 0x51457549678da2))))) (q (q (q (q (w 0x291e23d8a589327 0x29662fa847d0bf1 0xf6a533c1ab0fc1 0x2a36209840f00ca) (w 0x1d92550c51d0ed9 0x2a844208401150a 0x2ade25b883d06ce 0x19ac57ac25d0ba9)) (q (w 0x211c4dfc9bf15f3 0x20f41b38aa10c7a 0x208c4204afd896e 0x2bf441b84ff0622) (w 0x20f41b38aa10bee 0x120c1f84311896e 0x2a8455b88330622 0xc4625b883d06ce))) (q (q (w 0xd9c188844f0ed9 0x24c2188c4b7107a 0x112c58043f186d2 0x2a8633f87328edb) (w 0x10c455bc1e30ab5 0x2c4e54afd8a6a 0x17da591c00f0022 0x1652593c26b0876)) (q (w 0x2d0e2cc8b41842a 0x2a9a386c70d0621 0x147c2aa855b06c2 0xc443af88370e1a) (w 0x42408789ca954f 0x1dbe3b78840968b 0x26025a3c38d1395 0x2bbc33685fb0632)))) (q (q (q (w 0x13f417183ef0ede 0x2a9c26584550f46 0x156c2aa81bf0952 0x20dc28f84b7107a) (w 0x1c3442283110ebe 0x1f0c0ac87e08e1b 0x13fa553c1cd038e 0x12445a4c13d0876)) (q (w 0x11541f584fc9697 0x29ca5a6c51f164a 0x4f43b98b4f81d2 0x12a426e87a3037e) (w 0x14042ad85550876 0x26ac1f783f509fa 0x1c345a688350ede 0x12dc3af88370a3e))) (q (q (w 0x116c04a43118622 0x1c363218836896f 0xd9c18888430a3a 0xda4202475f907a) (w 0x1a9e37186a68edf 0xd3240fc0ed103d 0x24ec2024b4d91ee 0xcec417493b8bba)) (q (w 0x2d4e321884296a3 0x6a43f04b558622 0x2d66198866a96af 0x175a3b7c76f093d) (w 0x2d762e28b5b84b2 0x3b42484b5f8b7a 0x2d8e2e385dc96c3 0xb7c40f4b658cce))))))))) (q (q (q (q (q (q (q (q (w 0xd345018624903f 0x2644371876116cf 0x1944e54b698e2a 0x1f840b4850096d7) (w 0x2c2406289ca96db 0x13fc0348b6f8946 0x2dce2248b7189fa 0x2dd63af883d06ce)) (q (w 0x2d3c35085e31245 0x2da4353492394fe 0x13fc21d84910e2a 0x3a41718923027a) (w 0x7740f287e10f46 0x20f41b384370ef2 0x126c0df83111086 0x15642aa8b75106a))) (q (q (w 0x1d7c2aa8abf0ebe 0x2a9458689ca8937 0x126c42246a789f6 0x20ba24dcb55106e) (w 0x248c3f081690c8a 0x13fc09e82e3154e 0x135441a87a30952 0x20dc24d84c108f2)) (q (w 0x1d7c41e836716aa 0x126e1888843108a 0x282650481031395 0x2a9e0b381651395) (w 0x184c55fcaf90ccd 0x173c1548b2296ab 0x29a431986670cd6 0x13fa5bac83d0c26)))) (q (q (q (w 0x18e44214b77827a 0x2dd4423831116f3 0xd9c3af849b09a6 0x1904420449b907a) (w 0xc44421849b0ebf 0x2dee30986668937 0x10ec5bec3bb09f9 0x2d7e1e78b5e96ff)) (q (w 0x210a5c0c36f0af9 0xabc30c4b838e1a 0x2e1e01684a6970b 0x2e163338b850cd9) (w 0x19b2591c83d1645 0x24c25c4c50715ae 0x26b42b1824d168e 0x16c22c811b107a))) (q (q (w 0x2e2e00e8378968f 0x128a5c6c07f13c9 0x14ec1b34b8f81fe 0x112c54b4b918a72) (w 0x12045264a978c1a 0x1e8a5c9cb85149b 0x74c1a64b9583a6 0x127c0648460972f)) (q (w 0xe042c64b99894a 0x101c5c584049737 0x2e762b18b3e9717 0xdc424980190815) (w 0x2e7e2b185bc86e3 0xeec1ad83f111d9 0x10042b185bd0366 0x189c14c824087e3))))) (q (q (q (q (w 0x183422585f29743 0x2e865d086209747 0x9ec5d2c60f0be9 0xf941f08404974f) (w 0x15c00c867e9753 0x111a5d5c409080a 0x2eb624784930172 0x2e42238bab0e15)) (q (w 0xf6205cc48f0926 0xe5c1ac4baf87de 0x2eb421d870700b6 0x210c418883b091e) (w 0xd9c227805a86b3 0xe144e54707907a 0x2ec6487845b175b 0x146e374871b0a35))) (q (q (w 0xf541e4891116dd 0x1ba641e84fd09fe 0xe3438dc103094d 0x101402b83c29767) (w 0x40c5444bb58812 0x2d5a4f0c9e10216 0x1d12544c0df01fe 0x2ede2ee83e987d2)) (q (w 0x20ec2d68bb98b36 0x2dc25ddc8451062 0x1a043a04b7188aa 0x2ef61e487068e83) (w 0x17403180a90f05 0xe142a689cb037e 0x46c39183ab074a 0x123c5cf85c51316)))) (q (q (q (w 0x158c21d845b09ea 0x5842a0405d86d2 0x258c2a64bbf943e 0xd7402d4bc1869a) (w 0x127a5e1c83d173a 0x16c1c0890f0766 0xd6c1ae8bbe978b 0x2efe22a805b07aa)) (q (w 0x266a504ca090941 0x20f424f86e90702 0x23b44cd8b7c8dd3 0x2df624f83690702) (w 0x19fa5e3c161143d 0x1a2437781ab00fa 0x2ad439580f106d6 0x71400a8551158a))) (q (q (w 0x1f844e585130a2e 0x58c0b4816b0f86 0x13fc1dd83d5027a 0x20c441d850709fa) (w 0x5b45224bc98ffe 0x2d42522c645105e 0x2d044a64b518c8a 0x189431385e50b32)) (q (w 0x2d445a0c82d13e6 0x1c8c482872b0da2 0x19144178bc90a96 0x2d4632088410842) (w 0x14144cd816b1759 0xda447683bb09fa 0x1c7c4d78a4516a2 0x211c41e8bc90a96)))))) (q (q (q (q (q (w 0x1084322882f0c72 0x1f825a8c6411082 0x2eb64b0833f1236 0xf542804bcb8ed2) (w 0xcec5a04bcd82da 0x210c322882f108a 0xeec2838b6c979f 0x1c8c476854b1236)) (q (w 0x123c388898b0dfe 0x2eb43678bcf06d2 0x10845a8843b1796 0x20bc4228835139e) (w 0x24725a8c8430c8a 0x2644482848f0bc6 0x19422f1c71f0e46 0xc5438885e11256))) (q (q (w 0x152c5e4843b091e 0x20fc1b784210bc6 0x273c41a884516a2 0x19044208645105e) (w 0x2eac37c45e39086 0x1b8432a834c96a3 0x2f2c5d681cb0c4a 0xcec19f89f30fc2)) (q (w 0x175a5b6c63f105e 0x171408d825906b6 0x211a5d6c563173e 0x10844e7884516da) (w 0x2f261c2859696db 0xf5414389cb0592 0x13f42f980cb054e 0x158c02d85f909fe)))) (q (q (q (w 0x18842fd85f49797 0x243c2cb85990592 0x2644482848f06d2 0x1f8448d871f0e46) (w 0x6f2164c5630686 0x1e0c07d81590112 0x74c0e887a30f86 0x243a5e7c7e1037e)) (q (w 0xda43138bd18b32 0x2da4391848f120a 0xb244f98bcf0aa2 0x2f4c0d1834697a7) (w 0xb265e5843b0592 0xf5428080670b89 0x116c16489cb17a7 0x2f22164c5631796))) (q (q (w 0x158c14189cb0456 0x17741b48bd09793 0x1c944c88685091e 0x10841644bcb8e3e) (w 0xda421d8a8e8593 0x1c8c2498491120a 0x72c48d8b6901ea 0x20b419f89f30fc2)) (q (w 0xb24547c5630676 0x20d44228b6d0842 0x2eb2164c5e3139e 0x163a5b6cbc309ea) (w 0x8b25e1c5970752 0xa1c1278009040e 0x26b41ea8bc9061e 0x17cc153865f173e))))) (q (q (q (q (w 0x20f44cd8bc30bf2 0x171c5904bc98ac6 0x13d402e8b9f121e 0xb242838b6d1792) (w 0x1762f189cf106a 0xfbc164c3070cd9 0x100427f84fd150a 0x1924417863b108e)) (q (w 0x27ca183c05d1082 0xcec4164b218676 0x27cc0e58b6896db 0xcfc3f080f50922) (w 0x20d4422833b105a 0x20bc31d8847139e 0x17421d88410c92 0x29dc5754307860e))) (q (q (w 0x4f40b487e1038a 0x86c13c82bc94ef 0x111c235862505b2 0x19f438586c30d76) (w 0xdc409f867f000a 0x264448281a90922 0x1c8c34486d1135e 0x3d42a6872b0e3e)) (q (w 0x13c19f87e1038a 0x29dc28283bb07b2 0x1ffc418833b105a 0x273c41a88450802) (w 0x178c2bd85df09ce 0x14a42838649105e 0x211c183852d0f86 0x1602e88410c76)))) (q (q (q (w 0x3d4027c7130a99 0x20b419f87e103a2 0x1f0c002843b0676 0x20bc18385070a5a) (w 0x210431d8649108e 0x164e7883500ba 0x248202ec4211569 0xeec41f87370e4e)) (q (w 0x20fc1b784fd108a 0x20d44e785e3000a 0x964035825085b3 0x1aee1dd8af0860f) (w 0x2e4247846b1239 0x1c8c4d78991120a 0xdbc210854b0e3e 0x110e221884688d7))) (q (q (w 0xb64361c50708d5 0x273c42287ff1062 0x20fc2f185df09ce 0x140216cc835000a) (w 0x1bac5da46bb8d76 0x84c5d487138e62 0x20c4328842108d6 0x1bfc2ef84e70ffe)) (q (w 0x10ec24787111256 0x1aea235c83f06de 0x279235dc7110dfe 0x144c20e872780fa) (w 0x15342a881ab1752 0x5456781c501e2 0x5a44e587c30fc2 0x1aec09e816d02c6))))))) (q (q (q (q (q (q (w 0x20ec2358649105e 0x1a2422d87ff1062 0x1c8c38886ff0e2a 0xdbc21d848f1316) (w 0xb642f18845107e 0x1b0c41a8005139e 0x178c2ef8005107e 0x21143ff883109ce)) (q (w 0x2e82002c9cf106a 0x13a421e854b122a 0x152a16cc63d0c86 0x171c391866f15ae) (w 0xc5450c898b0bf6 0x1abc3ac82d9091e 0x166c301857d0426 0x1084547883f06de))) (q (q (w 0x190c421864b105e 0x191c420863d108e 0x1c8c27542d9906e 0x123c388898b0dfe) (w 0x1416c8844862b 0x17ca16cc835139e 0xfc62b183f10cbe 0x20fc1e083bd15e1)) (q (w 0x152c38f89af07e2 0x20c441d883d0842 0x210c4e788350ffe 0x210431e88470c86) (w 0x141c00288370c8e 0xfb40d943c185b2 0x2f2a1f8c563173e 0xdbc41f83f10b8e)))) (q (q (q (w 0x10ec210854b062a 0x273c41a84010782 0x191c42086431086 0xb642838005106e) (w 0xda406f84a6800b 0x1f840e28ab5158a 0x58c0b483bb0f86 0xb6627f84fd027a)) (q (w 0x1c8c36889051681 0xcfc3f0891b0e56 0xf06322882f0676 0x2b2c2a8446b871a) (w 0x1d5433589610662 0x171c58a85dd0bf6 0x20fc2cd8421170a 0x1ad410c44eb908a))) (q (q (w 0x272c23584ea8bc7 0x211416c84570892 0x19144178bcd0842 0x18e442386411082) (w 0x153a235c0051086 0x26bc392874d1776 0x12841b484050dfe 0x1f844e581c50206)) (q (w 0x5ac1dd883f0f86 0x13f4374816302d2 0x211c5e6842109fe 0x180e1c684a489d7) (w 0x17341b383830949 0x12a431c8847107a 0x19144178bcd1396 0x2e1442186411082))))) (q (q (q (q (w 0x115c22489cb0206 0x12ec25f87a309d6 0x2f3423584a9097a 0x1904423882f1082) (w 0x211442186390c8a 0x2b143f0446b800a 0x27844e584210216 0xe9c25380df018a)) (q (w 0x12a4324884100b6 0x108416c44eb827a 0x20bc22a8b710952 0x13fc27e806909d6) (w 0x14235845516e2 0x23ac1ab8ba085b3 0xa6434087490eba 0x1c8c482891d0c4e))) (q (q (w 0x11ae2cd854b12a2 0x714275c6cb0351 0x37c07f87e10286 0x12a425f84a30f46) (w 0x20fc3e1842108d6 0x210422a8bc90a5a 0x18fc3248843108e 0x141c3ff883b0c8a)) (q (w 0x1ad416e82188d77 0x19442bf83730cf2 0x166c2f085ff0c4e 0x20ec1e0883f123a) (w 0x24721e0c4210ffe 0xe04328883f0bc2 0x23d448283c106d2 0xf062a5871f0e46)))) (q (q (q (w 0x20f450445e18842 0xe0c39a89ca8bff 0x12a425f87a30bfe 0xf022f0ca450bc2) (w 0xf0621088430a0e 0xc5c368826b0571 0x17042a786650e56 0x1ce4126882d03a2)) (q (w 0x12944e580df020a 0x17fe283883d1286 0x9342cd8b630b85 0xe044e5883f0ace) (w 0x1c9434285ff0706 0x12fc3d181d10a9e 0x13d427b83c10952 0x1f0c21085e108ae))) (q (q (w 0x21044cd85290a5a 0x210c31c8641108e 0x1aec4178507107a 0xf06422800505b2) (w 0xa0441682df0571 0xb7c48b45e184d6 0x129c26789e10f46 0xeec39b8369093e)) (q (w 0x15042af8163143e 0xd6c1ae883f167e 0x210402d8bc5177e 0x211c221863b105a) (w 0x11542a18845107a 0x154c5b644438842 0x1b442f085f70bf6 0x152c3d1872b039e)))))) (q (q (q (q (q (w 0x129c25484cf01be 0x154e2108507093e 0x25442d885af0e6d 0x10843ff883b08d6) (w 0x21022d8c83f0b36 0xf5439b893b0b5e 0x272c0b68a1f0776 0x20fc2cd85b10e6a)) (q (w 0x154c1b483830702 0x193c4cd852d0f86 0x177c22a84210886 0x141c35d882f0782) (w 0x14422883d05b2 0x1d6c4828ba085b3 0x14245dc86ed0e9e 0xf062cd846b0a16))) (q (q (w 0x24ec10983bd0dcd 0x110e210859b15f6 0x27cc0e289090699 0x17ec18c83310f86) (w 0x171c2a9c6670cda 0x2e3c08287e10886 0x127c25187a306d2 0xf0425484bb097e)) (q (w 0xe5c41f859b0842 0x20c441d805b178a 0x210442388370ffe 0x2e2423545e19086) (w 0x191c32187ff1076 0x18f4423864b105e 0x154c3f045ff8842 0x110a35ac0ff020a)))) (q (q (q (w 0x1ad4252836911d6 0x12fc37687a30e8e 0x17fc25484bd0976 0xd9c41f83dd0b36) (w 0x20ec41e8b470236 0x142f0844b1062 0x211c3238841108a 0x20bc32188430c7a)) (q (w 0x17fe16c88370c96 0x183c35ac27d0be9 0x6cc2d285cf1646 0xd6c2b18381121e) (w 0x188c302854e8b4b 0x1b8c39c81cb069a 0x24143aa89610eae 0x151c54446058e9e))) (q (q (w 0xcc40ce46bb89de 0x1f0c3c1815f00da 0x1aec2a781bf03a2 0x1d5c3aa868912c2) (w 0x192c41785c70bba 0x1f842a9863d108e 0x250c07f81051396 0x192c417883d094a)) (q (w 0x210c22c863d108e 0x1e8c25488370c86 0x17ac0d94553897e 0xda422185c70cce) (w 0x166c1e084bb0aa6 0xd6c1cb85a5107e 0x20ec2f084210bfe 0x211420087ff1062))))) (q (q (q (q (w 0x210c325882f000a 0x210431e88470c86 0xf0616c88370c8e 0x5140e2869d1511) (w 0x1e8c07f87e10142 0x12a425f87c3094a 0xd9c23583dd0a76 0x16c5a3844b107e)) (q (w 0x21143ff883b107a 0x141c4218841108e 0x6cc3028b628143 0x9340af83170be2) (w 0x3fc4a187e11396 0x127c25287a308b2 0x166c23584a9097e 0x169429e883f0662))) (q (q (w 0x20f4050835b06ba 0x20dc42287ff1076 0x210c42388410a0e 0x1d1c47540a18a86) (w 0xf743a284428aa7 0x16c41b384bd0976 0x16c5a3844b107e 0x2114418883b107a)) (q (w 0x2104325882f0c7a 0x178632188430c8e 0xc5c33485ed0365 0x17fe198824d02be) (w 0x17fc4e584590e69 0x16c425d84430b8e 0x16941c1853d107e 0x17841ad835d072e)))) (q (q (q (w 0x20ec21080a106d2 0x150c42284011062 0x18f4423864b105e 0x190c42186471082) (w 0x141c00282d9106e 0x3e44e540058782 0x33422f40a18206 0xf2458f82d98a02)) (q (w 0x1e0a1e0c3610a3e 0x16c62aa84438866 0x178625484db1671 0x17fe1eb800d08b9) (w 0x297a302c43b091d 0x2ba435dc7c31392 0x243c41f46c38f06 0x1ba622183108d97))) (q (q (w 0x2e72361c59d0d85 0x1cd641e8bad09ea 0x1e8c3b586e30d75 0x1aee25484db0c4e) (w 0x110c2ae84db0d62 0x148c39a883f0b36 0xc441ae88451496 0x20f45d88b9c8d63)) (q (w 0x2644302473786ba 0x189c0b1876109fe 0x136c3d182e30d76 0x1ac441b46058952) (w 0x210c31d88410c7a 0x1441c88470c72 0x1ba41d985548d63 0x16c235dc3110e6e)))))))) (q (q (q (q (q (q (q (w 0x20fc1b7859b0c0a 0x210c18888350d76 0x20e45e688450c72 0x210431f882f000a) (w 0x211c31e88370c76 0x106c2e485dc8c0b 0xd64300891c8d77 0x84c39886bb095a)) (q (w 0x20fc1b7859b0ca2 0x241434286050e6a 0x1b7436f899111ea 0x20c441d86c30db2) (w 0x18f441b8835108a 0xc441ae863b1082 0x20e442386391086 0x2e62256c6b1000a))) (q (q (w 0x211a300c35d074a 0x2dc4576460596f2 0x181418884c7108e 0x1cd60028839095a) (w 0x194239bc16d16dd 0x127c2af83690702 0x211441e8455167e 0x167429f473986ba)) (q (w 0x1b0c36c88f50e72 0xd7426387350d62 0x2114302831106b6 0x12b60028839095a) (w 0x126c1fa83611709 0x1c322ceca4b0ab6 0x12b42ce86b18a42 0x167642180051072)))) (q (q (q (w 0x12b45c285cd0ebd 0x20e424d83611086 0x16c441c46c3800a 0x248a39ac6c3000a) (w 0x2da43b980e91696 0x1e8c25681bf05c6 0x1441c86c309b6 0x21142ce87350952)) (q (w 0x210c38688351086 0x167426385b08b3b 0x1ac400288390d86 0x210c0028839095a) (w 0x136c59984908b3b 0x3ac10c46b18952 0x124c2c086bd01da 0x84c4c888f50e66))) (q (q (w 0xb8c31389270ec2 0x20fc1b7883f0b36 0xecc41a87a3121e 0x12a426384db074e) (w 0x191c42086e90aba 0x148441b85df108a 0x20e42ce83111496 0x1172075c4ad000a)) (q (w 0x197c2f985f5050a 0x2c8a35ec3f10ac6 0x280c1a646c3865e 0x16742d883108dd3) (w 0x20e2386c0051072 0x1cd607580051572 0xdbc2f089911531 0x12a452a87e10b36))))) (q (q (q (q (w 0x131c41a884501d6 0xc4438684db0f46 0x178600288390b3a 0x1ac419d89f316d1) (w 0x6fc1ad8a850876 0xc4426388350952 0x2104324882f0eca 0x1f842f0883f121e)) (q (w 0x1c341d383b314aa 0xc4425688450802 0x3ac00288390b3a 0x20e452a80ea8bc3) (w 0x1af441f46b1800a 0x1a844c5849306de 0x1e8c25c80e914fe 0x2114200848b0e6a))) (q (q (w 0x6fc2ce831106ba 0x20bc323884101d6 0x1ac43f081450c96 0x148441b85370f86) (w 0x12b400288390bc2 0x1c36340875c8d7b 0xa4423787358482 0xae43118627069a)) (q (w 0x1a7434189050db2 0xb8c07381a90d42 0x39403e89e68e73 0x6a40d5832101c2) (w 0x3963718689069a 0x100c37685530bb9 0x157c2798651077a 0x11bc2fb85f50876)))) (q (q (q (w 0x1dac31186270bf6 0x39438c873d0eae 0xb8c39c882d0502 0x193c3ff88311076) (w 0x141c0df83970bbe 0x1f0c0a28ab90f46 0x166c35887e10a6e 0x20d42d2883f01d6)) (q (w 0xc4432388410d7a 0x148441b864b105e 0x167400288390bc2 0x164228401095a) (w 0x396295852706cd 0x149c07285a10c35 0x3ae41e81d10f86 0x16f42e283f916b5))) (q (q (w 0x100e0858602877b 0x2ed4256c6f31345 0x12c41b783e10aa7 0x1676236842115e2) (w 0x163c2c680330459 0x178625485508b4b 0x210c3f086451639 0x18dc16285a48d63)) (q (w 0x125235ec58f1652 0x1c9a222c44501e2 0x102c21f841d0832 0xdc4222848f080a) (w 0x130c1b3437186de 0x19c127443f899a 0x16f42e285d10e33 0x1ce62d0858c8e4f)))))) (q (q (q (q (q (w 0x127a3a2c5a11735 0xd9c4e5838108ae 0x1d1e41e83c907aa 0x1d2628884ab0a95) (w 0x1d3e2c683a7166d 0x1d5e26f84d706cd 0x1d6621d8b7715d5 0x102c255807d1719)) (q (w 0x10741b7844506e2 0x121c30d43718832 0x12041f988f08833 0x1c6618987188ebb) (w 0x1dbe1dd84f50edd 0x165216cc2d909f9 0x180c1c685a1005e 0x20f41e4874706ce))) (q (q (w 0x1dce1548b228e8f 0x23ae2e789d10cd9 0x18dc30a82ef1645 0x1e8c5db85990c5e) (w 0x154423684b50962 0x193c418883b0a9e 0x23c62e6836688db 0x1c6647587190b89)) (q (w 0x1012484c15d09fd 0xdbc57f870106e2 0x16643148b6486e3 0x185417286309243) (w 0x249e1e48aa89247 0x280e2e7832f0cd9 0x282630a832b0cd5 0x1404522c16b1395)))) (q (q (q (w 0x20d43a3838d179a 0x20b42ca83691002 0xbbc17482310f46 0x282459185a30c6e) (w 0x29565ba84211406 0x1aa403f86b70435 0x3d419081ad0576 0x20ec19d882d069a)) (q (w 0x1a24169857b0ffe 0x153c39586e30da2 0x1f0c0e285070842 0x2840884a5f8a5a) (w 0x115c19d824d005e 0x2df42e084a50b2a 0x297c41a87470702 0x197c2a7871f135e))) (q (q (w 0x1f0c31b862f038a 0x266c29684210b42 0x20f452a85070a4a 0x11b2050c0050346) (w 0xdc437f87550e4a 0x1ffc418883b15e2 0x200441643718842 0x11b617782e90f46)) (q (w 0x2dd41b883bb05b1 0x20fc41a88411086 0x20e44208a030142 0x20bc41c81cb000a) (w 0xc342e14371908e 0xf2452b85cd0cda 0xc5c22b828a861b 0x13ec5b7474789fe))))) (q (q (q (q (w 0x21045e685b90e8e 0x210c322882f0c82 0x1c6638c85008e8f 0x18e442386610e8d) (w 0xc142df47479086 0x211c38c87470cda 0x2104322882f0c72 0x1e0a3a3c8430c82)) (q (w 0x1d1a400c07b014e 0xd9c2d3863705d2 0xdc45b98a69061a 0x20f45018a091646) (w 0x21040508567000a 0x211c322882f0c82 0xc3641c88430c72 0x9141b8c46d1645))) (q (q (w 0x18dc30a865f0b86 0x2ed41f18a750c5e 0x1f403f867f0df2 0x101420484450776) (w 0x20fc3ff883106de 0x1c7c4c889af0142 0x7142a787250d0a 0x20dc210852d0f86)) (q (w 0x111628380051082 0x93403d807915b5 0x37c2e181ad048a 0xebc53a84a50b8e) (w 0x254a236c3a9076e 0x1e8c0f4882d1002 0x1e417782e9046e 0x170c122824d1646)))) (q (q (q (w 0x18bc31b86150cbe 0x111441a876f08da 0x1c9434489af0d0a 0x7142a7872b0e3e) (w 0x14a429684210f86 0x159c18685071336 0x20e441b883d0142 0x191441786b10346)) (q (w 0x18e442386411082 0x2d2a050c0051086 0x3d438f8ac51322 0xcec41681cb1236) (w 0xc3641a84a90842 0x11160e480e91529 0xb2652b85cd0591 0x1441e830d087e))) (q (q (w 0x85415e8b6c861b 0xdbc2f4883f0b2a 0x111436889910922 0x20d4395871f01d2) (w 0xecc266854b0f46 0x266c21083a709be 0x284254830d0a0e 0x1904423882f1082)) (q (w 0x20e435886390c8a 0x20dc4218005107a 0xc3633f86f88143 0x155416484430935) (w 0x211c41788410a42 0x210c31c86450c82 0x1d7a164c8370142 0x20dc41e8a370782))))))) (w 0x28400282c90992 0xa19086 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,16644423759),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,80274013634694),(35,954875282531164297),(38,62871522074282909435568268),(39,29319845722928921511723030),(45,1094503916161794222),(46,3579064710502537543712),(74,113810124980367),(79,136355885326525),(80,133052584640591),(92,3813882065134267505692918882532686877061300258),(114,1026942225773822109),(117,41875732786448961897059570807365967905),(141,1094505017351143598),(154,1585320401323098191),(217,8707921672962785788108),(248,163834346430474),(251,91819019944070),(252,94018043199622),(253,98416089710726),(254,124804368777350),(255,220458792681506),(256,92918531571846),(257,95117554827398),(258,99515601338502),(265,194621209395299),(268,161631833481222),(269,161635054706694),(278,819750800968704134),(279,1035927981128999046),(288,13724936101522781667380),(295,837765199746654346),(296,1053937981860438154),(297,1053944578930204810),(313,247607957310063223078268256262),(316,11289920815357093109778),(323,837769598330101906),(324,1089973376620331187),(325,1089971177462849682),(326,1089973376486105234),(327,1089973376620322962),(331,247613398103517356857225396245),(335,127243722429311588778786836),(353,837771247530205330),(364,8929215044004330766538),(371,55314591967526261657600136),(378,136351858475160),(379,968388282986643591),(387,1067481768171782315),(390,12212041833064035336198),(392,133605763907758),(394,240187873930778821369963077702),(420,1693419988130267197),(428,56829263616899603087169029896732770374),(438,1589837196700745816),(440,5050778083531883650533010092720198),(443,12027664488512367419398),(444,12027736550504451858438),(478,1135036313882042570),(481,12175328519691929477130),(500,307042076882518961542083969090),(504,73450951463264434129682638),(513,1040450275608092807),(524,623997044472097264001439473880),(533,1026944424327389391),(543,1121521666105204940),(545,123709085524142),(546,29319698144468883111927833),(547,12470512453668838203410),(550,118211795427475),(565,168800160878678893968560045107399489093666),(578,977380085656101010),(589,123708749971630),(598,12212194982943049449538),(603,8966104024153605791887),(629,29319845686869884500394006),(653,2515266406971510306941989988876316),(665,1139536065151606984),(676,12483674237),(681,454634856505781752285016908601761049657410),(688,16242262243),(690,15705358563),(691,16242229475),(692,3579060201952221806617),(709,133056142303399),(712,8560329705973257461929),(718,454634856566653743826246206119305785499714),(719,1621361843598311496),(722,8560329705972183711912),(724,128108541313192),(725,136355079848104),(728,1013430876934578350),(741,11806735957971926745120),(746,130307833036972),(747,138554371571884),(752,1585386372356243488),(753,213858635800582),(766,13872496542212319518776),(767,65894353330339971014951115),(768,8929206035155875668169),(769,1040450275608019079),(770,16913416366),(780,1117027414004367540),(781,76171514204269013838266580),(782,1135043461982617780),(806,15053101673180065120314),(808,13208904680355966763078),(813,66196326350660617758793871),(817,851278747542053002),(825,14351864145614343323654),(826,8486466158039661658246),(827,14647012050793696149510),(828,213311967100962),(829,34458075469069042502090770),(830,14942159955973048975366),(831,15089733908562725388294),(832,224856839192610),(833,3449143),(834,3481969),(835,3514655),(836,3547423),(838,3318031),(839,3318037),(841,3449113),(842,3514649),(843,3547417),(845,3416349),(846,3383583),(850,3984965150913935835206),(851,66196474086762586370695314),(852,216060746170402),(853,218259769425954),(854,14610379815411035881530),(855,3187043),(857,1139547611231617208),(858,1099011914909311157),(860,3252519),(861,1657393389329047629),(862,9187523510829668040878),(864,3186995),(865,9334903784443024359592),(867,3187015),(868,2892087),(869,8966176093291911954534),(872,3547447),(873,3383611),(875,80273610948675),(881,3547457),(882,3252579),(883,13097638698481107927106),(884,11807055738833969020960),(885,3318091),(886,14942313105852063088706),(887,15052993570294320398402),(888,3318099),(889,3187019),(891,711649014735487006),(893,69823509818040105039192202),(895,3481935),(896,3514703),(898,3187027),(899,8966176086145489240238),(900,1089951383434608754),(902,205065629892642),(903,2515308503280075497729613917339700),(905,879038377109672928293121785926),(907,3416411),(908,76473229078274415552708782),(909,968389381894381703),(910,702641815480746012),(915,71032730754029767500349595),(916,1116972981198831736),(918,1053922586415644778),(919,1544791853705740358),(922,37481017459632091190165538),(923,66196658585730170997817499),(924,1121523315976511686),(928,198468560125986),(929,1508759207657734176),(930,1121523315976626377),(932,12987070831177098764368),(933,15704899675),(935,8560329705974532849870),(936,837771247731761298),(937,4766908538070375236504666438828119),(939,1121521666105114777),(940,708168201471382084932696539167),(942,125359158403281),(943,15704899699),(945,11437373169657520209951),(946,14631157867),(950,8966158070098450620623),(951,827010747474814531909936873551),(952,8412526043962317013138),(953,851282046076944552),(954,3416445),(955,1441184320109936669),(956,1013428677710037149),(960,73753441132045579415355603),(992,936862535235395730),(1007,95663350292503),(1026,819735405792378934),(1028,837749804301860922),(1029,11326598117525976858630),(1030,927821796849270862),(1032,963869287847886934),(1034,981864992377716826),(1036,1008886590141939808),(1039,36574286084332234618626073),(1041,12483674219),(1043,69521315265630145689002184),(1045,1135006073687965820),(1140,1094495120471548102),(1141,1139539913106604205),(1142,1504255607157899334),(1143,196819561537571),(1144,9335119983616638746824),(1145,113813011112078),(1146,3383655),(1147,2629919),(1148,1445673074652561430),(1149,986403780672577675),(1150,1117019166458323040),(1151,10551947470165694996502),(1152,932357836364718222),(1153,932357836364963985),(1154,3449209),(1155,3088705),(1156,990912328638898323),(1157,3088753),(1158,9150593986187708997784),(1159,1094503917638443206),(1160,1026940026482163865),(1161,3088671),(1162,3088737),(1163,36573806509514864780902425),(1164,36574286124865180886564896),(1165,1585320401054597151),(1166,1693419988130259032),(1167,2892063),(1168,111230510578571596191703120),(1169,1139547610493149365),(1170,7674777890848391307297),(1171,1139539913509396685),(1172,1139544861982810325),(1173,3481959),(1174,8486475169637500305608),(1175,1058466873409683663),(1176,9150625517433353994438),(1177,1094495670428688586),(1178,936862535235330183),(1179,1026940026280878283),(1180,8412692695292820635790),(1181,3984965138268276998214),(1182,1026937277300465809),(1183,113813010628679),(1184,1058439931279917086),(1185,8412683683694915035271),(1186,14631256171),(1187,10551947470165694996494),(1188,123154966257695),(1189,1094477525801844870),(1190,1396182408629731366),(1191,118211527385238),(1192,3984965147614998364240),(1193,10551974489564368805902),(1194,616567892193558650589977845906),(1195,139104596893867),(1196,1026940026213769419),(1197,8412728728488691105946),(1198,1121523864993988761),(1199,1139547611231568050),(1200,3514721),(1201,2892097),(1202,1445708812874547232),(1203,1950089428668399638),(1204,138553096355898),(1205,707150362641645626),(1206,8265136760946588352608),(1207,1134987379708313724),(1208,8412728729038447321295),(1209,9335079445721628926112),(1210,1040449725382910154),(1211,1139531116141191322),(1212,139103590367388),(1213,1396217593001721878),(1214,1896046233139953686),(1215,3383607),(1216,4464634531777025081376),(1217,1445686270402904086),(1218,1292563883072208918),(1219,16980418780),(1220,76472860111866094232944800),(1221,3449175),(1222,2810143),(1223,26599578080260235488083990),(1224,3383639),(1225,86441553801710807428620317),(1226,2547999),(1227,2810191),(1228,1117010367546572857),(1229,1139536064883155144),(1230,9150593984536427307062),(1231,2892119),(1232,1117015865104793657),(1233,14315123807345938333762),(1234,16309330098),(1235,69519654639778162304286800),(1236,1139547611231699122),(1237,1139547611231781084),(1238,1094504467595583658),(1239,3383631),(1240,2892111),(1241,968388282987126926),(1242,1139547611231748312),(1243,2744607),(1244,2941271),(1245,62871780463815627174445190),(1246,15705260218),(1247,76473561155699288189870284),(1248,990912328639307915),(1249,1044962120432017583),(1250,138548934582331),(1251,1089973374874959933),(1252,138550143320125),(1253,95667310641286),(1254,16309330130),(1255,1117010367009792089),(1256,129206173802669),(1257,138554371612844),(1258,123159598211216),(1259,37782510945687009350647837),(1260,1040445877024571527),(1261,136351858475181),(1262,65289669010057027776749704),(1263,1855549573910167608),(1264,7932883661052659376161),(1265,113812742193233),(1266,2028448957264014187361744988487686),(1267,30225580694789332557447174),(1268,1693481561117065272),(1269,13872496542762679066649),(1270,936862532081139847),(1271,9298167940976341516444),(1272,136349642858551),(1273,100067236061241),(1274,990912328639144095),(1275,1117005962520502327),(1276,129207784136843),(1277,1058466322848465038),(1278,129207784038539),(1279,1693419987257720888),(1280,139102985822317),(1282,9335079442422691348680),(1283,2213861520664204410902),(1284,1139547609687875765),(1285,139102986403957),(1286,990912328639144083),(1287,76472970801338835457925319),(1288,139104060407989),(1289,1094495670428672202),(1290,1103514963975757970),(1291,1058466323049865370),(1292,267426484357418296469126529103),(1293,12550783006),(1294,1013428127551529110),(1295,1094495120404332698),(1296,3449191),(1297,1040449725315760270),(1298,8412728729038447345864),(1299,118211594215559),(1300,1026942225639637192),(1301,8412710711340798976150),(1302,972895731106144403),(1303,1103507267595632840),(1304,1026944424662982860),(1305,968389382498336903),(1306,564568668109027016408521334934),(1307,1121521666642092236),(1308,1026942225236984008),(1309,851282596168302748),(1310,1026944424931451080),(1311,13872496542762007986201),(1312,828755251309903977),(1313,9187577553475574890696),(1314,8080516173083016511622),(1315,133605831188693),(1316,136905573728361),(1317,123709823721632),(1318,139104060383445),(1319,100067236315193),(1320,3023201),(1321,1094495120471548054),(1323,1139539913039519898),(1324,133605831123122),(1325,1094498968963555482),(1326,1058466322915647686),(1328,12986944727638752886809),(1329,1139544861244612796),(1330,1121530462063894697),(1331,10552321323360592281614),(1332,136905573990569),(1333,118211594494102),(1334,9002853376764601409627),(1335,995408227322675336),(1336,1139544861982548139),(1337,26599578134303431016529942),(1338,202325776760912),(1340,29319845722898681519357974),(1341,4929167816411778635369229192519702),(1342,120410617782426),(1343,10551929440923711389721),(1344,127007620407462),(1345,1099011915513651410),(1346,8634067138824709456076),(1347,16926990841650492131688462),(1349,1441220603993653277),(1350,8634058125577939419334),(1352,1139544312227045589),(1353,1544788004408262688),(1354,29319698144468883111936022),(1355,626471110239484295984830455961),(1357,1026944424662892697),(1358,1292586425275514912),(1359,10551803340134145040406),(1360,13097485548602093813766),(1361,1040449725517127830),(1362,114363102093451),(1363,986383986577334406),(1365,222108060123170),(1366,1657384043413250121),(1367,118211661381757),(1368,1950088878576943126),(1369,7626953607247376734258221497638934),(1370,29319698112943136233275424),(1371,1013430876397346961),(1373,1292563883072307222),(1374,1612355193965133894),(1375,1139544861848600780),(1376,846837428425006340030243004438),(1377,106691061284777037918363670),(1378,29319698112917294823981078),(1379,1657384043480358991),(1380,26599578080272879938953242),(1381,95667981393953),(1382,12986944725439193096224),(1383,708167898059727413310809956374),(1384,1121529911972389045),(1385,123709354016928),(1386,12483674203),(1388,95668115611681),(1389,936844389535285384),(1390,194071050911824),(1391,16912859227),(1392,11806699919279571533856),(1393,1585320401323024416),(1394,13872771294227396984920),(1395,71032878368518053767520456),(1397,10551929453568162258970),(1399,9335151509363786260680),(1400,12322888965331752706122),(1401,16913219758),(1402,130307833036989),(1403,11677417502),(1404,9335151509913944686796),(1406,123708816728209),(1407,3514711),(1408,1040450275608510671),(1409,1589839391696879645),(1410,8966176068551625236614),(1411,202324166148200),(1412,118761685926023),(1413,113813011087441),(1414,114363102478471),(1415,968389382498762887),(1416,783713202419982359),(1417,113811131588638),(1419,8486466158589753508040),(1420,932340789974671393),(1421,1121523865061089449),(1423,1058469622188753101),(1424,102816015130681),(1425,98967724851368),(1426,1121520017039089872),(1427,134156726722611),(1428,1121523315976634537),(1429,1612413468148555846),(1430,1099011914909294775),(1431,1121523315976364201),(1432,1121529913046130869),(1434,70126220951341723301773511),(1435,8560329705974331457736),(1437,29319845722928921377816598),(1438,1040455772629418119),(1439,76171477315282266889027794),(1441,127006881423399),(1442,968374536876777610),(1444,120960976576539),(1446,157783945576480),(1447,26599578134303431016529945),(1448,6775144348107096136484854834585618),(1449,16241770587),(1450,9335174026261874516172),(1451,10552321323360592281622),(1452,1139544860908806301),(1453,138554371571883),(1454,9298226495469085360330),(1455,9298217483321558556876),(1456,12617969311018801094681),(1457,202326045163600),(1459,931027632943218496799532056608),(1460,103674724075314193145200672),(1461,914326391666892934),(1463,7969961829222810083466),(1464,8966108532151884112046),(1465,8117553799512282800302),(1466,76473745627640875865252014),(1468,16241770621),(1469,1139547610761887957),(1471,120960976576587),(1472,13208337187768711700559),(1473,16242131118),(1474,9335169527061367455956),(1475,968389378673074311),(1476,76473265796096880548749403),(1477,827042477460455760500823244872),(1480,1139536064882999453),(1481,9335169527061367455961),(1482,95667712958497),(1483,1441205211099496473),(1486,623996742166823858302160109778),(1487,1094504467595583690),(1488,931043344219167655751412547668),(1489,1139544311555875029),(1490,1139544311555596466),(1491,1139544311555612853),(1493,8296332496021207130562548075782162),(1494,9298253517067185111214),(1495,1067481768373346442),(1497,1040449725516685447),(1498,827043686533867342118183862342),(1500,500916249595990120877827675837286534676546),(1502,8966176086145422131374),(1503,5111768930011970680768722793513099),(1504,3579082729847909711904),(1505,127008761258150),(1506,8966176092743297286318),(1507,8966104026352293486731),(1511,8080457604843490779166),(1513,1058470172011749515)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404126,get4 s2404126 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404126 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19b2164c2e50c65 0x126a1e0c5cf066a 0x20b2236c35d06c2 0x1d1e3d186b181da) (w 0x173c24d85a71645 0xbbc3a3449b8b9a 0xcd4591474785d2 0x190c05048018666)) (q (w 0x4345ab40a19086 0x20043354a0381be 0x2956283850f0f86 0xe9c3a7849700b5) (w 0x127a52fc90f0ac6 0xb2253bc05b0752 0x2ca42d242c98c16 0x29de22a8a769513))) (q (q (w 0x2a3e2d08bbd1759 0x26aa54cc45b0bf1 0x2aa62d0811b07e2 0x46c55cc99b1355) (w 0x9743354ad7907a 0x2bb6528854e95d3 0x6a2565c8011595 0xfbc27e4afb81ce)) (q (w 0x14a44d54b1587f2 0x10842e38950963b 0x16641d9899b1356 0x10fa599c4a9107a) (w 0x154259cc455162a 0x1f0c3aa81d112c2 0x168c40084211242 0xfcc1b349218952)))) (q (q (q (w 0x2d1e31d88409683 0x1422a84cd00b6 0x2d2e050863d106e 0x1cc437584211769) (w 0x1bfc495857d0426 0x20fc1b7848f0e22 0x10ec1ee83c9173e 0x16b402d811b0e0e)) (q (w 0xecc5a388370bbe 0x18f425488390b32 0x1bae5a588350142 0x11143f081690ea5) (w 0x12a402d84df0f46 0x2ed455684ac8ea7 0x152c3a483e10cae 0x1bfc342872315e2))) (q (q (w 0x10ec24787111316 0x108431f882f0ea6 0x12a441c88311076 0xdbc2d6863d106e) (w 0x143758a5f107e 0x2d2c41a84010142 0x1bae3a480b8895b 0x12b642384ad168d)) (q (w 0xd343a4c33b149d 0x1cac371864b105e 0xc643e181cf0a9a 0x19a441b85070a76) (w 0x173456b87a31356 0x20f421f84cd09a2 0x1430384a91072 0x15f23a9c0a1095a))))) (q (q (q (q (w 0x17d4388855f1256 0x11741b780cf091e 0x16c41f843b08f2 0x10042cc83b31552) (w 0x2d2e41a86070952 0x137c3d182810d61 0x2cec21d805b0bee 0x192c18a882f09d2)) (q (w 0x108441f836f0952 0x20e42008b4b14be 0x28425680050c0e 0xc562738753106a) (w 0x2e437c83571769 0x38c4d789911756 0x38e2a58b3b0e3e 0x19ac2e782a906e1))) (q (q (w 0xdbc07185071356 0x1e8c3188a5f107e 0x2b5c26f83b30842 0x1d4c41a8315106e) (w 0x10043ff88310b5a 0x181c25488390bbe 0x38e05084ad000a 0x2ce458e43158e96)) (q (w 0x3d450d4371887e 0x9ac140882d0572 0x174c59146b185a6 0x266c1b389ab1412) (w 0x1f7c3d145d3907a 0x12443a385d309be 0x1ac42fb843b08f2 0x1cac38f86d11322)))) (q (q (q (w 0xdc441a86070952 0x19244178135107a 0x12a441c8b330c62 0x1405084ad0c0e) (w 0xc5441b80e31082 0xae459384908ba7 0xd3436c897f1322 0x1e8c41681d30ea7)) (q (w 0x2c8c177874705d2 0x248431882d30552 0x26ac335831904ba 0x12a441c85d30a0e) (w 0x20dc1b888350c0e 0x1405084ad062a 0x16cc47645d3907a 0x1ac431885990afa))) (q (q (w 0x1bfc4958649105e 0x123c38a87110da2 0xdbc2f985f50876 0x20d42e9883f0aca) (w 0x210418a883706e2 0x12a4256860701c6 0x20e400280a1107a 0x2c8c1768b9481c7)) (q (w 0xda41b786ca862b 0x123c2208b50895b 0x26bc4c88359176a 0x2cec4a8871f0b92) (w 0x21043ff88310a96 0x72c04045b38842 0x16042a7868d0036 0x84c47a89610e62)))))) (q (q (q (q (q (w 0x1aec352874d0eaa 0x102402b85530b92 0x1084418883b15e2 0xdbc2d984ab0962) (w 0x1aec37382128103 0x26bc510874d0afa 0x12c425580810dfa 0x2a3c41f836f0b66)) (q (w 0x211c2ef88311076 0x20dc53b88350b32 0x167437540819082 0x1d544d7899112c2) (w 0x195c1b785dd0e9a 0x2a3c2108081107e 0x20ec2cc8a77106a 0x20dc2ef87ff1062))) (q (q (w 0x206423863b1082 0x1676210874311d9 0xda44f08a1f0776 0x2efc24f84a316de) (w 0x16ce41c8b7108aa 0xd5c220830d0785 0x2e424780570032 0x26bc4c888ed0812)) (q (w 0x10842a58b3b0e3e 0x77c03880a68033 0x1e0c59189c9008a 0x182c32e863705de) (w 0x1c843ba862f0bf6 0x72c50d430d908e 0x1c1c186854e8ba7 0x1ec1ee85c90ba6)))) (q (q (q (w 0x108441d84090aa6 0x12d43d184ab0962 0x1ffc2ef84ad0032 0x20bc2d988351062) (w 0x211c31d88410c7e 0x20e456f8081106e 0x6600280a101c6 0x1bfc39285d30a9d)) (q (w 0x18fc41784210032 0x20fa00cc839108e 0x154c1dd8aad175a 0x20ec37f868511da) (w 0xc3621088411062 0x151c1a682d30c6d 0xc3436f871106b2 0x144432b86590bbe))) (q (q (w 0x2dc441a84ad0a2a 0x210441b80190a0e 0x2b7c04088470c76 0x284002883901c6) (w 0x19a4198853c8033 0x2bb2040c6071356 0x171c2e785dd062a 0x290c1ad835d0102)) (q (w 0x192c420882f1552 0x20e441e88370c8e 0x18bc2cc863314d2 0x25941a6430d8c0e) (w 0xd6616983191596 0x1f0c2ee81d115d9 0x19ac334852d0b8e 0x1004210830d06b2))))) (q (q (q (q (w 0x16643198a691072 0x28407186070c5e 0x1b0a186c0050032 0x9743b943598552) (w 0xc3428389ab0cd6 0x643038a690c66 0x6600280a101c6 0x157c071c7810be5)) (q (w 0x2a2a186c36f0afa 0xa8459145118db2 0x157c2e185f5048a 0x23d4202857d0776) (w 0x1a145b14515935e 0x2a2c36c86df0a2a 0xc4426c863305a6 0x6fc00280190142))) (q (q (w 0xeec2af85c28a2b 0x26bc47a84050afa 0x2a2c0f28a4e8a8f 0x6fc42386d90f06) (w 0x1ec56d45b38f86 0x26bc2a3840904be 0x2c8c122833b0b66 0x166442385150c16)) (q (w 0xdbc2ae85a7076e 0x168441f8a77106a 0xebc2aa85230f86 0x14050831109b2) (w 0x12bc4f242458032 0x160402a813f0036 0x23d453f81ad0926 0x1456074869d1322)))) (q (q (q (w 0x145436c87491515 0x7740f287e10f46 0x1f0c122841b0f06 0x20d40df852306de) (w 0x20bc53b855d0aaa 0x18ec31f88371082 0x16841d7883f0c7a 0x1ffc418883b0b32)) (q (w 0x28418884d9072e 0x91642380050032 0x287a2a3c5630e89 0x1b644d7876f0e6e) (w 0x1f0c2ae81bf1516 0x2dc44748523074a 0xb4c18884d908aa 0x195e2b186bc8b67))) (q (q (w 0x19fc068826f053d 0x160c00d86ab0432 0x1be437286b90426 0x17245da85530dea) (w 0x1b6c36e87750cba 0x148c3e189c91516 0x20ec2ae8555037e 0xe5c2ef87ff1062)) (q (w 0x20fc169862f0bf6 0x102402b88f50cae 0x20d425689af080a 0x20dc31f882f0b66) (w 0xc4426c86370c7a 0x18ec42080050032 0x110c0508245108e 0x34605080190622))))))) (q (q (q (q (q (q (w 0x15540df852315c1 0x1b6422182d30aba 0x1364122863701a2 0x20dc00280a10622) (w 0x34600c88470c7a 0x84c02a813f1541 0x15f40d681a90036 0x128c1b480df0b02)) (q (w 0x8662ef845511d2 0x86441a84ad0a29 0x23d43ba865d0bb2 0x2a2c36c86db0d3a) (w 0x1f0c3f087a31392 0x6fc29181dd03ca 0x106c2ae85550f06 0x195c41f80d1082e))) (q (q (w 0x18f431d88371082 0x18bc31b85fb05a6 0x1ffc418883b048a 0x28418884d9072e) (w 0x34642380050032 0x136406885070b61 0x1400c80a10622 0x1294003811081a3)) (q (w 0xcfc066845d02e2 0xbb42fb85b7062e 0x126c16482a10bea 0x192c41783590cd2) (w 0xea4534863308da 0x155429088370a6e 0x1364303862f075e 0x6400280a10622)))) (q (q (q (w 0x148441b874b01a2 0x181c31783af0aaa 0x6418884d901a2 0x2492002c0050142) (w 0x6626b8367078e 0x2d7c1de836105b1 0xf3c58b840f0b0a 0x6626f80188143)) (q (w 0x141409e81b914cd 0x1a244c8848f0876 0x1ec2a6872b0e3e 0x103c20883691632) (w 0x12a4068c0051066 0xe1c2c64171906a 0x91631c88468433 0x9be20783a7162d))) (q (q (w 0x93a14fc479125d 0x25453342c9860a 0x1a2449c844380f6 0x115c24b854d0e56) (w 0x1e8c27e813d03a6 0x130c29483c512ee 0x20cc41e843f09a2 0x5c224dc4a9000a)) (q (w 0x5c60028833079e 0xd9c256c3c505b1 0x135e26f84d71336 0x5c642181710ebd) (w 0x2934335892f15e9 0x13841b0848308f2 0x135c0b883ad0eba 0x20f45a988370936))))) (q (q (q (q (w 0x181441c80051066 0x4f45538a6682e3 0x1ec247843b0a0a 0x103c2088b0d06d2) (w 0x135e12c824e8937 0x14561c489350949 0x16c61ae86131485 0x16ce04680871395)) (q (w 0x19a22e4c1cb15ed 0x176618a8acb0b9e 0x1e0a302cb190825 0x197620a86578b66) (w 0x1a360028833079e 0x2c041c384570ebe 0x144198843106a 0x266c5ba82d88d4b))) (q (q (w 0x11f449746ab907a 0x18bc30d86b9890e 0x103c1be86ab0142 0x25ea050c3cf107a) (w 0x1f8410a863701ea 0xcfc54085a1105a 0x211c41786ab0676 0x122c42186390c8a)) (q (w 0x1b0e25a8b608d7b 0x18bc2d985850829 0x11f422889d516be 0x3ac49782d906c2) (w 0x1cac36886bc81d7 0x1a941e7848b0142 0x2d4c41b80051066 0xb1411646bd82e2)))) (q (q (q (w 0x105431b802b0462 0xb161be8a810b42 0x1aac35e80eb0a9d 0xf3c0508417058a) (w 0x1a9424580051066 0x20e40b88b53106e 0x3ae5aa83668143 0x1d7a162c3610959)) (q (w 0x1412050c8430142 0x272c12784570626 0xc4e28a841100c6 0x197c256c3af0c5d) (w 0x274c38c899b0d4b 0x16f42e282590626 0x20d43af883d079e 0x210c41b80051066))) (q (q (w 0x18bc32f861a8627 0x103c1ae83a905b2 0x159c1e785bd162e 0x1c6435286aa8c37) (w 0x171412c861b13a6 0x159c41e83cf0b7a 0x266c5bd83668c37 0x122c30d875e8d4b)) (q (w 0x20dc05085670626 0x210c002883316a6 0x2dac20940a182e2 0x5c61c389750a2a) (w 0x1e0a189c1ad0fc1 0x1aae1b3861b885a 0x140235ec13d0885 0x32425246cb81ca)))))) (q (q (q (q (q (w 0x5c6580838702e2 0x1ec06f81bb0625 0xd9c2e68b848377 0x1b9e4f084a48627) (w 0x1714031c0630821 0x115c34646eb87a6 0x1441983871602 0x24bc23c83128e43)) (q (w 0x1c6239bc3ad0eba 0x103c2b3837b1336 0x1a323a1c3cf12ea 0xdec4a7849f0192) (w 0x1c842b387191336 0x2de442387430e6e 0x1441983cf107a 0xa7e240829e8d1b))) (q (q (w 0x20d2390c37d081d 0x16cc49f40d181a2 0x10ec06689d5091e 0x266c49785010626) (w 0x264430d83cf107a 0x34420b854b0e3e 0x273c5bc8847106a 0x2840028833079e)) (q (w 0x2e0c050868d1072 0x1bac28a89ca8143 0x140422b86bc81a3 0x1a9a346c3cf125e) (w 0x24bc28086a7819a 0x110c49f4737879e 0x10ec09e80cd091e 0x1d0e1e7892f0a02)))) (q (q (q (w 0x2a8a3a2c3b31261 0x272c11684490212 0xf141e8802b06ce 0x5c44ba84130766) (w 0x42611a8387107a 0x1b9a3a3c9150a99 0x103c1e283d11222 0x1b9e0e987a3107a)) (q (w 0x28642180a10ebd 0x6b23a4c35d0a79 0x5b44e5475581ea 0x2abc50f8b0f02d6) (w 0x18f441b863f105e 0xfcc30d87068edf 0x20cc1e787430936 0x1dbc41a85d3000a))) (q (q (w 0x18f44178837079e 0x1c7c34489910c7e 0x20cc42388390e56 0x16a30dc0a1000a) (w 0x114c1b3476f86f6 0xdf44e5805b0ee7 0x2b623bac83d0716 0x18fc2e447818686)) (q (w 0x211c41c861b0a9a 0x5c426887a28c37 0x186c5a3417183a6 0xf1c5cf461b908e) (w 0x151c5d1811b06ce 0x18ba3efc563107a 0x181c41e837114ee 0x133453a862e922b))))) (q (q (q (q (w 0x2552490c5c70236 0x2c8c2fb83c708b2 0xcac19783030b82 0x181c4d5866914e2) (w 0x6ec209432b922a 0x13341bd8417094a 0x72c195811b1242 0x192c417833f0fc2)) (q (w 0x20cc3038915106e 0x72c560432b800a 0xcfc41687e101ea 0x2456325882f0676) (w 0x1d0c24d875d0959 0x2492256c3cf107a 0xf3c2568783085a 0x20d448a883715ae))) (q (q (w 0x1a244c886850656 0x181c395871f0e4a 0x1762195c0051066 0x1e8c00c863314d2) (w 0x15342a581d3082e 0x14419883d0656 0x6ec49c40198c0e 0x2c0455184c30377)) (q (w 0xd9a195c387107a 0x10a421684d10eda 0x74c0b887830f46 0x11543b244ad907a) (w 0x20e4256832b0987 0x17ca195c72b0d12 0x20cc19585650986 0x644208607000a)))) (q (q (q (w 0x20e405088450c36 0x16cc12f80a88657 0x2b2c1db84590cd2 0x29a452185f3062a) (w 0x13442b286330c5e 0x105c3d181710f06 0x15342a581bf03a6 0x14419883d0656)) (q (w 0x211430d80190c0e 0x1a9a0b8c8390142 0x24e4319431587ea 0x1ec2fb85250d62) (w 0x6b421d836909fe 0x3d42488493159e 0xcec19f882d0fc2 0x191c3248837105e))) (q (q (w 0x644208607107a 0x264439586d10d12 0xcae00288330e3e 0xcac256c6490b91) (w 0x28a2195c0191082 0x2be44d544c387da 0x172630383c509ea 0x20d419584ad0a99)) (q (w 0x186c00c884102e2 0x660508839108a 0xf443f081d314f5 0x4145a2810d0f46) (w 0x41606f80051066 0x43637384170a95 0x5c63c1845b0b65 0x11641d783b301a1)))))))) (q (q (q (q (q (q (q (w 0x158c5e2890f1262 0x2aca068c387107a 0x1c8c368890513e6 0x1532195c82d0e56) (w 0x37c082832b021a 0x191c41b84551546 0x20e41c380d11082 0x20cc05080190c3e)) (q (w 0x264448a410d800a 0x12b6395871f0d12 0xf1c2de45d9906a 0x18141be87750236) (w 0x15342a584170dd6 0x1441985630bb2 0xebc20745d98e96 0x249c383837d121e))) (q (q (w 0xcaa302c563079e 0xa0404d882d1622 0xcae00288331296 0x17dc19d85fb15c9) (w 0x1c8c482832b0d63 0xf440b88649105e 0x1cac344849b0826 0x192441785d31322)) (q (w 0x20cc30288410e3e 0x2d0c3134171800a 0xa0441689f3129a 0xfac355432b84d6) (w 0x1ac422d844f0cba 0x1b4441e81710656 0x20bc39189050e56 0x20cc30288410c92)))) (q (q (q (w 0x291427f4171800a 0x123c4cd843b1382 0x5c41b4838b06fa 0x1c7c4c88649105e) (w 0x20cc3028841107a 0x14b44844171800a 0x1f840e287c30657 0x126e2d9809108b6)) (q (w 0x113c2fb80cb09fd 0x266c1b389cb0c1a 0xe2c1be83d1078a 0x1e0c24d84130822) (w 0x5c42a6854b082e 0x43441a85d9106e 0x20e40028833107a 0x436050861b0032))) (q (q (w 0x189c0b8cb21105d 0x176639189050c96 0x153432ec5d315a9 0x20fc2cd85d90d57) (w 0xda4585846a8bb3 0x159432885ad079e 0x24742fd85f30abe 0x1c7c39188f5120a)) (q (w 0x20fc2ef87ff1076 0x2dc41e289108ca3 0xdec24d899b0822 0x105c3d186e70f06) (w 0x19442a6854b03a6 0x20dc22a864f107a 0x176600288330bb2 0x176441a84ad0d55))))) (q (q (q (q (w 0x19e415a85e2895b 0x11ac2ee85af0afe 0xad62cd87ff1076 0xad420b86570825) (w 0x123c14c836906ea 0x116c48e86270922 0x23d434289050876 0x1c9439186511322)) (q (w 0x177c00288330e3e 0x210214cc83f0b36 0x104441783cf0c92 0x105c3c1849b0ba6) (w 0x20cc14c854d0a96 0x176441a864f000a 0x186c08684ad106e 0x6605088390032))) (q (q (w 0x1042086c3a9081d 0x16cc4e5829987a6 0xdd630485f2856b 0xad2235c76f093d) (w 0x16cc216841306fe 0x10442148706885b 0x10a61e785b3085a 0x126e22d816b0a09)) (q (w 0xf3c24d84290f05 0x18fc31e882f106e 0x1441980a1108e 0x26aa214c847168e) (w 0x2a0c08d80e308f6 0x16842b187df0c0a 0x1ad459144ad8c0e 0x20bc04085cf0b6a)))) (q (q (q (w 0x103c1e788370c96 0x290c1ad83a9075e 0x20cc41e84ad0b62 0x181c3178a69000a) (w 0x6425480a10852 0xd643354081908a 0x192441b882f1336 0x18cc41e85a10c8e)) (q (w 0x642548a690c5e 0x211405084290c0e 0x103a256c0811082 0x17cc32388370b92) (w 0x290c2b283a9075e 0x18bc0408841095a 0x20f442284290c0e 0x12a405080051066))) (q (q (w 0xf1c48040818032 0x10b42d98367095b 0x11643c1842d907a 0x14419846b0896) (w 0x15fc00f83768b5f 0x23a45078b70803f 0x16bc4208765107a 0x20430f89cf0852)) (q (w 0x1441980190952 0x103a00cc0a11072 0x11642514081878e 0xdde1ad8ae68143) (w 0x17da214c2a3050d 0xc642e5457f8bf6 0x1726376875a8b5f 0x172e2ee8a510aa1)))))) (q (q (q (q (q (w 0x154403d836913c5 0x26444b081ad0926 0x1dac3b087690d12 0x178e1c584148bb3) (w 0x1c7c34489910e85 0x105c41c85510e56 0x20cc00c85070e6e 0x9d4503461b800a)) (q (w 0x195e4f18ac48ca3 0x1522355c45b1211 0xf3c5a3454982c6 0x20cc42385010d63) (w 0x20dc3e18549000a 0x20e4423850d0a32 0x2c022a4c0190a0e 0x1ad61c384a50192))) (q (q (w 0x1b9e06680c51545 0xad615a85b305ed 0xbde2a284bd1771 0x15422a2c7450b19) (w 0xbbc31b436d86da 0x178430147078b46 0x272c34e80290e3e 0x140420a80610d1a)) (q (w 0x24bc1e7841708ae 0x6428388390e6e 0x17860028833070e 0x289c09e8a030459) (w 0x1052346c4ff1546 0xd9c1e289770d7a 0x20f4346844908ae 0x18420a468d870e)))) (q (q (q (w 0xbc1e289771396 0x2dcc35a84a506ce 0x1a7438f85510952 0x8d420b83af0d1a) (w 0x158410c85970212 0x20e441e83870bc2 0x15245c180190a0e 0x273a084c0051066)) (q (w 0x186c16c84a916ea 0x642838839079e 0x15245c180051066 0x1ce2084c109106a) (w 0x5943f0421986fa 0x1ec09e84430356 0x210c084875e8887 0x141c1e787188213))) (q (q (w 0x15245c180051066 0x42600c81090ace 0x1d7a2b0c3f506cd 0x15f2084c8430212) (w 0x1f7c068401f803e 0x1f8407a8a7281a3 0x20bc19d833f105a 0x178627484ef0c96)) (q (w 0x158c4d582190235 0x3442f088348237 0x20dc00c80051066 0x29aa10cc5490212) (w 0x11ac1ae837b0376 0x1e0a02dc83d00b6 0x105c02d8459056a 0x6ee061819880b7))))) (q (q (q (q (w 0x269c3b5868900b5 0x181c2e38845123a 0x20d45368b890bf6 0x20cc32585e1105e) (w 0x42400c8839000a 0x20dc10c883f0a92 0x273a02dc8370e96 0x16c3a5811b01a2)) (q (w 0x6428385490212 0x20dc00288331072 0x181c5348a5481a3 0x1d3447a801e8237) (w 0x12f425982f70426 0x193c00286470b36 0x20fc2a481090bbe 0x12f44d186c70d5e))) (q (q (w 0x142c284883b1062 0x211406880191072 0x20dc08485490236 0x16c25488390032) (w 0xa432b87e0803f 0x1b9c06f89cb0216 0x16e09e83871546 0x20b40d4891313d5)) (q (w 0x42c06f81050fc2 0x32c1bd89cb094e 0x17cc2fc84e50bf6 0x1e8c02d85651746) (w 0x21141e2813d1222 0x13f44e084ff125e 0x2dc422a84a906e2 0x642838839107a)))) (q (q (q (w 0x20cc00f85490212 0xc5458a405b800a 0x19ac12e85d512ee 0x181430389ab01a3) (w 0x3460688666820b 0x1a9c27e411b8c0a 0x208a10cc3c512ee 0x16cc22d84ff02d6)) (q (w 0xd9c1be84130f06 0x64283883d0432 0x4242a486051082 0x8660028833003e) (w 0x241432481710c49 0x86420b85510e46 0x211408d85fb0c1a 0x642838839020a))) (q (q (w 0x4242a486051082 0x46e0028833003e 0x20cc08d8105139d 0x642838839000a) (w 0x16c00f81090a92 0x6428380d0820b 0x152430d80051066 0x34600f805b106a)) (q (w 0x20b450d80f50bb1 0x2474324882f0676 0x210400288331072 0x20d4082883f0c36) (w 0x21142fd801f00b6 0x152408480d10c0e 0x3461bf8412803f 0xbb41ac825d066d))))))) (q (q (q (q (q (q (w 0x18cc3d1866b1002 0x12d430389ab14d2 0x7c41a84a9139e 0x20e42a4810900b6) (w 0x197400fc0190a0e 0x272a02dc8371072 0x2f3c28080f707a2 0xd1c0e58159037a)) (q (w 0x1e8c2e98781037e 0x16c002883303a6 0x20e400f80190a0e 0x20cc41c801f1632) (w 0x7c0e887c3000a 0x116424f40199072 0x14544dd401f86f6 0xdec00f87c106f6))) (q (q (w 0xe9c358840e80b7 0x14419846d0856 0x210c1888847107a 0x4165798019048a) (w 0x1a8421d898b0929 0x20d407a87550a0a 0xdec03d87e1154a 0x20b404a89cb06d2)) (q (w 0x126c586840f0822 0x210441783cf0676 0x15740df863b0c7e 0x11b42158af3020a) (w 0x211c41e80051066 0x6412288430622 0x11541bd849e812b 0x4262998312820b)))) (q (q (q (w 0x1e8c26c82e31089 0x2c4a08dc31109b6 0x3b424884f1035e 0x192c417833b105a) (w 0x1dac3b086891322 0x20fc2cd811b0c4e 0x104c546807b121e 0x14419846d0856)) (q (w 0x12a41ad8837107a 0x20d442283a70766 0x136c3d184d9098e 0x46e00c8b830622) (w 0x16e00f82b500b5 0xd6420785b50cd1 0x18bc53480e30752 0x5c602d86070c66))) (q (q (w 0x19e405986c104f1 0xd343c18321085a 0x1a7434186d90572 0x1f844c980f50d42) (w 0x11b43ff883b067e 0x5c442289f3105e 0x192c417833b105a 0x177c41b805b106a)) (q (w 0x15740df8b830622 0x46c2aa85370f86 0x20cc41e846d0856 0x1d2c04a8019000a) (w 0x1904421405b906e 0x16c29087371082 0x20f4236842b012a 0x46e00288330032))))) (q (q (q (q (w 0x18942d785fb14c5 0x1a8434e89050db2 0x13fc25b87e082e3 0x3b40b88443035a) (w 0x12a419d882d13e6 0x20d4422855b037e 0x136c3d184d9098e 0xc441d3841300f6)) (q (w 0x16c29085550236 0x64236842b012a 0x208c41e80051066 0x16c29087371082) (w 0x20f4236842b012a 0x1600288330032 0x14ca00cc6150c65 0x16e2ae855b09b2))) (q (q (w 0x19aa04ac0e7150d 0x183c334411b8c1e 0x8662b185f482e3 0xd9c06d84cf08bd) (w 0xad62b18930848b 0x7da17bc20d0bad 0x20b2188c02f0192 0x191c42c4313811e)) (q (w 0xd6612585c0862b 0xa5a1bfc4211099 0x5fc0be83e708e2 0x10b60aa8804852f) (w 0x275a221c4cb0949 0xb8c42e446b8a32 0x12de2b185c48937 0x2122216c1570859)))) (q (q (q (w 0xb8c5e045498c7e 0x53433f45af897e 0x14c41b345d38292 0xf1c48145d98a6a) (w 0x4400788048bc3 0x17ca302c00b10aa 0x20b230dc48308f2 0x158c30d4657868a)) (q (w 0x1a3604b84148cbb 0x19aa353c47908b9 0x267c48d46af8546 0x162e2ef858a8d63) (w 0x13f235ac4811449 0x163a35ec501019a 0x26444ef46c18442 0x1cde4d884068e33))) (q (q (w 0x18122e4c5c91741 0x10bc2ad460590aa 0x67405f81a08e73 0x1d1611a822e8e87) (w 0x1d2e5cf856316b9 0x1d3c3afc3b306cd 0x2a623a7c5630cba 0x17d23b2c8051296)) (q (w 0x1da3b6c27d0c16 0x1dbe0cc819b04b6 0x1dd60628aa51009 0x1d6c13c863f0481) (w 0x1772362c2950d8a 0x1c0420d840507c6 0x1d6e47a874d0e76 0x104a3c0c21504d1)))))) (q (q (q (q (q (w 0x13fa3e0c389011a 0x106431747c39336 0x1f7e1fa86ea8833 0x9a2145c2a70515) (w 0x1ffe19b8207045e 0x200624f83110949 0x208e1b3848109fd 0x7ea417c2db140d)) (q (w 0x11ec5a04837818e 0x20e61d285050a02 0x17cc41dc2a7050d 0x2564252483d8bf2) (w 0xe9c1c9483f8826 0x211e25384a31083 0x17e2480c4550bf1 0x242622a85f3054e))) (q (q (w 0x115448482870bf1 0x208e53e88229213 0x16342cb82350459 0x244e0e987ae845b) (w 0x16f248ac3810459 0x208a26bc5c509ae 0x1042490c4a314d6 0xd9a41cc4151072)) (q (w 0xfe429e49258702 0x2a8a49ac66b0cd2 0x20fe1c38a23107e 0x129249fc3870b29) (w 0xbc24aac3b30752 0x25663198a690552 0x129c251802d1081 0xac01685969083)))) (q (q (q (w 0x128c1c088228057 0xe042524823894e 0x564296850092cb 0xd9c22787c292f7) (w 0x16fc2e787709327 0x1d441508575061e 0x267e3198a690c5e 0x15dc27a843f01c5)) (q (w 0xc0c2df85c50cd6 0x181c2f985f5061e 0x8443af8630934f 0x269c3afc2870ea2) (w 0x17d42f980cf133e 0xc24143499f8c0e 0x19a41f682a30b86 0x19a2184c5cd0cce))) (q (q (w 0x15d43b885cf065e 0x29a431787510542 0x186c4cf43ed8c66 0x17cc067830907da) (w 0x175a184c6070bea 0xecc31882f1040e 0x16fc2bb875706ce 0xc243af830f0eda)) (q (w 0x186c2fa85f3019e 0x16fc1f785c487db 0x8b424b83908ebf 0x1db6003824b0dd6) (w 0x267e3c3863f0f39 0xac01389a78156 0x93c0fc82290b2e 0x33c1878287041a))))) (q (q (q (q (w 0xfd41fe85a90eda 0xc3c143820906b6 0x16a23b6c0cf0ebe 0x93c24b82610b2e) (w 0x16f41e483cd01c6 0x82410686310eda 0x1d7c18782870ea2 0x33c18483ed06b6)) (q (w 0xfb630d85f50be6 0x172a3b6c4210f15 0x1cdc2a845cb8842 0x3d424847378842) (w 0xf2428f85009363 0x146628c854c9377 0x124e4c0f5150d 0x33c3a889cb867a))) (q (q (w 0xfb431985f50be6 0x273e210840687db 0x1c224e9c67d0d7d 0x275e466800f0016) (w 0x21b4007800b1011 0x3c37b49df8022 0x1fcc00887f30016 0x278e3a3862493c3)) (q (w 0x8c415082c105e5 0x280e5e1839093e7 0x163a504c5630b2d 0x11ec22e4a0f8ac6) (w 0x289601f81329437 0x19ac33483f90ba9 0x291657486668bab 0x293612185cf0b7d)))) (q (q (q (w 0x293e45c84bf0f5d 0x18ae251862b0bed 0x14d42ad83f70341 0x211e22c884694ab) (w 0x213252fc6070cd1 0xfdc03c4a6786de 0x4c2536c0a7015e 0x2cea242c139090a)) (q (w 0xd7429f4a71896a 0x10cc1b3453f86b6 0xebc21a44318862 0x9644f04a7587ea) (w 0x14cc4cd853c94ef 0x29ee2438b9107e6 0x2a1e1ea81610a01 0x2a36043808d0ded))) (q (q (w 0x1ff431e8a3d0fd9 0x1552547c7f30a66 0x1012550c61b148e 0x19b24cbc48f132e) (w 0x5ba53dc66914f6 0x58c27f4aa780d2 0x2ab6199866a9553 0xafc319843f0d4d)) (q (w 0xfbc1f685f5019e 0x2cb41f64aaf8b6a 0xecc2d54ab38ac6 0x243a316c62d0472) (w 0x135a560c3b3074e 0x88c1108287001a 0x17e43058b0513c2 0x1f82565c5630be6))))))))) (q (q (q (q (q (q (q (q (w 0x2b564f08acf8442 0x27842d18acf0b1d 0x1f7a567c5630c16 0x1f7e1e98b9f0ac6) (w 0xc2413d8b2f13c1 0x1bdc1e987df0e96 0x158c56785f5019e 0xf1c3b947df8716)) (q (w 0x9641238b9f0dee 0xdf41c587f30fbe 0xd9c22986f68ee7 0x1dcc2e2875f07a6) (w 0xdf41c585630fe6 0x1f7e2d1858e8ee7 0x2e7c2e88acb13c2 0x182c1b3875f078e))) (q (q (w 0x1fcc3b985f30c12 0x1dce1be838b0ac6 0x116c567c63d0fd9 0x2b5c37586f695af) (w 0xfd42e687fd167e 0x1fcc1b083c7173e 0x92c3f046eb8ac6 0xf4c56cc5c515af)) (q (w 0x2b6e2b184530dee 0x169256fc63d0ff9 0x2b8610382430b56 0x1834572cadf0fd9) (w 0x291c56d85f3125e 0xdf43b986eb06ce 0x1bae2b187f30716 0xe4432588230fd9)))) (q (q (q (w 0x278412782211786 0x1ac37585630fe6 0xea457047738fca 0x1dcc10382430b4a) (w 0x9fc14180cb018e 0x1dce2b18009019e 0x2b6e1038341049d 0x38c30782870b56)) (q (w 0xf5c1b086fb167e 0xe141c68b370fe6 0x1bac03587730dee 0x90c3f046fb8ac6) (w 0xa1c56d8ae793c2 0xd9c22785f30c22 0x1bdc1c286fb0792 0x1ac2b187f30ee6))) (q (q (w 0x184417c89408c23 0xe44004845c8c23 0xe3422c86f68df7 0xd9c1e486fa8ee7) (w 0x6cc22d86f695b7 0x1dcc56d835b070a 0x1ac30885f914b2 0x1bac2b187f30b72)) (q (w 0x116c1ea86f68c23 0x173c56a45ff8bfe 0x17cc2fc8b3f054e 0xe041c28bc30bfe) (w 0x16fc37587f306ba 0x2b562b186110ebe 0x32c06388230721 0x81c2d548238012))))) (q (q (q (q (w 0x1bdc1c685d7166e 0x113c2f9860d1046 0x29642df86eb07aa 0x18443af8ad506ce) (w 0x2b7a411c5630fe6 0xf5c00383911746 0x2b541b388230fda 0x158c3f986110ebe)) (q (w 0x2e8c3a546118dd6 0x2b62411c56306c2 0x2cfa56ac5630c22 0x1fcc3b9882311e2) (w 0x208e3088b9f0ac6 0xd9c37d85cd167d 0xd843a548f18ac6 0x107c20d85c895b3))) (q (q (w 0x264434287610bba 0x1e8425c848f0e22 0x8e421d847f026e 0x193c30685ab0be6) (w 0x23c4232865d15b2 0xe442cc80270062 0x2b5441187eb166e 0x177c3f887e70fe6)) (q (w 0x1bac3f483690ac6 0x18445cf85c70ff6 0x17cc30685d68837 0x1dfa20fc361089e) (w 0xff41fa84658156 0xac013841f06ce 0x96437587f30722 0x158c30885c5173e)))) (q (q (q (w 0x19c411402b8836 0x171420d802b143e 0x140a015c5630c22 0x17e459f80cb0cbe) (w 0x207a1c8c45b0be6 0x4dc3d0841b8972 0x17e421d83110186 0x8843f184d7050a)) (q (w 0x183c4f082310446 0x158c2e28b9f04b2 0xe44071874b0bf6 0x2f0c3f58ad50dee) (w 0xe9c1c083850756 0x2e7c015835b06ba 0x158c3f987fb0c22 0xe142ff874a8057))) (q (q (w 0xac30486eb06b6 0x2e7c2d18a768723 0xd9c56d8b370ebe 0x158c3f987730722) (w 0xac30586090dd6 0x163c0198aca8723 0x2e7c12c89e10b46 0x2b3a20fc02b0ac6)) (q (w 0xd9c3af841f0792 0xac30586090fe6 0x18fc3f2441f8ac6 0x17e420f83851296) (w 0xe463fe85630722 0x107e2fa827b07d9 0x197456d45038ac6 0xafc1a0863309ae)))))) (q (q (q (q (q (w 0x17cc2fa80cf050e 0xa041f646118ac6 0x1bdc1c285030c22 0x17cc2fa8773019e) (w 0x1bac2b187f30722 0x255c4d643858056 0x9ec59789e10b9e 0x158c30383090bea)) (q (w 0x1fcc55785f28723 0x91c2df85c507aa 0x158c0158391070a 0xe941d584648a07) (w 0x17c281860906ce 0x278412385c50ebe 0x27f43f9827b165e 0x158c0158391070a))) (q (q (w 0x140e19e8a888757 0x1d7c1b383a70b42 0x18243058287160a 0x3400385630fe6) (w 0xeac0158391070a 0xac2b183ab07da 0xd9c1c085fe8757 0x1bac3f985c50ebe)) (q (w 0xac1c88385000e 0x158c1d58a590bf2 0xac1c8838515ae 0x16ac1ad874a8057) (w 0x9ec2fa860b0c1e 0x92c123822d13c2 0x165c11a800700d6 0x91e015890f0ac6)))) (q (q (q (w 0x9f437b8229049d 0x9ee2f985f5019e 0x183c3fe863f1281 0x158c2cb820d04f6) (w 0x8d457382470056 0xac48785630b2e 0x27f402f8464848f 0xedc3f082290dee)) (q (w 0x8d41c885ab075e 0x1714015890f0b2e 0xa1a13dc563048e 0x1f841068227067a) (w 0xd7430e85f5044f 0x243c2cb82350b56 0x1d7c2eb820d0056 0x158c12385bf04f6))) (q (q (w 0xd9c1138a5884fb 0x1fcc2eb827d0b42 0x16fc0158597121e 0x9ec2b182470ebe) (w 0xd7430482b4844f 0x2cfc2d0836684f7 0x17cc4f085cf04f6 0x8d43f980cf04fe)) (q (w 0x16fc015890f0b2e 0x89c2b182470ebe 0x27842e7861c844f 0x83430785d684f7) (w 0x29641b385a104f6 0x16fc3af82270bea 0x243c2cb8235048e 0xae3f985630056))))) (q (q (q (q (w 0x1042113c2cf0949 0x24c2084247879e 0x18fc3fe427b885e 0x12e43d3427d8fca) (w 0x12e43d242cf90ea 0xebc2d5438590ba 0x12cc25c87b08723 0x1eec25a88c28757)) (q (w 0x33c14643ab8756 0x10da146c2a70bde 0x24b2232c35d06c2 0x1da2ffc49f0752) (w 0xb2c41d461187fa 0x112c25185f3018e 0x1fe2165ca590c36 0x70457d402b8056))) (q (q (w 0x127c1d486368dd7 0x1f864a4877e8ee7 0x1e240fc5cd0cd9 0x148c4ad482380be) (w 0x23c6518855c9077 0x2ab24a0c0d70275 0xfd451749498c2e 0xeb43ae8a7b0cd6)) (q (w 0x1ad626386b49297 0x256e07b80fb1009 0x2a322d9c0930b65 0x3f44ad49e18122) (w 0x24a6306892881fb 0x1b123b8c0110ee1 0x131454b46c58bca 0x18061d6860092b7)))) (q (q (q (w 0x2cfa3b9c4cd0ee5 0xd942d84a2f939a 0x111625a84448b63 0x452413c35b104d) (w 0x256a089c1130012 0x74c2d741158a72 0x256e43689de8b5f 0x5ba4efc029170d)) (q (w 0x2cd253bc0070012 0x20e253dc90f0ac6 0x16243a24a89879e 0x96412945898066) (w 0x6ca129c5b900d6 0xdbc46d47458aee 0x2f0c2d54a8d9132 0x166c4734a978b1e))) (q (q (w 0x1ac1274aaf91b6 0x167a565c5bf0b7a 0xabc31847418e82 0x16fc3af85d6959f) (w 0x235c2cd88e295ab 0x23542cd88de95af 0x280e501859691ab 0x2b6600383d30ce9)) (q (w 0x1e23a3c7470c4d 0x440fe4adb87fa 0x2b7e2b9800b001e 0x213a0ffc1ff0da9) (w 0xebc0864385870a 0x166c311410d8b52 0x178e04e85e28dab 0x2c22573c4550be5))))))) (q (q (q (q (q (q (w 0x4fc33f4ae988aa 0x58c280467f8282 0x23ee1ea88fa95db 0x128c25383a71451) (w 0xebc1d686369453 0x2bd61dd850495e7 0x1fa2501c2231405 0xdbc05c4af786de)) (q (w 0x2be61e78b168173 0x2bee17282e915bd 0x2c16033806b143d 0x44007800b0e59) (w 0x2c0fc472d9192 0x2c40648c98022 0x20364488011001e 0x251c448c1430f99))) (q (q (w 0x181c31849478356 0x22460a888909617 0x21c251cca391611 0x1eb2587c6450c82) (w 0x1efa588c0f501ce 0x1f1a0a3c14702a2 0x3a44324b13828a 0x213a58bc7a70fca)) (q (w 0x2c6658887a501d2 0x275a58ec1c90f21 0x115449049d78022 0xea41d988e89243) (w 0x7ec1e885fe9643 0x23a42fb8585018e 0x130c2438a4715d2 0x248450f8b2106ce)))) (q (q (q (w 0x2c8e22a84ff14fa 0xd32593c0f50575 0x442596c2db038e 0x3400382ed05ca) (w 0x15e42ba862e965f 0xbb4177880c9667 0x2ce624184e2966b 0x2e5a59dc36f0811)) (q (w 0xb8c5cb4b3f8dc6 0x2d0e5dc854e9683 0x17125a2c29d0d01 0x12f45664b4787aa) (w 0x2cf61148b3c959b 0x91a5a5c06d032d 0x1084445878d0126 0x116c5064b53882e))) (q (q (w 0x23604689d896ab 0x2c325abc3cf0d79 0x5343394b5d879e 0x2d7e26e8632829b) (w 0x158c3efc2210fbd 0x2d8e033816e96c3 0x15725b2cb531135 0x14c42184b6b885e)) (q (w 0x2a6c5b6c55d0ab2 0x1e343e58b6f95fa 0x2dce0f2855c96e3 0x21925bac1e50f19) (w 0x2dc444e4b778c7e 0x22840df81cb0386 0x2b8a5b8c1c70f5a 0x2de61a686e112c2))))) (q (q (q (q (w 0x2dee2fc8a5908b9 0x2cb25bec427104d 0x1eb458c82db1306 0x10c42ae4983909e) (w 0x2e1e07986729707 0x8fe10a823f04d1 0x2e2619983351021 0x15624f4c5fb13d1)) (q (w 0x8644514b8d9536 0x226c5a985dd0b36 0x19243258685114a 0x22a44cc834d0dbe) (w 0x22942e68b8c8433 0x158c5e14b8f8c92 0x17725cac8a30442 0x1d9c342864b16ca))) (q (q (w 0xd9c5ca859b0c46 0x22742e388a10b9a 0x2d4c5a188a28ecf 0x226c3428961135a) (w 0x12ec36f86e1114a 0x954324864b097a 0x266419b8981069a 0x181c30786611152)) (q (w 0x22ac44f887b0bf6 0x21943e5831d16ee 0x173c4084b43913a 0x266432488a50ece) (w 0x181c306860f1152 0x2d4e335866d0bf6 0x259a5b2c8a1171d 0x22a44f5876b05f6)))) (q (q (q (w 0x1eb442785fb0c0e 0xbfc0d44967913a 0xbec4be4b8f8d3a 0x2e560d4897d8d42) (w 0x1b645964b9985fa 0x2e8640f83669737 0x16d45d4c6491149 0x544280889a975b)) (q (w 0x8c40984bb1827a 0x9a40c281890092 0x16dc280844f06ce 0x192c452889b0b9a) (w 0x6ac06f807b0c92 0x1a745d68bb10352 0xc64450834d0db2 0x17dc2fa86671712))) (q (q (w 0x163c2b18ba89763 0x16642cd88a30442 0xd3436e89050c46 0x2ec42fd86071152) (w 0x228e5c483190fd6 0x168c3ab85cd0ac9 0x26a458586331356 0x228c16989990c0e)) (q (w 0x226a451cb891142 0x2ede2968bb18c96 0x1d9c40848a39146 0x1d9e32488a50782) (w 0x26643b381e116c9 0x181c306860f1152 0x2edc335866d0bf6 0x2ddc45588651146)))))) (q (q (q (q (q (w 0x2e2408d88108c1f 0x17d45d686668237 0x204621585548ecf 0x2cb436c8b8f1305) (w 0x1eb416d8b191732 0x183c43287eb109e 0xfbc481888a8c1f 0x166425487570b96)) (q (w 0x86458586330f1a 0x171c12e83370552 0x2d4c44e88a10cce 0x2ddc45587cb063a) (w 0x22ac5a98b4310ca 0x8ba10cc86516ee 0x16dc280826914ee 0x1ec452889b0ac6))) (q (q (w 0x50c0d586490c96 0x1a7443287eb0f96 0x26641a686d90ece 0x17d443287cb063a) (w 0x199c12e83370412 0x2ddc455866b0c1e 0x97419b82a916be 0x2ddc455866b0cce)) (q (w 0x15623b3c60f0432 0x26644c084a916ea 0x1d9c2fd86071152 0xc745bb88ab0432) (w 0x866432860f0f96 0x14423883e713c9 0x153c2a680ef01e6 0x2a7c0d5817f02fa)))) (q (q (q (w 0x1b8434e869b12c2 0x1460a186d90db6 0xb4c4cc84df0c65 0x266c1cb8051069a) (w 0x227c43d889d1762 0x1fac427880f1142 0x2ec21f3c507063a 0xf9e1f384718a42)) (q (w 0x227c43d80511139 0x188c1d18471101e 0x26041a686dd120a 0x17ec30388a91332) (w 0x213c10c850707ce 0xc743f58b771156 0x146432860f0f96 0x2e6c0a1869d0dd5))) (q (q (w 0x1fac3e587ad063a 0x213c432860f00a2 0x86632288a680a3 0x85415b43a390ca) (w 0x11c602883a287cf 0xa1a3b3c07b139d 0xf0408d82090d56 0x192432588a51136)) (q (w 0xe8c5bb88ab10ca 0x1ec11f411b88e2 0x1b4c0d5894d0602 0xd3436c869d12fe) (w 0x50c42788a91332 0x19ac12e8a3a847f 0x86411f86071356 0x1fac455811b0f96))))) (q (q (q (q (w 0x21945bb847104d6 0x19c40ef86108237 0x834153819b033e 0xa2400680cb0182) (w 0x97c308423f851e 0x66c0cf81df0513 0x20f400680cb0182 0x19ac33685ed051a)) (q (w 0xc6418e87cb047e 0x22ac43284710236 0x144453411b96ee 0x213c432826b04ea) (w 0x8fe4c187ea80a3 0x67c4b381e30511 0x3406580c10336 0x19b42f6828d107a))) (q (q (w 0x2c64455860f0cd6 0x213c3d682db0fd6 0x8fc18e87cb0632 0x21945bb80510236) (w 0x8fe11482688237 0x46e432811b0431 0x7c407780f313a5 0x5fc3248053153e)) (q (w 0x1a74369869b0602 0x14e0a186d90db6 0x18cc3ab85291761 0x266410c88a10c0e) (w 0x1f2c029834d05a6 0x213c407887b176e 0x1f2a029c5070fd6 0x14e029831d176e)))) (q (q (q (w 0x2edc3e5831d140d 0x14c3d68b1905b6 0x213c43280510236 0x2dc43f58b771156) (w 0x10c2028c3450fd6 0x14e2ac855b09aa 0x53208dc6070cd5 0x3bc5c3414d8292)) (q (w 0x157429a8a3682ff 0x14441a42898ab6 0xa3e2b1830880a3 0x1faa238c60d0cd5) (w 0x116c143460f9632 0xd0402846118be6 0x19c41c4671906a 0x19a23c6c5c513fa))) (q (q (w 0x2e42334c2ad0552 0x1acc585811b0766 0x1f2e2b18ba68f5b 0x9022c0c2150b01) (w 0x906311862708de 0xbac2d084df0c6d 0x213e2918ab6901f 0xd2244ec2831531)) (q (w 0x1de421843498b36 0x228651b8558913f 0x20d2029c1e500a5 0x228e5b887eb068a) (w 0x1f12452c2dd0699 0x18e445b48a985ba 0x9e6405827892cf 0xca6194832d0c09)))))))) (q (q (q (q (q (q (w 0x54a196c0c1026d 0x12520a9c6770d32 0x9e234cc34f06a6 0x2baa13cc1f30176) (w 0xc9a405c0f51576 0x13a453941ff83fe 0x13a62e885c0864f 0x23724b3c63d12cd)) (q (w 0x54a4c1c63b0c72 0xfb24ccc07d00fe 0x2a522f8c5ef0be2 0xdae1b584b1083a) (w 0x259c45d864311c9 0x12c60a28a78883b 0x217a4b3c5a30b29 0x3b450349d38c76))) (q (q (w 0xecc27049fd85b6 0x28ee31986310902 0x126e4f8849b0f49 0x122c58c80ed0f41) (w 0x232600788c894f3 0x2a5630a82ed0c65 0x237254cc2ef026d 0x12c255bc6430c8e)) (q (w 0x273446644b18a1e 0x275e46689d68a1f 0x2aee3cd82dd0f09 0x2eba128c5b904a1) (w 0x2b1a5a1c06b0b72 0x1bba528cae314a2 0x1a02289c5170a26 0x2d4e1a686ef0642)))) (q (q (q (w 0x22ea5b2c8f71515 0x15b431048bb8c7e 0x3d442845718ae2 0x13bc19346219136) (w 0x19643298980864f 0x2b0c193854c8ca7 0x22d432088b6864f 0x1c40ce4659956e)) (q (w 0x22d615387709137 0x6620a8c1511091 0x191444a4ab780e6 0x226e19a889a9587) (w 0x35e06b83330335 0x297a45dc64b1175 0x1df25b8c5cf066a 0x264405c4b7583a2))) (q (q (w 0x12cc3134b77935e 0xdbc2c14b8785ba 0x2e663ae81989713 0x2132454c8a90fb1) (w 0x36409d49f793ee 0xcd4199895a9737 0x2eb6296866c974f 0x4e23e4c1d10f91)) (q (w 0x192439642f385e6 0x192446e472d92b6 0x238246ecb0f10e6 0x445bd46418c82) (w 0x19244494baf8ee2 0x1b5443a489390c6 0x192446f4bb190de 0x19243f248df90ea))))) (q (q (q (q (w 0x18fc4384bb78fee 0x192431d88769777 0x21243248858977b 0x2f1632287f8977f) (w 0x1fb24b4c8bb12d1 0x20aa5e4c7e50c96 0x2392415c95b0c7e 0x21ca5e5c6450c7e)) (q (w 0x2f365e588770c72 0x190e321864b10e5 0x190c4338645116d 0x72c0e987a0979f) (w 0x1ebc32587a697a3 0x2144325884897ab 0x3a425a832697af 0x7240e2879e864f))) (q (q (w 0x1e840e787be97b3 0x12fc43a4bd997b2 0x2f761b4859497b7 0x2f7e25b8259173d) (w 0x1dea5edcbdb0f4d 0x2eea5f0c77f0392 0xf3c26b4bbb977a 0x2f963b889a897c7)) (q (w 0x1acc30d85a709c1 0x19044724be79616 0x2eec47046419306 0xd8427248e1977a) (w 0x260e2ba858c89cb 0x21925f4c3870949 0x192c4464ba99752 0x5144334beb90c6)))) (q (q (q (w 0x1f325f7c7c717db 0x17125f8ca9f11fe 0x104c3b64bf383f2 0x12d4432476d882e) (w 0x27344904bf58f4e 0x2b6a4e6c45502ce 0x193c5dd425f84be 0x15d62ba8b2295b7)) (q (w 0x2e9a53cc2b314f1 0x14bc4df4b238662 0x15b62b68740937f 0x2dba1f4c56f07d1) (w 0x7cc139456f83be 0x17262b885c884e7 0x12c23a0c60d137d 0x74423541c5838a))) (q (q (w 0x12c612c88c888d7 0x218a4dfcaf70fe9 0x27ea57bc86f06de 0x14842aa4b6f86d2) (w 0x1e643228786974f 0x1ee432287a69777 0x1edc32487a697ef 0x1e1c325878e97f3)) (q (w 0x2ff60748a9e97f7 0x138e2ae8ad309c5 0x1562569c1c1153d 0x21ba5ffc5211726) (w 0x1a6443d4c018b1a 0x300e290855a8d33 0x219643284b310d1 0x22aa56cc09715b1)))))) (q (q (q (q (q (w 0x21a2455c8c50966 0x24b23a3c8750e8e 0x301622a8b1f1462 0x301e437864b1165) (w 0x275a5e2cbc50fc9 0x21ba4adc95b0c8a 0x19144604c098c8a 0x191443a4c0b90d2)) (q (w 0x2192607c8e3181b 0x302c60784b30432 0x219643288748433 0x21a4608c649117d) (w 0x305606281f89827 0x104a60bc3691579 0x7e456a45b38b66 0x2bc0c780aa95ab))) (q (q (w 0x30660e987a6831f 0x13a5a5c1df1695 0x1414280843b0a0e 0xa660438298809f) (w 0x2052561cac310c5 0x4c240ac8090c96 0x1c341204c1b83be 0xb8617086788483)) (q (w 0x17da386c24b168d 0x77c0cb4b478896 0x30761a08004832f 0x307e0e881cb0f7d) (w 0x1fd2610c52d09fd 0x72c37b4c238396 0x18e0358062984b 0x2a2613c0430155)))) (q (q (q (w 0x309c3dc40a980f6 0xa9c3574c278f32 0x2a3431f8af68d5f 0x1a40308674951b) (w 0x30a6154833695ef 0x30ae06580cd0bf1 0x1dea616c63f1131 0x72c5e44c2f83a6)) (q (w 0x30ce0e587f29863 0x30d652283370cd5 0x298a61bc6070a42 0x71c3d54c39830a) (w 0xd6c2e68aee9877 0x2d1e3068b46987b 0xa0e14184590bf1 0x30fe21787930855))) (q (q (w 0x4ca620c3cb09f9 0x5b42804c4388fe 0x2a942804c458796 0x260c2a24c4787a2) (w 0x260e22b8a0c8a8b 0x28c2506cc411509 0xfbc5c943c5878a 0x183e53c860e9883)) (q (w 0x14fa53cc4f50779 0x49e0f081270d66 0x4245188455163d 0x1e7229fc4c1130e) (w 0x41c0504c4983ba 0x2b561018ad48143 0x1282625c6e30eed 0x7f456a44a18706))))) (q (q (q (q (w 0x313649288e895ab 0x25c2328c31f0ca1 0x2e323c9c42f0f26 0x30c06d4b8d884e) (w 0x314612681f8989f 0x4cc09c82ab01b9 0x1e9c0e687c698a7 0xb401484a498ab)) (q (w 0x1df60e1877c98af 0x1fba62cc1e30f0d 0x2c765f087b1163a 0x1ec245fc1cb117d) (w 0x72c3f64be1838e 0x317645f87f698b7 0x317e3f681c30f99 0x123cfc1c70f3d))) (q (q (w 0x39c47c4c61868a 0x15cc3a24c63965a 0x30be61787908e8b 0xb0a632cc5b1159) (w 0x2ccc52142c3818e 0x18bc2c285f29487 0x1574218878e8b0b 0x1e7e0e1879e98cf)) (q (w 0x31a637182db172d 0x250a5b9c43316e5 0x70c3f749438706 0x26f2635cc1f0f9e) (w 0x26140d44c6d85f2 0x35407c8132930b 0xd9c1a1891498df 0x15dc1fc8ba3068a)))) (q (q (q (w 0x100e1f885630806 0x158c1fc8ba30a79 0xb744c2491587e2 0x85411380df10a2) (w 0x158c1c08bc3094a 0x2dcc5fd4c719172 0x2dcc5ea4c7397aa 0x5f43138bfb0232)) (q (w 0x1a7434d890517e2 0xd3436c86db0dba 0x466448831d05f2 0x166c08c82e318e5) (w 0x1fb44488c711166 0x14cc29b87cd18c2 0x192c45888b9115a 0x31b445d82f90a0e))) (q (q (w 0x5f61ad87488233 0x214418e82dd16f1 0x192c44688b90f9a 0x1b6e08c85070686) (w 0xe4c03d803914dd 0x37c34484a5128e 0x108457184eb0e56 0x22442d78bfb0f5e)) (q (w 0x22e43e687ed063a 0x14f436d864b111a 0x24540be892d08f6 0x31b445d82f90a0e) (w 0x1c9c1190a86 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,174),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,80274013634694),(12,1139547609419415733),(15,8966090515553747280019),(21,1058472916629209118),(35,954875282531164297),(38,62871522074282909435568268),(39,542278793642921171429886263318),(40,117660227911766),(41,1026944424863801489),(45,9335174022963675136160),(46,3579064710502537543712),(49,114363102224523),(64,1058460275534569670),(70,1040445877024596103),(74,16926990841650492131713038),(79,136355885326525),(80,1094493471136538771),(84,7674566190327542120463),(92,3813882065134531181969828853543102339344777250),(104,936862535436583047),(107,76472675473257231524511897),(113,9003105606939157643476),(114,1026942225773822109),(117,76473745623141674552754376),(126,716156463526002742),(130,8966104026902922125513),(132,626472622208501129055070486728),(134,1049465170907709608),(137,963870386419859607),(138,9335146994218279608473),(140,5030639287365902246972642015272992),(141,1139547611231649980),(147,41377150551479012773752150068397547671),(154,1585320401323098191),(163,711654509138894875),(166,117570471193471488694116358),(168,6863008500583537827867),(169,1825580289944514897476308764278790),(184,1139544312226742453),(190,1008927827197239452),(191,117570471175457090184601610),(199,7674696801314141225096),(203,56825306493165181198278796),(217,8707921672962785788108),(221,66498705325465972417650828),(226,3579078226246335963158),(248,163834346430474),(251,91819019944070),(252,94018043199622),(253,98416089710726),(254,124804368777350),(255,37480390031619712922959900),(256,92918531571846),(257,95117554827398),(258,99515601338502),(265,194621209395299),(268,9150675054829426393177),(269,161635054706694),(275,972895730301067431),(278,8523413684433464967302),(279,1035927981128999046),(287,1040427732599685255),(288,7626493056676983223133020365422626),(290,4908907690333666459953158031581330),(291,1058466322915647630),(295,837765199746654346),(296,8744671017331739418762),(297,130305752514731),(303,130302598029450),(311,8486479672687237652682),(313,30225580726326077035724806),(316,282270278373146871828672757766),(317,1013423729169260689),(318,138550948642846),(321,1094498968694874259),(323,837769598330101906),(324,9187505493131415257245),(325,1103514961828012178),(326,134704335896755),(327,9335174031210683621558),(331,25942769225122153660684405521167855158816384720922),(332,1058460275534078091),(335,1058466323519676623),(346,74962366992199753001402566),(353,102266997989527),(354,8929215044004330725581),(356,851275998628765834),(357,1094498968695120058),(359,9150422813659485626426),(364,8929215044004330766538),(368,1747463182584586274),(371,55314591967526261657600136),(377,5030572426815351926442546225660040),(378,136351858475160),(379,138554371571893),(387,1067481768171782315),(388,9335174031210683580598),(390,59487902321023029766053903818063274063),(392,116009685147786),(393,819742553087795254),(394,128655075008566),(403,3579078225696647274521),(404,6973711533059362496566),(405,1139531116342124691),(406,65288783467237556555505800),(420,1693419988130259005),(428,1062978718233125003),(437,3579060206902842753046),(438,36574286156395326617550880),(440,76473745663674071132086487),(442,1121529913046376658),(443,8671005660219488985293),(444,12027736550504451858438),(447,927841585306673206),(450,9150548930945954291766),(456,136355079921832),(457,41210997042101471207199943868765659168),(465,133055269781590),(469,1117015863091470423),(478,1135036313882042570),(480,1139539913106366621),(481,12175328519691929477130),(482,68917073739274662092333259),(499,1396207697464320050),(500,37480722275694266527842370),(502,9187577560622870315190),(504,73450951463264434129682638),(513,42041764574133293921150175560930541727),(524,76171514204269013838307544),(525,4464634531228745654297),(526,16913416410),(527,9187577560622870315189),(532,851282596369686674),(533,1026944424327389391),(534,6715331001493094449206),(536,1026944424327389329),(543,1121521666105204940),(545,1013428126947156118),(546,3579060207452397232153),(547,12470512453668838203410),(550,118211795427475),(562,117112015798416),(565,563003285641297949),(566,15101239470),(568,1139544311153205436),(578,455616342022563348727372857480),(589,136351656902713),(592,7969961829224621981831),(598,1058459725644046478),(600,1067478468093370536),(603,1094503917571096746),(609,1026942225639629000),(619,8670987639222433071242),(625,74961702814824861019668632),(626,9150593986187239162008),(628,1058458625931321514),(629,29319845686869884500394006),(641,75264192600716640590979254),(647,15369650290),(648,1855551769711738909),(649,123314123386407213708361757),(650,972895730972352647),(652,12987070831177165439005),(653,2515266406971510306941989988876316),(665,1139536065151606984),(671,5132063719016052093979966962327752),(674,1117019716349272262),(675,9187573052624927908041),(676,102266796220470),(681,454634856505781752285016908601761049657410),(688,1067478470241165512),(690,15705358563),(691,16242229475),(692,3579060201952221806617),(694,4427691511731091570722),(695,1026944420635943057),(696,206716307021912),(698,1094502817254269082),(703,133604757094517),(704,1612380482799722566),(706,75264635376620353927921863),(708,128106460790951),(709,124807925784691),(712,8560329705973257461929),(718,3579082724901047025696),(719,1621361843598311496),(722,8560329705972183711912),(724,128108541313192),(725,136355079848104),(727,544988887400284185),(728,1139547610359202005),(729,936862535235289233),(740,62476231120297846563851675032787419202),(741,3984965147614729855008),(745,123615100291544634567647238),(746,1139544861848338604),(747,138554371571884),(748,1026944424931295389),(752,1058459725644292241),(753,1040445326933483655),(760,9187573052623585460403),(766,13872496542212319518776),(767,8597218685024632193230),(768,1089990971021205705),(769,1040450275608019079),(770,819754099772031030),(775,7896026205551489114135),(776,604188189753721874775044161715),(780,1117027414004367540),(781,133605831155925),(782,1135043461982617780),(784,8043744286519219970071),(789,75264598357019869989716118),(790,15638143161),(800,16913416426),(801,16241868891),(806,15053101673180065120314),(808,37783174879837282938126358),(809,4612231005115496464416),(811,12215115830),(812,16242262234),(813,66196326350660617758793871),(814,1094503917571219669),(817,851278747542053002),(820,139104060121269),(824,14362820694),(825,14351864145614343323654),(826,8486466158039661658246),(827,14647012050793696149510),(828,213311967100962),(829,34458075469069042502090770),(830,14942159955973048975366),(831,123615100178952994481725446),(832,224856839192610),(833,3449143),(834,3481969),(835,3514655),(836,3547423),(838,932356186829086859),(839,3318037),(841,3449113),(842,3514649),(843,3547417),(844,188030850195478),(845,3416349),(846,3383583),(850,76473745632148873740386504),(851,981904030141407378),(852,216060746170402),(853,1094495670428213395),(854,14610379815411035881530),(855,139102986346675),(856,1544788004408262687),(857,1139547611231617208),(858,8412728729038447386839),(860,1103511116020621519),(861,1657393389329047629),(862,120960977551507),(864,1044962122311000233),(865,12618009843415447429145),(866,1819518576525467666),(867,3187015),(868,2892087),(869,8412701696994047139994),(872,3547447),(873,3383611),(874,1693419988130259000),(875,80273610948675),(881,3547457),(882,3252579),(883,1040449725315375251),(884,11807055738833969020960),(885,10551785325185745502233),(886,14942313105852063088706),(887,15052993570294320398402),(888,3318099),(889,3187019),(891,711649014735487006),(893,65894353330339971014918343),(895,3481935),(896,3514703),(898,3187027),(899,1121523315305160857),(900,1089951383434608754),(902,1058470171944280203),(903,2515308503280075497729613917339700),(905,879038377109672928293121785926),(907,3416411),(908,1544801199621603384),(909,968389381894381703),(910,702641815480746012),(912,1040445877025063113),(915,71032730754029767500349595),(916,1116972981198831736),(918,1053944579467083944),(919,1544791853705740358),(922,37481017459632091190165538),(923,3579064710502537232398),(924,1013430876330262673),(928,9335147004664445837516),(929,8117414157133615882380),(930,1058471821144867020),(931,5030592235062102064729209459638304),(933,9298253517067185127626),(935,601709892008019875145216278732),(936,837771247731761298),(937,4949509608749678313494165252734998),(938,10551929453568162258958),(939,1121521666105114777),(940,708168201471382084932696539167),(941,1616849446132883526),(942,125359158403281),(943,129207784546474),(945,11437373169657520209951),(946,601707171482019217629267410998),(947,1504280897133338698),(950,891791900586811473),(951,544755278406032920444406988938),(952,1026919683100868776),(953,1121514518809747640),(954,62871780391747587306209334),(955,1441184320109936669),(956,1013428677710037149),(958,85771570913311),(960,96218677100583),(966,71032804635591001771688075),(969,1013431426891784399),(975,85772107784223),(982,76473745663674069051441309),(992,968388282986668167),(993,9335079442422691332250),(996,927827291655487521),(997,9335147005214604058805),(1007,1121523315976298665),(1008,123155906691105),(1023,38219138714800128892264596842663231622),(1024,972895730300936330),(1026,819735405792378934),(1028,837749804301860922),(1029,26296202859679909463449626),(1030,927840490828922958),(1031,1121523314298642585),(1032,8412728728488490205391),(1034,981886983147176070),(1036,1008886590141939808),(1039,1139539913106628796),(1041,918845935957803149),(1043,8486488679886492393677),(1045,1135009372759752872),(1047,2213857014314589954070),(1051,98416425255046),(1052,8412701699742960402574),(1053,8412728727934975844506),(1054,8966135548799832473746),(1055,8523422700980246069390),(1056,8486470663288824971407),(1059,73450730012249808406995078),(1063,1013430326641533073),(1074,9150593984536695742522),(1096,981870484633411611),(1097,128656686399566),(1101,76472675437228434505547921),(1102,1094498968963309715),(1103,68917073725759464559321233),(1104,9187505493132220924064),(1105,14362001441),(1106,1441218405239021600),(1108,1116992773615460380),(1109,9298167937122211668057),(1114,1103507265045233832),(1117,16913219643),(1119,1053965465220816927),(1124,1026919682631098536),(1130,1117021365884239977),(1134,16242262202),(1135,136355146842232),(1136,16913350842),(1140,1094495120471548102),(1141,1139539913106604205),(1142,1504255607157899334),(1143,196819561537571),(1144,8412728725739174199456),(1145,113813011112078),(1146,3383655),(1147,2629919),(1148,1445673074652561430),(1149,1058466323049701515),(1150,1117019166458323040),(1151,10551947470165694996502),(1152,1094498968963571890),(1153,932357836364963985),(1154,3449209),(1155,3088705),(1156,73450582456316567458594962),(1157,3088753),(1158,9150593986187708997784),(1159,1094503917638443206),(1160,1026940026482163865),(1161,981868288160776225),(1162,42041764574133294031844151901581590684),(1163,36573806509514864780902425),(1164,36574286124865180886564896),(1165,1585320401054597151),(1166,1693419988130259032),(1167,2892063),(1168,8966144560948835467414),(1169,1139547610493149365),(1170,8523422700980582056135),(1171,1139539913509396685),(1172,1139544312226996437),(1173,3481959),(1174,8486475169637500305608),(1175,1058466873409683663),(1176,9150625517433353994438),(1177,1094495670428688586),(1178,76473561110659443088392348),(1179,1026940026280878283),(1180,8412692695292820635790),(1181,3984965138268276998214),(1182,1026937277300465809),(1183,1044962121573064870),(1184,65288783476248604570755208),(1185,8412683683695116361863),(1186,14631256171),(1187,86446239585456102966550542),(1188,1139531666299461789),(1189,1139536064614637756),(1190,1396182408629731366),(1191,118211527385238),(1192,3984965147614998364240),(1193,10551974489564368805902),(1194,128107534688406),(1195,139104596893867),(1196,9187577545776375971992),(1197,1089973376486047912),(1198,1121523864993988761),(1199,1139547611231568050),(1200,3514721),(1201,2892097),(1202,1040450275608436886),(1203,1121523314097201318),(1204,16913219770),(1205,707150362641645626),(1206,8265136760946588352608),(1207,1134987379708313724),(1208,8412728729038447321295),(1209,9335079445721628926112),(1210,1040449725382910154),(1211,1139531116141191322),(1212,139103590367388),(1213,1139531115805270173),(1214,10588705850325903794198),(1215,3383607),(1216,4464634531777025081376),(1217,990912328974688403),(1218,16926990787607296603275286),(1219,16980418780),(1220,76472860111866094232944800),(1221,3449175),(1222,2810143),(1223,26599578080260235488083990),(1224,3383639),(1225,76473524235186243397812378),(1226,2547999),(1227,26599578134329822517215302),(1228,14955417426364607916704153666395979791),(1229,1139536064883155144),(1230,9150593984536427307062),(1231,16912957584),(1232,1117015865104793657),(1233,14315123807345938333762),(1234,16309330098),(1235,9298095864136219066504),(1236,1139547611231699122),(1237,1139547611231781084),(1238,1094504467595583658),(1239,3383631),(1240,12617969311018801094687),(1241,968388282987126926),(1242,1139547611231748312),(1243,2744607),(1244,2941271),(1245,1058469622188712090),(1246,15705260218),(1247,8486430102296889712670),(1248,990912328639307915),(1249,1044962120432017583),(1250,138548934582331),(1251,1089973374874959933),(1252,26296202859679909463449614),(1253,187),(1254,8966104026349407748235),(1255,1504255607157899278),(1256,129206173802669),(1257,138550679789622),(1258,123159598211216),(1259,1089970077414260850),(1260,1040445877024571527),(1261,136351858475181),(1262,65289669010057027776749704),(1263,118211594018951),(1264,932325396946477086),(1265,36574286124867380446691360),(1266,2028448957264014187361744988487686),(1267,30225580694789332557447174),(1268,1693488165703065656),(1269,13872496542762679066649),(1270,936862532081139847),(1271,9298167940976341516444),(1272,136349642858551),(1273,136351858450599),(1274,990912328639144095),(1275,1117005969499996217),(1276,129207784136843),(1277,1058466322848465038),(1278,3210003715043029680153),(1279,1693419987257720888),(1280,139102985822317),(1281,69823804974949733793865862),(1282,9335079442422691348680),(1283,2213861520664204410902),(1284,1094503917571063974),(1285,139102986403957),(1286,8634067138824709456011),(1287,1094503917638443174),(1288,139104060407989),(1289,1094495670428672202),(1290,1103514963975757970),(1291,1058466323049865370),(1292,267426484357418296469126529103),(1293,995415378779332754),(1294,1013428127551529110),(1295,1094495120404332698),(1296,3449191),(1297,1040449725315760270),(1298,65289410570967669760229511),(1299,118211594215559),(1300,8412710711340798935190),(1301,8412710711340798976150),(1302,972895731106144403),(1303,9298276039463033012434),(1304,1026944424662982860),(1305,968389382498336903),(1306,564568668109027016408521334934),(1307,1121521666642092236),(1308,68916926151810173283926151),(1309,75264635291046463315312792),(1310,1026944424931451080),(1311,13872496542762007986201),(1312,828755251309903977),(1313,1121530463070650568),(1314,139104597278893),(1315,133605831188693),(1316,136905573728361),(1317,123709823721632),(1318,1139539913509036205),(1319,9150566928848098377817),(1320,3984965147614998290464),(1321,1094495120471548054),(1322,8301958174457740894356),(1323,1139539913039519898),(1324,133605831123122),(1325,1094498968963555482),(1326,1058466322915647686),(1327,1139547611231781052),(1328,12986944727638752886809),(1329,1139544861244612796),(1330,1121530462063894697),(1331,7600878270131204579382),(1332,136905573990569),(1333,118211594494102),(1334,51989713904173907562283144),(1336,29319845718421472788291606),(1337,26599578134303431016529942),(1338,1067481219825541326),(1339,837756402579759239),(1340,9298217483321692872915),(1341,73450914556265487358607560),(1342,120410617782426),(1343,10551929440923711389721),(1344,127007620407462),(1345,1099011915513651410),(1346,8634067138824709456076),(1347,1058466873409249419),(1348,8670996655768945770638),(1349,1441220603993653277),(1350,9298194954326089850951),(1351,1013431425616298014),(1352,1139544312227045589),(1353,1544788004408262688),(1354,1139547609419391129),(1355,1117019716348870822),(1356,75263602025642968384438408),(1357,1026944424662892697),(1358,1292586425275514912),(1359,10551803340134145040406),(1360,1094498969366208720),(1361,1040449725517127830),(1362,114363102093451),(1363,7490215850328657715346),(1364,990912328639144093),(1365,222108060123170),(1366,1139544860908757149),(1367,1135043460975263849),(1368,1950088878576943126),(1369,9187577560622870356153),(1370,29319698112943136233275424),(1371,66498483964537087903039633),(1372,76473745663678469782593736),(1373,136351656837177),(1374,1612355193965133894),(1375,1139544861848600780),(1376,1094503917571219657),(1377,133054732910670),(1378,29319698112917294823981078),(1379,1657384043480358991),(1380,26599578080272879938953242),(1381,8707921672960638042284),(1382,12987052816778052313120),(1383,1121523863249158325),(1384,1121529911972389045),(1385,10551803339584254976022),(1386,1135036308512653446),(1387,1117025763930816617),(1388,8671005660219421614219),(1389,15704998013),(1390,194071050911824),(1391,124806650757288),(1392,614089292400864661346956189867),(1393,1585320401323024416),(1394,138553096126494),(1395,1099011914909573335),(1396,1094495120471548039),(1397,10551929453568162258970),(1398,990912328102273181),(1399,9335151509363786260680),(1400,12322888965331752706122),(1401,136903225057464),(1402,120410617364555),(1403,8486466158036507517062),(1404,71032878391039350506381512),(1405,1121521114201645228),(1406,123708816728209),(1407,3514711),(1408,1040450275608510671),(1409,1589839391696879645),(1410,1094495120404078731),(1411,202324166148200),(1412,118761685926023),(1413,1139547611231748280),(1414,114363102478471),(1415,15704998003),(1416,963853886832238615),(1417,6862891406993494630427),(1418,130306826453197),(1419,7896044219949998620695),(1420,963870386016215063),(1421,1121523865061089449),(1422,1008893188151312417),(1423,1058469622188753101),(1424,1094502817254269129),(1425,1139514620849135674),(1426,1121520017039089872),(1427,11437373169657520111647),(1428,1121523315976634537),(1429,1612413468148555846),(1430,1441184869798633497),(1431,9187311814154826997899),(1432,1121529913046130869),(1433,16711983320),(1434,9187406391946964574286),(1435,8560329705974331457736),(1436,9150688561780017922200),(1437,12322888959833724805134),(1438,1040455772629491847),(1439,1950111968992362521),(1440,1441218407722090521),(1441,130305953980587),(1442,1842036575736143906),(1443,1139544310817661106),(1444,120960976576539),(1445,56825306493165181198278795),(1446,157783945576480),(1447,26599578134303431016529945),(1448,6775144348107096136484854834585618),(1449,53171148280353898930339656251904098333),(1450,1094495670428459155),(1451,1058466873409659027),(1452,1139544860908806301),(1453,138554371571883),(1454,1058466322915647623),(1455,1121530462734844057),(1456,9187573052624927580329),(1457,6862958997828122402962),(1458,1292601816290426909),(1459,931027632943218496799532056608),(1460,103674724075314193145200672),(1461,1013428677307007121),(1462,8412728726285708402833),(1463,1058466322848006215),(1464,9335174031210683146397),(1465,1013428676904296593),(1466,85771571437601),(1467,562165413741641321675455296180960576946210),(1469,8966135553199758000274),(1470,8486515704233438339277),(1471,120960976576587),(1472,13208337187768711700559),(1473,8412728726289198088337),(1474,9335169527061367455956),(1475,13872496536165609562167),(1476,13208332681419566997542),(1477,827042477460455760500823244872),(1478,68917073743773863135936665),(1479,15237276345301798739990),(1480,1139536064882999453),(1481,9335169527061367455961),(1482,151046518514938761147261861910),(1483,1441205211099496473),(1484,564566249851307184059699069068),(1485,65289853400915678606860424),(1486,623996742166823858302160109778),(1487,1094504467595583690),(1488,76473229087281614337671356),(1489,1139544311555875029),(1490,1139544311555596466),(1491,1139534415481471184),(1492,128657223270486),(1493,8296332496021207130562548075782162),(1494,1139540462795194525),(1495,601707776203323071159241900200),(1496,113648177664765879021682744),(1497,1040449725516685447),(1498,827043686533867342118183862342),(1499,128655343992862),(1500,500916249595990120877827675837286534676546),(1501,16241868944),(1502,16912957547),(1503,128655344189494),(1504,3579082729847909711904),(1505,127008761258150),(1506,133053390503966),(1507,8966104026352293486731),(1508,119859250970654),(1509,16913416251),(1510,16913416378),(1511,16242131130),(1512,86871619936289),(1513,1058470172011749515),(1514,119859250921496),(1515,119859251167286),(1516,711654513232846881),(1517,9150422813660022513722),(1518,127558852329543),(1519,1094503917571096749),(1520,1008889885857423391),(1521,71032730817082911062605962),(1522,626472924476817994559859818664),(1523,5132066197314019215469570044534936),(1524,1040450275608486038),(1525,119860593377358),(1526,8043618117555973234715),(1527,8043618171433854951451),(1528,86446239585456102966550550),(1529,8670987639219748421766),(1530,7896044216647773003834),(1531,133053390454808),(1532,128655343943704),(1533,14631256208),(1534,86441406101644783734988825),(1535,76473708765686722534793376),(1536,8560307172581151916090),(1537,1139534415481405600),(1538,4929207435027467398317500863725768),(1539,126458468450406),(1540,126456320385126),(1541,133055940870240),(1542,136351925076083),(1543,136355683713144),(1544,128657893621819),(1545,128657894359136),(1546,770200758566076550),(1547,1612398076126617698),(1548,837753100084658209),(1549,55616380669045303128760456),(1550,183),(1551,86871888371745),(1552,1139531116342124698),(1553,1035914782559707169),(1554,5829828728713110102049),(1555,73147686693406139990556696),(1556,851282596570955932),(1557,133605830647955),(1558,138552290164795),(1559,123155504037921),(1560,981886983952146465),(1561,125904685375521),(1562,9335151500564874297500),(1563,626472924476804479913089728668),(1564,76473561115163589048770715),(1565,927825091356794911),(1566,9335151508814030446797),(1567,123709286916303),(1568,76473708765677925904785611),(1569,65289853522512868277403784),(1570,990912328303599755),(1571,990912328505090187),(1572,1135030811961319548),(1573,1950091078002802717),(1574,601708682971479263127449272524),(1575,954879131560116373),(1576,1058448728246075526),(1577,534854175943384603354314457224),(1578,837755302798901281),(1579,118761685377159),(1580,1013412181545558074),(1581,981871586695659553),(1582,1053965468711075873),(1583,981871590655082529),(1584,159),(1585,2213857004418918203417),(1586,1008926173902356513),(1587,68917073734770512507437146),(1588,1950111968992354329),(1589,123155906789409),(1590,15705260091),(1591,65289927079803932852248712)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404126 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15cc2bc82870be9 0x1b6e1a18b910422 0x21423a4c1930161 0x89c39580df1562) (w 0x2b8c13584a5042a 0x2e442fa83811786 0x192c2bb865f111a 0x22ec28383f10ac6)) (q (w 0x29be21087e8844f 0xbf40a682e10699 0xdcc25280df09d6 0x6cc2af8abd06d2) (w 0x23d434285dd0b8e 0x1cac38f87250dc6 0x1fb42108ae30b36 0x204c44688b91166))) (q (q (w 0x141c325887d115e 0x318411388bb0a76 0x46663681190726 0x22c4456852f18cd) (w 0x22ec08c81bf0c96 0x192c0e887cc844f 0x1b6a170c2270232 0x2865c88c330142)) (q (w 0x27cc3b880451281 0x1f845e8890f046a 0x165c2e7865f0bea 0xfc42b184030702) (w 0xdce1af8543037e 0x1144a787490265 0x244c3c78c5b01fe 0x89c17080a10c96)))) (q (q (q (w 0x4640df88bb05f2 0x4663038ab28143 0x1fb418e8b4d153d 0x6fc0da864b0f9a) (w 0xebc4aa805b01be 0x181c3178b330a66 0x290a113c6b305a6 0x464303822702fa)) (q (w 0x192c45642278d66 0x1b8c17e834c85c3 0x108457184eb0e56 0xb84325888d0fda) (w 0x2b7a1c9c0df05a6 0xbb4175830916e2 0x31841c982e117a2 0x89c29b8b9112aa))) (q (q (w 0x2ccc359850718da 0x284303862f14d2 0x1d444a040a19176 0x131c2994227850e) (w 0x2142201c9790727 0x1b8c1a682dd0682 0xc742a6872b000a 0x22e445687cd03a2)) (q (w 0xbe428384030c96 0x100e05084a91176 0x245c4598ac11379 0x108448987af05c6) (w 0x22e44568b911222 0x14ec32588b1111a 0x22ec17c84030a6e 0x10843e444038142))))) (q (q (q (q (w 0x2142297c54d0a96 0x1b8c5cb82db183a 0xc64254852f0e56 0x192c45684d10f5e) (w 0x22ec3038481126a 0x28420184c90a0e 0x14ec3a28b908a5f 0x100c2668c6d0a5e)) (q (w 0x1efa050c8bb0142 0x100e3cf87a1039a 0x259a297c1c30fb5 0x8a42cb46db8442) (w 0x12044964725871a 0xcf44b4474588f6 0x191c4334749800a 0x37c4c2478f90e2))) (q (q (w 0xe045e184a5042a 0x2414120479f8ac6 0x318c3e6c6a10642 0x21c60e182dd0dd6) (w 0x21c43d38b730f0d 0x70c3cf886f0b36 0x177c1a287e5028a 0x21ac43388070c9e)) (q (w 0x2124002887505ba 0x97c055479f8f8e 0x79c52f8b2f18ae 0x6d44ac82f10222) (w 0x17fc02d8459024e 0x18bc4aa83b7075e 0x181c2a386b314ca 0x21b41c985330f3e)))) (q (q (q (w 0x2843a4878f0a6e 0x1cac18c8c68836b 0x13442a689350f4e 0x74428384a90902) (w 0x2d4a0f3c8690f8e 0x1cac25d84bd0dc6 0xf742cd8ae30e8e 0x21ac43188070a0e)) (q (w 0x1f1c0e8887510c2 0x1d2448a886f10d2 0x1d1429e425f8142 0x1d240be891504be) (w 0x212416e89bd036a 0x294212fc0a110ea 0x171c1b9890f0b32 0x141c1f88ac10702))) (q (q (w 0x2844368b9110c6 0xa740ff43738e92 0x24141a6829d9762 0x2b8c39587230dc6) (w 0x201c32787e50396 0x212416e886b10c6 0x141c630817510ea 0x26f412f83730e92)) (q (w 0x97e05081b510d2 0x181c0be81e71485 0x171c60c8a5083cf 0x18bc33482ed0b32) (w 0x10fc5328adf0d66 0x79c29d8b9116e2 0x21a4424886d0a0e 0x97c14783090c0e)))))) (q (q (q (q (q (w 0x28443181b5137a 0x1572050c9cb0e92 0x20b20dac43303ba 0x1f2444741dd867a) (w 0x97e19e883283cf 0xdce46181cb0ff5 0xe4e42981cb0fc5 0x14ee5e88be10fdd)) (q (w 0x2f9218ac31510a1 0x3074050454795be 0x17fe1718b4c8143 0x1e023a3c77d0efd) (w 0x1b440d682bb00f6 0x183c3f147498d12 0x1cbc247460f9632 0x1df615f87508e5f))) (q (q (w 0x1e06071860b175d 0xee23c7c98d0929 0x1fa2010c02d0042 0x1e7e445884d1392) (w 0x1f260d488ff1625 0x1e62438c2690009 0xd14421488d8126 0x22ee0f187989167)) (q (w 0x154247fc2ad05e1 0xd04421491392c6 0x24b61db8636922b 0x18cc168833b0519) (w 0xb4630a85d4851b 0x27922eac9b7139d 0x6a223ac475016a 0x2d6070811f016a)))) (q (q (q (w 0x72c4a0c8b30ff1 0x6643ae813a929f 0x2f34554841c92ab 0x1f5c0e1894092cf) (w 0x253c46088cd0ade 0xd143fc49418f32 0x210c4a087b9038e 0x1b40ab81989283)) (q (w 0xc642ff8a7e82af 0x298c3dc88e3114e 0x120c26a84d30982 0x29fc25388a68bff) (w 0x235a4a7c0df1282 0x229c01a8af10452 0x253c3dc89110072 0x37c1b48689135e))) (q (q (w 0x2b1455a872b0e3e 0x108403d80050aa2 0x1e642ff88c10e6e 0x1c243fc83cf112a) (w 0xeec09e815911ba 0x28146108aa902ba 0xd742548941119a 0x17fe23c896706c2)) (q (w 0x22542e4808d15ad 0x105c21084250846 0x241438f85510f32 0x250444286a10d3a) (w 0x2b5c2e5408d91c6 0x17fc5ac8bce8847 0x109623c89670906 0x67c0cd81d500ed))))) (q (q (q (q (w 0x233406182448b93 0x2d042108912848b 0x10fc3dc88c111c6 0x12a446689111462) (w 0x216c3ac89b08bff 0x1a244c888d71386 0x2ad4395871f06de 0xecc21080050aa2)) (q (w 0xf2444a8367074e 0x23345e788dd079e 0x1d661dd84a91282 0x16e430c82a7062d) (w 0x13ca153cb930cd6 0x23438b843d0a12 0x56c0d587090d3e 0x1ec3ab82a7027a))) (q (q (w 0xf5c19384130f72 0x12a44a088b70cb2 0xcc432789370776 0xe9c45987f90eb2) (w 0x236466842506ce 0xcf412b82510cd9 0x33c0618317033e 0xcc4554816308be)) (q (w 0x196440f808c82b7 0x10943ac833102b6 0x230445388b30ff2 0x56e19e8842811b) (w 0x2360468251979a 0x28fa12bc6890359 0x1a7448286d90dd2 0x156a153c2e30d42)))) (q (q (q (w 0x233449b808d1176 0x1324620408d884a 0x108a193c8cd1462 0x16d400287090e4a) (w 0xf5c1ec84ff08ae 0x1ec09e8413112a 0x12a44a081ad0352 0x171c19388c1126e)) (q (w 0x23341f78367074e 0x241436c8b66864f 0x216a211c6a10d3a 0xc9c073843d922a) (w 0x12a44a082e30846 0x109447188b30ff2 0x2e4c1f789110f72 0x2372193c08d119a))) (q (q (w 0x19b41988bcf0792 0x2334193843f07de 0x1072046c251011a 0x2462128cbcd15da) (w 0x17fc21083191416 0x238c52e82e3112a 0x10fc1d687b91182 0x23341b389111462)) (q (w 0x4c448643278952 0x1b6c11c823b0212 0x6240c589d707fe 0x165440f8333030a) (w 0x173449385670452 0xf04421832706b6 0x140424c84970e12 0x237427e86bd05b2))))))) (q (q (q (q (q (q (w 0x234128815b179e 0x56e4a088cd084a 0xc5c19d828b0cd5 0x57c20e8331049a) (w 0x9360068a87179e 0x67c18b82a50489 0x2bb423c805f00d6 0x57c1988c451552)) (q (w 0x93432088dd0cb2 0x249c1b3405f82b6 0x23344cd84fd0892 0x10842aa88c082b7) (w 0xe9c52e4245882e 0x10842a84251875a 0x10ec4c884908517 0xcce3c781ae864f))) (q (q (w 0x2c219dc1431015 0x1a240d5441d84b6 0x2dfc24a44258e06 0x1b3c37f8aff080a) (w 0x26dc57544f38d9a 0x13fc1dd813d080a 0xbb446445ff89fa 0x61419b464185de)) (q (w 0x14dc0f185588cb3 0x18541548a628d9b 0x109621284068dd3 0x1bfc24a8b7f0815) (w 0x3d435086a31316 0x266c33547178eaa 0x21a43bb87ce8e4b 0x2fc43e488668eb3)))) (q (q (q (w 0x16f41f581b28eef 0x207e12f88928f93 0x255c52284f50b85 0xa044068beb0b9e) (w 0x17d418482e50472 0x1acc4da86070be6 0x191412f88628503 0x97e40f8281112a)) (q (w 0x222c44784b5009d 0x1ba427b8b11038e 0x46c2fb87e91642 0x21341a28beb0f56) (w 0xcf459a82a90542 0x173c2da8adf15f6 0x170e11c85670c0e 0xd042fb826b0f3d))) (q (q (w 0x13d4590807b011e 0x2fac61b81e70156 0xcbc5b8825b13a2 0x297c4d5866915be) (w 0xebc419878b0b86 0xb4c11c8a43076e 0x159c35989b50c0e 0xa02047c81f04be)) (q (w 0xcf4431425b8ac6 0x96e12d88950c8a 0x20cc12d833d1125 0x71c631408f811e) (w 0x2cdc1d2858c84b7 0xa060e38a7e84bf 0x2c2197c535156d 0x2c229ac039037e))))) (q (q (q (q (w 0x10c405845c380e6 0xf408082e68f17 0x1436286854c85cf 0x2bc0c380290265) (w 0x2e623cfc0390162 0x176c2a8480d8146 0x1a74482871f0c4e 0x3540cc481f8d42)) (q (w 0x222e1548ace9067 0x18da459c38b03f1 0x1aca45dc62f11fe 0x136c5b948ff8eae) (w 0x244e0298533121b 0xd22168c20d05a1 0xfd441343498bf6 0x20d248ac667157e))) (q (q (w 0x1562028c051067a 0x6b43f14835947a 0x21744ff8856929f 0x11045a88bb492cf) (w 0x26445bb848f06ae 0x1c7c3258649135e 0x279a220c36f0aa2 0x2d408f80170536)) (q (w 0x130a14dc1ad0242 0x26362088413074e 0x13fa29fc4c70a7d 0xd324dbc4fd154e) (w 0x23e41a6429b8536 0x270e16e887491f3 0x216c3fc89410ea9 0x245e48b87b89393)))) (q (q (q (w 0x124c24a8467088d 0x2f342908bce939f 0x19b412a85be93cb 0x14b432588b693e7) (w 0x21cc4e3831f11ca 0x20fe41f88a6863f 0x10ec1b4878f0351 0x140427e8415027a)) (q (w 0x19e416a8762916f 0x1f403f814d04e6 0x232c44289c915d6 0x31843fc89411042) (w 0x3d441f414d90b6 0x8023fcc8cd01be 0xf3c623802d0d7a 0x2a7a41fca5d048e))) (q (q (w 0xb6c3eb88e30846 0x78c2548a3701ce 0x14c60182450f72 0x10843cc88c10a42) (w 0x22545e58941119a 0x108e03e817e848b 0x2b4055804503d1 0x14b44cd882311cb)) (q (w 0x11f419549c98a42 0x63c01d80470402 0x2844333833712b6 0x16f413289c90cda) (w 0x249c63088cd0b7e 0x23745268bcf0e1a 0x2ba195c8731796 0x1c2401d80ab0306)))))) (q (q (q (q (q (w 0x318428086bd02de 0x11c0554183979e 0x60c296852500f2 0x2f2c46e8bcf124e) (w 0x1e4472418390e6 0x1e6290852d1336 0x250c16e891711ad 0x28544718a9706ce)) (q (w 0x2ab446086150c2e 0x5bc384805f0d9a 0x1e428084fd0d7a 0x984132818313ae) (w 0x250463088cd0b72 0x216c5e7870d124e 0x2f2c46e8a4d0682 0x281a03cc32b10e6))) (q (q (w 0xb6c4c282ff05fa 0x25241b3418381ce 0x2bc119804513ae 0x8540c187b903be) (w 0x2f2c4a088cd04d2 0x229a0c1c34110b6 0x1b4427f814d08ae 0x1c24381815d0d12)) (q (w 0x60c03d808b080e 0x113459b41838682 0x7dc11783670b56 0x9402289d70032) (w 0x2ac613812f025a 0x109403d8269015a 0x208c0a1825b0f72 0x250446687d7138e)))) (q (q (q (w 0xeec526870d112a 0x216c12280790b8a 0x2f3c5e589270682 0x1e644398c61178a) (w 0x60a012c84311ba 0x17141dd80250a5a 0x216c1228a4d00f2 0x1e6442183410e1a)) (q (w 0x2f3c4938c61178a 0x22544398bcb11ba 0x4f40dd84fe804b 0x29404584250e12) (w 0x105c4a0807b0146 0x1c0c344814c80f3 0xdbc57880f509e6 0x1e41348801114e))) (q (q (w 0x29d41d2858d11ae 0x23436688c1086a 0xacc20b88951796 0x13cc15e40798776) (w 0x235c453836f01ea 0xe941d6858d1002 0x9cc21a8a75042a 0x1f403f891304d2)) (q (w 0x96c21287b900f6 0x1e43eb89c70286 0x250446688cb110a 0x21cc5e58927178a) (w 0x105c1dd87990e1a 0x23742df8895004a 0x2f3c63082b3068e 0x2b5c10c895080f3))))) (q (q (q (q (w 0xe94317849f0b1a 0x197c27a88c114ea 0x141c290875d1336 0x23342df85c700f2) (w 0x23745e788731796 0x13aa03cc025082e 0x127c0a188a701ea 0x13d446087d7074a)) (q (w 0x14843ae852d1336 0x105c4a088cd0a0e 0x39c5c78a06814b 0x19041a687b90db2) (w 0xec45c2823d05a6 0x1b3421a835d075e 0xc644ad8337011a 0x984052866d1422))) (q (q (w 0x23343cc80790b72 0x944938bc51282 0xd1c5268bcf0e1a 0x2f2c46e8c610566) (w 0x25f412d407990e6 0x37c3dc81a905b6 0xec416c80351286 0x2504466835d074a)) (q (w 0x10da046c501027a 0x17c04684350d9a 0x140435e816f0e12 0x31845e288731796) (w 0x2b5c56e405f979e 0x29d4540862f0a9e 0x1d744cd865f1182 0x171c02f85070a42)))) (q (q (q (w 0x17142de826104ca 0xacc1a3870d00f2 0x249c4a08c61119a 0x21cc5e588dd179e) (w 0x9621e8025082e 0x22da02fc3cf0f19 0x266c0ad88a701ea 0xd04132885b11e6)) (q (w 0xf3c2e2805f09ae 0x2f2c4a088cd004a 0x2f3c6308bc510e6 0x22dc453402591ba) (w 0x23cc3fc8a231336 0x216c4468941119a 0x2f144398bcb0682 0xf3c012856718c2))) (q (q (w 0x1e64218bcf11ba 0x19f418086bf03e1 0x1f403f80ef04e6 0x1a7436981ab0352) (w 0x161c1218268811b 0x64383863713ae 0xb4c16e84a911c6 0x1b6438f834d0aa2)) (q (w 0x244c4608421011a 0x2214410825b0f72 0x159c4a088cd1196 0x1c22052c7991086) (w 0x2a1c0ae85b7047e 0xc644e3831f0cda 0x2f2c324813d014a 0x942b388dd179e)))))))) (q (q (q (q (q (q (q (w 0x2254421834110b6 0x21cc6308bc500f2 0x19b42da8500825b 0x21cc5e58319063e) (w 0x4be01288dd179e 0x9a4508822112b5 0xf0428085bb0b6a 0x2940a187d70a5a)) (q (w 0x2f2c324812d025e 0x942b388dd179e 0x2254421834110b6 0x21cc6308bc500f2) (w 0x1c5c2d08bdc814b 0x11444538367170a 0x140427f85b508ae 0x295c2b38941119a))) (q (q (w 0x50c046871e825b 0x23043eb84210a9e 0x4b428385210a5a 0x232c4428821025e) (w 0x23745e78bcb0c92 0x99c03d834110b6 0x294042808b03fa 0x1e444a88430f32)) (q (w 0x21cc4a08c61178a 0xe6c289408d804a 0x10842a785510812 0x244c16a88c10d02) (w 0x1b6438f87b9069a 0x1a8c34e825b0dfe 0x5740d587d7138e 0x22c0fe808d027a)))) (q (q (q (w 0x1e64052807b010a 0x233446588851042 0x216c0128bcf1796 0x1e444a88430682) (w 0x21cc4a08c61178a 0x1e65498490804b 0x237436583cf0ef1 0x11f43358331179e)) (q (w 0x29601f8136811b 0x4b60e382a70501 0x2fdc5ed82e31231 0x21b42968ba0825f) (w 0x56e5d68bce829b 0x60e045821f04d1 0x25ac2dc8bbb000a 0x185c27f8a0512b6))) (q (q (w 0x2f3c296864308fa 0x19ac46e85cf10da 0x14b446e814d02b6 0x5360128645179e) (w 0xda41b7893110dd 0x302c4318421132e 0x16d453483a30432 0x112404683bb079e)) (q (w 0x3084280843b08f2 0x23744368bcf0a5a 0x2eec01d80b0811b 0x56e1b08543086a) (w 0xe8c607812d17ed 0x302c5188a371536 0xf3c27d848902b6 0xd84436852d11ba))))) (q (q (q (q (w 0x2f14321896b027a 0x4b65e7808d02b2 0x2fdc06f803d0265 0x302c0e58b4f14e6) (w 0x156453483a30432 0x13f421d84790892 0x6140c58bc5025a 0x4f44b581590312)) (q (w 0x14b43218661011a 0x199a046cb23179e 0x2a439b412d88fa 0xd845dd803b086a) (w 0x23745e7892f10c6 0x862054c1cb0a86 0x150c05484a91612 0x2f3c4368a050776))) (q (q (w 0x2a45ff8c0a8153 0x6140c58bc5025a 0x2c8c321896b02b2 0x2f3c296808d0d4a) (w 0x3082054c36110da 0x14b404680a9025a 0x94322814d179e 0x8e40818130811b)) (q (w 0xe342ca8bf70476 0x249c424856704b6 0x2f141278341043e 0x6240c282d90b82) (w 0xf2409e896b02b2 0x2341b385cd14ae 0x53418c83351646 0x2f3c29688dd0c86)))) (q (q (q (w 0x236012864510da 0x129c12784fb0b81 0x96c424810f0682 0x2f3c4a1838317ee) (w 0x4f41ad886d11ba 0x17fc053876c8153 0x21242df836f04ca 0x1b6c1a0856710de)) (q (w 0x23745e78b85000a 0x302c0e5804106ba 0x43e4318bc51496 0x15a4096c13317ed) (w 0x43c1b48031074e 0xe8c16c845f079e 0xd7446e8bcf0152 0x302c5e28041027a))) (q (q (w 0x96c5fb40419496 0x62c02040a99092 0x5640ae8189030a 0x2341e0864312d6) (w 0xc645e7852d11ba 0x10601286451646 0x2a2087c25b1091 0x2422f89430682)) (q (w 0x2a61ae835b10da 0x21241d6825b0259 0x109403d8341031e 0x30c3b780470842) (w 0x1405482010192 0x2c8c18c835d06b6 0xf3c43183bb1842 0x72c46e80410a02)))))) (q (q (q (q (q (w 0x14b40468a4b1816 0x11e0128645179e 0xa32087c341021d 0x2124254821d05d2) (w 0x4b621d825b169e 0x2fdc02487571531 0x115c06483a3025a 0x2e1400280a90402)) (q (w 0x21b402381bf031a 0xc64046835d06b6 0x14b40208c211646 0x11e0128645179e) (w 0x117c06480c3026d 0x1243ab82ef12ba 0x1262d3835d06b6 0x1a7413b89990359))) (q (q (w 0x39c16d86d9140e 0x2a60e38645165a 0x117c05989990e6d 0x12a426c84cd1816) (w 0x71c05488491636 0x2e142d3804917ee 0x201c430886d0c86 0x246a054c35d0c8a)) (q (w 0x2fdc5ed8b4112c6 0x250c22f40c3981e 0xd741ad886d1012 0x5d40548046825b) (w 0x30845918319011a 0x14041e788630776 0x2f3c46e852d0082 0x2f12020c0250c8a)))) (q (q (q (w 0x106020804798c2 0x4ba054c1590b91 0x1dc43181df0842 0x14040cf819b079e) (w 0x2f140e58c0f11ba 0x303a03bcbcf0152 0x104336412f825e 0x306a020cbcf0a5a)) (q (w 0x5365628bbb01be 0x12a410c8103026d 0x53601f814c82b7 0x105c2108b5d10c5) (w 0x25ac01f815b029a 0x150c0e58077027a 0x2a45e288dd0c86 0x292a0a6cbcf06b6))) (q (q (w 0x534605415b83c2 0x2f3c29683c102b6 0x17ec012864511ba 0xac415680410cc2) (w 0x536046835d0c32 0x1ec0c6c3cf11e5 0x207c21081ab10c6 0x1dc09e82e3025e)) (q (w 0x7245ed8c0f11ba 0xd6c0548bc517ee 0x17ec0128645179e 0x10433086190562) (w 0x23446e835d0782 0x1de0a68bcf0a5a 0x302c52581e31775 0x14b40468077025f))))) (q (q (q (q (w 0x31645254077979e 0xae20a6cbcf0a5a 0x1a840ff868304e2 0x39c32281a904b6) (w 0x16e40c18808831f 0x4f4610850108ae 0xb4c0f68005031e 0x14b432781750c6e)) (q (w 0x7240d1880710d6 0x67e3228b1b1092 0x16d41b78b2910dd 0x6ee1d182d9088a) (w 0x10845fb85a7033e 0x18544ad814d1816 0x2f3c296835d0782 0x2374020808d00ee))) (q (q (w 0x30020cfc0250c8a 0xb6422285b506de 0x7b626683a70746 0x302c2d38421033e) (w 0xf0430a895b029a 0x1dc5e7852d06ba 0x191404688dd0082 0x315a0cfcbf7004a)) (q (w 0xb64479896b087e 0xd741ad83cf0a02 0x66c22b80da83e3 0xb4c0c7813d1842) (w 0x14b432781750c6e 0x21240e4880710d6 0x256c0dd86451636 0x10845e7852d0782)))) (q (q (q (w 0x7b45fb864511ba 0x218c21085a7033e 0x302c321886d03e2 0xf0430a895b029a) (w 0x1dc5e7852d06ba 0x2374020808d0cc2 0x63e5fb80250c8a 0x5640548c4f1841)) (q (w 0xf041ad818f178a 0x14b446e808d06ba 0x18540208661179e 0x72c2ff40a980ee) (w 0x21241d18bc506de 0x2c6c3b9815910de 0x1d5c17784ff0e0e 0x218c21080a90092))) (q (q (w 0x169c0a68c0b03e2 0x190c03b861512b6 0x2341e0835b10da 0x191446e8bcf0a5a) (w 0x14b43354077804a 0x250a054c077179e 0xb542b6414d86b6 0x2bc4563834d05ba)) (q (w 0x218c34286ff0db2 0xeec1e786a30d3a 0x5341d182d915d6 0x6240c282e71092) (w 0x2374321813d12d6 0xe5c1ae880710da 0x302c0e58b230632 0x6165e7852d02b6))))))) (q (q (q (q (q (q (w 0x166c1b4859110dd 0x10842e58ab50b32 0x86422b812c8313 0x303c43180050312) (w 0x1241dd83cf0b6a 0x72c0c28c210a02 0x2a4591815b1816 0x2344368bcf0a5a)) (q (w 0x191446e80410b8e 0xf9428d4049804a 0x2f6c2d780c30bfa 0x1914430886b0c86) (w 0xb8c1a686dd120a 0x4bc5fb81c7181e 0x2a61cb817514ca 0x201c4308999021d))) (q (q (w 0x12a458d88488187 0x303c2488b2d0b4e 0x1a74153898b0db2 0x10ec06181ad0d42) (w 0x8044b580b31842 0x218c5dd80050306 0xb6458b83cf0b72 0x2c8c0e380a90746)) (q (w 0x190c32781750632 0x2341ae8bcf0a5a 0x9432288dd0082 0x1245fb81a300ee) (w 0x1dc5e7852d0cd6 0x7842ad4041808e 0xcf45e740478a6e 0x17a420d4049800a)))) (q (q (q (w 0x247c0d440778bca 0x14044f78504811b 0x30e31c87b88153 0x78c450410f8f7a) (w 0x16fa096c5d915fa 0x247c0d6412f8492 0x21bc31f88da830b 0x63e5998b828313)) (q (w 0x12d40cdc0ed0925 0x6ee06581f8833f 0x104a0f6c00715ed 0x1fa20f8c41507d6) (w 0x1d5c05241ff9876 0x14a416240a585d6 0x8764e588dc8433 0x4da110c2291785))) (q (q (w 0x184c3924233925a 0x12cc2a6423f86ba 0x926259828a848b 0x1f0a138c4b30aa1) (w 0x26c2139c35d0892 0x6a2140c7630bd2 0xcf418342ad903e 0x15dc25842b1862e)) (q (w 0xb166088864857b 0xb660ed85210ab1 0x187c33884b30589 0x201c4308152858b) (w 0xbf402a801702ee 0x6b405a8121023e 0x1b8c3448697069a 0x71c53984910e2a))))) (q (q (q (q (w 0x113c2fb40b581d2 0x136c2aa42e78c1a 0x30846354301875e 0x72c3248868860f) (w 0x19243cb4317917e 0x141c2a6431f8f0e 0xd1e14588928657 0x2ea460982c500f1)) (q (w 0xf06218831e80f3 0x26f447082e70439 0x26f429089870782 0x31845db42e791c2) (w 0x106e17383170783 0x10d63e386490fa9 0xf64100809101a1 0x82c039806d06ce))) (q (q (w 0x35c39680430162 0x25ec27f889b089e 0x6fc18b8bb702b2 0x14b410e86ab0a86) (w 0x26f447081d1086a 0x74c5fc4091863e 0x300c60940d18122 0x23844de841b01a2)) (q (w 0xac428040d1837e 0xcc40b1852d0cda 0x3464e580d08563 0x17ca18bc1cb1189) (w 0xd843a043318c0e 0x7060e08bfc87b3 0xcba0abc1d502ad 0xd9411f41d583c6)))) (q (q (q (w 0xcbe1b18c3c847f 0x9ca1b1c9c11419 0x2ccc20c427386ca 0x10661ae874486cb) (w 0x49a20dc1df0f3d 0xd7c0a6412789ba 0x10f6264853e829b 0x1592052c1010149)) (q (w 0x115448084a7071a 0x2bac0d4805101be 0x11460688c1d043a 0x216224fc9cb11c1) (w 0xcac60944b193a6 0xcae4de8a630cd6 0xe7c55588610dd9 0xbec14883e508e6))) (q (q (w 0x15c4312862703de 0x1d8415d82b90a9a 0x1c544c886d10e3e 0x150c24580790922) (w 0x192443540798966 0x1e41a64473918e 0xb7424887150dc6 0x192443040798966)) (q (w 0x2da424844f39106 0x127c1738c028a37 0x12e405a42e7937a 0x2fe40f2831e816b) (w 0x1e460982e7016a 0x26f427380d10876 0xb746308bb701ea 0x2a1203ccc1d177e)))))) (q (q (q (q (q (w 0x13f42aa83eb0856 0x26f425482c50a42 0x1e42fb860d0af2 0xb1610e849f0916) (w 0x740f7829113cd 0x26c424980bd00aa 0x2bac3aa82bb0572 0x1d8434486d11322)) (q (w 0xb144c086250ed6 0xb7403c85f70bf6 0x13cc23980d1043a 0x2efc6308bb701ea) (w 0x25dc1a34079983a 0x2fe45af88ff1826 0xc641a68b2d05a6 0x2644371871f0656))) (q (q (w 0x29cc248813d0e2a 0x87430380f5137a 0xaa412e872c858b 0x29a42d087251572) (w 0xb1425486b3136a 0x26942fb85650876 0x1e446f89a90c0e 0x8745df89bd176e)) (q (w 0x318424f80d1183a 0x60406e40799396 0xb9e2ea81ac858b 0x912195c2dd0fc5) (w 0x244c3c2434792c6 0x15400d827887d7 0x2bac59387630642 0x1a24368834d0eaa)))) (q (q (q (w 0x191c3f6453f8dc6 0x272c4de456d8fee 0x17ec2fb84550b0f 0x1443b0858d8c4a) (w 0x164610e8c1d00f2 0x1594480833d1379 0xadc002821b0af6 0x177c354867b0d6e)) (q (w 0x87460e807900a2 0x25fc0d480ef01e6 0xd3419085910d3a 0x24142c640ef81a2) (w 0x1e402880ef0dba 0x7f2077c21d183a 0x37c490816d02d6 0x240415bc4510352))) (q (q (w 0x191c3b588af0d12 0x3bc463886b0ae2 0x1e402889a501a2 0x15fa077c21d183a) (w 0xc744de898108aa 0x1e402880d105f2 0x7f217cc21d183a 0x5b40b58571871a)) (q (w 0x6a406f8921094e 0x17ec312876b0d12 0x115448085f70aca 0xbe40778849062a) (w 0x1e402889a501a2 0x7f2077c21d183a 0x1f0c50283cb018a 0x128c2b28381189a))))) (q (q (q (q (w 0x11544808ae911d2 0x1444d2849f168e 0xf2e10e8c1d00f2 0x19ec35b80030435) (w 0xf2c2c340038d52 0x7f2077c0ef0952 0x24040b6816b08a2 0x204c40389210d0e)) (q (w 0x191c32480df0d9e 0x200c40e8985129a 0x34407781f303de 0x307403c8051134a) (w 0x2ecc0fe40ef843a 0x24444cd8c451306 0x24041e58565099e 0xb745df831508aa))) (q (q (w 0x1444d2849f0936 0x187c10e8c1d00f2 0x5b41c686f683e7 0x86e22a8921094e) (w 0x1b4415d80030571 0x86a001c7f10fba 0xc06f892102d6 0x15ec2ef833f0fc6)) (q (w 0x129c0b285708007 0x5ae22a89cd1242 0x2fe408f80b70cf5 0x5ac06f80ff0572) (w 0x2efc2398bb7100e 0xc8434b86d10006 0xbe431289810ed6 0x17dc2b284a90bf6)))) (q (q (q (w 0x177c22a89010796 0x1e402889a501a2 0x7cc077821d183a 0x26f419f856c8007) (w 0xe0f980ef0006 0x10d2077c33f1379 0x7f419f81671842 0x15940b5810b020e)) (q (w 0x127c07784551202 0x307403c8051134a 0xd8c0fe40ef843a 0x10d4228852d0d56) (w 0x115424f8bbf176e 0x307403c80511202 0xadc3e2416b843a 0x1a240b582b10f7e))) (q (q (w 0x12a42fd86250ed6 0x115448083cb0bee 0x1444d2849f01a2 0x7cc10e8c1d00f2) (w 0x4da001c00301de 0xc2c340ef8302 0x5ae49e87c08007 0x237a0c0c2df13c5)) (q (w 0x14422a895f1396 0x87424f8c1d00f2 0xe001858703e7 0x86e47985610821) (w 0x1a5c08f81770699 0x1dac3e787b10dc6 0x7cc068862513c6 0x248406f84a91842))))))))) (q (q (q (q (q (q (q (q (w 0x127c27f85210a0e 0x4f453e89a51222 0x17dc2fd83cb0006 0x1e4028858708aa) (w 0x244424d821d183a 0x11541e58a7d12be 0x2694001813d0b0e 0x307424f807900a2)) (q (w 0x22445f64003843a 0x231431f886880f3 0x25bc28c871c81a3 0x23d4546857c82ef) (w 0xac625a8ab483e7 0x161215bcc1910d1 0x39c42842f98c12 0xb8c43a43158f5e))) (q (q (w 0x90c00242e38f4e 0x22b432588688487 0x251c5f781aa8797 0x116414285f888a3) (w 0x1586059883c88e7 0x2122195c32b0ff5 0x9744d5456d9386 0x2a740d5425d8236)) (q (w 0x15fe4888c6e8ae3 0x21da0f5c1eb0909 0xc964e287c7064a 0x281a242c36f091d) (w 0x25c4509458585ba 0x163652e83cf0856 0xaf62de82bd0b89 0x164642b80f50fe9)))) (q (q (q (w 0x16fe424864510b5 0x844105820f12b5 0x95402083368b93 0x17043368a1100ce) (w 0xf242e6852914ae 0x9565e6821d0092 0x1414083451789 0x1cac38f86d11322)) (q (w 0x2fdc15b828b05b6 0x28dc3ab83a31816 0x12a42e48255087e 0x30742df80250c8a) (w 0x14b412680408503 0x1065e6821d0092 0xa7c128825506cd 0x87402482811586))) (q (q (w 0x191460c424d8b92 0x29745618a511282 0x302c28383af0752 0x166433587250b8e) (w 0x18bc15486690dd2 0x8740248a950032 0x2f3430a824d0b92 0x8fc2e783368033)) (q (w 0x87402483670d4a 0x10412a85c9179a 0x293400242818032 0x169c2b3895b0bab) (w 0x2f3410e82810b42 0x3b453842818032 0x64121895a8bcb 0x5e457145e9843a))))) (q (q (q (q (w 0x1b64489834d1816 0x26144bf872b1776 0xe8c07a8b270e92 0x2f342ca82151002) (w 0x302a2ffc1c30b92 0x1c0c5dd88ed1226 0xe041d180f50e92 0x22ec0e185ff06d2)) (q (w 0x1f1c0028345178a 0x10412680250c8a 0x172412a86a50502 0xf3c56183d50776) (w 0x256c2e785e90b82 0x12410e8bcd0032 0x159c2ea43a38b7e 0x2f3400c895b0746))) (q (q (w 0x18dc60e82d3043a 0x9a200cc281049a 0x1438f89af0ece 0xeec1e78ac315c6) (w 0x302c283821d0b82 0xe8e0248bcd0a42 0x99412581e914d9 0x10410e8005068a)) (q (w 0x2f3402485211776 0x148460581d30746 0x2fdc5e680490cda 0x5bc1a2824e83d3) (w 0x16e435e850100ce 0x1af41dd82e68747 0x24c07382011586 0x60c5e2807b010a)))) (q (q (q (w 0x14024834504d2 0x10cc5dd41839776 0x60e0c18c0b0aaa 0x1044a0864518a9) (w 0x19b41d181828bab 0x93458d85bf043a 0xd9c5fb82310502 0x1041038c29047e)) (q (w 0x172412a8bcd0092 0x60e00c82ef0baa 0x934317865f03d1 0x8dc17782310502) (w 0x10400c82071852 0xa0431b8183179a 0x152442f4019849a 0x624546872e8307))) (q (q (w 0x14b44bc899a83d3 0x22c4325886c8463 0x16a43e5828e846f 0xcda11fc2091116) (w 0x26f411f82371722 0x2742126c0190462 0x255c4d68a430986 0x8c411b89bd049a)) (q (w 0x93633280190c0e 0x120423d8a830b61 0x2e44299824d126a 0x181c11889bd046e) (w 0xa8456f42318032 0x1252126c33112be 0xdbc076857d1372 0x4340508beb0ce2)))))) (q (q (q (q (q (w 0x2f5c5ea855f0b6a 0x166417282ed0612 0x10ec11885a1180e 0x644de85cf049a) (w 0x1acc086ca690a8e 0x5f42e78a37136a 0xd6c00c8607137a 0x183a140c23106be)) (q (w 0x1cec57f849518c2 0x2942150c36f0afa 0xa8445e87d303a2 0xbb404783090abe) (w 0x297421d854705ca 0xebc1d4824d0ce2 0x29a42cc8b210b42 0x6430389b50d66))) (q (q (w 0x3b402742a186be 0x79c447884d0f56 0x1ec40e68758809f 0x1b8c38f81350f9e) (w 0x1ed20f3c7151322 0x1214248885701da 0x13e27b804f03ce 0x248c126843b09ea)) (q (w 0x148428380190412 0x32c3be41e785a6 0x13a126c95f0a0a 0xc242da824d0876) (w 0xb4c0f3854705d2 0xecc12886711476 0x12a456084df099a 0x181c28385cf0542)))) (q (q (q (w 0x171c118835f0032 0x2efa027c2810a42 0x1c7c4c886c3057e 0x28a20f3c00314c2) (w 0x79c338824d88aa 0xc1af85070586 0x10d40e8823106b6 0x13c14085211826)) (q (w 0x28ea0f3c01914be 0x14843038b0b1642 0x16541f38bbe8543 0x1cac1d386d1057e) (w 0x19c42d08a61136a 0x10ec1988a290aca 0xa8416982c303ce 0xd6c1af850717f2))) (q (q (w 0x744001826b0462 0xa042908c13086a 0x79e00c8a5f009e 0x168422d85650661) (w 0x23fc17589b5050e 0xc16881e709be 0xd7c1ad8281009e 0x13e00c8a5f0462)) (q (w 0x137c54a82ef0a8d 0x4344da41e786be 0x181c118835f0f5a 0x13c29689bd0b9e) (w 0x1d22086c01914be 0x141a28bc90a76 0x3b41b784930e2a 0x2bec2078bd717d6))))) (q (q (q (q (w 0x19c407185b50b6e 0x12a41d683a7099a 0x301c0f38bd5021a 0x26f416981190b9e) (w 0x13c29685370f5a 0xd7400c860714be 0x1d4a027c23106be 0x2f5c05880ed185e)) (q (w 0x14b40c8819517aa 0x181c2a382e9066e 0x19a416983190032 0xd0c3f7410d8cca) (w 0x153443487cf0382 0x1b64370869d12c2 0x133433884d90952 0x30ba08cc2d3069a))) (q (q (w 0x1ec20c8c1bf083a 0xbc40c881191782 0x19c40868207066a 0xeb426c84cd076a) (w 0xd7c28384a909be 0x19a416983190462 0xbc2086c04f0cca 0x19a43038a69183a)) (q (w 0x64086804f0cca 0x2974210808e8233 0xc2b286108323 0x6442a741958032) (w 0x6445c088bc8323 0x1b6437088f512c2 0x26d42cc8507069a 0xc242af86710a42)))) (q (q (q (w 0x23e52e808f0032 0x6fc20e8b750f21 0x4641758195011e 0xb4c18c85211642) (w 0xedc1d483af0b42 0x29a42a38335136a 0x19943348607021a 0x13c00c823106be)) (q (w 0x1ddc07a8670811f 0x76c0938bc90886 0x5f400c895917ae 0xc343384119837e) (w 0x49e00c80a117d6 0xd0c03d84511791 0x23d408c81270826 0x6fc1a686d90d3a))) (q (q (w 0x23c0be8c0700b6 0xebc1d48547066a 0x26d453485990b42 0x181c1698669021a) (w 0x8c41af835d0032 0x13e02786650632 0x2c2c02dc3b30d65 0x13e00c8231009e)) (q (w 0x23e3de863f0f4d 0x18ca086c1d314c1 0x23b442641198766 0x56428283430776) (w 0x123c074843b04fa 0x26bc4c8819f0926 0x12d42a0810d0e3e 0xd741ad85070a86))))))) (q (q (q (q (q (q (w 0x23841d78a5d151a 0x25a459086710752 0x13c04780190b42 0x273c21d8560821b) (w 0x49e00c85df092a 0x1bb4093875b1655 0x2bac13e41278de2 0x1e1c4e781b5017a)) (q (w 0x1d6c34489a30e0a 0x1cc4109857d0e7a 0x177c4358863024e 0x25a42738bbd0032) (w 0x2f624a8183072e 0x1a245698c4904f9 0x1cc4109857d0e7a 0x234444c87db024e))) (q (q (w 0x124c25780bd0c7e 0x2ef400c85df0d32 0x6fc1cb896909ce 0x2f6338818301da) (w 0xef413584f50bf1 0x1ccc34082d70572 0x15f42af856b0426 0x1c44368892b11de)) (q (w 0x60c07680bd0e2a 0x2ef447080190bbe 0x13c4b485230ce2 0x434068855d183a) (w 0x6241d98599011e 0x23841d78a5d151a 0x25a459086710752 0x2f602780190b42)))) (q (q (q (w 0x2aac16a826d0571 0x139c31f8899024e 0x124c233818312d2 0x2434068410d892a) (w 0x1aec2a987870842 0x2ef4086887710c6 0x119c1cb896909ce 0x21aa086c4950926)) (q (w 0x4320c8c8d10c7e 0x1cec3a686d10e02 0x84c2be81f30e7a 0x2264086c1270e62) (w 0x2ef400c85df1052 0xe5c0c8896909ce 0x125424984670312 0x49e0c180f5151a))) (q (q (w 0x18fc403810d10c5 0x1a642498467024e 0x2ef400c85df092a 0xe5c0c8896909ce) (w 0x60c07a8a8d0312 0x31c196410d8ce2 0xaf427a883d0bf2 0x1c44495857d0abe)) (q (w 0x3074630827d021a 0x2a3408c860b017a 0x2c840c48a5d0ce2 0xebc1d483b70b4e) (w 0x642cc83b30b42 0x2f602788e112d2 0x157c2b1857d0311 0x74c047410d91c2))))) (q (q (q (q (w 0x19c426688e88233 0x641b4890f151a 0x2f1a093c8e112d2 0x30b4431419587aa) (w 0x76e05e86368383 0x34433884210bc9 0x137c26c84cd011e 0x2f4093850703b6)) (q (w 0x9f20edc04f0382 0x264424980e90686 0x4d404786710e3e 0x18dc25484df099a) (w 0x2f4093850701a2 0x13c0ed81830382 0x76e51b8636826b 0x76c09a82510c6d))) (q (q (w 0x25a41ad835f017a 0x170205ec04f11c2 0xa1c2eb834316c6 0x16a40658209040e) (w 0x113c24386350bee 0x3942b183670152 0x2a61e783bd0ae6 0x115450f8c150945)) (q (w 0xddc2e08b0d00c6 0x158c05483f907e6 0x6aa054c3cf077a 0x9f45ec854d123e) (w 0x4f45528ad502ca 0x2c3403d84d1143e 0x12a43ae898d04de 0x15cc2b180e50152)))) (q (q (q (w 0x141c00c83cf077a 0x34405e88e112d2 0x2a3433840a9809e 0x62410a8a270b06) (w 0x115426884a2826b 0x37c07a808f0ce2 0x50c19284eb04b6 0xd140c1827d18d6)) (q (w 0x25a400c80050682 0x1f6c0e080d10842 0x18fc46980e50c7e 0x2a405e89690a0e) (w 0x1fc0d641e7809e 0x50409f817f0cfa 0x13ac21181aa83e7 0xb54555867903e6))) (q (q (w 0xd3400283410306 0x201c2108191064a 0x1a2437187c710c2 0x7040688ae30e56) (w 0x1f1c0e88c6104fa 0x2a40f3886d01ca 0x13c4b4850701a2 0x105c57c40a9817a)) (q (w 0x2584571854f1132 0x744192834d0dc2 0x2a0c2fb82c31452 0x642a0844f090e) (w 0x3943ed88e10a0e 0x28f405482d301a2 0x79e02788d312d2 0x2b5406280cb0c55)))))) (q (q (q (q (q (w 0x170422a8b05143e 0x7ce5cf8af9161a 0x2b8c118cc4b0e55 0x7cc0e081d105a6) (w 0x79c1e483f907e6 0x28f43ed80d10152 0x25a4283801901ca 0x13c31f88d311c2)) (q (w 0x7ce630827c83cf 0x23a137c0d10396 0x60c070828185d6 0x1f403f817f0cfa) (w 0x9f2070c1ab09d6 0x2aac33c80e1068a 0xd3400282fd0636 0x18fc41488890322))) (q (q (w 0x1a24371842105a6 0x3441378ae30e56 0x7040f380bd0a0e 0x6d43ce40e1809e) (w 0x79c07084d90c7e 0x23a4338426f809e 0xa864b48369151a 0x2434047832504b5)) (q (w 0x9bc13e81430f3a 0x18fc4b485230fb6 0x38602781e701c2 0x384137cc1d0305) (w 0x24c3ce40e1809e 0xf3c479863f000a 0x23844b481e701c2 0x61453040e1809e)))) (q (q (q (w 0xb9a0c2c671162e 0x2c240e0896b15ea 0x25a422a84e7020a 0x28a406f84cd0032) (w 0x141c00c818508aa 0x344630827d0396 0x38443680e50a56 0x616027808f12d2)) (q (w 0x1fc059815309d5 0x202406f842100fa 0x6545148b090382 0x642668455020a) (w 0x201c27388e10a0e 0x318413e81cb10c2 0x394295817501a2 0x13c4b480e110da))) (q (q (w 0x29fc02a829a8167 0x1cac37186890d2e 0x19c458b8bf514c2 0x64404781850166) (w 0x72c1698861100e 0x2a463080d104fa 0x54e0708507009e 0xae419180bb0cf5)) (q (w 0x2ee37186d1069a 0x153c4318417048d 0x2ec0d4418595c6 0x3d40c2872b0d12) (w 0x177c03d80b30ce2 0x201c0c888e10032 0x9f40e582d310ee 0x141c630896901a2))))) (q (q (q (q (w 0x13c175818301c2 0x932059c0a902a6 0x1d540d6867101be 0x79e04987868177) (w 0x2b8c0c2800510c6 0x2cc05d869d0e3e 0x14ac0a982eb0306 0x23844b485070032)) (q (w 0x318413e81cb10da 0x13c07080d10152 0xb4c28888768167 0x2a4630827d0396) (w 0x2cc3e3804f01a2 0xf2450f415381c2 0x4f43aa80bb0ce2 0xbac58b424d8356))) (q (q (w 0x93414dc9210306 0x6ac0d6813d01be 0x21b447089690032 0x2a4630827d0396) (w 0x1a7402780e101a2 0x2c0c0c2415382a6 0x2cc3e3815300f6 0xb4c630827d0396)) (q (w 0x25a428380d10152 0x13c070887711c2 0x1a2c01b811c8153 0x4fc13c86730526) (w 0x23c07386eb0572 0x1e1c1a0890d0306 0x70403e807f000a 0x1a744bf8693031a)))) (q (q (q (w 0x1ec54586d90dba 0x23844b480190bbe 0xe5c43b8861100e 0x37c14d403784fa) (w 0x6ac0d680bb027a 0xb4c01b827d0032 0x147c29187c7017a 0x2a44368969147a)) (q (w 0x21dc5b2804f01c2 0x2f416985230f8e 0x13c4b480a9147a 0x1e1a01bc0e110da) (w 0x147c51b8037036a 0x13c4b480a9147a 0x1e1a01bc0e110da 0x28dc01b81bf031e))) (q (q (w 0x21b4054851f0a3a 0xde027896901c2 0x13e2b18b290579 0x844105820f1055) (w 0x2ce0e580d08153 0x123c1b489fb1519 0x154403d871f1322 0x2ee47089690ae2)) (q (w 0xffc03a806f02dd 0x68c05980bb082e 0x174400c8bdf01a2 0x4f427e843b0d7a) (w 0x23841e480370a02 0x19c425481f312d2 0x2a43ab84dd09a2 0x307c21080ba80df)))))))) (q (q (q (w 0x2b640b381c104fa 0x13f421d8671150e 0xf2401b8501027a 0x238400c8b6112d2) (w 0x29040f440759056 0x2ed437a86e50426 0x2a3424287110dfe 0x25a42738bbd0382)) (q (w 0x2ee01e821f0312 0x1c444958a410219 0x10542de8369091e 0x2ec41f809d07ea) (w 0x10ec17783dd0bbe 0x25a401b83c909fa 0x87c470801916c2 0x10840e040bb807a))) (q (q (w 0x80405d8417107e 0x20ac068867100ea 0x25a447083c90d7a 0x29240f44075806e) (w 0x1bc03a80048177 0x1d5c26e84d10952 0x16a4318406f8152 0x1d600c860b0412)) (q (w 0x158c2fa8b310be1 0x6430584df00ea 0xf2403782ed09fa 0xdc47080a90eae) (w 0x6f92d2 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1917106),(2,174),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,80274013634694),(12,16712089786),(15,8966090515553747280019),(16,8560262142083443318919),(18,16241868914),(21,1058472916629209118),(27,16711917754),(32,16241868957),(35,1139534414742790297),(36,1982682),(38,62871522074282909435568268),(39,75264598447103409489789108),(40,14362787926),(41,1026944424863801489),(45,9335174031210549158072),(46,3579064710502537543712),(47,8670996659618042208395),(49,114363102224523),(55,1135044009859170457),(59,4464630027627306311705),(60,8043618171432042995739),(64,1058460275534569670),(70,1589788262728417302),(71,138550948593688),(72,8634013077483413053473),(74,16926990841650492131713038),(79,136355885326525),(80,1094496220117393614),(82,616563055863014316976903454855),(84,16913309882),(89,1135030263882194975),(90,460550267941010596314044686361),(92,3813882065134531181969828853543102339344777250),(93,343046003027152234653247321320592356597842),(97,133051108532248),(104,138553499009120),(107,76472675473257231524511897),(113,9003105606939157643476),(114,1026942225773822109),(117,76473745623141674552754376),(119,534845713499545293796850974856),(126,716156463526002742),(130,8966104026902922125513),(132,626472622208501129055070486728),(134,108208159109021977254101062),(135,138554706690072),(137,963870386419859607),(138,9335146994218279608473),(140,1135009370880090145),(141,1139547611231649980),(147,76171514159218722101215303),(150,9187505493130878361745),(151,1062978719843836079),(154,7261726629408081031627589704278114),(163,711654509138894875),(166,118210990121095),(168,6863008500583537827867),(171,8117283551094550700171),(173,1013430875927584921),(181,8412683688093565460615),(184,1139544312226742453),(187,7140032149418681856698464980369440),(190,1008927827197239452),(191,117570471175457090184601610),(192,299616551934913580619228512281),(193,138550948839478),(196,138553901662310),(198,1058466322848489614),(200,16912957541),(202,8966176086146227085451),(203,56825306493165181198278796),(205,12617969311017995788313),(207,12618009843414642122777),(217,8707921672962785788108),(221,806238351946498182),(224,138552291049550),(226,3579078226246335963158),(234,8301958157414907936913),(237,9187523509180333392056),(238,12550848566),(243,932347389192298554),(244,5111736734804834589138226594373714),(245,37222116291050888817349565011710836872),(246,1035945575932190859),(248,113813212414094),(249,16912957470),(251,91819019944070),(252,94018043199622),(253,98416089710726),(254,124804368777350),(255,927828394858102817),(256,92918531571846),(257,95117554827398),(258,99515601338502),(265,194621209395299),(268,9335142492817743012045),(269,8744783628215493673102),(270,1982698),(272,1040455772226838663),(275,4381461043096104420541146531512456),(278,8523413684433464967302),(279,1035927981128999046),(280,1589803107813163037),(281,75263602169775199091867796),(283,15369715898),(287,76473745663677918147485877),(288,7626493056676983223133020365422626),(289,15772000427),(290,12987052816778924843040),(291,1058466322915647630),(292,12987052816778589233184),(295,837765199746654346),(296,1058466323519627465),(297,130305752514731),(298,16242024634),(299,1950076232918024206),(301,270246216292581401),(302,1139547611231649965),(303,8560329705974331482318),(311,16912957494),(312,12987052816778589241376),(313,1139531116678127770),(316,282270278373146871828672757766),(317,1013423729169260689),(318,138550948642846),(320,9298280511723827290136),(321,1094498968694874259),(323,837769598330101906),(324,9187505493131415257245),(325,1585320401054588960),(326,75263602214811197378969750),(327,9335174031210683621558),(331,25942769225122153660684405521167855158816384720922),(332,1058460275534078091),(334,511825890582375541455863818186091542102044),(335,1058466323519676623),(336,76171292789288136225538119),(339,86749762600709384632008729),(342,299610809205066857429355151382),(344,240186664709775268365698596889),(346,74962366992199753001402566),(347,1008908581313396769),(350,1058470170803470504),(353,102266997989527),(354,7822230223706865705106),(356,851275998628765834),(357,1094498968695120058),(359,9150422813659485626426),(364,9335065931624211538073),(368,123159932829755),(369,1116994972370288697),(371,29319366044502370287796238),(377,5030572426815351926442546225660040),(378,136351858475160),(379,138554371571893),(380,75264598429080764441837767),(384,1049462423001047193),(387,76472823218374094898806817),(388,9335174031210683580598),(392,116009685147786),(393,819742553087795254),(394,8043600154838469697559),(395,1135030259721445407),(399,15704998032),(402,138550948626493),(403,1860102650487037974),(404,6973711533059362496566),(405,1116992773749678110),(407,1139544861915750605),(408,1139547611231699154),(409,26297162157915291007500302),(413,215419400557778545337688121373),(419,11843354684208932642848),(420,1693488158186725437),(428,1062978718233125003),(433,1053963273782313099),(434,9298280542513307295960),(437,3579060206902842753046),(438,36574286156395326617550880),(440,76473745663674071132086487),(441,1117015863494377505),(442,1121529913046376658),(444,12027736550504451858438),(447,927841585306673206),(450,9150548930945954291766),(456,136355079921832),(457,1008906382692761633),(465,586854611130726392782921228444),(469,1117015863091470423),(478,1135036313882042570),(480,15704997918),(481,12175328519691929477130),(482,68917073739274662092333259),(485,123159933567072),(492,1139544312092827861),(500,37480722275694266527842370),(501,9335079445719346782262),(502,9187577560622870315190),(504,73450951463264434129682638),(513,86871888822305),(524,1035949424760234190),(525,65289668811875002524770439),(526,7674696810111240904840),(527,9187577560622870315189),(530,24181431311140196295327758),(532,851282596369686674),(533,1026944424327389391),(534,6715331001493094449206),(536,1026944424327389329),(542,76473229073770815925461207),(543,1121521666105204940),(544,1271282688770091462077457424766480533688680471),(546,3579060207452397232153),(547,12470512453668838203410),(550,118211795427475),(562,117112015798416),(565,563003285641297949),(566,15101239470),(568,1139544311153205436),(569,1094498968694907027),(570,16617236399593237087901235419493253126),(578,12618036865563303231567),(589,136351656902713),(591,2064618),(592,7969961829224621981831),(598,1058459725644046478),(600,138554170064950),(603,1094503917571096746),(609,1026942225639629000),(619,8670987639222433071242),(625,74961702814824861019668632),(626,9150593986187239162008),(628,1058458625931321514),(629,29319845686869884500394006),(633,15704997955),(641,75264192600716640590979254),(646,12987070831177367224352),(647,15369650290),(649,123314123386407213708361757),(650,972895730972352647),(652,12987070831177165439005),(653,5131994359914411246737366922297366),(663,1134992876326101023),(665,1139536065151606984),(666,7674534665130150518817),(669,123155906756641),(671,71946777681974904163101240706308759581),(674,1117019716349272262),(675,76473745663674068514472104),(681,454634856505781752285016908601761049657410),(690,15705358563),(691,16242229475),(692,3579060201952221806617),(694,1116994974383554617),(695,1026944420635943057),(696,29319698112917294823981070),(698,1094502817254269082),(703,564565645203929936007949082760),(704,1612380482799722566),(706,4464382312055279190038),(707,1917146),(708,128106460790951),(709,124807925784691),(710,73450914538247790649794758),(712,8486322015906839584791),(718,3579082724901047025696),(719,1621361843598311496),(722,8560329705972183711912),(724,128108541313192),(725,136355079848104),(727,544988887400284185),(729,936862535235289233),(735,133053390700598),(737,7674768860558251925640),(740,16242221242),(741,3984965147614729855008),(745,123615100291544634567647238),(747,138554371571884),(748,1026944424931295389),(752,1058459725644292241),(753,1040445326933483655),(760,9187573052623585460403),(766,13872496542212319518776),(768,1089990971021205705),(769,1040450275608019079),(770,819754099772031030),(775,963870386419859479),(780,1117027414004367540),(781,133605831155925),(782,1135043461982617780),(784,8043744286519219970071),(790,15638143161),(800,9187505471138766872729),(806,15053101673180065120314),(808,37783174879837282938126358),(809,4612231005115496464416),(811,12215115830),(812,6973707028360491966619),(813,66196326350660617758793871),(814,1094503917571219669),(817,851278747542053002),(824,14362820694),(825,14351864145614343323654),(826,8486466158039661658246),(827,14647012050793696149510),(828,213311967100962),(831,123615100178952994481725446),(832,224856839192610),(833,3449143),(834,3481969),(835,3514655),(836,3547423),(838,932356186829086859),(839,3318037),(841,3449113),(842,3514649),(843,3547417),(844,188030850195478),(845,3416349),(846,3383583),(851,981904030141407378),(852,216060746170402),(853,1094495670428213395),(854,14610379815411035881530),(855,139102986346675),(856,1544788004408262687),(857,1139547611231617208),(858,8412728729038447386839),(860,1103511116020621519),(862,120960977551507),(864,1044962122311000233),(866,1819518576525467666),(867,3187015),(868,2892087),(870,1139534415279661201),(872,3547447),(874,1693419988130259000),(875,80273610948675),(881,3547457),(883,1040449725315375251),(885,10551785325185745502233),(887,15052993570294320398402),(889,3187019),(893,65894353330339971014918343),(895,3481935),(896,3514703),(902,1058470171944280203),(903,2515308503280075497729613917339700),(905,879038377109672928293121785926),(908,1544801199621603384),(909,968389381894381703),(912,1040445877025063113),(915,71032730754029767500349595),(916,1116972981198831736),(918,1053944579467083944),(922,37481017459632091190165538),(924,1013430876330262673),(929,8117414157133615882380),(931,86871888756769),(932,1072108970797892674968132771862),(933,9298253517067185127626),(935,601709892008019875145216278732),(936,837771247731761298),(938,10551929453568162258958),(939,1121521666105114777),(941,1616849446132883526),(942,125359158403281),(943,129207784546474),(945,11437373169657520209951),(946,601707171482019217629267410998),(952,1026919683100868776),(954,62871780391747587306209334),(956,1013428677710037149),(958,102266997989522),(960,5050921699085469258634026959601832),(965,68917073707718123921178760),(967,1292580927314640918),(969,1013431426891784399),(992,968388282986668167),(996,8707921672962785812686),(998,47688569667190657477850852036970823709),(1007,1121523315976298665),(1008,123155906691105),(1023,38219138714800128892264596842663231622),(1024,972895730300936330),(1026,819735405792378934),(1028,837749804301860922),(1029,26296202859679909463449626),(1030,4624926718781908451817054773846159),(1031,1121523314298642585),(1032,8412728728488490205391),(1034,981886983147176070),(1036,1008886590141939808),(1039,10588976087196414443552),(1043,8486488679886492393677),(1045,1135009372759752872),(1047,2213857014314589954070),(1049,66496823744058005826723980),(1050,8412728727938734293152),(1051,98416425255046),(1052,8412701699742960402574),(1053,8412728727934975844506),(1054,8966135548799832473746),(1056,8486470663288824971407),(1059,73450730012249808406995078),(1063,1013430326641533073),(1074,9150593984536695742522),(1080,11409866894),(1093,136904768463029),(1096,981870484633411611),(1097,128656686399566),(1101,76472675437228434505547921),(1102,1094498968963309715),(1103,68917073725759464559321233),(1105,14362001441),(1106,1441218405239021600),(1108,1116992773615460380),(1109,9298167937122211668057),(1113,8523328116589562314890),(1114,1103507265045233832),(1124,1026919682631098536),(1130,1117021365884239977),(1135,136355146842232),(1136,16913350842),(1140,1094495120471548102),(1141,1139539913106604205),(1142,1504255607157899334),(1144,8412728725739174199456),(1145,113813011112078),(1146,3383655),(1147,2629919),(1148,2213861508018545573910),(1149,1058466323049701515),(1150,1117019166458323040),(1152,1094498968963571890),(1153,932357836364963985),(1154,3449209),(1155,3088705),(1156,73450582456316567458594962),(1157,3088753),(1158,123708548259985),(1159,1094503917638443206),(1160,1026940026482163865),(1161,1139536065151049873),(1162,626471412987511086849956954319),(1166,1693419988130259032),(1168,8966144560948835467414),(1170,8523422700980582056135),(1171,1139539913509396685),(1172,1139544312226996437),(1173,3481959),(1175,1058466873409683663),(1177,1094495670428688586),(1179,1026940026280878283),(1180,8412692695292820635790),(1181,3984965138268276998214),(1182,1026937277300465809),(1183,1044962121573064870),(1186,14631256171),(1189,1139536064614637756),(1191,86444911428887246354432014),(1193,10551974489564368805902),(1194,37887237359087562859652910133361606792),(1199,1139547611231568050),(1200,3514721),(1202,1040450275608436886),(1203,113648177664763678119362614),(1204,16913219770),(1206,8265136760946588352608),(1209,9335079445721628926112),(1210,1040449725382910154),(1213,1139531115805270173),(1215,3383607),(1216,4464634531777025081376),(1219,16980418780),(1220,76472860111866094232944800),(1221,3449175),(1222,8412710712440176369806),(1223,26599578080260235488083990),(1224,3383639),(1225,76473524235186243397812378),(1226,2547999),(1227,26599578134329822517215302),(1229,1139536064883155144),(1230,9150593984536427307062),(1231,16912957584),(1232,1117015865104793657),(1233,14315123807345938333762),(1234,16309330098),(1235,9298095864136219066504),(1237,1139547611231781084),(1238,1094504467595583658),(1239,3383631),(1240,12617969311018801094687),(1241,968388282987126926),(1242,1139547611231748312),(1243,66499000698567076326113426),(1244,2941271),(1245,1058469622188712090),(1246,15705260218),(1247,8486430102296889712670),(1253,187),(1255,846853145309220564801958363154),(1258,123159598211216),(1260,1040445877024571527),(1261,136351858475181),(1262,65289669010057027776749704),(1263,118211594018951),(1264,932325396946477086),(1265,36574286124867380446691360),(1266,133056008265914),(1268,1693488165703065656),(1269,13872496542762679066649),(1270,936862532081139847),(1272,136349642858551),(1273,9335115480016877224109),(1274,990912328639144095),(1275,1117005969499996217),(1276,129207784136843),(1277,1058466322848465038),(1278,3210003715043029680153),(1280,139102985822317),(1281,69823804974949733793865862),(1282,9335079442422691348680),(1283,2213861520664204410902),(1284,1094503917571063974),(1287,1094503917638443174),(1288,139104060407989),(1290,1103514963975757970),(1291,1058466323049865370),(1292,267426484357418296469126529103),(1293,995415378779332754),(1294,1013428127551529110),(1295,1094495120404332698),(1296,3449191),(1297,1040449725315760270),(1298,65289410570967669760229511),(1299,118211594215559),(1300,8412710711340798935190),(1301,8412710711340798976150),(1302,972895731106144403),(1303,9298276039463033012434),(1304,1026944424662982860),(1305,968389382498336903),(1306,564568668109027016408521334934),(1307,1121521666642092236),(1308,68916926151810173283926151),(1310,1026944424931451080),(1313,1121530463070650568),(1315,133605831188693),(1317,123709823721632),(1318,1139539913509036205),(1319,9150566928848098377817),(1321,1094495120471548054),(1322,8301958174457740894356),(1323,1139539913039519898),(1324,133605831123122),(1325,1094498968963555482),(1326,1058466322915647686),(1329,1139544861244612796),(1331,7600878270131204579382),(1332,136905573990569),(1333,118211594494102),(1335,927828391167139870),(1337,26599578134303431016529942),(1339,837756402579759239),(1340,9298217483321692872915),(1341,73450914556265487358607560),(1342,120410617782426),(1343,10551929440923711389721),(1344,127007620407462),(1345,1099011915513651410),(1347,1058466873409249419),(1348,8670996655768945770638),(1350,9298194954326089850951),(1351,1013431425616298014),(1352,1139544312227045589),(1353,1544788004408262688),(1355,1117019716348870822),(1357,1026944424662892697),(1359,10551803340134145040406),(1360,1094498969366208720),(1361,1040449725517127830),(1362,114363102093451),(1364,990912328639144093),(1367,1135043460975263849),(1369,9187577560622870356153),(1371,66498483964537087903039633),(1372,76473745663678469782593736),(1373,136351656837177),(1374,1612355193965133894),(1375,1139544861848600780),(1376,1094503917571219657),(1378,29319698112917294823981078),(1379,1657384043480358991),(1380,26599578080272879938953242),(1381,8707921672960638042284),(1382,12987052816778052313120),(1384,1121529911972389045),(1385,10551803339584254976022),(1386,1135036308512653446),(1389,15704998013),(1392,614089292400864661346956189867),(1393,1585320401323024416),(1394,138553096126494),(1395,1099011914909573335),(1396,1094495120471548039),(1397,10551929453568162258970),(1398,990912328102273181),(1399,9335151509363786260680),(1400,12322888965331752706122),(1401,136903225057464),(1404,71032878391039350506381512),(1405,1121521114201645228),(1406,123708816728209),(1407,3514711),(1408,1040450275608510671),(1410,1094495120404078731),(1411,202324166148200),(1412,118761685926023),(1413,1139547611231748280),(1414,114363102478471),(1415,15704998003),(1416,963853886832238615),(1418,130306826453197),(1420,963870386016215063),(1422,1008893188151312417),(1423,1058469622188753101),(1424,1094502817254269129),(1426,1121520017039089872),(1427,11437373169657520111647),(1433,16711983320),(1436,9150688561780017922200),(1437,12322888959833724805134),(1438,1040455772629491847),(1439,1950111968992362521),(1441,130305953980587),(1442,1842036575736143906),(1443,1139544310817661106),(1444,120960976576539),(1445,56825306493165181198278795),(1450,1094495670428459155),(1451,1058466873409659027),(1452,1139544860908806301),(1453,138554371571883),(1454,1058466322915647623),(1455,1121530462734844057),(1461,1013428677307007121),(1462,8412728726285708402833),(1463,1058466322848006215),(1469,8966135553199758000274),(1470,8486515704233438339277),(1475,13872496536165609562167),(1476,13208332681419566997542),(1477,827042477460455760500823244872),(1478,68917073743773863135936665),(1479,15237276345301798739990),(1480,1139536064882999453),(1482,151046518514938761147261861910),(1485,65289853400915678606860424),(1486,623996742166823858302160109778),(1487,1094504467595583690),(1489,1139544311555875029),(1490,1139544311555596466),(1491,1139534415481471184),(1493,8296332496021207130562548075782162),(1496,113648177664765879021682744),(1500,500916249595990120877827675837286534676546),(1502,16912957547),(1503,128655344189494),(1505,127008761258150),(1506,133053390503966),(1508,119859250970654),(1510,16913416378),(1513,1058470172011749515),(1514,119859250921496),(1515,119859251167286),(1517,9150422813660022513722),(1519,1094503917571096749),(1521,71032730817082911062605962),(1523,5132066197314019215469570044534936),(1524,1040450275608486038),(1525,119860593377358),(1529,8670987639219748421766),(1531,133053390454808),(1532,128655343943704),(1533,14631256208),(1537,1139534415481405600),(1538,4929207435027467398317500863725768),(1539,126458468450406),(1540,126456320385126),(1541,133055940870240),(1542,136351925076083),(1545,128657894359136),(1547,1612398076126617698),(1550,183),(1551,86871888371745),(1552,1139531116342124698),(1553,1035914782559707169),(1554,5829828728713110102049),(1557,133605830647955),(1560,981886983952146465),(1562,9335151500564874297500),(1564,76473561115163589048770715),(1567,123709286916303),(1569,65289853522512868277403784),(1571,990912328505090187),(1574,601708682971479263127449272524),(1576,1058448728246075526),(1577,534854175943384603354314457224),(1579,118761685377159),(1580,1013412181545558074),(1582,1053965468711075873),(1583,981871590655082529),(1584,159),(1586,1008926173902356513),(1589,123155906789409)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2404126 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2e7c25b865b0745 0x13842138827048e 0x94414f850106ce 0x182c20f4075879e) (w 0x6fc52a8402817b 0xd14070c27d1592 0x2bec1558183000a 0x2a342cc86311116)) (q (w 0x2f42af856303d2 0x140458f813d0876 0xd6c1b083c909c2 0x83403a860b0952) (w 0x2384054806f0916 0x47600c803712d2 0x1c7c0a9c1190515 0x23c254819f1322))) (q (q (w 0x1d43a78a8d0382 0x25a4037848b041a 0x47451b80d1006e 0x61600c88e10152) (w 0x2b4457d843b0175 0x2f42af81850306 0x4743a7860b0952 0x2384037820d00ea)) (q (w 0x2a400c803712d2 0x2f7c5be40bb8916 0xa7c03a84e106ce 0x13a203ac3cf04a2) (w 0x23844b483c90486 0x38208ec0a9146e 0x4f400283450672 0x134c4dd80cd01b6)))) (q (q (q (w 0x1bc2548a37163e 0x2ec4b488e10152 0x1d4546811d04de 0x6401b806f0916) (w 0x36e4b480a911c2 0x158c39387df0579 0x28dc4dd83c901b6 0x2a447089690032)) (q (w 0xd0414340db8176 0x17dc05d84ff0196 0x36c2708483089e 0xdc4b4806f0916) (w 0x9f205dc0050032 0x23c2108345088a 0x49c26c80d10382 0x1bc24580750766))) (q (q (w 0xdc4b488e10152 0x1be00280bb0032 0x19c449983c9087d 0x25a401b801900de) (w 0x17e2037c0a911c2 0x13fc41b80c503fa 0x115458483d50946 0x56c05940759266)) (q (w 0x9f44db811315d6 0x18dc16381b70306 0x238403780750ce2 0xdc27f813d0032) (w 0x1014381868912d2 0xa841dd83b9082e 0x7f4011803100de 0x2a41e4836707aa))))) (q (q (q (q (w 0x642b185f70c12 0x25a447083cf0382 0x3443808af08167 0xebc08685550e76) (w 0x19c405980bb8b32 0xdc0e083bb00ea 0xf3c2b182a10312 0x17dc304836700de)) (q (w 0x25a447083c90032 0x2ec33840b38152 0x7041dd803700ea 0xf3c2b182a10312) (w 0x64304836700de 0x2a44b488e10792 0x288409a88708177 0x840688af10dfa))) (q (q (w 0xeec03a86710aaa 0xf3c0c480370382 0x23841e4860906ce 0x1bc00c80a912d2) (w 0x3a4140818281b7 0x6e413e81af01ea 0x288409a803500f6 0x101438186fd0d12)) (q (w 0x36c20b83b1074a 0xeec03a86710c6e 0xdc27f813d0382 0xd9c03783cf0542) (w 0x23841e480190c12 0x4e206dc0a912d2 0x36a01fc03f058a 0x7f42dd855f0176)))) (q (q (q (w 0x642fb856307aa 0x2ce059896911c2 0x2ee04781190561 0x2cc2f6877d0c65) (w 0x342059c06f0032 0x101420b85550842 0x7041dd806f006e 0x36e4b488e1079e)) (q (w 0xf3c0e083bb0175 0x2ee068896911c2 0x29408082eb007d 0x34421080ba807f) (w 0xdc03780750ce2 0x23841e781c10032 0x6c413e40a592d2 0xb0c1608a7f006a))) (q (q (w 0xec41d28af3037e 0x1a2405285550ab2 0x1d433880db0e06 0xdc4b488e100de) (w 0x296047813d0032 0x19c454685a1024d 0x25a4470806f00ea 0x29405dc019006e)) (q (w 0xd9c30581fb007e 0xdd42f985f9107a 0x6403780a90166 0x23841e783d50792) (w 0xfe4b4803709fe 0x1554052c431133d 0x2a4047856901a2 0x9f409e80750ce2)))))) (q (q (q (q (q (w 0x32c2fb860902ca 0xfc61585630542 0x23841e7803709fe 0x2ce00c806f12d2) (w 0x1bc05982eb0465 0x18241b380bf018a 0x13fc01f80cb0bee 0x23841e48019006e)) (q (w 0x21c2059c0a912d2 0x6bc2c1807b042a 0x1c0c37e86891442 0x16ec2af813d01b6) (w 0x30ac2b182a10312 0x2cc0c180f5079e 0x13fc01f816504fa 0x238403780750ce2))) (q (q (w 0xfe00c803712d2 0x262c24a80ed04dd 0x1d433880db0dfa 0x2ec21d803700de) (w 0x6401f844f06ce 0x23841e780a90792 0x1602059c08f12d2 0x18dc14681890b32)) (q (w 0x2fe03782eb101e 0x2fc0c180f503e5 0x262c510849501be 0x2ec05980db0dfa) (w 0xfc21d844f06ce 0x1bc03a86710152 0xf3c1e48019006e 0x1c9c01fc96911c2)))) (q (q (q (w 0x64227836711c2 0x702059c0a912d2 0x267c059890302a6 0x2644495871f021a) (w 0x113c24783670e22 0x2a428084fd0876 0x19c406884b5007e 0x25a4470806f00ea)) (q (w 0x16640478019006e 0xf8c37f87128167 0x28644cb87110426 0x13f421d848f03d2) (w 0x62452e81c10842 0x2cc2d083a9075e 0x139c5de85df0b32 0x19c406884b5007e))) (q (q (w 0x25a4470806f00ea 0x2ce0478019006e 0x2ee3e3863f0fb5 0x91a05fc28b0381) (w 0x5dc20b80bf0042 0x1c7c05d81cf0aa2 0x9f44c8815902ce 0x4f421d8569091e)) (q (w 0xfc28084fd0d7a 0x1bc03a8671096a 0x6401b896911c2 0x123c0e78a928043) (w 0x13f40ac843b0176 0x25a4222827d0a02 0x7e425b40bf896a 0x2be462386bd161a))))) (q (q (q (q (w 0x2fc20b84210382 0x19c406880b30042 0x25a4470806f00ea 0x23c01f8019006e) (w 0x13f422780a48043 0x1bc05480210aaa 0xfc00c803712d2 0x158c05e804e8043)) (q (w 0x19c4054858d151a 0x25a4470806f00ea 0xda401f8019006e 0x165c11481f8809f) (w 0x12dc3a589f90e4e 0x15c413e40a58ac6 0x24f403d809b163a 0x297420a8ad5082e))) (q (q (w 0x113c05282a103da 0x140427e86bd027a 0x12d41b4803f0152 0x19c4010804f01a2) (w 0x25a4470806f00ea 0x860478019006e 0x2974027c93d133d 0x1af422780a50542)) (q (w 0x2a41b4850109fa 0xdc4b488e100de 0x2c3204dc03f0032 0x7b40548ad5009e) (w 0x113c470806f00ea 0x25a435e850109fa 0x13e00c803f006e 0x22ca059c2051055)))) (q (q (q (w 0x158c25b80a500be 0x2a44708019009e 0xfc4b486bd0a02 0xa942fa404f806e) (w 0xc409b882b0c16 0x7e432087df004e 0x12dc05289f909ae 0x238400c856317be)) (q (w 0x1404010806f0152 0xdc01f89690d7a 0xd6c5ad85bc814b 0x23840378075071e) (w 0x25a400c8037007e 0x18d205ec0a5009e 0x6441585a90c16 0x26401a40bf80de))) (q (q (w 0x1ec4d3403581f6 0x37c07781388133 0x9f40b780990666 0x2fc10f803d006a) (w 0x19041ad83f507fa 0x16f426b825916b6 0x1d433880a9017a 0x8400c88e100de)) (q (w 0x140409e86bd0136 0xdc01f84fd0876 0x29a201ac0a512d2 0xd44476403d80de) (w 0x1d6c25587010aa6 0x4340f483970e76 0x3442cc85a90842 0x6445de8b5f0c6a))))))) (q (q (q (q (q (q (w 0x1bc03a867109ce 0x10ec04d802111c2 0x157c052804f0382 0xdc01f84fd0bd6) (w 0x1902027c01912d2 0x17ac01e804f0486 0x6447080a9006a 0xdc01f84fd0042)) (q (w 0x764099403592d2 0xd442a9403d8072 0x267a04cc40507c2 0x9f40ac80dd007a) (w 0x2bfc24a80df01ea 0x238403780750ce2 0x10ec35e85010136 0xdc01f84fd089e))) (q (q (w 0x60c17689690032 0x18ba054c02105d6 0x2a439d810d0b32 0x17ac04d806f009e) (w 0x25a401b803f09fa 0x642f58a690032 0xdc01f84fd00de 0x238401a85c512d2)) (q (w 0x80c0594035807e 0x25a435e80350402 0x238201ac037007e 0x140401a80670b8a) (w 0x26e4b4803f006e 0x13c175822f10e1 0x1c05280210136 0x140401a806100ce)))) (q (q (q (w 0x8601f8969006e 0x842e285eb14d1 0x140427e803500ce 0xdc4b488e100de) (w 0x224a010c03f0032 0x16642d185cb122a 0x304c1fa8b0b0122 0x171c26e875705de)) (q (w 0x29a41b884a91356 0x97400186af0ee2 0x181c01b8987137a 0x300a01ac0190042) (w 0xfd45f385010cb2 0x168c075856507de 0x46c4d58b0b0766 0x1abc3b88a6906e2))) (q (q (w 0x261c4de825d0006 0x640108607006e 0x1aac19b4035806a 0x1dc401a82e90ea2) (w 0x9744de80030d5e 0xdc4c380190236 0x2cfc3f740358042 0x124453987150f42)) (q (w 0x14ec307813d0876 0xfe4bd850109fa 0x2f540e982e1056d 0x1b64193895e809f) (w 0x13c4fe834d04d6 0xfc5ea8bd701da 0xba419b83090b6a 0x46c18c825d05a6))))) (q (q (q (q (w 0x28dc3ab84a90412 0x1734534843f0ce2 0x6430389ab006a 0xfe0108037130e) (w 0x2f5c076804f105d 0x9ac338811b0632 0x11e427e8bd512be 0x16d458583b306ce)) (q (w 0x10fc51b803f17ce 0xd42e68a690eae 0x261c00c86071356 0xfe60e8021006e) (w 0xaa4445805b047d 0x261c01a803f0a8e 0xdc010825d0236 0x299c2c840198032))) (q (q (w 0x26fc248848f1362 0x192c45c4021891e 0xde00c8875006b 0x3c00580111029) (w 0x461ce8296801f 0x12a42598ae90ce1 0xa24219812c807f 0x14c48684c2809f)) (q (w 0x156a02dc27b16d6 0x227a037c90d147a 0x24657e88f11462 0x24457e842f11e1) (w 0x26e09780048123 0x2963f981c30fa1 0x4ca054c07b015d 0x1f1a059c1390556)))) (q (q (q (w 0x22444338145028e 0x2fe3038a68817b 0x2c1a06dc15110a1 0x442a640dd8b8e) (w 0x1b6438f834d0a9e 0xc7434f869d0d36 0x38650f80a08023 0x27ca074c009108d)) (q (w 0xaa42a340ed8b9e 0x46c35980bf1666 0x3be2b18c2a817f 0x40622584c50945) (w 0xe0456088011785 0x14e4238410d8ac6 0xa7c12883668233 0x4761d084748237))) (q (q (w 0x28f2093c45513bd 0x97405f412d921a 0x4be1e9868c817f 0x4d632e8ac106cd) (w 0x3ee04480fb0379 0x113c53b80e5125d 0x1fea09bc35d1512 0xce20a2c7bb038e)) (q (w 0xa44f64147883a 0x82c107872c82a3 0x5de4c8848e82a7 0x17020c2c3d306b1) (w 0x285a031c3d300c6 0x20d20c7c0c9018a 0x18f42974191921a 0x100c0528c6b1226)))))) (q (q (q (q (q (w 0x67e62f87bf0e8e 0x6b61db823b0b55 0x17da0d8cb8d0ab5 0x1fea04fc429013e) (w 0x2420dac845068a 0xcf4012409183c6 0x6de02f8be2804b 0x66a012c0251085)) (q (w 0x41e1419b8972 0x1b1c37983791716 0x145c5dc89a30aa6 0x15442a78acd0976) (w 0x1b844d7868512c2 0x621086d90dbe 0xf3c1c4809d0829 0x18c13282c88373))) (q (q (w 0x173433688eb0b82 0x1ebc31e87bd0a66 0x2042088497163e 0x1ecc51884c7078e) (w 0xf1449940638f56 0x131c3d985330b0e 0x18ec3db40818f56 0x18c10e80810f7a)) (q (w 0x13043d987ab0856 0x1419e8bd480c7 0x10043d984c7180a 0x424087408180c6) (w 0x130426380810f66 0x18e401240818992 0x28f41fc87bd07e2 0x2e72087c7b30a66)))) (q (q (q (w 0x193c06182b5092e 0x130426384c90f66 0x126c4c040c38102 0x93c2ad8341037e) (w 0x1f2407683cd060a 0x17ec2de89ad0632 0x1734336843d0ac6 0x30c3de8109065e)) (q (w 0x20408784c10952 0x13243dd80630802 0x18e26387b31462 0x18c5fc833d0f45) (w 0x206185866c80c7 0x30e243847b0bed 0x188a087c5370ab1 0x148403a41c18696))) (q (q (w 0x18c5fc8bd5011e 0x2afa031c9cb17ee 0x282401241cf88fa 0x142428589a283b3) (w 0x7b6184802483d3 0x13fa0f9c9010049 0x1abc14380cb019e 0x33e4de80030a42)) (q (w 0x22d2031c0e700c5 0x148427f42018af2 0x8162fc80248407 0x26aa105c3f10049) (w 0x18c588420d8142 0x3a6074802480c7 0x4ea0cfc1c3033d 0x6b60d685ab0472))))) (q (q (q (q (w 0x2942018191033d 0x67e0df8c6b0e8e 0x67c489819115c9 0x100c3a380a5037e) (w 0x2a3c029419198d6 0x64426d8747014a 0x317a0cfc40318d6 0x10c4297806f0c7a)) (q (w 0x64426a819f1226 0x100c3a380a5037e 0x71c3bd406f98d6 0x2af443740a58efe) (w 0x67e4d680248323 0x92107c4550049 0x17d4012421f84fe 0x8ce2f98024845f))) (q (q (w 0x9211cc5f70049 0x177c30c423f8ac6 0x9362f580248487 0x92127c5df08c1) (w 0x112c012425d8c1a 0x9be227802484cb 0x117a13dc4530049 0x177c231427f8bbe)) (q (w 0xa2622d80248503 0x92146c4590049 0x182401242938bde 0xa161428024852f) (w 0x285214dca1f0049 0x177c2b342a18bbe 0xac652d80248557 0x9215bca2f0049)))) (q (q (q (w 0x2a4401242bd9356 0xb0e1ec8024857f 0x92162cb9d0049 0x243c01242c79746) (w 0x45608a80248593 0x92168ca470049 0x24a401242d794b2 0xb965cf802485c3)) (q (w 0x1802174c8e90049 0x38c01242eb8bbe 0x4262ef810881c7 0x9215ac2b50049) (w 0x7c01242ed8c36 0x4160828024803f 0x92177c65d0049 0x242401242f18d56))) (q (q (w 0xc2e1f680248613 0x92186c74b0049 0x1d9401243239326 0xcb62ef8364864f) (w 0x9219acab30049 0x29ec01243439542 0xd6657480248697 0x921afcae70049)) (q (w 0x2e9401242cb8596 0xdc641e802486cb 0x921bbcb050049 0x15d401243799572) (w 0xe5e4908024871f 0x921cecb210049 0xa3c01243a396f6 0xece25b8024851f)))))))) (q (q (q (q (q (q (q (w 0x921dacb550049 0x177c5e643b79506 0xf1660280248773 0x921e6c5df1815) (w 0x227401242838506 0xf8e5a3802487b3 0x921f3c5df1789 0x28401243ed9856)) (q (w 0xfbe49980248143 0x921f8cc4d0049 0x1e0401243fd8be2 0xcc6198802487ff) (w 0x2792207c9b50049 0x283c012441d8bbe 0x8662ef8218883f 0x872024c5df0091))) (q (q (w 0x2694012421d8bbe 0xbe617c80248847 0x9521bac3750049 0x1d401242558bbe) (w 0x386070802480eb 0x102213c5df0b7d 0xfc01240418bbe 0x6560ca8024807f)) (q (w 0x172221ac4730049 0x46401244438bbe 0x43608680248233 0x92077c0ef0049) (w 0x27c0124135826a 0x2fe05f8024813f 0x92222ca530049 0x4dc01241018202)))) (q (q (q (w 0x49e0938024826f 0x92061c0c30049 0x834012417182e2 0x2f5c16e8036804b) (w 0x4b60968052841b 0x112e45684b31171 0x5ce3a181730339 0x13920cec9cb084d)) (q (w 0x56441d444f86b6 0x7343e2415983ae 0x74c4298537039b 0xfac42941d78f4a) (w 0x75c0e8c85503a2 0xfae32b839283af 0x75e0eb87c50a6e 0x114642a89130725))) (q (q (w 0x22421688331009 0x29c051c0a30106 0x62c4a5803c88a7 0x3f40de842d030e) (w 0x2154051845300da 0x181201ec313015e 0x10c216889b01ae 0x6fc228803d0072)) (q (w 0x7443e2403d83ae 0x7343d2403d807a 0x5645eb40a3807a 0x21540e98853067e) (w 0x28e051803d0f4a 0x1e9405181c70fc5 0x1f8a01ec785007a 0x1f140e180a38cae))))) (q (q (q (q (w 0x62e0df80ae82b3 0x35440280fb0725 0x56403681bf030e 0x4c407e8392839b) (w 0x56403681bf039a 0x2a6c5cd8430839b 0x6fc42a83f7039a 0x62c05381cd82b2)) (q (w 0x224402418b837e 0x3541c980898106 0x21540ac856f0316 0x74e014880483a3) (w 0x25540988061018a 0x6fc42a81cd03a2 0x2a6a0e6c18b02b2 0x2014062839303aa))) (q (q (w 0x4ec0ac885501fa 0x62c0df81310052 0x6640ce80e083a3 0x21c0328061022e) (w 0x744006808300da 0x5640df81310052 0x1b405840618316 0x1960df8159039a)) (q (w 0x194402808b1059 0x5640c5806101aa 0x2034154814680c3 0xcfc0aa81bd032e) (w 0xe4a032c12b0252 0x215403280878ade 0x1840ac803d037e 0x6fc42a878a8117)))) (q (q (q (w 0x22405340b186c2 0x22c058839301c3 0x194070408b837e 0x21540458a9b0726) (w 0x1840ac803d037e 0x1cc54d83ea80cb 0x1960ac885500ca 0x3540c380fb1009)) (q (w 0x1940df80fd0266 0x2154043815900da 0x74c053408782b2 0x314154833902be) (w 0x14c44ed81990342 0xf40df8855009e 0x20c053408b82b2 0x6fc045839301fa))) (q (q (w 0x1860308125010e 0x3f4041c78b0725 0x21c03081bf10aa 0x184042882c80c3) (w 0x18604381bf014e 0x2160df8087014d 0x215404280890105 0x4cc06a80d9010e)) (q (w 0x56403281bf00c2 0x15bc189839280c3 0x562032c15910aa 0x2b2041c8550ade) (w 0x27c14b836707e6 0x18e421488550472 0x55c03680e51436 0x48c07f80fd01ee)))))) (q (q (q (q (q (w 0xca41c9842d037a 0xf442f81bf10aa 0x10c01c804502b2 0xf6041806500c2) (w 0x6f40918b4b01f9 0xe40ac81bf085a 0xe4c01e806500c2 0x28a01ec7850106)) (q (w 0xf601e87a5038e 0x217a022c1e316d9 0x2d6442880618c7a 0xeb459c875d1552) (w 0x2440f1804f0ade 0x2154022843108f2 0x1b624d896680cb 0x126c1a6890712cd))) (q (q (w 0x464161831905de 0xf421880650306 0x78c027856f070a 0x2154022819d0122) (w 0x214429b8060809f 0x78c027855b0a46 0xcf42d2404f8f0a 0x1c492822c80c3)) (q (w 0x20e101830680cb 0x27413482530829 0x157c2fd835e810b 0xda442b8abd123a) (w 0x21e42a82e907e2 0x21c09a891100d9 0x23d442a85250a52 0x153439189050e3e)))) (q (q (q (w 0x1b642e803d0a0e 0x7cc1f680c7072d 0x126c4f140878612 0x10fc518885d10a6) (w 0x17ec01e84a91222 0x29f42b2885506be 0x22610784ff0a0e 0x12c2045c03d0b39)) (q (w 0x213404588530a42 0x224174810506d2 0x29f41b385070776 0x83c15884ff0536) (w 0x29f2044c8550aca 0xadc28f8b150102 0x7cc10784c91462 0x126c156408185da))) (q (q (w 0xcc442e87e3007a 0x20442984a901be 0x40c4fa813d05d2 0x21c27f816d064e) (w 0x27e10784a710aa 0x27c42f808d0a31 0x27d43e2813d0fc6 0x37c01e8aa909fe)) (q (w 0x214c254820f094e 0x215404382e90102 0x201447d8088811b 0x29f421f835907e2) (w 0x21c0f98285041e 0x2ac3c2409f90aa 0x37c03d84a7004e 0x1f8c01e81a90356))))) (q (q (q (q (w 0x153438f81690d3a 0xfcc1fd83590952 0x58c0b68541064e 0xf415b809f027a) (w 0x150c42a8087041e 0x215a013c2d10a0e 0x21744828593123a 0xcc4391839d0706)) (q (w 0x214c013854d1336 0xd6451384a90102 0x83c01e816d064e 0xd7c2fd8855010e) (w 0x1b404440278a0e 0x289c01884a90b26 0x21541cb838f06b2 0x27c15b852110a6))) (q (q (w 0x222036c20f05a2 0x201419e88fb00ca 0xa141078a7d00da 0xb4442a808703e6) (w 0x1744294027804e 0x12a4040884d00cb 0xda419383590712 0x13fc04683bb02da)) (q (w 0xf4043802707de 0x192013c20f10aa 0xe344268565078a 0x129c51983690706) (w 0x9c1078855007a 0xd6425483ef0776 0x1b6145884c80cb 0xd6425483ef079e)))) (q (q (q (w 0x244db804f10a6 0x1f8c0d4869d0e3e 0x37c01e81dd0216 0x83c27f813d00ca) (w 0x15944ec806c8103 0x1c7c56284170102 0x6a4027869d10a6 0x37c08587e3136e)) (q (w 0xd6425481dd00ca 0x9c01e8009024e 0x19610784ff027a 0x120c1b383c9177d) (w 0x129c2228239074e 0x20141da80c50196 0xfbc27f806900ca 0x60a032c20f10aa))) (q (q (w 0x1944cd806d83ba 0x2b4c051408190aa 0x1a240c1852d0f8a 0x1ad4429828b0e56) (w 0x1e9401e84a9109a 0xd6c51480df099e 0x215410780650102 0x253a040c1dd1092)) (q (w 0xe5c0fe80df020e 0x1a2401384f907a2 0x1ad4429854d0e56 0x141c254803d10aa) (w 0x49c03d808100ca 0x7f40b287e28113 0xa6c09e8aa50356 0x263403d81270112))))))) (q (q (q (q (q (q (w 0x1cac344875d004e 0x215435a88530a9a 0x19428384a9007a 0x13ac3f140818102) (w 0x20143ba8167082e 0x214c50b818f027a 0x4145808a3d0aca 0x9c1078855007a)) (q (w 0x37c1ac80650a0e 0x214a044c081088a 0x18fc42f852115c6 0x1f1454f869d0e3e) (w 0x59c0ca88490fc6 0xf4062880511f6 0x37c1ac80650a0e 0x204044884d088a))) (q (q (w 0x141c045408d841e 0xba4426836900ca 0x23414d83bb0112 0x148403640898102) (w 0x1b6032808910a6 0x15941c0899b0961 0x215404082e9004e 0x1e12013c06d00ca)) (q (w 0x2672032c855025a 0x200c220806d8032 0x9c028803d1096 0x20621085431092) (w 0x7b438f899d02ed 0xf84186844715c6 0x1c2c1e183dd06ae 0x2eac1dd80570df2)))) (q (q (q (w 0x212c40188ed0812 0x9c02884e7007a 0x8fc21085430b5a 0x1c7c036828a80af) (w 0x20442b8057135e 0x3c42a18027007a 0x214a02bc02700a2 0x68c307805700ca)) (q (w 0x14841804057804e 0xa24214866e80cb 0xb941db822f09ea 0x172c1b685c70bf6) (w 0xad403288530842 0xf40c1828f10ba 0x12340d1860f10aa 0x215c1648599047e))) (q (q (w 0xda4013805106de 0xd1c452403d80ae 0x15dc2b9809a80af 0xa2460e828680cb) (w 0x19422184230a1e 0x26c11b40658422 0x1962bb857300ca 0x19410889cb02a5)) (q (w 0x2062036c91300cb 0x1c642484081984a 0x10bc0f285568113 0x23610e826e8117) (w 0xc44fd81510856 0x307406481170052 0x22ac473409b80ca 0xc1498abe813f))))) (q (q (q (q (w 0x105427a81f1093e 0x45c014803113f6 0x9fa051cc1d0192 0x45c0a880a313aa) (w 0x26e04d8c1d0192 0x27ec04d808d1279 0x45c014803102a2 0x2360328c1d0192)) (q (w 0xcf40428aef12d1 0x194018802f000a 0x11741ae847d022e 0x21660e808d0192) (w 0x45c042843902a1 0x11741b0835d183a 0x2f22042c0c9011a 0x1ac4248409b9396))) (q (q (w 0x28a055c4b30147 0x37c32589cb10ca 0x21404580510876 0x2fc60e84170226) (w 0x2343538a1b0502 0x45c0a8809b0192 0x2b6064808d183a 0x2ae45c80ab1159)) (q (w 0x2ac05689cb0795 0x105c04d80df017e 0x44c042808b02a2 0x2343538a1b0502) (w 0x3074064811700a2 0x18f446240ad8876 0x77c09d40b1915a 0x2240e282d30fb6)))) (q (q (q (w 0x18f455788e7013e 0x2c402880df0156 0x76404d80ad1486 0x54420a841707b6) (w 0xc401780070876 0xd7414080290046 0x117423e847f06c2 0x2143538a1b0116)) (q (w 0x32408b8113011a 0x24f42d94031983a 0xc4132849d0192 0x25c009408580ca) (w 0x40c04280050192 0xf4c009408b8062 0x324081808b082a 0x4e0428031093a))) (q (q (w 0x5c2042c5bb04d1 0x8f446483650546 0x214526826904a6 0x25a4032840f05ea) (w 0xebc20a802f0046 0x127401481f106ce 0xc424c851504ca 0x4c0888005067a)) (q (w 0x4e03280c9183a 0x4a011c12f0009 0x7f42e240138092 0xf3c014802303f2) (w 0x1274064801313f6 0x87410740138062 0x4c2c380130062 0x13d450d401398c2)))))) (q (q (q (q (q (w 0x238435782868047 0x93c05040298006 0x21603283668063 0x25ca045c065126d) (w 0x194299408d80ca 0x27e03289108137 0x266a055c0651455 0x19451840ad80ca)) (q (w 0x2fe0328a348163 0xb12063c0651271 0x19400540c980ca 0x38603280ea8017) (w 0x422072c0650eb9 0x19415a40eb80ca 0x3de0328b9081e3 0x1dc207dc0651071))) (q (q (w 0x19419140fd80ca 0x41e0328a0481ff 0xde2084c0650861 0x1941cb410b80ca) (w 0x44e0328a388223 0x15ba029c06500a5 0x19451e411980ca 0x49603285d88247)) (q (w 0x24f2093c06507fd 0x19402f412980ca 0x4ae032816a80bf 0x3a097c0650435) (w 0x1940ed400f80ca 0x16e032805a8277 0x2420a3c0651511 0x19409a409180ca)))) (q (q (q (w 0x54e0328810826b 0x6da0aac0650361 0x19409b415780ca 0x46e032811a826f) (w 0x112096c0650259 0x1942bf404580ca 0x21e032808682b3 0x482032c0650d69)) (q (w 0x4761f2811f023a 0x57e43d80f50d31 0x4e580801317d1 0x2ae05580df09d5) (w 0x1f9c3d482d910fd 0x57c0cd84a90966 0x21ec1a9834f091e 0x41c128810482c7))) (q (q (w 0x22220b2c20f079e 0xf3c08281070c7e 0x21f2082c861041e 0xcf443081050c96) (w 0xcf441841059062 0x4140b5c4f302d3 0x5c619e84f2820b 0xdec04285e10f11)) (q (w 0x5ac41880c5094e 0xa7c1468a17051a 0x5a4430864b10fa 0x1b5a0bbc10502d6) (w 0x83c58a81850372 0x192c43e811b02ee 0x4140b5816910c2 0x26e40b141059062))))) (q (q (q (q (w 0x18fc4438889157a 0x21841aa834f0032 0x5de1a2883082d7 0x2af4443833d0031) (w 0x1f9c0af87111256 0xd541a7810502ee 0x2182082c8811062 0x4140afc1690c8a)) (q (w 0x14840588074820b 0x1c04476887f163e 0x2af40b5873b041e 0x18fc443887d1112) (w 0x191427980190c96 0xd541a8834f10c2 0xcf408288791102 0x105c5d341059062))) (q (q (w 0xd3c476840510fe 0xa2450b416986a2 0x2cf436b816b81de 0x1c4437f816910f2) (w 0x1c344938163026a 0x221c43e8889010e 0x218400c864b0c7e 0x20c4159823f067a)) (q (w 0x20c4082815f02e2 0x8fc19e8086820b 0x4141a0884a82bf 0x105c05541059062) (w 0x3944ba40ab8a0e 0x130406341638026 0x3c2063c3870026 0x8fc1ae82d707fa)))) (q (q (q (w 0x764114800482d3 0x2841d7855482e3 0x1d7c0638135010a 0xcf413082670596) (w 0x8fc11682c903b2 0x9ec1ba40c782e2 0xf5c2098c3f0722 0x11720bbc23503ee)) (q (w 0x5dc006837102d2 0x98413383b30ebe 0x8b416481d9067a 0x31e0638171047e) (w 0x31a0b4c35b0619 0x173c06440c7983a 0x88c16082010276 0x1d7c0428bc3033e))) (q (q (w 0x197c2aa413b847e 0x5c428180c882e3 0xe8c22e813b06e2 0xe041eb80e3001a) (w 0x2141be83a50752 0x1d7c09a83b3033e 0x18ca09dc0c7047e 0x1d7c09a8297066a)) (q (w 0xd2a0bbc23f0276 0x16ac01981f707a6 0x8fc2eb8207152e 0x67c13d82650067) (w 0xd74063875f0766 0x6160bb823f0276 0x16ac166806106e1 0xcc10384a3152e))))))))) (q (q (q (q (q (q (q (q (w 0x4d41d9819f0bae 0xb5c1ae80c70ebe 0x6140bb823f0276 0xf5c206834280c3) (w 0x1d7c1d98061001a 0x18611f813b018e 0xc0c2068779066d 0x97433586af0aaa)) (q (w 0xb5c16880610b9e 0xecc3af81350276 0x186063823f033e 0x214366825d1869) (w 0x155435783a5086e 0x197c05080e28277 0x11b209dc13b05a2 0xedc13d81f90496))) (q (q (w 0xe2c1be808504ba 0x18411f830f0276 0x4ee06385cd026a 0xb5c0b883a50109) (w 0x173409a813b045e 0x1f2209dc0c7047e 0x125c37d4171987e 0x82c1ad855502ef)) (q (w 0x4ec15f81710366 0x2120c2c23f018e 0x1e6a0c3c37d078e 0x11c0f1849b1302) (w 0x12a40df83370682 0x17ec18c83050cc6 0x3b4508855b040a 0xcbc33682bd0aaa)))) (q (q (q (w 0x61c0d9820b030a 0xafc172806b02e2 0x184063823f0276 0x2c94314834a808f) (w 0x8fc0bb82330192 0x3b62aa8047018e 0x61c0d9820b06b6 0xb94063823f02e2)) (q (w 0x6cc20685548277 0x4ec1b082ed05a2 0x4ee063823f05ca 0x16e402383610619) (w 0x3b20b8c0610276 0x4ec04283f907ea 0x11c0b440ed82e2 0x5a6030813b0b72))) (q (q (w 0x3b409782630009 0x18409d85b902d2 0x168c30e417782e2 0x49c54b41858412) (w 0x5dc071858f030a 0x5c40b480ed070e 0x184023813b04b2 0x6aa023c23f018e)) (q (w 0x19ba030c07d029e 0x13fa063c4830a72 0x5ba071c4490832 0x422076c5010d7a) (w 0x10f42aa89b70892 0x7e2093c00d0a42 0xf3c14d413b851a 0x100c04880a482d3))))) (q (q (q (q (w 0x142c284870e82e3 0x71c3fe4177820a 0x1d458f80b0830b 0x27a41174187841e) (w 0x854001823f083e 0x241415c82bb04d6 0x41c470418b8d06 0xe340fd816d00d2)) (q (w 0x44453584a70196 0x1a62c38003041e 0x8fc22289270269 0x21409a8964831f) (w 0x128c301813a832f 0x8ec31681308277 0x2b2c07e81bf0d82 0x3041b48ae100ba))) (q (q (w 0x129c1e58beb043e 0xa3421a8283040a 0x113c25483bb06b6 0x943af806b0276) (w 0x11c2e682e5078e 0x8fc1638197031e 0xe34078405d80d2 0xf1c012805d03f2)) (q (w 0x17343af82e500d6 0xb1c0c7819706b6 0xc2a012c069047e 0x76411580f10c52) (w 0x180c1c6810d0592 0x128a02ec23f000e 0x1ae09a819704ca 0xddc08881bb03e5)))) (q (q (q (w 0x25a421a8c508183 0x1ac3af80c1004a 0x1532012c23f00ba 0x2e2440d406b89de) (w 0x6a2060c1ef03ea 0xa62078c2b9132a 0xe340ec40fd8252 0x1512017c05d005e)) (q (w 0xfcc123405d870e 0x3a42b2811b125e 0x32c06281f3088a 0x136c09240c5819a) (w 0x229447b87548197 0x32e0658154819b 0x15742ac8531187d 0x5da065c1e10196))) (q (q (w 0x18942a6850d052a 0x1a741cc89050e3e 0x2b24562880b0d42 0x5da086c0f515d6) (w 0x15342868295073e 0x241438f86250c4e 0x2b1407886a10d3a 0x41433b41318352)) (q (w 0x5560828bb88277 0x1bba0bbc1051345 0x414339418f820a 0x66608285d2832f) (w 0x2e20cdc1050cfd 0x4140bf40b9820a 0x67608283e882ff 0x9e20cfc1050a25)))))) (q (q (q (q (q (w 0x41423a41a1820a 0x6ce082853e8363 0x2008c1050021 0x4140f44001820a) (w 0x416082811c836f 0x1c7c08f817b0a99 0x1bac350869d0d26 0x72c16d80e704b6)) (q (w 0x1e60ba8078823b 0x286a05ec1a30179 0x19421e40318062 0x28443ff866c82eb) (w 0x41c0568449025e 0x19c0b0833d11e6 0x1c1e88a23183a 0x16c201417b812e))) (q (q (w 0x16e0df8c6b0e8e 0xcf4155805f161d 0x6e604b83d11446 0x170406182f7050d) (w 0x48c1f985650a82 0x5ec0dc83ef010e 0x23cc006806702c2 0xf44511833d0822)) (q (w 0xd32061cc1d012e 0x30c07d417b9576 0x263a061c09707a2 0x6e60f58b190756) (w 0x23cc00681230051 0x5b41e88097183a 0x6f62c482688377 0x71615084790c5e)))) (q (q (q (w 0xd8c07281bd0659 0x6f6033800d038a 0x9bc1b180e505f1 0x1e3c57541bd837a) (w 0x1dfc3c281c581ea 0x4a41f984fd0876 0xda447981bd010a 0x307402884110d1a)) (q (w 0x1c04b80c30cea 0x59c02d813d07a2 0x86408541bd82c2 0x6f405680e107ea) (w 0xf4404b841111e6 0x12c0dc40e18186 0x1dfc19b820713b6 0x4bc0948a110cda))) (q (q (w 0x14408b841111e6 0x12c1b081ce8097 0xda44798107015a 0x4f41e880970d1a) (w 0x16c003800d02da 0x3840dd816102ce 0x5b44708c1d0186 0xecc2c58268801b)) (q (w 0x19d4346800d00be 0x1c03383d1012e 0xf4404b80fb0186 0x2d5c5f9400d800a) (w 0x1af400681fd001a 0x23140e587fc8097 0x17e10784fe80b7 0x17f413b819702ed))))) (q (q (q (q (w 0x4243ce40678572 0x132c29781250aae 0x1ff40df81850f7a 0x1ff418b836106b6) (w 0x72c02288c4812f 0x1ef404f87fd0a5e 0x1163ce8097030a 0xb7431285e70571)) (q (w 0x5c28581b0812f 0x47c2a685510742 0x1b3c34a89610242 0x25415c80f100aa) (w 0x41202ac0e70392 0x15342a88017029e 0x258409081a912a6 0x39c0e486950d0e))) (q (q (w 0x34c34786c4802f 0x72408f80b708ee 0x19c0d04095852a 0x53c00d850b073e) (w 0x6a44a9854d0aa2 0x1a4434b869d0e56 0x189c15d8295012a 0x5c3b486cf13d6)) (q (w 0x12fc0e480e700aa 0x2d741e7804a802f 0x15611f83708037 0x3c2033c1cb0fc9) (w 0x1e9a04ac2df01ce 0x2de43a8bdb0302 0x30e2cf819d158d 0x741cd8197036d)))) (q (q (q (w 0x52c2768405080e 0xe4059401d80c2 0x36404240618206 0x314c62184a28167) (w 0x3e405689b681a7 0x83c17484450702 0x133c0818a2481c3 0x2bc1fb80a681f7)) (q (w 0x1a60128068814f 0x2be05285c30161 0x277201dc03b0099 0x1c4042800b0706) (w 0x15743f0400b80e6 0x13663081bf0a6a 0x134038c55d0a75 0x1c2026cc61037e))) (q (q (w 0x3ea038cc61037e 0x3ee2ab81250326 0x4e409980d90015 0x3ec3f0803900c2) (w 0x6fc02680710206 0x1574635400b98c2 0x2e63081bf0016 0x21a2026cc231179)) (q (w 0xe42e1406180ce 0x132c04f8c6b0fc2 0x19e0058c61037e 0x6fc29d80af0015) (w 0xec63080670806 0x29426380b100e6 0x2c033853b0806 0x1562005cc61037e))))))) (q (q (q (q (q (q (w 0x1f843a384cb024a 0xec463081bf014a 0x244201403b8016 0x318401d80390a76) (w 0x19e63081708077 0x148c09280310941 0x2406c8c3f0ab2 0x132c08181330016)) (q (w 0x34c01d81bf00ce 0x6fc03381030996 0x212004c03b0012 0x36462b814d014e) (w 0x14ec01d81030266 0x240df87e118d6 0xb4053403198c2 0xc404f803b037e))) (q (q (w 0x318400487e10a76 0x2438d853a805b 0x83c4b4403b98c2 0x14ec018809f04aa) (w 0xec3338c610012 0x27c1fa80e5005a 0x24005853b0062 0x30c41e5402d98c2)) (q (w 0xabc12183ef0077 0x22c26880e5005a 0x2429d8031098a 0xb64e58c610016) (w 0x2bb4022863d18c9 0x13141fa808b0cda 0x2c04f80e5005a 0x2429d803118d6)))) (q (q (q (w 0x1041f7406798c2 0xfdc016806702e6 0x394262809f0116 0x2429d8c6b0062) (w 0x6fc0038c610016 0x5740418044800f 0x1d1a004cc6b08ae 0x212005c403025a)) (q (w 0x70c3f2402d94d6 0x5c429d40318f8e 0x3e4074404598c2 0x2384291807480cf) (w 0x6fc037810f12d2 0x11602284cb18c2 0xc602086450061 0x2462e81950101))) (q (q (w 0x18401d863f0c92 0x3184018806f008a 0x2052003c9cb000e 0x260fe8041010e) (w 0x4a404282eb0141 0x1bd41e1404587e6 0x55457140718276 0xd625c803480e7)) (q (w 0x1c8a045c52d0f9d 0x2e3c15c40a78316 0x1dac3b080af8da2 0x1cac057871e81a7) (w 0x262c04b8490815f 0x213204bc9050d06 0x225a01ec0f5007a 0x63a06ccae3048a))))) (q (q (q (q (w 0x9433840e58976 0x1e1a074c0df01ea 0x5fc33c40f980da 0x12a4009886481f7) (w 0x2b8c00e828a820b 0x1a8439186fd0352 0x10844de80e90316 0x21d4424856d10d2)) (q (w 0x192c024886b100e 0x6a200ecbeb183a 0x1b7435088a505fa 0xb744de80e90316) (w 0x7443388b910a2 0x26f200ec049183a 0x76024801d008e 0x1aa02ec05d0025))) (q (q (w 0x3a40c581310e46 0x21242b68869020a 0x307400e886b10ea 0x26f43258049008e) (w 0x1b7417e88a480d7 0x41640f818b0352 0x22b402e86710896 0x219c023823f01d2)) (q (w 0x21444de88b905ba 0x12400e8c1d00d6 0x68c023803a803b 0x156a00ec01d0092) (w 0x744de40478212 0x2f0c05981ac803b 0x17609a823f083e 0x1b84000896104e1)))) (q (q (q (w 0x1fc12b40018842 0x2b8c0bf81970e56 0x1ae0bc8141027e 0x13ac56284bd033d) (w 0xefc25e80e48167 0x5fc03e84250ae2 0x1a0433c806b0166 0x1f1c00088a50642)) (q (w 0x660e88490082 0x16b400e84e70c9e 0x108443a880710d6 0x19141dc886310d2) (w 0x29e053827080d7 0x21242b6867101d2 0x1084002834102be 0x1ac00e887510d2))) (q (q (w 0x39631f88e68167 0x1a8445282fd15d5 0xbc4394410b8dba 0x3fc3ec82210a5a) (w 0x281a08bc13d0286 0x1aa418d826d05aa 0x12ac34280c30e7e 0x2bac56284eb0d46)) (q (w 0x249c002870d022e 0x217407284210c9e 0x16b42bd88cf104a 0x1f12061c36b047e) (w 0xbf43718c21114a 0x1cac21d813d0286 0x108414580a3158a 0x21c33880c30966)))))) (q (q (q (q (q (w 0xa2a051c01d047e 0x28c0c182dd015e 0x19c401e80c30966 0x8fc00e8c1d010e) (w 0x19c2051c0b300d6 0x21c074818b0216 0x230c60e88531342 0x8fc00e80b30146)) (q (w 0x27e41c740a380d6 0x7cc1668837083e 0x9611f8025005e 0x3a433884b30209) (w 0x307442689f7010e 0x28c4318897111e 0xbe00e806b047e 0x1c8c21380f5012d))) (q (q (w 0x58c33884b3048a 0x12035c3cf0a0e 0xf3c035804b0bc6 0x19444b687ce80d7) (w 0x58c33880f50676 0x9d400285e30096 0x1ac43488531342 0xbc1e78c1d181a)) (q (w 0x5ac0fc406b803a 0x8fc1d98157167a 0xbc1e7800d00d6 0x18e443b402f803a) (w 0xc44540406b8a42 0x13fc05f80eb07aa 0x5d42aa82730a02 0x68c0938786812f)))) (q (q (q (w 0x5bc27d8a2c8147 0x316404b80a301da 0xee40d181750ab2 0x191400e802f00d6) (w 0x1dc5a48094812f 0x1b416787a70a36 0x1ac3c383b901ea 0x19c432288490ada)) (q (w 0x7460e8c0d012e 0x1b3453b406b805e 0xe4407f84371406 0x4d42aa825f075e) (w 0x9411f8521124e 0xef401180c880ef 0x2b2a011c23f0a3a 0x2f0c54b8033040e))) (q (q (w 0x2b541e4822b03b2 0x8fc1ec802509ae 0x8c5e980338682 0xbc01283d900ee) (w 0x1ac11f81a3003a 0x9bc07780548047 0x97a012c23f0562 0x4d40428555075e)) (q (w 0x25611f8521124e 0x25e452818b0db9 0x42404b884f0649 0x21d4424856d0f0e) (w 0xb7404b40a3803a 0x2be07283250306 0x62c17e86a115d5 0x13c059c2dd012e))))) (q (q (q (q (w 0x25405180e5015e 0x21c338803d004a 0x740358023047e 0x1ae461c4023805e) (w 0x2340a9850101da 0x1ae00683cf0a42 0x23609187930e41 0x12c21785e30f05)) (q (w 0x8c1e7808d0036 0x16a011c01d005e 0xbe635852d0c7e 0x8c0d1804118d5) (w 0x14b453c80c880b7 0x23611f8c6b0a4e 0xcc115892700b9 0xd9417940a3847e))) (q (q (w 0x1741138311044a 0x15411f8927026a 0x206401c80d10146 0x740468a8705e2) (w 0x1f84635853b037e 0x16c01181cb0346 0x154020800a80ab 0x16e0d18023003a)) (q (w 0x267a019c0770065 0xcc0038025012a 0x1540058523150e 0x16c00e81a30046) (w 0x6fc0198025008e 0x1540058523150e 0x16c00e81a30046 0x6c1378c3e804b)))) (q (q (q (w 0x148c02d8025125e 0x740d180550016 0x8e10e800b8046 0x7ca012c00b11bd) (w 0xbc41b181fb03fa 0x2ca019c20f0a5a 0x444338404781ea 0x2f6c01980e080ab)) (q (w 0x62a019c4a9007e 0xa2c034872301be 0xce2b688490066 0xcc33880f5014d) (w 0x218c424856d0842 0x8c005801d0346 0x25a019cc1d004a 0x9ac06f80f105fa))) (q (q (w 0x9c16e800300d2 0x19c40238bbe807f 0x8c00e8033007e 0x23840058c1d004a) (w 0xce0058c130016 0xfe030864918b9 0xce00581a30066 0x11e24482a5050d)) (q (w 0x2b140fe841702a1 0x4c254813d0dce 0x1b2415d405b81be 0x24fc28382150a9a) (w 0x37c02d838f00be 0x83c25482dd1546 0x340438013004e 0x30740058bbe8027)))))))) (q (q (q (q (q (q (w 0x176c3b08b8680b7 0x1c8c3b1827112fe 0xb74001818b04d6 0x4c338805b01ea) (w 0x9460e80330016 0x2c609801d0046 0x33c0d1800b007e 0x2c470800b183a)) (q (w 0x32c39c80a48027 0x1084000401d837e 0x139c2d6864f10c6 0x201c4358049181a) (w 0x14940f3812e8003 0xf3c2de804101da 0xaac0008157001a 0x191400980490346))) (q (q (w 0x61dc821d079a 0x19aa006c1e1021d 0x1b43ca40238692 0xce08d806a804b) (w 0x3b40318b430e91 0x141a0870d084e 0xaac1718bb10ed6 0x95401980410c8a)) (q (w 0x19b40d18049043a 0xee420e866b0bf6 0x19141dc831901f2 0x199c06e8554807f) (w 0x1b5431385fb0952 0x1b7436f89050d0a 0x15b2020c59b069a 0xee401f8041183a)))) (q (q (q (w 0x30343228c09083a 0x8a000c0010026 0x292c27140238632 0x1b404881e30212) (w 0x1484045403f8a6e 0x133c00f80088093 0x3dc02287c101fa 0x25a408a89bd0142)) (q (w 0x241414e88a4803f 0x2b8c39587230dc6 0x562022c80710d6 0x3f440480d5156e) (w 0x10c02288630256 0x7c06b889b001e 0x1e9c5fd811503be 0x3074424856d002e))) (q (q (w 0x25a44de813d0002 0x13bc403886b00f2 0x4c01b80bd10ce 0x30744d88848801f) (w 0x2194122871f1322 0xdc2a1800f0ce2 0x3e43384ef09e2 0xb3a021c0910f0d)) (q (w 0x3d428d84a9001a 0x19c460e88490ada 0x3c43485370086 0x2f44b4886709e2) (w 0x305c252400d806e 0x189c39984a90426 0x3cc47a89050332 0x281c36c86dd01be))))) (q (q (q (q (w 0x307406d820d114a 0xdc4a280010b36 0xbf417f8013180e 0x281a007c64b1026) (w 0x307406d8621041a 0x192c17f82fd001e 0x1fc173400d801a 0x5a435688630276)) (q (w 0x307404385650b5a 0x21a43e38141027e 0x80c61080df0776 0x139c10781110536) (w 0x3e43b8807027a 0x10ec0d98c210f8d 0x12cc5c380890ed6 0x24343c3404581ea))) (q (q (w 0x295c05a80ff0f4e 0x21a410180cf0876 0x21242b6859b008a 0x21bc0078671183a) (w 0x4009887510ee 0x3e09e800d09ce 0x1161a689070c4d 0x281c06f80f500a9)) (q (w 0x16e45487c500ab 0x239c0c182dd00a9 0x230c37f8af080ab 0x1e6c24a806d0e22) (w 0x3d444b87bb06de 0x237c42e83cf13fa 0x9c202ec3bb11b2 0x1b8c38f88a506fe)))) (q (q (q (w 0x12cc01087151322 0x235416e80448043 0x12cc01083cf10b2 0x161402788528043) (w 0x8401483cf007a 0xbc421d867100ba 0x14b4610850100be 0xbf460e805b00aa)) (q (w 0x3c324814305fe 0x4c0d1813d001a 0x242c563400d8002 0x19b42fd85c71762) (w 0x21bc43a859b0cd6 0x1a144b08072801f 0x1b7c37084bb097a 0x10842cd88a5008a))) (q (q (w 0x218c050800e8043 0x19c4432810c801f 0x8418c800f0053 0x219c43b886b0a86) (w 0x21d460e8849128a 0x1552007c86310de 0x2c40428bfb0866 0x19b433585cd04ba)) (q (w 0x26f405080410632 0x1e1c03682ce808b 0x19c407a836f131e 0x218c0078869008a) (w 0x2124437887710ea 0x47400b400f983a 0x201c43587a717b6 0xa640fe401790ea)))))) (q (q (w 0x99422681130156 0x7c29e817d058e 0x7e04f8543137a 0x13e09489b30109) (w 0x9741f1844d008d 0x27c00f804f04ca 0x144de85e10126 0x5c014801f97f6)) (w 0x219c43a886b0a86 0x179092 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1116994969887047711),(1,1917106),(2,174),(3,1761313),(4,64986625812823191736893574),(5,1117021915707818015),(6,9150422798262497173531),(7,2765605500621006055005300671871713719429095450),(8,5821299173575732080023232848306202),(9,136354945515551),(11,23112760229460141693793422596141443214372822573082),(12,2039994),(13,1058466873409667279),(14,8302025738897377697825),(15,2821341029565280191820684788386348189465436186),(16,168800160716412188592305843176370319319072),(17,13873091075089707622461),(18,1139537164662677606),(19,986406528108871734),(21,1058472916629209118),(22,968390482211733654),(23,8265136760946654928929),(24,102265185525793),(25,626468692572326013863808417950),(26,9150566894212810760217),(27,14631256184),(29,1008926175781961761),(30,4766908536861892264854642502131735),(31,9335169517713907490961),(32,626465670072868126606024441888),(33,1013428126141882426),(34,344403144283468845863359832180283656306720),(36,1139532216457232412),(37,8670960626971927199878),(38,1035951070201561121),(40,14362787926),(41,123709823328401),(43,36573585126071830688751648),(47,990912328974418034),(50,1013431426891849943),(51,8486470661086244921458),(54,139103321661585),(55,10604478497),(56,262470491963684835303855570950),(58,8670960626972531286130),(64,8264852994036614610977),(65,9335038905074752634913),(66,14228750536),(67,8338914727845095194738),(71,138550948593688),(76,55497419007054343473973257905663180870),(77,139103322218696),(79,119311441690777),(84,936836693155184655),(86,139103053766856),(90,460550267941010596314044686361),(91,5030498141343689653481935330533408),(92,465561775529117575924051373723523234783266),(93,138550948626460),(96,1612415116274950179),(98,69521315270104604231188594),(99,9335115470120399896733),(102,36573216047057574356574222),(104,138553499009120),(105,113943435466711315293397014),(108,106394622638942783038742560),(113,8486488680436583743642),(120,16926990841650492131721238),(124,1139534413266362426),(125,30225174866419711819833354),(128,968391028141899890),(131,1139531116342493384),(135,1139534415279685789),(136,986406526230118514),(140,123705595469969),(148,116562259992721),(155,4766908538978287230469930816168050),(162,1116979579208007713),(163,1058466322848104590),(169,1013430876934668495),(173,1013430875927584921),(178,9335110967620418527346),(180,8670956121173276180594),(189,11807033199946923212832),(195,8670983145520625279090),(196,138553901662310),(198,1058466322848489614),(200,108207347195519275251580986),(204,15089702383366206349318),(205,15089589791726120427526),(217,8782565635006407011434389515264029),(218,16643981342),(224,1693419988130267169),(226,26297162157928485549760538),(255,927828394858102817),(262,119859251167289),(263,120410953375858),(280,1589803107813163037),(288,7626493056676983223133020365422626),(290,12987052816778924843040),(291,1058466322915647630),(292,12987052816778589233184),(294,134705409843314),(301,270246216292581401),(302,139104664330354),(311,120410819158130),(312,12987052816778589241376),(318,138550948642846),(325,1585320401054588960),(333,986406529451376754),(339,86749762600709384632008729),(368,1139540462795399282),(372,986407080079966322),(376,990912325082046578),(394,8043600154838469697559),(399,15704998032),(402,138550948626493),(405,1116992773749678110),(407,1139544861915750605),(409,26297162157915291007500302),(437,3579060206902842753046),(441,1117015863494377505),(480,15704997918),(485,123159933567072),(499,102265185525790),(503,990912328974811250),(525,65289668811875002524770439),(546,986407080079573106),(562,117112015798416),(565,563003285641297949),(578,12618036865563303231567),(598,1058459725644046478),(669,123155906756641),(690,15705358563),(694,1116994974383554617),(727,544988887400284185),(784,8043744286519219970071),(806,15053101673180065120314),(809,4612231005115496464416),(824,14362820694),(826,8486466158039661658246),(832,224856839192610),(834,3481969),(836,3547423),(846,3383583),(885,10551785325185745502233),(895,3481935),(922,37481017459632091190165538),(998,47688569667190657477850852036970823709),(1008,123155906691105),(1029,26296202859679909463449626),(1056,8486470663288824971407),(1074,9150593984536695742522),(1105,14362001441),(1106,1441218405239021600),(1135,136355146842232),(1146,3383655),(1148,2213861508018545573910),(1150,1117019166458323040),(1154,3449209),(1171,1139539913509396685),(1175,1058466873409683663),(1181,3984965138268276998214),(1186,14631256171),(1200,3514721),(1204,16913219770),(1215,3383607),(1220,76472860111866094232944800),(1221,3449175),(1224,3383639),(1231,16912957584),(1232,1117015865104793657),(1239,3383631),(1243,66499000698567076326113426),(1245,1058469622188712090),(1253,187),(1255,846853145309220564801958363154),(1264,932325396946477086),(1265,36574286124867380446691360),(1272,136349642858551),(1275,1117005969499996217),(1277,1058466322848465038),(1280,139102985822317),(1294,1013428127551529110),(1296,3449191),(1317,123709823721632),(1319,9150566928848098377817),(1329,1139544861244612796),(1333,118211594494102),(1335,927828391167139870),(1342,120410617782426),(1347,1058466873409249419),(1350,9298194954326089850951),(1373,136351656837177),(1380,26599578080272879938953242),(1389,15704998013),(1393,1585320401323024416),(1397,10551929453568162258970),(1423,1058469622188753101),(1427,11437373169657520111647),(1437,12322888959833724805134),(1442,1842036575736143906),(1463,1058466322848006215),(1470,8486515704233438339277),(1475,13872496536165609562167),(1482,151046518514938761147261861910),(1496,113648177664765879021682744),(1503,128655344189494),(1508,119859250970654),(1514,119859250921496),(1515,119859251167286),(1525,119860593377358),(1533,14631256208),(1537,1139534415481405600),(1539,126458468450406),(1545,128657894359136),(1550,183),(1551,86871888371745),(1584,159)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2404126 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x1e9c12d87cd0dd5 0x1f1c07c880710d6 0x21a42cd88490086 0x15b443a800f002e) (w 0x4006886f183a 0x902007c01310ee 0x1a8447c89050522 0x19c4575880b01ea)) (q (w 0x21242b6859b001e 0x201c43a886f183a 0x34000801310d6 0x22f401287b4801f) (w 0x11bc18d8734802f 0x166c31388a50c46 0x1a8434e89050db2 0x22bc40980370356))) (q (q (w 0x3ec07840258c96 0x204c01082fb0636 0x2b22014c64b115e 0x2f54338803506de) (w 0xa41e5806d008a 0x25a45f5807d17f6 0x8340128037128a 0x4c6038c1d17ae)) (q (w 0x96000800d001e 0xc5452780d30c4d 0x2f5c3258969003e 0x7e01b859b041a) (w 0x54a014cb9511f1 0x40450e84cb0136 0x301c4b4801f0796 0x834014831501be)))) (q (q (q (w 0x188460e864b17ae 0x2f5c10680250052 0x4c007864b183a 0x61a007c00d0002) (w 0x31c016401f8a42 0xc644db83c90b6a 0x22942b280ad020e 0x4442228a6b018a)) (q (w 0x961078027010e 0x1f62016c3c9020d 0x210401240118022 0x141c03a4025841e) (w 0xd61458ae30952 0x1eec016c02d013d 0x37c073844514d6 0xd439586890352))) (q (q (w 0xde00f820f1186 0x37c014803510d1 0x100436c871f004a 0x9c16e81a3003e) (w 0x16d41708084803f 0x37c53581070792 0xdc00f869d0352 0x7e1078027010e)) (q (w 0x3641b584210131 0x2aec233806d1186 0xa40e28ac913e2 0x236443a885d06de) (w 0x3c2738013119e 0x1a8c37f8401183a 0x340d4869d0e3e 0x214c4d08028804b))))) (q (q (q (q (w 0x14c0bd403590d2 0x8e42b87a50046 0x21ac32682910d01 0xb7445280291016) (w 0xd429082a70046 0x1c7c06080250492 0x1a744828a210db2 0x19c401e81a90d42)) (q (w 0x340098401003e 0x40078c1d09ce 0x14b4008401f8b5a 0x4641288cf0a0e) (w 0x1404e8b6f0665 0x24bc21d83cf0096 0x125403d8b6e800b 0x16497843b000a))) (q (q (w 0x1429080111185 0x3d457586a11316 0x217444b81650ce2 0xb43d5401190ea) (w 0x37c073844514d6 0x59416e88630052 0xa2011c20f004e 0x213443189f7007a)) (q (w 0x2d1445240258002 0x21242b6864d1762 0x1a84482886b100e 0x214a013c69d0db2) (w 0x142838521048a 0x1a7438f86a11316 0xb7401440058352 0x4c0d48027000a)))) (q (q (q (w 0x162d684e70002 0x9c428384170035 0x2df40194027848a 0x1e1409b8128805b) (w 0x6ac03d82470cea 0x214c013872b0d12 0xf3c00280f5005a 0x440118671004a)) (q (w 0x30740068013003e 0x160d18001001e 0x9ac16e880b0ce1 0x237c0018bbf010e) (w 0x8c405d40038aca 0xfbc283852b0a9a 0x132c04f88c50792 0x19c43de84450952))) (q (q (w 0xa406f80f501ce 0x21dc473885f05ba 0x3c60e8003000a 0xe0008013001a) (w 0x16001864f12d1 0x102c1ef805900e1 0x19c004400d9676 0x19542d740098206)) (q (w 0x1504004808f016e 0x212443a864f10d2 0x23d40c840098a0e 0xba445283690db2) (w 0x242918065064a 0x15941ea816901c6 0xa6c02f8a7d0abe 0x4c10780870222)))))) (q (q (q (q (q (w 0x400280030c9e 0x4f460e884910ea 0x278c32a80568013 0x21d443488650ca6) (w 0x56c047400f8ce2 0x10ec13780b5010a 0x26ec273852309fe 0x273c0cd870a8023)) (q (w 0x51c5938a8d042e 0x1b6403d871512fe 0x2294066813f0366 0x2b6c00883250f8e) (w 0x2433880f5001e 0x139c001864f027a 0x21d44038001000a 0x15b4424801310de))) (q (q (w 0x24145d84009983a 0x3e47c86a10caa 0x242b680030352 0x1f1a008c013183a) (w 0xf2423583ef0a56 0x12a4265809f10d2 0x37c07384450f4e 0x4c04385650022)) (q (w 0x212400280030002 0x2baa000cc1d0ada 0x433880f5001e 0xc424856d0012) (w 0xc31f8013183a 0x40d1803a8003 0x2fec08c8bd48007 0x71c0d1806f0006)))) (q (q (q (w 0x262c4e740038002 0x664006870b0dfa 0xdbc0d281a70292 0x20a002c0071146) (w 0x1254254843b0836 0xdbc3f0853b0926 0x1c45181a3009a 0x1a2405481ae8013)) (q (w 0xe40df80090e2a 0x260d187e10a76 0x1c4518c1d0079 0x199c2fd81c0801b) (w 0x24ec37e85c7120a 0x28040e0400f880a 0x264434287610bba 0x13f421d84950e22))) (q (q (w 0x2420b800f0776 0x223c1b78005001a 0x13427380071146 0x21a4324881706e6) (w 0xbc45438081002a 0x1bc0e1804911fa 0x68c01880d11826 0x4c00081cb0006)) (q (w 0x6c1378128800b 0x1f840248005125e 0x72c0e180d11826 0x40d180310006) (w 0x2600b8188800b 0x36197824d124d 0x43c23280851312 0xc7c4cf8c031496))))) (q (q (q (q (w 0xc40378523037e 0x13f41dd800e8023 0x7fc137859b06de 0x1b401f8417028a) (w 0x1c45181bf1806 0x23a007c06f0a46 0x1bc008800f0232 0xc00280090062)) (q (w 0x40e381cb0346 0x14291801d0026 0xc00081a300de 0xe0068b1e8003) (w 0x27ec04281370729 0x1c4514005831a 0x278425680048013 0x307c3f0802f05e2))) (q (q (w 0x2e1c3b48961004e 0x1f94159816500a2 0x2f243fa859b0fde 0x1600087fb07ce) (w 0x2405c84690909 0x26444b0828b0a96 0x189c3b08769135e 0x14b43df400d8b36)) (q (w 0x1fac0108075063a 0x3425484b30012 0x1fa45378bc90c96 0x1f942d683e7000a) (w 0x1fec3f787f10fba 0xacc000832b0fea 0x3184000827d0c9e 0x97401f877e800b)))) (q (q (q (w 0xc6418e8a630f7e 0xf9c5e485210082 0x1fd43f2800504fa 0x2615980010656) (w 0x292c0078003086d 0x2f242908c03005a 0x6fc003803104fa 0x43fa80050012)) (q (w 0x40da400398c2 0x1f92001c0190006 0xc322800b18c2 0x2c630802a800b) (w 0xe00c80050006 0x6400180010781 0xc60e87e28007 0x272c00c8c610002))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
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
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h24 h32 h56 h59 h61 h95 h97 h125
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u88 := (R u24 Z1182 24)
  have u23 := (R u56 (R u32 (R u24 Z1191 24) 32) 56)
  have u22 := (R u56 (R u32 (R u24 Z1197 24) 32) 56)
  have u20 := (R u56 (R u32 (R u24 Z1200 24) 32) 56)
  have u8 := (R u56 (R u32 (R u24 Z1202 24) 32) 56)
  have u31 := (R u95 Z1553 95)
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2404126 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3982 u23 23),(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z901 82),Z1958,Z2977⟩,⟨⟨(R (R Z321 u8 8) u23 23),Z4091,(R (R Z321 u8 8) u23 23),(R (R Z321 u8 8) u23 23)⟩,Z1274,(R u98 Z2154 98),Z3328⟩,⟨Z546,(R Z1468 u31 31),(R (R Z2326 u111 111) u125 125),Z3686⟩,⟨Z698,Z1780,(R (R Z2619 u55 55) u59 59),(R Z3899 u8 8)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4011,(R u65 Z115 65),(R u65 Z115 65)⟩,Z950,(R u56 Z2019 56),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z347,Z4117,Z347,Z347⟩,(R u82 Z1316 82),(R Z2218 u111 111),Z3463⟩,⟨Z590,(R u32 Z1512 32),Z2358,Z3759⟩,⟨Z723,(R u34 Z1812 34),Z2681,Z3919⟩⟩,⟨⟨⟨Z177,(R Z4029 u23 23),Z177,Z177⟩,(R (R Z1046 u22 22) u23 23),Z2068,(R u63 (R u61 Z3135 61) 63)⟩,⟨⟨(R u65 Z440 65),Z4138,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1369,Z2250,Z3553⟩,⟨Z620,(R u127 (R u95 Z1597 95) 127),Z2381,Z3800⟩,⟨Z778,Z1867,(R (R Z2750 u119 119) u125 125),Z3942⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4051,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u95 Z1166 95),(R Z2115 u97 97),Z3221⟩,⟨⟨Z513,Z4161,Z513,Z513⟩,(R u32 Z1407 32),Z2271,Z3618⟩,⟨Z653,(R u98 Z1739 98),Z2513,Z3858⟩,⟨Z816,(R u34 Z1910 34),(R u61 Z2917 61),(R Z3963 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3986,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z907 82),(R (R Z1983 u47 47) u55 55),Z2994⟩,⟨⟨Z331,Z4101,Z331,Z331⟩,Z1283,Z2166,Z3339⟩,⟨Z554,Z1478,Z2330,Z3704⟩,⟨Z703,Z1790,Z2630,(R Z3904 u8 8)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4015,(R u65 Z125 65),(R u65 Z125 65)⟩,Z962,Z2041,Z3111⟩,⟨⟨Z401,Z4122,Z401,Z401⟩,(R u82 Z1325 82),Z2223,Z3488⟩,⟨Z601,Z1532,Z2363,Z3763⟩,⟨(R (R Z747 u31 31) u47 47),(R u98 Z1828 98),(R Z2696 u120 120),Z3926⟩⟩,⟨⟨⟨Z187,Z4034,Z187,Z187⟩,Z1064,Z2091,(R u63 (R u61 Z3139 61) 63)⟩,⟨⟨(R u65 Z447 65),Z4144,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u95 Z1378 95),Z2255,Z3572⟩,⟨Z630,(R u32 (R u24 Z1617 24) 32),Z2453,Z3817⟩,⟨Z784,Z1886,(R u56 Z2767 56),Z3949⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4056,(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R Z1178 u88 88) u119 119),(R u34 Z2122 34),(R (R Z3225 u125 125) u128 128)⟩,⟨Z519,Z1429,(R u61 Z2282 61),Z3635⟩,⟨Z660,Z1746,(R Z2539 u97 97),Z3863⟩,⟨(R Z826 u96 96),(R u34 Z1922 34),(R u61 Z2931 61),Z3969⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3996,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z914 82),(R (R Z2008 u111 111) u119 119),Z3001⟩,⟨⟨Z335,Z4107,Z335,Z335⟩,(R u18 Z1293 18),(R (R Z2193 u47 47) u59 59),Z3432⟩,⟨Z559,(R u95 Z1485 95),Z2341,Z3721⟩,⟨Z713,(R Z1794 u97 97),(R Z2643 u119 119),(R Z3909 u8 8)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4020 u23 23),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z998 82),Z2052,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R Z405 u88 88),Z4126,(R Z405 u88 88),(R Z405 u88 88)⟩,(R u82 Z1334 82),Z2228,Z3495⟩,⟨Z612,Z1536,Z2368,Z3773⟩,⟨Z752,(R u98 Z1838 98),(R u61 Z2708 61),Z3931⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4040,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1072,Z2097,(R u61 Z3182 61)⟩,⟨⟨Z478,Z4151,Z478,Z478⟩,(R Z1391 u123 123),Z2259,Z3579⟩,⟨Z634,(R u34 (R u1 Z1666 1) 34),(R (R Z2460 u47 47) u64 64),Z3829⟩,⟨(R u32 Z793 32),Z1893,Z2789,Z3954⟩⟩,⟨⟨⟨Z287,Z4060,Z287,Z287⟩,Z1239,(R u34 Z2132 34),(R Z3229 u128 128)⟩,⟨Z525,(R Z1441 u96 96),(R u61 Z2295 61),Z3642⟩,⟨Z666,Z1764,(R u34 (R u18 Z2561 18) 34),Z3869⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1938 98),Z2958,Z3973⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4000,(R u1 Z99 1),(R u1 Z99 1)⟩,(R (R Z938 u20 20) u23 23),Z2013,Z3015⟩,⟨⟨Z343,Z4113,Z343,Z343⟩,(R u18 Z1303 18),Z2200,Z3445⟩,⟨Z569,Z1500,Z2345,Z3741⟩,⟨Z719,(R u34 Z1800 34),Z2647,(R Z3915 u8 8)⟩⟩,⟨⟨⟨Z172,(R Z4025 u23 23),Z172,Z172⟩,(R u82 Z1011 82),(R Z2063 u120 120),(R u63 (R u61 Z3125 61) 63)⟩,⟨⟨(R u1 Z421 1),Z4131,(R u1 Z421 1),(R u1 Z421 1)⟩,(R (R Z1364 u31 31) u59 59),Z2233,Z3501⟩,⟨Z616,(R Z1548 u96 96),Z2374,Z3789⟩,⟨(R u95 Z764 95),Z1850,Z2736,Z3937⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4045,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1109 82),Z2106,(R u61 Z3187 61)⟩,⟨⟨Z498,Z4156,Z498,Z498⟩,Z1398,Z2266,Z3614⟩,⟨Z648,(R u34 (R Z1729 u2 2) 34),(R (R Z2484 u111 111) u128 128),Z3842⟩,⟨Z808,(R Z1901 u97 97),(R u56 Z2871 56),Z3959⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4079,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1260,(R u98 Z2145 98),Z3323⟩,⟨Z542,Z1447,Z2311,Z3670⟩,⟨Z681,Z1770,(R u98 (R u82 Z2587 82) 98),Z3881⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1948 98),(R (R Z2964 u123 123) u125 125),Z3978⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3983,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 Z902 82),Z1959,Z2978⟩,⟨⟨Z328,Z4093,Z328,Z328⟩,Z1277,(R u98 Z2157 98),Z3333⟩,⟨Z547,(R u95 Z1474 95),(R Z2327 u125 125),Z3688⟩,⟨Z699,Z1781,(R (R Z2620 u55 55) u59 59),(R (R Z3900 u8 8) u23 23)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4012,(R u65 Z116 65),(R u65 Z116 65)⟩,Z952,(R u56 Z2025 56),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z383,Z4118,Z383,Z383⟩,(R u82 Z1319 82),(R (R Z2219 u111 111) u123 123),Z3464⟩,⟨Z593,(R u32 Z1513 32),Z2359,Z3760⟩,⟨Z724,(R u34 Z1813 34),Z2682,(R Z3922 u23 23)⟩⟩,⟨⟨⟨Z184,(R Z4031 u23 23),Z184,Z184⟩,Z1053,Z2077,(R u63 (R u61 Z3136 61) 63)⟩,⟨⟨(R u65 Z441 65),Z4139,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1370,Z2252,Z3559⟩,⟨Z621,(R u127 (R u95 Z1598 95) 127),Z2435,Z3810⟩,⟨(R u32 Z780 32),Z1877,(R Z2751 u125 125),(R Z3943 u23 23)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4053,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1167,(R Z2116 u97 97),Z3222⟩,⟨⟨Z516,Z4165,Z516,Z516⟩,(R u32 Z1413 32),Z2273,Z3619⟩,⟨Z654,(R u98 Z1740 98),Z2525,Z3860⟩,⟨Z818,(R u34 Z1911 34),(R u61 Z2918 61),Z3964⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3991,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z909 82),(R (R Z1984 u47 47) u55 55),Z2995⟩,⟨⟨Z332,Z4103,Z332,Z332⟩,Z1285,Z2170,Z3351⟩,⟨Z556,Z1479,Z2331,Z3706⟩,⟨Z705,Z1791,Z2636,(R Z3906 u8 8)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4016,(R u65 Z126 65),(R u65 Z126 65)⟩,Z963,Z2042,Z3113⟩,⟨⟨(R Z402 u88 88),Z4123,(R Z402 u88 88),(R Z402 u88 88)⟩,(R u82 Z1328 82),Z2224,Z3489⟩,⟨Z607,Z1533,Z2364,Z3764⟩,⟨(R (R Z748 u31 31) u47 47),(R u98 Z1829 98),(R Z2699 u120 120),Z3928⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4036,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1065,Z2093,(R u63 (R u61 Z3140 61) 63)⟩,⟨⟨(R u65 Z449 65),Z4147,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u95 Z1379 95),Z2256,Z3575⟩,⟨Z631,(R u32 (R u24 Z1623 24) 32),(R (R Z2456 u47 47) u64 64),Z3823⟩,⟨(R u32 Z787 32),Z1887,(R Z2778 u22 22),Z3950⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4057,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1235,(R u34 Z2125 34),(R (R Z3226 u125 125) u128 128)⟩,⟨Z521,Z1430,(R u61 Z2284 61),Z3637⟩,⟨Z663,Z1751,(R u34 (R u18 Z2551 18) 34),Z3864⟩,⟨(R Z827 u96 96),(R u98 Z1932 98),Z2946,Z3970⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3997,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 (R Z916 u66 66) 82),(R (R Z2009 u111 111) u119 119),Z3003⟩,⟨⟨Z336,Z4109,Z336,Z336⟩,(R u18 Z1296 18),(R (R Z2195 u47 47) u59 59),Z3434⟩,⟨Z561,(R u95 Z1487 95),Z2342,Z3722⟩,⟨Z715,(R Z1795 u97 97),(R Z2644 u123 123),(R Z3911 u8 8)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4022 u23 23),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z999 82),Z2055,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z406,Z4127,Z406,Z406⟩,Z1341,Z2229,Z3496⟩,⟨Z613,Z1545,Z2369,Z3774⟩,⟨(R u95 Z753 95),(R u98 Z1839 98),(R u61 Z2717 61),Z3933⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4041,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1074,Z2100,(R u61 Z3183 61)⟩,⟨⟨(R Z484 u2 2),Z4152,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1394,Z2261,Z3589⟩,⟨Z643,(R u34 (R u1 Z1668 1) 34),(R Z2461 u64 64),Z3830⟩,⟨(R u32 Z796 32),Z1894,Z2799,Z3955⟩⟩,⟨⟨⟨Z288,Z4062,Z288,Z288⟩,Z1247,(R u34 Z2134 34),Z3317⟩,⟨Z529,(R Z1442 u96 96),(R Z2298 u47 47),Z3661⟩,⟨Z670,Z1765,(R u98 (R u82 Z2577 82) 98),Z3872⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1942 98),(R (R Z2959 u123 123) u125 125),Z3974⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4005,(R u1 Z100 1),(R u1 Z100 1)⟩,(R (R Z940 u20 20) u23 23),(R u56 Z2014 56),Z3016⟩,⟨⟨Z344,Z4114,Z344,Z344⟩,(R u18 Z1305 18),Z2205,Z3452⟩,⟨Z571,(R u32 Z1501 32),Z2354,Z3745⟩,⟨Z720,(R u34 Z1801 34),(R u56 Z2652 56),(R Z3916 u8 8)⟩⟩,⟨⟨⟨Z173,(R Z4026 u23 23),Z173,Z173⟩,(R u82 Z1012 82),Z2064,(R u63 (R u61 Z3126 61) 63)⟩,⟨⟨(R u1 Z423 1),Z4132,(R u1 Z423 1),(R u1 Z423 1)⟩,(R (R Z1366 u31 31) u59 59),Z2235,Z3505⟩,⟨Z617,(R u127 (R u95 Z1592 95) 127),Z2375,Z3791⟩,⟨(R u95 Z767 95),Z1852,Z2745,Z3938⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4047,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z1119 82),Z2109,Z3196⟩,⟨⟨(R Z509 u66 66),Z4157,(R Z509 u66 66),(R Z509 u66 66)⟩,(R u32 Z1400 32),Z2267,Z3615⟩,⟨Z650,(R u98 Z1735 98),(R (R Z2485 u111 111) u128 128),Z3848⟩,⟨Z810,(R Z1903 u97 97),(R u56 (R u24 Z2878 24) 56),Z3960⟩⟩,⟨⟨⟨Z300,Z4081,Z300,Z300⟩,Z1265,(R u98 Z2148 98),Z3324⟩,⟨Z543,(R u61 Z1454 61),Z2320,Z3680⟩,⟨Z690,Z1777,Z2594,(R Z3895 u8 8)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1949 98),Z2965,Z3979⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3984,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z903 82),(R (R Z1979 u47 47) u55 55),Z2990⟩,⟨⟨Z329,Z4097,Z329,Z329⟩,Z1280,(R u98 Z2158 98),Z3335⟩,⟨Z548,(R u95 Z1475 95),(R (R Z2328 u111 111) u125 125),Z3697⟩,⟨Z700,Z1782,Z2623,(R Z3901 u8 8)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4013,(R u65 Z117 65),(R u65 Z117 65)⟩,Z953,(R u56 Z2028 56),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z388,Z4119,Z388,Z388⟩,(R u82 Z1322 82),(R (R Z2221 u111 111) u123 123),Z3465⟩,⟨Z594,(R u32 Z1516 32),Z2361,Z3761⟩,⟨Z725,(R u98 Z1826 98),Z2683,Z3923⟩⟩,⟨⟨⟨Z185,(R Z4032 u23 23),Z185,Z185⟩,Z1058,Z2080,(R u63 (R u61 Z3137 61) 63)⟩,⟨⟨(R u65 Z443 65),Z4140,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u95 Z1372 95),Z2253,Z3560⟩,⟨Z622,(R u127 (R u95 Z1599 95) 127),Z2446,Z3813⟩,⟨Z781,Z1880,(R (R Z2752 u119 119) u125 125),Z3944⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4054,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u95 Z1169 95),Z2117,Z3223⟩,⟨⟨Z517,Z4166,Z517,Z517⟩,Z1424,Z2275,Z3620⟩,⟨Z657,(R u98 Z1742 98),(R Z2537 u97 97),Z3861⟩,⟨Z821,(R u34 Z1916 34),(R u61 Z2919 61),Z3965⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3994,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z910 82),Z1985,Z2997⟩,⟨⟨Z333,Z4104,Z333,Z333⟩,Z1286,Z2179,Z3388⟩,⟨Z557,Z1481,Z2332,Z3716⟩,⟨Z709,Z1792,(R (R Z2641 u119 119) u123 123),(R Z3907 u8 8)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4017 u23 23),(R u65 Z127 65),(R u65 Z127 65)⟩,Z964,Z2044,Z3117⟩,⟨⟨(R Z403 u88 88),Z4124,(R Z403 u88 88),(R Z403 u88 88)⟩,(R u82 Z1329 82),Z2226,Z3491⟩,⟨Z608,Z1534,Z2365,Z3765⟩,⟨(R (R Z749 u31 31) u47 47),(R u98 Z1836 98),Z2700,Z3929⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4038,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1069,Z2094,(R u61 Z3149 61)⟩,⟨⟨(R u65 Z450 65),Z4148,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1381,Z2257,Z3577⟩,⟨Z632,(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R Z2458 u47 47) u64 64),Z3826⟩,⟨(R u32 Z789 32),Z1888,Z2787,Z3951⟩⟩,⟨⟨⟨Z275,Z4058,Z275,Z275⟩,Z1236,(R u34 Z2128 34),(R (R Z3227 u125 125) u128 128)⟩,⟨Z522,Z1436,Z2285,Z3639⟩,⟨Z664,Z1752,(R u34 (R u18 Z2557 18) 34),Z3866⟩,⟨(R Z828 u96 96),(R u98 Z1936 98),Z2947,Z3971⟩⟩⟩,⟨⟨⟨⟨Z88,Z3998,Z88,Z88⟩,Z917,(R (R Z2010 u111 111) u119 119),Z3004⟩,⟨⟨Z341,Z4111,Z341,Z341⟩,(R u18 Z1297 18),(R (R Z2196 u47 47) u59 59),Z3437⟩,⟨Z563,Z1490,Z2343,Z3724⟩,⟨Z717,(R Z1796 u97 97),(R (R Z2645 u119 119) u123 123),(R Z3912 u8 8)⟩⟩,⟨⟨⟨Z139,(R Z4023 u23 23),Z139,Z139⟩,(R u82 Z1000 82),(R Z2058 u120 120),(R Z3121 u123 123)⟩,⟨⟨(R u1 Z411 1),Z4128,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1349,Z2230,Z3498⟩,⟨Z614,Z1546,Z2370,Z3784⟩,⟨(R u95 Z756 95),(R u98 Z1840 98),Z2732,Z3934⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4043,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1107 82),Z2102,(R u61 Z3184 61)⟩,⟨⟨Z486,Z4153,Z486,Z486⟩,(R u32 Z1395 32),Z2262,Z3602⟩,⟨Z645,(R u34 (R u1 Z1669 1) 34),(R (R Z2482 u111 111) u128 128),Z3831⟩,⟨Z805,Z1898,(R Z2802 u120 120),Z3956⟩⟩,⟨⟨⟨Z293,Z4063,Z293,Z293⟩,Z1248,(R u34 Z2135 34),Z3318⟩,⟨Z531,(R Z1443 u96 96),Z2307,Z3665⟩,⟨Z671,Z1766,(R u98 (R u82 Z2583 82) 98),Z3874⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1943 98),(R (R Z2960 u123 123) u125 125),Z3975⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4007,(R u1 Z101 1),(R u1 Z101 1)⟩,Z948,Z2016,Z3017⟩,⟨⟨Z345,Z4115,Z345,Z345⟩,(R u18 Z1306 18),Z2211,Z3460⟩,⟨Z586,(R u32 Z1503 32),Z2356,Z3756⟩,⟨Z721,(R u34 Z1810 34),(R u56 Z2653 56),(R Z3917 u8 8)⟩⟩,⟨⟨⟨Z175,(R Z4027 u23 23),Z175,Z175⟩,(R Z1021 u88 88),Z2065,(R u63 (R u61 Z3127 61) 63)⟩,⟨⟨(R u1 Z424 1),Z4135,(R u1 Z424 1),(R u1 Z424 1)⟩,(R (R Z1367 u31 31) u59 59),Z2240,Z3506⟩,⟨Z618,(R u127 (R u95 Z1594 95) 127),Z2377,Z3792⟩,⟨(R Z772 u111 111),Z1854,(R (R Z2747 u119 119) u125 125),Z3939⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4048,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1120 82),(R Z2112 u97 97),(R Z3203 u64 64)⟩,⟨⟨(R Z510 u66 66),Z4159,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u32 Z1401 32),Z2268,Z3616⟩,⟨Z651,(R u98 Z1736 98),(R (R Z2486 u111 111) u128 128),Z3849⟩,⟨Z812,Z1905,(R (R u56 (R Z2880 u55 55) 56) u64 64),Z3961⟩⟩,⟨⟨⟨Z315,Z4083,Z315,Z315⟩,Z1268,(R u98 Z2151 98),Z3325⟩,⟨Z544,(R u61 Z1457 61),(R (R Z2323 u111 111) u125 125),Z3683⟩,⟨Z694,Z1778,(R (R Z2615 u55 55) u59 59),(R Z3896 u8 8)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1950 98),Z2968,Z3980⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3985,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z906 82),(R (R Z1982 u47 47) u55 55),Z2992⟩,⟨⟨Z330,Z4099,Z330,Z330⟩,Z1282,(R u98 Z2160 98),Z3337⟩,⟨Z551,(R u95 Z1476 95),Z2329,Z3703⟩,⟨Z702,Z1789,Z2624,(R Z3902 u8 8)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4014,(R u65 Z118 65),(R u65 Z118 65)⟩,Z961,Z2039,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨(R Z400 u88 88),Z4121,(R Z400 u88 88),(R Z400 u88 88)⟩,(R u82 Z1323 82),(R (R Z2222 u111 111) u123 123),Z3467⟩,⟨Z597,(R Z1525 u22 22),Z2362,Z3762⟩,⟨Z726,(R u98 Z1827 98),Z2693,Z3924⟩⟩,⟨⟨⟨Z186,(R Z4033 u23 23),Z186,Z186⟩,Z1059,Z2089,(R u63 (R u61 Z3138 61) 63)⟩,⟨⟨(R u65 Z446 65),Z4143,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u95 Z1373 95),Z2254,Z3566⟩,⟨Z628,(R (R u95 Z1600 95) u96 96),Z2448,Z3816⟩,⟨(R u32 Z783 32),Z1881,Z2753,Z3945⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4055,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u95 Z1172 95),(R u34 Z2119 34),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z518,Z4167,Z518,Z518⟩,Z1428,Z2276,Z3632⟩,⟨Z659,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R Z2538 u97 97),Z3862⟩,⟨(R Z824 u96 96),(R u34 Z1918 34),Z2922,Z3967⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3995,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z912 82),(R (R Z2005 u111 111) u119 119),Z2998⟩,⟨⟨Z334,Z4105,Z334,Z334⟩,Z1287,(R (R Z2191 u47 47) u59 59),Z3418⟩,⟨Z558,(R u95 Z1484 95),Z2333,Z3719⟩,⟨Z711,(R Z1793 u97 97),(R (R Z2642 u119 119) u123 123),(R Z3908 u8 8)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4018 u23 23),(R u65 Z128 65),(R u65 Z128 65)⟩,Z967,Z2046,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R Z404 u88 88),Z4125,(R Z404 u88 88),(R Z404 u88 88)⟩,(R u82 Z1332 82),Z2227,Z3493⟩,⟨Z609,Z1535,Z2367,Z3769⟩,⟨(R (R Z750 u31 31) u47 47),(R u98 Z1837 98),(R u61 Z2705 61),Z3930⟩⟩,⟨⟨⟨Z194,Z4039,Z194,Z194⟩,Z1070,Z2096,Z3177⟩,⟨⟨(R u65 Z452 65),Z4149,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u95 Z1384 95),Z2258,Z3578⟩,⟨Z633,(R u34 (R u1 Z1663 1) 34),(R (R Z2459 u47 47) u64 64),Z3828⟩,⟨Z790,Z1892,Z2788,Z3952⟩⟩,⟨⟨⟨Z283,Z4059,Z283,Z283⟩,Z1238,(R u34 Z2131 34),(R Z3228 u125 125)⟩,⟨Z524,Z1440,(R u61 Z2286 61),Z3641⟩,⟨Z665,Z1763,(R u34 (R u18 Z2560 18) 34),Z3868⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1937 98),Z2948,Z3972⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3999,(R u1 Z89 1),(R u1 Z89 1)⟩,Z937,Z2011,Z3010⟩,⟨⟨Z342,Z4112,Z342,Z342⟩,(R u18 Z1302 18),Z2198,Z3439⟩,⟨Z564,(R Z1498 u125 125),Z2344,Z3735⟩,⟨Z718,Z1799,(R (R Z2646 u119 119) u123 123),(R Z3913 u8 8)⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u8 8) u20 20),(R Z4024 u23 23),(R (R (R Z164 u2 2) u8 8) u20 20),(R (R (R Z164 u2 2) u8 8) u20 20)⟩,(R u82 Z1010 82),(R Z2060 u120 120),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨(R u1 Z414 1),Z4130,(R u1 Z414 1),(R u1 Z414 1)⟩,(R (R Z1363 u31 31) u59 59),Z2231,Z3500⟩,⟨Z615,(R Z1547 u96 96),Z2371,Z3787⟩,⟨(R u95 Z762 95),(R u98 Z1841 98),Z2733,Z3935⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4044,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1108 82),Z2103,(R u61 Z3185 61)⟩,⟨⟨Z497,Z4155,Z497,Z497⟩,Z1397,Z2265,Z3613⟩,⟨Z646,(R u34 Z1723 34),(R Z2483 u111 111),Z3832⟩,⟨Z807,(R Z1900 u97 97),(R Z2805 u120 120),Z3958⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4064,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1251,(R u34 Z2137 34),Z3321⟩,⟨Z539,(R Z1445 u96 96),Z2309,Z3668⟩,⟨Z677,Z1768,(R u98 (R u82 Z2586 82) 98),Z3875⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1944 98),(R (R Z2961 u123 123) u125 125),Z3976⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4008,(R u1 Z104 1),(R u1 Z104 1)⟩,Z949,(R u56 Z2017 56),Z3071⟩,⟨⟨Z346,Z4116,Z346,Z346⟩,Z1311,(R (R Z2217 u111 111) u123 123),Z3462⟩,⟨Z588,(R u32 Z1504 32),Z2357,Z3758⟩,⟨Z722,(R u34 Z1811 34),(R Z2671 u20 20),Z3918⟩⟩,⟨⟨⟨Z176,(R Z4028 u23 23),Z176,Z176⟩,Z1023,Z2067,(R u63 (R u61 Z3128 61) 63)⟩,⟨⟨(R u65 Z437 65),Z4136,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u95 Z1368 95),Z2242,Z3524⟩,⟨Z619,(R u127 (R u95 Z1595 95) 127),Z2380,Z3794⟩,⟨Z777,Z1856,(R (R Z2748 u119 119) u125 125),Z3940⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4049,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1121 82),(R Z2114 u97 97),Z3220⟩,⟨⟨Z512,Z4160,Z512,Z512⟩,Z1404,Z2269,Z3617⟩,⟨Z652,(R u98 Z1737 98),Z2488,Z3854⟩,⟨Z814,(R u34 Z1906 34),Z2912,Z3962⟩⟩,⟨⟨⟨Z318,Z4085,Z318,Z318⟩,Z1271,(R u98 Z2152 98),Z3327⟩,⟨Z545,(R u61 Z1466 61),(R (R Z2325 u111 111) u125 125),Z3684⟩,⟨Z695,Z1779,(R (R Z2616 u55 55) u59 59),(R Z3897 u8 8)⟩,⟨(R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22),Z1955,Z2969,(R Z3981 u23 23)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
