import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s2456446 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 3539297) (lf 286727) (lf 286727)) (node (lf 1466531) (lf 16643981413) (lf 1466531) (lf 1466531)) (lf 1646665) (lf 128108608643271)) (node (node (lf 9961593089371192508422) (lf 86871619387416) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 7315234829) (lf 936862535504150670) (lf 1695919)) (node (node (lf 118207768879251) (lf 14630469667) (lf 118207768879251) (lf 118207768879251)) (lf 12416622771) (lf 5973401671) (lf 13872496542763149099064)) (node (node (lf 6862900449933387776138) (lf 123158187999296) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 68723570860077) (lf 53332555816989) (lf 3227941))) (node (node (node (lf 10134610055) (lf 3342701) (lf 10134610055) (lf 10134610055)) (node (lf 10846928731713944436742) (lf 136355683172466) (lf 10846928731713944436742) (lf 10846928731713944436742)) (lf 15638012041) (lf 136904835915945)) (node (node (lf 7600842263877932630150) (lf 136349643374616) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 11745452175) (lf 123709085573265) (lf 7718330451)) (node (node (lf 31337759301653) (lf 12215238710) (lf 31337759301653) (lf 31337759301653)) (lf 101167352135846) (lf 53332287348821) (lf 139104664527037)) (node (node (lf 12684861589) (lf 16241279043) (lf 12684861589) (lf 12684861589)) (lf 139101174472885) (lf 121510733455517) (lf 3522875))) (node (node (node (lf 900812294652502150) (lf 3424633) (lf 900812294652502150) (lf 900812294652502150)) (lf 11342766217) (lf 1053962173398221003) (lf 15906726059)) (node (node (lf 5570256915) (lf 133051376877596) (lf 5570256915) (lf 5570256915)) (lf 106114751766673) (lf 120410953392339) (lf 112434676543674628493180980)) (node (node (lf 7969822186296669536392) (lf 102266795671606) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 106115288719529) (lf 123709622509721) (lf 3482023)) (node (node (lf 87421510402190) (lf 14362124374) (lf 87421510402190) (lf 87421510402190)) (lf 12953559217) (lf 9298167940976408625308) (lf 3162439))) (node (node (node (lf 13624500363) (lf 100065222246416) (lf 13624500363) (lf 13624500363)) (lf 129205167038635) (lf 13758980237) (lf 139104396091597)) (node (node (lf 46731190542357) (lf 131951999451166) (lf 46731190542357) (lf 46731190542357)) (lf 102816619585683) (lf 5704933397) (lf 942183)) (node (node (lf 87421711769747) (lf 12482797626) (lf 87421711769747) (lf 87421711769747)) (lf 103916399648939) (lf 1558296054712582170) (lf 3277079)) (node (node (lf 15101075613) (lf 138553095848026) (lf 15101075613) (lf 15101075613)) (lf 1630279) (lf 1089997568963535010) (lf 3178841)))) (node (node (node (node (lf 1204359) (lf 3309923) (lf 1204359) (lf 1204359)) (node (lf 368681) (lf 128658296356966) (lf 368681) (lf 368681)) (lf 4899528713) (lf 15504007367)) (node (node (lf 113809185431687) (lf 102264782405656) (lf 113809185431687) (lf 113809185431687)) (lf 12685025453) (lf 53331750412361) (lf 1657386792527921232)) (node (node (lf 118207768879239) (lf 15435874339) (lf 118207768879239) (lf 118207768879239)) (lf 12685090997) (lf 5839052823) (lf 136904835801273)) (node (node (lf 8043618171440365453450) (lf 128655746220096) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 68723839311901) (lf 51133398229021) (lf 3309863))) (node (node (node (lf 13355901063) (lf 3457393) (lf 13355901063) (lf 13355901063)) (lf 127005875314855) (lf 58829979623499) (lf 8855486620552901755048)) (node (node (lf 10035389090457605750796) (lf 11678220316) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 62126769446957) (lf 123709085524113) (lf 134706483585203)) (node (node (lf 48932092846101) (lf 13825851470) (lf 48932092846101) (lf 48932092846101)) (lf 100617260679318) (lf 48934106505241) (lf 139104597409980)) (node (node (lf 8117414155484147122316) (lf 119860592590926) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 139100905971869) (lf 139103322218709) (lf 3408193))) (node (node (node (lf 1812062219) (lf 3375485) (lf 1812062219) (lf 1812062219)) (lf 12416524425) (lf 1053962173398212746) (lf 68727060930667)) (node (node (lf 14161191059) (lf 11678236702) (lf 14161191059) (lf 14161191059)) (lf 8855234388183685070992) (lf 133605361377491) (lf 139104664576213)) (node (node (lf 32437673631771) (lf 117659958689846) (lf 32437673631771) (lf 32437673631771)) (lf 136901614297241) (lf 136904298930389) (lf 3293449)) (node (node (lf 15100797085) (lf 131955757547606) (lf 15100797085) (lf 15100797085)) (lf 614467) (lf 193520556802136) (lf 3359055))) (node (node (node (lf 95117487743115) (lf 113259361976336) (lf 95117487743115) (lf 95117487743115)) (lf 129204361715851) (lf 14832738445) (lf 9298240007368016167116)) (node (node (lf 954862087519248530) (lf 1425443) (lf 954862087519248530) (lf 954862087519248530)) (lf 6863008549520194945170) (lf 7852499029) (lf 843831)) (node (node (lf 102814874558611) (lf 123157785346106) (lf 102814874558611) (lf 102814874558611)) (lf 846779546229620890) (lf 121510733373595) (lf 3375389)) (node (node (lf 15101075601) (lf 128657893703776) (lf 15101075601) (lf 15101075601)) (lf 47834057990151) (lf 893029) (lf 3391835)))) (node (node (node (node (lf 1335443) (lf 3342697) (lf 1335443) (lf 1335443)) (node (lf 1482915) (lf 138553901154406) (lf 1482915) (lf 1482915)) (lf 14027399367) (lf 1044962122311188646)) (node (node (lf 113810124955787) (lf 117657945423896) (lf 113810124955787) (lf 113810124955787)) (lf 15906218125) (lf 62128917192781) (lf 16175145169)) (node (node (lf 118209782145171) (lf 16107044899) (lf 118209782145171) (lf 118209782145171)) (lf 16443220149) (lf 119311441649815) (lf 1121530463204868280)) (node (node (lf 10478020865789331144716) (lf 138551351017536) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 106115557187741) (lf 68725987057693) (lf 3326251))) (node (node (node (lf 13745036271623) (lf 3539315) (lf 13745036271623) (lf 13745036271623)) (lf 6715398561535624495238) (lf 58829979607051) (lf 59930564976683)) (node (node (lf 1543675923) (lf 10469531676) (lf 1543675923) (lf 1543675923)) (lf 62126769446929) (lf 8855446076609906933904) (lf 134156727763122)) (node (node (lf 10330573028832560988168) (lf 1425509) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 35737953542169) (lf 53332287234073) (lf 3162371)) (node (node (lf 157232243359766) (lf 126457662455886) (lf 157232243359766) (lf 157232243359766)) (lf 9298010295745849426076) (lf 139103322218653) (lf 3522881))) (node (node (node (lf 9597722763) (lf 3506557) (lf 9597722763) (lf 9597722763)) (lf 1400875) (lf 6241787981) (lf 68726792478765)) (node (node (lf 12013756563) (lf 10603749406) (lf 12013756563) (lf 12013756563)) (lf 32439150206995) (lf 1089990970954121427) (lf 9298276040563618513076)) (node (node (lf 50031738724379) (lf 15369420854) (lf 50031738724379) (lf 50031738724379)) (lf 7084382990303170461848) (lf 136903761928345) (lf 3162383)) (node (node (lf 12953313425) (lf 123159932829786) (lf 12953313425) (lf 12953313425)) (lf 11953940565911115726914) (lf 15101305049) (lf 3539279))) (node (node (node (lf 112710479126669) (lf 9664503824) (lf 112710479126669) (lf 112710479126669)) (lf 1417261) (lf 44535523139655) (lf 1974503)) (node (node (lf 17044108140551) (lf 12483584058) (lf 17044108140551) (lf 17044108140551)) (lf 3557187605) (lf 16443416787) (lf 8121131113)) (node (node (lf 120409073885339) (lf 131953878499386) (lf 120409073885339) (lf 120409073885339)) (lf 102816283967642) (lf 120960977617050) (lf 3359007)) (node (node (lf 1008911880251703440) (lf 138553498501216) (lf 1008911880251703440) (lf 1008911880251703440)) (lf 127008023060679) (lf 1941733) (lf 3244381)))) (node (node (node (node (lf 4764852231) (lf 3506539) (lf 4764852231) (lf 4764852231)) (node (lf 1482925) (lf 138554169589866) (lf 1482925) (lf 1482925)) (lf 14564335817) (lf 66528037642313)) (node (node (lf 113811198697607) (lf 126454038577176) (lf 113811198697607) (lf 113811198697607)) (lf 11879702695) (lf 101553310987325458780586000) (lf 1990771)) (node (node (lf 118209782145159) (lf 16643981347) (lf 118209782145159) (lf 118209782145159)) (lf 101717107957927) (lf 972895731106496662) (lf 1711436585663037500)) (node (node (lf 10478164998020038557708) (lf 15033172035) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 103916399599773) (lf 123709890977997) (lf 3211577))) (node (node (node (lf 84122371432583) (lf 3342709) (lf 84122371432583) (lf 84122371432583)) (lf 7046832169) (lf 120410282221707) (lf 1630362445917274154)) (node (node (lf 1812127763) (lf 123155772080156) (lf 1812127763) (lf 1812127763)) (lf 106114751783081) (lf 63228026216531) (lf 68727597867123)) (node (node (lf 14563877013) (lf 16107552880) (lf 14563877013) (lf 14563877013)) (lf 94300641405253634983526424) (lf 136903762043093) (lf 3260675)) (node (node (lf 10671579287) (lf 136353267253326) (lf 10671579287) (lf 10671579287)) (lf 175926223011888) (lf 8265136760400524181660) (lf 3227973))) (node (node (node (lf 11476787339) (lf 85771570872336) (lf 11476787339) (lf 11476787339)) (lf 10994736873683535806474) (lf 7315496973) (lf 132507057873069)) (node (node (lf 1220629) (lf 123155906297886) (lf 1220629) (lf 1220629)) (lf 102816619602099) (lf 1744981) (lf 991347)) (node (node (lf 50029859659787) (lf 133053121708086) (lf 50029859659787) (lf 50029859659787)) (lf 1414163272303001642) (lf 1794139) (lf 3424531)) (node (node (lf 12953297049) (lf 128657491050586) (lf 12953297049) (lf 12953297049)) (lf 1745101) (lf 1859683) (lf 3293523))) (node (node (node (lf 1171471) (lf 133050571571216) (lf 1171471) (lf 1171471)) (lf 7315234859) (lf 1504246261309030414) (lf 1925327)) (node (node (lf 47832447049751) (lf 13825064995) (lf 47832447049751) (lf 47832447049751)) (lf 7852204085) (lf 14564368533) (lf 8121032761)) (node (node (lf 120407194820747) (lf 12885450816) (lf 120407194820747) (lf 120407194820747)) (lf 35738222026781) (lf 1810525) (lf 3490079)) (node (node (lf 417827) (lf 16107044965) (lf 417827) (lf 417827)) (lf 127008023044231) (lf 7047274567) (lf 3440993))))) (node (node (node (node (node (lf 155659) (lf 3162467) (lf 155659) (lf 155659)) (node (lf 1859747) (lf 16644874360) (lf 1859747) (lf 1859747)) (lf 5436416071) (lf 15638257863)) (node (node (lf 96216999387275) (lf 10939990040) (lf 96216999387275) (lf 96216999387275)) (lf 11879686315) (lf 1712209) (lf 1080992568866095278)) (node (node (lf 100615985504407) (lf 14631067738) (lf 100615985504407) (lf 100615985504407)) (lf 12685058227) (lf 5973401623) (lf 136905641238745)) (node (node (lf 8043492070650799079562) (lf 12885729344) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 68723570860061) (lf 68725718605909) (lf 3260709))) (node (node (node (lf 11208351879) (lf 3285391) (lf 11208351879) (lf 11208351879)) (node (lf 100617059377319) (lf 138554706460786) (lf 100617059377319) (lf 100617059377319)) (lf 8560262142083443769480) (lf 136905372803273)) (node (node (lf 1187857) (lf 138548666662936) (lf 1187857) (lf 1187857)) (lf 11745419407) (lf 132506252353741) (lf 7718330419)) (node (node (lf 48929945346069) (lf 12483674170) (lf 48929945346069) (lf 48929945346069)) (lf 101167352135830) (lf 53332287348809) (lf 139104664395965)) (node (node (lf 12684861581) (lf 16643981379) (lf 12684861581) (lf 12684861581)) (lf 106115557073053) (lf 139103053766861) (lf 3326269))) (node (node (node (lf 900812294652559497) (lf 3449251) (lf 900812294652559497) (lf 900812294652559497)) (lf 15637749927) (lf 981897982156300426) (lf 15772442795)) (node (node (lf 5570453523) (lf 136349911810076) (lf 5570453523) (lf 5570453523)) (lf 132503030833297) (lf 133605092925651) (lf 139104933028083)) (node (node (lf 1269787) (lf 105565330604086) (lf 1269787) (lf 1269787)) (lf 106115288719513) (lf 136903762043081) (lf 3514795)) (node (node (lf 10671595673) (lf 15369683030) (lf 10671595673) (lf 10671595673)) (lf 12953526449) (lf 1843297) (lf 3211591))) (node (node (node (lf 7453250302387237781643) (lf 102264245534736) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 129204227498123) (lf 14832771277) (lf 139104396091565)) (node (node (lf 10182981059645284720658) (lf 133051511095326) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 133603213631667) (lf 6241853525) (lf 942167)) (node (node (lf 87421711769739) (lf 113262180548666) (lf 87421711769739) (lf 87421711769739)) (lf 103916399648923) (lf 1558295504352788506) (lf 3375385)) (node (node (lf 12953264273) (lf 15033213024) (lf 12953264273) (lf 12953264273)) (lf 47834058006599) (lf 1089999767986790562) (lf 3211609)))) (node (node (node (node (lf 1335431) (lf 3342691) (lf 1335431) (lf 1335431)) (node (lf 10773348927599370633250) (lf 131956831289446) (lf 10773348927599370633250) (lf 10773348927599370633250)) (lf 5973352521) (lf 15504007335)) (node (node (lf 96217938927759) (lf 105563317338136) (lf 96217938927759) (lf 96217938927759)) (lf 15906250925) (lf 62128917192783) (lf 1657386792527921200)) (node (node (lf 118209782161559) (lf 15436374118) (lf 118209782161559) (lf 118209782161559)) (lf 12416622741) (lf 12617969311018801217558) (lf 136905574121688)) (node (node (lf 1286173) (lf 131954281152576) (lf 1286173) (lf 1286173)) (lf 95509714816837451367415836) (lf 68725718605853) (lf 3162411))) (node (node (node (lf 13356032135) (lf 3482023) (lf 13356032135) (lf 13356032135)) (lf 100617059360903) (lf 58829979639883) (lf 9150666052578913616040)) (node (node (lf 10035389090457605750792) (lf 100066027552796) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 62125695672337) (lf 8855446076609906966728) (lf 133605898215603)) (node (node (lf 48932092846089) (lf 14362722390) (lf 48932092846089) (lf 48932092846089)) (lf 1515577) (lf 66526963769429) (lf 139104597278908)) (node (node (lf 1302559) (lf 123159127523406) (lf 1302559) (lf 1302559)) (lf 139100905906333) (lf 123709890928797) (lf 3440961))) (node (node (node (lf 2885902347) (lf 3391869) (lf 2885902347) (lf 2885902347)) (lf 15637881001) (lf 1679437) (lf 62129722712141)) (node (node (lf 10403111059) (lf 100066161770526) (lf 10403111059) (lf 10403111059)) (lf 8855301943827497320592) (lf 120410953375891) (lf 139104664576181)) (node (node (lf 50029859676187) (lf 119858981978166) (lf 50029859676187) (lf 50029859676187)) (lf 136902151184565) (lf 136903762026649) (lf 3244301)) (node (node (lf 10671562897) (lf 133055269191766) (lf 10671562897) (lf 10671562897)) (lf 680003) (lf 193520556802128) (lf 3408207))) (node (node (node (lf 112709673787531) (lf 117657408552976) (lf 112709673787531) (lf 112709673787531)) (lf 129205167022219) (lf 15906480269) (lf 9298240007368016167084)) (node (node (lf 954862087519273109) (lf 1425571) (lf 954862087519273109) (lf 954862087519273109)) (lf 8929043885775664726162) (lf 7852433429) (lf 712759)) (node (node (lf 120407060603027) (lf 15369453626) (lf 120407060603027) (lf 120407060603027)) (lf 103366643826858) (lf 120410684874907) (lf 3391773)) (node (node (lf 864778000343957648) (lf 131956428636256) (lf 864778000343957648) (lf 864778000343957648)) (lf 56630151012359) (lf 958565) (lf 3473755)))) (node (node (node (node (lf 89070240874630) (lf 3359083) (lf 89070240874630) (lf 89070240874630)) (node (lf 1417385) (lf 131957099724906) (lf 1417385) (lf 1417385)) (lf 14564270279) (lf 1908841)) (node (node (lf 113811198697611) (lf 119856968712216) (lf 113811198697611) (lf 113811198697611)) (lf 8707709976289488486540) (lf 62127843418129) (lf 16175145137)) (node (node (lf 100615985488007) (lf 16107462768) (lf 100615985488007) (lf 100615985488007)) (lf 16443154581) (lf 118211661586583) (lf 136904768684216)) (node (node (lf 10478164980977407000588) (lf 13825065027) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 139101174472891) (lf 105180088500219139439820828) (lf 3162419))) (node (node (node (lf 40133852274697) (lf 3178869) (lf 40133852274697) (lf 40133852274697)) (lf 8486285992611741450374) (lf 99740291179273090748661770) (lf 58830516477995)) (node (node (lf 1812111379) (lf 113260167282716) (lf 1812111379) (lf 1812111379)) (lf 106114751783085) (lf 1728595) (lf 1099011914909499570)) (node (node (lf 10268893333) (lf 1876142) (lf 10268893333) (lf 10268893333)) (lf 35737953443865) (lf 66526963769369) (lf 3187075)) (node (node (lf 157232243359758) (lf 128656685744206) (lf 157232243359758) (lf 157232243359758)) (lf 9298023808193998979228) (lf 139103053717661) (lf 3547567))) (node (node (node (lf 10403029131) (lf 3539325) (lf 10403029131) (lf 10403029131)) (lf 58827831877675) (lf 7315529805) (lf 110016824868412175078228012)) (node (node (lf 14161240211) (lf 113260301500446) (lf 14161240211) (lf 14161240211)) (lf 63225878454323) (lf 981902380739747986) (lf 9150688575524852891828)) (node (node (lf 32437673615379) (lf 126456051843126) (lf 32437673615379) (lf 32437673615379)) (lf 9150449853405299277976) (lf 8265118743802991411352) (lf 3457297)) (node (node (lf 15100797073) (lf 14630559834) (lf 15100797073) (lf 15100797073)) (lf 1679561) (lf 15101305041) (lf 3293521))) (node (node (node (lf 112711552966797) (lf 126453501706256) (lf 112711552966797) (lf 112711552966797)) (lf 3288703019) (lf 43435743043599) (lf 1974479)) (node (node (lf 30238650343447) (lf 12885426211) (lf 30238650343447) (lf 30238650343447)) (lf 7852171315) (lf 14295916693) (lf 8121131097)) (node (node (lf 102815008776339) (lf 133053390143546) (lf 102815008776339) (lf 102815008776339)) (lf 1548349) (lf 120960977551514) (lf 3408159)) (node (node (lf 1008911880117485712) (lf 15435874405) (lf 1008911880117485712) (lf 1008911880117485712)) (lf 118210990497927) (lf 2007269) (lf 3318163)))) (node (node (node (node (lf 4764917767) (lf 3539307) (lf 4764917767) (lf 4764917767)) (node (lf 1876141) (lf 133057014022256) (lf 1876141) (lf 1876141)) (lf 15638077641) (lf 108807751456828358694338600)) (node (node (lf 113811198828687) (lf 128653061865496) (lf 113811198828687) (lf 113811198828687)) (lf 11879702671) (lf 123709085573325) (lf 7852679267)) (node (node (lf 6715326495144419672198) (lf 16644333688) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 101717107957911) (lf 118761685827734) (lf 1711436585662906428)) (node (node (lf 12684861595) (lf 15435874371) (lf 12684861595) (lf 12684861595)) (lf 139100906021037) (lf 139103322218715) (lf 3359035))) (node (node (node (lf 92918464454791) (lf 3252619) (lf 92918464454791) (lf 92918464454791)) (lf 7046897705) (lf 129207314800843) (lf 1630361895557480490)) (node (node (lf 3422740499) (lf 126454307012636) (lf 3422740499) (lf 3422740499)) (lf 97318524493969) (lf 50033618214931) (lf 68727329415221)) (node (node (lf 119309428007061) (lf 16241770610) (lf 119309428007061) (lf 119309428007061)) (lf 106115288719541) (lf 119311441764505) (lf 3293443)) (node (node (lf 10671579279) (lf 138552290541646) (lf 10671579279) (lf 10671579279)) (lf 175926222979120) (lf 9298167940976811344028) (lf 3260741))) (node (node (node (lf 13624270987) (lf 86871082516496) (lf 13624270987) (lf 13624270987)) (lf 102816082665643) (lf 14027432139) (lf 139104127639757)) (node (node (lf 15944596496403) (lf 15369224222) (lf 15944596496403) (lf 15944596496403)) (lf 100617462112403) (lf 5973385299) (lf 991335)) (node (node (lf 50031738740763) (lf 136351656640566) (lf 50031738740763) (lf 50031738740763)) (lf 1414163272303001626) (lf 51133398212635) (lf 3277077)) (node (node (lf 15100780697) (lf 131956025983066) (lf 15100780697) (lf 15100780697)) (lf 1876173) (lf 106994141352965631956762658) (lf 3342675))) (node (node (node (lf 43432789811215) (lf 136349106503696) (lf 43432789811215) (lf 43432789811215)) (lf 4094042157) (lf 1504245711217672206) (lf 1925295)) (node (node (lf 84023517546404981246148614) (lf 13825761358) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 7852236853) (lf 16443482325) (lf 8120901689)) (node (node (lf 120409073901723) (lf 113262583201856) (lf 120409073901723) (lf 120409073901723)) (lf 68723839311931) (lf 53332555817045) (lf 3522847)) (node (node (lf 811043) (lf 16108003440) (lf 811043) (lf 811043)) (lf 963883583378350214) (lf 6913024071) (lf 3473761))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 3195235) (lf 9518817198302440800262) (lf 9518817198302440800262)) (node (lf 368675) (lf 16912449637) (lf 368675) (lf 368675)) (lf 5973286983) (lf 15638257831)) (node (node (lf 113809185431691) (lf 11678187544) (lf 113809185431691) (lf 113809185431691)) (lf 12684992683) (lf 53331750412365) (lf 1974385)) (node (node (lf 118208171548823) (lf 15033172003) (lf 118208171548823) (lf 118208171548823)) (lf 12148170901) (lf 5839151175) (lf 136905641238713)) (node (node (lf 8043618172539944263826) (lf 15369502784) (lf 8043618172539944263826) (lf 8043618172539944263826)) (lf 35738221977629) (lf 51133398294557) (lf 3309861))) (node (node (node (lf 13355835527) (lf 3375473) (lf 13355835527) (lf 13355835527)) (node (lf 96218610196615) (lf 138555109113976) (lf 96218610196615) (lf 96218610196615)) (lf 1663051) (lf 136905372803241)) (node (node (lf 44531361898509) (lf 86871887822876) (lf 44531361898509) (lf 44531361898509)) (lf 792729753094504590) (lf 123709085556881) (lf 13651113095330339110962)) (node (node (lf 48929945346057) (lf 12886327360) (lf 48929945346057) (lf 48929945346057)) (lf 828762948696850582) (lf 66526963769431) (lf 139104127525053)) (node (node (lf 14832345229) (lf 16912449603) (lf 14832345229) (lf 14832345229)) (lf 139101174472877) (lf 121510733389981) (lf 3350935))) (node (node (node (lf 1138699) (lf 3187075) (lf 1138699) (lf 1138699)) (lf 12416589993) (lf 1053955576194228362) (lf 1062978719843958954)) (node (node (lf 82814444134824463330082835) (lf 138548935098396) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 106114751733905) (lf 118211795902611) (lf 136905641320661)) (node (node (lf 17044376608787) (lf 12214362166) (lf 17044376608787) (lf 17044376608787)) (lf 136902151184567) (lf 119311441666201) (lf 3547567)) (node (node (lf 10671595665) (lf 126458199326806) (lf 10671595665) (lf 10671595665)) (lf 106115490054320) (lf 53332555800657) (lf 3342663))) (node (node (node (lf 9887797121270329483274) (lf 105562780467216) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 102816082649227) (lf 15906513101) (lf 132507057627309)) (node (node (lf 10182981059645553156114) (lf 136350046027806) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 133602945163411) (lf 7852466261) (lf 942135)) (node (node (lf 102815008792731) (lf 117660227125306) (lf 102815008792731) (lf 102815008792731)) (lf 103916399583387) (lf 121510733439179) (lf 3424537)) (node (node (lf 15100747921) (lf 15369764960) (lf 15100747921) (lf 15100747921)) (lf 56630151028807) (lf 827491) (lf 3277145)))) (node (node (node (node (lf 1204363) (lf 3359079) (lf 1204363) (lf 1204363)) (node (lf 1384611) (lf 133056342933606) (lf 1384611) (lf 1384611)) (lf 7047094345) (lf 127008828350631)) (node (node (lf 113811198713999) (lf 10201096216) (lf 113811198713999) (lf 113811198713999)) (lf 12684992653) (lf 53331750412305) (lf 1657386792527724592)) (node (node (lf 100615985488019) (lf 15704342563) (lf 100615985488019) (lf 100615985488019)) (lf 16443187381) (lf 119311441748167) (lf 136905574121656)) (node (node (lf 51129237069837) (lf 133053792796736) (lf 51129237069837) (lf 51129237069837)) (lf 106115557187765) (lf 68725987057749) (lf 3244331))) (node (node (node (lf 7305658333200028598407) (lf 3506545) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 127005875364007) (lf 50033081278475) (lf 1925227)) (node (node (lf 7674638247921714299016) (lf 102265050841116) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 62126769446953) (lf 8855378520966094717072) (lf 134156727894226)) (node (node (lf 10330573011789929414664) (lf 14631157850) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 35737953558553) (lf 53332287332377) (lf 139104060407996)) (node (node (lf 17044242358287) (lf 13825253454) (lf 17044242358287) (lf 17044242358287)) (lf 7084401006900703232156) (lf 139103322218701) (lf 3473729))) (node (node (node (lf 5033385995) (lf 3416479) (lf 5033385995) (lf 5033385995)) (lf 15637749897) (lf 5436448843) (lf 62129722712109)) (node (node (lf 12013723795) (lf 102265185058846) (lf 12013723795) (lf 12013723795)) (lf 8855301943827497287824) (lf 133605092909203) (lf 139104933028053)) (node (node (lf 50029725442067) (lf 123157516910646) (lf 50029725442067) (lf 50029725442067)) (lf 136902151184553) (lf 136904298930377) (lf 3293453)) (node (node (lf 12953313433) (lf 136353804124246) (lf 12953313433) (lf 12953313433)) (lf 811075) (lf 193520556769360) (lf 3457359))) (node (node (node (lf 95118293049483) (lf 119856431841296) (lf 95118293049483) (lf 95118293049483)) (lf 8633859947400709554314) (lf 8707854109071898132620) (lf 8855504637150434525356)) (node (node (lf 1237015) (lf 12214255651) (lf 1237015) (lf 1237015)) (lf 8929061900174174208146) (lf 14564368595) (lf 13798705061769037660214)) (node (node (lf 102814874558603) (lf 126456320278586) (lf 102814874558603) (lf 102814874558603)) (lf 103366643826842) (lf 120960977617098) (lf 3490077)) (node (node (lf 1008893188419813520) (lf 133055940280416) (lf 1008893188419813520) (lf 1008893188419813520)) (lf 98531217821732469624815622) (lf 1876195) (lf 3490139)))) (node (node (node (node (lf 1105927) (lf 3391851) (lf 1105927) (lf 1105927)) (node (lf 1482921) (lf 133056611369066) (lf 1482921) (lf 1482921)) (lf 15638012103) (lf 62129454243913)) (node (node (lf 96217938911367) (lf 123155503644696) (lf 96217938911367) (lf 96217938911367)) (lf 97318524510375) (lf 62128917192777) (lf 132507057856721)) (node (node (lf 118208171532423) (lf 16241279011) (lf 118208171532423) (lf 118208171532423)) (lf 1499191) (lf 118761685926086) (lf 2072701)) (node (node (lf 10478164998020038606868) (lf 14362001475) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 103916399665309) (lf 105181121517887267174711324) (lf 3326259))) (node (node (node (lf 40134926082057) (lf 3277173) (lf 40134926082057) (lf 40134926082057)) (lf 8486322021408760414342) (lf 120410416455883) (lf 1630362445917470794)) (node (node (lf 3422724115) (lf 117658213859356) (lf 3422724115) (lf 3422724115)) (lf 97318524526737) (lf 50033618231379) (lf 133605831098546)) (node (node (lf 12416393367) (lf 15436464230) (lf 12416393367) (lf 12416393367)) (lf 66524816023593) (lf 103972048106303450790821912) (lf 3195139)) (node (node (lf 157232243326990) (lf 131955220676686) (lf 157232243326990) (lf 157232243326990)) (lf 1581121) (lf 139103053652125) (lf 3178821))) (node (node (node (lf 13624254603) (lf 3383707) (lf 13624254603) (lf 13624254603)) (lf 58827831861259) (lf 5436448781) (lf 110016824881924623227781164)) (node (node (lf 14161436819) (lf 117658348077086) (lf 14161436819) (lf 14161436819)) (lf 63225878437907) (lf 1089988771796639890) (lf 9298262528114529304756)) (node (node (lf 50029859659795) (lf 128655075131446) (lf 50029859659795) (lf 50029859659795)) (lf 1531963) (lf 9150562459341049888920) (lf 3490065)) (node (node (lf 15101075615) (lf 15369715802) (lf 15101075615) (lf 15101075615)) (lf 1745097) (lf 15101272273) (lf 3162451))) (node (node (node (lf 774704907479523466) (lf 128652524994576) (lf 774704907479523466) (lf 774704907479523466)) (lf 4094009387) (lf 1504246261309063238) (lf 1974447)) (node (node (lf 47830836387863) (lf 12886237248) (lf 47830836387863) (lf 47830836387863)) (lf 4094107701) (lf 14832836821) (lf 8121131065)) (node (node (lf 120407194820755) (lf 136351925076026) (lf 120407194820755) (lf 120407194820755)) (lf 35738222026805) (lf 990912328639266970) (lf 3440927)) (node (node (lf 319523) (lf 15436914790) (lf 319523) (lf 319523)) (lf 127008023109831) (lf 1892455) (lf 3375457)))) (node (node (node (node (lf 11208302727) (lf 3244397) (lf 11208302727) (lf 11208302727)) (node (lf 1876149) (lf 136355548954736) (lf 1876149) (lf 1876149)) (lf 15638143177) (lf 136905372803303)) (node (node (lf 6420178585566483398790) (lf 131951596797976) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 96218744414351) (lf 123709085573321) (lf 7852679251)) (node (node (lf 7895918115861830975622) (lf 16912449571) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 101717107859607) (lf 118211594469526) (lf 1711436585126035516)) (node (node (lf 14832345243) (lf 15704342595) (lf 14832345243) (lf 14832345243)) (lf 139100906021021) (lf 123709890977949) (lf 3391803))) (node (node (node (lf 92919001391241) (lf 3309943) (lf 92919001391241) (lf 92919001391241)) (lf 11879653543) (lf 120410416439435) (lf 15906726115)) (node (node (lf 5570224147) (lf 128653330300956) (lf 5570224147) (lf 5570224147)) (lf 106114751783057) (lf 63228026183699) (lf 68727597867061)) (node (node (lf 14564139161) (lf 16644423800) (lf 14564139161) (lf 14564139161)) (lf 101717107974297) (lf 123709622509769) (lf 3326211)) (node (node (lf 10671546511) (lf 119861129461846) (lf 10671546511) (lf 10671546511)) (lf 1441187618913452080) (lf 9298167940976811278492) (lf 3293509))) (node (node (node (lf 11476885643) (lf 10939924496) (lf 11476885643) (lf 11476885643)) (lf 96218878664843) (lf 14832738507) (lf 139104127639725)) (node (node (lf 29138736029715) (lf 126454441230366) (lf 29138736029715) (lf 29138736029715)) (lf 133602945179827) (lf 6241820755) (lf 991319)) (node (node (lf 50031738707987) (lf 138550679928886) (lf 50031738707987) (lf 50031738707987)) (lf 1414163272302936090) (lf 1558296054712647754) (lf 3162391)) (node (node (lf 12953297041) (lf 133055537627226) (lf 12953297041) (lf 12953297041)) (lf 1876181) (lf 133606435250403) (lf 3359063))) (node (node (node (lf 43432789794827) (lf 138548129792016) (lf 43432789794827) (lf 43432789794827)) (lf 3288702989) (lf 14027448519) (lf 1892559)) (node (node (lf 87421443301523) (lf 14362001443) (lf 87421443301523) (lf 87421443301523)) (lf 7852171285) (lf 1761367) (lf 66528306077785)) (node (node (lf 120409073868947) (lf 117660629778496) (lf 120409073868947) (lf 120409073868947)) (lf 33539064504349) (lf 53332555817037) (lf 3178789)) (node (node (lf 1368227) (lf 16241279077) (lf 1368227) (lf 1368227)) (lf 1035941177416278150) (lf 13208337187768711561254) (lf 3490145))))) (node (node (node (node (node (lf 1138823) (lf 3260771) (lf 1138823) (lf 1138823)) (node (lf 434211) (lf 16913309820) (lf 434211) (lf 434211)) (lf 7047028807) (lf 128108608413863)) (node (node (lf 96216999387271) (lf 100065759117336) (lf 96216999387271) (lf 96216999387271)) (lf 15906218155) (lf 62127843434573) (lf 62129722695761)) (node (node (lf 100615582834823) (lf 15033720928) (lf 100615582834823) (lf 100615582834823)) (lf 16443154611) (lf 5839151127) (lf 136905641107641)) (node (node (lf 8043618172539944263818) (lf 126456722931776) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 68723839311925) (lf 68725718605901) (lf 3326245))) (node (node (node (lf 11208417415) (lf 3408241) (lf 11208417415) (lf 11208417415)) (lf 100616656707719) (lf 50033081294923) (lf 136904835670185)) (node (node (lf 44533509398541) (lf 10940022812) (lf 44533509398541) (lf 44533509398541)) (lf 1450033) (lf 132506252353737) (lf 134706483716307)) (node (node (lf 48932092846103) (lf 1425475) (lf 48932092846103) (lf 48932092846103)) (lf 101167352037526) (lf 53332287348761) (lf 139104597410012)) (node (node (lf 14832607389) (lf 117661569302606) (lf 14832607389) (lf 14832607389)) (lf 139101174472861) (lf 139103053766813) (lf 3375425))) (node (node (node (lf 1006739467) (lf 3219847) (lf 1006739467) (lf 1006739467)) (lf 15637815465) (lf 1053962173263995018) (lf 1941613)) (node (node (lf 12013707411) (lf 10940039198) (lf 12013707411) (lf 12013707411)) (lf 132503030800529) (lf 133605361361107) (lf 136905641320629)) (node (node (lf 17044376608779) (lf 113261912113206) (lf 17044376608779) (lf 17044376608779)) (lf 136901614297257) (lf 136903762043033) (lf 3383707)) (node (node (lf 12953313437) (lf 128657222615126) (lf 12953313437) (lf 12953313437)) (lf 581699) (lf 1585320401323098192) (lf 3342667))) (node (node (node (lf 86321394720907) (lf 9664225296) (lf 86321394720907) (lf 86321394720907)) (lf 129205167055019) (lf 15906611405) (lf 139104127393965)) (node (node (lf 954862087250813074) (lf 138549069316126) (lf 954862087250813074) (lf 954862087250813074)) (lf 133603213598867) (lf 5973385237) (lf 843863)) (node (node (lf 120407194837147) (lf 119859250413626) (lf 120407194837147) (lf 120407194837147)) (lf 102816351084699) (lf 121510733439131) (lf 3522841)) (node (node (lf 15101075609) (lf 126458870415456) (lf 15101075609) (lf 15101075609)) (lf 56630687948871) (lf 860261) (lf 3359067)))) (node (node (node (node (lf 1335435) (lf 3211625) (lf 1335435) (lf 1335435)) (node (lf 1417379) (lf 136354877866086) (lf 1417379) (lf 1417379)) (lf 7047159881) (lf 15503777959)) (node (node (lf 96217938911371) (lf 113259898847256) (lf 96217938911371) (lf 96217938911371)) (lf 15906349229) (lf 62127843434513) (lf 1657386792259289136)) (node (node (lf 118208171532435) (lf 15704809578) (lf 118208171532435) (lf 118208171532435)) (lf 12685058197) (lf 119311441748119) (lf 136905573990584)) (node (node (lf 51131384569883) (lf 136352327729216) (lf 51131384569883) (lf 51131384569883)) (lf 106115557187757) (lf 68725987057741) (lf 3309867))) (node (node (node (lf 1122313) (lf 3539313) (lf 1122313) (lf 1122313)) (lf 127005875298439) (lf 58829174300683) (lf 59930565173323)) (node (node (lf 1204243) (lf 105563585773596) (lf 1204243) (lf 1204243)) (lf 62125695639569) (lf 8855446076609906966672) (lf 134156727894194)) (node (node (lf 10330573028832560988180) (lf 15033811040) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 66524816023607) (lf 66526963769417) (lf 1139544861982818492)) (node (node (lf 1288046537603203086) (lf 15369617486) (lf 1288046537603203086) (lf 1288046537603203086)) (lf 9298023808194401697964) (lf 123709890863261) (lf 3506497))) (node (node (node (lf 5033517067) (lf 3473789) (lf 5033517067) (lf 5033517067)) (lf 8560118009301034123400) (lf 6241755211) (lf 68726792478797)) (node (node (lf 14161207443) (lf 105563719991326) (lf 14161207443) (lf 14161207443)) (lf 1466419) (lf 133605361344659) (lf 139104933028021)) (node (node (lf 50029725442059) (lf 12214640694) (lf 50029725442059) (lf 50029725442059)) (lf 136902151184537) (lf 136904298930329) (lf 3326221)) (node (node (lf 15100797081) (lf 138552827412566) (lf 15100797081) (lf 15100797081)) (lf 696393) (lf 123709890961617) (lf 3490127))) (node (node (node (lf 95118293082253) (lf 123154966773776) (lf 95118293082253) (lf 95118293082253)) (lf 8633913990596238000266) (lf 1695823) (lf 1974507)) (node (node (lf 17044108140563) (lf 12215148598) (lf 17044108140563) (lf 17044108140563)) (lf 3825639475) (lf 14832804051) (lf 2039929)) (node (node (lf 120407060603019) (lf 128655343566906) (lf 120407060603019) (lf 120407060603019)) (lf 103366643761306) (lf 990912328639266970) (lf 3522845)) (node (node (lf 1008911880251736216) (lf 136354475212896) (lf 1008911880251736216) (lf 1008911880251736216)) (lf 118211393167559) (lf 1908965) (lf 3539291)))) (node (node (node (node (lf 1543626759) (lf 3457387) (lf 1543626759) (lf 1543626759)) (node (lf 1876137) (lf 136355146301546) (lf 1876137) (lf 1876137)) (lf 13490512009) (lf 62129454243881)) (node (node (lf 113810124955783) (lf 15369175064) (lf 113810124955783) (lf 113810124955783)) (lf 11879702699) (lf 62128917192721) (lf 1085497268139327664)) (node (node (lf 118209782210711) (lf 16241680498) (lf 118209782210711) (lf 118209782210711)) (lf 3825655859) (lf 118761685926038) (lf 1711436585663037532)) (node (node (lf 10478164998020038606860) (lf 14630469699) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 139100906021045) (lf 123709890978005) (lf 3473717))) (node (node (node (lf 9740205152083120300038) (lf 3309941) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 3825606697) (lf 129207314784459) (lf 1630362445917470762)) (node (node (lf 5570207763) (lf 119857237147676) (lf 5570207763) (lf 5570207763)) (lf 132503030849709) (lf 63228026200147) (lf 2007157)) (node (node (lf 14563877015) (lf 15704899690) (lf 14563877015) (lf 14563877015)) (lf 66524816023577) (lf 123709622509781) (lf 3227907)) (node (node (lf 1288046537603203086) (lf 133054732320846) (lf 1288046537603203086) (lf 1288046537603203086)) (lf 175926223011896) (lf 9298167940976811344076) (lf 3195205))) (node (node (node (lf 10403045515) (lf 83572547584016) (lf 10403045515) (lf 10403045515)) (lf 10994520700901422022666) (lf 7315628109) (lf 132507057873101)) (node (node (lf 7748434236364146507923) (lf 119857371365406) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 92487031301390908245950482) (lf 1089990970819895442) (lf 9298276040562678857908)) (node (node (lf 32437673615371) (lf 131953610063926) (lf 32437673615371) (lf 32437673615371)) (lf 33539064422427) (lf 9150593986187708924056) (lf 3522833)) (node (node (lf 10537345169) (lf 126458467762266) (lf 10537345169) (lf 10537345169)) (lf 1876169) (lf 123709823844560) (lf 3277139))) (node (node (node (lf 918820095555379338) (lf 131951059927056) (lf 918820095555379338) (lf 918820095555379338)) (lf 3020251149) (lf 1504246261309063182) (lf 1925351)) (node (node (lf 47832447000599) (lf 1335363) (lf 47832447000599) (lf 47832447000599)) (lf 3825639445) (lf 16443449557) (lf 8121032793)) (node (node (lf 102815008776331) (lf 138550948364346) (lf 102815008776331) (lf 102815008776331)) (lf 35738222026797) (lf 120410617757850) (lf 3473695)) (node (node (lf 352291) (lf 15705350250) (lf 352291) (lf 352291)) (lf 118211393151111) (lf 7047274595) (lf 3408225)))) (node (node (node (node (lf 13355786375) (lf 3260781) (lf 13355786375) (lf 13355786375)) (node (lf 1026919682631073954) (lf 138554572243056) (lf 1026919682631073954) (lf 1026919682631073954)) (lf 14564270217) (lf 136904835915977)) (node (node (lf 7600770206283894702214) (lf 133051108442136) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 11745452199) (lf 132506252353743) (lf 7852679219)) (node (node (lf 1253401) (lf 16912769148) (lf 1253401) (lf 1253401)) (lf 100617327796375) (lf 1777753) (lf 139104664527069)) (node (node (lf 121508719730843) (lf 16107044931) (lf 121508719730843) (lf 121508719730843)) (lf 106115557138589) (lf 139103053766869) (lf 3506491))) (node (node (node (lf 756688309946753158) (lf 3342711) (lf 756688309946753158) (lf 756688309946753158)) (lf 12416524455) (lf 129207314768011) (lf 15906726091)) (node (node (lf 3422773267) (lf 131951865233436) (lf 3422773267) (lf 3422773267)) (lf 132504104607919) (lf 102158438002440724053245970) (lf 112434528969722038816768052)) (node (node (lf 119309428007049) (lf 16912859260) (lf 119309428007049) (lf 119309428007049)) (lf 136901614297269) (lf 136904298930391) (lf 3350935)) (node (node (lf 87421577519247) (lf 123159664394326) (lf 87421577519247) (lf 87421577519247)) (lf 12953559225) (lf 9298154428528259072156) (lf 3342661))) (node (node (node (lf 13624369291) (lf 11678122000) (lf 13624369291) (lf 13624369291)) (lf 102815948431499) (lf 15906480331) (lf 130307900154029)) (node (node (lf 29139004497941) (lf 128653464518686) (lf 29139004497941) (lf 29139004497941)) (lf 133603213615283) (lf 7852433491) (lf 991287)) (node (node (lf 50031738707979) (lf 105565599039546) (lf 50031738707979) (lf 50031738707979)) (lf 1414162721943142426) (lf 1558296054712647706) (lf 3211543)) (node (node (lf 15100780689) (lf 136354072559706) (lf 15100780689) (lf 15100780689)) (lf 125358554317000) (lf 1053968771944571042) (lf 3424599))) (node (node (node (lf 43432789794823) (lf 85772107743256) (lf 43432789794823) (lf 43432789794823)) (lf 7315365933) (lf 13893198023) (lf 1892527)) (node (node (lf 100615582834835) (lf 14362632278) (lf 100615582834835) (lf 100615582834835)) (lf 93091568025198314593337364) (lf 5973401683) (lf 66527500640313)) (node (node (lf 120409073868939) (lf 119859653066816) (lf 120409073868939) (lf 120409073868939)) (lf 68723570860085) (lf 68725987057755) (lf 3195173)) (node (node (lf 1400995) (lf 16242221170) (lf 1400995) (lf 1400995)) (lf 1035945575865442438) (lf 15638257891) (lf 3514795))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2492513c4c90a29 0x28ae42f8a298562 0x26e4516c48b08e9 0xf7a517ca1d13de) (w 0x1b9c4e64a318832 0x203642a880c9467 0x1e9c51ac8550ee1 0x226251cc1b1146f)) (q (w 0x21543d34a3b8a66 0x28fe51b83b8947b 0x28744f585331139 0x290e0ad81b09483) (w 0x29164ef88e512ea 0xeec3d8c7450f61 0x283c51d89e6948f 0xeec3a187ae9477))) (q (q (w 0x50c1b64a498ef2 0x210642188409497 0x155a526c15b12d1 0x15141ef4a4f8832) (w 0x275c0ad896c8a8b 0x294e51a87f494a3 0x21ca3cdc8550f35 0x1e1252aca0b092e)) (q (w 0x295e10587bd0fe6 0x8fc1914a5987a2 0x10ee21d856c94b7 0x28c252ec32b0645) (w 0x21544124a5f88b6 0x1dee3a2877a94c3 0x2072531c15b0366 0xf4432987b91076)))) (q (q (q (w 0x1d563ff87548ca7 0x20764ed8581117d 0xc8a532c379117d 0x42428d4a6781da) (w 0x1b6c36e89c494d3 0x29ac5198a0e94d7 0x29b60ad81b29467 0x29be49e86dd1255)) (q (w 0x21402882cd0525 0x3c10f80590126 0x1b6c36f895294e3 0x256c3748a0e94e7) (w 0x1bfc3474a7594e6 0x1fd441283bb0b9a 0xb9c00946ff8f4e 0x21143c94a778402))) (q (q (w 0x82c16b877d0f27 0x29ee08b81c094f3 0x1c6253ec30d0dad 0x10235ec6bd06fe) (w 0x106428d401d803a 0x3cc0da4a7f8822 0x2a0e18082e89503 0x2a1614282870e51)) (q (w 0x1ee2543c79b0f4d 0x164c1e887f11076 0x2a2636186b08b27 0x2a2e1dc8a370369) (w 0x2a364c8839112ed 0x2a341d3839d12bd 0x212c42687f6951b 0x2a4647f8012951f))))) (q (q (q (q (w 0x247c49f808f0025 0x2a563a388489527 0x1ebc54bc7ff0ff9 0x1f3254dc5cb1533) (w 0x1ffc3e747cd9056 0x2a7652985ca8f9f 0x2a7e425884d0f51 0x2a860b5816f0025)) (q (w 0x1fd4551c8550fcd 0x2a9e3a1879e954b 0x1dcc3cec84d0f39 0x2a9e55387ec9553) (w 0x2122481c9030025 0x247c0094aab9546 0x23d647a8012955b 0x4a483c9070025))) (q (q (w 0x208c3c148f191e2 0x38e071820b0eb6 0x2abe2d685a907bd 0x1ca22a2c53b0a89) (w 0x8742f885f3075a 0x340c24ab18436 0x1a044924185830e 0x126c1ef418792f6)) (q (w 0x5d40bc80129567 0x2ade167835a956b 0x1f723efc8430fbd 0x29843b847dd90aa) (w 0x26e436f89468ee3 0x23be47780129573 0xf7a55dc22d0651 0x1f743fa4abd8b46)))) (q (q (q (w 0x2afe426884a8fbb 0x87a3a1c7430ef1 0x211c3bf47798486 0x87a3ccc20b0f32) (w 0xf4247fc9c311fe 0x17cc3944ac18f6a 0x247c10f4ac38be2 0x1b7c472491f940e)) (q (w 0x1cfc3c34ac59196 0xbdc52b473f8416 0x1b0c387478787a2 0x17cc363877894af) (w 0x1de60fe870f0e26 0x17b4563c5f30d5d 0x2b2e1c9836c9593 0xee2566c05906e1))) (q (q (w 0x5ec0e04acf9532 0x2b4e265851695a3 0x2b560fe82010651 0x5ec0bb81731205) (w 0x2b6604781c095af 0x26c0e04adb82ee 0x250c36f898e95bb 0x253436f89ee95bf)) (q (w 0x2b8e36186ae95c3 0x1f2254aca950f91 0x2b9e3fa8ae590aa 0x21343f44ae988f2) (w 0xf7c25185d695d7 0x1c4c3668623155e 0x1b0c3854aed8e1e 0x2bc63e6877695df)))))) (q (q (q (q (q (w 0x2bd60da8af388f2 0x15b257bc18500c5 0xde44624af9887a 0xde445d4afb86f6) (w 0xde44b94afd92da 0xe2449f4aff9182 0x29240da4b019152 0x28043cc83389607)) (q (w 0x1e6647580128673 0x4a56acad50025 0xc1407448fb91f6 0x22e40a589d081d3) (w 0x17b42f986ac860b 0x2c1e2628516960b 0x7f41194b098a76 0x1b9c37089ca9617))) (q (q (w 0x23740a488ba961b 0xb641b54b0f92da 0x17cc3864b11871a 0x1d044144b138bde) (w 0x24ac292893c962b 0x27c42c589d0962f 0x21544094b199172 0x15dc22e844490ab)) (q (w 0x2c7604d8b1b8ae2 0xdb258fca9f076d 0xd6a590c3010612 0x1cc2591c3b7150e) (w 0x143be8b25908a 0x1cc40024b278416 0x204c31c47318e66 0x204e55f88268e67)))) (q (q (q (w 0x1c62399c7470e65 0xa0c1374b298d6e 0xcb419788a09657 0x2a1e543835c965b) (w 0x1e82597c17b0ae1 0x17b42f047458e8a 0x1e6c42445e18406 0x1f2653087c88f43)) (q (w 0x1d0641487410f59 0x2af2414c68d0776 0x13dc369459f8b3e 0x2af62b3836e94c3) (w 0x2052598c82b102d 0x13c426a4815909a 0x2cd627d872c9667 0x1f563da88450fa9))) (q (q (w 0x1e6224fc49f0bad 0x24e259bc0970136 0x192438e4b399456 0x2cf620983fc9677) (w 0x146a59fc51d0a2e 0x15da5a0c53d07de 0x19243464b438992 0x296e52d8b0a968b)) (q (w 0x22ba5a3c59907bd 0xac28e4b498706 0x13d41ef4b4b804e 0x8c0158480969b) (w 0x2d460ba81c0969f 0x2d4e29b853d07bd 0xf7a5aac3f70a39 0x84c1a94b578a9a))))) (q (q (q (q (w 0x1c4c18686d496b3 0xc0c1d64b5b8e16 0x2d7e2cb8b4696bb 0xb2e16682130595) (w 0x1c2a166c24506a1 0x1c4a5b0c6130d6e 0x2d961958b638c26 0x18a25b3c30106a1)) (q (w 0x2da6385870f0496 0x2dae4278b310c71 0x1e62559c49d1565 0x296c1944b6d82ea) (w 0x220e441801296df 0x1d1e3a388490e39 0xf440028b250f69 0x36c0198031164b))) (q (q (w 0xc6097813101c2 0xce33f867b0bbd 0x2dc639183110dad 0xf7a106c20d0025) (w 0x17cc5ad4b73894e 0xb8c1944b758e16 0x2de6340892a96ef 0xdba5bdc2e306e1)) (q (w 0x1d141ad4b7d871e 0x2e06313870a96ff 0xfea2efc5ed0bbd 0x2b3c2e443fb8826) (w 0x16ec1ec85bc959f 0x16f624b85cc8b77 0x145a5c1c7ff1059 0x15145344b858992)))) (q (q (q (w 0x2e1e27d86ac94d3 0x1caa5c4c4c70ae2 0x150c3854b8b8b36 0xf7c2698b8d8c4e) (w 0x92c3874b8f89de 0x104c28b4b918e16 0x1cac49f4b938a3a 0x118c23480ac972b)) (q (w 0x44408c8012972f 0x6c452985c89733 0x15b40a185791737 0x15c25cec4c91686) (w 0x6025cfc57708ba 0x6c25d0c0d106c6 0xb8c35a4ba381ea 0x2e9e4268772974b))) (q (q (w 0x10b6213842d1649 0xd725d4c5dd0d59 0x14fc28b4bab9552 0x2ebe1478726975b) (w 0x15c42b6805f0889 0x2ece1c483b69763 0x2ed618386a90da5 0xf542eb81df0959)) (q (w 0x1d1c3f34bb787b2 0x171a5dcc55d0e8f 0x2eee245847715ce 0x1025dec6490c69) (w 0x2efe124801f082e 0x290c3f4cba70fd1 0x2d5a5d3c15b0ac2 0x128c5b94b578a92))))))) (q (q (q (q (q (q (w 0x10ac0a5856096e7 0x1b1c1e182cc9783 0xb36349870b0e26 0x157440b882b0fd5) (w 0xdaa349c42b0c76 0x173240bc3070622 0x2f160d98bc394a6 0x6c25e3c07b091a)) (q (w 0xfd428e4bc98292 0x2f362bf85609797 0x157c5e7caa50b91 0x2f4e51583ba97a3) (w 0x1aba5c1cb830ff9 0x12543444bd585c6 0x13244964bd78c2a 0x2f6e573847497b3))) (q (q (w 0x2bc40da4bdd8b9a 0x196410f4bdf88ee 0x1c3c5c88b690602 0x2f8637489348cb3) (w 0x24825e1cbc30361 0x19643584be197c2 0x1a2232cc6c50a72 0x1ba44904be38916)) (q (w 0x1b145d4865897cb 0x2ea61358b7a8cb3 0x24f45f3c6db1269 0x2fae245893897d3) (w 0x24aa5f6c23d1615 0x1b6c49e4bef8dce 0x17225f9c6c517e3 0x1b7c4904bf58fee)))) (q (q (q (w 0x2fe61ce88a897ef 0x2e542bf8581127e 0x19645f74b958afe 0x196649a893311d6) (w 0xf425cac5791729 0x19645f847bf8f7e 0x2a7c38e4659926a 0x1a5634a870a953f)) (q (w 0x22a25fdc63d0d59 0x120c23a4bfd8b16 0xd6c3d0871c97ff 0x4c0bf89230706) (w 0x22a40a182cf01a2 0x6c2550c8eb1542 0x1ec45d94a5394a6 0x22a2601c8011803))) (q (q (w 0xa428b4c058706 0x18f435a4c078a2a 0x302e37389349813 0xd243874c0d9256) (w 0x30461bd8924981f 0x171a609c38306b5 0x305e3448c159706 0xe0c60cc36b1245)) (q (w 0x1f243444c1b86e6 0x307e2458a2d183b 0x145232cc6770cb1 0x172a610cc0707fa) (w 0x19e44948c238916 0x1c5c425884d0fee 0x309649f86ad0d6e 0x45c464815b1785))))) (q (q (q (q (w 0x145428e851f01da 0xa41934c279246 0x1c4a614c3fd0056 0x18f46124c2b868e) (w 0x15fc32b89390c8e 0x19641ef865b127e 0x184c60b46579266 0x2da41a3870d0a3e)) (q (w 0x30b628f85c8984b 0x175a617c53f16d1 0x30ce5f78c318a7e 0x2fec49983070dae) (w 0x119432b892f126a 0x24cc1ef865b08ce 0x9c58546578cb2 0x30d6190832317f7))) (q (q (w 0x2fea32bc6571811 0x2fee1908323042a 0x117c32b856d1259 0x24cc32c83df08ce) (w 0x309410f46578cee 0x171a32cc6a905ba 0xc843bc87f70a3e 0x87c4258347109a)) (q (w 0x1abc35b86c70e2e 0x19e4494848b0cb2 0x191c49988eb0c7a 0x172a31ec9390cae) (w 0x56c2af8659954a 0xdcc1bd8c189097 0x30661a488849813 0x24fc2bf863d17c1)))) (q (q (q (w 0x2da231ec65b0cbe 0x18f41ef84ed09e2 0x248a31ec6571266 0x18f45f8465f86de) (w 0x18f6337892f126a 0x24b45f0c4c917dd 0x18f649a86570c7a 0x309623384650bad)) (q (w 0x2fbc261853f07be 0x24d449986570c7a 0x195e0f288848c7b 0xf4440188450f69) (w 0x24d431e8bf08f6b 0x30de1a083208c7b 0x30e61ef84c317dd 0x1aba61dc0cf0645))) (q (q (w 0x248261ec6c705ba 0x1bac60cc5271832 0x1ee63dc83d0987f 0x310634488130e2d) (w 0x18f2621c6f70de6 0x1324537463d8cee 0x311e30e870a988b 0xa44928345064d)) (q (w 0x309c1bd83fd0056 0x2f94624c2e31246 0x1ff43ff88510e36 0x15fc35b86b5126a) (w 0x122c35686c3127e 0x171c49c86791252 0x24a42458c210a3e 0x24fc2bf89390cf2)))))) (q (q (q (q (q (w 0x2322625c6ad0d86 0x3b408b81431786 0x4c613851d1752 0x308428f88eb07fa) (w 0x309e49a86e91242 0x1ffc3d78c49076d 0x147c2bf85c70ffa 0x1ebc1db4c499842)) (q (w 0x1ff439487ff06e6 0x249462485cd127e 0xca41958707068a 0x309c5a58119064e) (w 0x24d431e86e91242 0x24a42458c210a3e 0x248a613c6791272 0x23241b88bc302b6))) (q (q (w 0x3b4066810f0196 0x309c00483fd0a3a 0x24a4610848b0a3e 0x312c49c86790c86) (w 0x31263618726984f 0x2e72625c7f50b95 0x2ad428e88c901da 0x308428f88eb07fa)) (q (w 0xd145d98924956b 0x2d2c08c83270656 0x24d43748921156a 0x171c3fe87ff0f5e) (w 0x24a4610848b0a3e 0x167c454893f0cf2 0x10dc2b685790b4a 0xf7c613892d173e)))) (q (q (q (w 0x30823fec9391266 0x24bc29f8ab58cf2 0x1c1c19147fd8ffa 0xd1c3bc8320984f) (w 0x2c044924c4d843e 0x15b2627c1c903aa 0x2fba628c4370b32 0x18a23fec9350ffa)) (q (w 0x31563898c538486 0x123c62bc1df10bd 0x1b1c16e86b098b3 0x3176629832698b7) (w 0x155a62fc15b0ac1 0x318628a851d0216 0x1ab23dec7bd07a1 0xc1c36b4c638bb2))) (q (q (w 0xeda632c6ad0d6a 0x1ff45f84c67866e 0x14fc61047fd926a 0x1ff633787fc98d3) (w 0x11dc635cae70b95 0x31be246807b18db 0x56c0a58bf91245 0x1f563ea83d097f3)) (q (w 0x2ad2574cae90b99 0x1ffc3f64ab58a72 0x1ff455a8c0c8fdb 0x2ad60bf85768ffb) (w 0xedc3f3ca3d0fcd 0x300e60185c8947b 0x24fa638c5a90e4d 0x31ce2bc857f0e4e))))) (q (q (q (q (w 0x1ff649a87fd17e1 0x145263acaaf0e4d 0x19dc3fe4c7787ea 0x24f46178bee8ffb) (w 0x1ff449986a717ce 0x8ca353c66f126a 0x8ce1918329047e 0x2fc263cc1c11191)) (q (w 0x191422e845b1862 0xf7c35389350c7a 0x24cc3fe8c0d0986 0x1aa46178bf098f7) (w 0x217a63ec933126a 0x8ca63fc92503d2 0x8ce28d83290056 0x11e2640c07b0365))) (q (q (w 0x98c6264c8387c2 0x248436382331732 0x23ac36d86e9127a 0x2fc2119c9351266) (w 0x31f435782330a7e 0x24d43fe8c0d18f6 0xc82353c6a70cde 0x6ca475c323004e)) (q (w 0x1c3a579c07b15e6 0x90400e4b99868a 0x31e06380e8803b 0xbb2074c2030bbd) (w 0x7f411842ed8402 0x177e2f986d28463 0x178a369c5f30da9 0x80417545e38406)))) (q (q (q (w 0x9be0ff826e85d7 0x8d2136c1ff04d9 0x17cc368423583fa 0xba610082e88da3) (w 0x1b5a36ac5f314f9 0x17c433646d78be6 0x18a62f786288cdb 0x19a2315c5ef0c55)) (q (w 0x17c433546698be2 0x29f61008a828cd7 0x2cda541c3b51671 0x17cc53040918122) (w 0x2cae0ff8b2a94c3 0x2ed2019c2030065 0x13ec5b84b378be6 0x9660fb82589673))) (q (q (w 0xfb2360c5eb0d81 0xf2421943ed878e 0x186e2f3861a8867 0xb5a35fc5eb0d7d) (w 0x7d411042d783f2 0x8862f4865483eb 0x95a25fc3cb097d 0x7ec2ed425783ee)) (q (w 0x19560808b088bb7 0xce20fcc1f914f1 0x16ac5db43399232 0x10b61e4842c94f3) (w 0x2e3a576cb1315d9 0x1cec0024b09842e 0x1cf639e80048e77 0x1239ac7350009)))))))) (q (q (q (q (q (q (q (w 0x1ce400247378e6e 0x3163ac80c4800b 0x82a39cc77d0415 0x1e0410547598efe) (w 0x1dfe3c1820a8efb 0xbfa105c7850415 0x1edc1e842ff8f2e 0xf463dd83d08f03)) (q (w 0x1bb23c1c83d0dd9 0x21343b546ed907e 0x1d9642187648ed7 0x1d4a062c8430189) (w 0x1ffc3b647539056 0x1d5e3d987568edb 0x1dba3b3c7b30ecd 0x2114401476f8f66))) (q (q (w 0x1e5e42287c08f0b 0x1d723a8c8450ea1 0x21143c5475d908a 0x1ece42388048f17) (w 0x1d6239ac8470e69 0x211c3c04759908e 0x1cde41d87368f03 0x1ee23bec83b0ef9)) (q (w 0x208c40347b79076 0x1eee411881e8f73 0x1dfa002c8230009 0x208c1e8477f9046) (w 0x1d263f9874887a3 0x1f4a3a6c7f30e99 0x1fcc3ec47c18fe6 0x1cee3f9873a8fa7)))) (q (q (q (w 0x1d3a3dec7f30f79 0x1e943c8474f8f4a 0x1e563d287948f23 0x1cf23d1c7a50f45) (w 0x7f4009473d8f4a 0x846108801283fb 0x4a101c2030025 0x80400941ff83fe)) (q (w 0x83e10780128403 0x4a3d2c8f70025 0x242c00947d9918e 0x1ffe48b80128fe7) (w 0x4a401c9130025 0x246c0094805914e 0x207e4878012900f 0x87a009c85d0025))) (q (q (w 0x3c10f400b8016 0x46008821e801f 0x87e2f283cd0bb5 0xca2edc5ed0bc5) (w 0x13c459b40338bda 0x208e2f98b388bc7 0x1a9a415c9331871 0x20ac49a46a78cee)) (q (w 0x20ee57587ca9057 0x20f649283451241 0x29f241fc1511825 0x3a435648438636) (w 0x24d45f988458d4e 0x20ae415893307be 0x211e007800b0401 0x22a2426c379076d))))) (q (q (q (q (w 0x16bc2af885d82a2 0x14fc5f748a78af2 0x2ecc374883c918f 0x10ac2ae87ef0f62) (w 0x1c3c19586731252 0x175c2d788a90af2 0x2abc49f84b30946 0x24cc5b484a30bae)) (q (w 0x1a9c49b882b126a 0x24d45f48845118e 0x126c341483d925a 0xcdc1dd48458946) (w 0x242e1718be491ef 0x214c3a2883f1246 0x1b0c49f892d126a 0x2fa407486b5059e))) (q (q (w 0xf12487c6a7107a 0xb8c16686970e0a 0x24e4492892303ce 0x19241b983890706) (w 0x22a448787170e36 0x15e423385af08c6 0x1b0c49f86b7126e 0x3a435a883d17d2)) (q (w 0x2fba166c82b0d4e 0xb342eb849b1842 0x24d4463882b126a 0x301438d42cd97d2) (w 0x9b2487c5790b5e 0x33c5b7491380ba 0x7541d949178012 0x2dec1b688c9050a)))) (q (q (q (w 0x246e45481430296 0x306c1b6805d0305 0x212438d8373189e 0x246e48d855f1546) (w 0x2cde1b6828504d9 0x2ce600680d306e2 0x2482422c8450bad 0x24b459c86e91236)) (q (w 0x22a42bc893f0966 0x2a8c453491b8b5e 0x246c491890f1092 0x229e49f84b3125a) (w 0x1a32487c3570c71 0xdec48dc3b90e82 0x1b0c45388449673 0x20ac49a8be90d8e))) (q (q (w 0xb3435486b70d4e 0x231c5f442cd907a 0x2fc2166c935059a 0x24d42b6845b1866) (w 0xb3449a8be10b32 0x1ec49442cd9056 0x15cc0ef843510be 0x6d45e481431152)) (q (w 0x20ae2cc80f51746 0x1ad241ec4ef170d 0x6ca422c6af09e2 0x231e23d88a795e2) (w 0x217c454807b0296 0x1c2a5b8c1e903c2 0x13f45c3ca6f0bfe 0x2ed633e8928971f)))))) (q (q (q (q (q (w 0x14525dbc6711271 0x2e3c5f0c92b0c12 0x13bc27d883d171f 0x2d5c5374bf389ea) (w 0x2e3e4998b8f0a6e 0x1b1449e86dd17c1 0x24cc1ef8b8f09ee 0x290c4644b8f859a)) (q (w 0x248417181171246 0x11d43e8877b0dbe 0x145428b83e101da 0x24b421586dd1256) (w 0x1b1449e89291762 0x2fcc27b85d70906 0xb345c786ad108a 0x1a9c49b893307be))) (q (q (w 0x2f8463b8a6e97c3 0x2e3c35684f70d8a 0x2e3e166893307be 0x13b426184f1170d) (w 0xb3449983df171e 0x2f86147866c970f 0x304e6388c058e56 0x2bec324858b1771)) (q (w 0x248c454893f124a 0x24e453c8c13068a 0x2484623870f05c6 0x24a421586eb14de) (w 0x19f45f9892b126e 0x13c44968b87108a 0x12cc26384c309da 0xb3449983df171e)))) (q (q (q (w 0x2c041dc4b878d4e 0x15825f9ca2b171f 0x162c0a8871d1556 0x1b146234c1b8706) (w 0xfa41f18b249873 0xdec3a083b887d3 0x31c62c58bc0989b 0x158c31a84b318c5)) (q (w 0x31ee58a868c98c7 0x217c515884f091e 0x75462781d30e3a 0x7245fe8c4f8e2a) (w 0x1ec1c48c7e97fb 0x1dec42481b30e3a 0x52c5e087ef1546 0x15e43248c4f1192))) (q (q (w 0x2edc627c5af1152 0x22a40f08a2898fb 0x2bac4128c710d1a 0x1ec23b87cb15ca) (w 0x24e43248bfd1192 0x120c25284a310be 0x2ff62158c7d0bae 0x2c042c587471781)) (q (w 0x20a23a3c7151152 0x217c5158337091e 0x24940ed81df110a 0x2e1c5fe82cc9053) (w 0xb345da86a7126e 0x31f662c88a897fb 0x134a63fc0cf09a5 0x176435a4c8581aa))))) (q (q (q (q (w 0x32261178326990f 0x202e10f873d1015 0x2ef403f807d01de 0x1dec59881b30362) (w 0x52c5e087ef0fd6 0x2482598c42b0b16 0x1b7c0a1825116f6 0x1dec40a81b30c72)) (q (w 0x1ec23b87d10f96 0x248c53187d09917 0x217c03d8c8b08ee 0x2cc44548c5903be) (w 0x24f45378541110a 0x192434c88e9124e 0x298e49b842b1272 0x77c42f807b17bd))) (q (q (w 0x3d459888a918b2 0x153c29f88851256 0x1a64474892714c6 0x298e49b842b1272) (w 0x246a598c05904d9 0x217c5158389091e 0x31660ea81d3124a 0x232449b89390c92)) (q (w 0xb342fa8bfd14c6 0x7244544c8b8d4e 0x17d453188c91916 0x298e3538bfd059a) (w 0x1d1e46487471249 0x298e1668a631769 0x1ab25fec42b1769 0x7e2645c01109a6)))) (q (q (q (w 0x2c3cc4c8d846e 0x1ac2647c00f0022 0x324e1678c918966 0x298e166867114c5) (w 0x1c342ff86211915 0x17fe36183bf0742 0xd6c0c880db03f1 0x18dc218825700ca)) (q (w 0x1d34454821f0c6a 0x82c0ef87850f16 0x28a415483310e72 0xedc37582371456) (w 0x1e7440a87a70772 0x6c43b98a350ed6 0x23a449880f517f2 0x24a2218c92506e6))) (q (q (w 0x2c54346867d091e 0x217c51583b90f5a 0x249421888c903a6 0x175c2a788850bfe) (w 0x119433383731272 0x312439586470cc2 0x24cc4958a6f0d86 0xf6416685f50d32)) (q (w 0x1a9c49b85590896 0x2e1c531893f0b5a 0xdac33389128863 0x17fe2d6872d06da) (w 0x1ec3c5c8a708ed 0x146a514cbf9114f 0x1b7c1f08921022e 0xee43d38ae508ea))))))) (q (q (q (q (q (q (w 0x23240ea89251456 0x28a61b9885f1452 0x28a2645c0090311 0x24e4494842b0baa) (w 0x1194251849b0e5a 0x1a9c49b8483094a 0x24fc218893d0b5a 0x1e2a2eacb8714c6)) (q (w 0x2edc514c07b091e 0x52c33e8c959252 0x784464885f1152 0x325e5fe81d503d2) (w 0x3bc26e86191649 0x158c380807d002e 0x21040d981b10ac2 0x1e9c3d58a351546))) (q (q (w 0x1adc1b98bf9076e 0x24c44998c750e5a 0x16b422588e9124e 0xcdc5c38a63127e) (w 0x2a8c42a8c629933 0xdcc39083b70f4e 0xb8c2ff47218c8e 0xb3c2598c868bff)) (q (w 0x21541ad85630c6a 0xedc3d3879b1546 0x24842ff892306f2 0x22a40a587210dbe) (w 0x24a464c86471052 0xcdc28f8bfd0cfa 0x24dc1668c97124a 0x175c2a08885127a)))) (q (q (q (w 0x24fc5c385ad0baa 0x1a9c49c843114c6 0x12cc0a185628bff 0xf8403c851d0382) (w 0x24a4247847508ee 0x1b7c49081170cfa 0xeec3d38ae51546 0x23240e9885f1456)) (q (w 0xcdc5fe89390bfe 0x24dc1668c97124a 0x1504442893d0d4e 0x2e1c2d685d50bae) (w 0x19c42188a63127e 0x119461845d5859a 0x16b421885d51892 0x10c65c38a63127e))) (q (q (w 0x1756172810d0645 0x1e622ffc2cf14b9 0x5fc390c321045e 0x205431a4a5d85c6) (w 0x2ff61c9872c94c7 0x166422d8c450ad9 0x31165c38431125a 0x50c21284351929)) (q (w 0x15542648b9f0ada 0x7540f3885f1192 0x175c1ec82cd03d2 0x30044544c638b32) (w 0x19245de88291036 0x4643cc4c01924a 0x30045db4c878222 0x24cc49f8c650bb2))))) (q (q (q (q (w 0x11d2600c93d126e 0x147431a83e10d0e 0x6c435a80ed0bb2 0x1a1e0a188c91742) (w 0x5d428e83f90f31 0x1a1c5db4c958372 0x21544208701192a 0x1e9c3d58a3515ca)) (q (w 0x1adc1b9819b076e 0x24a46008c750e5a 0x109421c843508be 0x22145cf856d066e) (w 0x249453785410992 0x24cc2eb851f18c6 0xf6416686a7126e 0x2e1c218892d0b32))) (q (q (w 0x248a343cc45127a 0xedc454837b02e2 0x59c46447ab9766 0x311611e83209803) (w 0x2ca2631c07b1769 0x184c1e2870d06e6 0x19243468689054e 0x19c44948939091e)) (q (w 0x1bac49083450cfa 0x1dcc3bb8abf162a 0x221407a8c63036a 0x217c0ea81e71192) (w 0x2c02631c93703d2 0x50c1dc8ba31802 0x22140ed8b8e9803 0x20bc3d8877b1802)))) (q (q (q (w 0x24e454186490d1a 0x129422d84a30ae6 0x24fc2cc89370906 0x94c2748a58971f) (w 0xdec1ae871d0e32 0x2974494892307c6 0x23a449389310cfa 0xcac19883330286)) (q (w 0x1f7c3d3850b0f56 0x1dd451a879d157e 0x50c07a8ba30ee6 0x22a462c8bb494bb) (w 0x133c52e4c018392 0x29762b685730966 0x176438c86b70d59 0x2afc0ef8bbd1602))) (q (q (w 0x28a43b9885f102a 0x19245cf81431746 0x2cdc5bd4c95927e 0x13a45604b3785c6) (w 0xdec38e87190f0a 0x2ef4285821f07c6 0x1dd440a8abf0fbe 0x249c498882b0ee6)) (q (w 0x20ae07a86490896 0x15ac4158b371245 0x10d44948c950966 0x232452e84250872) (w 0x192437589211802 0x17d449b86991272 0x175c28f893f0896 0x153c44286710b32)))))) (q (q (q (q (q (w 0x318c4928b8f0bae 0x15b22b5c93f0b32 0x166461884c908b6 0x604310800e9057) (w 0xe4c1df81d50e1a 0x126252ec19b0742 0x87c201863508e2 0x184c3e087850d12)) (q (w 0xaa4386820b0e72 0xee419583310666 0x2c543d3850b076e 0x28d405188150fbe) (w 0x7ac3b987750eee 0x11c60d580f51746 0xeb4117833f064d 0x5e40bd81b90f32))) (q (q (w 0x1bac49084711192 0x153c4428a5d124a 0x12cc26781430a3e 0x15cc2eb83730336) (w 0x199c39589390ada 0x191c330845f08ca 0x24ac2b58c490d86 0x24b42cc86871056)) (q (w 0x23a449889330862 0x1a9c49b86990b86 0x2e1c22582cd0bea 0x10c6266851c859b) (w 0x30e2238c3f90a39 0x2afc38d44998a92 0x10b625e842c8ad7 0xeda343c3e108e9)))) (q (q (q (w 0x2aac2af46a78f62 0x1c5c54a84748f0b 0x1dca3e0c6490856 0x1b6449e456b8ad6) (w 0xb3454ac93b14bb 0x298e53187ca966f 0xf7c27d84f516d1 0x2ee25c3cb371266)) (q (w 0x14525c7c6490856 0x2ee6371892b0c06 0x1c2a61cc6e31255 0x13bc27a8b871772) (w 0x24ec49983df09f6 0x157a5c3cb37059a 0x1b8449a4bb98fd2 0x13d45c38c4718c7))) (q (q (w 0x2cdc49983df09f6 0x1c6a5c3c2cd1276 0x32560a887858f0a 0xef264bc7cd08f5) (w 0x24ea1dec8530f62 0x28dc1db4c999872 0x1f2423a4c9b8362 0x7a43a34c9d8d12)) (q (w 0xe74395474783a6 0x32863438514993f 0x146a651c1df1455 0x191c3444ca581da) (w 0xb3c5334ca78e4e 0x301c06587989953 0x17c3cc4cab8a2e 0x301c2b685710196))))) (q (q (q (q (w 0x32be2608cad8a2e 0x1c625b6c17916d9 0x19243444cb1957e 0x24ec33b8c629967) (w 0x1d1a65bc2cd196b 0x24e42568a790c92 0x15245c385d71252 0x1d1e59b893307be)) (q (w 0x24ec53cc67118c5 0x2f823a3c747059a 0x1b34393872b0d2a 0x2e1c2eb8747127e) (w 0x24cc1ef8b370a92 0x1a564968cb7126e 0x24ec3a3c67d18c5 0x1c9a34ac695059a))) (q (q (w 0x30163668be1980a 0x2cdc2a48caf1871 0x24cc1ef8b870d2a 0x15b22a4c2cd1276) (w 0x12cc28b4695884a 0x2e1e35b8c40966f 0x32de1dd87410d1d 0x32e60a5858b0abd)) (q (w 0x221248bc0d5122d 0x76c4928a2b11ee 0x147247bc1df03c2 0xf3c25f4cbb804a) (w 0x1cf43e287db07da 0x158400c80490182 0x24da65eca2d0aba 0x9e41104cbf8cee)))) (q (q (q (w 0x24cc64742798c6a 0x1f563ea84be991f 0x1b6c660c6711269 0x1572662c93d1987) (w 0x33262598cc78856 0x28b4665c01907d9 0x171a666c48b08ee 0x1cf43e24ccf952e)) (q (w 0x333425e80490032 0x15742b08a2d08ee 0x41428b4cd18916 0x16cc2da83de99a7) (w 0x2fe4454872d19ab 0x23225fcc9330296 0x15842598bf919a6 0x12cc2ae4bf98aba))) (q (q (w 0x20941f08aa30a32 0x24843448c9d0216 0x24dc21586df0dee 0x14cc44286470c7a) (w 0x10ac5fc45198916 0x24e25fcc677126e 0x30746664cd79986 0x24dc21586db0dee)) (q (w 0x149429786470c7a 0x336633b8be6983b 0x33341db87b10fa1 0x24dc21586db0df6) (w 0xdcc1d3892519b2 0x149449c8c1d0e5a 0x22a42e285791276 0x15f43c087c30b02))))))))) (q (q (q (q (q (q (q (q (w 0x14bc29589271262 0x208639f88208a57 0x2024666821f14c5 0x298e3c087bd0f86) (w 0x145260ec6490e2d 0x28b42ae83e10966 0x145406784d6999b 0x12cc2af4cd98a36)) (q (w 0x146a66ec14319b7 0x24841f88cdf8216 0x146436d86df126a 0x146629988850a3e) (w 0x2c5c28f865917f1 0x24fc49e8533110a 0x33861f8851a97f3 0x24d4490810b17f2))) (q (q (w 0x147c28c86db0dbe 0x221452e893b162e 0x24e4245893d0a66 0x24d43248cbe8a33) (w 0x24f428c86db1886 0x202228cc9390916 0x30410f84bf0fa6 0x21545e6855d0c6a)) (q (w 0x1f4e38b88491546 0x2fe623b8ccb08e9 0x2eea28cccc50a31 0x19dc49b842b197a) (w 0x1fd449a8ae51546 0x122c2e386db0dba 0x297449e88e9124e 0x177463245198a32)))) (q (q (q (w 0x64060880a997b 0x15842ae86350092 0x215423a880b88ee 0x171c3fa8ae51546) (w 0xf3c5fc4ccb8856 0x1cd43eb87c3097e 0x12400c80c1000a 0x11d423b85610aba)) (q (w 0x171c3fa8ae51546 0x24f428c8cd699c7 0x335e2158cbe8a33 0x33842bf852b127d) (w 0x42c33889350a3e 0x1b6c36f89351242 0x24f458b8533110a 0x1ab2295c51914ba))) (q (q (w 0x32fa672c6c90986 0x249c498893514c6 0x339e36586ae997f 0x335c65f4ce985ba) (w 0x32fe32389350802 0x20b4675ca970b99 0x1864677c68919db 0x18f449b842b14c6)) (q (w 0x249c4988647197e 0x15ec2be8a5d1276 0x1b7436d852b0a32 0x331449c848b127a) (w 0xcdc0eb888494c7 0x1ec41dc83b71456 0xe9c2e689251002 0x15e449e872d06e6))))) (q (q (q (q (w 0x1604454857f127e 0x331449c848b14c6 0x165228cc5190a56 0x1e62295c7b70fe2) (w 0x15b42b984cb02de 0x11c608c84708b2b 0x18342ab813d0649 0x1ad428e84f70826)) (q (w 0x1e6406881110d62 0x15c402f8cab08e2 0x248449d84c90ada 0x1b6c36f86d9126a) (w 0x29bc2bc85c3127a 0x1e623dbc519125a 0x132465647f18996 0x32b639f881094c7))) (q (q (w 0x32fe5a1816f0b81 0x1722678c3f10a29 0x33d638d8cf3951e 0x33de1db8a990b91) (w 0x24cc65e83d50ff9 0x1a243788716997b 0x2afc65e89370c92 0x171c3fd87f7162a)) (q (w 0x1c5466189390916 0x132436d89350f6e 0x29bc49e86d91276 0x318265ec519125a) (w 0xf4c1ec84250d0e 0x1a1e2378bb10ada 0x50c491806116f5 0x1e640d88bc9173a)))) (q (q (q (w 0x3b408b81111192 0x169c1f888a90a3a 0x2b9433b86870b3e 0x171c40087f50ef6) (w 0x24fc33889390916 0x24ec2648471197a 0x1b7c36c89351242 0x24f44998a6f0db6)) (q (w 0x1edc28c892d0b86 0xf4c1ea8cbe8d0f 0x1ede26487fd087e 0x2e12630c16f1685) (w 0x1b64490893b0216 0x2c5c29988850dbe 0x146449686870a3e 0x31c0a04519927a))) (q (q (w 0x5061c9836e818f 0x1a1e36b86d517f5 0x1b5a5fdc379159d 0xfe428d4cbd8622) (w 0xdbc18182ea997f 0xd8c3964cc386e2 0x33ee54e81b099f3 0x9ac67ec16d06dd)) (q (w 0x15cc06984d499ff 0x1ac40a18ab69a03 0x2fcc4924d038ae2 0x195c5808c6697e7) (w 0x195e47b892517e6 0x175c25384a30a91 0xf542088cd88947 0xf541f88cd8894f)))))) (q (q (q (q (q (w 0x22a403d8c5691ef 0x45c4648cb9036a 0x145428d84b301da 0x1b7c49a892107e2) (w 0x1e9c51a8aa30db6 0x128c49689390cae 0x14f449f893d14c6 0x24bc5378a95059a)) (q (w 0xfc45f346578a32 0x2fce49e84c90a2a 0x24dc62bc6771269 0x16fc41486490db6) (w 0x195c662893917e6 0xb341e983d50a7a 0x29bc49f893d152a 0x32e232bc519125e))) (q (q (w 0x3204259877315d6 0x24b4208814b0a2a 0xb3429e8a630bae 0x20a45f985be9053) (w 0x7a445488c910be 0xf5429e81e103aa 0x195c54a82cd07a6 0x1464497893f14de)) (q (w 0x111622285728caf 0x2ec426a800d01a6 0x2fce17183209053 0x29ba662c53d14dd) (w 0xb346628a9514c6 0x341628c892f152a 0x2f7a683caf108ed 0x232449b807b0856)))) (q (q (q (w 0x3b408b867710be 0x175c28d84830952 0x29bc49a892107e2 0xb3449e86db0dbe) (w 0x24b428c892f152a 0x24bc1668cc51a0a 0x24f2537ca950a32 0x2ee40d84bdf8dba)) (q (w 0x45c464814b1773 0x145428d84b301da 0x1b7c49a892107e2 0x24f45ef892b0db6) (w 0x17442bc8a95059a 0x166c49685b11152 0x195c28c892f14de 0x195e39f88388a33))) (q (q (w 0x3bc078807d164d 0x6cc13d8385055a 0x1dec1db83bb0362 0x16442e543858f62) (w 0x2a5619583b694df 0x2f7e2d285a107bd 0x962682c6b70e19 0x32fa684c77d0f1a)) (q (w 0x10545ad4d0b822a 0x343e1f9851a9a1b 0x1f2623b87c90d19 0x2ce2688c3450789) (w 0x71c0e289251456 0x172c547871c9673 0x24e2689c5910706 0xbb253cc48b14f2))))) (q (q (q (q (w 0x345619483270602 0x173268bc113045e 0x32fc3fd8d198a3e 0x16c23b87990f9a) (w 0x704265842500f2 0x345a68dc5710ae6 0x346c0bd8b6d02ea 0x1b944958921022e)) (q (w 0x318c496893b0dc6 0x2324497893b14f2 0x345e2458bb694f3 0x10046898bdf1151) (w 0x1e34217861b04ae 0x1df45de86371022 0x9ec35d869b0e7e 0x1a3438b871d0472))) (q (q (w 0x24c449986490d12 0x2c543fa885511d2 0x172c3fb8abf0ff6 0x345c33889390af2) (w 0x1a6e28c86ef0bea 0x1df6631893f126e 0x20461f885430a35 0x1b944958921022e)) (q (w 0x167c63185190dc6 0x24cc65a8a790efa 0x24b4464892f1276 0x146c03c8c828efb) (w 0x14e41ef4a798382 0x46465f4c838a86 0x163429085c69a37 0x15442a583de9a3b)))) (q (q (q (w 0x347e27d8b5a8a97 0x28c627a84631461 0x3282690c61f16b5 0x15b2650c4250aca) (w 0x1fc428a4d019a02 0x307c1ef83e10872 0x2d6c21286130c3e 0x1fc64998caf0b2a)) (q (w 0x348e05581250369 0x22a2692c37b076d 0x346c2e585910fe2 0x1b8c49586e51242) (w 0x24ec28c893f0916 0x184c6578b5a8fe3 0x1fc43fd8b150d12 0x24e424586e31256))) (q (q (w 0x24ec28c89330ce2 0x349e0b585708fe3 0x165421c87990996 0x24e432487f08b2b) (w 0xee23f8c93f0ce2 0x1a545ee4d2986f6 0x143628f83e10a1a 0x1adc49283450e19)) (q (w 0x164438e87171602 0x184411785951152 0x1a2464186130a1a 0x2c5455f892b1242) (w 0x1fec3fb86e30dca 0x146449f89330b9a 0x24e4324848b0a3e 0x176c49d87f10ce2))))))) (q (q (q (q (q (q (w 0x24ec631893f126e 0x1fc665a892f125a 0x9c11f831d0461 0x32aa118c51b0c22) (w 0x32ae2b685710872 0x1fc695c2d5164d 0xedc0d9835b05de 0x34b63d8877b0e8a)) (q (w 0x1fc35282d31a55 0x122c51684790c5e 0x42c0f7462f8c9a 0x20c431783e10a36) (w 0xab40a48d2d0fa2 0xe941cd89251246 0x1adc3678373191e 0x191c32687270e5a))) (q (q (w 0x249c49886890d1e 0x122c28c81ab11d2 0x146a317c8a9125e 0x2f2407686038c06) (w 0x5fc41789230ef6 0x11421c85730c5e 0x32ac25984cb0f32 0x18841ef85951152)) (q (w 0x32bc49986130c3e 0xbb2317c5191a36 0x144c39683290736 0xf7c65586670996) (w 0xd1c64783f10c1e 0x1c4c385830d0462 0x32bc33889390c5e 0x1b9449589351242)))) (q (q (q (w 0x24ec49986e30dc2 0x32d42ed89370efa 0x183e49687f10a32 0x329a317c48b1a31) (w 0x1c32352c6130e06 0x34b2418c6cf067e 0xd741dc82ad04aa 0xe6c49289230292)) (q (w 0x199c3968373074a 0x22a44188c8f04e2 0x184411782290b2a 0x2484641850d0d4a) (w 0x2c5437186e51256 0x20043fd87b10e8a 0x19c449c848b0c5e 0x23a449389311266))) (q (q (w 0x1fc43078c630a32 0x1df4497892d1276 0x95665a89370bb6 0x24fc49b869b1275) (w 0x1c4a2cac93b18c6 0x320c30f83f10462 0x1b8c370892b126a 0x9542ca859f0b46)) (q (w 0x14644998cb50bb6 0x956497892d1276 0x165632e839b0e59 0x2d6a307c6770bc1) (w 0x2322317c3d50836 0x20bc3bd8c811802 0x15cc30981430d12 0x129422d8b5b10be))))) (q (q (q (q (w 0x24cc317854907b2 0x192428c85d70906 0x24e449f8cb5126e 0x318c12a892d0946) (w 0x1b8449d462f9276 0x16642a48d21126a 0x954496862f0b2e 0x1a0a2cbc9330a32)) (q (w 0x18be0dc8b6d197e 0xe943898621191d 0x146c08581eb068a 0x1b941f089351242) (w 0x18bc4648af30dc2 0x340436781430336 0x217c393872d0ae6 0xf64252846508b6))) (q (q (w 0x175c241893b08de 0x165c2cd84a30a32 0x18be65a8255125a 0x20a4389823118c5) (w 0x15241ea841b0822 0x175c65a85db0c5e 0x24ec23785970b36 0x165e49682550a32)) (q (w 0x18be515807b1605 0x165c34dc53f1871 0x95649d851904aa 0x45c28b8cdd14f1) (w 0x14541f08a2c8b2f 0x1fc617083288efb 0x2c5438b8b610d11 0x2d863fb8abf0ff6)))) (q (q (q (w 0x1b4a5b6c33f0e1d 0x2a8c2cb4c018622 0xd1c647459795ca 0x329e3108c2a9873) (w 0x32ae1ea83d90a91 0x32be22d845d1861 0x1b4a626cc4d0d1d 0x249266ec629042a)) (q (w 0x21545de4bd397a6 0x34ae5b085ca9a03 0x24e4696c48b0c92 0x146437089350ce2) (w 0x9542bf89371276 0x34be65a892f127e 0x34c61d483ab191d 0x34ce464815b04ad))) (q (q (w 0x1e640d4806d0cd9 0x346c27984c507b2 0x158c0a1851519b2 0x2a8c42a86350d42) (w 0x307c34483e1104a 0x24dc21585590c8e 0x1b8449a86e31256 0x122c49d86e51242)) (q (w 0x22a4698872d1272 0x187430985790b02 0x24ec37089350c42 0x2b945518cd089e7) (w 0x1a2460b8825080a 0x34d6245842b183e 0x1f0c3c084d919b1 0x1fdc2e3840517f2)))))) (q (q (q (q (q (w 0x28b41f08ccd15d6 0x13cc69a864b18d6 0x24d430e89390916 0x184c37186e11256) (w 0x156447489271262 0x32d449b842b1276 0x1464697892f04aa 0x13ce333872c880b)) (q (w 0x34c464788f707be 0x248436686cf194e 0x1b94385892b126a 0x160445486e30dc2) (w 0x156449d89330af2 0x1464697892f04aa 0x2a8c6664405880a 0x172c63587f5199b))) (q (q (w 0x19c449c8d2f8916 0x10ac49d86e31256 0x24bc12a8cb5126e 0x101649d8c63080a) (w 0x327263ec58b18f9 0x336461883e10906 0x1924371892b189e 0x1524309861d1272)) (q (w 0x24ec4998d2116b6 0x32d449b842b0ab2 0x1014655851904aa 0x313e49d8c63127e) (w 0x28ac0ea8b711191 0x11d457288250d1e 0x336424184a507c2 0x2abc371892b1862)))) (q (q (q (w 0x187430f89390a92 0x156449d89330c26 0x95465a89370856 0x146462784051956) (w 0x291e52387d096e3 0x129449c84751456 0xf8461884a30906 0x8c42a48aaf124a)) (q (w 0x24ac49088f7068a 0x1c4c19586e30dca 0x156449d893316e2 0x32d449b842b0bb6) (w 0x313c28c840504aa 0x10b2118c93b18c6 0xbd40724405896e 0x23240a58131025a))) (q (q (w 0x2b0420480ed022e 0x1cc428e871b0eb6 0x1a7425b84bd000a 0xf8400c80490966) (w 0x11d423b8bcd0aba 0x1d9c5728aa3157e 0x171c40087f50fee 0x15fc47489271262)) (q (w 0x1b9449086e31256 0x2b3a072c51f1276 0x335c072440986f6 0x151c22588851a2e) (w 0x24cc371892b1906 0x1464118893b04aa 0x1e3c08b8d3281cb 0x1a8439d851d0c76))))) (q (q (q (q (w 0x6402484b3097a 0x11d42b0855d07c2 0x1fd45728aa310aa 0x2eec60b85c70c9a) (w 0x1b8c49588e9124e 0x10b624586e51242 0x16044548d310e55 0x24dc21684b78af2)) (q (w 0x187431089390cee 0x147c12a86130e06 0x24ec49780e5127e 0x3342326c2310a32) (w 0x2b945518475080e 0x249c2e3842d0fea 0x2f72216c6e311d2 0x34c4114861107c2))) (q (q (w 0x184428883268d3b 0x199c3838c8f0452 0x22a434e872d0e56 0x320c28f85790b02) (w 0x2eda34ec8311266 0x17d428f869d085a 0x1b8c49586e51242 0x19dc49b85db1a2e)) (q (w 0x39449f82550c9a 0x1464118893b125e 0xfea072c25519ae 0x39463142558052) (w 0x24ec118869b1276 0x19bc62e40e58a32 0x1ba449589210a1e 0x24cc33b89350dce)))) (q (q (q (w 0x8c620e87fd0e12 0x10b649586e718ad 0xd62326cc270d5d 0x1c3449183451822) (w 0x193416786a905c6 0x143c31e864504a2 0x31e2326c5430ffa 0xd1c585815b0046)) (q (w 0x2dec19183291246 0x50c32686430d56 0x2a8c2ae855f084a 0x171c40087f50e8a) (w 0x147c33789390916 0x143c25986e91242 0x1b9c49585430ffa 0x14641188677126a))) (q (q (w 0x1ff45ec857f01ca 0x24d4373892b0a86 0x193628c80e50cee 0x1ff434dc4150a29) (w 0x1d6e3638b6c8d3b 0x9841198b91191d 0x24843ad82e316f6 0x312a5b6c9350dd2)) (q (w 0x248c0ad88c90b2e 0x19642af814316da 0x24e4245869d0966 0x24fc2bf864d0cde) (w 0x19dc49a86e91242 0x24d45f7851901ca 0x2c7c38d45978cee 0xb8c130836a963f)))))))) (q (q (q (q (q (q (q (w 0xdcc1bd892316db 0xd1c4928c8f163e 0x315a5b8c32b068a 0x1b1c5b889210dd2) (w 0x165c38587130d6e 0x193407285190afe 0x132434e4597927e 0x24d46438be496e3)) (q (w 0x13243db86770a2e 0x133c35a47b794c6 0x24b43db842c97b3 0x24bc49f864d0b2e) (w 0x21745e8459781ca 0x12cc1cd85b51246 0x323c624872918e6 0x20c41a3865b0ffa))) (q (q (w 0x24ac4908c830a86 0x1c3449a86e70dd2 0x24cc28f82310cee 0xf4c2dc42318d86) (w 0xeac34e8b690986 0x312439486770cde 0x24cc3ad8c8f0cba 0x8c45c8870b0ab2)) (q (w 0x24ac49086c3125e 0x19dc49a86e70dd2 0x19362cf8c488463 0x10b231ec9330c7a) (w 0x187c60647b78a86 0x18f43db870b16e2 0x165c3618231125a 0x2faa118c51901ca)))) (q (q (q (w 0x249c49a8ce30c3a 0x192460b459791d2 0x143c191463d8916 0x1ff65e7855c8f6f) (w 0x17d407486ad0966 0x39434c84fd0b2e 0x147c2bf87030856 0x303242ec519126e)) (q (w 0x18f449c885d0c3a 0x147c49b85190c26 0x345c671485d8afe 0x1a644748927126a) (w 0x34043fa4b7181ca 0x122c31e85c70bee 0x17ec1ab863a97d7 0x2afc23a85610e36))) (q (q (w 0x1fdc5728aa310aa 0x15fc21585c70fea 0x248c1bd8a3c981b 0x12cc17189250aba) (w 0x1ab4357832b068a 0x1464072870d1823 0xb0c34b4c278afe 0x2a5c2e446658cca)) (q (w 0x191c67987169897 0x199464782c70d2e 0x3034241848d10be 0x10ac2bf8beb1272) (w 0x2e9417187b697d7 0x1b1c3838beb1246 0x320c0728c270d6e 0x2dc437489211266))))) (q (q (q (q (w 0x147c2bf84fd0a32 0x2dc42fa80e90856 0x147c49b842b09fa 0x332a3dbc85d0afe) (w 0x2edc2bf848b0c92 0x23a434c89370a3e 0x1b9c49a80e5124e 0x8c449f87b71256)) (q (w 0x188425b47b7925e 0x1ff22cbc9350b2e 0x1a0a42ec4b30a3e 0x1ab442e8c730cc2) (w 0x10ac23785f501d2 0x2a642e6485d926e 0x122c4928a99876e 0x22a449c8373074e))) (q (q (w 0x15e42c086710e56 0x165c3868b710656 0x13f4641885d126a 0x24dc21586991266) (w 0x39428c86c30a3e 0x28b4282855c8b2f 0x171c3fa8ae51546 0x24e425b85058916)) (q (w 0x1b9c49a861d0c42 0x24d42828bb690bb 0x24dc215851f0dce 0x8c43db85971256) (w 0xa3c3954b71925e 0x2dc42bc8c7317d7 0x1c344188347191e 0x24ac375892110ba)))) (q (q (q (w 0x147c3db86c30b2e 0x10ac497851901ca 0x1c3a2cbc231126e 0x15fc28c80e51822) (w 0x20945728ccc8f6f 0x10ac24586490d12 0x4645854b718afe 0x308435483230642)) (q (w 0x1ba449087b70e0a 0x1894311893501d2 0x11bc5b889390c3a 0x24dc215851901ca) (w 0x136c2ae47b78c26 0x171c42487d31546 0x1f045b087170bf2 0x10ac245864916e2))) (q (q (w 0x24e23e9c4fd0afe 0x1c2c35b87d31982 0x1a6449b893f0f6e 0x2ffa5b8c51901ca) (w 0x1a4c34b87cd0bf6 0x94414382830fd6 0xb8c2598c090aba 0x2c7c1bd8923174a)) (q (w 0xd1c1a28c8f124a 0x17d437480e91242 0xcac3e9893916e2 0x1c2c38986b70d8e) (w 0x10ac28c80e50d32 0x24fc3db857f126e 0x14142808c9c8d27 0x187449c848b0c92)))))) (q (q (q (q (q (w 0x24d42bf842b0c26 0xb8c52545058dce 0xdec55189230ac2 0x172458f87f506e6) (w 0xd1444289250a4e 0x1c4c35b832b0692 0x15fc28c80e50e16 0x24ac37589210a0a)) (q (w 0x10ac28c893f0d26 0x10ac6974505926e 0x1fbc1b986a68d27 0x19842ae89250e52) (w 0x24841ef84b3068a 0x3a43748ce50d5a 0x24e430e8623126a 0x24dc21589330d26))) (q (q (w 0x1b0c387832b0e16 0x1a9e28c80e50a0a 0x24ac3758c1910b9 0x1c3c5c884b70d4e) (w 0x165c28286c30e16 0x24bc28c80e50856 0x3a2282c231126e 0x18f435689390c3a)) (q (w 0x147c49b86130e06 0x1afc1e7861a8b2f 0x3a441a880f0bea 0x9ec356877f0eb2) (w 0x1c7411c86b705f6 0x2c5455f868d0e2e 0x18f42e387fb0fee 0xf3e34c848b0c92)))) (q (q (q (w 0x1ab4353c67101d1 0x1f4e07981b08f6f 0x22a428e816f190d 0xd6c23a838307c2) (w 0x20043fa874515ca 0x50c07284c90b8e 0x119c22f856c90bb 0xb1c3328c8e88bf)) (q (w 0x120c246869710be 0xd7c31887168ccb 0x20043fb8745157e 0x248c33285c710ba) (w 0x1ad449082cf05c6 0x19c449a80e90dd2 0x24e43db86b70d8e 0x23a44988597079e))) (q (q (w 0x50c28f89370dde 0x1464641845f173e 0xd7e07284c91266 0x24fc2cbc5a31891) (w 0x1324641845f06be 0xd7e07285191266 0x184c30e863d1271 0x154c200861a90bb)) (q (w 0x1c343ac8349101e 0x8e413d86b705f6 0x2afc34687170e3a 0x13b43fd87f7162a) (w 0x192431e83cf0b8e 0x2edc28f86ef0916 0x248407288e91262 0x24d449f885d0dd6))))) (q (q (q (q (w 0x24b41af892b0dce 0x8c449b851f0a0a 0x305a13dc519125e 0x24e4624848b0c8e) (w 0x184c20e861d0b3e 0x197a1e7c51f1266 0x2b41bc81ef0376 0xa4420f88a91506)) (q (w 0x167c2d38a310cc6 0xa9c1b9872b0e52 0x20043d883bb076e 0x24946478a850b92) (w 0xcac1a48345068e 0x1b0c1e788310e1a 0x1b9c490893504f6 0x24cc1af892b0dd6))) (q (q (w 0x24b4118892f0a32 0x6ee28f80e50a0a 0x24e4076848b1785 0x3a4300861d0a3a) (w 0x9ee28f87030d5a 0x14345e180ed0a39 0xd7e2b881430a3e 0x24e43db86c70cc9)) (q (w 0x232413d835f0916 0x15c422f814302ce 0x9ee49984c91906 0x1ab42ec86951779) (w 0x1ed410f435f8e06 0x192464e8bbd07c6 0x1e640838c88879f 0x10942b9816f0a1b)))) (q (q (q (w 0x13b42678553079e 0x1a24412885506be 0x24c43098709083a 0x163c2c68699124e) (w 0x1b9c49a86eb1242 0x1644454827b1256 0x141449681bb0af2 0x24bc245851901ca)) (q (w 0xd7e11889370c92 0x2494491837b1531 0x1ac4195834505c6 0x199628c80e50e1a) (w 0x5bc0b5850d0aa5 0x1b145d8857107a6 0x147c23786650e0e 0x1b9c49a86eb1242))) (q (q (w 0x1644454827b1256 0x141449681bb0af2 0x122c28c80e50462 0x95a286c35f125e) (w 0x2ef431b837b085e 0x87c3d88855076e 0x1e4440488010fea 0x9c43df87bd0b9a)) (q (w 0x154c4928c8f0802 0xcfc1a48345068e 0x1a6449389310656 0x1b9c2c7858d0a3e) (w 0x9ec49586eb1242 0x6ec2bc85911152 0x14640728505125a 0x24dc324892f0916))))))) (q (q (q (w 0x2ce408e442f8462 0xf7c5bd85511246 0x5bc2b9843900c2 0xc8c190822f0f32) (w 0x133c217870d0d52 0x2484499850d09da 0x24ac37389350dd6 0x15e42c888a904f6)) (q (w 0x394282892d0376 0x1924497848b0a32 0xd7e1af8231126e 0x2eda217ca971031) (w 0x24ac373893506be 0x24fc2c888a904f6 0x8c4497851901ca 0x6ec2bc8505125a))) (w 0x4f7 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(14,109962371203209),(24,3122240455364105195389349438561857214248787978),(25,1859759),(72,113810124980367),(98,127242468005662085500534803),(99,534854176828931903333271257224),(113,2028448950009426134912252296470546),(114,16241770575),(116,15705358563),(160,1139516821147566234),(194,981886983952629915),(195,12885540928),(221,1008925625220300879),(250,1324087979945549830),(252,282280554095039643588122443794),(254,91819019944070),(255,94018043199622),(256,98416089710726),(257,124804368777350),(261,14905419600110310195234),(262,92918531571846),(263,95117554827398),(264,99515601338502),(271,194621209362531),(272,13429788193594314162220),(280,129207650074703),(281,4969792062786630326209776905994411),(282,1035927981128999046),(298,977398780709626007),(299,1342104577746755594),(300,1342130966025822218),(310,1053937981860438154),(311,1053944578930204810),(316,7383693401798483610300883088785451),(317,1135030265963724879),(357,1080969475564880016),(358,133605763907758),(363,11289920813158069854226),(372,837769598330101906),(373,1089971177462849682),(374,1089973376486105234),(383,128150416794022560659816468),(386,8265123215508995563547),(412,614054529363309102598229131288),(450,4828265159728680595425837641039419209582592025),(478,1715907196183052336),(487,2219147089693055548434186878711952887414644100231863025730),(488,14794739153262386675778),(500,16617114724944771795730637837180223498),(502,12027736550504451858438),(509,977398780709625990),(514,2332724719933924086383570313297926),(516,37782510945687009954848816),(534,15772336302),(535,2974049),(536,1094492920239800467),(537,12175328513094859710474),(541,1058466873409683663),(546,70730278001249820706291850),(559,130306826453197),(568,1040449725516931207),(588,9187573055923462873301),(591,1085491220020134095),(593,1085491220020134062),(595,8929206035155875668169),(603,76473560885451966210875483),(607,12470512451469814947858),(633,1139531665762648237),(642,123156979998799),(652,16644423759),(661,2515266406971510306941989988876316),(674,1026940026482163865),(676,123708749971630),(677,1121521666105114777),(693,1292601820317450300),(713,2028478672963555933725056765018140),(714,1139539913106481325),(715,9335174031210750632141),(719,1139536064883155144),(733,1135030266232520860),(734,1585329197751664657),(746,1094475876803010707),(749,16242262243),(751,1117027414004367540),(752,16242229475),(753,136355885244595),(767,100615380738099),(769,1049465721267609750),(775,16242270435),(781,13282196222757367775272),(788,1080992019110232232),(789,1117024664621220008),(791,31905001394669902723817097123879632913),(798,309519165923820841466545766479),(806,76473745663678469782593736),(809,2515288693821595292415957181939756),(810,118211795427475),(811,13761721467540317995042),(812,190771777732688),(815,846772398867038266),(820,1135039063399416012),(821,1135039063399415980),(822,1080994218401956012),(835,623996742240588306150480822446),(841,534855080903534664225538138191),(845,1049457474863251657),(846,73450914560760840715911342),(850,911200342659658516002432229456),(851,16175153379),(862,14020088512500382261301),(863,13724918087124272185396),(864,13724936101522781667380),(872,1135043461982863540),(873,1135041812513849524),(874,1135043461982617785),(875,1135043461982617780),(886,15053083658781287170102),(895,124523824041332732282282032),(912,69822255308820559976087690),(920,14351864145614343323654),(921,1860046026913169450),(922,14499438098204019736582),(923,14647012050793696149510),(924,14315123789751604543522),(925,14942159955973048975366),(926,15089733908562725388294),(927,15089887040847405711394),(928,3023169),(929,3514655),(930,3547451),(931,13892960371),(932,3318025),(934,3318029),(935,3350797),(936,3186959),(937,3481873),(938,3514641),(939,3547409),(940,14499591230488700059682),(941,1121529912375042229),(942,3186967),(946,3449113),(947,3547417),(949,3416349),(950,3514653),(951,3547421),(952,3023135),(956,9187573042176412975271),(957,3547423),(958,827009236169938983353821290570),(959,14794739135668052885538),(960,14499591248083033849922),(961,14905509706191610757174),(962,37783211921963461326110746),(963,16617053857906804222971012032785301525),(965,2951834876848101343246),(969,3186995),(970,3350835),(971,3187015),(972,95667310641286),(973,3383611),(974,3416379),(976,3121467),(977,3350845),(978,80273610948675),(981,96722146026786174462861368),(984,3547457),(985,3219811),(988,3285347),(989,3285357),(990,14942313105852063088706),(991,15052993570294320398402),(992,2535588436701675432943429903573062),(996,34156139261164601313984526),(998,3481935),(999,3514703),(1001,1288059732078313497),(1002,2312442308819152052944432278290450),(1004,711649014735487006),(1006,2892119),(1007,3449175),(1011,2842945),(1012,2842911),(1014,3514715),(1016,842273746773524627),(1017,1035908187906162790),(1022,3579082731499056414794),(1023,1089951383434608754),(1025,1080944184179867760),(1026,702641815480746012),(1027,1116972981198831736),(1029,2219312481621981479795329780832748983434424481427839533090),(1030,3383655),(1032,1121523315238314134),(1033,3121521),(1034,3416427),(1035,134702725243050),(1038,8855419025868775497821),(1039,1053922586415644778),(1040,13466573562360965169186),(1041,136355885326525),(1044,599233709292125307270466224332),(1045,9187573047126564462797),(1048,1139547610493149365),(1053,2842959),(1054,133605831188693),(1055,11585118278274758623261),(1056,3449209),(1057,837771247530205330),(1058,133605831123122),(1059,8412526043962317013138),(1061,29319845736436971480768543),(1062,1441187618846343197),(1066,3383659),(1070,41376947742224048418506654753275707471),(1089,684627416971264024),(1107,2951834876848101343249),(1123,2914918868503522131982),(1141,101167352135815),(1143,819735405792378934),(1144,837749804301860922),(1146,864771402066083904),(1147,8929264583050610270409),(1149,927821796849270862),(1151,963869287847886934),(1153,981864992377716826),(1155,1008886590141939808),(1157,1094477525802139751),(1159,109411771653769707727052827),(1161,1053937981860438171),(1163,1035943925054292115),(1165,4169450593402942357552),(1167,1135006073687965820),(1299,1094495120471548102),(1300,4169319985712931749905),(1301,864786795631353905),(1302,12322934001327489499206),(1303,827018908498896205596313862214),(1304,125359158403281),(1305,16644882646),(1306,3383583),(1307,2629919),(1308,176473696845846),(1309,9150621011629736509529),(1310,190769629986872),(1311,157784281153584),(1312,9150666047626010296409),(1313,1288079525166702614),(1314,86447346669393529881427990),(1315,184172560187440),(1316,157784281120816),(1318,8264979067335235330075),(1319,9150593986187708997784),(1320,8486484160886587252763),(1321,194065882890262),(1322,8855473062466563088465),(1323,1139547611231617208),(1324,2028448957264014187371642338213922),(1325,69519986937908557633470598),(1326,16644423795),(1327,1026940026280878283),(1328,1117027414004408500),(1329,8966108532151884112046),(1330,8855139778499468304443),(1331,101167352135703),(1332,8412683683694915035271),(1333,15436791929),(1334,1288079525166702606),(1335,1585335794821365789),(1336,39881627086777164891029225775240962187),(1337,15436529785),(1338,16644882614),(1339,1094477525801844870),(1340,827009236169709322316370542671),(1341,968374535870169230),(1342,837771247731761298),(1343,118211527385238),(1344,1288059732078305294),(1345,1080959577744744497),(1346,139104596893867),(1347,1445688469694529562),(1348,1139547611231568050),(1349,2398346971950243561486),(1350,851266649557827642),(1351,3121505),(1352,963850593868234838),(1353,9297875165764312416380),(1354,175934276116540),(1355,3514721),(1357,176478126571600),(1358,157786428899408),(1359,1445724207111176252),(1360,542271843057589384330219454556),(1361,3383643),(1362,2892123),(1363,2842939),(1364,2580767),(1365,3121499),(1366,1134987379708313724),(1367,1139536065151606984),(1368,1139536612692541596),(1369,1026944424327389391),(1370,986403780672577675),(1371,1414228693312036890),(1372,136353267761230),(1373,1040432131183337622),(1374,8154447284909110681770),(1375,3416445),(1376,14315123807345938333762),(1377,16980418748),(1378,136351656951838),(1379,133606032556210),(1380,16309330098),(1381,1139516821147631770),(1382,842270997189091467),(1383,3579082729848245289008),(1384,986391133402873998),(1385,986407080079573139),(1386,824241204979908742),(1387,842260551895662682),(1388,788217356300238987),(1389,842269348257251467),(1390,932341340804694166),(1391,136352328237120),(1392,136354475720800),(1393,1139547611231699122),(1394,3383631),(1395,2892111),(1396,3579064711052628901902),(1397,3416411),(1398,9335174030110500782264),(1399,1139547611231748312),(1400,2744607),(1401,2951834874649078087697),(1402,2951834874649078054926),(1403,4422065477593258662771390460035211),(1404,990912328639307915),(1405,1134992872366907451),(1406,8486340029205837258813),(1407,8929061886975671803965),(1408,1135002774078496829),(1409,2398328957551734079502),(1410,16309330130),(1411,972895731307430035),(1412,616567892193558650589977845906),(1413,1035923583082487942),(1414,16242098279),(1415,8486340030308973068315),(1416,869297544702107818),(1417,16711983288),(1418,3481969),(1419,1117010367009792089),(1420,9298167939323382202461),(1421,8634062630277010899082),(1422,579422134822602597914417160330),(1423,4612208486566060326968),(1424,102816753819802),(1425,2398346977999235465242),(1426,2028448957264014187361744988487686),(1427,2028404384168011861222355525255174),(1428,1711502556964683836),(1429,1053944579265749130),(1430,1116976274834137143),(1431,990912328639144095),(1432,1053937981860438159),(1433,1103514963975757970),(1434,1139545411738575036),(1435,118761685434451),(1437,14020088508102268911676),(1438,1035947225132884102),(1439,8486470663288824971398),(1440,1013428127551529110),(1441,1094495120404332698),(1442,13577366650333239574576),(1443,8412728729038447345864),(1444,7084252354570109820987),(1445,118211594215559),(1446,1026942225639637192),(1447,936862535503896711),(1448,986375739636080782),(1449,1026944424662982860),(1450,968389382498336903),(1451,1121521666642092236),(1452,9150449853405299318936),(1453,76171514204269013838266580),(1454,7084401006900636123292),(1455,1026944424931451080),(1456,874060931337305936670510252112),(1457,136903694680169),(1458,136903694032953),(1459,7084382990303103352984),(1460,75264635363109006095352008),(1461,1715930838837313578),(1462,8966176069101918019757),(1463,8486326530506415587462),(1465,1085492869623087313),(1466,9298280542513307254996),(1467,1094477526070509718),(1468,14362992726),(1469,1094477526070542490),(1470,869297544030929050),(1471,1950091627960090650),(1472,1121530462131003561),(1473,3023201),(1474,1094495120471548054),(1475,74051318646380602839498832),(1476,1094498968963555482),(1477,1139544861244612796),(1478,1121530462063894697),(1479,309519165923766794971811274812),(1480,136905573990569),(1481,118211594494102),(1482,9002853376764601409627),(1483,8154384215269987958920),(1484,1121530462130938039),(1485,3579082729845963309078),(1486,601705055714328446700345352214),(1487,120410617782426),(1488,6973675491067398676618),(1489,1288077324264357913),(1490,1094498968359362743),(1491,3394610777814538117142),(1492,8966176068551893532811),(1493,1292566082363932698),(1494,1121520016703504534),(1495,1139544860908822701),(1496,8634067138824709456076),(1497,1441220604597829661),(1498,15503573070),(1499,15503573104),(1500,3394610782210705539094),(1501,34155733486843123370377230),(1502,13356005721448725102666),(1503,109413823348873),(1504,104576031414278396255133725),(1505,3579064711049407315990),(1506,3579064711049407315982),(1507,3579064710499651502097),(1508,1288061931101593622),(1509,1040449725517127830),(1510,12765709902292852490266),(1511,190771777732696),(1512,3579082731499056414746),(1513,11806780993969744388152),(1514,1099011914909311159),(1515,13577312604388663763017),(1516,1094498968963268755),(1517,1589814654229102662),(1518,3579064711052628934726),(1519,1026942225773822109),(1520,9335151511563212128460),(1521,13577312604388730871887),(1522,12215238759),(1523,15436464249),(1524,16644882606),(1525,1139544862049927341),(1526,1035925232752582790),(1527,14362722407),(1528,16644423783),(1529,1094477526137757862),(1530,228704928890968),(1531,12215238777),(1532,827042477460455760500823244872),(1533,29319845722916825340444701),(1534,1139540462862344379),(1536,1135041812513849533),(1537,37782510945687009954824221),(1538,76473745650166570851934412),(1539,118761685926023),(1540,6567824610042640343101),(1541,15436464215),(1543,1121530462130856089),(1545,626471413208890032881827225804),(1546,1661881594988396624),(1549,4612172457219889520669),(1550,14020088509751939129436),(1551,34156139369260888311283782),(1552,8486475169637500305608),(1553,1585329197751697487),(1554,130307229155533),(1556,8486430125394151014583),(1557,1121523865061089449),(1558,193528609906780),(1559,616567892894588977933727752392),(1560,1121520017039089872),(1561,9187491979583754190951),(1562,8486331036855090659496),(1563,869295345343209638),(1564,9187311815255815209132),(1565,950360688727310483),(1566,1121529913046130869),(1567,9187311810302442152023),(1568,37783212016548400826384464),(1569,37783396483989137116569680),(1570,828762948696940713),(1571,1121530463808970968),(1572,1139547611231781084),(1573,235851754471512),(1574,37783101295536166142435376),(1576,1058469622188753101),(1577,8855486620552901755047),(1578,616566683599825468032359530663),(1580,557125611818201987596419719197),(1581,1121529911972389045),(1582,594281647272504288685952786582),(1583,12765561280205473407007),(1584,8966104026352293486731),(1586,76171477315282266889027794),(1587,1441218405574606873),(1588,75264118786712700272099528),(1589,184174707966032),(1590,3579082725451138416654),(1591,3579082724901046706193),(1592,104576695564619044209549341),(1594,9335151509363786260680),(1595,1040450275608510671),(1597,1914091971287842864),(1598,557125610563769336392384651343),(1599,981902380739747991),(1600,1288072926217846801),(1601,1121521666105204940),(1602,981902380739748019),(1603,968374536876777610),(1605,8043618171440365387911),(1606,2312442300053332916468614301057042),(1607,98967724851368),(1608,134156727500883),(1609,134156726722611),(1610,309520072064724675183499501597),(1611,1914073277308387342),(1612,16242098350),(1613,2398346976348290105366),(1614,34156139369251542462447686),(1615,1139544860908806301),(1616,827010747474814531909936873551),(1617,8301899619965801996337),(1618,118761685827607),(1619,1121523315305275561),(1620,101167351095319),(1621,15101239470),(1622,13318999609771288756258),(1623,1121520016703463627),(1624,1878069771875745852),(1625,13577366650333239771216),(1627,4169432579004432842800),(1628,12765709898993713274909),(1629,968389378673074311),(1630,1135043461982617789),(1631,1040450275608019079),(1633,8929066404872709161106),(1634,1117016417210278062),(1635,12765628834750780817487),(1636,12766097217358431739983),(1639,1932097572630626384),(1641,972895731106177177),(1642,1139536064882999453),(1644,8929206035155875692742),(1645,1558361475721682970),(1646,623995835435588178280642674888),(1647,972895730301067417),(1648,1040450275608436886),(1650,1139544311555875029),(1651,1139544311555596466),(1652,1139544311555612853),(1653,235851754438736),(1654,202866405605456),(1655,4169450606599229603920),(1656,1040450275608510665),(1657,209463475404888),(1658,4612208489316651565116),(1659,3579082729848245289016),(1660,9335115471767922434203),(1661,3579082725447916797974),(1662,846779545692643467),(1663,1058449279075721355),(1665,777500098112323837167787278395),(1666,136904768422005),(1667,1292577078822649870),(1668,262473513392650549699564290058),(1669,1040450275608092807),(1670,623997044361353740367232049351),(1671,972895730502123655),(1672,1121502422705299632),(1673,4612172460518827057181),(1674,8929061901822569136274),(1675,1040427177944424527),(1676,193528609906768),(1677,1040450275608289415),(1678,12987070831177098764368),(1679,623997044472097264001439473880),(1681,5801442612927300169785577878724622),(1682,1441220604597854264),(1683,990912328638898323),(1684,1441220604597854256),(1685,616559426170573551440616980560),(1686,616559426170573550890861166671)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2456446,get4 s2456446 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2456446 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd7e264845f1905 0x24e42458ced0d49 0x1c32286c51f0c3a 0x24d428688311872) (w 0x24ac37586e71242 0x3124395828f06be 0x6ec2bc827b0d86 0x24b449785191266)) (q (w 0x2e1a0ddc0e50a0a 0x180449c86ad0c92 0x10546108d170c3a 0x24fc49b846f0c26) (w 0x34aa13dc5150af2 0x19242458a630af2 0x118c1ef450d927e 0x1ad418d89208aa3))) (q (q (w 0x24d407486378dd2 0x143449c87130ce2 0x298c264851704f6 0x303c442427b926e) (w 0x217462085270d6e 0x24e4324848b0c26 0x15e42b6450d8c3a 0x14342c783cf084a)) (q (w 0x39434c89271262 0x2a5c68e882510aa 0x184c3248689105a 0x146430e89390916) (w 0x149c2e643cf926a 0x1a561a488850ccb 0xc8a352c16f0e41 0x1a940d480e70266)))) (q (q (q (w 0x1adc354871906e6 0x164445480730e1e 0x1d6c2868c8f0af2 0x133c4138abf0c42) (w 0x24cc30f84c707be 0x1a244168a970d2a 0x24e424586130c92 0x39428c83cf0c3a)) (q (w 0xb8c1b64073926a 0xdcc1bd89230267 0x20043d883b70f56 0xcac1a28695124a) (w 0x122c38980e50a32 0x1b9c375892100e6 0x1464072827b1256 0x24d45db8937127e))) (q (q (w 0x39413d892b0dce 0x1a6c2cf40738a32 0x9ee4998a630992 0x323c2cf8beb1891) (w 0x248449a875b0c3e 0x9ec49586eb0dce 0x1cc361870b1722 0x8c4282892d0376)) (q (w 0x24bc28c80e51266 0x6ee2458cb280e7 0x8c6641835f0b2d 0x3124394839d0b71) (w 0x198c394427b8d86 0x2324317885e86bf 0x3b408b892503be 0x30c428d83450b7e))))) (q (q (q (q (w 0x1b9c374892b1242 0x328a1e7c32b1956 0x141661885bf03c2 0x14363568c850d5d) (w 0x10541e98559079d 0x1c3c30f89350836 0x39403982cd0a9a 0x289c5f745978a32)) (q (w 0x10542cb862f925a 0xb342a6861f126a 0x165e28c80e500e6 0x1a5661881df0b7d) (w 0x69416582330525 0x16fc35481e1034e 0xf4c61885150d2a 0x323c20a861f0d0a))) (q (q (w 0x156431385970d8e 0x32ac166854d0836 0x2fbc07280730a32 0x31043238649126e) (w 0x187c49a8613127e 0x14640728073059a 0x2fba0d2c5970d6e 0x694247885f0d2a)) (q (w 0x106c1e98cab0ab2 0x1cc166861f126a 0x1534317851901ca 0xb3430f8935082a) (w 0x69628c80e500e6 0x30d2119c38f0789 0x1ec54542cb85c6 0x232442f8a2b1812)))) (q (q (q (w 0x321c08b84a904c6 0x146c1e786a901da 0x24fc2a683d30a2a 0xd1c6478345124a) (w 0x19dc49a86e91242 0x11e2131c6c7059a 0x23243d8807b0fa2 0x16fc42f81c90776)) (q (w 0x104461885050d2a 0xd14492826307c2 0x19dc49a86e91242 0x39416683d31956) (w 0x10b4195851900e6 0xb342a687130e16 0x98e28c80e500e6 0x2b9455188551015))) (q (q (w 0x310438b85f91092 0x24dc324842b0f82 0x1a64474892704c6 0x69438586b7127e) (w 0x1cc07282cd0a9a 0x2c7a1e7c92d0a32 0xd14282c9251602 0x167449a86e91242)) (q (w 0x1adc49f8a630cee 0x1534389832b0e16 0x1ad22cbc42d059a 0xfc42bb80e91542) (w 0x298c5138ca1180e 0xe1c58f462f8992 0x323c49282710eb2 0x24844078ca7068a)))))) (q (q (q (q (q (w 0x1b9c37589350c36 0x1a3411c862f1256 0x21244278ae5162a 0x24dc3248c410e2e) (w 0x1bbc47489310b2e 0x1b1c35b893f0802 0x694389832b0e16 0x146407282cd0a9a)) (q (w 0x14121e7c073079e 0x123c42f81df03d2 0x1c2c35b893f079e 0x15340d287130656) (w 0x14640728073059a 0xf3e0f08bd2834b 0xdec491890b06d9 0x7840d38925163e))) (q (q (w 0x141603980e5033a 0x145a2cbc31b17c9 0xb342a684c90c6e 0x2fbc28c807301ca) (w 0x3a425185050b7e 0xcac3378671126a 0x188c38587130d6e 0xf4c65581a51272)) (q (w 0x1cc07282cd0a9a 0x24d20d2c93f0a32 0xb3430f841b1866 0x141628c807301ca) (w 0xf3e2eb84a9079d 0x24b42828c7d04c5 0x1cc0d28579127e 0x1eb45158c7a84c7)))) (q (q (q (w 0x175c1e784a903c2 0x98c49b8649079f 0x31f428287130656 0x22a42bc85190a9a) (w 0x39403982cd0b16 0x98e0d2893f125a 0x128e166854d0945 0x24e41318a630859)) (q (w 0x15340d285790946 0x146403980e5059a 0xd241a281ea885b 0x22a43758c591242) (w 0x10b449b8649079e 0x106c25487130656 0x298c2eb892b0906 0x15e4251893904c6))) (q (q (w 0xb342a6893f034a 0x69628c807301ca 0x52c2af83850fdd 0xd1408b89251192) (w 0xcac47489271262 0x16c445486231272 0x22142eb859b125a 0x106c20a851b026a)) (q (w 0x694361870f0e16 0x39403982cd0a9a 0x1a742598be50a32 0x1b0c385861f126a) (w 0x146407282cd0a9a 0x24d45f781a500e6 0x1534361870b0c3e 0x1cc28c80e5059a))))) (q (q (q (q (w 0x188c2378683034a 0x694361870b0c3e 0x39403982cd0a9a 0x106c2eb85790a32) (w 0x15340d286c30e16 0x14640728073059a 0x23240e288a880e7 0x24a2072c15b02a2)) (q (w 0x18a20d2c0730cf2 0x19f449a4263848e 0x1cc3a38928870b 0x1b345b443cf9276) (w 0x2143cc442d87aa 0x197439440858112 0x141660283de8947 0xdb228cc41b0e15))) (q (q (w 0x2e0c346462f819a 0x1a565ef85728c6f 0x1a6e1ea83ef19b1 0x16e234ec0731769) (w 0xab439f46a587aa 0x1d1e1dd87218552 0x7023acc2ef03f1 0x56c46481170122)) (q (w 0x248c5e881430123 0x132426682e3125a 0x1ab435789210966 0x19f449a80e90dd2) (w 0x1fdc55f87170d6e 0xe123c8c9370c92 0x24a43c8892b0dce 0x1afa1c2c93f00e6)))) (q (q (q (w 0x17223c8c7bd106e 0xf3c49781a5070a 0x24449143859272 0x1ba40a1892105c6) (w 0x1324266892d0abe 0x3a435686af0966 0x1fd4551867d126a 0x69436180731252)) (q (w 0x17241e7893d070a 0x1a746054091925e 0x1eae22e8b4c870b 0x2441c2c3851255) (w 0x10f45ce88c88123 0x1cc4948c87022e 0x1a745f347b581da 0x1dec52140918122))) (q (q (w 0x195c35f47b790a6 0xbec27287908caf 0x1c7438b849105f7 0x24dc3248b6117ae) (w 0x147c49389310cf2 0x2afc3fd8b15127a 0x1a6403989290fee 0x1a7449a893f1272)) (q (w 0x1f0649783cf0122 0x145a404c17f1751 0x1ab2405c4cd0222 0x217626188378d8a) (w 0x248c46487b70e2d 0x2e9407681170d6e 0x1c5a3dbc5170d5a 0x2dda17dc71d05f6))))))) (q (q (q (q (q (q (w 0x144c474c2e314b6 0x394240892307ee 0x12cc2ae855f084a 0x21640580850f6e) (w 0x11fc35a8aa11685 0x24b451384c907ee 0xbec4248aa3010a 0x102c24b849110be)) (q (w 0x3a432485cb0906 0x24844958679126e 0x249c49886e90dce 0x24d428f89390d32) (w 0x24a449f869d0f82 0x2441e7892f00e6 0x248418d851a810b 0x3a437484150d5e))) (q (q (w 0x24ac34e893516d2 0x1c3c4978933187e 0xf3c04286c30e16 0x69449e80910a3e) (w 0x24841fa8cde810b 0x24a436d86df126a 0x14cc442851f00e6 0x24bc04886ef162e)) (q (w 0x133428b4085810a 0x3963da8bf68123 0xdc20d2c30305d1 0x19cc042447f85ce) (w 0x1aba042c0731252 0x4645fb469d859e 0x320c3cc893d16aa 0x2be42b8843502d6)))) (q (q (q (w 0x24cc53184c90ada 0x24a42c888a90af2 0x15fc49683cf00e6 0x1ed64978085127e) (w 0xe12267c4cf1a4d 0x13b426b47b58f6a 0x1f063618be88f6f 0xd1c2878c5d0e19)) (q (w 0x19b41e98bf11722 0xea41d584cd05d2 0x12dc5ca86ad0d5e 0x15e449987270e56) (w 0x160445487b5079e 0x24d4074892f010a 0xf3c3e087b4896f 0x242e1ec866c8f83))) (q (q (w 0x1cac25b83ab0a1a 0x19cc07487c10e4e 0x1cc49486790cfa 0x22a43da83cf0af2) (w 0x24bc042892d0b02 0xfbc072851c896f 0x19f40748ce50aae 0x10ec49e84350a8a)) (q (w 0x132428f82310ada 0x15e4497893314c6 0x12dc3da83cf010a 0x1a3a042c0731252) (w 0x125c2de80e59706 0x21604283848877 0xe161f784cd0a29 0x297225bca7706d9))))) (q (q (q (q (w 0x214371892b0a7e 0xb342a68cc48f6b 0x2143da893b0f83 0x24aa491c5d71153) (w 0x1a6e34c86e30d36 0x3022498caa706b9 0x1645458b090d52 0x2494499807914e2)) (q (w 0x1845d3865e9497 0x321c5258481084a 0x2d0428a875b01da 0x24ac49083ef070a) (w 0xf4c49686e70dd2 0xb342a685d70af2 0x23244998cab1566 0x7240ce81a71456))) (q (q (w 0x175c2df81df03c2 0xb341e9854d0cd2 0x2146558ab3079e 0x24e433e89351266) (w 0x1cc49486790ce6 0x19f449a8bf1127e 0x14522a6c0731252 0x2fbc32fc4c907de)) (q (w 0x15341e782cd1152 0x24a4042867d126a 0x1ed449d43cf80e6 0x175c34d8aae8a9b) (w 0x32ac559893b0a9a 0xf3c49980731252 0x2143e0854d810a 0x1abc2cb8b408cd3)))) (q (q (q (w 0x32ac361870f0a1a 0x2142a682cd079e 0x19f407489350cd2 0x2fc403989290cf2) (w 0x1cc494867d126a 0x15342cd89228a9b 0x2146558ab3079e 0x1ce49980731252)) (q (w 0x2062042c6cf0e1d 0x126c5ab43cf8f9e 0x153614587288937 0x1b4a028c05100e9) (w 0x19a6386859789ee 0x18de24b86370b79 0x7f234dc1510abd 0x22aa3dac027019e))) (q (q (w 0x15fc2c0895d073a 0x10262bf84088f83 0x38a454c26506dd 0x4a427382f7016e) (w 0x6542af823704fa 0x2a8c1db83b9032e 0x20043fa87b10ede 0x139c3c340e386f2)) (q (w 0x65411b827d08aa 0x150428d4129832e 0xbde2c88c0284fb 0xdc2273c33712b5) (w 0x2b9423c478784ce 0x24a602e81fe9247 0x28ae2bf8a9b1a51 0x34a2525c3830e39)))))) (q (q (q (q (q (w 0x9ac1b84a5b953e 0x1d063a08b4494bb 0x298e299833719ed 0x29c60a981570e79) (w 0xe1c1db82f90e35 0x16bc2d583de870f 0x2a662c08bfa8b57 0x2a7e1ba8331076d)) (q (w 0x2a861b7830306e1 0x2544008800f11dd 0x2c060b8836e954f 0x2a9a584c58117a1) (w 0x13b43564aa78016 0x13b42694b1789ee 0x2dc606181f89673 0x31fa5a3c4f5168d))) (q (q (w 0x2a942ae4b8789da 0x5dc0b988ee972b 0x2ed65738476973b 0xdb2553c951154d) (w 0x90c11a4bb785ce 0x23bc53b8bd897a7 0xb7c36386ae97cb 0x1bf637e871697cf)) (q (w 0x2fa61b780d106d5 0x10a5f5c14b0365 0x1202021c13f0492 0x1c2a044c3f70112) (w 0x33745b4413f9a3e 0x1ed428d424996b6 0x43c5a844818a2a 0x2d6e54383b896a3)))) (q (q (q (w 0xa245f7c3030765 0x2fde18f837097e3 0x15425fdc0cd0401 0x15462bb857309de) (w 0x1ad4356830705d1 0x300e2658b3e97ff 0x1ad2602c4c90d69 0x302626486ad060e)) (q (w 0x132460482e90d69 0x30361328cc29817 0x303e15887411a51 0xee2608c22d064d) (w 0xe341754c1786f2 0x220a175c36f06e2 0xf7a60cc891021e 0x30545a24c2787e2))) (q (q (w 0x1ca423385b8982b 0x1abc1b18c338e56 0x30fe5898a029873 0x27d2627c51f0e15) (w 0x17945934c578cfa 0x105428d45e5879a 0xefc1a84b27883a 0x31663878b910612)) (q (w 0x2cf262ec7231801 0x2cf628e8517004a 0x318e089810d1521 0x2ad426a84ef0ae5) (w 0x31e6145866c98e7 0xc9c190811317f5 0x31f627784d498f7 0x65263fc6490e31))))) (q (q (q (q (w 0x2f5206dc14d01b6 0xd841744c858d86 0x1ca422e83030c8a 0x1912643c65b0e4e) (w 0x1c9c394856506c2 0x1c963928abc8acb 0x1c9439583630ae5 0x29f42b2863f0c82)) (q (w 0x320c20e850d0e1a 0x1ab406a8c8707be 0x18fe58b86c30d5e 0x143413d854106a1) (w 0xba439485650726 0x87410b85f1187e 0x321c3778b170c7e 0x1b0c35786ad01aa))) (q (q (w 0x19741cd87288acb 0x29f418085ef108e 0x15943878b910e16 0x1b0c35786ad01aa) (w 0x251c37489b08acb 0x1c96247868e8c7f 0x282a55ec48b19dd 0x250a643c9570dd2)) (q (w 0x1732644c9870dd2 0x323e2458bb5976a 0x22e2650c67b00e5 0x122c2e64ca38712) (w 0x32d62c885c89957 0x234c46c83e7183d 0x307e46a88e111ba 0x1e3a660c48b08ed)))) (q (q (q (w 0x1ffa12bc2570e76 0x1e3e4ff800f0016 0x330e15c82b30015 0x331615c82b30f1d) (w 0x332e15c82b3108d 0xdc2666c28504dd 0x19fc11a4cd182f6 0x9940ff4235854a)) (q (w 0xdba66ec36f19af 0x13bc26b4ce382ee 0x3c3ec4ced8ace 0x236c00888db0016) (w 0x162c1de8b3a91b7 0x4447a43bd8712 0x33be4c2800b001e 0x340611581070651))) (q (q (w 0x345e35788450da9 0x3476047809511e9 0x4f46694d1f924a 0x349e184836a9a43) (w 0x177a695c4ef09a5 0x19d43364b35966a 0x1cac394826d08ce 0x19d41364a85950a)) (q (w 0x13ec39682870cda 0xca2542ca8507b2 0x19dc2ed4d2f81a2 0xc046934d318c22) (w 0x91411f82a49a4f 0x1b4659a86d09a67 0x2cd624684971369 0x34d62bf85811189)))))))) (q (q (q (q (q (q (q (w 0x120269bc4711679 0x7fc194802b027a 0x40c02e817306ce 0x348426481889a73) (w 0x2468082ed0386 0x14fc1a94d21867a 0xcc3574d3b83e6 0x277c29988929a7b)) (q (w 0x3506593870a9a7f 0x146c01685430085 0x145c38386ac8087 0x351633f8b3e9a87) (w 0x11da6a3c42b08e9 0x133459f4d498856 0x22c04780129a97 0x2540e04013812a))) (q (q (w 0x2c745a84d4d822a 0x5ec6a681ff0996 0x1faa58ec26704ca 0x2d462ae83e1192e) (w 0x11d264bc11715a9 0x158c24787eb0f9a 0x354611583289a9f 0x353e4c5842b1a9d)) (q (w 0x7026a9c17b06dd 0x16444f04d558142 0x1a9a69acd35116e 0x1b0c39446a78cde) (w 0x349e14b8d269aaf 0x32426acc4670cd9 0xf542df4c918d6e 0x34d458c45bf87a6)))) (q (q (q (w 0x2edc06986b09633 0x356e32488de9a6b 0x35663948d590e55 0x46a6aec5330c6d) (w 0xa926afc517180e 0xaec1128d61810e 0x129425483de9ac7 0x2abc2cf85b8894b)) (q (w 0x359627d8cd508c6 0x1c34387841d18a5 0x13dc1ea8c549acf 0x12c262acd670da6) (w 0x135a257c4af07a6 0xe4c1e244b18d86 0x188e31186969ad3 0x35963948d650e59))) (q (q (w 0x1ca26b5c05f0301 0x175a6b6c6cf072e 0x1ba44654d6f96e6 0x35ce37388d49ae3) (w 0x15c26bac42b0ac1 0x241fe4d7782e2 0x18aa6bcc4d719b2 0x92e384824b083a)) (q (w 0x1cb2315c57f11ad 0x187c1ef47098af2 0x35f61a282329af7 0x1cbe66a83ab0e5d) (w 0x1c4a6bfc3450641 0x8ac0164d81868a 0xbb2016c0950226 0x360e18386a901aa))))) (q (q (q (q (w 0x361620d86750c51 0x361e1ea83d90959 0x19d40c38d4f1311 0x10ac50c4d4f8cf6) (w 0x362e18383209b13 0x1f626c6cd830645 0x10546104d8f8222 0x149c4f64d918a2a)) (q (w 0xe941e24d93913e 0x3341764d958566 0x29ba6cbc3270642 0x76442d88a5092e) (w 0x5cc56a4a6f83c6 0x366608b8a7b02ee 0x366e28a84150e25 0xdb41b7826517f5))) (q (q (w 0x15e42b88b189b3b 0x255c24589469b3f 0xb041628aa69b43 0x2d1e29e8b46954f) (w 0x368e1e983d90aa5 0x31725c3c50f170d 0x34c6764c5d89f6 0x314e2f78c5299db)) (q (w 0x211a631c11718c5 0x4646a848478022 0x129e20c84a69aa3 0x366a0fdc1fb0bc9) (w 0x2c1463245e58a86 0x1f561e587d498cb 0x1e42216c3dd0859 0x7dc12b47918bd6)))) (q (q (q (w 0x359e5898d6684af 0x34da397c21b0e5d 0x4f469d4d378042 0x34ee3408d44827b) (w 0x303269ac2e71a69 0xac41de4c0d801a 0x34860038d20877b 0x38a537c1cd14dd)) (q (w 0xa1c33640e382a2 0x211436b86ae9a8b 0x32ee0108cba9b37 0x6026d2c22b1a29) (w 0x2c7a0c0c0070012 0x33341524da78712 0x36a613f8a58999b 0x704645c0071915))) (q (q (w 0x218424b894c9b57 0xf126d6c1d103aa 0xf126d7c33b0742 0x2d5c5cc4db18676) (w 0x36d62158c1a9b67 0x2c2a6dbc4b3167d 0x146a6dcc2ed0012 0x841934dbb87fa)) (q (w 0x1fdc55f8b3a9b7b 0x37061168d669b7f 0x370e08682e50651 0x45c6cb8b170aa5) (w 0x37043148327042a 0x1c3420e867f0066 0x371e6e083269b8b 0x216a6e4c4b30d69)))))) (q (q (q (q (q (w 0x122c24788d903d2 0x13bc25685d69b97 0xc26e6c3d507b2 0x32b430d4031808a) (w 0x373e30586ae995b 0x31ee63d822b03f9 0x26aa6e8c3110e19 0x1fca6e9c86f091e)) (q (w 0xacc661800f0022 0x444034dd58572 0x375e501800b001e 0xa64697cd2f0381) (w 0x158a14dc10d0536 0x10ac31d4dd98856 0x377627885169bb7 0x341a6efc0cb0235))) (q (q (w 0x1c6a683c1af0856 0x378e65c8de19556 0xdb26f2c4210081 0xe3410c8b111226) (w 0x379e08583229227 0xd7a68bc2e31a2d 0x1cb21afc6630da2 0x16bc5a94de98b36)) (q (w 0xb2c11e8bf29bd7 0xa9418c836a8597 0x3c00882029bdb 0x211a6f7c5ed0016) (w 0x440fe4df185b2 0x8ca6fac00f1be7 0x13c43694df78566 0x21e424789b69bf3)))) (q (q (q (w 0x287c35c8a1a9bf7 0x230c2c589de8d73 0x2c4414a83c49bfb 0xae41e24295871a) (w 0x19fc0744b11869a 0xdbc02f81829bff 0x13ec1244e0197d2 0x381613982569c07)) (q (w 0x301a703c4c90d59 0x51439e4e098992 0x36fc6114145828e 0x1cf26dfc591028f) (w 0x5c42b94e0b81e2 0x383e21f8ab49c1b 0x204e59d88131689 0xdc41b783991be1))) (q (q (w 0x183e30786449c23 0xb1616082c51be1 0xda2322c2e306d5 0x2d84611436982d2) (w 0x2fcc01383229c27 0x37c41914e1585c6 0x1efa70bc027044e 0x144408e4e198e42)) (q (w 0x386e36887288a23 0x145c28e84131699 0x363e6a88d8e969b 0x356470d890b0bbd) (w 0x38062b48e009217 0x1c4a6dec0231b79 0x47270ec41b0832 0x1b4a70fc53f0a9e))))) (q (q (q (q (w 0x2362710c2e305b2 0x4441914a6f94de 0x389611683209c47 0xe3446d82231191) (w 0xc9c1148df09c4f 0xd841e24e298646 0x157c648871a9c57 0xc841c78e269923)) (q (w 0xe3c1c688db0682 0x38b63348d809c4f 0x23743108669194d 0xd0436c88e50dc2) (w 0xe3c1c688db11c6 0x19a6713839305c6 0x232c33886e911b9 0x19a46b84e278cd2))) (q (q (w 0x30b43894e2f91ba 0x2a5c562834d0c42 0x19dc46f8b3b10a2 0x389c4708e2f0b22) (w 0xe44452837311b2 0xe3446d839311ce 0x1c4a334c669071e 0x188446dc70d0b2e)) (q (w 0x45c6084c2d869a 0xcfc1a38dee9c4f 0x1b4c2788c069c5f 0xe5c1b646d38b2e) (w 0x1740308b429c63 0x38d604788849c67 0x306627e81151831 0x1caa284c5090369)))) (q (q (q (w 0x2c40f4baf975e 0x38de4fb8011001e 0x2bcc58a85f90e49 0x123c536815b0eee) (w 0x96c5f44e3980f6 0x4400581fe9c77 0x3c00588fa9c7b 0xc8271fc9af0022)) (q (w 0x52445b4e4185b6 0x39160d98a6d1c87 0x1ca682c6131a09 0x1b0c3864e478cea) (w 0x26ac21589d09c93 0x390e0ad8e429c97 0x173e38585cf0e4d 0x173c2f986cd16e5))) (q (q (w 0x10ac5d345cf8d2e 0x39361c9836a974f 0x2832727c3930e51 0x3cc4484e518dd2) (w 0x2c48340f981f2 0x1ca729c00f0022 0x1b944ad42bf857e 0x1b7c4ac4e559442)) (q (w 0x229272ace550db2 0x259272bc15102b6 0x396644488cd01ea 0x3e444380f51291) (w 0x394e4f28e529cb7 0x3c008800b0fe5 0x443c74e5d93ea 0x2e7c5a685708f1f))))))) (q (q (q (q (q (q (w 0x10745134e5f8992 0x10645134e61882a 0x10f46c84e638822 0x1ac430080cd0402) (w 0x13ec41e8e09144e 0x2d0c73083df0f56 0x13242b88b9f1cbe 0x399616f8ce68f57)) (q (w 0x20e2733c32d076d 0xbcc16b86bf0f2a 0x17cc2f7870a85e7 0xf9c2158a088f2b) (w 0x1912734c47908ee 0x378a735c38f04be 0x1ac26f1c3890b16 0x33428b4e6d85c6))) (q (q (w 0xcc321826c9cdf 0x39ce1f384789ce3 0x15825acc21916b1 0x16343de49319262) (w 0x39de39088389ceb 0x163c2c682f90f21 0x192459d8719076e 0x163c2c687be9cf3)) (q (w 0xbe473b86be9cf7 0x2afc2e587190b1a 0x1a244168827152e 0x1a7635b869c904f) (w 0xc9a73ac58f1ce9 0x103c2e64107820e 0x171a73bc4950d12 0x39d438b46fd8dfa)))) (q (q (q (w 0x39fe11188fe9cfb 0x194a740c0ed0361 0x30ec35a465388ae 0x15fc2e54e8385ca) (w 0x1cf43e283ec9d0b 0x214437d8c4a8f8b 0x33da625c71b163e 0x312e62586f50de6)) (q (w 0x1c3267bc1570e61 0x153c3874e878c3a 0x3a2e37489c49d13 0x2712746c1491169) (w 0x3a3e4a486e90cfe 0x1afa4a4ce8b1291 0xac43924e8b9072 0x3a4e35b8c7e9d23))) (q (q (w 0x134e35a884509a5 0x3a5638e86310ac1 0x1e1625986b70f09 0x324655f8aeb1921) (w 0x34f44e48e93138d 0x6da749c6750cf6 0xd2c38741b79552 0x125c7424e978d8e)) (q (w 0x5c2058b249d0b 0x115402384eb0162 0x6c42e485cb0e36 0x21240cb81950366) (w 0x1e6c3b68743152e 0x5242c8835b0f3e 0x15fc67d40478706 0xeac47f445582b6))))) (q (q (q (q (w 0x191c3844b258752 0x2c5454b868d0b96 0x175a384c7ad0f5e 0x160434d4e999566) (w 0x3a760a4835a9d37 0x34f25aec28f16b9 0x125c3464e9f8d86 0x3a7c5ae8c489d43)) (q (w 0x3a8e361872a96bb 0x33da752c77b1901 0x3a3c4954cf782a6 0x184c1958e489d1f) (w 0xf6441e85049d4f 0x3541744ea987aa 0x3ab672d88d49d57 0xde475185b11169))) (q (q (w 0x56c6484eaf86e6 0x19fc5194eb18afe 0x273275ac92b1d67 0x3ac24e6c9cb0db2) (w 0xd72758c15b156e 0x10ac62f4e959d2a 0x1adc3098c4e9d6f 0x2a5c38c8be30b9a)) (q (w 0x1eb43d78abf162a 0x2142627c48b0f52 0x1c4c73c851f19d6 0xcac41386130c2a) (w 0x192462783b71a52 0x27144e489c70916 0x265433f86750cf6 0x273c1bd88fd1382)))) (q (q (q (w 0x1a6475a86ef12ca 0x209e34089a7137e 0x23fe19f834711fd 0x313e3c087e30a69) (w 0x24aa675cd050e31 0x2fc3ac4827904e 0x24aa05fc35d06b2 0x3b45214d058cea)) (q (w 0x3ae658689c49cf3 0x25f4413892b0cfe 0x359c1838c54904f 0x32a6654835a9d77) (w 0x1e9c51a879b1486 0x365a75ec15b0772 0x10741314e7f9cfe 0x3352131ca571c92))) (q (q (w 0x295c7248ea3083a 0x18a420e870e9d7f 0x882418c8310d9e 0x72c46a42219042) (w 0x20864b288b50292 0x1a2c2bc86471891 0x392428f8613159e 0x1b8458a89cb14ae)) (q (w 0x1432760c3b90f5a 0x1b0c7548ea30b4e 0x3b1633d892a9d87 0xa3c61185790e4d) (w 0x2c3447f8a970d86 0xdcc1dc8ec10f5e 0x3afc75c4ec19d1e 0xeec1bc832b116a)))))) (q (q (q (q (q (w 0x270c76087090772 0x3b0624589c512ca 0x107455e86470c99 0x3924286851f0c26) (w 0x365c3618ea914ae 0x2c941d483470446 0x19364e48e8f1386 0x5243878dc511a9)) (q (w 0xedc1ad832b1042 0x308c40087b10e8a 0x3a7c5ae82cf0af2 0x193445a8b0d0d86) (w 0xcc4b28e8f06e6 0x3b04158886b138a 0x3ad433f8681134e 0x25f44df88271d8a))) (q (q (w 0x3b0a326c6751392 0x184c72448219386 0xedc7538be2964b 0x20043fd87b1162a) (w 0x15e445a8c2306f2 0x355c75188210c8e 0x27244d3864d1d72 0x19d4019867f0d02)) (q (w 0x3ad44df8ec512ca 0x1936495897d104e 0xc0e18183090641 0x2bb2410c2ef16e1) (w 0x19843318b5711fe 0x3aa428646619386 0x365a413c6c31386 0x23fc73f4aed8446)))) (q (q (q (w 0x17dc3454b719d1e 0x1eb442a8b15177a 0x37163248d290f4e 0x371415881df10d5) (w 0x10ac3248c1b116a 0x19ec4e289a7138e 0x34144e4867f0d02 0x273c32689bd1256)) (q (w 0xbca6e2c97d12ca 0x2f241ad80bb0d3e 0x21ac0e988d50292 0x1144206848f0b26) (w 0x1c645a2868b09d2 0x1e6c55f8b151676 0x1e9c3d487ad146a 0xc544e089951a52))) (q (q (w 0x1bbc1bd85c31d1e 0x19245bc89a70ab2 0x3ad46e28ec5138e 0x273c4b2897d0c9a) (w 0x22d2206cd051392 0xb3c1ad814903be 0x1e6c5868abf1d26 0x19fc4e287a70f52)) (q (w 0x2ec3c982d688a3 0x5245e4873906b6 0x77c44888b5153e 0xc5447e89c103ca) (w 0x25941bd864d1d1e 0xb5e3cd8a3512fa 0x1c6439084e91d15 0xb5c4248a9f1676))))) (q (q (q (q (w 0x23f44e084510dc2 0x271c32486ef06f6 0xab44e789651d8a 0x24ac33f89c50552) (w 0x21ac75a81e51122 0x27244be840d0562 0x235216bc64d1a0a 0xac443582d703a6)) (q (w 0x25f468289c9081a 0x209c75c42d78c9a 0x19d4019867f0cf6 0x103616b8eb51256) (w 0x191c47f8b250d15 0x1b0c6248b15175e 0x3a3c1dc8b0d0f5a 0x20a43338b7088a3))) (q (q (w 0x2e2c39686cd0d9e 0x271422883731d5e 0x259433f86810cf6 0x34144e4859b12fa) (w 0x193416b840d1d6a 0x1c0c2eb44519256 0x19842e787270d22 0x2c345ae8ea289d3)) (q (w 0x24ac33f81df138a 0x13a44e482b110d6 0x166c75a8451054e 0x19344be8e8f081a) (w 0x1b8c51042d785ae 0x96c6f8440d8dba 0x13a61328cfc88a3 0xdb41b882850765)))) (q (q (q (w 0x173e12d80728b27 0x2f442e4850714a5 0x13fc2818bb88c9b 0x142423c44ff8c9a) (w 0x20043fa877b15ca 0x140c2808af48a13 0x1c6a280c5090b9a 0x189c38945098afe)) (q (w 0x1b9c4a9464d87be 0x1a4633f80728cc3 0x2cd4434848b10ed 0x209e3718a1a8f27) (w 0x3882448c14b1735 0x317438748fd89f6 0x1986375866091ff 0x154a4e0c6eb12ad))) (q (q (w 0x1c3c38684f5083a 0x2cb4273888695eb 0x396c07b888089cf 0x47419340f789fa) (w 0x2cb60078e3c964b 0x60a59ac6c30a19 0x211a5aec011001e 0x2242161c2c3058e)) (q (w 0x2c144ff42c78b02 0x1e3e4ff878e9123 0x3c5b8c1fd0641 0x2e0c5f14b798016) (w 0x3946114b839846 0x10ac5e640e58916 0x21f42bf886c9737 0x18ae31588e699fb))))))))) (q (q (q (q (q (q (q (q (w 0x287a682c5790351 0x276a6e2c8bf0712 0x13fa71ec8bf0296 0x54445944ff82b6) (w 0x8a46cb4e7f9352 0x3a4e640886e9d17 0x3a7e45586df1185 0x60a753c20309a5)) (q (w 0x38c2754c0070012 0x23ea757c00f1be2 0x211a75ac17f02fa 0x56c4a04eb9860e) (w 0x2de64238b789d83 0x13fa5b8c20116e1 0x1c1fe4ec38afe 0x1d7e3af80fa9d8b))) (q (q (w 0xcf619e82dd1bcd 0x3b1e1e383c9118d 0x22f2710ce210e1d 0x10344e64ec98856) (w 0x3a41178202881b 0x1584202855e939b 0x3b2e16f836c880b 0x3b364d986491369)) (q (w 0x2872330c6611291 0x1b8c50649499846 0x2372767cb0d138a 0x200a768c8e50db6) (w 0x3b4e007800b0022 0x276276ac57b0f7d 0x3b3a76bca190afe 0x1b1c3864ed99aae)))) (q (q (q (w 0x3b762c088ae9db7 0x2ef276fc5811781 0x2aac38b4ee1879e 0x3b961418b2c9dc7) (w 0x3b9e37286e112a5 0x39467738e5112b1 0x3ba6215814b1451 0x3bae423801109a5)) (q (w 0x3bb61d283a11bdd 0x2a762c08a9d17d5 0x3bbe4ef86df1295 0x3bc610c83a11ab1) (w 0x379a5bcc01116f1 0xb22063c10b018e 0x2822779c2150432 0x3a344b24ef58dc2))) (q (q (w 0x255c36f8a1c9d1b 0x221c37488989def 0x3c00589029df3 0x27ec7694efb8022) (w 0x223c29989b89da7 0x3bee4ea8efa9dfb 0x1d5e3bd87571a45 0x37c4691cb2d1c99)) (q (w 0x14cc5124eff9586 0x16444614f019146 0xdc0964f03944a 0x3bf42458a40806f) (w 0x4b62e185c90b96 0x3bf64de86e713ad 0x3c164e786e71421 0x3c1e4e486dd1439))))) (q (q (q (q (w 0x1c72784c3031b2d 0x2632785c9bb1d9a 0x2b8a786c9870dc2 0x189c2a94f0f908e) (w 0x3c467248a57162e 0x2dda789c38f16d9 0xac59f4f158042 0x319278bc3270a3a)) (q (w 0x13ec5d84f19962e 0x147227dc6d507b2 0x56c4f0460d8c1a 0x1b6c50e4f1b92ee) (w 0x3c762e685bd14aa 0x34fc5208e8510f5 0x47c2e18f010a66 0x25b436d89749a7f))) (q (q (w 0x2efc20f851a9e03 0x182c0744bbf8082 0x44408c82029e3f 0x1b6436d8a0c9e43) (w 0x295436d887a9e47 0x28d43fa85cd1e3a 0x3c9e3708a209e4b 0x3ca64db848d10f1)) (q (w 0x280451280471185 0x11e4ba89a31232 0x3a2a795c6d91435 0x3c9c5074e8b842a) (w 0xb644894f279e46 0x32fc12586109227 0xc6412f8ad507f2 0x92e1b6836f05c2)))) (q (q (q (w 0x28721fccf2b1439 0x1b845054cbf8db2 0x26da796ca1b1e57 0x2852797c9b10dc2) (w 0x159c7544f319dea 0x2c6f94f33833a 0x15346ac4df3801e 0x295c5c386ac8a9b)) (q (w 0xb1c4eb4f358d86 0xe9425142c79176 0x147420985568947 0x111c5a74f378a2e) (w 0x12042ab8a4f07a6 0xf12527c00707ee 0x2d3e1908c35047a 0x177a79cc3f11949))) (q (q (w 0x7fa6eeca611bba 0x2cb448b83411c2a 0x3c4c3218ce9174a 0xdb402e8ac30d06) (w 0x3c4e1c9864505c6 0x3cce5fe8f3303fd 0xc8c193823d1be1 0x3cee1c98ac31ad2)) (q (w 0xdb414380d31e65 0xb8c7358645174a 0xa2c1644e6b8726 0x2c4c62a8d968593) (w 0x130c12080c69e67 0x31e0858517064e 0x90661a8db91b2d 0x22da6dcc4c913ad)))))) (q (q (q (q (q (w 0x287279ecbc91486 0x3cea750c87b1d42 0x3cee1a18d81026e 0x271a79fc6db13e9) (w 0x6227a0ca090dce 0x149c4e44f43800e 0x2cec4ed4f45913a 0x282c37389c89e8f)) (q (w 0x22ec37388b49e93 0x275c36d89de9e97 0x5e45828e5e9e9b 0x1b6c50b4f4f8992) (w 0x9361268de49ea3 0x1eaa60cc1051831 0xc5407b47ab8bde 0x37564fa8dd481ef))) (q (q (w 0x363a616c2151859 0x16a46094d8f822e 0x179e2f38cac9827 0x37321afc21906bd) (w 0x17a43294cad89da 0x8862f482208ca7 0xdba6e6c3451c59 0x2c4c62a4de59c02)) (q (w 0x38065898eba98ab 0xa52609c6c91825 0x16c63942958676 0x8cc1418b7c9c5b) (w 0x44c08681fe9d77 0x13bc1ec84449ea7 0x21d2222cb1b09aa 0x25c3414f558c92)))) (q (q (q (w 0x164170824b15aa 0x45c1b7836d1662 0xa1c596405994f6 0x92e4238d22812f) (w 0x177c36883d918f1 0x2c222a6cef30a9a 0x3bcc6d846d182a2 0x190c78f43a18742)) (q (w 0x5ec0b9832909a6 0xb8c322836d0372 0xf8421146438726 0x1646768b4c9613) (w 0x176c39583c508ce 0x45c6ee854d1c36 0x1661c98ac30742 0x2b541178a4f0d05))) (q (q (w 0x174542817b02e6 0xb8c5bb864506da 0x74408b839300b2 0x36ac59f4059839a) (w 0x19244f443a1967a 0x15b41728d6a8a9b 0x2f22527c6b50ae2 0x19e42214a8581ea)) (q (w 0x5444624b318c1e 0x259c2c588ac98f3 0x2c061c88b009a47 0x36ae10a82471b99) (w 0x39ca1f3c3e713ad 0x5444eb4db1891e 0xb841004ddd9176 0x366c14a8bf29ce7))))) (q (q (q (q (w 0x3ace75980729de7 0x226445d8a8511b9 0x29ba542c9c512da 0x1722537c1e7039a) (w 0x1b6c5084f1f8afe 0x3d6665684d69eaf 0xa92683c14b1a0d 0xf846524f5b8106)) (q (w 0x345c1718ef29ebb 0x1cc33d80e91e4e 0x3d7e1718f269de7 0x185e30b861514b1) (w 0x29665e481491951 0x275c7b0c6b71c0d 0xe0c525858b0e32 0x21cc6ae89e69ec7))) (q (q (w 0x7640ee81e11132 0x3d8c7b2c8bb1abb 0xa9c32486db12da 0x1fcc07680309ecf) (w 0xc8c71188990926 0xb7419e88731aa2 0x24240398dd5057a 0x3d943b389f31336)) (q (w 0x1a2c5a286f70df2 0x3d9c429884f162a 0x282432480e9054e 0x15fc4eb40318db6) (w 0x1adc0f08e0713ce 0x3d8c59d87191176 0x32a45e4433d8c92 0x25b40ea88dd161e)))) (q (q (q (w 0x78c51d44939176 0x279c6898cb514aa 0x124e4b688bb0926 0x28ec43985bd13cd) (w 0x124c0ec81dd03c2 0x21443bd8745152e 0xf141b9833d10a6 0x25b450486490062)) (q (w 0x3a475986db1422 0x282a018cf271de6 0xc6018833d8db6 0x124e7b18a8f1969) (w 0x1bc430c8e7d0415 0x2c5455f86890d7a 0xaac15787fb0fee 0x7744398a551e3a))) (q (q (w 0x28ec24988bb1aba 0x27cc4cd890913ce 0x1a044d844938db6 0x24d43bd8c810d17) (w 0x2c3c4398f6310a6 0x7540f488bb11ba 0x1b6c4b6849303c2 0x1a0427d44938c92)) (q (w 0x282227dce070992 0x3acc36d8a110926 0xd0c7938ef301d2 0x37f2018c33d0062) (w 0xe0c52587191ec2 0x13ec4ef44939186 0x7844f78e85127a 0x77443d8a251d66))))))) (q (q (q (q (q (q (w 0x24f4340812c8d7b 0x296447249359e06 0xe0c49a89ef03aa 0x24d64ba8a251186) (w 0xb3c023c04713dd 0x24d46f381e714de 0x1dec50e8a251d66 0x214454b88530e8a)) (q (w 0x287450b86490926 0x24d67598a2512ea 0x35d4525c6811371 0x13ec6fe89df02a2) (w 0x21245518935127a 0x25d475988c30926 0x289450e8a170c92 0x302454b8d3e8927))) (q (q (w 0x2d1431b8dd7105a 0x192415382b30572 0x287443d8497144a 0x1adc70389de905b) (w 0x192459d87190afe 0x34fc2648570926b 0x24d44288a970b7a 0xf141b981a70336)) (q (w 0x21ec450893d105a 0x7840ee81d913de 0x20b650e8a251d66 0x1c5c2af84df0f79) (w 0x82c2bf815b0852 0x17dc1bf89df177a 0x1a2449a84fb055e 0x2afc49e8ea117ae)))) (q (q (q (w 0x125c5518855162a 0x23943fa87fb0fee 0x7840e386bd13de 0x28044d189191d66) (w 0x289450e8a170c92 0x375c0ee887b04e2 0x124c416833b0682 0xc45078975142e)) (q (w 0x328477980e91e4e 0xd6c649869a8063 0x3082214c79b1546 0x124e2648c5116a6) (w 0xf1227dc21515d9 0x3a2a1d1c3a30566 0x13242b646bd8682 0x20b61c18e9c8f7b))) (q (q (w 0xc249accf107bd 0x147c59b40318d22 0x29be3bd8e7894b3 0x1324527883d18c9) (w 0x2cde1a084fa95db 0x190a018ce470061 0x9b473581d500b2 0xdb402e867901d2)) (q (w 0x3c9c17186451e26 0x16672380310726 0xa7c12d8c371dfd 0xb8c32280e919ce) (w 0xe4c02c8f270cf6 0x166c52740598062 0x30d66228c348c87 0x275a321c4c90c85))))) (q (q (q (q (w 0x2c3c1ad4c458da2 0xb3c1b983a7022e 0x88c61b83c5064e 0x132462243418682) (w 0x71c79b88bb0966 0x132479b4c37822e 0x3b7c5e489d701da 0x3b472f89d6988b)) (q (w 0x32040da8a6d0286 0x22ec0ee887300f6 0xd0c61b8ed1188a 0x2a8c1a08e5d1b2a) (w 0x20043fa877b0e8a 0x26c46ea848b0b9a 0x339467489f51412 0x19ec793868101d2))) (q (q (w 0x3c040188a3300e6 0x1b444ef434180b2 0x3cdc46184b30992 0x1b4608b81c7039a) (w 0x21ec26481e31e6d 0x2f245e389df01da 0x277a61bc1491dbe 0x29b40a180ed1cbe)) (q (w 0x21ec03d8c81036a 0x239461b88c303ba 0x1fd43bd8aa30da2 0x26e424585cd1002) (w 0xd0436d8a03142e 0x3c9c34080e919ca 0xc451980730cf6 0x27ba1a0c0591e02)))) (q (q (q (w 0xd04368c9e70db6 0x30de19e8a1c8683 0x365442343418682 0xd0c0ec8de7018e) (w 0x31e28f89f51476 0x105c665824f108d 0xc7c1fe8d951cc2 0x289c58285170636)) (q (w 0x33a42648c051c12 0x2a946ba4c459016 0x324e0a885811846 0x21ec472815b1451) (w 0x324c46181dd038e 0x27bc4dc89df0856 0x311478086db142e 0x3c9c6748681018e))) (q (q (w 0x28cc33d80e900b2 0xd0428f803100e6 0x3b4c6748a1a818f 0x365419382230dc2) (w 0x282c520810b0686 0x19ec1a080c701d2 0x31e01880731466 0x21cc4eb8ee91361)) (q (w 0xd0650488dd1176 0x21ec4ef8ee91371 0x1b6c50b88e51186 0x3c9c32186810682) (w 0x28cc33d80e900b2 0x7840ea803100e6 0x35d202cc0c703d2 0x16461b40c782a2)))))) (q (q (q (q (q (w 0x23745e488ba80b3 0x1a4472380588683 0x190e1708e2280b3 0x3cda520c2e51c45) (w 0xb9408886b109ee 0x2b4a622c4cd1016 0x19c0f74ad38222 0xa7c40b4ca9815a)) (q (w 0x34f468b8d9b17e6 0x1a0a678c2e30066 0x2dba69fc43f087a 0x1ca6aec2e10222) (w 0x381a6eacf2719e2 0x1ea44eb8abf1652 0xdec5318c670afe 0x282c44c8a090c92))) (q (q (w 0x3c0436d8a11130e 0x164039867b01d2 0x2ca66ea8a331e4e 0x2dc2633c10b15a9) (w 0x1422735c2031a2e 0x345273cc57f19e6 0x261a73ec32901aa 0x132469d4e8b8db6)) (q (w 0x312c085857f13ae 0x3c041bd8a6b0db6 0x21cc0e588dc9d43 0x3a2c7508f569d67) (w 0x2ca46ea8f2700e6 0x122c6a34b2980b2 0x134c39185729bab 0xdc4074806117aa)))) (q (q (q (w 0x3aba5d4cba906da 0x7ca750c36f0736 0x34cc5f94ef38116 0x5fc02b8b5d0446) (w 0x19141b883970736 0x2ea25aec2e304ca 0x97c7574ba985c6 0x345d44ea19d42)) (q (w 0x36606c8d049753 0xdbc1b682e103fd 0x5cc0b288049a0b 0x1cf424a8ed49d5f) (w 0x14cc07785cd0b92 0x149428b82d69dab 0x318c56a4eff8a3e 0x29ec5194c6382ea))) (q (q (w 0xdc2781c073011e 0x2b02789c2651ebe 0xdcc06c4f1d8ea2 0x19c1db812f0b92) (w 0xcdc3b287a70fea 0x22643ba8a351e4a 0x3b408582c70362 0x136408f8f3681b3)) (q (w 0x1f6c3b084bf01f6 0x5c05e873d000a 0x12cc3bd8a4314da 0x170c2e48bd11002) (w 0x2a7c3a3400582b6 0x28d424a87a70f7e 0x1c02163c1b11786 0x210430c8a9f0d82))))) (q (q (q (q (w 0x1fe44198ac10f62 0x3c476a87311002 0x56c19b82c701de 0x6c40eb8f24858f) (w 0x18660eb887289b3 0x1b6c1dd86f90876 0x186615886188877 0x122c24a8f1d0101)) (q (w 0x1ebc54b85cd0b7a 0x11400b86190876 0x16f636d89f31336 0x28d43d386190875) (w 0x226426c85bd14da 0x16042bd88bb058e 0x56c06c80050afa 0x11438a831513ae))) (q (q (w 0x242436e86d914d6 0x36636d89f31336 0x169c44c8afd14c5 0x397c2b8810b0af2) (w 0x1ce2163c9f50992 0xdd400b80810ea2 0x308c15882ad0552 0xeec1db8a4314da)) (q (w 0x2a8c3d8877b0fea 0x5e0ad855f0fde 0x160445d8619196d 0x3bfc25980170b8a) (w 0x1bdc37d8a3b0216 0x27cc16389d701b2 0x3c0436d8ed11212 0x1647458a6b1e46)))) (q (q (q (w 0x3c0c78980450b86 0x2262040c0731652 0x16041588a631d66 0x22ec57e89d71532) (w 0x1647458f010db6 0x295407185ca81b3 0x22ec4eb81cb0b02 0x24244f9896d1476)) (q (w 0x5e406c8e8b0db6 0x1640d5817702c6 0x122c34540d98b86 0x27d45ae8f2681c7) (w 0x1a2a163c16d0db6 0x1474259856308e6 0x28246dc8dd507c2 0x1a0433d8d3b1362))) (q (q (w 0x1dec5728aa30366 0x3c8c40087f501da 0x50c2e68bc314d6 0x32dc30c81848877) (w 0x3c8c37b86fb0992 0x28ec16b810b0a2e 0x38c21d851f0a4a 0xb1c74586db11ba)) (q (w 0x2ca42e1805901b2 0x1ac2040c08100e6 0x319c44140d98986 0x311409d80d681c7) (w 0xb94266880b1482 0x170c51981111e46 0x61604086db0fe6 0x834108811f06a5)))))))) (q (q (q (q (q (q (q (w 0x1fca071c0e316e2 0x3b744bf411f8db6 0x34c69d8a32858f 0x204039811f0196) (w 0x169c2b84081830a 0x61653f83fc823f 0x298a19ec0810679 0xcf449e443b86f2)) (q (w 0x4226ccf1308e7 0x2ddc590825b0446 0x3c9c088864308fe 0x280c26c88071466) (w 0x185a26cc473067a 0xee4347837706ea 0x1fec3d88525962a 0x11ca2dec5cd1002))) (q (q (w 0x23c53d45c58d02 0x2a8c66d8b3e8c2f 0x308c67d87f501da 0x9a450b46198916) (w 0x158c212842b00c6 0x2a8c59f80670966 0x2f1c3fa80ed10f6 0x9a64dc85cd1786)) (q (w 0x28d43d385250eed 0x14c454f8e188a4b 0x190c0eb88a08c87 0x1e9c29282b110f6) (w 0x28044d18919146a 0x190e4dc848b141e 0x1f8c39e80ef0a69 0xff420087810f7e)))) (q (q (q (w 0x29b4076807f0a36 0x9a428f8643148a 0x263c50089a31232 0x283c373804500b2) (w 0x230c2bd857d0916 0x26e40ad86190b02 0x11cc30b88e50b8a 0x287426c89751466)) (q (w 0x1492134c33d13be 0x20c536887b0562 0x15f42bd826900f2 0x26e4245815b0c32) (w 0x268c48c89df0b8a 0x263c5078a1d1402 0x239426c897500b2 0xcf42398a330c2e))) (q (q (w 0x5242d388c284d3 0x381c5c48cfb0dae 0x26e4074848b1812 0x3b421e843f0af2) (w 0x132472f8b430ae2 0x3c9c30b88e504d2 0x11cc50e8a031466 0x9a619e84d912ea)) (q (w 0x2f6226cc10d15b9 0x4ec1a945c585ca 0xca406b82230616 0xb942668a411016) (w 0x201c5198f270222 0xcf402c847304d2 0x366c5ae893c8277 0xb8c5018bd5102e))))) (q (q (q (q (w 0xc2e30c89b884d3 0x3c9c13480e90cf2 0x230c4ef85811466 0x5dc0b6817f11ca) (w 0x1740a1833d143a 0x324c52542698276 0x25d40b188c3127a 0x11cc340830a8c33)) (q (w 0x277c50b861911ca 0x4ec0a182691466 0x24f2185c33d143a 0xcf418586198cf6) (w 0x1a2e41d8d468617 0x12cc1f086c18ac6 0x147c07685170a36 0x246429285bd148a))) (q (q (w 0x122c4ba8a011346 0x2f0a292c9df0856 0x23944ba8a450c86 0x2efa2dec9b90916) (w 0x178c056832303ae 0x16f40768b3f14fe 0xa4c395866707be 0xa941118dd70756)) (q (w 0x28a443d8525054e 0x11cc34089b90856 0x3a450b8ce919ca 0x14c0a18a0f1406) (w 0x9a4519805d00ae 0x15e450e8059131e 0x58c472857d0af6 0x3c9c09d85811186)))) (q (q (q (w 0x277c185857f144a 0xc2e19e8619067a 0x1a040858a970259 0x168c1ad8b4d0f3e) (w 0x2bb452782cf0af2 0x24f479384c9180a 0x230c1bc8a0301d2 0x186402c898f12ea)) (q (w 0x28cc185817902de 0x4ec0a1833d04d2 0xc2e33d80e884d3 0x3442398f270d6a) (w 0x4ec134880701a6 0x13b46dd413b867a 0x2b2134c4d707aa 0x994039403d807a))) (q (q (w 0x275a239c371067b 0x391c09d45258db6 0x9a61348b3e8b7b 0x15fc30cc37b1895) (w 0x1453788008c87 0x3463947018b92 0x1ce66a98d0500c2 0x31ca3a3c8a91a09)) (q (w 0x30ea3a8c00d087e 0x1864508476181aa 0x186678086db130e 0x2dba3f1c0e31521) (w 0x5e463147f98cea 0x34c35a483389fa 0xdec758483b81a2 0x44472f48418f3a)))))) (q (q (q (q (q (w 0xedc2ff835a9153 0xf122ffc7af0f3e 0x345c70a4a3b86c6 0xf4c32d8c749483) (w 0x292e1328370948b 0x36046bf85bf18a5 0x189c6154a4f83c2 0x36636480d894ab)) (q (w 0x1ad2364c6c5185d 0x3a2537c2e5099a 0x34cc1a94a998cf2 0x2ca65998be095db) (w 0x2cce006817f18e5 0x108a5e3c1850a35 0x14fc3ca403f807e 0x2f6621c856c8847))) (q (q (w 0x15cc265805b15a9 0x45c4198b3f0382 0xca408183528997 0x8340fe820116e2) (w 0xc743894c3b8422 0x300e0888c0298c7 0x319e21c817f0ae5 0x176c1018f210861)) (q (w 0x2f665ec8bb08863 0x366417181771599 0x31d6323891a959b 0x2d4a66dc4c318ed) (w 0x9443994d05886a 0x354e21e8b328e67 0x2da207bc0f71d59 0x295c2df4d999c06)))) (q (q (q (w 0x303a6dcc1db026a 0x21844a08dbb891e 0x255c4ae894712aa 0x375e33a82cc9bab) (w 0x2ec2701cb1d06e1 0x24270cc3d9098e 0xac44094091821e 0x3ace1c48b3a9d5b)) (q (w 0x1aba613cc27144d 0x2d9e3878b9116ce 0x87410b83511625 0x218474889569dab) (w 0x3acc4bb4edd928e 0x3c0e456896f12e2 0x3c4e3618c591d45 0x3c760b981771005))) (q (q (w 0x3ab2791c4110a29 0x27ec1ef4f258712 0x3d8606480e69ebf 0x2782345c68b1ae9) (w 0x3d8e50c89bb1aea 0x25c263ccc7913c1 0x218c4bb88ad077a 0x25b21dec96712de)) (q (w 0x3d9e4a08f658dd2 0x157c7a3cf4713b1 0x3da655f8aeb1ec6 0x17ac3eb82370efd) (w 0x12fc694838704e6 0x17ae1db871b09be 0x9601280210a35 0x26446dac6491b69))))) (q (q (q (q (w 0x22bc4bf898912f6 0x36d44704f6b9316 0x235c46988df114a 0x3db6774887c9b6b) (w 0x285a7b7c0c30bd5 0x56c2af4f718dbe 0x26e436d89b09ee7 0x290c3f48f729eeb)) (q (w 0x146c01283fc9eef 0x275a7bcc11714f6 0x26a27bdc94b0dd2 0x1a2a7bec9ab08aa) (w 0x3dc44aa468b82b6 0xdec6e98eac9ee3 0x26044f589e910de 0x3dfe05d81f89d5b))) (q (q (w 0xdec62f8aab1675 0x27444f48e4b11b2 0x17fa7c0c98113d6 0x3e160768f838fda) (w 0x25327c3c08b00e5 0xe0c4984f898dd2 0x228a498c42b02a2 0xcd41998a250a8e)) (q (w 0x3d8c1ab86390442 0x1ec455188550776 0x20043fa837706ea 0x286428f85c9159e) (w 0x122c60a4221923a 0x195a19ac4091316 0x24444fc84df0ca2 0x2cec284871d046e)))) (q (q (q (w 0xd5e1bd83871a4a 0x262c59d8649121d 0x10ac2ae833506ae 0x2a8c40087b11aea) (w 0x1fdc55f87f510aa 0xdec7a343358b92 0x333c428435792fe 0x10264ed83570916)) (q (w 0xcd462f8643119d 0x17243fa8aa30856 0xd7405e85ea89bf 0x56c5218f7306f6) (w 0x137c46f890d1312 0x1dec3a28aa3157e 0x20043fa87f70f62 0x3dc226fc4090b92))) (q (q (w 0x34444a3450980b2 0x3df434680f3054e 0x1e4c2ab888f162a 0x69c0ee81d90ff6) (w 0x16ec28f85790b92 0x13d42e185b707a6 0x234c4da89bb1d9a 0x276c75b88e08bd7)) (q (w 0x10ac4878d74959f 0x2a02487c8551546 0x3444436894b00f6 0x7743c98b45054e) (w 0x2c54400877b034e 0x2aac6384a818ff6 0x25dc4b788ad1e06 0x399c0798a38982b))))))) (q (q (q (q (q (w 0x2ade55b8c909473 0x333e1e983d50b6d 0x1ff429981c31115 0x2b7c08b85170966) (w 0x25fc215898f1302 0x3ade3748a1095bf 0x3d1e4d58c4b1371 0x23727bec7e91ae9)) (q (w 0x1e6c55b4d719ae2 0x35d255bc7a70f52 0x27a45708ba71f0a 0x16453a4f8b82b6) (w 0x3e3e36d89e69f1b 0x3d327c8c6e91295 0x19dc7ab4f938cee 0x25ec1bd8f0a9f2b))) (q (q (w 0x24d658289349e17 0x16fc7bc8f4307f9 0x3d0e0e481170a36 0x1a761ad869d0e35) (w 0xdec745ce8b131d 0x2a8c3a288490d3a 0x3b440ad8f730fde 0x133453a8f431f2f)) (q (w 0x3a441e8c650966 0x3e661aa85790d22 0x74c694867f1505 0x3b411683249f37) (w 0x2f2416780730656 0x390c45b835b1766 0xcdc692432586f6 0xfc428d810b1126)))) (q (q (q (w 0x3e6c46b83250b56 0x1d1477786db13ae 0x277c42987b10ef6 0x3e644ea897f06ae) (w 0x3d1a192ce470af2 0xf846a34f4786f6 0x12cc424851515ca 0x3dc42458b8f1676)) (q (w 0x3ab27cccae11dee 0x19fc0e2893d0c86 0x3e6e0ce8f788c87 0xdec2bc8f990c86) (w 0x19242458c428c87 0x3e7646f88e111ca 0x210462587f71291 0x190c7c084df1f3a))) (q (q (w 0x1a6427e837b1e8e 0x190e2bc8ccf0b76 0x192456f8c4309bd 0x262c4c789890916) (w 0x13f4321897b1302 0x190e2dd86990af2 0x213c58a86f70375 0xd5c4ef89d90812)) (q (w 0x190c4e889a913b6 0xc967238579064a 0x10ac60d81e11d3d 0x142477b86491572) (w 0x14261928e4700b2 0x179a321c6911ee9 0x103c11c86fd1232 0x21242e38689168a))))) (q (q (q (w 0x192448787f5104a 0xdfc1c0848b0bea 0x2b8453a8ef71ee2 0x142432180591f32) (w 0x8e61928e470af2 0xc9411c80591ddd 0xc963fb8c228473 0x8e21bfc4cd05d1)) (q (w 0x8b403942399942 0x260474288648703 0x3dbc1ad45099316 0x1fdc3a28f6906ba) (w 0x308c5478c231002 0x252624487d48dfb 0x2a8c54b855d0b96 0x195a56fc7a70f5e))) (q (q (w 0x34946948387046e 0x10ac19a84e515be 0x1c7438d864f0ca2 0x136c242894889cb) (w 0x2a8c54b855d0b96 0xcd4272884910a2 0x2ec1ad44db8856 0x1dcc52184db0e8a)) (q (w 0x2b3c0ad88410fde 0x1a6448889f911c2 0x56c55b86fc89b7 0x2434509898911be) (w 0x4e58d32 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1520396472342048257783093549430932691125621846766103289866),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,788217355763310608),(11,1260128232782504238787666872469051563976155146),(14,109962371203209),(18,118761685377159),(22,7305734908138730094727),(24,138555109679287),(25,1859759),(27,46528334626506628647457288874960748550),(30,62870636635067122243977356),(31,4706053881015717925517962442309766),(33,5050852365374812762992500056113287),(35,623996741465626865880520867871),(40,774704907479539853),(44,16644579511),(57,174),(64,614090803521052000414050689121),(66,1139547609419415733),(68,7933036814230610911367),(72,1094493471136538771),(75,1067478468093370536),(95,52174511276858908223245567086349860904),(98,127242468005662085500534803),(99,104576031414278396255363101),(108,1139544310817661106),(109,85837127803408787347546131),(113,74961333780850447507079302),(114,4169432588352093806640),(116,15705358563),(123,7896026205551489114135),(124,963853886832238615),(131,828762947891437703),(143,1139531116342124698),(148,25942769225122153660684405521167855167062856146970),(150,106394622792125097779667036),(153,1094478076094898330),(157,9150666050926625734753),(158,537330963897042314827213799568),(159,76171514204269013838307544),(160,1139516821147566234),(162,123615100178952994481725446),(163,37783101309056312685486140),(192,837756402579759239),(194,69521167669158457826787462),(195,12885540928),(210,851282596369686674),(219,1418650926796947470),(221,111225787599529900205940815),(250,1324087979945549830),(252,282280554095039643588122443794),(253,29922832695026112912244742),(254,91819019944070),(255,94018043199622),(256,98416089710726),(257,124804368777350),(261,14905419600110310195234),(262,92918531571846),(263,95117554827398),(264,99515601338502),(271,194621209362531),(272,1544930624696361042206696471770671104397808515900120719408),(280,76473745663674071132086487),(281,869297544769175725),(282,55012618834602977764950150),(284,41875712506512215898716895048228642875),(288,599232499111769452597506064552),(292,5111783787408652626005325860470984),(293,76472970675220451356410024),(294,128103306305670),(298,977398780709626007),(299,19949416044135956002979846),(300,1342130966025822218),(305,76473745663680668939780273),(308,599232500292500697545736077446),(310,1053937981860438154),(311,1053944578930204810),(316,7383693401798483610300883088785451),(317,5132066197314388150353245138157755),(318,1013428126947156118),(330,7121285486199667286183),(333,824256050333212819),(351,16174817457),(353,8892357563211104788625),(354,68915893003520062491336849),(355,8043645193034236928064),(356,8855504605810728960144),(357,73450729886136926427553966),(358,133605763907758),(363,117660630597718),(372,837769598330101906),(373,73147133372170714242826386),(374,1089973376486105234),(377,36272091640008663909163026),(379,4612122915974116999197),(381,517249969341432039186687935647780430217282),(383,128150416794022560659816468),(385,103916131229862),(386,8265123215508995563547),(389,15436898479),(402,1873559573903409231),(410,2676350781453091663298646080813295472218857531),(412,614054529363309102598229131288),(414,12550758539),(416,86446682316374402262327318),(427,7707909931336695836263705259753531),(431,9335169527061702738093),(436,6936818042713054355603),(447,73450176591902205642440883),(448,15503646887),(450,8966090515553747280019),(451,14020966716625669070901),(464,4665494015684523987948788457373846),(465,869295894897729693),(478,41875550224951558102990071812973871160),(487,2974031),(488,14794739153262386675778),(499,8486484108109022879815),(500,16617114724944771795730637837180223498),(502,12027736550504451858438),(508,136355684155504),(509,977398780709625990),(514,57491443542417847953778846112267059206),(516,326709956585018334067782743625183737274427),(518,16644980950),(529,136904567431383),(532,8377239354492949303023205873852442),(534,9335174029561080512725),(535,2974049),(536,70730536237648054674604166),(537,12175328513094859710474),(541,36573585126059735993524249),(546,599233709255209296722970951818),(552,68915671624574580175495336),(554,37782510941179011878084630),(559,130306826453197),(568,1040449725516931207),(569,102816283836555),(575,1094477525197996179),(576,972895730300936330),(585,4929207435027467398317500863725768),(588,9187573055923462873301),(589,9187505493132019638479),(591,1085491220020134095),(593,1139544861915488429),(594,1026944424327389329),(595,1089990971021205705),(599,1080987069898670224),(600,76473745672675772358877330),(603,8965964399367460831366),(607,12470512451469814947858),(613,569518917071996022524854132870),(615,1094495670428213395),(617,8966135553199758000274),(620,7637776301465502171283),(621,99976455229075007013714832696723270263285827068643373346122596411),(623,21925134043909900487850247135544708002255414616123),(626,103678991268380411097843646868702589124109268959935736677604491323),(627,1116992773347090489),(628,846779546028187787),(633,1139531665762648237),(637,8929061902373466005673),(639,3579082731498989117471),(640,3579060207453001211918),(642,626472924366164552817562976456),(644,871582331471090706603026636864),(646,9003105606939157643476),(648,65591568229887283272237190),(652,1121530462131069129),(658,126458467917914),(661,2515266406971510306941989988876316),(674,1026940026482163865),(676,123708749971630),(677,1121521666105114777),(678,8634085101539662078048),(680,8412701700842472407194),(690,9335174031210683580598),(693,1292601820317450300),(713,76169411027718040785748122),(714,1139539913106481325),(715,1135041812513890484),(719,1139536064883155144),(725,1026944424931295389),(733,1135030266232520860),(734,1117019163707097185),(735,1135028616763613340),(738,1094498968963309715),(743,12550774955),(746,1094475876803010707),(749,16242262243),(751,1117027414004367540),(752,16242229475),(753,136355885244595),(754,1121514518809747640),(755,297137347494716228791800496162),(757,2810220604971504445797070598644610356063354939),(767,129361814882671981649944602),(769,1049465721267609750),(774,8523418197380820164758),(775,1090000867967975594),(779,7932924206644854997131),(780,623996741687014832855541620828),(781,13282196222757367775272),(785,9187564045973885362352),(788,1080992019110232232),(789,9298140884736309698590),(791,846779544618852499),(795,4169450602750334599185),(798,309519165923820841466545766479),(799,126457663111246),(801,16644685902),(802,1094478076094898346),(806,75264044959202359117283497),(809,307042076882487431396084695084),(810,118211795427475),(811,2434178864865468816020628893401122),(812,190771777732688),(815,8966104026902922125513),(816,15436791990),(818,1585320400987488281),(820,8265010643666361106462),(821,1135039063399415980),(822,1080994218401956012),(835,623996742240588306150480822446),(837,264946977058590268120166260767),(840,231),(841,534855080903534664225538138191),(842,8412701696994047139994),(845,12765561280206010277917),(846,7708093149182888012823166202634266),(850,8265136760399987286172),(851,1974499),(860,9298249016208954138736),(862,8929264569304701395113),(863,13724918087124272185396),(864,264946674495093971136369180698),(868,5050921702712394336472547949453512),(872,136354878718048),(873,9298262528113656627335),(874,1135043461982617785),(875,1135043461982617780),(886,15053083658781287170102),(895,124523824041332732282282032),(896,185595272101254884112373159229188203632511548442009610),(900,97025631923314147166126128),(912,123616834470152191827386402),(914,13577312602188029493265),(919,9335151509361906786461),(920,14351864145614343323654),(921,1860080661596823626),(922,14499438098204019736582),(923,14647012050793696149510),(924,4908885406505379406583762569609350),(925,14942159955973048975366),(926,15089733908562725388294),(927,15089887040847405711394),(928,11843372707404541722672),(929,3514655),(930,3547451),(931,6936818045462168944774),(932,3318025),(934,3318029),(935,3350797),(936,73148683042805687247913099),(937,3481873),(938,3514641),(939,1072082975572320985181528924174),(940,282280554205729115229634494482),(941,1121529912375042229),(942,3186967),(943,118477903405421912725274630),(944,116010826260627),(946,3449113),(947,3547417),(949,3416349),(950,3514653),(951,3547421),(952,3023135),(956,9187573042176412975271),(957,3547423),(958,827009236169938983353821290570),(959,14794739135668052885538),(960,14499591248083033849922),(961,14905509706191610757174),(962,74054491540395679445123098),(963,1058448728716075162),(965,2951834876848101343246),(967,1089970077414260850),(968,297140974714950986839901093940),(969,1080977169931051089),(970,16711983320),(971,3187015),(972,95667310641286),(973,3383611),(974,3416379),(976,3121467),(977,3350845),(978,80273610948675),(981,1094502817254269082),(984,3547457),(985,3219811),(986,116009685147786),(987,1089990971155439762),(988,3285347),(989,3285357),(990,1094495670428688586),(991,15052993570294320398402),(992,57128644878783260614418486),(994,2069018727022511956627962493747206),(996,34156139261164601313984526),(998,3481935),(999,3514703),(1001,1288059732078313497),(1002,282280555275775397087943393298),(1004,711649014735487006),(1006,2892119),(1007,3449175),(1009,74960485190070318719352918),(1011,2842945),(1012,2842911),(1014,3514715),(1016,842273746773524627),(1017,1035908187906162790),(1020,8892366572059559641222),(1022,3579082731499056414794),(1023,1089951383434608754),(1025,1080944184179867760),(1026,702641815480746012),(1027,1116972981198831736),(1028,8966176086144348250251),(1029,1094493471136735379),(1030,3383655),(1032,1121523315238314134),(1033,37783101309053563100954672),(1034,3416427),(1035,134702725243050),(1038,8855419025868775497821),(1039,1053922586415644778),(1040,282280555164973319511150526504),(1041,136355885326525),(1043,133057014005847),(1044,599233709292125307270466224332),(1045,9187573047126564462797),(1046,11585118260681968443421),(1048,626472924366146514227314466984),(1049,8080642278820653785222),(1051,1121529913046376658),(1053,133605830647955),(1054,133605831188693),(1055,11585118278274758623261),(1056,1032515439619671655611617468447),(1057,837771247530205330),(1058,133605831123122),(1059,1026919683100868776),(1061,29319845736436971480768543),(1062,1441187618846343197),(1066,3383659),(1070,1121529913046393045),(1089,684627416971264024),(1096,15369650290),(1107,2951834876848101343249),(1108,73450656243292862095245459),(1123,2914918868503522131982),(1133,9298280542513306992820),(1140,73450729886136376067539078),(1141,101167352135815),(1143,819735405792378934),(1144,837749804301860922),(1146,864771402066083904),(1147,8929264583050610270409),(1149,927821796849270862),(1150,9298262516566905512115),(1151,9187568541327712297144),(1153,981864992377716826),(1155,1008886590141939808),(1157,626472622208523650349258932396),(1159,1022571117394871315027036971067),(1161,8633945524040772264110),(1163,1035943925054292115),(1165,4169450593402942357552),(1167,1135006073687965820),(1169,1860030631871299598),(1172,94018647244934),(1176,309517351981630540618521722909),(1178,73450766910246507417059532),(1248,131953610063959),(1254,8634098644228005576842),(1299,1094495120471548102),(1300,4169319985712931749905),(1301,37782510941179012280967216),(1302,12322934001327489499206),(1303,827018908498896205596313862214),(1304,125359158403281),(1305,16644882646),(1306,3383583),(1307,2629919),(1308,2398346975798534291481),(1309,7121285486749288890523),(1310,190769629986872),(1311,157784281153584),(1312,76171477315281164759916679),(1313,1288079525166702614),(1314,9335151508814030446797),(1315,184172560187440),(1316,157784281120816),(1317,842270998598467723),(1318,8264979067335235330075),(1319,343046002946022601982329708066717163774130),(1320,8486484160886587252763),(1321,194065882890262),(1322,1121515067961434281),(1323,1139547611231617208),(1324,118207567044691),(1325,37782916774043986845720624),(1326,1058448728715903115),(1327,1026940026280878283),(1328,1117027414004408500),(1329,4464548965583463874585),(1330,8855139778499468304443),(1331,101167352135703),(1332,8412683683694915035271),(1333,15436791929),(1334,1288079525166702606),(1335,1094498968694874259),(1336,123615100291544634567647238),(1337,15436529785),(1338,16644882614),(1339,1094477525801844870),(1340,827009236169709322316370542671),(1341,968374535870169230),(1342,837771247731761298),(1343,118211527385238),(1344,17728061845900199520023829311194794167270469399274765645242393),(1345,1080959577744744497),(1346,708171223601909578370112487526),(1347,1445688469694529562),(1348,1139547611231568050),(1349,2398346971950243561486),(1350,851266649557827642),(1351,3121505),(1352,963850593868234838),(1353,9297875165764312416380),(1354,175934276116540),(1355,3514721),(1356,15436898511),(1357,176478126571600),(1358,3579078221848289452046),(1359,1441187618846318617),(1360,102816485294234),(1361,3383643),(1362,2892123),(1363,7121262966551994310710),(1364,2580767),(1365,3121499),(1366,1134987379708313724),(1367,1139536065151606984),(1368,1139536612692541596),(1369,1026944424327389391),(1370,986403780672577675),(1371,794830952076856124832513220634),(1372,136353267761230),(1373,1040432131183337622),(1374,4169450606599229603919),(1375,3416445),(1376,14315123807345938333762),(1377,16980418748),(1378,136351656951838),(1379,133606032556210),(1380,16309330098),(1381,1139516821147631770),(1382,73450176483814163774267526),(1383,7018307999974621793804271076630587),(1384,986391133402873998),(1385,986407080079843475),(1386,824241204979908742),(1387,842260551895662682),(1388,788217356300238987),(1389,842269348257251467),(1390,932341340804694166),(1392,136354475720800),(1393,1139547611231699122),(1394,3383631),(1395,2892111),(1396,3579064711052628901902),(1397,3416411),(1398,614076294750996169974489481358),(1399,1139547611231748312),(1400,2744607),(1401,2951834874649078087697),(1402,75264635291046463315312792),(1403,4422065477593258662771390460035211),(1404,990912328639307915),(1405,1134992872366907451),(1406,8486340029205837258813),(1407,8929061886975671803965),(1408,986394433816969373),(1409,2398328957551734079502),(1410,16309330130),(1411,972895731307430035),(1412,8560262142083443261511),(1413,1035923583082487942),(1414,16242098279),(1415,8486340030308973068315),(1416,1121502422705234089),(1417,16711983288),(1418,3481969),(1419,133605831155925),(1420,1135030266030686301),(1421,8634062630277010899082),(1422,8080642281020750913695),(1423,4612208486566060326968),(1424,102816753819802),(1425,2398346977999235465242),(1426,529893954154101045986321383558),(1427,128107534688406),(1428,5132048865247069985325532231336082),(1429,1053944579265749130),(1430,1026919682631098536),(1431,990912328639144095),(1432,73148720008353628869181578),(1433,8929210537655118815371),(1434,76473745663672971553325268),(1435,8929093428670369226921),(1436,981904030141407378),(1437,14020088508102268911676),(1438,8486470663288824971407),(1439,8486470663288824971398),(1440,1013428127551529110),(1441,1094495120404332698),(1442,13577366650333239574576),(1443,8412728729038447386839),(1444,7084252354570109820987),(1445,118211594215559),(1446,8412710711340798935190),(1447,69520355917831526730317998),(1448,60147454136610015368790030),(1449,1026944424662982860),(1450,968389382498336903),(1451,1121521666642092236),(1452,1116998273120706712),(1453,2398346977998698528794),(1454,5132051337498636936644635561001099),(1455,1026944424931451080),(1456,874060931337305936670510252112),(1457,136903694680169),(1458,136903694032953),(1459,616567893005251421378190950552),(1460,75264635363109006095352008),(1461,1715930838837313578),(1462,8966176069101918019757),(1463,8486326530506415587462),(1464,828762946549137542),(1465,1085492869623087313),(1466,9298280542513307254996),(1467,1094477526070509718),(1468,8412544060560386654376),(1469,1094477526070542490),(1470,869297544030929050),(1471,1950091627960090650),(1472,1121530462131003561),(1473,4169450606599229636687),(1474,1094495120471548054),(1475,119861331779735),(1476,1094498968963555482),(1477,1139544861244612796),(1478,1121530462063894697),(1479,309519165923766794971811274812),(1480,136905573990569),(1481,118211594494102),(1482,1589821252104241226),(1483,8154384215269987958920),(1484,1121530462130938039),(1485,104576695564622343550132250),(1486,6899902026121131114550),(1487,120410617782426),(1488,6973675491067398676618),(1489,1288077324264357913),(1490,1094498968359362743),(1491,32342160285471893740576790),(1492,626471110608410154864590667915),(1493,1292566082363932698),(1494,1121520016703504534),(1495,139104597278893),(1496,8634067138824709456076),(1497,1441220604597829661),(1498,3579064711052628934670),(1499,1094478076094660755),(1500,3394610782210705539094),(1501,34155733486843123370377230),(1502,13356005721448725102666),(1503,64986588856281901023961222),(1504,104576031414278396255133725),(1505,3579064711049407315990),(1506,3579064711049407315982),(1507,69521204589669852747317382),(1508,1288061931101593622),(1509,1040449725517127830),(1510,12765709902292852490266),(1511,190771777732696),(1512,3579082731499056414746),(1513,1049465169229701254),(1514,1099011914909311159),(1515,13577312604388663763017),(1516,8634067138824709456011),(1517,1589814654229102662),(1518,3579064711052628934726),(1519,1026942225773822109),(1520,9335151511563212128460),(1521,13577312604388730871887),(1522,601707171482019217629267410998),(1523,1121529913046163637),(1524,103366643761299),(1525,1288079523287638030),(1526,1035925232752582790),(1527,9298023808193931870364),(1528,9298023808193931911324),(1529,1094477526137757862),(1530,228704928890968),(1531,6899906535768877908119),(1532,827042477460455760500823244872),(1533,98416425255046),(1534,1139540462862344379),(1535,8966135548799832473746),(1536,1135041812513849533),(1537,69521315270132644193656966),(1538,1094498968963571890),(1539,118761685926023),(1540,1094498968963571893),(1541,73450582456316567458594962),(1542,8929066404873044705419),(1543,37783101309046965024546833),(1544,1040432681274695830),(1545,76473524289237686672859340),(1546,343044507442723926747875334920051576225823),(1547,1441187618846277661),(1548,968361341193633816),(1549,4612172457219889520669),(1550,14020088509751939129436),(1551,39881505382418138803281651981928185886),(1552,8486475169637500305608),(1553,1585329197751697487),(1554,130307229155533),(1555,601708682971479263127449272524),(1556,8486430125394151014583),(1557,1121523865061089449),(1558,9298280542513239957673),(1559,616567892894588977933727752392),(1560,1121520017039089872),(1561,76473561110659443088392348),(1562,8486331036855090684078),(1563,136355549855856),(1564,42041784876348427154792627861454028955),(1565,74960485190077466081837190),(1566,1121529913046130869),(1567,15369437304),(1568,37783212016548400826384464),(1570,74962366942651357987012755),(1571,1121530463808970968),(1572,1139547611231781084),(1573,4612231007314788229180),(1574,37783101295536166142435376),(1575,2434136767347830231678982132613144),(1576,1058469622188753101),(1577,1080992019110232231),(1578,623997044361407791257462669479),(1579,15369625702),(1580,9187577545776375971992),(1581,1121529911972389045),(1582,134706416558269),(1583,12765561280205473407007),(1584,8966104026352293486731),(1585,9187523502580444749975),(1586,9298276039463033012434),(1587,990912328303599755),(1588,75264118786712700272099528),(1589,184174707966032),(1590,3579082725451138416654),(1591,3579082724901046706193),(1592,104576695564619044209549341),(1593,599229175598864247485581377675),(1594,8744265641681048010800),(1595,1040450275608510671),(1596,9298140883638609731611),(1597,6789226074074862731402),(1598,1089992620221554834),(1599,14020088509751939129404),(1600,1288072926217846801),(1601,1121521666105204940),(1602,9335174031210079281335),(1603,131956831862896),(1604,126456723587136),(1605,981886983818403975),(1606,2312442300053332916468614301057042),(1607,4169401058206027431950),(1608,1032515441575152628765896966170),(1609,34156102444244244965580829),(1610,309520072064724675183499501597),(1611,7932924197847889428614),(1612,16242098350),(1613,2398346976348290105366),(1614,34156139369251542462447686),(1615,1139544860908806301),(1616,235),(1617,8264843975289668640829),(1618,118761685827607),(1619,1121523315305275561),(1620,37222603098597377640259602120770150536),(1621,1585329197751664719),(1622,8855450582408893153424),(1623,1121520016703463627),(1624,1878069771875745852),(1625,13577366650333239771216),(1626,1585335794821431325),(1627,4169432579004432842800),(1628,12765709898993713274909),(1629,118211594018951),(1630,1135043461982617789),(1631,136355548913776),(1632,12322934001327489499150),(1633,8412584591307564245127),(1634,73147133340642768407642226),(1635,12765628834750780817487),(1636,12766097217358431739983),(1637,68915892971992665942253714),(1638,579413066993516285054074077322),(1639,1135030266232520905),(1640,986391134678106271),(1641,972895731106177177),(1642,1139536064882999453),(1643,842269349062525062),(1644,8929206035155875692742),(1645,8966158070098450620623),(1646,6936818041062713081990),(1647,972895730301067417),(1648,1040450275608436886),(1649,846779545692659851),(1650,1139544311555875029),(1651,1139544311555596466),(1652,1139544311555612853),(1653,114857140170669537115316284),(1654,133055739748507),(1655,864790096045736000),(1656,9298276039460415529135),(1657,209463475404888),(1658,4612208489316651565116),(1659,117570471193471488694116358),(1660,9335115471767922434203),(1661,3579082725447916797974),(1662,9298140877039728304144),(1663,1058449279075721355),(1664,824256600088977543),(1665,777500098112323837167787278395),(1666,68917073739274662092333259),(1667,264946674421302464850604245006),(1668,262473513392650549699564290058),(1669,1040450275608092807),(1670,623997044361353740367232049351),(1671,972895730502123655),(1672,1121502422705299632),(1673,4612172460518827057181),(1674,8929061901822569136274),(1675,76171477315281164759933111),(1676,193528609906768),(1677,1040450275608289415),(1678,7084337941660231131200),(1679,864778549428609088),(1680,4361178634399294756335854894129287),(1681,8043618171438351753274),(1682,1441220604597854264),(1683,842274847292006575),(1684,1441220604597854256),(1685,995415378779332754),(1686,616559426170573550890861166671),(1687,6752256015937081335950),(1688,1089998668676251814),(1689,833262149740863630),(1690,1099011912359174291),(1691,7933045820878834753671),(1692,532370741000900062143799582873),(1693,968389380350853254),(1694,134156727500975),(1695,8855473103705027756171),(1696,9187577545778120958102),(1697,75264598406562216347639958),(1698,1080994218401956011),(1699,12322906976431257542726),(1700,12322906976431257542670),(1701,73450730012249808406995078),(1702,968370137823658119),(1703,475421868947870920659442024465),(1704,968374537145409671),(1705,8929210537655454359691),(1706,510083890325488161882828259462),(1707,1139547611231781052),(1708,9335151511563211866284),(1709,8633787863964255625246),(1710,69521167570066619963170950),(1711,65289927304997658451706002),(1712,6494042137350181625991),(1713,788223404620783751),(1714,9335115476167445512380),(1715,9187577558973266985127),(1716,1139516821147680944),(1717,7490215850328657715346),(1718,1139547610761617589),(1719,8892357587952868196564),(1720,126456052301854),(1721,117658348216350),(1722,12765628834750780792858),(1723,990912328639144093),(1724,4908912642396202648349303235002568),(1725,9187528014429429596364),(1726,9187347846252058771629),(1727,1121502422369714342),(1728,1121523865061171383),(1729,134704335896755),(1730,1049465171041706152),(1731,1080981022584717456),(1732,9298212923638247186507),(1733,1103483076057931942),(1734,9039854957905986379926),(1735,64986515114354246910296094),(1736,8597218685024632193230),(1737,8929233021562488823895),(1738,1139516820946280621),(1739,8929061902373466046630),(1740,5111783787408652626005326196048072),(1741,9298276039463032750258),(1742,6936818041062713122950),(1743,9298167934925336166493),(1744,8855364996965891448886),(1745,1008925627905581208),(1746,73146875099735434166681735),(1747,4612208486566060294173),(1748,18112759891526742782501747786997104674),(1749,76171514204247570341306537),(1750,7121262955002826727478),(1751,1139516820879220912),(1752,100949475365900790123339790),(1753,75264635309063060177035447),(1754,4868357726708844398926162876129310),(1755,8486470661086043488339),(1756,5050921698178590426483416756330647),(1757,37783101309046415268732945),(1758,101167351849095),(1759,37783101309056311812915229),(1760,75264635363083714307678375),(1761,1094475325906346131),(1762,9298239962829606625341),(1763,75264635363083714307678358),(1764,133605830836307),(1765,7121154843320854896670),(1766,76171514204269011489185972),(1767,1099011915244781735),(1768,1121523863249158325),(1769,8265069165717538734161),(1770,5111761502068839273150429872529462),(1771,133606837854408),(1772,12765628834200420999194),(1773,13355924648408021327914),(1774,8486484144393913065499),(1775,6715326496793754263686),(1776,1562817797959680060),(1777,37783211917454912755327005),(1778,66800641758581733673123996),(1779,968375087236792473),(1780,1139540463198101692),(1781,8412728729038313152669),(1782,465521978879489530049099808910),(1783,124806650757288),(1784,8412557571359201657000),(1785,1026919682631073959),(1786,8412526040113757872262),(1787,869297544769167533),(1788,1135041812513841332),(1789,8929151952371149840465),(1790,9150566931049000927325),(1791,15705333935),(1792,623997044361407791257462661287),(1793,66196621566123641020866714),(1794,19949416066653954139832326),(1795,1099011914909573335),(1796,1094495120471548039),(1797,1012654900665982928595003260938),(1798,990912328102273181),(1799,1058466323049701515),(1800,68915671624569631903293594),(1801,5050854819189338533401534304747599),(1802,1094477526137757831),(1803,68915671629080378624761991),(1804,8966171583096624423118),(1805,9335169527061367193780),(1806,136903225057464),(1807,75263934283211826116313222),(1808,623997043402050974995499638963),(1809,968375087236792467),(1810,1040432681274720431),(1811,8523364137141049614495),(1812,69823878640316744065187990),(1813,7121285486749288890539),(1814,599229175598796675348692066443),(1815,1121521114201645228),(1816,1139513522210095258),(1817,1094495120404078731),(1818,716155913233326104),(1819,1053941280395296874),(1820,279805582076014257052965920785),(1821,846779546028318867),(1822,8855419025868774957083),(1823,927840490828922958),(1824,828762948898177171),(1825,981870484633411611),(1826,10552519480646496935950),(1827,241),(1828,1139547611231748280),(1829,8265123242997524987979),(1830,1139516821147631786),(1831,1139544861982597307),(1832,16242229430),(1833,1008905284121591904),(1834,16644980918),(1835,711654509138894875),(1836,7896044219949998620695),(1837,963870386016215063),(1838,1035926881885814886),(1839,8966144560948835467414),(1840,1094502817254269129),(1841,1094495120404390089),(1842,1139544311555645621),(1843,1441187618913443865),(1844,827014676888993628745944915982),(1845,623996742166607659126263726214),(1846,1099011913835569335),(1847,972895731106341011),(1848,124806113878154),(1849,842273747645841542),(1850,122408351372412926619615298),(1851,13578388967448719925321),(1852,4612208489316584456252),(1853,123315045737123898500644930),(1854,8929174493463661822102),(1855,8043708243427744768027),(1856,157240296464410),(1857,1094498966614499475),(1858,12987070839973862924305),(1859,1121530463808970936),(1860,1121530462734844057),(1861,136354878455872),(1862,7896044218846057586715),(1863,14362787926),(1864,13577312602188029632529),(1865,86446460892362136071954458),(1866,63145348290970494991996903881989120026),(1867,1121529912375124149),(1868,8412728728488490205391),(1869,12765583798204147130397),(1870,11584825526706189361181),(1871,136351656935452),(1872,76472970648196653763477643),(1873,1139547611231649980),(1874,1950102071441309713),(1875,73450287285873046319087750),(1876,981871590655615111),(1877,950361788171845811),(1878,39881586512054135041752243399245398075),(1879,6899798441129537486876),(1880,8458542304514273450104985848602655),(1881,114852565058373786924490781),(1882,8080601748622762098766),(1883,138553901154359),(1884,1103507265045233832),(1885,869297544769151130),(1886,455617246170867498827846647839),(1887,76473745663674069051441309),(1888,6863008500583537827867),(1889,4612122917624860860447),(1890,1035941177416278155),(1891,355821206282387470),(1892,8633778838071021232156),(1893,1094478076094881946),(1894,8855491110951476633678),(1895,16242229462),(1896,136354878177310),(1897,1080962878159519856),(1898,1121522214183026840),(1899,9298212975316300472413),(1900,9335174027362057240764),(1901,1121529913448792245),(1902,911196412064095052748571549750),(1903,104576031436796394391986205),(1904,12359881541468409315402),(1905,1562817797959811164),(1906,1026919682966642856),(1907,15436529779),(1908,34156102417216046910119953),(1909,601707776203323071159241900200),(1910,1139535513248047272),(1911,136354073067610),(1912,9335151511563211907253),(1913,67706930236360894685839503),(1914,128658296430698),(1915,136355549462640),(1916,126456052252696),(1917,981883686357368922),(1918,126458468679770),(1919,63475689917244338323857497),(1920,136354878406714),(1921,7707939643711617683618049972248634),(1922,138553901891708),(1923,136355549724784),(1924,8929075414271926919334),(1925,63143441561285572802230976051382173755),(1926,133056343572544),(1927,626472924476817994559859818664),(1928,5132066197314019215469570044534936),(1929,76473745663669672883962008),(1930,8965959893569615552647),(1931,69521167673662056447795350),(1932,9298276039463033053394),(1933,9298140900131283918875),(1934,8855279415932480438384),(1935,1585335794821455960),(1936,1022435325195247754),(1937,972895731106586825),(1938,309519165923766788923356061713),(1939,16644980966),(1940,8929151952371149709393),(1941,131956831314032),(1942,133057014972528),(1943,133056343687246),(1944,133056612319338),(1945,5111783787408652625982233968566452),(1946,76473745663672971553079447),(1947,74961665925842512922214550),(1948,1040450275608436759),(1949,626472924070831977511016300697),(1950,10552519480646496935958),(1951,15436914809),(1952,128658297241706),(1953,2810206992181446113000199807288582006088392850),(1954,8855401009271242760281),(1956,131956832125040),(1957,126458199769116),(1958,136354878668890),(1959,8966104026349407748235),(1960,136355146186855),(1961,824252750724522122),(1962,8633724813569472438288),(1963,138553901154425),(1964,599235522865317664702025842832),(1965,6494042137350181625995),(1966,118761684787223),(1967,1080980472493310064),(1968,954879131560116373),(1969,856730678146176996341057290266),(1970,126456319918135),(1971,126456320933946),(1972,69291121041790809157195973726378098714),(1973,5111761502069282085085689812615227),(1974,5111523784332404990503234255970333),(1976,136355146809450),(1977,12765561280206010277919),(1978,136354878570574),(1979,3394610782212584628246),(1980,569517707998561919610821795994),(1981,126458468417626),(1982,10588913034053053702170),(1983,282280554095039643588122443799),(1984,326709956706777189055988631770224998973499),(1985,104881067035475740862144538),(1986,104881066652667023689203735),(1987,10671497359),(1988,123157516968032),(1989,337598992447945128059118529283787059585055),(1990,16644882625),(1991,126458870571104),(1992,119858982084698),(1993,136355214213210),(1994,138554236698745),(1995,337600487951456738347217328733921949139003),(1997,4665501443627175622582530433343645)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2456446 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3be46ea832d163d 0x2da40e781d30d6e 0xd542bc85bf1ed6 0x1ba44aa464f8f2a) (w 0x72432746519412 0x8e40488f431c8e 0x193e650869106aa 0x193c37ec37b1911)) (q (w 0x1a441aa80911e86 0x1adc6f08f728c9f 0x36d46348b690966 0x25263ca85790b7e) (w 0xd6c7b982cf1b91 0x21240ad87451546 0x27e678588d310a6 0x2a8c3a288490d39))) (q (q (w 0x2b3c0ad869d8fde 0x3344214adf91c2 0x145c2f286b51887 0x2b7e5c78ade9913) (w 0x237c0ad869d1ee5 0x27e464484b315be 0x15e407489490b56 0x1e543488e4706aa)) (q (w 0x2da234ec64f0472 0x16fc72b8c690f0a 0x3dda3c2c7950af2 0x2c9c6c880ed0966) (w 0x1a76650869c9293 0x27e63248ee31ae9 0x1adc4fc8ca11311 0x56c2d589490e16)))) (q (q (q (w 0x25ec4c588cf115e 0x193c34e837b0706 0x8e472385790f2a 0x2a0c694464f8d22) (w 0x19ec0e28509038a 0x2a5c2ae842b0ca2 0x212442887b11546 0x15e435b871b10a6)) (q (w 0xac443945098966 0x391c2848b688d3b 0x13bc2db83db0472 0x333c7cd863f1842) (w 0x1bf4348864f0b76 0x333c2dd86911f36 0x75c44745098c9e 0x1724742812710d2))) (q (q (w 0x1dcc3fb8d251486 0xdec0ad8841156e 0x26ac4da897b11a6 0x34b426d46fd8af2) (w 0x1bbc27e8f8109ca 0x13961a48de689b7 0x16ec37e8ca109b5 0x391c11c864f0a12)) (q (w 0x1e545b444db8af2 0x2cec5558d749293 0x2ade54b8c229557 0x1adc56fc71b10a2) (w 0x262c4c089490af2 0x333c348823909b6 0x193c2dd85090dfa 0x1fd461144db9c8e))))) (q (q (q (q (w 0x3dcc696caa316d3 0x30842bc84b31b6b 0x2604723898b199e 0x1bf426d837b119e) (w 0x1a4432785bb0a12 0x14260ea84db9c8e 0x136c28481c70b75 0x193e3ce8eb08a13)) (q (w 0x1bf638586010d59 0xdfa6adcd5b11c1 0x1c3c35686af0696 0x7842df4dc99732) (w 0x22aa6eac795185e 0x3ddc43f8a4f01e6 0x79c2598d83114a 0x16fc3c28c210706))) (q (q (w 0x375428483550af2 0x391c11c84db0d22 0x3a123c2c4db03c2 0x3b34434879316c2) (w 0x384a5b0c9ab136a 0x238446c8dcb1ab6 0x1c5c7aa88769bc3 0x2a8c3bd88491902)) (q (w 0x37840ad8f730fde 0x12cc65081dd16c2 0x2d864a486b71842 0x21826f0cf8913cd) (w 0x333c5b04de78dd2 0x142434887850b76 0x8e426d8e470af2 0x142637e851489b7)))) (q (q (q (w 0x1c4c4a58c530641 0x360c58f832b0dd2 0x16fc4a48c690d6e 0xdec72383550af2) (w 0x136c34889d712fe 0x17e449146fd8472 0x34a462687858f4e 0x21b403d82b1091e)) (q (w 0x1bf40e481df11ae 0x25fc72389db1352 0x1bf626d869113ae 0x1fdc55f8ca106ad) (w 0x274424585790b96 0x136c4ed89a90dfa 0x390c75246fd9c8e 0x1c6c46b886d10a6))) (q (q (w 0x22dc1c181d503d2 0x1adc0f089a90af2 0x391c26d86911baa 0x299a491c2390dfa) (w 0x1dec4a581b5068a 0x21b440086e900f6 0x71c0ee85cb11ae 0x16ec2bc8c211b06)) (q (w 0x276c4d489d10916 0x391c4a484db13ae 0x8e437e8ccf0d22 0x239a11cc92306aa) (w 0x136e07681171eee 0x1ca37ec65918bd 0x146c1fe89239aa2 0x1ba4167895d09b6)))))) (q (q (q (q (q (w 0x1a6c3f7874506b6 0x31e457d8c210966 0x27842bc85bf118a 0x8e43488a111322) (w 0x284436d8a2489b7 0x2d86374895c94cf 0x28441aa80911e86 0x38e2626c2390d22)) (q (w 0x239c0ef887d0562 0x27844dd84db189a 0x28447238a1f1322 0x2d8226dc2390d22) (w 0x239a5b0ca111f36 0x122c2598b611096 0x16ec66789f11842 0x27842bc84db1097))) (q (q (w 0x391c11c8a1f1376 0x320443e44db8d22 0x7540f4877b11ce 0x3084259869b0fde) (w 0x15e42df88c518f2 0x8e40f089e11376 0x1a44425869109b6 0x391c50f89e10af2)) (q (w 0x174411cc2391376 0x212e79f8a0289b7 0x3e025b0c6911f19 0x21045fa44df89be) (w 0x263c4f788e51083 0x26ac6798f0a97eb 0x15362a689ea989b 0x3ab2204c40913a1)))) (q (q (q (w 0x2540394c79838a 0x70c0748f9699e7 0x3a463284b31e9a 0x21044694dd58aae) (w 0x13d40e185569083 0x3e3c1aa86189c27 0x147c2bc8e1317ea 0x16ec2bc8dd51f26)) (q (w 0x136c11c84f5199e 0x391c62646198d22 0x45c54a8dc697eb 0x1adc40086510f62) (w 0x1bbc67a85c9066a 0x1a642bc807306f6 0xcd44c44c4d8a3e 0x1a647238c79189a))) (q (q (w 0x1a445fa86ef0b76 0x8e428f84db0c32 0x391c20443358af2 0x147c2bc8bf5066a) (w 0x25ea19ac23909b6 0x10264d589a91082 0x137a30cccc711bd 0x13f419a84091c8e)) (q (w 0x136c28f86990af2 0x67453d43358472 0xcd665083348813 0x1fbc3bd81dd1d25) (w 0x71c46c815b18be 0x26ac4f4842b0af2 0x155a26fc5bb13a2 0xcd466784f503b2))))) (q (q (q (q (w 0x210611c84db0b76 0x255c37486911415 0x19244878b3a97eb 0x2afc039867f0ca2) (w 0x122c2e387f50fee 0xafc2f5490f97ea 0xdcc07989471a22 0x1dec3a28eb10362)) (q (w 0x56c2e488010fee 0x147c2bc888f11a6 0x3b4c0d38b10857f 0xa9c5a245eb8746) (w 0x69c5888d111c6e 0x122c2e387fb162a 0xcc1d18c3d0bd6 0x243c03983450af2))) (q (q (w 0x15e40e382bf1c8e 0x151c26f85bb0a3e 0x391c54089da857f 0x27640e388d70b92) (w 0x151c15f89a91126 0x147c2bc84df1082 0xcd411c84db0b76 0x26a424589da857f)) (q (w 0xafe65082be866b 0x2ef226fcacf1425 0x2f3c62f45eb8856 0x21040e188e69083) (w 0x27c44dd8a190856 0x155c5128f9513c2 0x333c2dd851f0af2 0x136c15f823909ea)))) (q (q (q (w 0x1ab43818696921f 0x19c411080e9054e 0x10ac2ae84b30d0a 0x2a8c4f089bb1432) (w 0x15e428f85c90fea 0x4bc27084be8443 0x257407687db065a 0x6453d851d0e7a)) (q (w 0x2eec516807907c2 0x239c2598221143e 0x57c0ad815d0aba 0x28647b1842b0286) (w 0x269448e869909fa 0x20043b389e11376 0x17243fa8aa315ca 0x15e428f85471146))) (q (q (w 0x119c4c8890f1942 0x27c427a85b70896 0x136c11c8a071462 0x21044734221857e) (w 0x28642158579038e 0x138628f89bb13c2 0x884270867b127d 0xafc26d85bb13e2)) (q (w 0x45c5ff42218472 0x230a11cc0910a2e 0xafe57e83790db6 0x136e53a83550bfe) (w 0x1fb426d8d4f10c9 0x2b640a18f4d0abe 0x146c1f083f31876 0x12cc53a8073022e))))))) (q (q (q (q (q (q (w 0x74c34880e90472 0x29d2270c09106aa 0x243e03986978cfe 0x2ac4557857909c1) (w 0x138611083550b62 0x24fe4d48f7711a5 0x136e3f680ed09b5 0x2e9a503cf511411)) (q (w 0x281c7a68d7509b6 0x3dd47688e431d16 0x16c42bc84e10d22 0xfcc53444db8442) (w 0x3a7c0638f7089c3 0x146a063caa31dde 0x3de408b81891d8a 0x146c03c8b509503))) (q (q (w 0x281c08b84090856 0x10267a6857914ea 0x3a7c7b88c9315c1 0x324c4c54acf9dee) (w 0x22ca5a8c989115e 0x2f3e4d589a91d36 0x16e41e98a8114e9 0x88434880e919ca)) (q (w 0x16e604884db06aa 0x3bdc7b8869315c1 0x16e42048f748d27 0x1a4407482390966) (w 0x1bec00b423986aa 0x145c02284b3000a 0x346c405810b11f6 0x3dd455c86df111e)))) (q (q (q (w 0x234c4da837914c6 0x23e44bd89b91166 0x13f44d589ad1326 0xde47c540058d32) (w 0x5e4c088b911b2 0x22f450b843b1135 0x4b43fa8aa31aea 0xde437d83b68813)) (q (w 0x1fd461188bf143a 0x2f443f78aa30f62 0x42c28b84b30abe 0x2b3c00b8b510812) (w 0x3bba002c0051cae 0x33ec54b80ed0bfe 0xde4721848b1846 0x22dc4e888d713b6))) (q (q (w 0x391c00289a912fe 0x1611c84db0af2 0x145c5ff80cd0d69 0x335479c8ba6802f) (w 0x27944d589e911b2 0x3ce466a44098af2 0x10ee2bc89af127e 0x3d7a2dccf730c31)) (q (w 0x4b4611810b19c2 0x1a4c2dc8aa30fea 0x24d425984090876 0x15e411085b50b66) (w 0x279c5168a0a825b 0x1f341f08a2f0db6 0x35d407687eb0a36 0x281c0ad842b174e))))) (q (q (q (q (w 0x15e40968f751da2 0x391c002823909b6 0x1b6c34889d6800b 0x16002812d93be) (w 0x1fb4440810b0bfd 0x2b141bc8d7514c6 0x229446788e511be 0x328400242399cae)) (q (w 0xafe1aa82be800b 0x343a204c3d30d49 0x37fc571443b8232 0x1fbc3a2835b059e) (w 0x2d9a26dc0731aea 0x3a46dc86af0636 0x295c557861f164e 0x16e6361870b0f2a))) (q (q (w 0xd42301c1170c05 0x30cc28d8309020a 0x29f457180d90c02 0x2e443858a570c06) (w 0x1aba082c0910d86 0x4140748a8114fa 0x41652b86c30122 0x2b8c30081350a35)) (q (w 0x13340f7834914fa 0x1b0c3858a570a12 0x142dc8409020a 0x2522082c3550442) (w 0x102436181051c8e 0x41611080050b72 0x364435784cd1085 0x335430f8b2701d2)))) (q (q (q (w 0x1e5452b8355020a 0x88400286c30e16 0x4165b080059942 0x18041ef84ef0a29) (w 0x355c07484670c3e 0xd2c6f78eed0946 0x1e543858b911b92 0x1408286c314ae)) (q (w 0x2aba002c22106aa 0x31c3fa41058a7a 0x279a063cab90b92 0x27bc36d80730cfe) (w 0x14f655881048947 0xd5411080050946 0x180e54b85fe8c03 0x22cc1bc86198b92))) (q (q (w 0xe82349c97b1cfe 0x2a8c33f8a071992 0x72c3c985c70fea 0x1c021d0c10b0a3e) (w 0x39146ba807d121a 0x1fd41e5877b1546 0x17245e882391002 0x1a6427e83a11cae)) (q (w 0x42c349831506aa 0x262a063c51f018e 0x31c039423994ca 0x155c72385790c02) (w 0x88429e84f50812 0x31e650800506aa 0x3044193822b0101 0xcac197894b0216)))))) (q (q (q (q (q (w 0x200403987b1076e 0x22dc4ed83790b92 0x31c4ef897f13a2 0x15e429e84090aae) (w 0x13d428f822106aa 0x128a040ce47000a 0x31e11080810b62 0x1cd410f81f70c75)) (q (w 0x1f0c0af815d0f66 0x2fe46ba83c70032 0x2b945518855145a 0x122c5dd85c70fea) (w 0x2ae477b85f50856 0x3b420aeca751ee2 0x4ec215802d1082 0x190c039867f140e))) (q (q (w 0x100420f841302ba 0x1a642bc84fd0aae 0x1ff20aec4f50a3e 0x2c144fb84b30856) (w 0x15e40ae8545135e 0x16c472380050a3e 0x31c11080810b6a 0x3b44016807282bb)) (q (w 0x1fd42598aa31ee6 0x122c08c85c7169a 0x29d461b8f750276 0xf5c20f84130cee) (w 0x13d428f85790aae 0x151433b884a805b 0x14063815d005a 0x2042da85b11c8e)))) (q (q (q (w 0xb65b0812d0442 0x27a445c815109b5 0x1ab2040c53f1356 0x3a4328863f1992) (w 0x15747648bce818f 0x3a435684b30d36 0x1fd455180730cfe 0xdcc040851f0b92)) (q (w 0x14fc36184f51866 0x15e41108005005a 0x4b60a884288103 0x19fc0748f351b8d) (w 0xcb44a58e4700e6 0x20043d883b70656 0x147c2bc897f0b92 0x1b0c27a8c3306e6))) (q (q (w 0x27442a388930442 0x14016853f0102 0x3cd4193894a82bb 0x90c4eb80e90dd2) (w 0x3bec1a68e490c42 0x5747238ef1074a 0x14fc27a8c330102 0x88401686c3000a)) (q (w 0x157451e89848103 0xcac2158373074e 0x2c4c4fb8ac30966 0x33544ea89af160a) (w 0x150c11085790102 0x166508005005a 0xb65ea82e30d0d 0x215463285d90bd5))))) (q (q (q (q (w 0x3c0c5c788490966 0x22b44af89710712 0x2064b1896f12ee 0x16ec0aec67f0599) (w 0x33c4016415f8b7e 0x2040af80e914ea 0xb62bc80051c8e 0x14dc28a86091841)) (q (w 0x16fc01684ef107a 0x1492016cca10b76 0x16ec2df82cd0cfe 0x375a016c02d13be) (w 0x29d2040c5bb0b7e 0xb6016815f0062 0x2572018c14b0fa5 0x32e446942219d6e))) (q (q (w 0x32e446f432d9166 0x1574196842b117a 0x257c60a88cc865b 0x123c792432f92c6) (w 0x257c4b88863069b 0x258c4b78977115a 0x45c5668ad48743 0x321c3248650874f)) (q (w 0x354411084138e2e 0x146c55183fd1092 0x164c0a181b90abe 0x8d21d0c1d30742) (w 0x84c152862918c6 0x146c1b583b30512 0x60c1fe805700ba 0xe8419785931d52)))) (q (q (q (w 0x12cc29f89490d6e 0x1aa436382cd18d2 0x31a4266853f1292 0x6c40908da6865f) (w 0x7940e9889311ae 0x50c0ca834d10da 0x214c3bd876f0b26 0x27644ed8eb30712)) (q (w 0x27844b388b712fe 0x1b1c354832f1352 0x57c4a48c690d6e 0x14fc2df80050af2) (w 0x48604085bb005a 0x57e55188490825 0x3db4473432d865a 0x26ec4628a19143e))) (q (q (w 0x12cc5278f7b065a 0x252463486b70d52 0x4840ea81e902ba 0x14fc2df85790102) (w 0xb32016c5bb005a 0x16fc2dd802d0cf6 0xb7c12d8846805b 0x4867378d5e8103)) (q (w 0xdb20aec4e9096d 0x6ca040c36f0102 0x4645bb42cd9efa 0x5a40ff42df845e) (w 0xcb6322813300ba 0x2062197c48b1425 0x7fc1b543a1956e 0x13a40ae8a7702d2)))))))) (q (q (q (q (q (q (q (w 0x11e4215832e82bb 0x15344f8432f88f6 0x38bc11483208827 0x5a447d442985c6) (w 0x290453a44a382da 0x1a440748f0102ba 0x29d225bc005005a 0x136e074882317aa)) (q (w 0x3c0426d84b700e5 0x353225bc0050d22 0xc6c59344db82ca 0x1abc387870b14fa) (w 0x2a8c42487170d6e 0x322425984cd0aba 0x14962bc853f0b56 0x215451685fb0bd5))) (q (q (w 0x15e461187f515ca 0x25c44b1896f0856 0x1924292896912ee 0x25dc4b8896d0856) (w 0x3a44b5896312de 0x50c0af855e8a4b 0x2d9c35b86a906da 0xfcc6038a690966)) (q (w 0x69c3ca80e902ba 0x1e542d585af0af2 0x149403982210a7e 0x391c34884b7000a) (w 0x335c5bd415f805a 0x29bc1968683033e 0x16ac0af80e90876 0x12dc292853f0f2a)))) (q (q (q (w 0xb47238691000a 0x5720afc02d03c2 0xdba29bc4db034e 0x1c5c0a188490e66) (w 0x14f6324842b13f2 0x2a8c6f087f51955 0x2cfa063c51f018e 0xee44c0454d8236)) (q (w 0x5412b82731846 0x944025847f0a9a 0x18e425983cb0182 0x1ec442a8a97171e) (w 0x214c424885106e6 0x27e438b853d0286 0x321c32480c70d6e 0x151c32882210856))) (q (q (w 0x15746968c868183 0x12cc6f086510856 0x333c29b80c11842 0x14292815f0c7e) (w 0xb47238691096e 0xdc2060c0730af2 0x3544196819f19ae 0x29bc03980c785c6)) (q (w 0x391c25b85250182 0x1a440748005005a 0x2c440ce80808183 0xf6c06080730722) (w 0x14292815f0b6e 0x3a441e8e47005a 0x31a040c4b70d22 0x275c0168f9114de))))) (q (q (q (q (w 0x3a4002808112ce 0x19ec040892d0d22 0x13d4610402d80e6 0x1a447b2408189de) (w 0x2c0a060c0051282 0x29d2063c07b0562 0x14fc2dc415f8cee 0x12de77981c0833f)) (q (w 0x2362122c24504c5 0x27a44f5886f1dd2 0x7ba27ac9d11172 0x25242a38b87096e) (w 0x3a467286ad1872 0x1b0c06086750cfe 0xb4487819f0812 0x37bc787452580e6))) (q (q (w 0x149665085248a6f 0x2abc754811b164d 0x13bc284453d83aa 0x14f42048c331292) (w 0xd3c04b814117d2 0x295c3858b910696 0x393c56184671906 0x3042928e470726)) (q (w 0xd3e016890f0d86 0x3a45b38135164d 0x320c385861f1d7e 0x119e361839d1586) (w 0x1594284c03300e5 0x2b0c66a85b508ce 0x6740a04467873a 0x2e34233834b012e)))) (q (q (q (w 0x9ec5618cd51d7e 0x16d42d985b1073a 0x30448786c3069e 0x1a447804097805a) (w 0x24a213dc0050183 0x41409986450876 0x2f542f98823155e 0x25c016850914de)) (q (w 0x34e45ac410584f6 0x38c13681831c2a 0x208c099864500ba 0x19d43538a6f17aa) (w 0x4cc02e864481c7 0x354441187e304db 0x1a44074868317aa 0x9ec07182e309fa))) (q (q (w 0x182459f40e3812e 0x133407f8a6f0862 0x38c004800d188a 0xcb2071c097020a) (w 0xb8c071839d1246 0x328404b802d04f6 0x3fe1cd8b6c81c7 0x38e04b805901c5)) (q (w 0x147c3d88a9514ad 0xdcc2ae87fd0fde 0x2043568c330966 0x15e4204869101d2) (w 0x25bc215895f0d86 0x67c4b4896312ce 0x416002802d01c6 0x2c9c074831b15c5)))))) (q (q (q (q (q (w 0x320c52b870b0c3e 0x25c08285b519aa 0x25ac01680e30d86 0x37ba002cca1000a) (w 0x9b41cb839b0852 0x133464282df0406 0xc8a082c6c31cda 0x38bc52b819f970e)) (q (w 0x39b408280e901fe 0x3fe3618c8505c6 0x371c33f830b1e69 0x141a28e4700e6) (w 0x25c07186c301fe 0x2046bc4005805a 0x23da016c0051842 0x7fa04bc5ab1bd6))) (q (q (w 0x38e1948d510222 0x2c8a023c04711c9 0x3044194832b059e 0x129c63440ff845a) (w 0x15e44f684b31862 0x52c5e08edf0ac6 0x2c344ee89b70856 0x2bfa082cf27141a)) (q (w 0xcac62e83b706da 0x2c9c06a87610e16 0x13bc0168ced09ae 0xf846a384830bae) (w 0x277429f851b0a2e 0x19d450d427b936e 0xcb62c08c2305bf 0x1cc196827b13d9)))) (q (q (q (w 0x1f343fa81b101da 0x1fac55187b10ef6 0x2c3479381050fde 0x52c506818b1ca2) (w 0xb2082c9b713ba 0x19d449d402d96be 0x396c07b88ca84f7 0xcb60e488ae81ef)) (q (w 0x3baa0cfc19f0d65 0x31c21a7c50d0d8e 0x1b145c8440995d6 0x44c1ff803e8853) (w 0xe0c4b6403f822e 0x39a44e343ff9176 0x23fc2eb44318856 0x20fc5548bea88cf))) (q (q (w 0x26f445a88d512ca 0x36345cc44ef939e 0x1ec0da4525868a 0x153633f893a8a7b) (w 0x159618a86911ca1 0x1c6a2d7cd9d12e5 0x96c14945b38712 0x16de3bd853c8b6b)) (q (w 0x1c3a2dccf5d08f1 0x15fc4ee43138626 0x1ec1588a8a8bb3 0x25e2ce80968bf7) (w 0x180629685310f7d 0xd42304c7b11ccd 0x10942b94351861a 0x285433d893a8c77))))) (q (q (q (q (w 0x29b451b8d248c87 0x1a4e2cd8c308d0f 0x1a964ff8aaf1b31 0x32da353c68100e5) (w 0x3b3a359c32b0c26 0x362c38747018cfa 0x2cdc3144717867e 0x119c6008e1d0726)) (q (w 0x1cce5cc8d81068a 0x344466282990e2d 0xd143b0827b0e66 0x3b3c29f8b9909e2) (w 0x364449d856512b2 0x1a9c2b289591b02 0x1cce2a68ecf0a7e 0x30c462e8d410d49))) (q (q (w 0x146c1f084790906 0x26dc13d81b501da 0x1534767853f0d4e 0xedc3d38ae5146a) (w 0xdcc399898d11c6 0x2b443c47b38656 0x146c1fe841100f6 0xa94115831d177e)) (q (w 0xa1414687b300f2 0xd1c1a4878f0512 0x1a9c4db88e3067e 0x1cc2a68ecf0a7e) (w 0x2e82146c56512b2 0x32bc2a8839d18ce 0xf7c26b84fb0642 0x13c46fc862918a6)))) (q (q (q (w 0x31746c8841b0ec2 0x1c3c38984670622 0x25644ff8073051a 0x14fc353827b0aca) (w 0x3592146c54d1d9e 0x387412483df08ca 0x16bc03947b393fe 0x1c6c429877b1792)) (q (w 0x167451188c10712 0x10540768cd90b36 0x1a94676843b164e 0x13c43d98c310af2) (w 0x1c3c38986b71b22 0x238c13d856512b2 0x1534767853f0d4e 0x16be1468733131a))) (q (q (w 0x25cc3d38a351791 0x288c2c988c11766 0xc6c66c8b8b0b3a 0x2c9c20a8ced01da) (w 0xa343538d910e0a 0x25642d7833f0656 0x1ccc4c688e30aca 0x3b3c29f86a507aa)) (q (w 0x190a146c27b0a9a 0x166c2d888c1020a 0x1a9c4ff828d027e 0x238c2a68ecf0a7e) (w 0x31a082c733131a 0x12a453f887901da 0xeec3c28cb6851b 0x129443c807b0562))))))) (q (q (q (q (q (q (w 0xa346348c2f09e2 0xcac0828c310906 0x3b3c399898d0b5e 0x1a9c4db854d141a) (w 0x9ec50d89ff11c6 0x135c0bd8d14820b 0x3de41fe80d30056 0x29fc61784f11566)) (q (w 0x145c28d827b13fe 0x4142b28959022e 0x291a146cecf0a7e 0x1c4c1588a790656) (w 0x263443c8dfb136e 0x7540e98b41164e 0xa3461886a519da 0x3b3c29f81170a2e))) (q (q (w 0x15944ac827b1436 0xbca082c54d020a 0xfec308427b896a 0x3c9a146c621194e) (w 0x3c9a082c1050d22 0x1d0c2ff42f38cfe 0x305c51b81b287f7 0xb6c71144a98292)) (q (w 0x12d60888b0685b7 0x1ffc2158c0313b9 0x1e40418087191e 0x4144f6856512b2) (w 0x1c4056454d936e 0xd1c5df8a7b03de 0x2cfc3b080d3068a 0x99427d40718222)))) (q (q (q (w 0x7402082a5068e 0x1c43ff806b015a 0x76082856512b2 0x3454152834708a1) (w 0x4641158d51064e 0x153400e806b8012 0x147c2a38c830a86 0x762b2895913fe)) (q (w 0xa94056831d177d 0xd243c7825d00d2 0x15944ac806b067e 0x31742b9407193fe) (w 0x32a402a80531a22 0x336408b810b015a 0x105459384f10842 0x1c4c3878d910c52))) (q (q (w 0x4142b2895900e2 0x13ec13282a48843 0x256421083470446 0x1bc0f744218aca) (w 0x2efc53d878f015a 0xd1419f83470692 0x44428b876101a6 0x27fc03584210ffe)) (q (w 0x1ae082856512b2 0x44428b80d50651 0x9404182a30ffe 0x3cb450a801d00d6) (w 0x19fc33a867b0d02 0x3b3a00ec56512b2 0x1ae27e80258d22 0x20942e584570d19))))) (q (q (q (q (w 0x172a228c4910fea 0x2aa2a6c4850afa 0x1bc2da45af892e 0x5144b988c10732) (w 0x115c56087bf19ee 0x27f42e5868d0c8e 0x4144f689151342 0x1a044db406f856a)) (q (w 0x21e403781458916 0x1d4c54b81b30b5e 0x3c40928a35162a 0x227c3d387ad0f5e) (w 0xd241dd8b030f1e 0x15944ac832b067e 0x286a037c10513da 0x49608289ed028a))) (q (q (w 0x2c542288da90d19 0x1ddc51a83310666 0x5160da8b031516 0x5140938b63196d) (w 0x147c48a89a113fa 0xbcc037810513da 0x238c0398e471436 0x4960398e47024a)) (q (w 0x18a41ef84f10e21 0x26dc28b851b07de 0x2e407d801b08f2 0x28d457281b50366) (w 0xf44225849108a2 0x1f843f28c110eba 0x49444f85350216 0x26844fe89ff00de)))) (q (q (q (w 0x4144f6856512b2 0x1ac4e588e30a3e 0x391c17986ef1436 0x36543c7401b80e6) (w 0xc8c700830700df 0xd1403983271822 0x3b3a05cc56512b2 0xa646bf40fb8cfe)) (q (w 0x1cc18883071a22 0x4962b28959131a 0x1c34092806f0b2d 0x1a4476785430c52) (w 0x26341a2868500e6 0x1e3a037c56512b2 0x1cc6ca8d6909f6 0x3642092c56512b2))) (q (q (w 0x33140928df90d02 0x2e641a280730222 0x4962b289591b02 0x1cc19382230171) (w 0x2e62b28959068a 0x2e4039867f0249 0x2e62b289591732 0x1c5c18882991a21)) (q (w 0x2e6434280730172 0x3ec2b28959131a 0x3d6c0f640b980e6 0x45c08c8bfb06c2) (w 0xc9c19081370722 0xae427d8b111d9e 0x2e403786910446 0x25644c68073068a)))))) (q (q (q (q (q (w 0x1cc17981050aca 0x1ffa037c07305be 0x4ac2e640b98222 0x31c3a987f50156) (w 0x26dc3bb8a350562 0x24c0da88791e52 0x4144f680790106 0x1ec00d412580de)) (q (w 0x4ae471806f0562 0x38742a8845b0955 0x27fc0ad89dd003a 0x14f443c8bc30286) (w 0x122c2e688010ef6 0x1a044db86751436 0x3b3c08b80ed11c6 0x27b42b289590cfe))) (q (q (w 0x2fdc152401d820a 0x744b9826507a3 0x1ffc0928bc30286 0x42c44f81190222) (w 0x19fc767811711c6 0x122c076856512b2 0x4144f68681136e 0xf4200ec6751436)) (q (w 0x10821e8c26502fe 0x4ac31488791c3a 0x13c466c83d109f6 0x1c4c3878d910a26) (w 0x7428f85310a5a 0x1ffc0928681136e 0x46408888e3113e 0x27b407681170216)))) (q (q (q (w 0x256433f8ecf020a 0x7633a8a1b0aca 0x19d417683071acd 0x19fc00e8323064e) (w 0x496006856512b2 0x9a4700817f1d41 0x19d44ff81250d02 0x88c33f8ecf0646)) (q (w 0x256400e83270456 0x3302092c00d0aca 0x1d8469d412b95e2 0xc9c115812503fa) (w 0x256433f8ecf003a 0xa64193401d8aca 0x10862b28959024b 0x2564210811701f5))) (q (q (w 0x2e2210c01d0aca 0x256405cc0fb0232 0x2cc01b44518aca 0x1854105873b0e92) (w 0xbd4199807f04fe 0x6d429e868d0d1e 0x1d9c58a83b90776 0x20043fd87b10ef6)) (q (w 0xde2458bc30b9a 0x230403383130351 0x6c41b9818f0286 0x1ec43bd878f0772) (w 0x21e44178579056a 0x91c03d868f01ca 0x14c438981450c26 0x122c01b851f0a5a))))) (q (q (q (q (w 0xa9c48a89a113fa 0x27b403788e3003a 0x227c02289b7020a 0x1a0422880fb0216) (w 0x15944ac842101da 0x286a01bc67f141a 0x7201bc0371c8e 0x15944ac8037024a)) (q (w 0xc6473e8d3a803b 0xcfc17680090636 0x3ec2b28959003a 0x256405c8328806f) (w 0x2c9c31440b38aca 0x1cb414881a88173 0x238c46086fd0af2 0x277453d8c930856))) (q (q (w 0x34c0648a150916 0x19ec15189b71806 0x19d450d86811a76 0x8ac18e81fd1d9e) (w 0x1e3c01b80b3045a 0x256400e8347067e 0x25cc08289ed0aca 0x286c64989dc806f)) (q (w 0x1a043fc89b71806 0x4144f6856512b2 0x230433d8a151d9e 0xd1c19f878f0756) (w 0x7f400e856512b2 0x8b4115831d0632 0x15944ac803712e6 0x34ec7674037803a)))) (q (q (q (w 0xbb433f8e7d0012 0xcfc01b80b30636 0xde2b28959003a 0x21e2064c7090775) (w 0xa9c1588ded010e 0x1a044db848b0192 0x38ec33a87ff1436 0xcac01b825b0736)) (q (w 0x741a3833f0f1e 0x4144f6856512b2 0x9a4767403780de 0x5fc18d86810cfe) (w 0x27fc1cd8ea106d6 0x1e3c12e800d000e 0x256400e8347067e 0x29fc25540e58aca))) (q (q (w 0xa941498465063a 0x21e4041806900e2 0x122c06482a70562 0x27b419586751436) (w 0xdc12e806f020a 0x741a3833f0f1e 0x3b3c4db856512b2 0x6ca064c6810cfe)) (q (w 0x23c47181258292 0x132c0f7414580f2 0x26dc1348c230af2 0x27b41da856512b2) (w 0x1a04767806f020a 0xa9433a831d1436 0x28d454b81450cfe 0xedc46087a70f5e))))))))) (q (q (q (q (q (q (q (q (w 0x3241b982890756 0x3412e80e512e6 0x1e3c1958037000e 0x741a48347067e) (w 0xde037856512b2 0x29c0528a7b0035 0x6540cc814300ca 0x18043c8874f01be)) (q (w 0x2a5c38e85cb08a6 0x1ea43d7876b157e 0x2ecc298852d163e 0x27f41c482f70b22) (w 0x27b42b289591342 0x3ca200dc06f020a 0x1c2052c0a30d02 0x120c0528879056a))) (q (q (w 0x19fc767810513da 0x741a3833f0f1e 0x6a2038c56512b2 0x130415280e70512) (w 0x3428d8515063a 0x2960b7806d04ba 0x2941fe83d51a19 0x27740b78063087a)) (q (w 0x172c28f85790afe 0x4144f689ff0b9a 0x6c460806d000e 0x11412e867f1d9e) (w 0x227c13880371446 0x1e3c377832b0692 0x256400e8347067e 0x37b200dc0710aca)))) (q (q (q (w 0xedc153897306e6 0x20043d883bb1a4a 0x288c037832b0036 0xcfc3c7825d006e) (w 0x15944ac801d068e 0x20c04781f08037 0x741a483b50036 0x1bc082856512b2)) (q (w 0x1b6077873c8037 0x6d402685311cf6 0x11dc2e685cb0366 0x21c4db8f2911c6) (w 0x27f400a8099012a 0x4144f689151342 0x1e9c5728a3500f2 0x286a00ac7af152e))) (q (q (w 0x1a0404f40718562 0x364c53c89ca814b 0x26dc79485cd0a3e 0xd2405284d9021a) (w 0x27b42b28959003a 0x2a5c3d38ae5020a 0x1cf2053c7ff0f5e 0x172c23b8e7b009a)) (q (w 0x13424582de809b 0x24544d089fd0a62 0x256400e8349113e 0x288c08289ed0aca) (w 0x17d4601404d806e 0x39d42bf878313ba 0x1342e685c90912 0x13f40d981b501e2))))) (q (q (q (q (w 0x22c07d89b711c6 0x1bbc4d089fd011a 0x28d403c810513da 0x1ebc54b87a715ca) (w 0x288c00a87ff015e 0x741a4889f006e 0x13600d856512b2 0x5d47948b190b95)) (q (w 0x294053809b02c2 0x2a5c00a87ff009a 0x741a4889f0f5e 0x4144f6856512b2) (w 0x5600d80371446 0x21e2026c2e106d1 0x1ffc043867500e2 0x25cc1b9825b009a))) (q (q (w 0x2ecc69283b71182 0x1e3c19580150776 0x256400e8347067e 0xdc511806f0aca) (w 0x3ca43a040158036 0xadc15a83bb1436 0x37b43408a15054e 0x1e3c195825b0cf6)) (q (w 0x27b400e8347067e 0xdc511806f020a 0x1362b28959002a 0x7419f82ed0165) (w 0x15944ac87ff0456 0x13414482a480e3 0x1ffc115807104b6 0x741a3833f0f1e)))) (q (q (q (w 0x5400d856512b2 0x300c2ec8b3a809b 0x3b3c50d8a15157e 0x1a0433a867b0f52) (w 0x27b41b983b70cfe 0x74195806f020a 0xdc511856512b2 0x308a038c04d0012)) (q (w 0x25644db8c030bb2 0x2408289ed0aca 0xdc51186811d9e 0x1ebc54b867f009a) (w 0xa9c6f68972809b 0x286c02683bb1a4a 0x256400e832b0cea 0xdc511806f0aca))) (q (q (w 0x2ca00ac071002a 0x1e6c1ac82cf053e 0x25cc1bd8d250f4e 0x6c00a825104b6) (w 0x1e3c19580371446 0x256400e8347067e 0x384200ac06f0aca 0x54179401b82e2)) (q (w 0x1c006811c802b 0x5600a893a803b 0x16201bc23b0bcd 0x5dc52e404d9b02) (w 0x10620f804080df 0x2ba2038c2730e7d 0x379430740878916 0x2362bf855c8117)))))) (q (q (q (q (q (w 0xdc2052caf11b61 0x2c6a053c2e10196 0x7f2059c17d019e 0xc9c191822b05c2) (w 0x26042c5832c8193 0x69c2b940df8afe 0x3a45d484d30766 0x2f62072c13305c6)) (q (w 0x7241d9859b1652 0x4161a3832281cf 0x8d20a2c2290519 0x5d65f78bf10426) (w 0x63e79a823114ad 0x1f4a0ccc42f0bd5 0x1fa42b141f18fd2 0x8d603d88768453))) (q (q (w 0x157a11dc45d0885 0xe6c1b742918286 0xb7e56e8072856f 0x1f42179c59b1051) (w 0x364438542f78b6e 0xc766bc84d08627 0x50c463432d8d9a 0x8a45364369884a)) (q (w 0x120c23b43b582b6 0x1ddc2bc87cd0bae 0x107e21581b3059a 0x3a82210c6e11cb9) (w 0x1b844f6442f82ee 0x1b844b6443d93ce 0x11462bc85ca8887 0x134a22dca5507bd)))) (q (q (q (w 0xac4346445d82d2 0x132e15980728957 0x26c2268c58b1921 0x13ca26cc9a70dce) (w 0xdcc1db44f38736 0x141e28381b08a27 0x11da29ace3b00e5 0x95438944318862)) (q (w 0x5941b74255864e 0x16be0ec82d68aa3 0x37422dac42b18dd 0x1a4433045b78612) (w 0x179e1a58eda8bb3 0xd4638583510e25 0x10a2321c67f0cc1 0x125c2e54429962e))) (q (q (w 0x1a963098e908d0b 0x175c39586cd1565 0x1c262c085608e0b 0xc1c4858b111659) (w 0x3562399c25b1ab2 0x250a3a0c2190d9e 0x148c3df47499dba 0x54438445218a42)) (q (w 0x15b46b585708a47 0x38426e81928e13 0x30c429f802c8327 0x1d7633f813a8e9f) (w 0x26d43c9842b114d 0xa923b3c8771426 0x1914796478380ae 0x30da3c7c22d0f0b))))) (q (q (q (q (w 0x99c12d8b2d0e82 0x8b411189fb0f1e 0xe5c1cd8ed28f5b 0xc8a1cbc2230f5a) (w 0x27ec6f88ed30612 0x30147a447ad8446 0x284c63889db1e5a 0x1a0433d8033136a)) (q (w 0xcac5d987a71546 0xd8c78e88e10646 0xe5c50f822b045a 0xe6445f838f1316) (w 0x2dec79647b38f5a 0x1eb414287b30f87 0x4cc79647ad845a 0x200a3d9c7ad045a))) (q (q (w 0x1e3a3e9c16902da 0x1e123c7c7ad04b6 0x1ae46d3405d80ba 0xcfc4c58d35143a) (w 0x287c195833b061a 0x276c2c580c9117e 0x3b4c02e880302fa 0x287c111822d0f1e)) (q (w 0x1f4c45f87ad072e 0x3cb202ec22b0f66 0x1745bb83978cfe 0x200c78e8a4a80bb) (w 0x1e3e02e810d0226 0x3b4a3d6c67f186d 0x1ece3d6833f068e 0x23841b981431935)))) (q (q (q (w 0x3b43c7836b06e2 0x96c02e831b0656 0x1e3e1a2898b0f66 0x1e3c1cd8cf1072d) (w 0xc6c3d9825b06d6 0x1ece190878f80ba 0x1ece3d9822d186d 0xfe63d982e307f1)) (q (w 0x8b43da80e91749 0x1ece132826717e6 0x38543d980a71005 0x200a3e9c78f00ba) (w 0x27223f0c1110232 0x286c02e87e10dc6 0xc446e047d38fa6 0x27245bd88268fc7))) (q (q (w 0x1c02e81171e3a 0xe5a3f2c7d304ca 0x1f0a1cbc78f17e6 0x8b43e9826500ae) (w 0x10243b947c3872e 0x3b4c1cd81b1143e 0x5b44ed8311117e 0xf446e08a130286)) (q (w 0x1a0433d89b506e2 0x9941fc878f01da 0x17418f88e10fa6 0x1f0c3f283970446) (w 0xa243f18ed280bb 0x88c1fc878f00ba 0x1f4c1328785072e 0x25c202ec397045a))))))) (q (q (q (q (q (q (w 0x39421cbc9db02b6 0x2aa441643f98992 0x20b40a481b68813 0xf3431a899c836f) (w 0x1b8400a47858792 0x1f0e20e86288f1f 0x158a3e9c3750e41 0x32c31747e38966)) (q (w 0x15461ce85508c5f 0xec23f2c26b19c5 0x247c11181d917e6 0x1b9c4e743438686) (w 0xac451f8c808fd3 0x9346c280ac8ff3 0x11b4641845a849b 0x10a4257811d00b6))) (q (q (w 0x1a04010809f0cd6 0x69c152867b0066 0xd0c0d181c703c2 0xebc6cb81dd1996) (w 0xc9c06686750762 0x27e58988470446 0x15cc2bb850f1b31 0x189c68389e118e6)) (q (w 0x26445468dcd118a 0x16c43e848f0bf6 0x2a4c5fd88e70106 0x3b41b980790042) (w 0xb8c1aa8a1f019a 0x26ec33d8a1906c6 0x236c12382a50d02 0xc9c33a809f05c6)))) (q (q (q (w 0x27e58988470446 0x261c1a1c5fb10e5 0x4721d7c78f1e5e 0x2362214c53f1d12) (w 0xebc6ad88d3157a 0x20c3c787f288b7 0x84076842908b6 0x45c767445b8a3e)) (q (w 0x18f4483445b88b6 0x20c6cf88fb103e 0x10a408e81ed0a1e 0x116c1c881bd026e) (w 0x1884309851f0b2e 0x189402e867b06e6 0x236c12183270042 0xc143c985ca88b7))) (q (q (w 0x21443bd8a97035e 0x19a46cf871b10a6 0x20c3408d870bae 0x15d41c8837300f2) (w 0x2fec039809f00b6 0x9246fc836106c6 0x189c6b483c51b32 0x84c7238ca7048e)) (q (w 0x8407682d905c6 0x1adc6c0831b1626 0x37dc03941af9732 0x2c4c16c81af108e) (w 0x15c5be41af8636 0x37dc14182c5013a 0x8416c88470466 0x34c204ec31b1626))))) (q (q (q (q (w 0x30b43108f3b0a22 0x1a0422d42338426 0x35a41b08363013e 0x8cc03982b91622) (w 0xb8c0d7809d0426 0xc7c18d82d905c2 0x116c04f409d8042 0x99402b86810e8e)) (q (w 0xc6c109802105c2 0x6be171867f05b2 0x1d1c1248d8708cd 0xb8c46d8627035e) (w 0x85c010831b05b2 0x19d4340808300ae 0x234c2158c1e8467 0x36446ad88d711be))) (q (q (w 0x189c6fc83af0d2a 0xdcc04f8bef0c26 0xb643a388db0e1e 0x16c010831b01da) (w 0x23c04e808300ae 0x24c132867500ba 0x85c10982e30cf6 0x3882010c67f035e)) (q (w 0x236c31483d5083a 0xc6c04fc2d905c6 0x840d7c67f0cea 0x6bc33f82328043) (w 0x23f457a40218042 0x23840dd88e68467 0x1c3a162c8df11a6 0xc166fc84d509da)))) (q (q (q (w 0xb8c73981190049 0x332c71582a48723 0x116e02e8938875f 0x119e559849b0859) (w 0x111e2cd85ad088d 0x47224dc5ad09e5 0x326226acc830a96 0x45c38044ed822e)) (q (w 0x3d144f544f385c6 0xb6475d88468a23 0x152e1c881770636 0xb840de83af0d05) (w 0x391c18f831b05b2 0xe44003854b028a 0x51608b82e30bb6 0x7ca276c2e309d9))) (q (q (w 0x91c15d88db0aa2 0x1d1c14488470a97 0x13b4132808f054a 0xc6c16c82e3028a) (w 0x5dc0818007063e 0x1c42276c4f30722 0x17cc1ee85ef0aa6 0x45c18d84ed07ae)) (q (w 0x34c476744ed8206 0x10bc0d7425584aa 0xc7c13282a5048e 0x6be18d8b130722) (w 0x24aa2a8c2e300d5 0x2b9423b8079035e 0x10ac748848f104a 0x25f44d389bd10d6)))))) (q (q (q (q (q (w 0x184c2a889c71392 0x74c589814504aa 0xc6c17184f309da 0x6be08b8e47063e) (w 0xb8c0d7867b1931 0x2c4c0a241af822e 0x354c0bb87510636 0xe440d782e3022e)) (q (w 0x2cbc5af8232828b 0x10bc46d83050c3e 0xb845898d3f051a 0x1c18f831b05b2) (w 0x1d442ed81031c8e 0x45c6a98b3302ee 0x8ce1c881af05c6 0xa2442380e70a95))) (q (q (w 0x514589823307a2 0x38b45998d530872 0x6bc3a8873906c2 0xb8c08b810302ee) (w 0x1c18d82d905c2 0x2e02073ce470722 0x3a842cf87230a1e 0x16c0108573156a)) (q (w 0xe440bf80070e8e 0x135462e8c668043 0x211c12387130e1a 0x1d1c01083d10512) (w 0xb6417082e302fe 0x2c4c0738391000e 0xd0c46e40218636 0x516797878f130e)))) (q (q (q (w 0xdcc14488470576 0x391c171805d01da 0xc6c58983af0cfe 0xa9407382e105b2) (w 0x6be18f839104ca 0x122c3c78bc311b9 0x1c4c28f8f2f09ea 0x2372119c2470576)) (q (w 0x13d42458cfb0f1e 0xad439685791e5e 0x8cc423809f0516 0x6bc6ce84e90286) (w 0x3b416c867f054a 0x2c4c0738007063e 0xe44132805d0636 0x6be72382e30042))) (q (q (w 0x1d1c33f83730289 0x6bc02b809d0106 0x39c1c8800701da 0x19ec1718e4700ba) (w 0x39c1c88007023a 0x13c426b409d85c2 0x51433f8d90828b 0x27429f870f0e26)) (q (w 0x47418d82e30042 0xb840738391000e 0xb8c07d402180e6 0x8603980210216) (w 0xa4a045c26b0115 0x514387409d84be 0x10a438740e78f6e 0x6be31588d881f7))))) (q (q (q (q (w 0x27aa119cca31301 0x2c6212ac7931ba6 0x8212fc17f02da 0x189446d40218d4e) (w 0x38a4700426b868e 0x211c1a3826b064e 0x9ae01082d905c6 0xa3655e85f9010d)) (q (w 0x26fa182c42b0f15 0x30fc5bc43438dce 0x365a1c8c6ef068a 0x32e21d7c23d048a) (w 0x2a8c51a814b0a0e 0xf4433b8d5a87a3 0x1e9c3d48abf0e3a 0x23741c486710b16))) (q (q (w 0x1b9c3d383d1119e 0xa0427586568853 0x6542d983870e3a 0xf443b48849032e) (w 0x242446e89f30296 0x2ecc1dc82370d22 0x1b7437386e30712 0xd409844e98b16)) (q (w 0xd2428f888b01ea 0x262c7438c470656 0x1dfc33b89890c92 0x1adc35f8791106a) (w 0xa0422c84eb05fa 0x65c0ca871d0e36 0x25e4479898f0b16 0x262a01ac14b1306)))) (q (q (q (w 0x19c435b8989183a 0x34c41d86b10bba 0xb8c099826d0306 0xd41b9838312be) (w 0xf443b187691092 0x13a44a188cf130e 0x1bac0c5858b0852 0x1b7437386e300d6)) (q (w 0x3a422e40358ab2 0x3d2c1cc8b6d0266 0x1a4403582e309fa 0x255a098c0350ab2) (w 0x123c23c418b9c8e 0x13f409885d88503 0x1cc27e86428263 0x1b54082834e85fb))) (q (q (w 0x21142f980cf0ec2 0xb8c5ea8ba509a6 0x8fc5908b2c820b 0xbf42848104869f) (w 0x156403584fd0262 0x1a444b641058e2a 0x2aec03941318dce 0x416082813085fb)) (q (w 0xb74363819f0eb5 0x9ec38d4131867e 0x162c06d882d1972 0x13f41aa8f4b07fe) (w 0x1b7437386e30dd6 0x2afc575879d0ed6 0x36e0ad8ba30ee6 0x279c0f3889903c2)))))))) (q (q (q (q (q (w 0x10ca0cfc6e71d86 0x14a4318850b07c6 0x161c35f87bf0e32 0x12ec7b985630b06) (w 0x7e43e388390006 0x2a7c11b82730e7e 0x1f7c3d38d251a52 0x1dd451a8aeb157e)) (q (w 0x1bac07a8ba30ee6 0xdec0ad86dd0dc6 0x1dcc3ce835d06b6 0x3d2c0ed88991746) (w 0x67c4c3803506f6 0x13f40ad8ec313ce 0x27cc46e899b1212 0x18407240038dce))) (q (q (w 0x67e5ab871281cb 0x25415187f111f5 0x37dc1118df084f7 0x269a1e8c3270646) (w 0x26c459f83e38dce 0x30441158d830d02 0xd1419383231b8e 0x6dc469442980b2)) (q (w 0xc7c1528079037a 0x234a0dbc0ed059e 0x1dec08b8c051e7a 0x1c643738853134e) (w 0x6dc6bf8dc10d6e 0xa1433d8ecd01d2 0x26ec45989b106e6 0xe8c33f83c51e66)))) (q (q (q (w 0xd1410c82b31b2a 0x258c21480ed00b2 0x38fc363878e836f 0x8b41118dc11362) (w 0x6f60db8059068a 0x1c3420e867f0c51 0xae46658717060e 0x35fc06683451626)) (q (w 0x13241f142b380b2 0x1e4c22a89a90ae2 0x7840d388d31356 0xec40ee81c70336) (w 0xf8a15cc9631376 0x19ec07482b9031e 0xf144d883031e12 0x6dc0de82b30cfe))) (q (q (w 0x3b402c83451626 0x31fc4e341b78852 0xc50841bd939e 0x6da001c6e71dfa) (w 0x10245e441b78d02 0x6de0db80728567 0x344215cc22300e5 0x387a160c3a50582)) (q (w 0x3b415943e383aa 0xd146bf8327059e 0x10a63678ef08813 0x10ce1a28d951c7e) (w 0x179c6bf841d18a5 0x6da22cc2dd1d2e 0x19dc61a41b79c8e 0x36bc16c833b1226))))) (q (w 0x16458884328677 0x6dc1c9867b0d02 0x36ac04f443380e6 0xd146888b4f0596) (w 0x8ac14a8df4813f 0x9ac165c3210446 0xd1458980731bee 0x6de0db843300b2)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,76170813119897921515085883),(2,1094496220117393614),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,788217355763310608),(10,1982578),(11,73450582442805770187129014),(13,68916852234211894783967389),(14,963857191877664907),(16,1121499123834839191),(18,1982678),(22,569521335145023207765188395208),(24,10551947467966604615705),(25,1859759),(26,7084261361771176714269),(27,297137347494716231541116469282),(30,62870636635067122243977356),(31,2587199538700494685286869200394350328223555728),(32,977373488317800582),(33,5050852365374812762992500056113287),(35,623996741465626866982448988210),(38,127557845917879),(40,774704907479539853),(44,16644579511),(46,1080966727188471920),(53,1982551),(54,1012654900665982928595003195398),(55,1058448728715944075),(56,123616354638624696568184866),(57,174),(64,8486497687635838484680),(66,1139547609419415733),(67,4169401058206027399182),(68,7933036814230610911367),(69,4908927502814793152104575720980619),(70,12765709902292852555850),(72,1094493471136538771),(75,73148535509391543813988509),(78,71333560175304735051579531),(79,5111783786803820614661358690427054),(82,86744596985428897320542222),(83,842273747041968275),(89,70730241049204429214081162),(92,8855486620552029077654),(95,52174511276858908223245567086349860904),(96,16644522042),(98,127242468005662085500534803),(99,34155069282441684479819793),(100,6899911046515867697290),(108,1139544310817661106),(109,569499570790335790817604788249),(111,7084265865370938335296),(113,64986515114354248252702858),(114,22199165617246654463962344752632567465069117587595),(115,9187568539678109270162),(116,15705358563),(123,963870386419859479),(124,963853886832238615),(125,616567892340979451651708567686),(127,571983612963129057768741756954),(130,7084261361771176714298),(131,828762947891437703),(143,1139531116342124698),(144,65289927304997659861041304),(146,1288061931101593614),(148,25942769225122153660684405521167855167062856146970),(149,10588940058398791647246),(150,1022612225890252600466699935773),(152,9187573047676252905653),(153,1094478076094898330),(157,9150666050926625734753),(158,537330963897042314827213799568),(159,76171514204269013838307544),(160,1139516821147566234),(162,1103514964244193426),(163,37783101309056312685486140),(174,8965964399368870273158),(175,16644923574),(186,41874576557865098696580131602163679366),(192,837756402579759239),(194,69521167669158457826787462),(195,12885540928),(197,12214730806),(199,626472924476817994562208727191),(201,85836869512945915763302412),(204,106692315775975040398090319),(207,9187523509180333392056),(210,851282596369686674),(215,9298167939323516395550),(219,131954348843086),(221,111225787599529900205940815),(222,940910600817564791156926758972),(248,1562779309347913753),(250,1324087979945549830),(252,282280554095039643588122443794),(253,29922832695026112912244742),(254,91819019944070),(255,94018043199622),(256,98416089710726),(257,124804368777350),(261,14905419600110310195234),(262,92918531571846),(263,95117554827398),(264,99515601338502),(271,194621209362531),(272,138553901629564),(276,1292583126337929242),(280,76473745663674071132086487),(281,8265006121920630620221),(282,8855085735304879136783),(284,8855301932278463569979),(285,995415378242396298),(288,599232499111769452597506064552),(290,76473745663680668939722921),(292,5111783787408652626005325860470984),(293,76472970675220451356410024),(294,38718430767252305214373520923239219334),(298,1080987069696835665),(299,19949416044135956002979846),(300,1342130966025822218),(303,9298167922280885215325),(305,76473745663680668939780273),(308,599232500292500697545736077446),(309,76171514141193877023252652),(310,1094478076094898315),(311,1053944578930204810),(316,7383693401798483610300883088785451),(317,4178639423241750163505842844942414),(318,1013428126947156118),(320,12322933991431280402446),(326,34156139364757289287933966),(328,1558330689396105298),(330,7121285486199667286183),(333,824256050333212819),(345,4611951758295274070038),(347,1139513521673158810),(348,12282306727),(351,9150620974240502358075),(352,9335174003719402791057),(353,8892357563211104788625),(354,7464550728467797728603775821422622),(355,8043645193034236928064),(356,8855504605810728960144),(357,564558995484840857727749447852),(358,32342160285471891861487630),(363,117660630597718),(365,968375087236817043),(367,113810125045910),(372,837769598330101906),(373,73147133372170714242826386),(374,1089973376486105234),(377,5132048863433349210006662137102540),(379,1508749307958968337),(381,517249969341432039186687935647780430217282),(382,127005875388566),(383,128150416794022560659816468),(385,103916131229862),(386,32342123342444148541308942),(389,15436898479),(393,75264635318065312367788238),(398,599232500292505204447992463560),(402,1873559573903409231),(406,42041886293353041494925658299154677960),(407,827016490425324027076103684110),(410,8855419053355559501905),(412,614054529363309102598229131288),(413,9334921798841735225518),(414,12550758539),(416,86446682316374402262327318),(417,123159664451680),(422,309519165923766788373600247825),(423,68915671633577930871070874),(424,75264192533143952200892568),(427,7707909931336695836263705259753531),(431,9335169527061702738093),(436,7490076195303727554574),(447,73450176591902205642440883),(448,15503646887),(450,8966090515553747280019),(451,14020966716625669070901),(456,9187347844052834156712),(459,8855419042361449373723),(464,1634868793652772943),(465,869295894897729693),(467,73450176483814163774324870),(471,42041886280970012701146392644845707433),(474,3357676757270472679438),(478,41875550224951558102990071812973871160),(487,2974031),(488,68915893003520612515569814),(497,75263934283231067569799302),(499,8486484108109022879815),(500,16617114724944771795730637837180223498),(502,12027736550504451858438),(508,1035948325248590006),(509,86747179741256303241551898),(511,8486340029207381065789),(514,57491443542417847953778846112267059206),(516,616552476987171779996719243293),(518,16644980950),(521,9298240005718076661856),(527,557138303620693416452764680206),(528,1035926881885814899),(529,136904567431383),(532,9335174029561348759733),(534,9335174029561080512725),(535,76472970648196653763518603),(536,827014676889547573699134742542),(541,972895730502393991),(542,133056343834720),(545,126456320385082),(546,599233709255209296722970951818),(547,9335106467319728660618),(552,193528878342224),(554,37782510941179011878084630),(556,75264598469620856327168181),(557,131953946189936),(559,130306826453197),(563,626472924366146538419389079759),(568,1040449725516931207),(569,102816283836555),(575,1094477525197996179),(576,972895730300936330),(585,4929207435027467398317500863725768),(588,9187573055923462873301),(589,1139534414541709485),(591,1085491220020134095),(593,7600900817820719300686),(594,1026944424327389329),(595,1089990971021205705),(596,2398342468350616248334),(597,13577312604387119996945),(599,1080987069898670224),(600,76473745672675772358877330),(602,972895731307700371),(603,554655172496268449266531500182),(607,12470512451469814947858),(613,12953460909),(615,1094495670428213395),(616,1032515441575152628214060523546),(617,8966135553199758000274),(618,616563056342643159948204327046),(620,126458200178766),(621,7932942221043364503687),(623,7018308004812538888719964559761467),(624,8412683683695116361863),(626,1121514516997619865),(627,1116992773347090489),(631,5111707026661743622467152945496078),(637,8929061902373466005673),(639,3579082731498989117471),(640,3579060207453001211918),(642,626472924366164552817562976456),(644,227),(646,9003105606939157643476),(648,8855446079355061403737),(649,175934544551992),(652,1121530462131069129),(656,123314123386405015691821122),(657,12765583798203610259485),(658,75263602214816145382760598),(661,2515266406971510306941989988876316),(666,103366643785875),(667,76473745663674068514472104),(670,1288072926217814033),(674,1026940026482163865),(676,123708749971630),(678,1585320401255915597),(690,1982519),(693,1292601820317450300),(713,76169411027718040785748122),(714,1139539913106481325),(725,1026944424931295389),(727,963872585376014422),(730,32342344757422828875407377),(731,136904768463029),(732,100953275899579284265820174),(733,1135030266232520860),(734,1117019163707097185),(735,1135028616763613340),(738,1094498968963309715),(743,12550774955),(746,1094475876803010707),(748,1753270),(751,1117027414004367540),(752,16242229475),(753,136355885244595),(754,1121514518809747640),(757,109412398870107956041179215),(765,34155069282443883503075345),(767,129361814882671981649944602),(768,123314123386405014953541657),(769,106694455764897684624203802),(772,1950094376806309913),(774,8523418197380820164758),(775,1090000867967975594),(779,7932924206644854997131),(780,3712052368799887024581642130251802),(781,13282196222757367775272),(785,9187564045973885362352),(788,1080992019110232232),(789,9298140884736309698590),(791,103366643605651),(795,4169450602750334599185),(797,120960977158219),(799,126457663111246),(801,14362788015),(802,1094478076094898346),(806,75264044959202359117283497),(807,1032515439619671655611281924127),(808,128658296979562),(809,307042076882487431396084695084),(810,118211795427475),(812,190771777732688),(815,8966104026902922125513),(816,15436791990),(818,1585320400987488281),(821,1135039063399415980),(822,1080994218401956012),(834,1585329197751697425),(835,37782289463144991978414094),(837,264946977058590268120166260767),(840,231),(841,9335174021314005098704),(842,8412701696994047139994),(843,16644489391),(845,12765561280206010277917),(846,8486150854381987700785),(850,13577853039091116417041),(851,207),(857,8597015966407490805808),(860,9298249016208954138736),(862,8929264569304701395113),(864,264946674495093971136369180698),(868,5050921702712394336472547949453512),(872,136354878718048),(873,9298262528113656627335),(875,1135043461982617780),(886,15053083658781287170102),(894,29319845736435871566487583),(895,124523824041332732282282032),(896,16242098383),(898,626472923923402158253572481212),(900,66499000698567076326113426),(907,1121515066753458342),(912,123616834470152191827386402),(914,13577312602188029493265),(919,9335151509361906786461),(920,14351864145614343323654),(921,344405969339219948460769910626377151144107),(922,14499438098204019736582),(923,14647012050793696149510),(925,14942159955973048975366),(926,15089733908562725388294),(927,15089887040847405711394),(928,9335174029561348718773),(929,3514655),(930,3547451),(931,6936818045462168944774),(932,911196412064140109638250856502),(934,3318029),(935,616563661211475943816483684552),(937,3481873),(938,3514641),(939,1072082975572320985181528924174),(940,282280554205729115229634494482),(942,9150666025087565611105),(943,118477903405421912725274630),(946,3449113),(947,4868357723079779336619114633617434),(949,3416349),(950,3514653),(951,3547421),(952,3023135),(956,9187573042176412975271),(957,3547423),(958,827009236169938983353821290570),(960,14499591248083033849922),(961,6494042137350181707915),(962,199027308986435),(963,1058448728716075162),(965,2951834876848101343246),(967,1982567),(968,297140974714950986839901093940),(969,1080977169931051089),(970,16711983320),(971,3187015),(972,95667310641286),(973,3383611),(974,3416379),(976,3121467),(977,3350845),(978,80273610948675),(981,1094502817254269082),(982,136355549405296),(984,3547457),(985,73449143452635238231269527),(986,116009685147786),(987,1089990971155439762),(988,3285347),(989,3285357),(990,1094495670428688586),(991,15052993570294320398402),(992,57128644878783260614418486),(993,1080992019110371496),(994,2069018727022511956627962493747206),(996,34156139261164601313984526),(998,3481935),(999,3514703),(1001,1012669107979486760398422941730),(1002,282280555275775397087943393298),(1004,711649014735487006),(1006,2892119),(1008,8855405529915917942896),(1009,1558361475654434842),(1010,1058449279075737739),(1011,2842945),(1012,138552827412583),(1014,3514715),(1016,842273746773524627),(1017,1035908187906162790),(1020,34155069282443883503108113),(1022,3579082731499056414794),(1025,1080944184179867760),(1026,702641815480746012),(1027,1116972981198831736),(1028,8966176086144348250251),(1029,1094493471136735379),(1030,3383655),(1032,1121523315238314134),(1033,37783101309053563100954672),(1034,3416427),(1035,134702725243050),(1038,8855419025868775497821),(1039,1053922586415644778),(1040,282280555164973319511150526504),(1041,136355885326525),(1045,9187573047126564462797),(1048,626472924366146514227314466984),(1049,8080642278820653785222),(1051,1121529913046376658),(1053,133605830647955),(1054,133605831188693),(1055,11585118278274758623261),(1058,133605831123122),(1059,1026919683100868776),(1061,16644882661),(1062,1441187618846343197),(1066,3383659),(1070,1121529913046393045),(1089,684627416971264024),(1096,15369650290),(1107,2951834876848101343249),(1108,73450656243292862095245459),(1123,2914918868503522131982),(1140,73450729886136376067539078),(1141,101167352135815),(1143,819735405792378934),(1144,837749804301860922),(1146,864771402066083904),(1147,8929264583050610270409),(1149,927821796849270862),(1153,981864992377716826),(1155,1008886590141939808),(1157,626472622208523650349258932396),(1159,2031798),(1163,1035943925054292115),(1165,4169450593402942357552),(1167,1135006073687965820),(1169,118209782366343),(1176,309517351981630540618521722909),(1188,9187577558973267247304),(1248,131953610063959),(1254,8634098644228005576842),(1276,309520072839559989372977274906),(1283,136355147202666),(1299,1094495120471548102),(1300,4169319985712931749905),(1301,37782510941179012280967216),(1302,12322934001327489499206),(1304,125359158403281),(1305,16644882646),(1306,3383583),(1307,2629919),(1308,2398346975798534291481),(1309,7121285486749288890523),(1312,76171477315281164759916679),(1313,1288079525166702614),(1314,9335151508814030446797),(1316,157784281120816),(1317,842270998598467723),(1318,8264979067335235330075),(1320,8486484160886587252763),(1321,194065882890262),(1323,1139547611231617208),(1324,118207567044691),(1325,37782916774043986845720624),(1327,1026940026280878283),(1328,1117027414004408500),(1331,138555109982332),(1333,15436791929),(1334,1288079525166702606),(1335,1094498968694874259),(1336,123615100291544634567647238),(1337,15436529785),(1338,16644882614),(1339,1094477525801844870),(1340,827009236169709322316370542671),(1341,968374535870169230),(1343,118211527385238),(1345,1080959577744744497),(1346,708171223601909578370112487526),(1347,1445688469694529562),(1348,1139547611231568050),(1351,3121505),(1352,963850593868234838),(1355,3514721),(1356,15436898511),(1357,176478126571600),(1358,3579078221848289452046),(1359,1441187618846318617),(1360,102816485294234),(1361,3383643),(1362,2892123),(1363,7121262966551994310710),(1364,2580767),(1365,309519165923766794971609792538),(1366,1134987379708313724),(1367,1139536065151606984),(1369,1026944424327389391),(1373,1040432131183337622),(1374,4169450606599229603919),(1375,3416445),(1376,14315123807345938333762),(1377,16980418748),(1379,133606032556210),(1380,16309330098),(1381,1139516821147631770),(1384,986391133402873998),(1385,986407080079843475),(1386,824241204979908742),(1387,842260551895662682),(1388,788217356300238987),(1389,842269348257251467),(1390,932341340804694166),(1391,37783212016542352707018812),(1393,1139547611231699122),(1394,3383631),(1395,2892111),(1397,3416411),(1398,614076294750996169974489481358),(1399,1139547611231748312),(1401,2951834874649078087697),(1402,75264635291046463315312792),(1403,4422065477593258662771390460035211),(1404,990912328639307915),(1405,1134992872366907451),(1406,8486340029205837258813),(1408,986394433816969373),(1412,8560262142083443261511),(1413,1035923583082487942),(1415,8486340030308973068315),(1416,1121502422705234089),(1417,16711983288),(1418,3481969),(1419,133605831155925),(1420,1135030266030686301),(1421,8634062630277010899082),(1422,8080642281020750913695),(1423,4612208486566060326968),(1425,2398346977999235465242),(1426,529893954154101045986321383558),(1429,1053944579265749130),(1430,1026919682631098536),(1431,990912328639144095),(1432,73148720008353628869181578),(1434,76473745663672971553325268),(1435,8929093428670369226921),(1436,981904030141407378),(1437,14020088508102268911676),(1438,8486470663288824971407),(1439,8486470663288824971398),(1440,1013428127551529110),(1441,1094495120404332698),(1442,13577366650333239574576),(1443,8412728729038447386839),(1444,7084252354570109820987),(1445,118211594215559),(1446,8412710711340798935190),(1449,1026944424662982860),(1450,968389382498336903),(1451,1121521666642092236),(1452,1116998273120706712),(1453,2398346977998698528794),(1454,5132051337498636936644635561001099),(1455,1026944424931451080),(1458,136903694032953),(1460,1855545175393927247),(1461,1715930838837313578),(1463,8486326530506415587462),(1464,828762946549137542),(1465,1085492869623087313),(1466,9298280542513307254996),(1467,1094477526070509718),(1469,1094477526070542490),(1470,869297544030929050),(1471,1950091627960090650),(1473,4169450606599229636687),(1474,1094495120471548054),(1476,1094498968963555482),(1479,309519165923766794971811274812),(1480,136905573990569),(1481,118211594494102),(1482,1589821252104241226),(1483,8154384215269987958920),(1484,1121530462130938039),(1485,104576695564622343550132250),(1486,6899902026121131114550),(1487,120410617782426),(1490,1094498968359362743),(1491,32342160285471893740576790),(1493,1292566082363932698),(1494,1121520016703504534),(1495,139104597278893),(1496,8634067138824709456076),(1497,1441220604597829661),(1498,3579064711052628934670),(1499,1094478076094660755),(1500,3394610782210705539094),(1502,13356005721448725102666),(1504,104576031414278396255133725),(1505,3579064711049407315990),(1506,3579064711049407315982),(1507,69521204589669852747317382),(1508,1288061931101593622),(1509,1040449725517127830),(1510,12765709902292852490266),(1512,3579082731499056414746),(1513,1049465169229701254),(1514,1099011914909311159),(1515,13577312604388663763017),(1516,8634067138824709456011),(1517,1589814654229102662),(1518,3579064711052628934726),(1519,1026942225773822109),(1520,9335151511563212128460),(1521,13577312604388730871887),(1522,601707171482019217629267410998),(1523,1121529913046163637),(1524,103366643761299),(1526,1035925232752582790),(1530,16107618416),(1533,98416425255046),(1534,1139540462862344379),(1535,8966135548799832473746),(1537,69521315270132644193656966),(1538,1094498968963571890),(1539,118761685926023),(1540,1094498968963571893),(1541,73450582456316567458594962),(1542,8929066404873044705419),(1543,37783101309046965024546833),(1545,76473524289237686672859340),(1547,1441187618846277661),(1548,968361341193633816),(1549,4612172457219889520669),(1552,8486475169637500305608),(1553,1585329197751697487),(1554,130307229155533),(1555,601708682971479263127449272524),(1556,8486430125394151014583),(1557,1121523865061089449),(1559,616567892894588977933727752392),(1560,1121520017039089872),(1563,136355549855856),(1564,42041784876348427154792627861454028955),(1565,74960485190077466081837190),(1566,1121529913046130869),(1567,15369437304),(1568,37783212016548400826384464),(1569,102266997989527),(1572,1139547611231781084),(1573,4612231007314788229180),(1575,2434136767347830231678982132613144),(1576,1058469622188753101),(1577,1080992019110232231),(1578,623997044361407791257462669479),(1579,15369625702),(1580,9187577545776375971992),(1581,1121529911972389045),(1584,8966104026352293486731),(1586,9298276039463033012434),(1588,75264118786712700272099528),(1589,184174707966032),(1590,3579082725451138416654),(1592,104576695564619044209549341),(1594,8744265641681048010800),(1595,1040450275608510671),(1597,6789226074074862731402),(1598,1089992620221554834),(1600,1288072926217846801),(1601,1121521666105204940),(1602,9335174031210079281335),(1603,131956831862896),(1605,981886983818403975),(1606,2312442300053332916468614301057042),(1609,34156102444244244965580829),(1610,309520072064724675183499501597),(1611,7932924197847889428614),(1612,16242098350),(1613,2398346976348290105366),(1614,34156139369251542462447686),(1615,1139544860908806301),(1616,235),(1618,118761685827607),(1620,37222603098597377640259602120770150536),(1621,1585329197751664719),(1622,8855450582408893153424),(1624,1878069771875745852),(1625,13577366650333239771216),(1626,1585335794821431325),(1627,4169432579004432842800),(1628,12765709898993713274909),(1629,118211594018951),(1630,1135043461982617789),(1631,136355548913776),(1632,12322934001327489499150),(1633,8412584591307564245127),(1637,68915892971992665942253714),(1638,579413066993516285054074077322),(1640,986391134678106271),(1641,972895731106177177),(1643,842269349062525062),(1644,8929206035155875692742),(1645,8966158070098450620623),(1646,6936818041062713081990),(1647,972895730301067417),(1650,1139544311555875029),(1651,1139544311555596466),(1652,1139544311555612853),(1653,114857140170669537115316284),(1655,864790096045736000),(1656,9298276039460415529135),(1657,10671480967),(1658,4612208489316651565116),(1659,117570471193471488694116358),(1660,9335115471767922434203),(1661,3579082725447916797974),(1662,9298140877039728304144),(1663,1058449279075721355),(1664,824256600088977543),(1665,777500098112323837167787278395),(1666,68917073739274662092333259),(1668,262473513392650549699564290058),(1669,1040450275608092807),(1672,1121502422705299632),(1673,4612172460518827057181),(1674,8929061901822569136274),(1675,76171477315281164759933111),(1676,193528609906768),(1677,1040450275608289415),(1678,7084337941660231131200),(1679,864778549428609088),(1680,4361178634399294756335854894129287),(1681,8043618171438351753274),(1682,1441220604597854264),(1683,842274847292006575),(1684,1441220604597854256),(1685,995415378779332754),(1687,6752256015937081335950),(1689,833262149740863630),(1691,7933045820878834753671),(1693,968389380350853254),(1694,134156727500975),(1697,75264598406562216347639958),(1698,1080994218401956011),(1699,12322906976431257542726),(1700,12322906976431257542670),(1701,73450730012249808406995078),(1702,968370137823658119),(1704,968374537145409671),(1706,510083890325488161882828259462),(1707,1139547611231781052),(1708,9335151511563211866284),(1709,8855491084563197567006),(1710,69521167570066619963170950),(1711,65289927304997658451706002),(1712,6494042137350181625991),(1713,788223404620783751),(1715,9187577558973266985127),(1716,1139516821147680944),(1718,1139547610761617589),(1719,8892357587952868196564),(1720,126456052301854),(1721,117658348216350),(1722,12765628834750780792858),(1723,990912328639144093),(1725,9187528014429429596364),(1726,9187347846252058771629),(1727,1121502422369714342),(1728,1121523865061171383),(1729,134704335896755),(1731,1080981022584717456),(1732,9298212923638247186507),(1735,64986515114354246910296094),(1736,8597218685024632193230),(1738,1139516820946280621),(1739,8929061902373466046630),(1741,9298276039463032750258),(1744,8855364996965891448886),(1745,1008925627905581208),(1746,73146875099735434166681735),(1747,4612208486566060294173),(1750,7121262955002826727478),(1751,1139516820879220912),(1753,75264635309063060177035447),(1754,279803768724232379098615734303),(1755,8486470661086043488339),(1757,37783101309046415268732945),(1758,101167351849095),(1759,37783101309056311812915229),(1761,1094475325906346131),(1762,9298239962829606625341),(1763,75264635363083714307678358),(1765,7121154843320854896670),(1767,1099011915244781735),(1769,8265069165717538734161),(1772,12765628834200420999194),(1773,13355924648408021327914),(1774,8486484144393913065499),(1775,6715326496793754263686),(1776,126458871070816),(1777,37783211917454912755327005),(1779,100065222647824),(1780,1139540463198101692),(1782,465521978879489530049099808910),(1783,124806650757288),(1784,8412557571359201657000),(1785,1026919682631073959),(1786,8412526040113757872262),(1787,869297544769167533),(1790,9150566931049000927325),(1791,15705333935),(1792,623997044361407791257462661287),(1793,66196621566123641020866714),(1794,19949416066653954139832326),(1795,1099011914909573335),(1796,1094495120471548039),(1797,1012654900665982928595003260938),(1798,990912328102273181),(1799,1058466323049701515),(1802,1094477526137757831),(1803,68915671629080378624761991),(1804,8966171583096624423118),(1805,9335169527061367193780),(1806,136903225057464),(1809,968375087236792467),(1810,1040432681274720431),(1811,8523364137141049614495),(1816,1139513522210095258),(1817,1094495120404078731),(1818,716155913233326104),(1820,279805582076014257052965920785),(1821,846779546028318867),(1822,8855419025868774957083),(1824,828762948898177171),(1825,981870484633411611),(1827,241),(1828,1139547611231748280),(1829,8265123242997524987979),(1830,1139516821147631786),(1833,1008905284121591904),(1834,16644980918),(1836,7896044219949998620695),(1838,1035926881885814886),(1839,8966144560948835467414),(1840,1094502817254269129),(1841,1094495120404390089),(1842,1139544311555645621),(1843,1441187618913443865),(1845,623996742166607659126263726214),(1848,124806113878154),(1849,842273747645841542),(1851,13578388967448719925321),(1852,4612208489316584456252),(1853,123315045737123898500644930),(1854,8929174493463661822102),(1856,157240296464410),(1857,1094498966614499475),(1858,12987070839973862924305),(1860,1121530462734844057),(1861,136354878455872),(1862,7896044218846057586715),(1863,14362787926),(1864,13577312602188029632529),(1866,63145348290970494991996903881989120026),(1868,8412728728488490205391),(1869,12765583798204147130397),(1870,11584825526706189361181),(1873,1139547611231649980),(1875,73450287285873046319087750),(1876,981871590655615111),(1877,950361788171845811),(1879,6899798441129537486876),(1881,114852565058373786924490781),(1882,8080601748622762098766),(1884,1103507265045233832),(1886,455617246170867498827846647839),(1887,76473745663674069051441309),(1888,6863008500583537827867),(1889,4612122917624860860447),(1891,355821206282387470),(1893,1094478076094881946),(1894,8855491110951476633678),(1895,16242229462),(1896,136354878177310),(1897,1080962878159519856),(1898,1121522214183026840),(1899,9298212975316300472413),(1900,9335174027362057240764),(1904,12359881541468409315402),(1906,1026919682966642856),(1907,15436529779),(1908,34156102417216046910119953),(1912,9335151511563211907253),(1914,128658296430698),(1915,136355549462640),(1916,126456052252696),(1918,126458468679770),(1919,63475689917244338323857497),(1920,136354878406714),(1922,138553901891708),(1923,136355549724784),(1926,133056343572544),(1928,5132066197314019215469570044534936),(1929,76473745663669672883962008),(1930,8965959893569615552647),(1931,69521167673662056447795350),(1932,9298276039463033053394),(1933,9298140900131283918875),(1934,8855279415932480438384),(1935,1585335794821455960),(1936,1022435325195247754),(1937,972895731106586825),(1939,16644980966),(1941,131956831314032),(1943,133056343687246),(1944,133056612319338),(1945,5111783787408652625982233968566452),(1947,74961665925842512922214550),(1952,128658297241706),(1956,131956832125040),(1957,126458199769116),(1958,136354878668890),(1959,8966104026349407748235),(1961,824252750724522122),(1963,138553901154425),(1964,599235522865317664702025842832),(1968,954879131560116373),(1971,126456320933946),(1972,69291121041790809157195973726378098714),(1973,5111761502069282085085689812615227),(1977,12765561280206010277919),(1978,136354878570574),(1981,126458468417626),(1983,282280554095039643588122443799),(1985,104881067035475740862144538),(1986,104881066652667023689203735),(1987,10671497359),(1991,126458870571104)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2456446 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x37dc1e880210595 0x314a165c3451626 0x8419343d18c0e 0x11761a28d7f0867) (w 0x14720dbce47036d 0xfd61fa84cd0222 0x12ee015802916ed 0x3c52274c22b00e5)) (q (w 0xa1431740238046 0x37bc56344eb814e 0x2dec142834f09db 0xd3e184823f05c6) (w 0x13ce322862f03fd 0x33c2758e711749 0x4ca275c00d014e 0xb8c1918329069e))) (q (q (w 0xcc30588e8869f 0x13ac194834f1076 0x234a275c2e30012 0x5dc4d489bb1bc6) (w 0x128c75a88b30736 0x61c32281fd1bea 0x1cc14f822b0d02 0x12cc35b85f3061a)) (q (w 0x8fc2848ba50d5e 0x6dc1948323069e 0x38520c3c4eb05c6 0x26a42898eb50656) (w 0x1dcc51a84d10f4e 0x22cc4dd88d30362 0x164c0a1837312f6 0x8641cd82e30732)))) (q (q (q (w 0x8fe07686a7036e 0x5ec08981171d4d 0xe642c9823f02ee 0xb8c0db82190736) (w 0x373c585423f89d6 0x85418883031a7a 0xb8c03780e48947 0xcf40ff406f96f6)) (q (w 0x7fa268cb7b01cb 0x3a9a037cb7b00de 0x1a44037817702f6 0x6dc08981170946) (w 0x61c11f84eb05c6 0x13d635388fa80df 0x1abc2f98b5d00e5 0x6dc0b683b30a12))) (q (q (w 0xb8c251806f047e 0x134427584f5030e 0x1a0426c406f89d6 0x464039823f8cfe) (w 0x8fa037c18700de 0x1bc13684f30232 0xbca037c073030e 0x61e2cd8b570e0a)) (q (w 0xc8211fc17b1c05 0x44c0e042f38866 0x10ea219c17b012a 0xbca251c3df1906) (w 0x89e11384d1868e 0x2cb226cc07b10f5 0x183407444ed89da 0x3aba27acc050992))))) (q (q (q (q (w 0x1b0c356450782ee 0x14a61ec8c128a27 0x300a2a5c0091ab9 0x9b427945518012) (w 0x15d61ed8a4489e7 0x24c22c3caf917b1 0xf4c27045978b16 0x2ce00680b289c3)) (q (w 0x4fa2cfc6750eb9 0xf54364413f8f2a 0x2061ea80808b67 0x9ea2edc1f71a11) (w 0x1e54124427b8d02 0x22e67f808a8493 0xfa196c7030659 0x99c399403f8206))) (q (q (w 0x16f637785bc84cf 0x16ca1ebc3d709c1 0xcfc41844e187ba 0x9ee047827a8b67) (w 0xcb2045c7e50115 0x151c704432d8d86 0x179e54b8caa8bbb 0x3aa2303c62101d1)) (q (w 0x5fc525460b8b36 0x4ae09581b48c1b 0x230c4ef8c71142d 0x143934625944a) (w 0x18f62f985f113fe 0x10c423c83e71379 0xe4c561824a87cf 0x1641a283ae8497)))) (q (q (q (w 0x7546e543af842a 0x1af2218c46f1ba6 0x1641a286211c92 0xe461c880588c43) (w 0xf421d7c621075d 0xa9434143d1882a 0x1c6de857504de 0x33436180fb1b66)) (q (w 0x11bc6bf83271b2e 0xd143778c3f036e 0x36bc1c8862103aa 0x3ee02c8d11074a) (w 0x4dc20e818f0aa5 0x295c7248b17064e 0x188459b822301d2 0x30fc6ca867b0722))) (q (q (w 0x4de02c83450dde 0x16410a867f0b65 0x284415988dc883b 0xacc46a45759176) (w 0x15d437388b5139e 0x2afc33d81bc8567 0x23541c18bc90ee6 0x275a0dec8b5139e)) (q (w 0x28a406d84250ade 0x21cc587889911ba 0x6f206dc6e71422 0x32c06d8d670d6e) (w 0x9c00e83e30f6a 0xacc16783230642 0x7540f3834500e6 0x14fc0db81e103d2)))))) (q (q (q (q (q (w 0x13ba00ec5d100b2 0x36e43588d500f6 0x6f607a86e71131 0x36c0de86e711b9) (w 0x359c17286a90e12 0xc8c19382cf1c02 0x14fc2e8801d01da 0x75402c81e7068a)) (q (w 0x760db81e103d2 0x84c12383b11a21 0x924314845901b7 0x6dc2378d870836) (w 0x6f602c83450e26 0x2a1206dc0db00b1 0xdcc3738a110ad6 0x13f40f081d503ce))) (q (q (w 0x91c26583c4848f 0x1adc22c80db0722 0x1641a287131732 0x7840de85d70af2) (w 0x3b3a06dc01d03d2 0x15aa06dc0db09fa 0x30c41ff8c810af2 0x28444398b0f11ba)) (q (w 0xb4439b4247938a 0x13c12c85db0f1a 0xdcc1ae835b03ee 0xaac2f486491a22) (w 0x1c9434482a7055e 0x1ddc1f5879d162a 0x28a47638af30ee6 0x1ec24780591902)))) (q (q (q (w 0x1eac3c7404f836e 0x7840a18e8d1c86 0x289c0028c3083ef 0x13c3c783e1139e) (w 0x11bc24781f715e6 0xd143898613036e 0x39843c741f780b2 0x30c462982498b7e)) (q (w 0x216443e886b0812 0x91c1a2871303ee 0x2e6435b81bd01b6 0x7540f481e1003a) (w 0x356a0fbc1b700b2 0x1cc2bc8c410cf6 0x10c446a88e71862 0x1c4c30985c303ee))) (q (q (w 0x1adc0de80db068a 0x7a40f0801d1732 0x760db805903aa 0x6f461882490e9d) (w 0x1bbc61f853f009a 0x7840f48059068a 0x14f2026c1b708de 0x13472c8965014a)) (q (w 0x218c4b688cd00f6 0x7540f381b7003a 0x1347a4401d83d2 0x76348801d1416) (w 0xd1400e838105e5 0xe341c8404d80b2 0x29602c8d7d1a22 0x7402c82cb013d))))) (q (q (q (q (w 0x13ac1f1409f809a 0x31541218c2b0646 0xe340528e1704d6 0x13404f83c1071e) (w 0x1bbc61f801d05e6 0xe4200ec059068a 0x35a41d280fb0572 0x741a28d111b5e)) (q (w 0x3654120404d80b2 0x98c1d785b30722 0x1cb204fc059068a 0xa2c0a08bed0c16) (w 0x1b3c1c88ee51b2a 0xe4c6b3823d03aa 0x30fc026809f05e6 0x740f083450dde))) (q (q (w 0x1814389404d80b2 0x7a4164872d0ba2 0xbcc1c9823d045a 0x13400e8059068a) (w 0x365420e8390813f 0x27c1d7807301b7 0x27e00e8059068a 0x35a41d286210721)) (q (w 0x13404f8d111b5e 0x7602c8345003a 0x36bc6b4813700e5 0x13600e8059068a) (w 0xebc02c834501b5 0x24b204fc073009a 0x217c49b88c90b6a 0x6dc217817f125e)))) (q (q (q (w 0x2ff433b85790582 0x3b940a083910516 0x30fc00e82990676 0xd14179823d0dde) (w 0x1e6404f8059009a 0xcec7728be9045e 0x8f43778c3f0532 0x13402c834505e6)) (q (w 0x8ea06dc09f0726 0x1a0c307808b0ad2 0x19141458bfd01b6 0xcec77283910282) (w 0xbcc1c9823d0532 0x6dc237804d013e 0x1641a286ef187e 0x1c5c3e1870c809b))) (q (q (w 0xd147998b37060e 0x35fc039867f009a 0x344204fc05908ba 0x36f46508cc3199a) (w 0x11741a286ef187e 0x1cc33f809f08b2 0xc9c0668b7100b2 0x27e02c83451afe)) (q (w 0x36e02c83451d05 0x122c07dc6491a25 0x207c4788805026f 0x36c4838aad1006) (w 0x11641c883a31bee 0x13402c8345036e 0x3a404f822b0446 0x36e039801d0cfe))))))) (q (q (q (q (q (q (w 0x38040fe8e231d9d 0x19fc1a2804d01b6 0x1cc04f822b00b2 0x359a04fc0730cf6) (w 0xc8c1938b3f1b06 0xd140db846f022e 0x36e04f800700b2 0x6f64b686e712c9)) (q (w 0x19ec7a080fb1e09 0x1cc0de8f491e96 0x6dc237804d0f26 0xd0c4f341bd81b6) (w 0x71c06d801d037a 0x56c3d589d081b7 0x27c4309804f0286 0x27ac37389bf009a))) (q (q (w 0x56c453404f803a 0x6f623789d11c96 0x2e7c18f8ccb0f05 0x13247198c05167e) (w 0x13c6c08c83037a 0x328407489e9125e 0x1b9c4df878f08b2 0x25a44f38dd311b2)) (q (w 0x1bbc61f89eb10de 0x1c00e8059068a 0x6dc237809f001a 0x16940f6404f81b6) (w 0x17942c3810b07be 0x11bc264885d167e 0xd143778c3f036e 0x27c003801d00b2)))) (q (q (q (w 0x1d5c41741bd81d2 0xf141538b450c6e 0x22ec0ec839f1132 0x1e3c50880fb0c92) (w 0x1641a281bd1e66 0x13c237879301b6 0x7b60db807b009a 0xe4411181d91649)) (q (w 0x22ec1d18ecf08b2 0x1641a28a1101f6 0x1cc04f800d000e 0x1de462a41d9809a) (w 0x2e641918327060e 0x16bc1d1851f023a 0x3ec32488b5051a 0x7b40ec86e7139e))) (q (q (w 0x340038059068a 0x11bc3c980db013e 0x1ec026804f00e6 0x6f43c741d9836e) (w 0x76450486e7138e 0x766039867b01b6 0x1f443bd8a6d1df9 0x149459f41ed87ce)) (q (w 0x14f465580ed0a3e 0x1f44572877b0fea 0x7de02c81b708de 0xc8c59f8d831b8d) (w 0x1641a281b708de 0x2782117c09f000e 0x1c4c21586130376 0x32ac342851f1dae))))) (q (q (q (q (w 0x1ddc51a8b150fea 0x330411780ed036a 0x76465081ed03ee 0x27c0038059068a) (w 0x13c039846f0f26 0x7660db807b009a 0x276c1cb8ca10ecd 0x7640db804f08de)) (q (w 0x1e3c65081bc83db 0x76450581ed1e92 0x6f443541d981b6 0x21cc06d878f0dce) (w 0x21aa0f6c0730cf6 0x115427f80ed045e 0x21f40f6886d19fa 0x6dc237879303b2))) (q (q (w 0x766026804f00e6 0xb1446f85f91a8d 0x1fec5728b151942 0x18ac46b85cb0fea) (w 0x7b602681b708de 0x1b9c65081bd11a9 0x23740f688dd0f1e 0x13c3c980db03b2)) (q (w 0x259a0ecc1b708de 0x6f4660896f0856 0x25943c781f71942 0x13c04f80070dce) (w 0x218c03d896d12e2 0x36c0ec88cd036e 0x88c14a8390809f 0x13c17980731bee)))) (q (q (q (w 0x292027c059068a 0xbcc0398223057a 0x2960278059068a 0x297c2a987bd15ed) (w 0x10405684191462 0xa7c034824d1b02 0xc4479983910d8a 0x1bbc61f8d670446)) (q (w 0x294003804d003a 0x744688809f0106 0xd1415e81e303ba 0xec200ec04f00b2) (w 0x7418182a504ba 0xaf40418d1103ba 0x13c04f804d00b2 0x19d43488073014a))) (q (q (w 0x35cc46e401d80e6 0x13610d8b568083 0x221a027cc430d61 0x1a645080598dbe) (w 0x21ca04fc15b1bb1 0xb9c35a40a59bce 0x10ac1da40db899a 0x6f602d8448836f)) (q (w 0x211a0eccd8913c1 0x2b8c7518c49051e 0x3a8c1478c4883c7 0x18d41e7847683db) (w 0x8be079845483ef 0x26ea11dc6df1141 0x12cc65c423d8afe 0x22b41c489768483)))))) (q (q (q (q (q (w 0x8f44d4424395f6 0x15cc63e8576847b 0x9261bd8a5a848f 0x3a3a126c43b041d) (w 0x25ea12cc2d7003a 0x318212ec98b0916 0x122c4b84263887e 0x32c10186b484d7)) (q (w 0x10fc28b857117f6 0x32e3de84c9180e 0xa3606980d11511 0x17242e684891cf5) (w 0x3cdc7908a74851f 0x15146418b5309ee 0x301407480cb086e 0x17c0a1835b059e))) (q (q (w 0x27d43de85711a06 0x320c704405f8992 0x334790820114ea 0x2d0c72f8b9f087e) (w 0x3a4167835b0286 0x1c6c35b86ad0d62 0x27d4264805f0af2 0x176a02fcabf0f3a)) (q (w 0xd6c1ac804b04e6 0x220419b88e48097 0x4a62058128852b 0x13341fa80e90d69) (w 0x19f400242ab85ca 0xace1a48e88855f 0x22ac4308ee912a9 0xa2c39642bd92ae)))) (q (q (q (w 0x86c6bd42c18512 0xb1616085ad0b52 0xa241458d5700d5 0x105466c8ed880d7) (w 0x16a410d82c5155e 0x166c144828b1aae 0x1c044d342c58582 0x109430789c71aea)) (q (w 0xeec3d38aa30ac2 0xcac747801d12fa 0x26f41b787130286 0xa0c153806b04b2) (w 0xb142cd8d570af2 0x1ae160828b0512 0x23741dd87e71781 0x1e3c79788bb130e))) (q (q (w 0xb263c789d68507 0x15e465082831e61 0xa0e2cd82c90b62 0x2d34134829b122d) (w 0x74c0e78351007e 0xfbc1f983c30506 0x2abc208832b07e2 0xb140358cd90e26)) (q (w 0x86c10982a71aae 0x16b42d482890516 0x2c2201fc2c10b36 0x2ac1408613005e) (w 0x2c543a987cd1d22 0x2aba017c2b1091e 0x1b0c5c8406b8c3e 0x84e37182588157))))) (q (q (q (q (w 0x252a140c6e704b1 0x177c5f042839d82 0x326a14dc3d307aa 0xb0619080ed0656) (w 0x92162c48f0955 0x2fa45d78145175a 0x1cb4143836b0042 0x2d5c12640258736)) (q (w 0x940bf81870a0a 0x2ebc24d821b0d9a 0xdbc5f486630b2a 0x961cd872d050e) (w 0x19fc2a44187881a 0x301c28a847d07fa 0x298414d85d7030e 0x126c10c80250bc6))) (q (q (w 0xdac3318595175e 0x961cd872d050e 0x1974130808b1661 0x942cd839b0936) (w 0x2d5c01f809c8117 0xe6c24d821b00a6 0xa6438382f280a7 0x74c03b8293007e)) (q (w 0x96c1b780530306 0x386c39486831c76 0x16c41cd849b0432 0x1a9c04580250b36) (w 0x1de21587c880a7 0xac4247881f1206 0x347413d8013012a 0x1746e38ded00f2)))) (q (q (q (w 0xdac00e80210d06 0x2d34519401397d2 0x6fc152409d8436 0x4c341809d063e) (w 0xdbc1b58be90306 0xc7c78b8ece8027 0xdac34182a51bda 0x135c009836f00ae)) (q (w 0xa2c14385a917d2 0x1a9c02986470e3e 0x942d8859b0116 0x23da009c49b0736) (w 0x19fc64c405396a6 0x14c557408b8026 0x126c10d80130116 0x188a009c0250b36))) (q (q (w 0xfc2d48aaf16e6 0x4c1af8663009a 0xe6c24d821b004a 0x2d640e781828027) (w 0x355c70a85b10b36 0x13ac14381ff0e5a 0x4c322826d0266 0x1722009c01d0736)) (q (w 0xee41db85cb0252 0x28d43b587a70fea 0x3232012c3790ee6 0xee413b80b505e2) (w 0x1ec40cb8195076e 0x2d0c002403f8ede 0x22e0048d4a809b 0x640a7814d1c09)))))))) (q (q (q (q (q (q (q (w 0x351c6ba8639168a 0x2b945518855162a 0x192461187f50ff6 0x11bc433887704aa) (w 0x276215886f0b22 0x1fd404e8ae51a91 0x21dc12a8c231926 0x19c4437859108de)) (q (w 0x29204ec01d014a 0x7c463840b58ce2 0x79c42d88570296 0x74430809d03aa) (w 0x21c418a803e813b 0x1c6c34f80b510ca 0x21dc3a28849107e 0x35d455587ef1546))) (q (q (w 0xe242c5859702a2 0x18d201fc09d10ca 0x2a204ec44d08a6 0x1d5454b8685031a) (w 0xc2429b40a9892e 0x3a8c52b80ab0f2a 0x15c41b4856c8157 0xde4543884c816b)) (q (w 0x130c29d85168253 0x53e0ad8a38829b 0xeb20c1cae71a8d 0x33a40f68ea3190a) (w 0x63614e8072830f 0x2aa0cac4c91975 0xe34765419783da 0x12e425e87c4837f)))) (q (q (q (w 0x35d42ae80190092 0x2b945518d4908ea 0xd2408340198856 0x41e0ad85628093) (w 0x7c650883891175 0x290a064c0c900e5 0x36920ffcd25146e 0x2ebc1d6424d8012)) (q (w 0x33c1a742618e56 0xb8c5d284d301a6 0x9ee78c8c0684ef 0xdba145c2b10315) (w 0x15c45ff8e071046 0x19fc49e42938992 0xa6636f831514ea 0xa6e2418c3104a9))) (q (q (w 0x1fda14ecad900e5 0xb2e1ff82c980be 0x22a027c04f0e1d 0xb465ff86b5019a) (w 0xf5429c84c31841 0xbc67918c2085af 0x171a183c37b1ccd 0x1ef42bc85a50596)) (q (w 0x320c11884371422 0x26c424589f50a3e 0x3a47238c870dd2 0xd5453a84c905a2) (w 0x1bac74786e5002a 0x10945ed42cb862a 0x1fcc0b5804d1846 0xf4c57785c104c6))))) (q (q (q (q (w 0x30846c883e10af2 0xb2c5138e090196 0x26c4168848b01d2 0x29d47238c8706aa) (w 0xc543758e8f0992 0x1ba44f386e5002a 0x132454c801682d7 0xffc1648cb48597)) (q (w 0x28443de8bdf1176 0x150c6418231086a 0xd540b582cb0a3e 0x1bac74789f514ea) (w 0x279c3728015062a 0x2a6442e416b8dd2 0x3a3c53a816b05ae 0x1b9400a83150dd6))) (q (q (w 0x1dcc0ea834082d7 0xffc6d3805f130e 0xcac2bc859d1176 0x3a42f28a110196) (w 0xf7c07686b70d86 0x13845d6804f002e 0x13240b5853f1056 0x1b9400a86eb1d1e)) (q (w 0xc5453a8e4706aa 0x325200bc6e913ea 0xd5445d83ff0b16 0x261c06388dc809f) (w 0x1adc02781e10392 0x106c19580ed0e16 0x391c6438e1d14fe 0x65c50889b11ef6)))) (q (q (q (w 0x129405282f10966 0xb5c00b80051862 0x3a3c372801514ea 0xc5437489f50dd6) (w 0x3be41bd814e80bf 0x7240ed898711ba 0x30bc35b804f03c2 0x30c417884b300be)) (q (w 0x28447bd89f51c8e 0x3a3c00b8005032e 0x29d437280150dd6 0x2b7a027c6e9062a) (w 0x321c374898706f6 0x5c7bd857f1c8e 0x36d446e405f862a 0x17a0a7c9e70afe))) (q (q (w 0x321c0a781c70d6e 0x28444d88f7b1c8e 0x3a3c00b8005032e 0x1ba402789e70dd6) (w 0xc5453a86e5002a 0xc1c0e3898680bf 0x3be461188010f62 0x26c47238c8719a6)) (q (w 0x3dec02789e70afe 0x5c00281971422 0x17c2598a750dd2 0x5418a86eb1d1e) (w 0x115446e414f8dca 0x12cc28b80ed029e 0x65c5088f7b00be 0x1bac7478017000a)))))) (q (q (q (q (q (w 0x122c53a86e5002a 0x391c643804f13ce 0x17e37489b1062a 0x1adc02f83ff15bd) (w 0x26c47238c8706aa 0x3dec02789e70afe 0x5c00281971422 0x1b9400a86eb1d1e)) (q (w 0x17e374831514ea 0x22ec1ff812d16d1 0xd5437280150dd2 0x3dec2bf8e47190e) (w 0x12a096c315002e 0xe1c59d82ad062e 0x321c1bd8a2b076e 0x15fc37489f31c8e))) (q (q (w 0x12e18a80171ef6 0x12cc7b981c711b9 0x12c4c3870b1b22 0x1ec43a28aa3157e) (w 0x308c40087f50fee 0x122c2bf805f025a 0x65c508804f13ce 0x26c47bd8e47190e)) (q (w 0x29d400b80050dd2 0x1bac74786e5002a 0x71c096404b862a 0xc1c4c3822f11ba) (w 0x15fc2e388010f62 0x122c28f80171ef6 0x279c4d88e47190e 0x12c2a38ef90a7e)))) (q (q (q (w 0xc543758e8f14ea 0x71c1ff404f8dd2 0x237402786b70e36 0xd541838987045e) (w 0x20043d885471df2 0x15fc2e387f7157e 0x122c28f80171ef6 0x279c4d88e47190e)) (q (w 0x3a3c53a804b0a7e 0x13e37483150dd6 0x144c35785b706fd 0x196c55e80e90c26) (w 0x312475186c30c8e 0x320c4f3804f0442 0x14025851f0a7e 0x543758e8f1362))) (q (q (w 0x391c64383550dca 0x1ba44fa831514ea 0x13340d24017802e 0x12e36185130d5e) (w 0x11b200bc6a7002d 0x5a027c1bd00a2 0x58c14e40518d22 0x4b6607885680bf)) (q (w 0x5a025c04b1d45 0x303c437414f8cfe 0xfc42c416b84aa 0xe74322403f90da) (w 0x28a433a8a1c834b 0x25d44ef815b0856 0x26e443d8b7b1686 0x24c02d808300ae))))) (q (q (q (q (w 0x3a450b8a6f100e 0x24c403405791ca 0x15c51040938556 0x45c045880680af) (w 0x28840498057011e 0x12cc0db89de80af 0x65447289751372 0x25401180991a6e)) (q (w 0x285c510807900ae 0x2f7c26480b480af 0x32dc46189df0bf2 0x24e24784a91c72) (w 0xf5c15a887b00f6 0x34cc1538353108e 0x23944c78a03054a 0x24a04cc32b0602))) (q (q (w 0x263c501807b0562 0x75c023409391ca 0xe45cb872d03ca 0x5341ef809310f6) (w 0xa141438b5907ae 0x287404c8b2b04de 0x25d434089b90cea 0xc9c5bb82cf0656)) (q (w 0x1c11581191aa2 0x277a01cc01d1406 0x30c4dc8047813e 0x8dc0fc8681180a) (w 0x94c49e82cf05de 0xd741ad83b9076e 0x28d43ce8aeb0f4e 0xc545108a010ee6)))) (q (q (q (w 0x7447280e9131e 0x13240234093942e 0x17fc59f87ed0966 0x263c4dc80730072) (w 0x285c00e88e5141e 0x1a0449e404780f2 0x6cc0d880ed008e 0x3c9c47286990126)) (q (w 0x26e40ef84d8808f 0x230c2cf868113de 0x24e00e898f06f2 0x13245c4811f18c9) (w 0x5240ad88c313be 0x191c16240998286 0x16c40ef872d10f6 0x27bc4dc8a1d162a))) (q (q (w 0x167c34086750eee 0xdcc47280930366 0xdec51283791186 0x15a049c01d131e) (w 0x1a6404980390542 0x3a404c8047141e 0x15e4636403991ca 0x11e2bb8571084a)) (q (w 0x10943fa84510ad9 0x50c0d9878b146a 0xd241914047808e 0x242c11184d080af) (w 0x35641b588171be2 0x26612882a48127 0x1fc2036c06d0c01 0x1ec34340b5845a))))))) (q (q (q (q (q (q (w 0x37f470c84a48187 0x5362bc84a11406 0x2ecc19586f50e1e 0x18b4659882f0f62) (w 0xe2432487190d6e 0x1c2c0a641b79d66 0x1adc0db86130de2 0x19243168eb30e32)) (q (w 0x3864312414d8712 0x7940e985d3052a 0x280c25284a11372 0x6de55187151766) (w 0x1c2c3ca86c50949 0x6dc37c8bb2837b 0x2c546598613037a 0x214c424884f0f62))) (q (q (w 0x25d20a6c62d029a 0x1a44519803919e2 0x1be4309871309ce 0x2c541db8cb30656) (w 0x214c42780730f62 0x15e40f281d31d66 0x18b438a814d0bae 0x19fc492414d8712)) (q (w 0x44447a41b7803a 0x22620dec01d0232 0x19fc44241d78db6 0x228400e805883f3) (w 0x22840fc81d680b3 0x130c17841d78a7e 0x8be24f85d71ade 0x2282142c6751109)))) (q (q (q (w 0x1e3c44c42878db2 0x2d468d8882852b 0x10cc25d8f58816b 0x146c14288830d02) (w 0x74c56d81d70a2e 0x1e3a14ec887022e 0x2d444c829d1016 0x75c443811715b6)) (q (w 0xc5433f8ef8816b 0x2bba05ac885016a 0x2212035c19700d6 0x221c05a8889029e) (w 0xa867318b5e853b 0x226c33d867716dd 0x175c241891b0c62 0x158c34d82cf0af2))) (q (q (w 0x2d6c3cd8aa306b6 0xac460b83790f4e 0x215c259889310fe 0x145c0a1817902c6) (w 0xa7408b8a7b03a6 0x1c05a88891116 0x38d40eb8285113a 0x1e9c5728a78853b)) (q (w 0x724247887f182e 0x74c56e8857111e 0xa1444e81d700e6 0x306405a88891116) (w 0xa1444e82b1053a 0x74c42b42c59116 0x382414a42c5858a 0x34c44181891a16))))) (q (q (q (q (w 0xa7460c81c90a2e 0x2d616281d7016a 0x5437086911131 0x30146218712853b) (w 0xb40028e61170a 0x120c252812c805b 0xb40cb85d71146 0x1cc33d889b01d2)) (q (w 0x1b6c45084e10d4e 0x2274444888b112e 0x7e444c81d7050a 0x328444d402d853a) (w 0x6c43b98abf1676 0x22740eb8b8501da 0x15e405a8881050a 0x7e633e8ef8825b))) (q (q (w 0x4b4002846f00de 0x4b614e88a3005a 0x14237806f1df1 0x220a162c02d0b3a) (w 0x382440582e30c1a 0x4843c380b28593 0xfbc03982c91abe 0x289c2648b8516be)) (q (w 0x225c43f814b1126 0x50c01680b51102 0xabc16240b383ae 0xa74059814b8b3a) (w 0x52c43f40b3825a 0x228c44580b30712 0x4b404b8294825b 0x228c059838910fe)))) (q (q (q (w 0xa52059c88b112e 0x225c55785ad00a6 0x111a029c0b30b36 0x7ac00380890cf2) (w 0xe145a0806f0236 0x14c002846f093a 0x2cc2d88aaf0b36 0xb405a81d7112e)) (q (w 0x14c0cb806880a7 0x19046a2406983ae 0xe740d2872d184a 0xb8c06c84a503d6) (w 0x2d4142889700d2 0x14c0eb85d7005a 0x10ec2a5888280d3 0x12b433d867719fe))) (q (q (w 0xe743968c250cda 0x225c74c84a503d6 0x75c2eb80b5050a 0x226016801300a6) (w 0xa1444b8505050d 0xf54034801500a6 0x2212044c08907b2 0x22604480b38cf6)) (q (w 0x22406cc565110d 0x336c77c406980d2 0x225c447806f1566 0x53443f408983ae) (w 0x222c142889d03be 0x175c24180691146 0x2cc44d81d700a6 0x10ac7068892825b)))))) (q (q (q (q (q (w 0xac403d87c9084a 0x1924096885703d6 0x227404480b31136 0x2d4440888b050a) (w 0x175c24188a3005a 0xa740eb805300d2 0x14e1208892805b 0x1a040198e070009)) (q (w 0x16602c802c80d3 0x226016801d01b1 0x357c2f283bf0c5d 0x225c5af84c9170a) (w 0x75402c801d03ae 0x2212059c089005a 0x22405980050d02 0x2d615080048167))) (q (q (w 0x36603d85b90a79 0x4b6559867d09c1 0x3ba4449882b184d 0x361c77c86771136) (w 0x2204044812d111e 0x7a40ea887f10ae 0x16405981e10bae 0xa1444e81d7112e)) (q (w 0x14a02cc02d003a 0xf845758515144e 0x5246408af30ee6 0x21fc45188571102) (w 0x78478981e903aa 0x740eb8897016a 0x223c02c8889005a 0x7444385650906)))) (q (q (q (w 0x1342b24053805a 0x1454067811b0302 0x2bcc21283e10a36 0x123c03d81490f16) (w 0x75443f88571102 0x14c2eb81e103d2 0xa1444e81d7111e 0x2224016801d110e)) (q (w 0x740fc404d80b2 0x221c11d804d005a 0x2b02026c02d003a 0x52029c57b0afa) (w 0x193c00a4059980a 0x218403d89468113 0x1cc00e86428167 0x33e2f98eb8816b))) (q (q (w 0x52079c0f30099 0x1b2c778412d8d6a 0xdf4169835a8297 0x75e5448014829b) (w 0x3a3a079c0f301f1 0x21207cc53f0dc6 0x42c1a940859906 0x2c6c06a8cd083f3)) (q (w 0x90623f80148477 0x261a045c08b0029 0x3dac4af4285836e 0x56c1bd835a850f) (w 0x2d432d8084852b 0xd2c10e84291ada 0x2d62648014810b 0x5214ec69905d9))))) (q (q (q (q (w 0x1abc00a42a185ba 0xb163568014855f 0x52164c6b10029 0x1aac00a42cb94ee) (w 0xb4e34c84d685a3 0x5216ec6c30029 0x131c00a42ed8986 0xc262668014860f)) (q (w 0x5218bc6a90029 0xb9c00a42e385c6 0xb96172801485cf 0x5219dc7790029) (w 0x1a642f043439686 0xd2e34c8a60868b 0x521a8c69916e9 0x2e2400a4359974a))) (q (q (w 0xda6632801486bf 0x521becc490029 0x316c00a437f96ee 0xe1e2948014870b) (w 0x33621c6c82b0029 0x126400a43918d32 0xe7e6728014873b 0x521d1c5d50029)) (q (w 0x211400a43a5907a 0xec642e8014875f 0x521e1c69911ed 0x8c400a43cf944e) (w 0xf8e34c84a68463 0x521f3c50d0029 0x2c5c00a43f19016 0xffe32f801487eb)))) (q (q (q (w 0x52204c4cf0029 0x302400a440b9816 0x106e34c8d148833 0x5220ecc850029) (w 0x1a64175442997ce 0x10be34c8c0c85d7 0x52218cc390029 0x1a6409f443597ca)) (q (w 0x10de6a18014827f 0x5221dcbb70029 0x34f400a444795c6 0x114668b8014889b) (w 0x52229cd9b0029 0x381c00a44599c12 0x11f634c86b888bb 0x5223fce150029))) (q (q (w 0x191400a448997aa 0x126e67380148933 0x242a24ec6990da5 0x392400a449f8d32) (w 0x129e71980148943 0x52255c7ab0029 0x397c00a44ad9cc6 0x131e73280148987)) (q (w 0x52264ce610029 0x3afc00a44cb9d46 0x133e6748014899b 0x3802268cc3d0029) (w 0x1a6420644d38d32 0x135e34c8ece881b 0x3cba26cc6991e4d 0x124c00a44e78d32))))))))) (q (q (q (q (q (q (q (q (w 0x13be78880148927 0x13ea27bcf4f0029 0x1a6478644fb8d32 0x138627080148a1b) (w 0x52292ca6f0029 0x1a6473e45298b8a 0x9a634c82688a6f 0x5229cca410029)) (q (w 0x2d7400a453b9cd6 0x152e45480148a93 0x39522a9c83b0029 0x1400a45618d32) (w 0x5760ae8014800b 0x522b2c7bd0029 0xe9c00a426d84da 0x15a66138014874f))) (q (q (w 0x522b5cf130029 0x91400a40918122 0x15b65bd8014848b 0xc72222c6990889) (w 0x2cd400a431d8d32 0x144e28980148adf 0x520c7c18f0029 0x4cc00a45758f66)) (q (w 0x99e34c82668267 0x5221ec6990879 0x1a64073406f80de 0x13b6276801481cf) (w 0x521a7c34f0029 0x1a643db44f389e6 0x13d627a80148aef 0x522cac5dd0029)))) (q (q (q (w 0x8c00a44eb89d6 0x165e56480148047 0x520a2c6990289 0x12ec00a41318262) (w 0x167e41b80148977 0x52123c699048d 0x2ac00a41ed83da 0xa3614680148157)) (q (w 0x52065c0cb0029 0x98c00a41e383c6 0xaae155801484c7 0x5206dc0db0029) (w 0x69400a404b8096 0x6fe0df8014834b 0x93201cc0390029 0x65c00a424d8d32))) (q (q (w 0x16964048014832f 0x522d4cb850029 0x61c00a427b84f6 0xb5e16b8014830f) (w 0x5213bc2770029 0x370c00a42938526 0x6560ca80148b5b 0x25a049c6990125)) (q (w 0x8bc00a40978d32 0x1ae0358014845f 0x52034c0690029 0x8e44b840158296) (w 0x8e60868d2e8297 0xcc0e0843d0aa5 0x8e60868239045a 0x1b9c370808b137d))))) (q (q (q (q (w 0x26c086867f13ce 0x2c645e8409b8472 0xe6c1b542399ef6 0x10c431e83171be6) (w 0xa7c3408033098e 0x136c6f0823905da 0x894115867f0286 0x2d2c2bb84b30a3e)) (q (w 0x12046a6817b0012 0x29d2112c0070056 0x120411282398a7e 0x19fc003822b0056) (w 0x89633f82388057 0x14112856b14e9 0x19d40048cad05a6 0x35340bd86810cfe))) (q (q (w 0x29d2112c1d3039e 0x45433f8225175a 0xd9c5618092844b 0xdfc6a8801306c6) (w 0x19d408a8d4d044a 0xd4a049c02b0cf6 0x34cc05c813d0e16 0x35441808367093a)) (q (w 0x136c6a6832706fe 0x754015867f0cea 0x25408a81d3039e 0x19fc77340938126) (w 0x1b02112c093027b 0x3dec328863f0856 0xbb628d823987c2 0x2eb429f829b0966)))) (q (q (q (w 0x24c112800514ea 0x19d408a814303a6 0x5ec33d86810cfe 0x151c17640939a9a) (w 0x89612a814303e6 0x11b40058c830c99 0x1d433583b10852 0x246fb80e71626)) (q (w 0x1a0422486750066 0x10a03ac67b000e 0x16ec11280750472 0x25408a814309b6) (w 0x35340bd867b0cfe 0x19d412a84af0056 0x1d625980930d02 0x330c125825b0549))) (q (q (w 0xe4c0428ac31622 0x10b4258894881cf 0x39c0f9854707ae 0x35340bd84db0012) (w 0xac33f8675012a 0x1240f940e78126 0x39c03a4049803a 0x136c01580930092)) (q (w 0x10dc6618a3a80eb 0x4f42148891025a 0x1d4603854703e6 0x45426d8d4d0092) (w 0x126049802b0066 0x12434b84d906fd 0x126015867f022a 0x3544180836715d9)))))) (q (q (q (q (q (w 0x353433f8a75064e 0x1240e881cb0056 0x145a03ac095022a 0x301a073c703065a) (w 0x39c0a2824f0e0e 0x39e0048d59088e 0x88422686b713f1 0x3dec64386510c7e)) (q (w 0x19ec33a8b191dce 0x39a0f9c6810cfe 0x2c28e803b07e6 0x35642238741028a) (w 0xa5c12d836503e6 0x19d401981430012 0xee340867f0cf6 0xad405c85b70015))) (q (q (w 0xec152836b1ac6 0x19d46a6817b09b6 0x3b54049802b0cfe 0x72c03a809503a2) (w 0x1c3201dc1150092 0x2e4067800b1a4e 0xd9c1528d63056a 0x19d46a68ed50076)) (q (w 0x7440e5802b0cfe 0x1d404a81150092 0xa9415a84208077 0x3544113833f06ce) (w 0x1d401d832706fe 0x353433f802b0092 0xb2a015c095022a 0x2b0c565826504ce)))) (q (q (q (w 0x19d401581410726 0x12621d8cdc8077 0x8ea03ac01d0d2d 0x7458e82eb085e) (w 0x101c6a340938cf6 0x1fd45c18ae50032 0x25544ae85cb0c92 0x25344a3894b12ae)) (q (w 0x1b84372894511da 0x19ec00e80931632 0x7540e88255038e 0x2cba00cc6750076) (w 0x2d410084390b82 0x24e015823f0686 0xc5c31384ed06e1 0x320c2f28c590e26))) (q (q (w 0x378204acb1307be 0xcec35b851f19ea 0x13c66b82a51ace 0xefc1e0866b012a) (w 0xac0248373071e 0x140df84af039a 0x36c0498b190442 0x19fc0e382d701d2)) (q (w 0x1d40ea81d10032 0x7401d867b0cea 0x1b945ce40198d02 0xee00c802b003a) (w 0x2ab435b858b13f1 0x335c1008e4d055e 0x23ec01d86751e3a 0x2b5c101881f0d02))))) (q (q (q (q (w 0x50c0b981770a0e 0x66015867b0032 0xdac1d982dd0531 0x641d382af173a) (w 0x80466b820302ca 0x5dc015820f0422 0x1ba45ce403b82e6 0x6ac3f982691b1e)) (q (w 0xec100817b0d02 0x19fc015817302ee 0x13e05a8b1a8077 0x13e40d0830f01d5) (w 0x1d628b80d70272 0x1d2049c51f0e21 0x43c173843b0612 0x1d433f87f280eb))) (q (q (w 0xec01586e90dca 0x33e64b88ee812b 0x1d601d813d00e9 0x70403a82a30fe1) (w 0xac04a80cf021e 0x1c8c03440758076 0x2d459781a702ea 0x10bc04780190056)) (q (w 0x9941b783710c2e 0x37a034c03b00ea 0x321c40986491236 0xa9c32882211ef6) (w 0x147c73c8de0812b 0x3dec6b387130d6e 0xa945e98a750442 0xf6c0078d33012a)))) (q (q (q (w 0x19fc33a844104aa 0x68c1cc80630d02 0x640ba81c50392 0xdc40348aa1011e) (w 0x19ec132836f06e6 0xac01d80750c2e 0x34cc0c78a748033 0x19fc31e8033001e)) (q (w 0x1a4550842f0d02 0xe6c30b8adb011e 0x1d4132836f0032 0xe0c74a40198076) (w 0x3a015c1510b16 0x7f201dc2bb056a 0x1c62031cd4d15b2 0x12cc04f40698f42))) (q (q (w 0x23e37088ba80eb 0x1cba04ac2150b65 0x122c5ee40cf8cce 0x37e09e807281af) (w 0x39e1c481d51285 0x254a075c0f90ac1 0x192403b40f98db6 0x1c2c15886b280ef)) (q (w 0x3a6427889570e1e 0x120c4a88c770ce2 0x2b9406c41159862 0x18743a440d9946a) (w 0xa2c1dd41398c26 0x209409c87130656 0x4544a380d90f4e 0x21840f084831286))))))) (q (q (q (q (q (q (w 0x3a3c0ef80971862 0x232c4a885610dc6 0x25e77380eb0392 0x290a075ccb10f51) (w 0x16741f7894b194a 0x138451a8e990b56 0x34a433087a70a7e 0x72446589510562)) (q (w 0x255c0ef8861012e 0x119c6188660822b 0x250c08a895d0b62 0x25044a8867d03c2) (w 0xdcc07b85fa822b 0x16c426581db1862 0x11dc2ce863a8273 0x50c0ad8ae51296))) (q (q (w 0xdec69487f90f4e 0xac424781c91196 0x4e42328b56827b 0x25742d8819706fa) (w 0x7244658951027a 0x4e60ef8861012e 0x2cc09c81e11285 0x251c0e488cb03be)) (q (w 0x4564a08957022a 0x4e608a86710cc1 0x8ba09ec59d0009 0x14fc09e8d6f073a) (w 0x45404b89510272 0x45648781150ce6 0x248209cc0d90f4d 0x1a0449041458cea)))) (q (q (q (w 0x11dc07b82f682eb 0x38346bb8425016a 0x327c16e890e831f 0x1d220d0c097022a) (w 0x1e9c41283bb16ca 0x232c487853f01b2 0x7844a182b10392 0x255c0ba8947091e)) (q (w 0x3660ef8861028a 0x252c0d0810512b9 0x4541aa8097031e 0x123c46580b303c2) (w 0x5144ab8175128e 0x36474781df10c2 0xba04bc1db0392 0x1ddc2d585d10ba6))) (q (q (w 0x36407b853d012e 0x255c0ba89470166 0x7840ed8943028a 0x232c4a881df10c2) (w 0x14fc330402f8392 0x334261409794ea 0x33620580590aa6 0x2e7c4a88c8314e9)) (q (w 0xb0c05640d9816a 0x122c246895710c2 0x2f6c2e540f792a2 0x2c7c4a1410581ee) (w 0x4d46af81d501ce 0x25741b4819f0656 0x2534017859b1156 0x251c02d8055020a))))) (q (q (q (q (w 0xffc47783e1082e 0x12b406c8459079e 0x2e7c1ef8579084a 0x12ac1af85710686) (w 0x117435b8419016a 0x3a4066805905ce 0x33e45cf40d992a2 0x2d4c1b4859908be)) (q (w 0xfd402c80b50a7e 0x132430880f881cf 0xfd4289895b0aae 0x42401383cf01ce) (w 0x3342b8817f086a 0x9e05a851d12a2 0x9c4ae8a531969 0x2cbc45581431196))) (q (q (w 0x14740768d770ae2 0x39c4a6851f016a 0x9e4a880cd079e 0x15a44778e0f01b1) (w 0x130c5cf8c8308b2 0x33402c82e7016a 0x2a9c0f740f992a2 0x2d5400f80b3015a)) (q (w 0x6cc07680790a3a 0x5ec51a88cb0362 0x165428f85c90fea 0x10d4231846908b2) (w 0x50c0b8817f0b82 0x106405a836901f2 0x15e42e18951019a 0x1dec74040ad874a)))) (q (q (q (w 0x17242d18801169a 0x147c073894d015a 0x5ec21a88cb08b2 0x254406680b502fe) (w 0x57c06c40ad8af2 0x12ac5a580290c22 0xe9407c89510986 0x129c1494029816a)) (q (w 0xb9c07c802911de 0xe944a880cd00b2 0xa40a180ac8053 0x118407b8bdc8053) (w 0x297c1ef8947129a 0x7c28f83f501ce 0x65422c83f307ee 0x10940bf83e1086a))) (q (q (w 0xa42b28571004e 0x254402c8419019a 0xcc490401f816a 0x1924675401f803e) (w 0x2afc3fd8b150376 0x1c1c1a540278fee 0x90c5a489908053 0x36600c8072815b)) (q (w 0x212c37384231385 0x85c10e86911cba 0x150466940e78436 0x85c33f842081ef) (w 0x224207cc21d0436 0x41610e85971d56 0xeb42d3863d07cd 0x87434087271586)))))) (q (q (q (q (q (w 0xf7410d85f30bda 0x932084c0730be2 0x151c76a41158232 0x3e408441458f2a) (w 0xcac049410980e6 0x1ec454b8d250b92 0x15fc59d885310a2 0x1b9c4e1845d13aa)) (q (w 0x17cc2f68e5d1096 0x27ec07389e50bde 0x42448f837b1c8e 0x86c10e821719de) (w 0x3e465089f712d6 0x270c0a28a028127 0x4264a886eb0dbe 0x24e039867f0125))) (q (q (w 0x1cc07c84890211 0x24e04985f30bda 0x87412586e50209 0x744a8821b042e) (w 0x2e542e340f98126 0x122c2bf851f0856 0x26bc4ea879513ee 0x315c259845d1942)) (q (w 0x1ba444889c31406 0x17b437286eb0dbe 0x24c00e89510be6 0x86c10b80f9123e) (w 0x24ca049c9fb043a 0x2792049c0930cea 0x172a049c09301ce 0x56c11440e7972a)))) (q (q (q (w 0x90c4af40f99486 0x3e44bb40ad815a 0x5c7b3410593c2 0x257c07d89908213) (w 0x22bc4c089891316 0x17343ee850a828b 0x5d61fc866082bf 0x252c4a0845512b9)) (q (w 0x1ca0c7c8cb129a 0xb4c0024195854a 0x68e04983de8343 0x15120ddc093155d) (w 0x24c5a941f38126 0x8560498c2e8423 0x3a008c0930021 0x24c005400f8126))) (q (q (w 0x85e0498c828017 0x8c210dc0930a09 0x24c5ef421d8126 0x8a60498846844b) (w 0x1292117c0931995 0x24c6f842318126 0x8ee0498e168473 0x133211fc0930985)) (q (w 0x24c59642438126 0x93e0498492849b 0x152a132c0930d29 0x24c68242678126) (w 0x6e049801a8517 0x1352149c0930e9d 0x24c25142978126 0x78e04981e28547))))) (q (q (q (q (w 0x3a620cfc093033d 0x24c03542bb8126 0xb0e049854880d7 0x33201dc0930075) (w 0x24c5a340cd8126 0x7433f8de08127 0xcfc11d82f285a7 0xf2408342198432)) (q (w 0x19d449341078796 0xf2c1e4808c8477 0x28b42458c6a811b 0xf1c2bc859b1332) (w 0x72445842eb8792 0x19fc4cd42ed82a2 0x249a17bc9270dd2 0xcb64cd830f8cfe))) (q (q (w 0x166c1be86470f09 0xf341e48bbd134a 0xc6c2f2433b933a 0x2d402c8293175a) (w 0x11d424186e7132a 0x264c19d88190f9e 0x3a436d89a30d02 0x19d44cf83c9078e)) (q (w 0xc3c4cd82f7128a 0x264a19dc9270cf6 0x2654373899b0cfa 0x191c175837c8697) (w 0xf345de8635134a 0x266451687cb102a 0xd7e1e383c90676 0x2672183c3070b3d)))) (q (q (q (w 0x266c1a5835f0cee 0x265436e86e71346 0x2f24458434b933e 0x169413188d112c2) (w 0x2cfc3d280ed022e 0xbdc4a28551016a 0x116428f80d684c7 0xcec4cc83c9078e)) (q (w 0x26921afc99f0696 0x26740748bbd0a26 0xd2c05a83cd04c6 0x20543e8877b08de) (w 0xcec4cc8a2d0f96 0xd7c1e3899f0792 0x874175819684c7 0x19dc4ce8bbd134a))) (q (q (w 0x20541a583cd04c6 0xcec4cc8a2d0f96 0x98e1e3899f0792 0x161c3d28d1907e1) (w 0x26745de89a505d6 0x1fd43e588150916 0x1b6c4cd847115ca 0x266451682631346)) (q (w 0x267c1e383c90676 0x2d417b8945079a 0x1b6c4cd86770696 0x249a131c2631346) (w 0x98c175c9930d02 0x5ec1a742638476 0xf2c1e480e682f7 0xcee2bf8c4a81cf)))))))) (q (q (q (q (q (q (w 0x11d21a5c03308a1 0x65c24189a51dc2 0xf241e3853f1862 0x1411d899f079a) (w 0x26921afc26308de 0x39c28f857f032e 0xd7c4cc848b17ba 0x265c1e483c7000a)) (q (w 0x1bc237823b133e 0x98c17b8945133a 0x122c2938bdc81cf 0x267c1e483c71332) (w 0x249a1afc88d0476 0x98c07382770066 0x249a019c2f7128a 0xcb2019c0330cf6))) (q (q (w 0xce01989a30db6 0x30c2073c67b0555 0x1b9c4d18995000a 0x120c187899b0db6) (w 0x1f3451684751332 0xf241e381070fd6 0xcc4b08263132e 0x8ec4cf82eb08de)) (q (w 0x26540e1835e861f 0x3a6c0a188b114f6 0x28b43e58aeb0ac6 0xf2c1e483c71332) (w 0x98c4cb803312c2 0x234411d899f05d6 0xbde17b8945061e 0x258413182ed132d)))) (q (q (q (w 0xbdc18788d10066 0x123c0e9886686bf 0x158c3f587cd08ea 0xc3c46882f706be) (w 0x265c1e583c9078e 0x8ec4cf82eb04c6 0xf2c176856285ef 0x1f2c575810711a2)) (q (w 0xbac17b807908f6 0x98c4cb83c9078e 0x268a176c03312c2 0x35c28f8533032e) (w 0x2344d281c3111a 0x234445882ed1332 0x158c083857902a2 0x11ec3e58aeb0aba))) (q (q (w 0x258417582f700f2 0x265c11d899f0066 0xf2c1e483c704c6 0xcc370832c8067) (w 0x2361bc8e9c8067 0x41e10c82270499 0xa1210cc5c11761 0x6ca11dc9430dc2)) (q (w 0x382a0acc07d02b2 0x30c2131c03301de 0x89c00542858462 0x2c1a580728017) (w 0xb0456a400b88fe 0x50c3ec88f503fa 0x740b2816d02d2 0xe541cc800b05c6))))) (q (q (q (q (w 0x2e24c81a506e6 0x6ca0b2c2b51ac1 0x1744b8416d9492 0x13040408570834b) (w 0x89e26081a28103 0x6c215ac2310bad 0x57411942c19756 0x12820aec37313e2)) (q (w 0x15ba119c4ef0c0e 0x7146aa42eb87ea 0x4340b0800d0012 0x32c628821085db) (w 0x90c50f40cb816a 0xee419980708487 0xfa2038c84d153e 0x14a454842f78066))) (q (q (w 0xc3e165843500b2 0x7c02c85250401 0x1b84374830f04b2 0x1424294430f8dce) (w 0x1a446438a0b0dc2 0xedc11b80be865b 0x2fe3d887450772 0xd2e5e48aa90119)) (q (w 0xd7e55d80570275 0xe264ab86eb1391 0x255c00c814f12e1 0x151c04843898712) (w 0x1ca048c2990dca 0x3f416f42998712 0x5441678b7e85bf 0x6941af88010296)))) (q (q (q (w 0x95405085cb00ba 0x27ac45f881d05be 0x73c0e181cb0382 0x3400481cd0532) (w 0x69607e832d13b6 0x25c440e8eff0c31 0x287400e814b1316 0x27ac07b8f068383)) (q (w 0x58406880570382 0x6940a180d31e3a 0x15e07e8009065a 0x255c37580911391) (w 0x8b42d6405780ae 0x34640e85c88123 0x3f62bf8a9b1a49 0xaaa0b0c67d1e55))) (q (q (w 0x2f2c64381a58cf2 0x19f47a481610612 0x27ac28880d082c3 0x272408689c08383) (w 0x22a087c161021e 0x287a0b0c10d0122 0x3b4c10b8029019e 0xcfc1a3851701fa)) (q (w 0x8b471385370656 0x58465f8f2b1022 0xd5419689db05da 0x255c00e898b021a) (w 0x72412a89eb00a2 0xeea014c10f038a 0x2443d8832b1506 0x199437188010746)))))) (q (q (q (q (w 0x95401489c91e92 0x22740e281c913d6 0x744c5810f00ae 0x1ca014c05112ae) (w 0x3d2437180918122 0x126c1a940cf9392 0x296474d4161888e 0x276c4f581c101a2)) (q (w 0x28453d40d1917e 0x145c79580d301fe 0x43c006800907e2 0x262c0a883550296) (w 0x4344ed88bf003a 0x242050c32d0052 0x28429f8c37197e 0x17fc3f68a9701a2))) (q (q (w 0x262c0a883550296 0x4344ed88bf003a 0x33c19680570052 0x1fb454b80d103a6) (w 0x4344c5814b0bfe 0x5441aa8057003a 0xcb44ed8029117e 0xa402889568053)) (q (w 0xa406c89708053 0x27244e080cf0053 0x150428b40298052 0x1464e481010612) (w 0x3d403980e71391 0xdec0618c9b136a 0xa4470832d13b6 0x287c2d881ec80af)))) (q (q (w 0x3b4c4b8839700ae 0xcb419f834709d6 0x76c44e802911c2 0x77c43b81e11316) (w 0x1ca02bcbf50656 0x90a02bc0570f5a 0x3d22048c37306f6 0x15c0398e251c46)) (q (w 0x1a044da40a185ca 0x399c3d38a350a7a 0x240b4804906e6 0x7844c5889d00e6) (w 0x255c07981df10ee 0xa447081db0142 0x13 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,76170813119897921515085883),(2,995415378846400626),(4,72543851053970371627597936),(5,6899906535768206827634),(7,98967590600843),(8,98967590600851),(9,1139534413333717165),(10,9335133493863415980146),(11,15435522103),(12,118210050777247),(13,8080516178031825715357),(14,1581239),(15,986406528108871734),(16,1121499123834839191),(17,842273745229897842),(18,47688082829932397457944366957449158682),(19,7160307139843803676287237167374396),(20,131952066846832),(21,940939013525403961419945697309),(22,1013428126544494616),(23,123707273224246),(24,10551947467966604615705),(25,67),(26,7084261361771176714269),(27,297137347494716231541116469282),(28,41210814522697051137272983079187529787),(29,810745251450986635),(30,62870636635067122243977356),(31,539789010548616072404778049552),(32,126458199785502),(33,5050852365374812762992500056113287),(35,66196436693305054948745230),(37,626472923849592661209804882034),(38,123709487775768),(39,70730241089747271422132338),(40,72543850900842484524253270),(41,117269494288334069109948482),(43,72543851044963172372856944),(44,1017933926738837618),(46,1080966727188471920),(47,87421711728779),(49,64986219916900675764797586),(52,1418702609883955260),(53,9335174024612942643314),(54,136129065463146919049809389030130734678022),(55,102816619053134),(56,67963271903184647652262616646100951065),(57,174),(58,104579868404599722252656671),(59,309519165923762285324668370958),(64,8486488680436583743642),(66,9335174029558597247157),(67,4169401058206027399182),(68,1032479775902164654429017956383),(69,8486470661086043594866),(70,11584848044704326213661),(71,126454307119132),(72,5050914258144503411478838519504955),(73,1013431426891849943),(74,9335174029561080242357),(75,126458938466486),(76,792729752825872427),(77,8264965599971626868832),(78,1630361895557537869),(79,104576031409769848825667615),(80,72543851035955973118115952),(82,126456052187152),(83,842273747041968275),(84,1062186709440144928164131512334),(85,9335174018565024350322),(86,1135012671697158205),(89,7600878292668978028559),(90,120410953375858),(92,8855486620552029077654),(95,8782565638935674197615565276020778),(96,16644522042),(98,127242468005662085500534803),(99,34155069282441684479819793),(100,842274297670189194),(101,8670983145520625279090),(102,8338914727845095194738),(107,4169401058206027432006),(108,14429937823),(109,1017931725836279922),(111,1491059),(113,64986515114354248252702858),(114,102815814008966),(116,15705358563),(117,1445724207648178236),(121,1013393482733314071),(123,1013428127752511641),(124,3357676757270472679446),(125,37783101309056311880015901),(126,37782510941179012280967224),(127,571983612963129057768741756954),(130,623987673119747942697870286870),(131,9187320822454533054599),(132,126456320933943),(138,7932937721842857205875),(143,1139531116342124698),(144,65289927304997659861041304),(146,1288061931101593614),(148,2398342472749400956954),(149,34155733428288628411514894),(150,124258908258418),(152,9187496482082192269426),(153,846779546565034098),(155,37783101309056311812907037),(156,97024266985831739448090641),(157,9150666050926625734753),(158,8302030246898272804978),(159,9298280537015010918515),(160,1139516821147566234),(162,5111761502069503382960881009295424),(163,37783101309056312685486140),(166,11585073224685896048666),(167,11744534583),(172,1288079526508879883),(174,5111721875293160009187239610023997),(175,29319698144469983294963734),(176,626465971271593633750669525106),(178,6457139642003507781767),(181,39881383643373516288566959917022847035),(182,2398328957551734112270),(186,126458535764150),(189,8080516178031087370354),(192,837756402579759239),(193,13023883251232220504134),(194,69521167669158457826787462),(195,626472923849592648565219623026),(197,12214730806),(198,11476983951),(199,5111721883151140974732571075592214),(201,85836869512945915763302412),(202,96768433111182),(203,1139547609688113266),(204,106692315775975040398090319),(207,1121523865665241272),(208,66801195282514881545879698),(209,14228750536),(210,968387731620257906),(215,9298167939323516395550),(219,15503646784),(221,139103322218696),(222,968374535333167168),(223,869297544567668850),(235,1139547609016713330),(236,9298212975317508284491),(241,76473745587108476802629746),(246,1139547609687761010),(248,9298194926832661831741),(249,119311441690777),(250,1324087979945549830),(251,32644945174223510810738702),(252,614083246332735893521032347799),(253,29922832695026112912244742),(254,91819019944070),(255,37782289463144991978414102),(256,98416089710726),(257,124804368777350),(261,14905419600110310195234),(262,92918531571846),(263,95117554827398),(264,123709622509772),(265,14362820723),(266,75264635363109005894017224),(267,136903762043084),(268,5111746643766533032005462230925468),(269,76473745650166570851860680),(270,9335174018015335997554),(271,194621209362531),(272,138553901629564),(274,121510733349021),(275,986406530055766216),(276,98968060395688),(279,7121253958802984001682),(280,123709286916241),(281,5132066194593862289307869608345714),(282,8855085735304879136783),(284,842273747646120104),(285,105560834310198),(286,9298140911124588765262),(287,986406526230118514),(288,842266599142613106),(290,76473745650164368942637170),(291,8080637785666051260531),(292,4612172457769041354800),(293,9334921798841533825192),(294,98967590625448),(295,581901340000777810079152406642),(298,1080987069696835665),(299,19949416044135956002979846),(300,14362820694),(302,8855365002463449587776),(303,9298167922280885215325),(304,76473561092630749182853276),(305,15089589791725851959306),(306,986399382491603098),(307,8080642278820318175346),(308,569518312461471699435135221875),(309,8855274878243026100282),(310,846779546564911218),(311,1053944578930204810),(315,8338910223695779127410),(316,7383693401798483610300883088785451),(317,76171477238713925323776114),(318,1013428126947156118),(320,14362820711),(321,8043618185727237677083),(322,9187491979584224264337),(323,5111761502069282085085691826634816),(325,8302021240799134081227),(326,1139547605325471858),(327,1010265462141132823407404638274),(328,1558330689396105298),(329,75264118786712700137881800),(330,94905288935630121780789279),(331,75263639076759851607670918),(333,75264487699076176057335889),(334,837768498751094899),(336,100617462112370),(337,9187446939189165613191),(343,134155586650226),(345,1121530462734835865),(346,1013430876934668433),(347,1139513521673158810),(348,12282306727),(349,1013430876934668495),(350,4868357715826667284900997350473759),(351,9150620974240502358075),(352,2213875024314985824278),(353,626454183912765950797248815218),(354,134155586912370),(355,8043645193034236928064),(356,134154512908402),(357,842271545871089778),(358,32342160285471891861487630),(360,124808731189362),(361,123158255755360),(363,9187514494833447780466),(365,968375087236817043),(366,139104933027954),(369,102816619585650),(370,100617327632498),(371,102816350888050),(372,837769598330101906),(373,76473745587107379774406770),(376,8486475169637500330190),(377,1121499123901980838),(379,2028456387322359838346022978994186),(381,517249969341432039186687935647780430217282),(382,127005875388566),(383,128150416794022560659816468),(385,103916131229862),(386,32342123342444148541308942),(387,1121520566727778418),(388,118211661160562),(389,15436898479),(391,1017933921571094631),(393,75264635318065312367788238),(395,134704335839346),(398,569518312498392242719450267763),(402,1873559573903409231),(406,131956093378672),(407,827016490425324027076103684110),(410,8855419053355559501905),(412,614054529363309102598229131288),(413,4612231007314721120316),(414,12550758539),(416,86446682316374402262327318),(417,986406529451376754),(418,15436898419),(421,2398342469450127876118),(422,309519165923766788373600247825),(423,842273745968218226),(424,9298280537014675341427),(427,7707909931336695836263705259753531),(428,1017928977057505394),(436,9298276030116244635762),(446,1139547610761887858),(447,842273746773524594),(448,15503646887),(450,1121511768218574962),(451,9335133493865563725938),(454,9187491979034468393074),(456,8043753311868605218931),(459,8855419042361449373723),(463,1139534964968824946),(464,1634868793652772943),(465,828762947421626482),(466,124259646742642),(471,124259109585010),(474,3357676757270472679438),(478,41875550224951558102990071812973871160),(481,8523377665534265466995),(487,986407080079966322),(488,131957033328807),(497,981902930294153331),(502,12027736550504451858438),(509,86747179741256303241551898),(514,57491443542417847953778846112267059206),(516,990912325082046578),(518,16644751475),(521,9298240005718076661856),(524,1017933926738862194),(525,6863013045421294633075),(526,9335174021861613166706),(527,557138303620693416452764680206),(528,1035926881885814899),(532,1121520564580032626),(534,9335174029561080512725),(537,8080516178032161185927),(539,75263971167721363864731762),(542,126458870521952),(545,126456320385082),(546,579422134970316159343226077299),(547,1139547610090455154),(552,76171477238698530483658866),(553,9298276030114096889970),(554,37782510941179011878084630),(556,986407080079450226),(557,131953946189936),(558,1099002568590942322),(559,130306826453197),(568,1040449725516931207),(569,102816283836555),(574,9298239943588489093232),(575,842274297670066290),(580,1099002566443196530),(588,846779546565165170),(591,626472622134709627167352127603),(596,2398342468350616248334),(602,972895731307700371),(603,554655172496268449266531500182),(605,896319142465953906),(607,12470512451469814947858),(613,1139547609687883890),(615,1139534962821079154),(616,1121520564311597170),(617,623997044287575753677247668339),(619,15436791923),(620,16644882547),(623,7018308004812538888719964559761467),(624,75264487744117670493724786),(626,1121514516997619865),(627,126457662562382),(628,12282290311),(629,102816619323506),(633,6936818045460558168178),(634,70730241089731879131857010),(635,8080642265625910141042),(637,6863017558368448749683),(639,3579082731498989117471),(640,3579060207453001211918),(644,227),(646,126456723038272),(649,1139547610090717298),(652,1121530462131069129),(656,123314123386405015691821122),(657,12765583798203610259485),(658,1017931725567844466),(660,1017933924591100018),(661,2515266406971510306941989988876316),(666,103366643785875),(667,7785363769252576936051),(668,76171477238698530349047922),(669,623996740100554288130782445682),(670,1288072926217814033),(678,1585320401255915597),(680,8486488680436113793171),(681,124255217016946),(688,16644489331),(690,990912328974811250),(694,842273747041992818),(695,76473745587107379573063794),(698,56524071293057989585592434),(707,1053963273782313099),(713,76169411027718040785748122),(724,986407080079573106),(732,100953275899579284265820174),(734,1035928528602734689),(743,12550774955),(748,1753270),(754,1121514518809747640),(755,1932106369059192911),(757,109412398870107956041179215),(765,34155069282443883503075345),(767,129361814882671981649944602),(768,123314123386405014953541657),(769,106694455764897684624203802),(772,1950094376806309913),(774,986391134678147211),(779,7932924206644854997131),(781,13282196222757367775272),(788,1080992019110232232),(799,126457663111246),(808,128658296979562),(809,307042076882487431396084695084),(810,118211795427475),(812,190771777732688),(816,15436791990),(822,1080994218401956012),(837,264946977058590268120166260767),(840,231),(841,9335174021314005098704),(846,8486150854381987700785),(850,13577853039091116417041),(851,207),(872,136354878718048),(875,1135043461982617780),(886,15053083658781287170102),(894,29319845736435871566487583),(895,124523824041332732282282032),(912,123616834470152191827386402),(920,14351864145614343323654),(922,14499438098204019736582),(923,14647012050793696149510),(925,14942159955973048975366),(926,15089733908562725388294),(927,15089887040847405711394),(929,3514655),(930,3547451),(931,6936818045462168944774),(934,3318029),(940,282280554205729115229634494482),(943,118477903405421912725274630),(946,3449113),(949,3416349),(950,3514653),(952,3023135),(957,3547423),(958,827009236169938983353821290570),(960,14499591248083033849922),(965,2951834876848101343246),(968,297140974714950986839901093940),(971,3187015),(973,3383611),(974,3416379),(976,3121467),(977,3350845),(984,3547457),(988,3285347),(989,3285357),(991,15052993570294320398402),(992,57128644878783260614418486),(996,34156139261164601313984526),(998,3481935),(999,3514703),(1001,1012669107979486760398422941730),(1002,282280555275775397087943393298),(1008,8855405529915917942896),(1009,1558361475654434842),(1012,138552827412583),(1014,3514715),(1017,1035908187906162790),(1020,34155069282443883503108113),(1022,3579082731499056414794),(1027,1116972981198831736),(1030,3383655),(1034,3416427),(1040,282280555164973319511150526504),(1049,8080642278820653785222),(1062,1441187618846343197),(1066,3383659),(1107,2951834876848101343249),(1123,2914918868503522131982),(1141,101167352135815),(1144,837749804301860922),(1146,864771402066083904),(1155,1008886590141939808),(1159,2031798),(1165,4169450593402942357552),(1167,1135006073687965820),(1169,118209782366343),(1188,9187577558973267247304),(1248,131953610063959),(1254,8634098644228005576842),(1283,136355147202666),(1300,4169319985712931749905),(1302,12322934001327489499206),(1305,16644882646),(1306,3383583),(1308,2398346975798534291481),(1313,1288079525166702614),(1318,8264979067335235330075),(1320,8486484160886587252763),(1324,118207567044691),(1331,138555109982332),(1333,15436791929),(1334,1288079525166702606),(1336,123615100291544634567647238),(1337,15436529785),(1338,16644882614),(1340,827009236169709322316370542671),(1341,968374535870169230),(1346,708171223601909578370112487526),(1351,3121505),(1355,3514721),(1358,3579078221848289452046),(1359,1441187618846318617),(1361,3383643),(1362,2892123),(1365,309519165923766794971609792538),(1366,1134987379708313724),(1373,1040432131183337622),(1375,3416445),(1376,14315123807345938333762),(1384,986391133402873998),(1385,986407080079843475),(1386,824241204979908742),(1389,842269348257251467),(1394,3383631),(1397,3416411),(1401,2951834874649078087697),(1402,75264635291046463315312792),(1406,8486340029205837258813),(1408,986394433816969373),(1415,8486340030308973068315),(1416,1121502422705234089),(1418,3481969),(1420,1135030266030686301),(1425,2398346977999235465242),(1436,981904030141407378),(1437,14020088508102268911676),(1438,8486470663288824971407),(1439,8486470663288824971398),(1452,1116998273120706712),(1461,1715930838837313578),(1470,869297544030929050),(1473,4169450606599229636687),(1479,309519165923766794971811274812),(1480,136905573990569),(1481,118211594494102),(1485,104576695564622343550132250),(1487,120410617782426),(1491,32342160285471893740576790),(1493,1292566082363932698),(1494,1121520016703504534),(1498,3579064711052628934670),(1500,3394610782210705539094),(1504,104576031414278396255133725),(1505,3579064711049407315990),(1506,3579064711049407315982),(1507,69521204589669852747317382),(1510,12765709902292852490266),(1515,13577312604388663763017),(1520,9335151511563212128460),(1521,13577312604388730871887),(1530,16107618416),(1533,98416425255046),(1543,37783101309046965024546833),(1549,4612172457219889520669),(1552,8486475169637500305608),(1553,1585329197751697487),(1554,130307229155533),(1556,8486430125394151014583),(1560,1121520017039089872),(1563,136355549855856),(1565,74960485190077466081837190),(1569,102266997989527),(1575,2434136767347830231678982132613144),(1588,75264118786712700272099528),(1592,104576695564619044209549341),(1594,8744265641681048010800),(1597,6789226074074862731402),(1603,131956831862896),(1605,981886983818403975),(1609,34156102444244244965580829),(1611,7932924197847889428614),(1613,2398346976348290105366),(1614,34156139369251542462447686),(1615,1139544860908806301),(1616,235),(1620,37222603098597377640259602120770150536),(1621,1585329197751664719),(1627,4169432579004432842800),(1630,1135043461982617789),(1631,136355548913776),(1632,12322934001327489499150),(1640,986391134678106271),(1647,972895730301067417),(1657,10671480967),(1659,117570471193471488694116358),(1661,3579082725447916797974),(1664,824256600088977543),(1673,4612172460518827057181),(1679,864778549428609088),(1680,4361178634399294756335854894129287),(1681,8043618171438351753274),(1682,1441220604597854264),(1684,1441220604597854256),(1685,995415378779332754),(1689,833262149740863630),(1693,968389380350853254),(1699,12322906976431257542726),(1700,12322906976431257542670),(1702,968370137823658119),(1704,968374537145409671),(1708,9335151511563211866284),(1709,8855491084563197567006),(1711,65289927304997658451706002),(1715,9187577558973266985127),(1720,126456052301854),(1722,12765628834750780792858),(1729,134704335896755),(1736,8597218685024632193230),(1744,8855364996965891448886),(1745,1008925627905581208),(1750,7121262955002826727478),(1755,8486470661086043488339),(1757,37783101309046415268732945),(1759,37783101309056311812915229),(1762,9298239962829606625341),(1763,75264635363083714307678358),(1773,13355924648408021327914),(1774,8486484144393913065499),(1775,6715326496793754263686),(1776,126458871070816),(1777,37783211917454912755327005),(1780,1139540463198101692),(1791,15705333935),(1810,1040432681274720431),(1816,1139513522210095258),(1822,8855419025868774957083),(1824,828762948898177171),(1827,241),(1829,8265123242997524987979),(1833,1008905284121591904),(1838,1035926881885814886),(1849,842273747645841542),(1851,13578388967448719925321),(1853,123315045737123898500644930),(1858,12987070839973862924305),(1861,136354878455872),(1869,12765583798204147130397),(1876,981871590655615111),(1877,950361788171845811),(1886,455617246170867498827846647839),(1889,4612122917624860860447),(1894,8855491110951476633678),(1896,136354878177310),(1907,15436529779),(1914,128658296430698),(1915,136355549462640),(1916,126456052252696),(1918,126458468679770),(1919,63475689917244338323857497),(1920,136354878406714),(1922,138553901891708),(1923,136355549724784),(1931,69521167673662056447795350),(1933,9298140900131283918875),(1935,1585335794821455960),(1936,1022435325195247754),(1941,131956831314032),(1947,74961665925842512922214550),(1952,128658297241706),(1956,131956832125040),(1957,126458199769116),(1958,136354878668890),(1961,824252750724522122),(1963,138553901154425),(1968,954879131560116373),(1971,126456320933946),(1972,69291121041790809157195973726378098714),(1977,12765561280206010277919),(1978,136354878570574),(1981,126458468417626),(1983,282280554095039643588122443799),(1985,104881067035475740862144538),(1986,104881066652667023689203735),(1987,10671497359),(1991,126458870571104)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2456446 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe5c51c80911ded 0x2844ab800912e2 0x78444e898b00ae 0xa4470832d03b6) (w 0x12607f80728013 0x2600486911e55 0x3caa02bc53f197d 0x116c4b8807301fe)) (q (w 0x238471e800d0fc2 0x246e28029065a 0x1b944ab801d1316 0x22741598a1c8123) (w 0x378c07a86b708fa 0x2444e484b91772 0x22fc4ed8a1f0b16 0x262c19688e11c7a))) (q (q (w 0x243728957003a 0x15c4e440918052 0xf0c79540578dc6 0x1b8c4e4832d0376) (w 0x12d415a80918122 0x2724372895700ae 0xa40f540578dc6 0x1b944ab801d0012)) (q (w 0x120c57940a180ae 0xf8415d85d7136a 0x150413e86550122 0x1f8402b88770142) (w 0x1b944ab86e31392 0x23840048e3d001a 0x3c1a006c32d0052 0x287a02bc4fd0a9e)))) (q (q (q (w 0x3c1c7a4803500d6 0xa419689db00ae 0x14427e8009117e 0x744e04035801a) (w 0xd60068051006a 0x14621582791bb5 0x15e0d8815904c5 0x87c028881b0ef6)) (q (w 0x1f5c3ed87b90f76 0x255c17281d680a3 0x12fc27e86eb1e0e 0x16142c484b300a2) (w 0x31c45e08563143e 0x38f445f8911015e 0xa4004889d11c2 0x19dc509842b0bea))) (q (q (w 0x26d419689db001a 0x3b417282fc80a3 0x1dec01881b112ae 0x22fc4ed80510fde) (w 0x3419688e11c7a 0x260148009113a 0x44464340319e92 0xd400480310116)) (q (w 0x1cda004c6a7001a 0xcc39d400d8066 0xd6019873c8063 0x2b02028c0330a55) (w 0xcc3df406b8066 0x28601987808123 0x1cd2057c0330e61 0xcc17d40c38066))))) (q (q (q (q (w 0x3460198790819f 0x95a073c03314e1 0xcc73d40ff8066 0x43e0198cf68203) (w 0x18020a5c0330ca5 0xcc62741698066 0x70601985208377 0x920e1c033051d)) (q (w 0xcc02940258066 0xce019806c80a7 0x176039805d17e9 0x962005c00b0ad9) (w 0xc54084406d86aa 0x72e00e8dac8213 0x61a0d0c1a11a55 0x646904187803a))) (q (q (w 0x73600e8efe8033 0x1b20ebc01d1875 0x1dec1a040038006 0x2182036c5cb1002) (w 0x250c4a0895d181e 0x198210fc95712aa 0x15c2116cee7019a 0x36c0664243816a)) (q (w 0x36e0748368819b 0x11c212bc67f0441 0x1cfa13cc0e905a2 0x2443d882ad153e) (w 0x17e41f28801196e 0x1ff406b8cab0af6 0x25244f8851f0916 0x281433a8a1f042a)))) (q (q (q (w 0x284436d8a25123a 0x112c13889e103b2 0x12cc05a831707a6 0x10dc15188a30452) (w 0x289416b8349068e 0x19fc1958a110db6 0x26441508279064e 0x25dc00e8d510456)) (q (w 0x9c612b86811376 0x19ec138811904ad 0x1ca138c07304af 0x32844bb84511bfe) (w 0x7643f1812c84fb 0x2784575867b01d2 0x2ab40d8860d0ee6 0x15d42b680a70286))) (q (q (w 0x11fc1918e2501da 0x1f8a053c07305c6 0x13d459f89e103b2 0xdfc55d89cf0456) (w 0x1e9c07680f51546 0xdcc0a183b71936 0x96c650836b0ada 0xd241a3891f1146)) (q (w 0x29c195827d067e 0x2644171835508de 0x29e0378073003a 0x122413b87070a35) (w 0x5cc55689cd0976 0x239c1bf834f02ee 0xd5413e8ca1014e 0xe640bb859281eb)))))) (q (q (q (q (q (w 0x43408984f3155a 0x3d2089c2e3003a 0xd1c48f811302f6 0x239c1aa827d067e) (w 0x5dc23940f5814e 0x3d41d1847f155a 0x29e17180a711ce 0x3d60bb81630159)) (q (w 0x158c2598d3b0fd1 0x6e40ec85ff0fda 0x1c33d86811376 0x5e44f089770286) (w 0x7407a899102ee 0x2572089c67f1422 0x44c0bb8977029e 0x8dc13987588227))) (q (q (w 0x4340d2808a829f 0x58e2458046821b 0xda0b9c6491705 0xeec65582f5081e) (w 0xde3d387f50772 0xcc3d182070715 0x3c42bf857d02d2 0x109c3cb806a82ef)) (q (w 0x2b9423c847707da 0xaa40bb85cb0fea 0x3c409383bb076e 0x1dec0ac8a6d036a) (w 0x2a74298852d0f62 0x52c5f141778916 0x5e615682a90c36 0x1a3c346827f006d)))) (q (q (q (w 0x43d381790772 0x203c0d983ed146a 0x2842bf855b0f2e 0x35242a685cb00d6) (w 0x2004417847908ee 0x14c429681770fa2 0x52c34640018916 0x52e3e8882f1a8e)) (q (w 0xcc40938a430715 0x1ec43bd83b90776 0x1dc40d8414b8296 0xd430d81550d1e) (w 0x52c102820904c6 0x1e5c3d1880f07da 0x15f402981690142 0x14c4296857f0b02))) (q (q (w 0x403f807d0916 0x172c55284048143 0x37406287748297 0xcbc19a8478818b) (w 0x25fc0ad895e81bb 0x1fc061875e82ef 0x30e0ac8a6d1486 0x5e618683010591)) (q (w 0x992026c04d1129 0x117c0f9417b8872 0x114a0d2c5a9016a 0x3a0dcc2030402) (w 0x65a007c3ab0752 0xf4420d41f38a8e 0x42c66f83490e26 0x81e32d837c840b))))) (q (q (q (q (w 0x82628f83e10a35 0x1cc00e867f0ca1 0x96e07685fe8457 0x32aa131c3770771) (w 0x31ec0394027804e 0x9f652689d084cb 0x22ac4aa813712ad 0x231a09bc9471282)) (q (w 0x2e6c4b7427f87c2 0xdc347428f92d2 0x1f4c04840378916 0x1bec29786ff1936) (w 0x2f0c51a857b0afa 0xa660ad8a4319f6 0x28b41ba87cd05fd 0xf8405d80b10e42))) (q (q (w 0x146c65b80c30122 0x1bcc37d85330a5e 0x3b436f851f0dee 0x1bf42be857b0532) (w 0x1d428e40b18916 0x35c3fa83e11546 0x172a03ac0b11956 0x70a058c4850b1e)) (q (w 0x2c4198873f02d2 0xeea061c3390163 0xac40b680a90f5e 0x209401b40a980f6) (w 0x89a01bc7a704c6 0x35e0b7857102f6 0x161c100820300b1 0x5b605a85a70812)))) (q (q (q (w 0x15920bdc5410b51 0x45409d41c38516 0x77c439420380e6 0x2743258688844f) (w 0x3ae07583b6813b 0x3d32131c69109b1 0x1a44060828b82b6 0x169c1218a328533)) (q (w 0x5240a18a251186 0x284408f8b0e8547 0x50c53586db016a 0x6ac14c80c10546) (w 0x16f208fc2630d22 0xa8e11f82998232 0x6ac039867b0071 0x98c3488a751466))) (q (q (w 0x79443942ab8182 0x4ba159c9e71132 0x3b428f80b7066e 0x147428a87d50566) (w 0x100c24584870eca 0x1dd425984dd07c2 0xb341da88c70f16 0x28a44f984fd0366)) (q (w 0x73465540b78856 0x22ec0ef89e70532 0x12cc09682cf011a 0x1e7457587f5013e) (w 0x1d2097c773146a 0x12fa03ac42b09fa 0x1fb4032809f0326 0x112c3a582530eda))))))) (q (q (q (q (q (q (w 0x1f6c00681290bfe 0x3bc45d82bf0422 0x8c42eb833700ae 0x1d44f382b303be) (w 0x1fc09781b101da 0x28a443980b700fa 0x27cc48489d70856 0x1b6c61b8f75140e)) (q (w 0x3a41cf800509fa 0xaac72386911942 0x28cc131811f0182 0x1a9c3488a750d22) (w 0x12fc01a87da801b 0xaac0068f56806b 0xe4039400d8d22 0x9fc28e40398356))) (q (q (w 0x5b42b28119084a 0x1e7404688bb0b4e 0xb3c05a81b30ee6 0x3cda03ac0e900b2) (w 0x89c3968119034a 0x22ec1b985a702da 0xe7c05a808d06b6 0x2de0748059059e)) (q (w 0x6040ef8cab13cd 0x8fc2d48b3f0a3e 0x1d0c54b81b101da 0x1ec43980b70f3e) (w 0x328401c86db00ea 0x391c61b81ab1eea 0x1d63538a33016a 0x2de09685870401)))) (q (q (q (w 0x1a44060807514cd 0x29d4006811f04c6 0x2ec0a7400d8d22 0xa541ae8d251a52) (w 0x1dcc51a879d0f4e 0x3e3a03ac15b06f6 0x22ea05dc37b0676 0x1fe460d887303be)) (q (w 0x1cc33a8c370c92 0x1b6c4eb837b0856 0x3bc3538f7481df 0xe436d89d70176) (w 0x1a44060828b140e 0x28cc1318ca1001a 0xe63488a750d22 0x2ee13d830b00e5))) (q (q (w 0x154408c843f11e1 0x36a077c23f0686 0x230c40385a1087e 0x279c353813c81b7) (w 0x36c15186db161e 0x8fc1a182430232 0x28cc0a180b504ce 0x98c38a86910292)) (q (w 0x3406081ab0072 0x8dc13980c281b7 0x1fd41ad8d2905de 0x1dcc51a879d0f4e) (w 0xdec0d88c9b0582 0x2cfa061c9191402 0x11bc06180ed0176 0x30e05a83150e2a))))) (q (q (q (q (w 0x30e06186a71371 0x1adc06585790e35 0xb3c02c82c901d2 0x2d43ce8abf06b6) (w 0x47e2378f168197 0x24c08f81c31371 0x6c419580ed0b52 0x32c3d487731a4a)) (q (w 0x2d41bd80c313de 0x2d405d85bc8127 0x3b40bd804c8177 0x1dcc69281b1066e) (w 0x2ec4f380cb0f52 0x24c1bd87150db6 0x1a4406080db1466 0x29d401c800d04c6))) (q (q (w 0x296478f400d8d22 0x28d457587f50abe 0x6ca01cc57f0ee6 0x2e4c1274025804a) (w 0x34745404d816a 0xb54062400d8d22 0x2bc02b8721097a 0x15f402980910066)) (q (w 0x1f403f814b0142 0x629880010a5a 0x7ca029c26b12c5 0x2a3c1ab4057800a) (w 0xcfc16d40938b96 0x2be07686028143 0x22a05dc6e113ad 0x10041fe408b8222)))) (q (q (q (w 0x306019851b0376 0x122c61180af08a9 0x27c0768db68187 0x31651a8aa31486) (w 0x10041fe842d0721 0x32ac28f80010376 0x15ec2be80c50fea 0x2424245842b0dfa)) (q (w 0x1b847958ef513e6 0x60ad84fd0dde 0x32e215857f0df9 0x3bd40008a110916) (w 0x3422186e11e56 0x3284039811509ce 0x1a4426b8e470d22 0x6d2000c6910176))) (q (q (w 0x2b94400877b0b72 0x85c0cb40bb8fea 0x3b0c78240db840e 0x88c2878326823f) (w 0x65c0f18513068e 0x172c2fb81988253 0x4a44bb857f02e6 0x1b9c0398259000a)) (q (w 0x258c4b8805312de 0x4be074813112da 0x1ddc25987cd0ef9 0x302082ca43020a) (w 0x32ac28f810501da 0x281427e80c50fea 0x1f403f8257123a 0x1bf43c5857b0afa)))))) (q (q (q (q (q (w 0x28640ec8a1f0916 0x3e145d340c182b6 0x56c0d58a1309be 0x3041bd857f0186) (w 0x3a409886ef0252 0x1cc002812f02b6 0xa541778f7e8183 0x1dec3a28d251486)) (q (w 0x214c15682a90f62 0xdec7668b3b0492 0x26d44d689bb047a 0x4a403940c39366) (w 0x1406080c3018b 0x4bc0748131062a 0x47c17581968183 0x30412c84ff0af2))) (q (q (w 0x1a4465080e9025e 0x3060008e47001a 0x39dc69282f901a1 0x2afc58a87a70e32) (w 0x2ec3b98777146a 0x17f2061c37b036a 0x209405f880d0c66 0x2f5c0fa8c9d105e)) (q (w 0x1ac3c4861507ca 0xaa4156810f0062 0xc60a981571236 0x20940788e770375) (w 0x147c57280c30176 0x1fc1f580dd010e 0x2c4449406b89fa 0x28d41fd87f50216)))) (q (q (q (w 0x274c48081b11936 0x1004614408786f6 0x146c44981bb0692 0x1f4655851f0066) (w 0xfec2ff81b3152e 0x1ac018808701da 0x163448d82ad0552 0xdec04986490b1e)) (q (w 0x13f4002812913c2 0x1cc4b383150dde 0x274c19a89a913b6 0x4c44ec89d71202) (w 0x3bf40068ca101d2 0x1a4472380010182 0xa5415688208003 0xcac129879d1d7a))) (q (q (w 0x7fc16080f90ee6 0xc61bd83151486 0x1fc04f80bd0069 0x17fc53681590fda) (w 0x160c01880ed00ea 0x4a44f8837b1556 0x13f44f18905062a 0x392c4e889ab000a)) (q (w 0x27ac03982810262 0x3a44f4843d1c8e 0x25a44f3827d1942 0x6348800d0002) (w 0x224192403381be 0x321c110837b0afe 0x198400280db0c7e 0xcc3378f7b1ece))))) (q (q (q (q (w 0xd60008691001a 0x18fc1108da10195 0x1402580170ca2 0x19847238f6701d2) (w 0x3401a80331ef6 0x46f080010d22 0x2c3c01240018d22 0x6ac4f989091176)) (q (w 0x5c2c888ba802f 0xce5d581b2804b 0xd62bc85a7002d 0x5c05d854301ad) (w 0x5e01a848b1846 0x28d40b487a700e1 0x2c3c0928033178a 0x35c2258afd1176))) (q (q (w 0x24244f981ab0436 0xbfc0fd4033806a 0xdcc15682a90d46 0x1f3407881270246) (w 0x4ac0d487c903ee 0x109402a84571982 0x54c587857300a2 0x15640d581430292)) (q (w 0x11424586e113e6 0x534390405589c6 0x1e7401b809100a2 0x1e2c3b98a35089e) (w 0x32ac27180550366 0x150c5f080bb0d6e 0x5c01983d30802 0x139444c8f61006a)))) (q (q (q (w 0x254023829d0982 0x27cc2ac86ef0e2a 0x3bd4795848b1212 0x1b8408a87f30cf6) (w 0x308c2a180ba802f 0xce2458579044a 0x226435d833101d5 0x150c08082050e42)) (q (w 0x51c01ac0d70802 0x1924012891b0066 0x27cc00b8a1106f6 0x3bd4795848b1212) (w 0x1b8408a87f30cf6 0x2bc03640178aa2 0x169c6118afd161e 0xa92012c48b0af2))) (q (q (w 0x6a4030800f0446 0x3e0b780670ae6 0x7ba019c34709f5 0x13942608f61001e) (w 0x9414e803b0b0e 0x1fcc33d8f2b012a 0xd2007c6e1022a 0x51c48d88bb0af2)) (q (w 0x28441bd864901f6 0x1e403d8873001e 0x1fcc33d8ef5002e 0x110c00681ab022a) (w 0x24244f980010aa2 0x1a44795848b0dc2 0x1a4426b80731c8e 0x144a007c69109ce)))))))) (q (q (q (q (q (q (q (w 0x105c65440178616 0x68c1e782f10076 0x4640858297009e 0x22c11f80ef173e) (w 0xd605a838505ae 0x15e428f8459016d 0xee05a8cfb1786 0xec07684371e2d)) (q (w 0x50c023c67b01d2 0x1e403d8863006a 0x96405a808b02c6 0x25b44b880530dce) (w 0xd600686750356 0x58c03f80e7008d 0x242450586ed0916 0x13f433a83150dde))) (q (q (w 0x1792023c0b50116 0x19ec07480591886 0x8fc5cf85c1044a 0x2d400b82d70ae2) (w 0xec24588be80a3 0xc3c076816f0696 0xb3c0a180b5167e 0x3c5a01dc0e900b2)) (q (w 0xec22c81190e0e 0x14433d80e908ba 0x19d405a808b008e 0x1a440078035001a) (w 0x91401e403b8002 0x78c23584651b46 0x1c9c074819717c2 0xb7404a867b004a)))) (q (q (q (w 0x1a41ad40258cea 0x15c416786b70286 0x57a01ec12d058a 0x6b407382f70382) (w 0x11e03e807f02a6 0x1c843ce82ef06b5 0x6c464d81c10ee6 0x179c2ff40539786)) (q (w 0x11c02980ed0a06 0x16342c7803d0966 0x19240a3891b0af2 0xdec33d80e91412) (w 0x1ec43980251e0a 0x27cc484850100f2 0x9647a486e70916 0x1a440d580350076))) (q (q (w 0x34000800f0cea 0x874189402580e6 0x1ca01ac0b505ba 0x11e0a1803b80a2) (w 0x15e438d87a106b5 0x4b401e86b7059e 0x2d40748ecd08ba 0x11c65080351376)) (q (w 0x391c01a89bb06f6 0x26c41408963001a 0x4348800f004a 0x3c348843c801f) (w 0xc7c0418098804b 0x21bc05f811917f6 0xa9c15882a91e2e 0x3ac12488530656))))) (q (q (q (q (w 0xf435b85790e32 0x3a4209845d00b2 0x27ac4f183150cf6 0xd44f8837b016a) (w 0xa04348807312d2 0x9434889e71c8e 0x3e000800d001e 0x434883450459)) (q (w 0x7c3304025801e 0x1454184811a808f 0x7406f40518a36 0x111c18482e880a7) (w 0x3a411640558a26 0x19e00e869100c3 0x22ac0ee86810165 0x198401c8a6d0706))) (q (q (w 0xb4c4ae82830d22 0x74033894b00e6 0x51c340863e8073 0xb4c2bf86910072) (w 0x2574033894b00e6 0xe600e89570456 0x2afc3fa80cf1e3d 0x1dcc51a84950922)) (q (w 0xe407681b1031e 0x6ac4ae857f0c92 0x253c03982d30456 0x19c141894b12ae) (w 0x1a4453989530dc2 0x5402a4039803a 0x1b8453a86610072 0x1a44074801d12a6)))) (q (q (q (w 0x1cc33d86910212 0x15634881088073 0xe603986750071 0x1a4401c801d1ecd) (w 0x19e02a80468073 0x14e348801d00a6 0xe400e8109005d 0xaf44a340698d22)) (q (w 0x740f480551296 0x1a43538ca10072 0x144a01cce4700a6 0x1ca034c4471d56) (w 0x8bc039406b853e 0x1c6680807280db 0x1ca00cc01900e5 0x2c4403940759a66))) (q (q (w 0x20e6e3807280fb 0x1ca043c61700e5 0x2b6c03940898e8e 0x26625b80728127) (w 0x1ca057c0e300e5 0x10cc03940b18c1a 0x2de6a680728167 0x1ca05dc2c300e5)) (q (w 0x26c039406380c6 0x2f60b280728137 0x1ca05fc15d00e5 0xcc03940c18226) (w 0x5e00b80728067 0x1a2039c11500e5 0x255200ac01d002a 0x1a602a801d1942)))))) (q (q (q (q (q (w 0x29d47738e470029 0x74034862d01d2 0x72c07d40158cfa 0x62c00e81c71156) (w 0x232c4a6806912ba 0x15400e89410072 0x19646ba4015802a 0x14c4a581510b02)) (q (w 0x1a400a8947091a 0x71c0e888ab10c2 0x1544a088cb129a 0x232a00ac039003a) (w 0x7400a803903aa 0xd4002401580aa 0x764453403981b6 0x3c6c47389bb10fa))) (q (q (w 0x125c10f405391ce 0x1544ab801510c2 0x540068ed080d3 0x32e00a850c8187) (w 0x33e59c8d2b032d 0x544a180251195 0x32a012c6a700aa 0x2372065c025036e)) (q (w 0x5400786e10d22 0x9606580250d4e 0x232c0008691008d 0x1a9c02a80151286) (w 0x5dc182897e8003 0x11e00a86a712f6 0x96401a80050189 0x261c35384cf0dce)))) (q (q (q (w 0xc9a065c015036e 0x23d40de84e9086e 0x3405a803b02de 0x5400781b70116) (w 0x17e4345403b8d4e 0xec4bf857f02e6 0x26440a286e704b2 0x6dc4c380e90196)) (q (w 0x25ec4c0898904ba 0x34007895f1316 0x43538ca1002a 0x1a44768400f804a) (w 0x1174002403b801e 0x142404a8041018a 0x3a2065c2dd0d22 0xf40a18f210092))) (q (q (w 0xdec05a82430b0e 0xf43488040807b 0xdec0a38579035e 0xec06588e71ab6) (w 0x234c47088d911be 0x5400788cd119e 0x9400086a71942 0x15400a823a8003)) (q (w 0x10343488202801f 0x71409b40258ac2 0x1a9c02a895d00d2 0x1a7401b403b8002) (w 0x351c0478ae5038a 0x2ed201bcc931212 0x29ec03c80370412 0x275c134842b01a6))))) (q (q (q (q (w 0x18a01bc117167e 0xf608b85511066 0x1b8477a803712d9 0x29ec7c3825509ce) (w 0x14dc01e826901a6 0x94377800f167e 0x45c03986a71942 0x84c34880df0002)) (q (w 0xe0401e8268801f 0x1a9c03981170836 0x3c0148213004b 0x92007c00101be) (w 0x84c02a894d0136 0x3a2a007c001001e 0x15400a8943036e 0x3a141f08182806f))) (q (q (w 0x328413880431312 0x994265897f09d2 0x66c0b38865192e 0x25ec0e2805f033a) (w 0x6dc0458d1f14f6 0x544a181170d4e 0x32840a2403d80aa 0x1a9c0db800f006a)) (q (w 0x10602a80151286 0x12cc3fa8aa31d35 0x322c1638b3f1846 0xf4457804112fe) (w 0x22c68f8a7b006e 0x25ec4af8001022e 0x250c0db86a704ba 0xa040078055002a)))) (q (q (q (w 0x544a181b7130e 0x3a4025403780aa 0x15400f80050072 0xec34880398d4e) (w 0xee007890f1942 0x2d641a9826f00e9 0x9941508019007b 0x33cc05b8ca11246)) (q (w 0x54086813b000e 0x3a406240198d22 0x248a020cca1012a 0x2cfc21b8ca104f2) (w 0x21a021c0b51e2e 0x2cfc56a84b30522 0x50c1474049822e 0x2a8c02480b71942))) (q (q (w 0x259c2bf8c230fea 0x434353896312ee 0x12461189a88097 0x2c642ff87ed152e) (w 0x21c02f80f50286 0x45c353801515aa 0xdec1958b2280bf 0x9c41328143059e)) (q (w 0x17c00380b71246 0x10c00280410096 0x45c01b86a7021a 0x4007803b0032) (w 0x12e2ec803b8d22 0x17e348803b1465 0x78c2d385670131 0xb740418349068e))))))) (q (q (q (q (q (q (w 0x8cc57a81e280c7 0x33c03181030636 0x5c07482af01aa 0x18e65082dd012a) (w 0x303c7a581c510e5 0x26c4324848b1a26 0x1b9c7a08f0512da 0x18c12c80370d4e)) (q (w 0x3c01d804b00be 0x1a4465080150002 0x3c00c8f06806f 0x402a803712ae) (w 0x2a8c00380488033 0x172c19587f504ca 0x148a01dc57f01fa 0x29ec45f81431f06))) (q (q (w 0xec12a8f87038a 0x1042158a1f06f6 0x45c021800513b6 0x262c7a489b50052) (w 0x255c0008971002a 0x1a9c00c800f00aa 0x1a4401b8ca11426 0x6414089e68033)) (q (w 0x22e40e2816a8053 0x27a42098e4b1836 0x274402089f11942 0x10a01bc9eb000a) (w 0x1b440148037022e 0x1a9c00a898112d2 0x15400c894d0002 0x92000c691001e)))) (q (q (q (w 0xd42007c6a70aa2 0x13041fe84110d26 0x14fc5d680b90a36 0x19407081908033) (w 0x1a8c04e84010122 0xd6c3a686130c52 0x2c54105873f0e26 0xccc3b5879d102a)) (q (w 0x1ddc129832b0662 0xd041608c9b0ee6 0x77c5878afd1176 0x261c46e853f0146) (w 0x27cc484896d002a 0x1a9438940298002 0x31c3bb832b162a 0x11401488730a7a))) (q (q (w 0x261c4d887f31412 0x3b465086e111ba 0x2b4c102802d0032 0x1cc29f8033002a) (w 0x435384d91dce 0x3dcc57e8f828033 0xd4461885790b62 0x12cc262831d0822)) (q (w 0x2eb405c82690a36 0x261c000853f0d4e 0x29444eb896d002a 0xa45148872806f) (w 0x1146508a090856 0x44408587f3005a 0x275c528803701da 0x6437088dd1362))))) (q (q (q (q (w 0x3b9c019801500e6 0x6626c80010d4e 0xa60ef81e51509 0x66795801909ad) (w 0x135c00c800f1dcd 0x123c3e78a78801f 0x2bf443980d30bfe 0x7240e98bad1bba)) (q (w 0x135c29f8025022e 0x254c4c3896d1362 0x15400a800f0dc2 0x6426c86a70002) (w 0xc6c0cf400f9e56 0x2d41c680591b22 0x66284853f0086 0xa02012c59b030d))) (q (q (w 0x3c03380c30032 0x472016c0010d4e 0x17fc19582cf11d6 0x1e743d3884d011a) (w 0x1d0c5878f4b15fa 0x77c0f28773146a 0x254c4b689870052 0xa600a88dd00aa)) (q (w 0x132c1be837318e9 0x303c45d8a110b3a 0xac403d848f0952 0x2824294802910e6) (w 0x3400c8ca10a12 0x23744c3896d1362 0x15400a802d12a6 0xa6000800f0d4e)))) (q (q (q (w 0x34016c0191e91 0x54014895711c2 0x3c353800100aa 0x138400282848053) (w 0x1fe443086610067 0x3414188ab06f2 0x232c4ab802f128e 0x15400a89431282)) (q (w 0xa400786a70002 0x262403d8046806f 0x54467897b10ca 0x1ec03b403b8d4e) (w 0x259c431896f0562 0x10635388cd12c6 0x10e4348c0f1365 0x10ac3f6825b0061))) (q (q (w 0x21c443a815b013e 0xc61bd885b10da 0x303c694813911bd 0x10402180310562) (w 0x14c17884b30076 0xcc0628c310536 0x4c4353853f000a 0x3c0008ca101d2)) (q (w 0x15ba018c0370052 0xc41404037870e 0x8d420f403b8186 0x276c4da853f0066) (w 0x238450983971e92 0x40618ca10076 0xee014800f0d4e 0x328407480370005)))))) (q (q (q (q (q (w 0x282c4b6800d0062 0x54014803b11ba 0xf2001c00f0002 0x2cf402684f702f2) (w 0x2d408b80f71e2e 0x1a9c02a8015003e 0xc00780011466 0x74c6dd8872801b)) (q (w 0x3c144c3896d1362 0x9647a080250dce 0x1a9c00a80190392 0x18401685091942) (w 0x1a9c000800d1942 0x2da006c003001e 0x58200cc1d70312 0x360c19483230572))) (q (q (w 0x9600a84cf04c2 0x302014cdbb007d 0x2cfc0e78029004a 0x281c00c8007010e) (w 0x74c0e48ca101d2 0x3c040028117021a 0x3dd45198e8b186e 0x4353801514ea)) (q (w 0x660068003001e 0xe4019829b043d 0x546508661000a 0x3c353800100aa) (w 0x682012c019001a 0xe1c0c380370a4a 0x5e65080e9002e 0x5435383bd050d)))) (q (q (q (w 0xc605b8c96805b 0x3d047a5802b1e09 0x2afc01680311dfa 0x1e9c3d4879b1546) (w 0x62419581d3076e 0x5c14380ad04ca 0x1a9c001800d0392 0x3c0128ca1002a)) (q (w 0x218a015c0010032 0x1b9c1a682590066 0x25bc45689771a46 0xa1c4b8896312da) (w 0x30c2016c0150d4e 0x14fc0028117178e 0x26c40148f488063 0x9647a08f050dce))) (q (q (w 0xa1c00381d30062 0x1a9c00b802d002a 0x9465080030392 0x4007800d0032) (w 0x1b9c01489b0800f 0x9647a08f0503a6 0x1c015808b0012 0x72400b8287005a)) (q (w 0x3400186a7002a 0x6400780251942 0xbc461840018002 0x2001c53f016a) (w 0x241a000ce470d22 0xd5400040078b7a 0x3658080008013 0x2141c9807d0495))))) (q (q (q (q (w 0xb64000400f8002 0x5e1658000802b 0x200cc17f0001 0x5c4000402582fa) (w 0xae1b380008053 0x2016c3630001 0xdbc000403186d6 0xe61b68000806f)) (q (w 0x201dc3710001 0x173c000403d85c6 0x10619e8000807f 0x2021c2e70001) (w 0xd84000404585c2 0x1261cd8000808f 0x2025c3650001 0x1f04000404d86b2))) (q (q (w 0x156120800080a7 0x202fc41d0001 0x50400040618852 0x2600480fe80c7) (w 0x2032cb7d0001 0x122400040678472 0x1ce24c800080d3 0x203ace310001)) (q (w 0x14e400040778a6a 0x1ee29d800080f3 0x2041c0890001 0x9b400040858126) (w 0x2262c98000810f 0x2046c56d0001 0x6c000408f8192 0x24622d80008037)))) (q (q (q (w 0x2049c1330001 0x2c4000406f80de 0x26e05980008133 0x204ec2f30001) (w 0x97c00040218042 0x8e0118000813f 0x2009c0130001 0x6fc00040a3993e)) (q (w 0x2c613b8000815b 0x2059c0bb0001 0x39400040b799a2 0x30606c80008177) (w 0x2061ce730001 0x2c00040c5820e 0x31e56880008017 0x205fc0bf0001))) (q (q (w 0x13ac00040c9856e 0x29e05380008197 0x13a000c05d0001 0x3562027c0590056) (w 0x17616e8447008e 0x104353804f0cc1 0x13e7738ca101d2 0x33420c827b0371)) (q (w 0xd453a40d1816a 0xd63538ee70cc2 0x34436b83a50b0d 0x34620c845d016a) (w 0x308401687070789 0x1b410c83d3173e 0x69c10c400d801a 0x2d401b8243173e))))))))) (q (q (q (q (q (q (w 0x261c0f8802680db 0x1ba431f82210ca2 0x116428f87071bc2 0x1b40148019002e) (w 0x10640688307001a 0x2d4066805908ba 0x32840748001003e 0xd4353804f1dce)) (q (w 0x164519400d8cc2 0x3407484d9007a 0xae404e401f9942 0xc446b34027868e) (w 0x20c126833f1c82 0xfc06280bb004a 0xd6006801f004e 0x135c37089230fe5))) (q (q (w 0xd401d8099004a 0x134c04e404f801a 0xdcc6df8a1080db 0x21ca041c0370192) (w 0x13a405e832b0152 0x20c00c80c3011e 0x3bd44c388dd1176 0x8403386e109ce)) (q (w 0x24400e8ca1009e 0xd435380270036 0x2f2027c00d003e 0x13c21e408389d2) (w 0x13a40118194809f 0xecc011c20f0512 0x14a403984d10132 0x6c027803d00be)))) (q (q (q (w 0x3a400f8027006a 0x391c006801d1942 0x1e0038806801b 0x3e031803f001d) (w 0x20040298609058d 0x3be4655842b0ffa 0x147c31f86511ef6 0x7b405580a306e6)) (q (w 0x402b80050996 0x144c02184b3019e 0x3a4773844705ba 0x29d400786a71942) (w 0x14265401b801a 0x144c146802d019e 0x3a400d8ee7088e 0x29d400686a71942))) (q (q (w 0x55413a80088037 0x35245e6863900fe 0x2b94551885502b2 0x51c40087f50ef6) (w 0x1924215857f0b96 0x19441108f7b0916 0x35c46508c870c7e 0x3784006801b0d4e)) (q (w 0x2cc65e40099c8e 0x1c05d80870016 0x11bc1d789230116 0x1bc01e80b100d2) (w 0x3465080e909b2 0xcfc04e40078012 0x9c01f818d049a 0xfc06280ba8037))))) (q (q (q (q (w 0x440248076803f 0x21cc04182688023 0x50c01888a70042 0x122c21580c90092) (w 0x3bd446e89d71cba 0x24465086e109ce 0x9c04a8011003e 0x1a842ae401189ae)) (q (w 0xe843fa85eb1546 0x2844215857f1846 0x1b842738ef513ae 0x1a9c00680910022) (w 0x391c00480071942 0x3da41924011887a 0x2c0a183731632 0x12cc00f808d00e6))) (q (q (w 0x111c058804d0116 0xf40068ca101d2 0x391c048806f08de 0xb600480070022) (w 0x2fc046809f171d 0x248c259803f041e 0x13472980a70116 0x27a403084470162)) (q (w 0xb44e88ca101d2 0xf4013801d001a 0x391c048806f08de 0x1e00480070022) (w 0x1c004c0c11465 0x391c01f805c801b 0xb606086608023 0x3d4c0634035800e)))) (q (q (q (w 0x30a00dc0410036 0x6c05b8021010a 0x135c058401b8136 0x304021cca101d2) (w 0x1c00680350036 0x36023849e800f 0x11c01accbd055d 0xc601a80308093)) (q (w 0x19242158b6b0e31 0x18fc32882211ef6 0xabc35b8175190e 0x1f41b98047025a) (w 0x2b4128803f049a 0x14246508e470d4e 0x2d42f28c68806b 0x2e4418b8d5e808f))) (q (q (w 0x1941148661012e 0x79c01a80550076 0x3b9c72380ad001e 0x1162007c00714ea) (w 0x5d46af40358a7e 0x154c0f38661012e 0x3b9c00780070a12 0x377c0c28050809b)) (q (w 0x1461881e11d52 0x79c0268661012e 0x29d40078ee70d4e 0xc74178400f800e) (w 0x13c410a404d87c6 0x14fc1f182f1009a 0x4fc20a8390809b 0x1341498c3107aa)))))) (q (q (q (q (q (w 0x4d4090404d8a7e 0x2d411f8059008e 0x142435386610a7e 0x11e0038a751dce) (w 0x1982001c0030cc1 0x159c0968017006a 0x3b9c28486a70006 0x11c00c800714ea)) (q (w 0x65c02a81a08007 0x391c0088513070e 0x462848ca10d4e 0x261a00bc5190429) (w 0x18fc37480a50bf6 0xdcc01781db01e6 0x5c18b80390112 0x40198c3105e2))) (q (q (w 0x391c0078661000a 0x4428480610d4e 0x1c53a8ee70006 0x28a405240019ae2) (w 0x19447bd80330856 0x50c64386610c7e 0xc04b80011ae2 0x3b9c72386a71942)) (q (w 0x6016800714ea 0xf2001c31909a5 0x28ca002c015001a 0x1d412682b9015e) (w 0xfc6508001000a 0xebc02440058082 0x426c803d0126 0x160028ca101d2)))) (q (q (q (w 0x400284d90119 0x32c05084d6800b 0x9c01f801f049a 0x2e41a8400d8002) (w 0x652007c53f0102 0x91c222805b0006 0x19c0098289001e 0xdc01d80450042)) (q (w 0xea001c08d004e 0x135a007c01300ce 0xc0078011809a 0x14013800d011a) (w 0x32843538001000e 0xca418181f88007 0xa002c01d0642 0x1c42aa40039c8e))) (q (q (w 0x248c1e983d9184a 0x946f480bb0cda 0xac01f8ca10002 0x3e00380030096) (w 0x1364058806b015d 0x32840748001001e 0x3e001802b0082 0x136403c855300f5)) (q (w 0x32840748001001e 0x3e72380030082 0x248c0fe820d0009 0x2c2a980b31466) (w 0x3a426c803d00e6 0x3284000800f0006 0xf41d78030800b 0x3a4000800509b2))))) (q (q (q (w 0x34002c00f1942 0x4c04a8420801b 0x643f9400f804e 0x1a9c0264015804a) (w 0x135c3708923002a 0xc0008007001e 0x8c039400f800a 0x139401981ea802b)) (q (w 0xecc00a80990162 0x111c00585530d4e 0x74007807300c2 0x1c0018ca101d2) (w 0x2e0068001000a 0x6406180bd03d5 0xc006801d0052 0x4c03683190692))) (q (q (w 0x1401e802700ce 0x440058001000e 0xf403386a70026 0x1401380070016) (w 0x24001ce470002 0x1400d8042800b 0x1a4400080030182 0x0)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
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
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2937 := (m.lowC 56 0 [57, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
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
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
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
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h23 h59 h80 h95 h97 h119 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u55 := (R u119 Z2806 119)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u125 := (R u127 (R u119 Z3254 119) 127)
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2456446 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z3764,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u82 (R u65 Z864 65) 82),Z4149,(R u82 (R u65 Z864 65) 82),(R u82 (R u65 Z864 65) 82)⟩,Z1799,Z2623⟩,⟨⟨(R Z323 u23 23),Z3919,(R Z323 u23 23),(R Z323 u23 23)⟩,(R u18 Z1095 18),(R Z2006 u111 111),(R u127 (R u119 Z2852 119) 127)⟩,⟨⟨Z542,Z3997,Z542,Z542⟩,(R u82 Z1316 82),(R u59 Z2178 59),(R Z3097 u64 64)⟩,⟨⟨Z665,Z4070,Z665,Z665⟩,Z1509,Z2333,Z3491⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3817,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z938 u23 23),Z4165,(R Z938 u23 23),(R Z938 u23 23)⟩,(R u98 Z1841 98),Z2682⟩,⟨⟨Z349,Z3938,Z349,Z349⟩,(R u119 Z1171 119),Z2046,(R u59 Z2926 59)⟩,⟨⟨Z568,(R Z4017 u23 23),Z568,Z568⟩,(R (R Z1389 u95 95) u123 123),Z2224,Z3221⟩,⟨⟨(R u80 Z709 80),Z4097,(R u80 Z709 80),(R u80 Z709 80)⟩,Z1539,Z2362,Z3596⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3860,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z999 82),(R Z1899 u97 97),(R u119 Z2730 119)⟩,⟨⟨(R u1 Z424 1),Z3958,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1222,Z2091,Z2990⟩,⟨⟨Z615,Z4034,Z615,Z615⟩,Z1425,Z2256,Z3335⟩,⟨⟨(R (R Z776 u95 95) u111 111),Z4116,(R (R Z776 u95 95) u111 111),(R (R Z776 u95 95) u111 111)⟩,(R u80 Z1646 80),Z2381,Z3642⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3901,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1058,(R u98 Z1938 98),Z2793⟩,⟨⟨Z472,Z3977,Z472,Z472⟩,Z1273,(R u34 Z2126 34),(R u63 (R u59 Z3029 59) 63)⟩,⟨⟨Z645,Z4051,Z645,Z645⟩,Z1478,(R (R Z2300 u47 47) u61 61),Z3427⟩,⟨⟨(R u80 Z819 80),Z4132,(R u80 Z819 80),(R u80 Z819 80)⟩,Z1746,(R Z2538 u97 97),Z3725⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3773,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u18 Z890 18),Z4153,(R u18 Z890 18),(R u18 Z890 18)⟩,(R u34 Z1803 34),(R u119 Z2632 119)⟩,⟨⟨Z333,Z3924,Z333,Z333⟩,(R u82 Z1113 82),Z2016,(R (R Z2880 u55 55) u64 64)⟩,⟨⟨Z547,Z4005,Z547,Z547⟩,(R u82 Z1325 82),(R u59 Z2190 59),Z3117⟩,⟨⟨Z669,Z4074,Z669,Z669⟩,Z1516,Z2338,Z3505⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3829,(R u65 Z129 65),(R u65 Z129 65)⟩,Z952,Z1860,Z2696⟩,⟨⟨(R Z377 u16 16),(R Z3943 u23 23),(R Z377 u16 16),(R Z377 u16 16)⟩,Z1197,Z2055,Z2948⟩,⟨⟨Z581,(R Z4022 u23 23),Z581,Z581⟩,(R (R Z1393 u95 95) u123 123),Z2232,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z722,Z4104,Z722,Z722⟩,Z1545,Z2367,Z3615⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3873,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1010 82),(R Z1904 u97 97),Z2755⟩,⟨⟨(R u65 Z441 65),(R Z3963 u23 23),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1231,Z2102,Z2997⟩,⟨⟨Z621,Z4039,Z621,Z621⟩,Z1430,Z2261,Z3357⟩,⟨⟨(R u80 Z807 80),Z4120,(R u80 Z807 80),(R u80 Z807 80)⟩,(R u34 (R u1 Z1666 1) 34),(R (R (R Z2458 u16 16) u47 47) u64 64),Z3680⟩⟩,⟨⟨⟨Z276,Z3906,Z276,Z276⟩,Z1065,(R u98 Z1949 98),Z2800⟩,⟨⟨(R Z510 u66 66),(R Z3981 u23 23),(R Z510 u66 66),(R Z510 u66 66)⟩,Z1282,(R u34 Z2134 34),(R u63 (R u59 Z3036 59) 63)⟩,⟨⟨Z650,Z4056,Z650,Z650⟩,(R Z1494 u95 95),Z2311,Z3451⟩,⟨⟨(R u80 Z823 80),Z4136,(R u80 Z823 80),(R u80 Z823 80)⟩,Z1764,(R u34 (R u18 Z2560 18) 34),Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3800,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u82 Z903 82),Z4157,(R u82 Z903 82),(R u82 Z903 82)⟩,(R u98 Z1826 98),(R Z2644 u123 123)⟩,⟨⟨Z341,Z3929,Z341,Z341⟩,(R u82 Z1121 82),Z2025,(R u119 Z2891 119)⟩,⟨⟨Z554,Z4009,Z554,Z554⟩,(R u82 Z1332 82),Z2205,(R Z3121 u123 123)⟩,⟨⟨(R Z692 u16 16),Z4078,(R Z692 u16 16),(R Z692 u16 16)⟩,Z1529,Z2345,Z3525⟩⟩,⟨⟨⟨Z146,Z3841,Z146,Z146⟩,Z964,Z1872,Z2710⟩,⟨⟨(R u1 Z408 1),Z3947,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1202,Z2062,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R Z590 u16 16),(R Z4026 u23 23),(R Z590 u16 16),(R Z590 u16 16)⟩,Z1406,Z2241,Z3317⟩,⟨⟨(R (R (R Z747 u16 16) u31 31) u47 47),Z4108,(R (R (R Z747 u16 16) u31 31) u47 47),(R (R (R Z747 u16 16) u31 31) u47 47)⟩,Z1551,Z2371,Z3619⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3878,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1023,(R u34 Z1916 34),Z2762⟩,⟨⟨(R u65 Z449 65),Z3967,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1241,(R Z2111 u97 97),Z3013⟩,⟨⟨Z628,Z4043,Z628,Z628⟩,Z1441,Z2269,Z3382⟩,⟨⟨(R u80 Z811 80),Z4124,(R u80 Z811 80),(R u80 Z811 80)⟩,(R u34 (R Z1729 u2 2) 34),(R u80 Z2474 80),Z3688⟩⟩,⟨⟨⟨Z288,Z3910,Z288,Z288⟩,Z1076,Z1959,(R u127 (R u119 Z2837 119) 127)⟩,⟨⟨Z517,Z3986,Z517,Z517⟩,(R u18 Z1296 18),(R u98 Z2151 98),(R u59 Z3073 59)⟩,⟨⟨Z654,Z4061,Z654,Z654⟩,(R (R Z1499 u95 95) u125 125),(R (R Z2325 u111 111) u125 125),Z3460⟩,⟨⟨(R u80 Z828 80),Z4140,(R u80 Z828 80),(R u80 Z828 80)⟩,Z1780,(R u98 (R u82 Z2586 82) 98),Z3745⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3808,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u82 Z910 82),Z4161,(R u82 Z910 82),(R u82 Z910 82)⟩,(R u98 Z1836 98),Z2664⟩,⟨⟨Z345,Z3934,Z345,Z345⟩,(R u119 Z1162 119),Z2033,Z2912⟩,⟨⟨Z558,Z4013,Z558,Z558⟩,Z1369,(R Z2220 u123 123),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨(R Z697 u16 16),Z4085,(R Z697 u16 16),(R Z697 u16 16)⟩,Z1534,Z2357,Z3582⟩⟩,⟨⟨⟨Z172,Z3849,Z172,Z172⟩,(R u18 Z983 18),Z1887,(R (R Z2724 u55 55) u61 61)⟩,⟨⟨(R u1 Z417 1),Z3952,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1213,Z2076,Z2966⟩,⟨⟨(R u80 Z604 80),(R Z4030 u23 23),(R u80 Z604 80),(R u80 Z604 80)⟩,Z1418,Z2252,Z3323⟩,⟨⟨(R u80 Z751 80),Z4112,(R u80 Z751 80),(R u80 Z751 80)⟩,(R (R (R Z1630 u16 16) u31 31) u64 64),Z2377,Z3635⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3896,(R u65 Z232 65),(R u65 Z232 65)⟩,(R Z1046 u23 23),(R u34 Z1924 34),Z2783⟩,⟨⟨Z459,Z3972,Z459,Z459⟩,Z1262,Z2117,(R u63 (R u59 Z3019 59) 63)⟩,⟨⟨Z633,Z4047,Z633,Z633⟩,(R (R Z1469 u31 31) u61 61),Z2276,Z3405⟩,⟨⟨(R u80 Z815 80),Z4128,(R u80 Z815 80),(R u80 Z815 80)⟩,(R u98 Z1739 98),Z2488,Z3704⟩⟩,⟨⟨⟨Z300,Z3915,Z300,Z300⟩,(R u18 Z1083 18),(R (R Z1983 u47 47) u55 55),(R u127 (R u119 Z2846 119) 127)⟩,⟨⟨Z531,Z3993,Z531,Z531⟩,(R u18 Z1303 18),(R u98 Z2158 98),(R u59 Z3080 59)⟩,⟨⟨Z659,Z4065,Z659,Z659⟩,Z1503,Z2329,Z3465⟩,⟨⟨(R u18 (R u1 Z838 1) 18),Z4145,(R u18 (R u1 Z838 1) 18),(R u18 (R u1 Z838 1) 18)⟩,Z1792,(R u59 Z2602 59),Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3765,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u82 (R u65 Z866 65) 82),Z4150,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,(R u34 Z1800 34),(R u119 Z2626 119)⟩,⟨⟨Z329,Z3921,Z329,Z329⟩,(R u82 Z1103 82),Z2011,(R u119 Z2855 119)⟩,⟨⟨Z544,Z3998,Z544,Z544⟩,(R u82 Z1319 82),(R u59 Z2180 59),Z3111⟩,⟨⟨Z666,Z4071,Z666,Z666⟩,Z1510,Z2335,Z3493⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3823,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z948,Z4166,Z948,Z948⟩,Z1850,Z2690⟩,⟨⟨Z353,Z3939,Z353,Z353⟩,(R u119 Z1174 119),Z2051,(R u59 Z2927 59)⟩,⟨⟨Z569,(R Z4018 u23 23),Z569,Z569⟩,(R (R Z1390 u95 95) u123 123),Z2228,Z3222⟩,⟨⟨(R u80 Z711 80),Z4099,(R u80 Z711 80),(R u80 Z711 80)⟩,Z1540,Z2363,Z3604⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3861,(R Z193 u66 66),(R Z193 u66 66)⟩,(R u82 Z1000 82),(R Z1900 u97 97),(R u119 Z2739 119)⟩,⟨⟨(R u1 Z426 1),Z3959,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1224,Z2093,Z2992⟩,⟨⟨Z618,Z4035,Z618,Z618⟩,Z1426,Z2257,Z3337⟩,⟨⟨(R u80 Z804 80),Z4117,(R u80 Z804 80),(R u80 Z804 80)⟩,(R u80 Z1649 80),Z2435,Z3644⟩⟩,⟨⟨⟨Z244,Z3902,Z244,Z244⟩,Z1059,(R u98 Z1942 98),Z2794⟩,⟨⟨(R Z483 u2 2),Z3978,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1274,(R u34 Z2128 34),(R u63 (R u59 Z3030 59) 63)⟩,⟨⟨Z646,Z4053,Z646,Z646⟩,Z1479,(R (R Z2302 u47 47) u61 61),Z3432⟩,⟨⟨(R u80 Z820 80),Z4133,(R u80 Z820 80),(R u80 Z820 80)⟩,Z1751,(R Z2539 u97 97),Z3726⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3774,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u18 (R Z900 u2 2) 18),Z4154,(R u18 (R Z900 u2 2) 18),(R u18 (R Z900 u2 2) 18)⟩,(R u34 Z1810 34),(R u119 Z2633 119)⟩,⟨⟨Z334,Z3925,Z334,Z334⟩,(R u82 Z1115 82),Z2019,(R (R Z2881 u55 55) u64 64)⟩,⟨⟨Z548,Z4006,Z548,Z548⟩,(R u82 Z1328 82),(R Z2192 u47 47),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z671,Z4075,Z671,Z671⟩,Z1525,Z2339,Z3517⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3830,(R u65 Z130 65),(R u65 Z130 65)⟩,Z960,Z1866,Z2699⟩,⟨⟨(R Z378 u16 16),Z3944,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1198,Z2058,Z2958⟩,⟨⟨Z585,(R Z4023 u23 23),Z585,Z585⟩,Z1394,Z2235,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z724,Z4105,Z724,Z724⟩,Z1546,Z2368,Z3616⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3874,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1011 82),Z1905,Z2756⟩,⟨⟨(R u65 Z443 65),Z3964,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1232,Z2103,Z2998⟩,⟨⟨Z622,Z4040,Z622,Z622⟩,Z1433,Z2265,Z3375⟩,⟨⟨(R u80 Z808 80),Z4121,(R u80 Z808 80),(R u80 Z808 80)⟩,(R u34 (R u1 Z1668 1) 34),(R (R (R Z2459 u16 16) u47 47) u64 64),Z3682⟩⟩,⟨⟨⟨Z277,Z3907,Z277,Z277⟩,Z1069,(R u98 Z1950 98),Z2801⟩,⟨⟨(R Z511 u66 66),(R Z3982 u23 23),(R Z511 u66 66),(R Z511 u66 66)⟩,Z1285,(R u34 Z2137 34),(R u63 (R u59 Z3037 59) 63)⟩,⟨⟨Z651,Z4058,Z651,Z651⟩,(R (R Z1495 u95 95) u125 125),Z2320,Z3452⟩,⟨⟨(R u80 Z824 80),Z4137,(R u80 Z824 80),(R u80 Z824 80)⟩,Z1765,(R u34 (R u18 Z2561 18) 34),Z3738⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3801,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨(R u82 Z906 82),Z4158,(R u82 Z906 82),(R u82 Z906 82)⟩,(R u98 Z1827 98),Z2647⟩,⟨⟨Z342,Z3930,Z342,Z342⟩,Z1126,Z2027,(R u119 Z2892 119)⟩,⟨⟨Z555,Z4010,Z555,Z555⟩,(R u82 Z1334 82),Z2211,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨(R Z693 u16 16),Z4079,(R Z693 u16 16),(R Z693 u16 16)⟩,Z1530,Z2351,Z3553⟩⟩,⟨⟨⟨Z159,Z3842,Z159,Z159⟩,Z966,Z1875,Z2719⟩,⟨⟨(R u1 Z411 1),Z3949,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1210,Z2064,(R Z2962 u123 123)⟩,⟨⟨(R u80 Z592 80),(R Z4027 u23 23),(R u80 Z592 80),(R u80 Z592 80)⟩,Z1411,Z2242,Z3318⟩,⟨⟨(R (R (R Z748 u16 16) u31 31) u47 47),Z4109,(R (R (R Z748 u16 16) u31 31) u47 47),(R (R (R Z748 u16 16) u31 31) u47 47)⟩,Z1552,Z2374,Z3620⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3879,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1032,(R u34 Z1917 34),Z2778⟩,⟨⟨(R u65 Z450 65),Z3969,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1242,(R Z2112 u97 97),Z3015⟩,⟨⟨Z630,Z4044,Z630,Z630⟩,Z1446,Z2271,Z3395⟩,⟨⟨(R u80 Z812 80),Z4125,(R u80 Z812 80),(R u80 Z812 80)⟩,(R u98 Z1735 98),(R u80 Z2476 80),Z3694⟩⟩,⟨⟨⟨Z293,Z3912,Z293,Z293⟩,(R u18 Z1077 18),Z1971,(R u127 (R u119 Z2840 119) 127)⟩,⟨⟨Z518,Z3987,Z518,Z518⟩,(R u18 Z1297 18),(R u98 Z2152 98),(R u59 Z3074 59)⟩,⟨⟨Z656,Z4062,Z656,Z656⟩,Z1500,(R (R Z2326 u111 111) u125 125),Z3462⟩,⟨⟨(R u80 Z829 80),Z4141,(R u80 Z829 80),(R u80 Z829 80)⟩,Z1781,(R u98 (R u82 Z2587 82) 98),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3809,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u82 Z912 82),Z4162,(R u82 Z912 82),(R u82 Z912 82)⟩,(R u98 Z1837 98),Z2671⟩,⟨⟨Z346,Z3935,Z346,Z346⟩,(R u119 Z1165 119),Z2039,(R u59 Z2914 59)⟩,⟨⟨Z559,Z4014,Z559,Z559⟩,Z1370,(R (R Z2221 u111 111) u123 123),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨(R u80 Z700 80),Z4091,(R u80 Z700 80),(R u80 Z700 80)⟩,Z1535,Z2358,Z3589⟩⟩,⟨⟨⟨Z173,Z3854,Z173,Z173⟩,(R u18 Z985 18),Z1892,(R (R Z2726 u55 55) u61 61)⟩,⟨⟨(R u1 Z420 1),Z3955,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1214,Z2077,Z2972⟩,⟨⟨Z607,(R Z4031 u23 23),Z607,Z607⟩,Z1421,Z2253,Z3325⟩,⟨⟨(R u80 Z752 80),Z4113,(R u80 Z752 80),(R u80 Z752 80)⟩,(R (R (R Z1631 u16 16) u31 31) u64 64),Z2378,Z3637⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3897,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1051,(R u98 Z1932 98),Z2787⟩,⟨⟨Z460,Z3974,Z460,Z460⟩,Z1264,(R u34 Z2119 34),(R u63 (R u59 Z3023 59) 63)⟩,⟨⟨Z634,Z4048,Z634,Z634⟩,(R (R Z1470 u31 31) u61 61),Z2285,Z3417⟩,⟨⟨(R u80 Z816 80),Z4129,(R u80 Z816 80),(R u80 Z816 80)⟩,(R u98 Z1740 98),Z2512,Z3706⟩⟩,⟨⟨⟨Z309,Z3916,Z309,Z309⟩,(R u18 Z1087 18),(R (R Z1984 u47 47) u55 55),(R u127 (R u119 Z2847 119) 127)⟩,⟨⟨Z536,Z3994,Z536,Z536⟩,(R u18 Z1306 18),(R u98 Z2160 98),(R u59 Z3081 59)⟩,⟨⟨Z660,Z4067,Z660,Z660⟩,Z1504,Z2330,Z3467⟩,⟨⟨(R u18 (R u1 Z840 1) 18),Z4146,(R u18 (R u1 Z840 1) 18),(R u18 (R u1 Z840 1) 18)⟩,(R Z1794 u97 97),(R u59 Z2608 59),Z3761⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3767,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,⟨(R u18 Z886 18),Z4151,(R u18 Z886 18),(R u18 Z886 18)⟩,(R u34 Z1801 34),(R u119 Z2627 119)⟩,⟨⟨Z330,(R Z3922 u23 23),Z330,Z330⟩,(R u82 Z1107 82),Z2013,Z2859⟩,⟨⟨Z545,Z3999,Z545,Z545⟩,(R u82 Z1322 82),(R u59 Z2184 59),Z3112⟩,⟨⟨Z667,Z4072,Z667,Z667⟩,Z1512,Z2336,Z3495⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3826,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z949,Z4167,Z949,Z949⟩,Z1852,Z2691⟩,⟨⟨Z357,Z3940,Z357,Z357⟩,(R Z1176 u95 95),Z2052,(R Z2937 u61 61)⟩,⟨⟨Z574,(R Z4019 u23 23),Z574,Z574⟩,(R Z1391 u123 123),Z2229,Z3223⟩,⟨⟨(R u80 Z712 80),Z4101,(R u80 Z712 80),(R u80 Z712 80)⟩,Z1541,Z2364,Z3613⟩⟩,⟨⟨⟨Z194,Z3866,Z194,Z194⟩,(R u82 Z1007 82),(R Z1901 u97 97),(R Z2751 u125 125)⟩,⟨⟨Z429,Z3960,Z429,Z429⟩,Z1225,Z2094,Z2994⟩,⟨⟨Z619,Z4036,Z619,Z619⟩,Z1427,Z2258,Z3339⟩,⟨⟨(R u80 Z805 80),Z4118,(R u80 Z805 80),(R u80 Z805 80)⟩,(R (R Z1654 u95 95) u128 128),Z2446,Z3651⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3903,(R Z270 u2 2),(R Z270 u2 2)⟩,Z1063,(R u98 Z1943 98),Z2795⟩,⟨⟨(R Z484 u2 2),Z3979,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1277,(R u34 Z2131 34),(R u63 (R u59 Z3031 59) 63)⟩,⟨⟨Z647,Z4054,Z647,Z647⟩,Z1481,Z2307,Z3434⟩,⟨⟨(R u80 Z821 80),Z4134,(R u80 Z821 80),(R u80 Z821 80)⟩,Z1752,(R u34 (R u18 Z2551 18) 34),Z3729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3784,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u82 Z901 82),Z4155,(R u82 Z901 82),(R u82 Z901 82)⟩,(R u34 Z1811 34),Z2636⟩,⟨⟨Z336,Z3926,Z336,Z336⟩,(R u82 Z1119 82),Z2020,(R (R Z2883 u55 55) u64 64)⟩,⟨⟨Z550,Z4007,Z550,Z550⟩,(R u82 Z1329 82),Z2198,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z680,Z4076,Z680,Z680⟩,Z1527,Z2341,Z3521⟩⟩,⟨⟨⟨Z139,Z3831,Z139,Z139⟩,Z961,Z1867,Z2700⟩,⟨⟨Z402,Z3945,Z402,Z402⟩,Z1200,Z2060,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R Z587 u16 16),(R Z4024 u23 23),(R Z587 u16 16),(R Z587 u16 16)⟩,Z1400,Z2236,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z735,Z4106,Z735,Z735⟩,Z1547,Z2369,Z3617⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3875,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1012 82),(R u34 Z1906 34),Z2757⟩,⟨⟨(R u65 Z446 65),Z3965,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1233,Z2106,Z3003⟩,⟨⟨Z625,Z4041,Z625,Z625⟩,Z1438,Z2266,Z3378⟩,⟨⟨(R u80 Z809 80),Z4122,(R u80 Z809 80),(R u80 Z809 80)⟩,(R u34 (R u1 Z1669 1) 34),(R (R (R Z2460 u16 16) u47 47) u64 64),Z3684⟩⟩,⟨⟨⟨Z281,Z3908,Z281,Z281⟩,Z1072,Z1955,Z2802⟩,⟨⟨Z512,Z3983,Z512,Z512⟩,Z1286,(R u98 Z2145 98),(R u59 Z3042 59)⟩,⟨⟨Z652,Z4059,Z652,Z652⟩,(R (R Z1496 u95 95) u125 125),(R (R Z2323 u111 111) u125 125),Z3456⟩,⟨⟨(R u80 Z825 80),Z4138,(R u80 Z825 80),(R u80 Z825 80)⟩,Z1770,(R u98 (R u82 Z2577 82) 98),Z3739⟩⟩⟩,⟨⟨⟨⟨Z88,Z3803,Z88,Z88⟩,⟨(R u82 Z907 82),Z4159,(R u82 Z907 82),(R u82 Z907 82)⟩,(R u98 Z1828 98),Z2653⟩,⟨⟨Z343,Z3931,Z343,Z343⟩,Z1156,Z2028,Z2897⟩,⟨⟨Z556,Z4011,Z556,Z556⟩,Z1341,(R (R Z2217 u111 111) u123 123),Z3177⟩,⟨⟨(R Z694 u16 16),Z4081,(R Z694 u16 16),(R Z694 u16 16)⟩,Z1532,Z2354,Z3561⟩⟩,⟨⟨⟨Z161,Z3847,Z161,Z161⟩,Z967,Z1880,(R (R Z2721 u55 55) u61 61)⟩,⟨⟨(R u1 Z414 1),Z3950,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1211,Z2065,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R u80 Z597 80),(R Z4028 u23 23),(R u80 Z597 80),(R u80 Z597 80)⟩,Z1412,Z2247,Z3319⟩,⟨⟨(R (R (R Z749 u16 16) u31 31) u47 47),Z4110,(R (R (R Z749 u16 16) u31 31) u47 47),(R (R (R Z749 u16 16) u31 31) u47 47)⟩,Z1606,Z2375,Z3632⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3881,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1043,(R u34 Z1918 34),Z2779⟩,⟨⟨(R u65 Z452 65),Z3970,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1254,(R Z2114 u97 97),Z3016⟩,⟨⟨Z631,Z4045,Z631,Z631⟩,Z1447,Z2273,Z3397⟩,⟨⟨(R u80 Z813 80),Z4126,(R u80 Z813 80),(R u80 Z813 80)⟩,(R u98 Z1736 98),(R u80 Z2479 80),Z3697⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3913,(R Z294 u66 66),(R Z294 u66 66)⟩,(R u18 Z1081 18),(R (R Z1979 u47 47) u55 55),(R u127 (R u119 Z2841 119) 127)⟩,⟨⟨Z519,Z3988,Z519,Z519⟩,(R u18 Z1299 18),(R u98 Z2154 98),(R u59 Z3075 59)⟩,⟨⟨Z657,Z4063,Z657,Z657⟩,Z1501,(R Z2327 u125 125),Z3463⟩,⟨⟨(R u18 (R u1 Z833 1) 18),Z4142,(R u18 (R u1 Z833 1) 18),(R u18 (R u1 Z833 1) 18)⟩,Z1789,Z2594,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3813,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u82 Z914 82),Z4163,(R u82 Z914 82),(R u82 Z914 82)⟩,(R u98 Z1839 98),Z2678⟩,⟨⟨Z347,Z3936,Z347,Z347⟩,Z1167,Z2042,(R u59 Z2915 59)⟩,⟨⟨Z560,Z4015,Z560,Z560⟩,Z1375,(R (R Z2222 u111 111) u123 123),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨(R u80 Z701 80),Z4093,(R u80 Z701 80),(R u80 Z701 80)⟩,Z1536,Z2359,Z3591⟩⟩,⟨⟨⟨Z184,Z3856,Z184,Z184⟩,(R u82 Z997 82),Z1893,(R u119 Z2727 119)⟩,⟨⟨(R u1 Z421 1),Z3956,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1216,Z2083,Z2978⟩,⟨⟨(R u80 Z610 80),(R Z4032 u23 23),(R u80 Z610 80),(R u80 Z610 80)⟩,Z1423,Z2254,Z3327⟩,⟨⟨(R u80 Z755 80),Z4114,(R u80 Z755 80),(R u80 Z755 80)⟩,(R (R Z1632 u16 16) u64 64),Z2379,Z3639⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3899,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1052,(R u98 Z1936 98),Z2788⟩,⟨⟨Z462,Z3975,Z462,Z462⟩,Z1265,(R u34 Z2122 34),(R u63 (R u59 Z3024 59) 63)⟩,⟨⟨Z637,Z4049,Z637,Z637⟩,(R (R Z1471 u31 31) u61 61),(R (R Z2297 u47 47) u61 61),Z3422⟩,⟨⟨(R u80 Z817 80),Z4130,(R u80 Z817 80),(R u80 Z817 80)⟩,(R u98 Z1742 98),Z2525,Z3716⟩⟩,⟨⟨⟨Z315,Z3917,Z315,Z315⟩,(R u18 Z1088 18),(R u119 Z1990 119),(R u127 (R u119 Z2849 119) 127)⟩,⟨⟨Z539,Z3995,Z539,Z539⟩,(R u18 Z1308 18),Z2170,Z3085⟩,⟨⟨Z663,Z4068,Z663,Z663⟩,Z1506,Z2331,Z3488⟩,⟨⟨(R u82 (R u65 Z859 65) 82),Z4147,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,(R Z1795 u97 97),(R Z2617 u55 55),Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3771,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u18 Z887 18),Z4152,(R u18 Z887 18),(R u18 Z887 18)⟩,(R u34 Z1802 34),Z2630⟩,⟨⟨Z332,Z3923,Z332,Z332⟩,(R u82 Z1109 82),Z2014,Z2871⟩,⟨⟨Z546,Z4000,Z546,Z546⟩,(R u82 Z1323 82),(R u59 Z2186 59),Z3113⟩,⟨⟨Z668,Z4073,Z668,Z668⟩,Z1513,Z2337,Z3496⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3827,(R u65 Z128 65),(R u65 Z128 65)⟩,Z951,Z1854,Z2693⟩,⟨⟨Z369,Z3942,Z369,Z369⟩,Z1182,Z2054,Z2946⟩,⟨⟨Z575,(R Z4020 u23 23),Z575,Z575⟩,(R (R Z1392 u95 95) u123 123),Z2230,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R u80 Z713 80),Z4103,(R u80 Z713 80),(R u80 Z713 80)⟩,Z1542,Z2365,Z3614⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3868,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u82 Z1009 82),(R Z1903 u97 97),Z2753⟩,⟨⟨(R u65 Z440 65),Z3962,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1227,Z2096,Z2995⟩,⟨⟨Z620,Z4038,Z620,Z620⟩,Z1429,Z2259,Z3341⟩,⟨⟨(R u80 Z806 80),Z4119,(R u80 Z806 80),(R u80 Z806 80)⟩,(R u34 (R u1 Z1663 1) 34),(R (R Z2456 u47 47) u64 64),Z3670⟩⟩,⟨⟨⟨Z275,Z3904,Z275,Z275⟩,Z1064,(R u98 Z1948 98),Z2799⟩,⟨⟨(R Z509 u66 66),Z3980,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1280,(R u34 Z2132 34),(R u63 (R u59 Z3035 59) 63)⟩,⟨⟨Z648,Z4055,Z648,Z648⟩,Z1490,Z2309,Z3439⟩,⟨⟨(R u80 Z822 80),Z4135,(R u80 Z822 80),(R u80 Z822 80)⟩,Z1763,(R u34 (R u18 Z2557 18) 34),Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3794,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u82 Z902 82),Z4156,(R u82 Z902 82),(R u82 Z902 82)⟩,(R u34 Z1813 34),(R u119 Z2639 119)⟩,⟨⟨Z340,Z3928,Z340,Z340⟩,(R u82 Z1120 82),Z2021,(R (R Z2884 u55 55) u64 64)⟩,⟨⟨Z551,Z4008,Z551,Z551⟩,(R u82 Z1331 82),Z2200,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z681,Z4077,Z681,Z681⟩,Z1528,Z2343,Z3524⟩⟩,⟨⟨⟨Z141,Z3832,Z141,Z141⟩,Z963,Z1868,Z2706⟩,⟨⟨Z406,Z3946,Z406,Z406⟩,Z1201,Z2061,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R Z588 u16 16),(R Z4025 u23 23),(R Z588 u16 16),(R Z588 u16 16)⟩,Z1401,Z2240,(R Z3229 u128 128)⟩,⟨⟨(R (R Z746 u16 16) u47 47),Z4107,(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,Z1548,Z2370,Z3618⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3877,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1021,(R u34 Z1910 34),Z2761⟩,⟨⟨(R u65 Z447 65),Z3966,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1235,Z2109,Z3004⟩,⟨⟨Z627,Z4042,Z627,Z627⟩,Z1439,Z2268,Z3380⟩,⟨⟨(R u80 Z810 80),Z4123,(R u80 Z810 80),(R u80 Z810 80)⟩,(R u34 Z1720 34),Z2472,Z3686⟩⟩,⟨⟨⟨Z287,Z3909,Z287,Z287⟩,Z1074,Z1958,(R u127 (R u119 Z2834 119) 127)⟩,⟨⟨Z513,Z3984,Z513,Z513⟩,(R u18 Z1290 18),(R u98 Z2148 98),Z3071⟩,⟨⟨Z653,Z4060,Z653,Z653⟩,(R (R Z1497 u95 95) u125 125),(R Z2324 u111 111),Z3458⟩,⟨⟨(R u80 Z826 80),Z4139,(R u80 Z826 80),(R u80 Z826 80)⟩,Z1777,(R u98 (R u82 Z2583 82) 98),Z3741⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3806,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u82 Z909 82),Z4160,(R u82 Z909 82),(R u82 Z909 82)⟩,(R u98 Z1829 98),Z2654⟩,⟨⟨Z344,Z3933,Z344,Z344⟩,(R u119 Z1159 119),Z2031,(R Z2911 u128 128)⟩,⟨⟨Z557,Z4012,Z557,Z557⟩,(R u59 Z1345 59),(R (R Z2219 u111 111) u123 123),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨(R Z695 u16 16),Z4083,(R Z695 u16 16),(R Z695 u16 16)⟩,Z1533,Z2356,Z3568⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3848,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u18 Z981 18),Z1886,(R (R Z2722 u55 55) u61 61)⟩,⟨⟨(R u1 Z415 1),Z3951,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1212,Z2070,Z2965⟩,⟨⟨(R u80 Z598 80),(R Z4029 u23 23),(R u80 Z598 80),(R u80 Z598 80)⟩,Z1413,Z2250,Z3321⟩,⟨⟨(R (R Z750 u31 31) u47 47),Z4111,(R (R Z750 u31 31) u47 47),(R (R Z750 u31 31) u47 47)⟩,(R (R (R Z1629 u16 16) u31 31) u64 64),Z2376,Z3633⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3895,(R u65 Z231 65),(R u65 Z231 65)⟩,(R Z1044 u23 23),(R u34 Z1922 34),Z2782⟩,⟨⟨Z455,Z3971,Z455,Z455⟩,Z1259,(R Z2115 u97 97),Z3017⟩,⟨⟨Z632,Z4046,Z632,Z632⟩,Z1455,Z2275,Z3399⟩,⟨⟨(R u80 Z814 80),Z4127,(R u80 Z814 80),(R u80 Z814 80)⟩,(R u98 Z1737 98),(R (R Z2482 u111 111) u128 128),Z3703⟩⟩,⟨⟨⟨(R Z295 u66 66),Z3914,(R Z295 u66 66),(R Z295 u66 66)⟩,(R u18 Z1082 18),(R (R Z1982 u47 47) u55 55),(R u127 (R u119 Z2843 119) 127)⟩,⟨⟨Z522,Z3991,Z522,Z522⟩,(R u18 Z1302 18),(R u98 Z2157 98),(R u59 Z3079 59)⟩,⟨⟨Z658,Z4064,Z658,Z658⟩,Z1502,(R (R Z2328 u111 111) u125 125),Z3464⟩,⟨⟨(R u18 (R u1 Z836 1) 18),Z4144,(R u18 (R u1 Z836 1) 18),(R u18 (R u1 Z836 1) 18)⟩,Z1790,(R u59 Z2596 59),Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3814,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u82 (R Z916 u66 66) 82),Z4164,(R u82 (R Z916 u66 66) 82),(R u82 (R Z916 u66 66) 82)⟩,(R u98 Z1840 98),Z2681⟩,⟨⟨Z348,Z3937,Z348,Z348⟩,(R u119 Z1168 119),Z2045,(R u59 Z2916 59)⟩,⟨⟨Z565,Z4016,Z565,Z565⟩,Z1381,Z2223,Z3220⟩,⟨⟨Z707,Z4095,Z707,Z707⟩,Z1538,Z2361,Z3595⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3857,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u82 Z998 82),Z1898,(R u119 Z2729 119)⟩,⟨⟨(R u1 Z423 1),Z3957,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1217,Z2088,Z2989⟩,⟨⟨Z611,(R Z4033 u23 23),Z611,Z611⟩,Z1424,Z2255,Z3328⟩,⟨⟨Z761,Z4115,Z761,Z761⟩,(R u80 Z1644 80),Z2380,Z3641⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z3900 u23 23),(R u65 Z238 65),(R u65 Z238 65)⟩,Z1057,(R u98 Z1937 98),Z2789⟩,⟨⟨Z471,Z3976,Z471,Z471⟩,Z1268,(R u34 Z2125 34),(R u63 (R u59 Z3025 59) 63)⟩,⟨⟨Z638,Z4050,Z638,Z638⟩,(R (R Z1473 u31 31) u61 61),(R (R Z2299 u47 47) u61 61),Z3424⟩,⟨⟨(R u80 Z818 80),Z4131,(R u80 Z818 80),(R u80 Z818 80)⟩,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R Z2537 u97 97),Z3719⟩⟩,⟨⟨⟨Z318,Z3918,Z318,Z318⟩,(R u18 Z1094 18),(R u119 Z1996 119),(R u127 (R u119 Z2850 119) 127)⟩,⟨⟨Z541,Z3996,Z541,Z541⟩,Z1311,(R u59 Z2173 59),Z3091⟩,⟨⟨Z664,Z4069,Z664,Z664⟩,Z1507,Z2332,Z3489⟩,⟨⟨(R u82 (R u65 Z862 65) 82),Z4148,(R u82 (R u65 Z862 65) 82),(R u82 (R u65 Z862 65) 82)⟩,(R Z1798 u97 97),(R u119 Z2621 119),Z3763⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
