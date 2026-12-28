import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s2095307 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 138550143057966) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1548459) (lf 6241820693) (lf 113643749955258445950812216)) (node (node (lf 96217938911371) (lf 15704342629) (lf 96217938911371) (lf 96217938911371)) (lf 16711622809) (lf 1794139) (lf 3244315)) (node (lf 31338296188951) (lf 12027628456416746422278) (lf 14966972575) (lf 3408225)) (node (lf 720663361889681550) (lf 14832738445) (lf 129758144315562) (lf 136349106503696))) (node (node (node (lf 10134610055) (lf 117660227125306) (lf 10134610055) (lf 10134610055)) (lf 11745443982) (lf 65426915254355) (lf 2072701)) (node (lf 936836693155233932) (lf 103366643761306) (lf 990912328639266970) (lf 3326259)) (node (lf 32437539397651) (lf 5436416009) (lf 123709890961569) (lf 3457387)) (node (lf 123705863954585) (lf 122609439694991) (lf 7449960495) (lf 10604478492))) (node (node (node (lf 5033287691) (lf 15704342595) (lf 5033287691) (lf 5033287691)) (lf 133053390676114) (lf 9076798001593970114710) (lf 1007735)) (node (lf 12013756563) (lf 16980091037) (lf 139103053766869) (lf 3227973)) (node (lf 102815008776339) (lf 58829979639883) (lf 16577798371) (lf 3506553)) (node (lf 417827) (lf 15101206735) (lf 1108019114164240562) (lf 11678236718))) (node (node (node (lf 112710479126669) (lf 123159664394326) (lf 112710479126669) (lf 112710479126669)) (lf 101717107859607) (lf 123709622509721) (lf 3195139)) (node (lf 118207768879251) (lf 1663171) (lf 1826911) (lf 3277139)) (node (lf 121506840682651) (lf 1679437) (lf 2040041) (lf 83572547584016)) (node (lf 7046766601) (lf 133605092925651) (lf 8121147447) (lf 14362001443)))) (node (node (node (node (lf 1204363) (lf 113261912113206) (lf 1204363) (lf 1204363)) (lf 1941693) (lf 14832804051) (lf 136905641238713)) (node (node (lf 113810124955783) (lf 138554169589866) (lf 113810124955783) (lf 113810124955783)) (lf 33539064487963) (lf 104576584825608357357895706) (lf 3195173)) (node (lf 101715631349911) (lf 13490512007) (lf 53332555800609) (lf 3514795)) (node (lf 999887088878010510) (lf 44535523139599) (lf 1639370194860933196) (lf 95667712540696))) (node (node (node (lf 13355901063) (lf 128655343566906) (lf 13355901063) (lf 13355901063)) (lf 1466419) (lf 103367511432038939215052822) (lf 114852675792889672658288700)) (node (lf 3422724115) (lf 68723570860061) (lf 53332555817037) (lf 3359035)) (node (lf 50031738724379) (lf 15638012103) (lf 1013431976714764448) (lf 3309933)) (node (lf 10805813401) (lf 999913480378695822) (lf 1933544) (lf 102265050841116))) (node (node (node (lf 10403029131) (lf 16643981379) (lf 10403029131) (lf 10403029131)) (lf 7852236853) (lf 53332287348761) (lf 974943)) (node (lf 29139004497941) (lf 1432179320012849198) (lf 139103322218709) (lf 3162439)) (node (lf 120409073901723) (lf 99740291179273090748661770) (lf 16577798311) (lf 3375485)) (node (lf 1315106070263562274) (lf 123709085556881) (lf 13724918087123332661300) (lf 1597598))) (node (node (node (lf 43431850270727) (lf 136353804124246) (lf 43431850270727) (lf 43431850270727)) (lf 1107986675685277846) (lf 136904298930389) (lf 3326211)) (node (lf 100615582834823) (lf 827469) (lf 6376087639) (lf 3359063)) (node (lf 6936696433977169445004) (lf 6241787981) (lf 1925227) (lf 95667175669776)) (node (lf 58827831861259) (lf 133605361377491) (lf 16712130775) (lf 100067235512366)))) (node (node (node (node (lf 1105927) (lf 12214640694) (lf 1105927) (lf 1105927)) (lf 26941189349415) (lf 16443449557) (lf 1121531563521802424)) (node (lf 7600842263877932630150) (lf 94905178124558541550665754) (lf 121510733439131) (lf 3162407)) (node (lf 119309428072601) (lf 7896134315035445444742) (lf 106390194929471084095537184) (lf 3309923)) (node (lf 53328528777241) (lf 100949364644900102929465414) (lf 1941739) (lf 113259898847256))) (node (node (node (lf 22541666230281) (lf 13825065027) (lf 22541666230281) (lf 22541666230281)) (lf 11289668610479358230546) (lf 122610110881991) (lf 139104597410012)) (node (lf 5570256915) (lf 12685107357) (lf 68725987057749) (lf 3506491)) (node (lf 87421711769747) (lf 14027399305) (lf 1859683) (lf 3178869)) (node (lf 15100813469) (lf 53331750412361) (lf 135806129692883) (lf 117658213859356))) (node (node (node (lf 13624270987) (lf 117661569302606) (lf 13624270987) (lf 13624270987)) (lf 93694038668630720082395158) (lf 66526963769417) (lf 115457138689183988937637950)) (node (lf 116558702747794) (lf 1540256) (lf 139103053717661) (lf 3457357)) (node (lf 8043618171440365453450) (lf 129206375243915) (lf 15235342503) (lf 3506557)) (node (lf 10846892702916925472774) (lf 14027399313) (lf 139104664576213) (lf 15033679968))) (node (node (node (lf 9961448974183116652550) (lf 16242131034) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 66524279136309) (lf 123709622395033) (lf 3514795)) (node (lf 118209782145171) (lf 1745091) (lf 15101321431) (lf 3539287)) (node (lf 88521357615255) (lf 14027432139) (lf 109412288176133265261609002) (lf 13087408144)) (node (lf 15772016811) (lf 8043744303020015894674) (lf 16577880247) (lf 113261375242286)))) (node (node (node (node (lf 4765048839) (lf 138550679928886) (lf 4765048839) (lf 4765048839)) (lf 91277957943850287122137102) (lf 16443416725) (lf 8389615675)) (node (lf 114909770817679) (lf 103916399583387) (lf 999920078253867210) (lf 3457327)) (node (lf 7969822186296669536392) (lf 7047028807) (lf 123710025212113) (lf 3342697)) (node (lf 88521357631633) (lf 122609573945547) (lf 2072813) (lf 128653061865496))) (node (node (node (lf 109961364447366) (lf 14630469699) (lf 109961364447366) (lf 109961364447366)) (lf 133603213598867) (lf 8191327264458147414166) (lf 1056891)) (node (lf 12013707411) (lf 139100906021021) (lf 68725987057693) (lf 3350935)) (node (lf 102814874558611) (lf 1663051) (lf 827491) (lf 3252619)) (node (lf 15100813457) (lf 123709085573325) (lf 133605898215603) (lf 16241623068))) (node (node (node (lf 15944059559947) (lf 16242032718) (lf 15944059559947) (lf 15944059559947)) (lf 93696104730989123407757334) (lf 136903762043093) (lf 8658067553)) (node (lf 47832446984211) (lf 614467) (lf 9298167940976811344028) (lf 3490127)) (node (lf 85837127663781805736280084) (lf 129207314768011) (lf 135255501095078) (lf 3441023)) (node (lf 12282290311) (lf 50033618231379) (lf 138554908754132) (lf 16644292728))) (node (node (node (lf 96216999387271) (lf 128657893703776) (lf 96216999387271) (lf 96216999387271)) (lf 66524279021593) (lf 8265118743802991411352) (lf 3211535)) (node (lf 118209782145159) (lf 116561924391106) (lf 14967070927) (lf 3473755)) (node (lf 122606352326807) (lf 14832771277) (lf 130307900334251) (lf 123154966773776)) (node (lf 102816082649227) (lf 6241820755) (lf 2039929) (lf 11677769774))))) (node (node (node (node (node (lf 1138823) (lf 102266795671606) (lf 1138823) (lf 1138823)) (lf 1400973) (lf 7852433429) (lf 113643749955258445145505848)) (node (node (lf 113810124955787) (lf 1982565) (lf 113810124955787) (lf 113810124955787)) (lf 136351858475160) (lf 51133398278171) (lf 3490077)) (node (lf 48932092846103) (lf 12027664485213765386246) (lf 8265145767599913156766) (lf 3440993)) (node (lf 8191075032088930599054) (lf 1695823) (lf 129207784521898) (lf 138548129792016))) (node (node (node (lf 11208351879) (lf 119859250413626) (lf 11208351879) (lf 11208351879)) (lf 11745411214) (lf 65426781003847) (lf 68727329366109)) (node (lf 936836693155233928) (lf 102816283967642) (lf 999919527894007962) (lf 3359031)) (node (lf 50029725442067) (lf 99135754527527676485877768) (lf 123709890896033) (lf 3506539)) (node (lf 10805829777) (lf 122609439662223) (lf 7449731119) (lf 10469269532))) (node (node (node (lf 2885902347) (lf 15705071722) (lf 2885902347) (lf 2885902347)) (lf 7852171315) (lf 1777753) (lf 1007727)) (node (lf 14161240211) (lf 4228341815) (lf 121510733455517) (lf 3260741)) (node (lf 120407194820755) (lf 50033081278475) (lf 15638225095) (lf 3539321)) (node (lf 811043) (lf 123709085573265) (lf 2007157) (lf 12215107638))) (node (node (node (lf 13758603405) (lf 14362124374) (lf 13758603405) (lf 13758603405)) (lf 100617327796375) (lf 136903762043081) (lf 3227907)) (node (lf 87421443301511) (lf 1728707) (lf 6510338139) (lf 3293523)) (node (lf 121506572230805) (lf 5436448843) (lf 1908937) (lf 85771570872336)) (node (lf 1400875) (lf 133605361361107) (lf 7986667575) (lf 15033172003)))) (node (node (node (node (lf 1597579) (lf 117659958689846) (lf 1597579) (lf 1597579)) (lf 1941645) (lf 16443416787) (lf 136905641107641)) (node (node (lf 113811198697607) (lf 16644980856) (lf 113811198697607) (lf 113811198697607)) (lf 33539064422427) (lf 104576584825607806998102042) (lf 3260709)) (node (lf 101715094462601) (lf 14430101703) (lf 53332555735073) (lf 3539297)) (node (lf 999886538786652302) (lf 61028331806791) (lf 1639378441399468108) (lf 100065759117336))) (node (node (node (lf 13356032135) (lf 16241868858) (lf 13356032135) (lf 13356032135)) (lf 32439284441139) (lf 103367511432038389123694614) (lf 114852675792889672121417788)) (node (lf 1812127763) (lf 68723570810909) (lf 68725987057755) (lf 3391803)) (node (lf 50031738707987) (lf 13490512009) (lf 1013431976714698912) (lf 3342701)) (node (lf 123705863938201) (lf 999912930287337614) (lf 1933520) (lf 10469531676))) (node (node (node (lf 11476770955) (lf 16644595832) (lf 11476770955) (lf 11476770955)) (lf 7852171285) (lf 66526426882073) (lf 974911)) (node (lf 46731190542357) (lf 12685090977) (lf 123709890928797) (lf 3211591)) (node (lf 8043492070650799079562) (lf 120410416455883) (lf 15637995687) (lf 3391869)) (node (lf 1368103) (lf 14027432081) (lf 13724936101521842143284) (lf 13825720398))) (node (node (node (lf 43433863553039) (lf 138552827412566) (lf 43433863553039) (lf 43433863553039)) (lf 1107986675685179542) (lf 123709622493337) (lf 3350935)) (node (lf 118209782161559) (lf 11953940565911115726914) (lf 6376087631) (lf 3408215)) (node (lf 8117288054694580748428) (lf 7315529805) (lf 61030211084331) (lf 100065222246416)) (node (lf 10994736874783047434250) (lf 120410953375891) (lf 16712130743) (lf 102266258800686)))) (node (node (node (node (lf 2617319431) (lf 128655075131446) (lf 2617319431) (lf 2617319431)) (lf 25841409253391) (lf 14564368533) (lf 1121531562716496056)) (node (lf 1187857) (lf 94905178124558541550600218) (lf 122610245066955) (lf 3309863)) (node (lf 119309428007049) (lf 1646665) (lf 106390194929471084095471648) (lf 3342691)) (node (lf 53328528777233) (lf 100949364644900102929465358) (lf 139104127639757) (lf 117657945423896))) (node (node (node (lf 40133852274697) (lf 13826023502) (lf 40133852274697) (lf 40133852274697)) (lf 102816619585683) (lf 122609976631495) (lf 139104597409980)) (node (lf 5570453523) (lf 16980091067) (lf 53332555767837) (lf 3522875)) (node (lf 87421711769739) (lf 15638143177) (lf 1594329250314862626) (lf 3277173)) (node (lf 10805780625) (lf 53331750412305) (lf 134706483716307) (lf 119857237147676))) (node (node (node (lf 11476885643) (lf 119860592590926) (lf 11476885643) (lf 11476885643)) (lf 93696104730989123407855654) (lf 53332287234073) (lf 2023647)) (node (lf 1237015) (lf 1507488) (lf 139103053652125) (lf 3359055)) (node (lf 8043618172539877081226) (lf 129207314800843) (lf 16577519783) (lf 3359103)) (node (lf 100617059360903) (lf 15101206673) (lf 139104933028053) (lf 1294437))) (node (node (node (lf 87420906365067) (lf 136354072559706) (lf 87420906365067) (lf 87420906365067)) (lf 31339772715033) (lf 136904298930329) (lf 3547567)) (node (lf 100615985488007) (lf 1679561) (lf 15101321423) (lf 3359067)) (node (lf 88521357615247) (lf 14832738507) (lf 109412288176133265261412394) (lf 113259361976336)) (node (lf 12550758539) (lf 8929188018558074372242) (lf 2023639) (lf 117659421818926)))) (node (node (node (node (lf 9597689991) (lf 12482797626) (lf 9597689991) (lf 9597689991)) (lf 91277957943849737030778894) (lf 9003002018649834406036) (lf 8255266907)) (node (lf 720655664502898824) (lf 102816351084699) (lf 8191345281055680184474) (lf 3522863)) (node (lf 7969822190145161576584) (lf 4899528713) (lf 123710025212065) (lf 3359083)) (node (lf 10805829789) (lf 122609573945543) (lf 1941709) (lf 16241590296))) (node (node (node (lf 1138699) (lf 14631329882) (lf 1138699) (lf 1138699)) (lf 102266796662930) (lf 9076798002144061571222) (lf 1056887)) (node (lf 10403111059) (lf 1548445) (lf 123709890978005) (lf 3547567)) (node (lf 102814874558603) (lf 50033081294923) (lf 860261) (lf 3375481)) (node (lf 8264866511433774596240) (lf 14027448525) (lf 1108019665061036242) (lf 136349911810076))) (node (node (node (lf 42333143965709) (lf 136353267253326) (lf 42333143965709) (lf 42333143965709)) (lf 93696104730988573316399126) (lf 119311441764505) (lf 8658034785)) (node (lf 47832446984199) (lf 680003) (lf 9298167940976811278492) (lf 3178833)) (node (lf 85837127663781805736280076) (lf 8043708269824413548682) (lf 135255098441894) (lf 3473791)) (node (lf 100067236438150) (lf 50033618214931) (lf 138555110105300) (lf 16912728188))) (node (node (node (lf 96217938927759) (lf 16242180192) (lf 96217938927759) (lf 96217938927759)) (lf 12416639129) (lf 9150562459341049888920) (lf 3293463)) (node (lf 6715326495144419672198) (lf 1630279) (lf 14967070879) (lf 3490139)) (node (lf 122606352326799) (lf 15906513101) (lf 130307900137643) (lf 9664503824)) (node (lf 129205167055019) (lf 7852433491) (lf 66528440393817) (lf 128654538260526))))) (node (node (node (node (node (lf 1204359) (lf 12214362166) (lf 1204359) (lf 1204359)) (lf 1941675) (lf 102762974726248130400632852) (lf 113643749955257345633878072)) (node (node (lf 113811198697611) (lf 16242262122) (lf 113811198697611) (lf 113811198697611)) (lf 1531963) (lf 104576584825608357357961290) (lf 3522845)) (node (lf 84628054252200188107210772) (lf 13893181639) (lf 1843297) (lf 3473761)) (node (lf 999887088878043286) (lf 44535523139655) (lf 1941613) (lf 85772107743256))) (node (node (node (lf 13355835527) (lf 123157785346106) (lf 13355835527) (lf 13355835527)) (lf 96218677297294) (lf 103367511432038939215151174) (lf 114852675792889672658419804)) (node (lf 936836693155217544) (lf 1548349) (lf 1810525) (lf 3506487)) (node (lf 32437539397643) (lf 14027399367) (lf 123709622460577) (lf 3539307)) (node (lf 123705863954577) (lf 999913480378728646) (lf 15906709713) (lf 95667980976156))) (node (node (node (lf 5033385995) (lf 1982531) (lf 5033385995) (lf 5033385995)) (lf 4094107701) (lf 53332287348809) (lf 1007679)) (node (lf 14161436819) (lf 4228341807) (lf 139103053766861) (lf 3293509)) (node (lf 102815008776331) (lf 58829174300683) (lf 15638225063) (lf 3187075)) (node (lf 335907) (lf 14027448465) (lf 68727597867093) (lf 12483543098))) (node (node (node (lf 1171471) (lf 128657222615126) (lf 1171471) (lf 1171471)) (lf 828762948696850582) (lf 119311441666201) (lf 3260675)) (node (lf 100615985504407) (lf 1859779) (lf 6510338135) (lf 3342675)) (node (lf 121508719763613) (lf 6241755211) (lf 16712016073) (lf 10604380176)) (node (lf 32438747488267) (lf 120410819158163) (lf 16712130803) (lf 15704342563)))) (node (node (node (node (lf 1597587) (lf 119858981978166) (lf 1597587) (lf 1597587)) (lf 129754989936780) (lf 14295916693) (lf 1121531563521933528)) (node (node (lf 113811198828687) (lf 16913416316) (lf 113811198828687) (lf 113811198828687)) (lf 32439015923739) (lf 122610379350219) (lf 3309861)) (node (lf 119309428007063) (lf 13893165191) (lf 106390194929471084095537232) (lf 3162467)) (node (lf 1318945) (lf 44535523106831) (lf 16980484331) (lf 102264782405656))) (node (node (node (lf 7305658333200028598407) (lf 136351925076026) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 32439284424723) (lf 122610110882003) (lf 139104664527069)) (node (lf 3422740499) (lf 1423205656064065564) (lf 53332555816989) (lf 3440955)) (node (lf 50031738707979) (lf 14564335817) (lf 1013431976446263456) (lf 3285391)) (node (lf 10805813393) (lf 1712209) (lf 1900752) (lf 13087506460))) (node (node (node (lf 10403045515) (lf 16912449603) (lf 10403045515) (lf 10403045515)) (lf 1499191) (lf 66526963769429) (lf 909375)) (node (lf 117108525703317) (lf 1540280) (lf 139103322218701) (lf 3424585)) (node (lf 8043618172539944263826) (lf 129206509478091) (lf 16577749191) (lf 3416479)) (node (lf 30239724216359) (lf 15101206729) (lf 139104933028083) (lf 14362591318))) (node (node (node (lf 43433863536651) (lf 123159932829786) (lf 43433863536651) (lf 43433863536651)) (lf 1107986125593821334) (lf 136903762026649) (lf 3449251)) (node (lf 100615985488019) (lf 1646787) (lf 6376054863) (lf 3424599)) (node (lf 8117414157133615939724) (lf 7315628109) (lf 59930564976683) (lf 102264245534736)) (node (lf 12550791339) (lf 133605092909203) (lf 2023667) (lf 11677491246)))) (node (node (node (node (lf 1543626759) (lf 16241836086) (lf 1543626759) (lf 1543626759)) (lf 91277957943850287122169894) (lf 16443482325) (lf 8389615723)) (node (lf 44533509398537) (lf 94905178124557991190806554) (lf 122610245066907) (lf 3309867)) (node (lf 7969714099905612644488) (lf 5436416071) (lf 106390194929471083827036192) (lf 3178857)) (node (lf 53328528744465) (lf 100949364644900102929432590) (lf 16980484331) (lf 119856968712216))) (node (node (node (lf 84122371432583) (lf 14362001475) (lf 84122371432583) (lf 84122371432583)) (lf 133603213631667) (lf 122609976631447) (lf 139104597278908)) (node (lf 10134659219) (lf 12685107357) (lf 68725987057741) (lf 3277117)) (node (lf 102815008792731) (lf 14564270217) (lf 16309379299) (lf 3309941)) (node (lf 123705863905425) (lf 53331750395921) (lf 134706483716275) (lf 123155772080156))) (node (node (node (lf 13624369291) (lf 123159127523406) (lf 13624369291) (lf 13624369291)) (lf 93696104730989123407855638) (lf 66526963769369) (lf 2015454)) (node (lf 30238247673863) (lf 1597507) (lf 9298167940976811344076) (lf 3408207)) (node (lf 1286173) (lf 120410416439435) (lf 135255501324486) (lf 3383707)) (node (lf 12282355879) (lf 8265082710607389065360) (lf 138555110105330) (lf 15704768618))) (node (node (node (lf 96216999387275) (lf 138553095848026) (lf 96216999387275) (lf 96216999387275)) (lf 66524279136297) (lf 136903761928345) (lf 3383707)) (node (lf 118208171532423) (lf 1745097) (lf 15101321375) (lf 3391835)) (node (lf 122606352326811) (lf 15906480331) (lf 109412288176132714901618730) (lf 117657408552976)) (node (lf 15772115115) (lf 1744981) (lf 2023607) (lf 119858445107246)))) (node (node (node (node (lf 11208302727) (lf 13087752250) (lf 11208302727) (lf 11208302727)) (lf 96218677297294) (lf 1761367) (lf 8255266875)) (node (lf 7674566190327676371080) (lf 103366643826858) (lf 999920078253867162) (lf 3162419)) (node (lf 7969822190145161560200) (lf 5973352521) (lf 123710025179345) (lf 3391851)) (node (lf 88521357598865) (lf 114912858267791) (lf 16980484301) (lf 136349643374616))) (node (node (node (lf 2885787659) (lf 15033172035) (lf 2885787659) (lf 2885787659)) (lf 133053390700723) (lf 9076770979996205891734) (lf 1056879)) (node (lf 12013723795) (lf 2072765) (lf 123709890977997) (lf 3178821)) (node (lf 120407060603019) (lf 58829979623499) (lf 893029) (lf 3424633)) (node (lf 319523) (lf 123709085573321) (lf 1108019665061036210) (lf 138548935098396))) (node (node (node (lf 1207006482650996746) (lf 138552290541646) (lf 1207006482650996746) (lf 1207006482650996746)) (lf 101717107957927) (lf 123709622509769) (lf 3162371)) (node (lf 10256777027746147745798) (lf 811075) (lf 9298154428528259072156) (lf 3244369)) (node (lf 85837127663781805736230924) (lf 8634004080183119200394) (lf 1908841) (lf 3506559)) (node (lf 7046832169) (lf 12470386349580669698066) (lf 2023543) (lf 11677319203))) (node (node (node (lf 113810124972175) (lf 136354475212896) (lf 113810124972175) (lf 113810124972175)) (lf 16711622839) (lf 9150593986187843141784) (lf 3424537)) (node (lf 7896026202252887867526) (lf 47834058006599) (lf 14967038159) (lf 3318163)) (node (lf 87421577519247) (lf 14027432077) (lf 129758144512202) (lf 128652524994576)) (node (lf 129204361715851) (lf 7852466261) (lf 113643749955258445950943320) (lf 16241770542))))) (node (node (node (node (node (lf 1597575) (lf 13087719478) (lf 1597575) (lf 1597575)) (lf 1548429) (lf 14564368595) (lf 136905641238745)) (node (node (lf 96217938911367) (lf 136355146301546) (lf 96217938911367) (lf 96217938911367)) (lf 33539064487979) (lf 104576584825608357357961242) (lf 3178789)) (node (lf 84628054252200188107210760) (lf 14430052551) (lf 53332555800657) (lf 3490145)) (node (lf 999887088878043278) (lf 61028331806795) (lf 68726792478797) (lf 10604445720))) (node (node (node (lf 11208417415) (lf 12483076154) (lf 11208417415) (lf 11208417415)) (lf 26941189333009) (lf 103367511432038939215151126) (lf 114852675792889672658419772)) (node (lf 1204243) (lf 68723570860085) (lf 53332555817045) (lf 3522871)) (node (lf 50029725442059) (lf 14564270279) (lf 1013431976714764496) (lf 3244397)) (node (lf 15100813471) (lf 999913480378728590) (lf 15839592656) (lf 100066027552796))) (node (node (node (lf 9597722763) (lf 1982659) (lf 9597722763) (lf 9597722763)) (lf 7852204085) (lf 66526963769431) (lf 974959)) (node (lf 15944596496403) (lf 4228309039) (lf 139103053766813) (lf 3342661)) (node (lf 120407194820747) (lf 58829979607051) (lf 16577798343) (lf 3219847)) (node (lf 434217) (lf 15101206733) (lf 68727597867061) (lf 1294403))) (node (node (node (lf 25839664226315) (lf 16242098262) (lf 25839664226315) (lf 25839664226315)) (lf 1107986675685277862) (lf 136903762043033) (lf 3293443)) (node (lf 118208171548823) (lf 696393) (lf 6510338127) (lf 3391829)) (node (lf 121508719730837) (lf 7315497035) (lf 16712016073) (lf 9663963152)) (node (lf 58827831894059) (lf 133604958691475) (lf 2040055) (lf 1982499)))) (node (node (node (node (lf 106662426919046) (lf 123157516910646) (lf 106662426919046) (lf 106662426919046)) (lf 1433647) (lf 14832836821) (lf 1121531563521933496)) (node (node (lf 7600770206283894702214) (lf 138555109113976) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 94905178124558541550665770) (lf 121510733439179) (lf 3326245)) (node (lf 119307817394313) (lf 14430036103) (lf 106389051217826615441096736) (lf 3260771)) (node (lf 18143888220177) (lf 61028197556295) (lf 15906726093) (lf 13087473688))) (node (node (node (lf 13745036271623) (lf 138550948364346) (lf 13745036271623) (lf 13745036271623)) (lf 11289650596080848748562) (lf 119311441748167) (lf 139104664395965)) (node (lf 5570224147) (lf 1548475) (lf 68725718605853) (lf 3473723)) (node (lf 10404224881745549475850) (lf 15638077641) (lf 1013430876934635680) (lf 3482023)) (node (lf 123705863938193) (lf 53331750412365) (lf 15839592656) (lf 113260167282716))) (node (node (node (lf 11476787339) (lf 16913031292) (lf 11476787339) (lf 11476787339)) (lf 31339772796967) (lf 53332287332377) (lf 778303)) (node (lf 116558434312338) (lf 12617973920) (lf 123709890863261) (lf 3293515)) (node (lf 8043618172539944263818) (lf 129207314784459) (lf 16577749159) (lf 3441021)) (node (lf 30239724199943) (lf 123709085524113) (lf 136905641320661) (lf 14631026778))) (node (node (node (lf 43433863536647) (lf 128657491050586) (lf 43433863536647) (lf 43433863536647)) (lf 1515577) (lf 136904298930377) (lf 3482023)) (node (lf 118208171532435) (lf 1679555) (lf 15101321435) (lf 3490135)) (node (lf 8117414155484147122316) (lf 100344827939109294114947084) (lf 109412288176133265261609034) (lf 9664225296)) (node (lf 11745452171) (lf 133605361344659) (lf 16577880279) (lf 13087653934)))) (node (node (node (node (lf 4764852231) (lf 136351656640566) (lf 4764852231) (lf 4764852231)) (lf 91277957943850287122169870) (lf 14832803989) (lf 8389615707)) (node (lf 114908697059465) (lf 103916399648939) (lf 122610245001371) (lf 3326251)) (node (lf 7969822190145161576596) (lf 5973286983) (lf 123710025212121) (lf 3211625)) (node (lf 88521357631641) (lf 100949364644899552838074382) (lf 16980484301) (lf 123155503644696))) (node (node (node (lf 109960827576454) (lf 14362894422) (lf 109960827576454) (lf 109960827576454)) (lf 133602945163411) (lf 9076798002144061571270) (lf 139104060407996)) (node (lf 10403094675) (lf 16980091067) (lf 53332555702301) (lf 3277119)) (node (lf 120407194837147) (lf 15638012041) (lf 133056612294850) (lf 3342709)) (node (lf 15100813465) (lf 12396644407632368042000) (lf 134706483585203) (lf 128653330300956))) (node (node (node (lf 13624500363) (lf 128656685744206) (lf 13624500363) (lf 13624500363)) (lf 93696104703966975552176150) (lf 123709622509781) (lf 8658067577)) (node (lf 47832447000599) (lf 581699) (lf 8265136760400524181660) (lf 3457359)) (node (lf 33537051025429) (lf 129206509461643) (lf 135255501324454) (lf 3408255)) (node (lf 11745419399) (lf 1728595) (lf 136355885498580) (lf 1982622))) (node (node (node (lf 87420906365063) (lf 15033213024) (lf 87420906365063) (lf 87420906365063)) (lf 66524279136281) (lf 9150593986187843240136) (lf 3178765)) (node (lf 118209782210711) (lf 1745101) (lf 14967070935) (lf 3440987)) (node (lf 88521357582479) (lf 13758980237) (lf 130307900334283) (lf 119856431841296)) (node (lf 15771984011) (lf 5973385299) (lf 16577650871) (lf 123156980039726)))) (node (node (node (node (lf 13355786375) (lf 113262180548666) (lf 13355786375) (lf 13355786375)) (lf 11745444006) (lf 48934106587207) (lf 8255135803)) (node (lf 936828446616682632) (lf 103366643826842) (lf 999920078253801626) (lf 3309875)) (node (lf 1269787) (lf 7047094345) (lf 123710025113761) (lf 3441003)) (node (lf 10805829785) (lf 122609573945487) (lf 7449960527) (lf 138548666662936))) (node (node (node (lf 1812062219) (lf 15033983072) (lf 1812062219) (lf 1812062219)) (lf 133053122240658) (lf 9076798002144061472918) (lf 1056831)) (node (lf 14161207443) (lf 16980091037) (lf 139103322218715) (lf 3195205)) (node (lf 120409073885339) (lf 50032947060747) (lf 958565) (lf 3449251)) (node (lf 352291) (lf 14027448521) (lf 1108019665060905138) (lf 1294371))) (node (node (node (lf 10537246859) (lf 119861129461846) (lf 10537246859) (lf 10537246859)) (lf 101717107957911) (lf 136904298930391) (lf 3187075)) (node (lf 87421443301523) (lf 1630403) (lf 9298167940976408625308) (lf 3162451)) (node (lf 103914654638235) (lf 8634058123378647646346) (lf 1621353596925313064) (lf 3539327)) (node (lf 7046897705) (lf 12470404363979179180050) (lf 8121147479) (lf 12214255651))) (node (node (node (lf 113811198713999) (lf 138553498501216) (lf 113811198713999) (lf 113811198713999)) (lf 136901614297241) (lf 9150593986187708924056) (lf 3522841)) (node (lf 1253401) (lf 47834057990151) (lf 14967038111) (lf 3375457)) (node (lf 122606218076303) (lf 15906611405) (lf 129758144512170) (lf 16241524752)) (node (lf 129205167022219) (lf 7852499029) (lf 113643749955258445950943288) (lf 136351119769646))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cf2448c32d05f1 0x14d42aa48938e7e 0x119623282f8912b 0x225e39e873f0e05) (w 0x226e30088998a2a 0x19d633a87530ca1 0x1d4a44ec7550e75 0x194437f87538eaa)) (q (w 0x1aa2450c515113f 0x1d4c39d46a98eaa 0x1a8e44e86a28ea7 0x224244ec3530931) (w 0x7ec11248a386e2 0x229e11a829c914b 0xeaa3aec75d0ca1 0xb942be48a985f6))) (q (q (w 0x187441148ab85c2 0x177c3f948ad8c36 0x178c40b48af8ffe 0x178440548b18bbe) (w 0x3a459c8b110d2 0x1d1434e48b58472 0x22de07b818a8d3b 0x22e62d6837b0b51)) (q (w 0x164411080510b01 0x69c0c448bb83e2 0x16342d348bd89ea 0x23062b085a8917f) (w 0x1c02461c5cd0b7d 0x14b2462c74b0e9a 0x17cc32a48c78782 0x232e07381889193)))) (q (q (q (w 0x1f043f980e70309 0x394073880a919b 0x2340c348cf830a 0x234e41b800e91a3) (w 0x23563f4808d1011 0x1fa44038081001d 0x2366384870691af 0x14b236bc72f0dad)) (q (w 0x1c2436c48db879a 0x237627487ce8db3 0x1bca46fc2c30f89 0x238637f86f38eaa) (w 0x238e4118617105d 0x1aaa472c6710d61 0x239437d48e78e9a 0x23a641d800e91cb))) (q (q (w 0x144a475c6f30e91 0x20fc00748ed8e02 0x23c640e800e91df 0x133426483bd05f1) (w 0xe92479c5290a5a 0x1d6432848f58616 0x133426482f88eb3 0x23de15e82d0899b)) (q (w 0xd2e262834b093d 0x87a232c45b08c9 0x13b442f48f983aa 0x19bc34c48fb89d6) (w 0x53c004814c8cdf 0x53e1dc82f8829b 0x1a663e584ed0f99 0x23f617082e30931))))) (q (q (q (q (w 0x1bb247fc5f704d1 0x1d5437446ed8e7e 0x223a480c73b0dd3 0x1f32481c86b0bbe) (w 0x3a482c7c30bc6 0x19cc34d4907900e 0x24262f188188d37 0xbe2485c1d504d9)) (q (w 0x111c40b490d898a 0x1bfa487c80f1016 0x1d343a549118dd2 0x21842ef887c8e97) (w 0x19c438385129227 0x1c1e04181868ce3 0x88248ac2af1005 0x1af41754917811a))) (q (q (w 0x246e27a86549233 0x20b248ec8f7105d 0x1f6248fc8210bbe 0x248e3e689218bbe) (w 0x249623084731165 0x249e3e185e10fb1 0x19ae0e4866b0d1d 0x61a347c5f10ca9)) (q (w 0x37c0c249298102 0x1842496c1411257 0xabc166492f8b9a 0x24ce159829e9263) (w 0x24d604180810fe1 0x5240a2814111d1 0x24de040818a91d3 0xb8c2204939828a)))) (q (q (q (w 0x14040c5493b85be 0x14d42bf493d811a 0x25062798654927f 0x88a4a1c1430309) (w 0x1394289494583aa 0x1b4e3aa86d2928f 0x1d3437a49498dfe 0x252e32b87da8deb)) (q (w 0x21f24a6c3c110b9 0x1f624a7c6590cae 0x21fa4a8c7d10cb6 0x59c068495391ee) (w 0x187c4374167882e 0x59a456c8ad1052 0xb143e240b5816a 0x23743e641678f82))) (q (q (w 0x25560ea855891bb 0x255e3e5859f0fa9 0x18643eb82350f89 0xb942ad49598fb6) (w 0x81410f495b85be 0xf044afc5ab12bb 0x258e3f7800e92c3 0x25962fb893b001d)) (q (w 0x2dc20b816301a1 0x58e419800e816f 0x2144b3c1f90441 0xcb419985ac92d3) (w 0x1542c0853692d7 0x111c3ff496d8016 0x168443c496f8fe6 0x12bc43649718fee)))))) (q (q (q (q (q (w 0x16024b9c7b510fe 0x1c6a4bac2010412 0xc341d4471b8eaa 0x25de2f6887a8eab) (w 0x79c149497989ca 0x16142d4497b8552 0x39c0cb818492fb 0x260639d860292ff)) (q (w 0x1d3a4c1c6a90e75 0x19b639e86290cda 0x1d3e07a80ef001d 0x219a4c2c3ad0b55) (w 0x25e44c3c5f30bda 0x26262f9886892f3 0x1972454c3391151 0x4343898b8e8a))) (q (q (w 0x15742ff498d8392 0x264622a8600931f 0x264e2f985f51015 0x24c4c5e71311) (w 0x3f232ec65f0cba 0x62c00180090bea 0x26562e186268cbf 0x197e32981470cbd)) (q (w 0x23ba4cbc0270445 0x1a8c30149998286 0x79c3ff46a384b2 0xefc17c499b905a) (w 0x19ce33986b2933b 0x2642359c2770c01 0x2240c4499184ee 0x14c02a8582933f)))) (q (q (q (w 0x268e1a983aa9343 0x16a42d5832f07a9 0x269e44b8602934b 0x18c24d4c58d0afd) (w 0x130448649ab8b1a 0x12942e18634921b 0x26be3978720935b 0x81411046af8d5e)) (q (w 0x26ce10082209363 0x1abe2b986af0525 0x1e4a38ec74d0e39 0xfca4dac277033e) (w 0x161431b49b78816 0x26ee339828e9373 0x169a4dec5630b4d 0x105431b49bf8b0a))) (q (q (w 0xb8417184a29383 0x1b7e3a286de9387 0x69c0c249c58d7a 0x27261e08526938f) (w 0x18d219ac3350149 0xfa425149cb8566 0x273e18583aa939b 0xbe24e8c4bd05f1)) (q (w 0x117417c49d3881e 0x11bc17c445788ae 0x17662ec860c88df 0x18024eac4bb13a1) (w 0x80410e49d78896 0x1aac3a686d4843b 0x53e1de814e8d57 0x3a1dec08d0755))))) (q (q (q (q (w 0x262c35e49d98f1e 0xbc35ec2eb0002 0x41c06580c70066 0x26324c5c18f020a) (w 0xbe24edc22b045a 0x1cc0c349dd879a 0x278611a826c93bf 0x278e29683790a51)) (q (w 0x11ee17982f708f6 0x23ec42984e910a1 0x61c05d88bc91f7 0x279e11a82a293cb) (w 0x27a6295832d0a51 0x20ca4f5c4110c61 0x1ec24f6c83709da 0x1fda4f7c85f0252))) (q (q (w 0x136a4f8c7f109ce 0x127a26cc4d905ee 0x16ea262c4c5069e 0x179449744db882a) (w 0x27ce15982a0925f 0x20024fac3530749 0xdcc24e49f78c6a 0x17844c849f98946)) (q (w 0x27ee11a85c09323 0x1d4e32887530c01 0x1d5a4fec89f0a21 0x194424289ff8dea) (w 0x138c32c84ab1403 0xc413c81069407 0xcec1a186bc940b 0xcbc1928558940f)))) (q (q (q (w 0x282e10486309413 0x127424c805506b9 0x283e0a4829e941b 0x16ec2ae85c30bf9) (w 0xcac01c4a118aaa 0x15842d6401f803e 0x10a448885148657 0x28560d482ce9427)) (q (w 0x285e1ed83d90d79 0xbe250cc5e70c1d 0x11ba238c47108d6 0xf1c4ee446f88d2) (w 0x1c8439786f893bb 0x1c861a08575090a 0x25ac2d4859b05f1 0x115444c86029437))) (q (q (w 0x28400d80389133 0xc2c2204a1d814a 0x12ac2444a1f89fa 0x23842884a218c2e) (w 0x164c2be4a23890e 0x28960ce81888b27 0x15fa513c137030d 0x25241c84a298b22)) (q (w 0x11542884a2b8a2a 0x28be15f82ce945b 0x160a3abc7570ca1 0x12e44fe4a31840a) (w 0x200415c87a49467 0x12ac4fb84ab095a 0x28d625589fc93ef 0x28524fbc4a513ed))))))) (q (q (q (q (q (q (w 0x1b1c1754a378562 0x28e601585568d8f 0x26a51ac6171469 0x9dc3014a3b8216) (w 0x1bbe38486ee947b 0xe4251fc1ff1169 0x19cc3af4a41875a 0xa5632882951487)) (q (w 0x1d7c353c6bb0d4d 0x9dc522c65104aa 0xa421d4a4781ae 0xaa41484a49886e) (w 0x293613782d29497 0x144a527c45f0a4d 0x6341684a5191c2 0x1b1437e873494a7))) (q (q (w 0x109a52ac2eb0b96 0x18d252bc7030dda 0x1b041754a0b9416 0x155c01583108d83) (w 0x15843064a598aaa 0x29762e6863094b7 0x1d3e3f7874f0f81 0x143252fc3390b01)) (q (w 0xbaa530c4291222 0x176c2dd46c58d8a 0x29960d389e294c7 0x144a533c3cb0b55) (w 0xbaa534c3931292 0x29ae1ef89c5938a 0x194237dc7090df5 0xb0c3f54a439486)))) (q (q (q (w 0x106e066841a94db 0xd6a260c4c10c61 0x29be2bf857d00ae 0x2002521ca430521) (w 0x29c625284ab0c62 0x27fe32889ff090d 0x29ce295840f0a59 0x4d609a82b1053d)) (q (w 0x61253ac55d0b51 0x13bc32a4a77817a 0x15c3f7835b14f3 0x272627989c894f7) (w 0xbdc208841514f6 0x296253dc5ed0b76 0x29f652785270c0e 0x296453fc6090599))) (q (q (w 0x18dc5318a7d09e2 0xbe41b9834d06e2 0x8042dd87ef14f6 0x24fc2f685350afa) (w 0x15742fe4a7d8b22 0x1fbc4578a5912de 0x17b432a4a818ffe 0x16ac1d685149507)) (q (w 0x1cf439f870314a6 0x2a0c27b896f1502 0x8043f789f106b6 0x1fdc17b85cf00ae) (w 0x1cf62f685bb0b86 0x16aa4f8c30b086d 0x2a1654183998732 0x14d42be893f0e7a))))) (q (q (q (q (w 0x76a39eca7d0b22 0x155c015800f046e 0x18dc5318a7f0aaa 0x170402b82010b76) (w 0xbe41b9893f0bda 0x14d42be87ef0e7a 0x15842d3473d8b22 0xdc431b8a6314fb)) (q (w 0x1fbc53d82f906e6 0x200253dc5ed0402 0x196c32c87ff0b9a 0x15f439e8a7b0fee) (w 0x14d42f6893f0b76 0x9f4308473d8b22 0x34605c80d08c23 0xc421f8c2e307e1))) (q (q (w 0xb841ad431185be 0xfce17183f286b7 0xd721afc2e106bd 0xb84451435d85c2) (w 0xd2e27c834a9147 0x27324aac5f512a9 0x13f447a49cd89ee 0x26de17189b691eb)) (q (w 0x27ea1dec5010779 0x179c52d49fb8be2 0x287e2f98a1e94f7 0x2782532c4f514c9) (w 0x13c452749e18be2 0x7ae0df81ea949f 0x172a2afc53b0abd 0xb5c18145cb8a7e)))) (q (q (q (w 0xd2616c83488607 0x8c22e4c53f0b91 0x70411742318382 0x162e29e858a845f) (w 0xf7a2c4c53d0b11 0xb6c1ee43df85b6 0x6f60de81d087bb 0x14ca0e8c2d70601)) (q (w 0x9ec48a43018386 0x24562b089508a67 0x28824c8c65b1321 0x13e444e4a2189c6) (w 0x23ce27988f2913b 0x197a4dac9b510d1 0x18644bd465f8106 0x280e30b8a0292f7))) (q (q (w 0x281a509c4e51425 0x139c5154a0785b2 0x28d62718a349457 0x298250bc2db142d) (w 0x138c5114a6189ca 0x291e2f18a469447 0x2333c6670001 0x198400046698cd2)) (q (w 0x198e33180008cc3 0x722000c6650001 0x1a240e446658d0e 0x1a2634581c88d0f) (w 0xb220e4c68d0391 0x1afc17542c98d6e 0xbae36182ea8d17 0xdba191c6cd0645)))))) (q (q (q (q (q (w 0x1b9c202436f8da2 0x1a363af8650880b 0x1012328c75b0ca1 0x1cfc33e44058e9a) (w 0xc8e39f83228cfb 0x1a0a1b7c72f06dd 0x1aec33f46838e12 0x1a1635d86848cff)) (q (w 0x1b2235bc7450e19 0x1d1434846bb8e8a 0x19863a386608d23 0x1a2a343c7470d0d) (w 0x1ce4331468b8e8e 0x1afe39c86c08cc7 0x2360c72d0e1d 0x1cb434440018e5a))) (q (q (w 0xbae39682ea8d13 0x1b3a33dc6fd0cf5 0x1bf437146c38dfa 0x199e37e86668d93) (w 0x1a5a362c6fd0d89 0x1ae435046978d72 0x19a635c86688d43 0xc0629c82dd0601)) (q (w 0x3a29cc2e5001d 0x211c00746b98f92 0x1b3e3d6800e8d9b 0x3a368c84b001d) (w 0x1dc400746e39086 0x1bf6162897a8dcf 0x28d2384c05312d9 0x76411d470d8cb2)))) (q (q (q (w 0x3c18783f08e1f 0x1bd436a472d818a 0xb0c13e87e88dab 0x1ce60948a4a8e5f) (w 0x16aa39fc25f0475 0x14c0a5474586fe 0x80414f4747853e 0x2404213474d8546)) (q (w 0x102426d475b8c02 0x16f420585c089b7 0x1d7e028835e8817 0x12223b8c3a9074a) (w 0x12bc094862b11d6 0x173c53d47ad8552 0xbfc17e86bc91d7 0x2a0c27a87c08d7b))) (q (q (w 0x25ee298856e92db 0x16fa51ac0c507e1 0x19a43894a4b8bb6 0x6bc2954a7f8602) (w 0x16fa543c4cf0792 0x2a2e1148a8987ae 0x18da546c2fd142d 0x140a84a8f8b3a)) (q (w 0x2a4e15986369523 0x110254ac5c30b75 0x11a44754a97861e 0x2a6e1e0852a9533) (w 0x165c54ec2bd0c6d 0x2a863a48628953f 0x1ff23adc0d70eb5 0x1cbc3f5496d92da))))) (q (q (q (q (w 0x2a8e2c885aa8e5f 0x3a552c0d7084d 0x9dc3ad4aa78046 0x19b633686008eb7) (w 0x1952554c2fd140d 0x1b143944aab8bea 0x1c5c2af4aad8b12 0x622343c687155f)) (q (w 0x2ec4b14ab180ee 0x258a559c43b1492 0x126424e80bb00aa 0x232a55ac43b1492) (w 0x34c0c44ab78342 0x2ae61ca842900ca 0x2aee0a3814312c5 0x262a55ec2af05a1))) (q (q (w 0x15742d34abf8cfe 0x1bdc4498ac18bfa 0x175c3184ac3890a 0x2b1e27f87c0958b) (w 0x121417d83d7086e 0x2b2e1b9857c9593 0x18dc566c2bf0f49 0x1fd4567c4a5095a)) (q (w 0x1941cb4ad18b2e 0x2b561d685a695a7 0x165c5688ad78a1a 0x1fec2cf875d11b2) (w 0x2b3431a4ad18fe2 0x2aba566c4a5095a 0x143418f83af0d16 0xbe41fa85d1159a)))) (q (q (q (w 0x17f42ae81df15a2 0x1d743a9889311b2 0x1fbc3fd859f0eb2 0x1fd43f887ed0ff2) (w 0xdc45614aaf8ffa 0x15f45678ac38672 0x1cf41eb853514de 0x1ffc3f78aaf0b22)) (q (w 0x2abe45787fd0fea 0xa44212812b0d79 0x102c2dd822907ae 0x15bc17c81e90a62) (w 0x165c3f582a50ae6 0x29c44fb86350b0a 0x1fbc25284a907fe 0x170c3ee87ed0ff2))) (q (q (w 0x15ba0f4c3410b3e 0x1afc29887270b16 0xf641d883af0b76 0x7a4242850d07ae) (w 0x1bb437a871d11b2 0x1d643ab875d0ce6 0x1fe42cf83410d1a 0x7a62e188010fda)) (q (w 0x14d44d58acb14dd 0x170c0f487fb0b22 0x1fbc3f988af155e 0x1ff440087f50fe2) (w 0x1af615f863683d3 0x12b43d284a50b2e 0x174415f86348e4f 0x1e9439389f785f2)))))))) (q (q (q (q (q (q (q (w 0x29c63f784a5095a 0x165c31883790b55 0x1bcc5648390955f 0x261428686ff0da6) (w 0xd042cf85971593 0x2b464e283dc9597 0x143405883b1075e 0x1bec46c84850912)) (q (w 0x2b242c2856f0e46 0xf842dd853115b3 0x2b2c17c83f50ba2 0x1fbc2cf834114e2) (w 0x10743fe87ed0ff2 0x2b0c3238ac89597 0x2b3c29a857d0672 0x1cf41eb83e105f2))) (q (q (w 0x1fbc56587fb0b22 0x2b62561c7fd0ffe 0x1fec298859f0682 0xfd41f0873d0b76) (w 0x170c5388aaf05f2 0x1fbc0f4841d1586 0x1fd43f887ed0ff2 0x15fa0f4c7fd1002)) (q (w 0x2b0e2c88a7183ea 0x1fac3fd8ac98a6a 0x7a4565c61f0c36 0x6220f4c7fd0fea) (w 0x36c1d88a0715a6 0x2ae41ed83d901a6 0x1b643e084250852 0x1fe43ac875d0dda)))) (q (q (q (w 0x17b40f44ab98fba 0xd0450041e98ffa 0xe142864a018b3e 0x1bd446c8425090a) (w 0x1d643ab875d0dda 0x10941c5850c959f 0x1bdc37a86ed0e02 0x143448884248def)) (q (w 0x1bdc2428387071e 0x5c1814387959e 0xe3e0ef855e8607 0x1fda37bc7530bfa) (w 0x39c21d41e983d2 0x134c17c4acf89fe 0x2b3c3e044d189a2 0x121456dc3d715b3))) (q (q (w 0x2b6e56d8a0095bb 0xf5c2be83390909 0x2b7256fc73d0a6a 0x17bc56f87fb0682) (w 0xbe41f08ad895bb 0x2b862f787ef0b2e 0x2b843ab86f515b9 0x2b863f884550f12)) (q (w 0x1f04571c4ff1555 0x1fd457085e10fd2 0x1ffc4b787f51596 0x16aa570c8010ffa) (w 0x2b9e2be8ae586e2 0x14d42c88ae994de 0x1fc43f7859f0ff6 0x17441f0841a95d7))))) (q (q (q (q (w 0xe4c18183908837 0x106c39382f88607 0x2b8425284ad0f4a 0x11543c487fd15d6) (w 0x1fdc3f781e912de 0x7a640087f50ffe 0x27aa20dcac70881 0xbfc55c49eb881e)) (q (w 0x17bc33487e90fe6 0x16ec36386530be2 0x10c29883b1075e 0x15bc2b9850d0162) (w 0x1bd438e88d90912 0x1fe43ab875d1402 0xd0430d87dd0fda 0x60c17d8ad29573))) (q (q (w 0x12241eb811f0882 0x2b7c3fd83411402 0x1b643e084ff01ce 0x17bc3ab875d0dea) (w 0x17bc2168654958f 0xe4417d841a95a7 0x261428686ff0da6 0x2b4c39e87fb0682)) (q (w 0x2b1c2f087e901d6 0x17bc2cc84430ffe 0x27ac23f84771596 0x1fdc3fe8aeb0b32) (w 0x1fd40f488010fe2 0x106e4f58ac483d3 0x1ff43f7859713ed 0x12b43d286bd1002)))) (q (q (q (w 0x1fd43fb81e9094a 0xafc16841e99002 0x27de2b1855493d7 0x1552562c3070be6) (w 0x6345284ac7860e 0x14141c181e915ba 0x1e244b784430902 0x2b2e3fe87ff08aa)) (q (w 0x2b6a569c2f314dd 0x2b1256dc7fd0bde 0x2c41ee4add8a6a 0x2bae2c887fa95c3) (w 0x110c22a878915b6 0xca419285a695db 0x16ac19785a895df 0x2bb429a8ae895e3))) (q (q (w 0xe0c3f78adb0ff6 0x1ff44b784430902 0x2b6e3ff84550f12 0xc041ee86c90e21) (w 0x2884242856f0162 0x18943a486f30e36 0x2bb62cc880095d3 0x16443fd834115d2)) (q (w 0x7642ad4af38b0a 0xd441f68963061e 0x2b742be8a6f0e7a 0x2bd62f787ef0a6a) (w 0x17ec57989851595 0x111c2268adb0c8e 0x2b842424acb8ffe 0x26141814ae19442)))))) (q (q (q (q (q (w 0x1b8457086f90dae 0x161c34582eb0d96 0xd043f687f915d2 0x16e413d88fe95c3) (w 0x2b2c5778ac5087a 0x2bcc57a87fb15c2 0x17842fd87e901d6 0x12041c18adb0c8e)) (q (w 0x113422384510886 0x1e243fe896f0bde 0x2b7a226c7ff08aa 0x12043f7853515a6) (w 0x18942cb88008bf7 0x1fbc1fa83fb05f2 0x2b445628acb8b0a 0x2c429883b1075e))) (q (q (w 0x2364244856f0a1a 0x1d7437a871d0e96 0x167c1a08a010eae 0x1fe42c285910ff6) (w 0x272569c41d0fda 0x156c3b48023003a 0x144418783b3031a 0xdc438089630a1a)) (q (w 0x15f437a835106ee 0xfb417c853515be 0x17bc3f7873d07c2 0x2b743fe844d15a6) (w 0xfec560401d8ffa 0xeb41d883af15a2 0x2364244850d0162 0x1d5c3ae88930dea)))) (q (q (q (w 0x167c1a08a010eb2 0x1074569801d0ff6 0x11343ff87ed0ff2 0x17b429a8a62803b) (w 0x10a400a8396813b 0xebc50b835185fe 0x15cc28680430762 0x1c7436c88d90912)) (q (w 0x1d5c3ae86ed0dea 0x1fec2cf83410eb2 0x1f743fc85850b22 0x113400e87f3070e) (w 0x2b0629a8a6e86ef 0xe0c3f7873d05e6 0xe1c1eb87fd0902 0x2b6e180857495a7))) (q (q (w 0x1c441a8865d0086 0xec41d786c51232 0x1b6446c84890a1a 0x1d7437686f50e3a) (w 0x167c1a087590eae 0xf641bb8ad30ff6 0x743f9838707b6 0x11343ee87ed0ff2)) (q (w 0xdde2c88af4803b 0xfc00b80b114fd 0xe4c24484850ade 0x1b4c379871b0722) (w 0x29fe1a0850d0dfe 0x1c6c2b7853114c5 0x2b2c17c87490b2e 0x2c41eb8ad107ea))))) (q (q (q (q (w 0x1fe43f78489090a 0x2b4e2c287fd0fda 0x7a436285c50c49 0x1444180818d0e22) (w 0x26bc38087490ade 0x2b4c37c86f50de6 0x14143ff87ed0ff2 0x12043fe83770ff6)) (q (w 0x158c2d641e98b0a 0xec41d781e915a7 0x1fb42c28a7f075a 0x191c2ee844d0fba) (w 0xddc3fd83410bbe 0x22bc3ff85e10fd2 0xe0c24087fd003a 0xf74173830283d3))) (q (q (w 0x433086e10d96 0x121401f80170162 0x1bcc1c883930912 0xc0e28686ff0da6) (w 0x1fec1a081e9130a 0x22bc2ef87e906ee 0x113400e86470bc2 0x1ffc1c187dd0fda)) (q (w 0x15f200ec7fd0902 0x91c2e541e98a6a 0xf842dd42478c06 0x17f2226c5ef0ba2) (w 0x12ac5764247848e 0x1e9425286bd003a 0x742558801095a 0xda41b28390803b)))) (q (q (q (w 0x170c53a85fc8d97 0x19a256fc7ff0c62 0xe541c88041002a 0x77c2e5875295db) (w 0x1cd4123855f038e 0x224c34586c50e2e 0x25ec2aa41c78eb2 0x10942b182fb070a)) (q (w 0x71c1fa83f905f2 0x1fe43f787fd0bda 0x1c743ac86ed0fda 0x16342cb87fb0eae) (w 0xf7a4bdc5850c42 0x2bce2128429015e 0x16443fd856f070a 0x1b7c2c28af58602))) (q (q (w 0x12c436289190e22 0xec41d7897b1002 0x743ff87ed0ff2 0x1d64376896f0fe6) (w 0x25ee45787570e3a 0x1fa43e084fb1555 0x157412340d981b2 0x17b435b85550e62)) (q (w 0x1cc629887fd0602 0x1f0427d81370305 0xf7c57686e48307 0x1b962128429015e) (w 0x1264576c4fb0f81 0x14d43fd856f0672 0x1d6444983d71422 0x17b43fa87570e3a))))))) (q (q (q (q (q (q (w 0x15ba508c2fb0ffa 0x19a42c887fb068a 0xc04508842701b2 0xbfc36286c70e22) (w 0x1fb43fc86e505fa 0x1d6437687f50fba 0x1d7436c87570e3a 0x200425a84b10b0a)) (q (w 0x743ff897b0b32 0x22bc4b787f3094a 0x1c4436f8af492f7 0x1fe41d886c51232) (w 0xd7257ac5850fda 0xbf43724af786ea 0x224c37b4af98762 0x1940c146f78eb2))) (q (q (w 0x19a20c1c0d3031a 0x7a43fd834501b2 0x109c0c183930672 0x145437b86231422) (w 0x2bcc3d282ff130a 0x1c4436f84b90602 0x1b1c48c81c70e2e 0x12943fc868b0d8a)) (q (w 0x2be43fa87fd11b2 0x1d64376875d0db2 0x109a06cc7ed0fba 0xbec0c187311422) (w 0x1b2c3d285150726 0x12dc1b6836906ca 0x12943fa80d9096a 0x1b643ac88930dda)))) (q (q (q (w 0x743ff875d11b2 0x25ec457896f0fe6 0x12c456f880081b3 0x1d64449897b01b2) (w 0x3664b788af094a 0x18dc0c1c201127d 0x167c57541c78b1a 0xec44e28af2868b)) (q (w 0xc4c17543658716 0x2bcc1eb86e10e7a 0x1ff43f687f9084a 0xbe41f1873c85d7) (w 0xc244b1436d8fde 0x158c531889507de 0x15c1a7836d05ea 0x71c1a2893f03d2))) (q (q (w 0x1fec25285ed0a6a 0xe3c30043458b3e 0x1a2c38b838f8bfa 0x3641a287fc896f) (w 0x225206cc01d0fea 0x1cf21a2c5ed05f6 0x15f2311c3e915ba 0x1ff2345c58f069e)) (q (w 0x1fd42cf87fb0c46 0x1f02363c0d9003a 0xfa424e86cb826e 0x12e43d284f7094a) (w 0x743fa87fd0e2f 0x165c2d7473181b2 0x91c2ae88bf141a 0x1fe43f786c50e6a))))) (q (q (q (q (w 0x20043fa84a50fda 0x12cc36587a492f7 0xeb41d883af12f6 0x129424e87ff0706) (w 0x1fd43fe83e909ee 0xbec3a784408967 0xce402a84b30722 0xfa42f78499093a)) (q (w 0x224c36c87310ffa 0x129436387590eba 0x743fa80d909ee 0x1b1e07c8a968967) (w 0x12743638abb0f81 0x17843f487fd07d2 0x12943ff84b30bba 0x743fa80d909ee))) (q (q (w 0xfa42f78ab48967 0x110c3fe86c789ee 0x1fd425280d90966 0x24041b240d9803a) (w 0xd961d783b1096e 0x9140ef866b0e31 0x17f4300838f0967 0x1ba43a5873b0c52)) (q (w 0x2741eb84250dd6 0xec41c5836507ea 0xe2e2c881e886cb 0x743fa86550926) (w 0x16ec2f6859f0ff6 0x1fb43fc83650b86 0x17b43f987ff0fba 0x1fec0e388010a6a)))) (q (q (q (w 0x1ff406c88af0b3e 0xc4c3434365803a 0x1804540824503be 0x1f743fc86290bfa) (w 0xdb20efc8af0ffe 0x158c1b6c1e9069e 0xe3e2f688950b22 0x10940ef83d71529)) (q (w 0x1c0c374874b1126 0x200428686ff0e02 0x1fcc1c181c706ca 0xe3c17d85350bda) (w 0x22bc3fe859f0ff6 0x71e00e87f501b2 0x2bba0efc48f0715 0x77c04e873d0b1a))) (q (q (w 0x14d41c781c709b6 0x1ff42cf87fb0bda 0x17f20e3c01d0fea 0x1d4c37b86290966) (w 0x1d5c3a587591126 0x171457a85aa83bf 0x1ffc3ee87f903be 0x1d6437687f3003a)) (q (w 0xec41d687570e3a 0x1d7446c850d075e 0x77e06c88af038e 0x20021b2c55d0b59) (w 0x27f40c681df11ee 0x36606c88af038e 0x17bc0e3c4f70ca9 0x273409e84de83bf)))))) (q (q (q (q (q (w 0x123e0ef87fc871f 0x362259c58d0b55 0x36600e87f5091e 0x12de31488c50a21) (w 0xd6417982f5071d 0x2b621c7c3e90e7a 0x17bc22a87890886 0x1fd44b787fd07d2)) (q (w 0x763ff80d9003a 0x46206cc5790aa9 0x1a4c0de40d181a2 0x156c19485568233) (w 0x18d42db829e8af3 0x1a4e54187fc8d0f 0x1a4a08cc6670231 0x295c28846cb95da))) (q (q (w 0xe0c3f78ac08dd7 0x1bde39e82f30b1a 0x16344d585b314e1 0x1ff430f87eb0dee) (w 0x186c3fd86171002 0x1bde00e86cb0fea 0x14d40f4837314dd 0xe0c3f7858d0e33)) (q (w 0x1fec30b88010ffa 0x7436587f50c36 0xc3c21f401d8dee 0x8fc15146cb8be6) (w 0xcb419988be8def 0x22be4ee852a8e63 0x24061ad800907e1 0x1fda1e6c3cd15a5)))) (q (q (q (w 0x7600e896f92da 0x4724bdc5ed1129 0x2d6167811b016a 0x46e15781f50541) (w 0x1d4a4d5c73111b5 0x158c45f49c58b86 0x295e2c68a929423 0x1e2403981950ed1)) (q (w 0x61446681870e9e 0x1d3e0c687f30f82 0xb32338c6710eb9 0x231431548cd84fa) (w 0x12e41548513118b 0x155401581da94e3 0x179c32a4a818aae 0x228e20388a2952b))) (q (q (w 0xbe254bc58f0af9 0x116417c4ab58ace 0x15945634abb88c6 0x3e43654ac18bce) (w 0x15541938a58958f 0x11d423682f895a7 0x11d614082d288db 0x179c53d84150bb1)) (q (w 0xde444845d98ac2 0xa043094891881e 0x164e1a7859295b3 0x2b7615080c1047d) (w 0x8cc1364adf853a 0x1af62ca86bc95d7 0x122245fc9dd117d 0x16b2576c51111c2))))) (q (q (q (q (w 0x10bc39e4af3875a 0x225429a832715a6 0xe0c2b08af98fde 0x743fe8afb8bca) (w 0x2bfe2b0801c95fb 0x184c13e85351501 0x17ea581c5e51603 0x2bfc5814b058b22)) (q (w 0x2c0e57e87fd003a 0x124c4b181f70b05 0x195412e85c107de 0x297212ec5e50c26) (w 0x124e3f785910e32 0x1fbc2c8890d14b9 0x1fb4579830292c7 0xc0e32086470fba))) (q (q (w 0x110c3fd8341083a 0x183a52ecaff0956 0x1ff42f28b0784fa 0x25ac23c4b09803a) (w 0x2aac281826901ca 0x2c242e7860b0b6a 0x2b4c2f187e90902 0x743fe85e515fe)) (q (w 0x2c0c4008a5d0fe6 0x182e3f783830fee 0x2aec2b087270605 0x1fec1a087ef083a) (w 0x2c1a393c01d0886 0x1ff42f285cd0ac2 0x1fcc2f187e9003a 0x1fdc581860b0e4e)))) (q (q (q (w 0x1fec1a083028c17 0x2b82181c8010956 0x114c2278ae90b0a 0x1e22227c4ab0682) (w 0xc0c22787278502 0x184c20e86410c8e 0x200457f860d0b86 0x743fe85e50ff6)) (q (w 0x179413e86128607 0x1fa42b0801d0ffa 0x7418187f30bc6 0x113e2e68a5a8607) (w 0x1ff42f2860b0606 0xc0e58187f7003a 0x12661bf83750931 0x286a305c27d0039))) (q (q (w 0x1fbc3058a190b9e 0x15842f187e90ffa 0xc0c3fa848f0fe6 0x764135448f803a) (w 0x126455d40e981d2 0xbe224cc3e909ee 0xc1c1958a5d86f2 0x10dc2b0860d0b9e)) (q (w 0x1fbc36383e909ee 0x8d414f4ae18bca 0x2bfc305861295d3 0x2b843f985e30fd2) (w 0x123c00e87fd0bca 0x2be2181c3030fea 0x1d3a247c5e50706 0x28843e0811f09fe))))))))) (q (q (q (q (q (q (q (q (w 0xd043ae870d0df6 0x107457d87fb0b3e 0x1fdc30b87fd003a 0x1ff2305c4430606) (w 0x2b6a247c01d091e 0x285c36280430e22 0xd4451083b1075e 0x1bbc37d871d0a1a)) (q (w 0x1d743ab86ff0db2 0x1fec2cf83410cea 0xe1c1ec8aff091e 0x185c255860b0fe6) (w 0x1fdc3ee87ed0ff2 0x2b5a021c4430606 0x19d437f87170ac2 0x1cf43fd86150b3e))) (q (q (w 0x1fbc1f484630932 0x110c18187f7003a 0xe1e3fe80430fea 0xdb63fa859106d9) (w 0x1e94231c2bb14a5 0x110c28685150972 0xe145658424891f 0x161457a856f0962)) (q (w 0x123c1d683af0b4e 0x1fbc4b58ad30a62 0x1fcc22185e50706 0x1fec2cf88010c2a) (w 0x1bfc3a486ef0e3a 0x167c33a875d0eae 0x2bfc57e87fb0c2a 0x1ff44008043070e)))) (q (q (q (w 0x10e18187f7003a 0x10c00e83830925 0x2be21c3c4810ffa 0xe1c3fa89630666) (w 0x10c00e85e50706 0x173455743338ffa 0x2aec3fe8043003a 0x2ae21c3c01d0fde)) (q (w 0xf641d6818d137e 0x280428689fd07ae 0x742e684430fee 0x19d437f87fd0086) (w 0xccc3fd859f0c36 0x2bfc1c387f30606 0x742e687f7159a 0xa82021c7fd0086))) (q (q (w 0x13ec32a43338292 0x1ff42f287c1070f 0x10e02187f5003a 0x143431283ad137d) (w 0x12ac30b86ff0e92 0x167c58287fa891f 0x170c24786f30cea 0x741c1856114f6)) (q (w 0x185c02183030ffa 0xe42249c7f70956 0x2c456883b1062e 0x28042c38a2107ee) (w 0x16142fd87fb0682 0x1bec30685c30c4a 0x19d43ae87490db2 0x17941c187ed0ff2))))) (q (q (q (q (w 0x10c181801d0ffa 0x124c3fb84ab0c2e 0xddc540431795fe 0xc5c2cf87fb0a6a) (w 0x1ff42f2838315fe 0x20043f98481003a 0x1ff42f2860c862f 0x17ea1bbc043003a)) (q (w 0x1d7437d87fd0706 0xddc2e186250b0a 0x185c33a874915fe 0x124e3fb84ab0606) (w 0x123c2d3841f1481 0x1d2430b86250b0a 0x1fec1a08a010956 0x1b641bb85c30926))) (q (q (w 0x185c18186750eba 0xdde57f87f70956 0xddc2cf8b010ff5 0x1ff42f2831715fe) (w 0xc5e4008043003a 0x1fd40218ae10039 0x1c9a1bbc7fd062e 0x2b54286841f8892)) (q (w 0x184c2e186250b0a 0xddc3f98aff0c1a 0x179433a86ff0e92 0xc0c3fb801d0ffa) (w 0x9721bbc8010086 0x29642ab8a810612 0x1fec44a85350c46 0xe0c3f7859f0ac2)))) (q (q (q (w 0x118c28a425d8bca 0x19d437f841f091f 0x179430984b90f4a 0x129436387f315fe) (w 0x1fd412e83771002 0xc0c18b801d0086 0x169a20fc7fd0fee 0x107c1d6850715ea)) (q (w 0x12d436387f315fe 0x1bbc38e84a50962 0x1fdc3ae875706ee 0x1fd412e88010606) (w 0x743fe8043062e 0x1fec2b3836c86ef 0x2bba1b6c8010c2a 0x22d44e685c10aee))) (q (q (w 0x292439e84371566 0x1b1c1f484f7071e 0x7d452f438f8fde 0x1bfc36983910b22) (w 0x2b643c443e98a1a 0xeb41f4841f8892 0xe3c3f983450b5a 0x1fec3fa825d0bca)) (q (w 0x200430c87eb0c2a 0x10c18b837706da 0x97600e87fd0fee 0xbac3768703091d) (w 0xd142d683ad083e 0x12d436387a50fe6 0x97425284b90962 0xddc30a87fb06da)))))) (q (q (q (q (q (w 0x179440083170fea 0xc0c3fb801d0ffa 0x1664319425d8086 0x10c227825c85d7) (w 0x7600e87fd0bca 0x10e2dd8a350b79 0x155200ec96d0039 0x174c17c425d8616)) (q (w 0xc5e2ca86328607 0x2a021a2c4491549 0x2a5a13fc61304fe 0x225c288436d869a) (w 0xe3e17a84d686ef 0xfa636287350b91 0x127220fc37313a5 0xb42227c5bf0182))) (q (q (w 0x1bec244448f8566 0x9bc12944938eba 0x9241fe83e88933 0xf842e785ba8493) (w 0x18ac12486248963 0x12d61dd899c8493 0xea2283c3ed0875 0x15de18588f50ebe)) (q (w 0x174e17982f708ed 0x17ee1d58055030d 0xb42305c59b0b55 0x1b1e2d586238412) (w 0xeaa38bc19b05a1 0x170c2df47278672 0x160c102857c8e9f 0x194c2b0827e8ebf)))) (q (q (q (w 0x22561b682f884ff 0x1fc434985010f81 0x111c28a401d803a 0xf961f2849c912f) (w 0x13f421f80bf13e1 0x18da4b1c30b0be6 0x26fe160899d8b32 0x17b44e6c4f90ca9)) (q (w 0x27c60c688f693a7 0x1952472c8e50525 0x8a41334a358bba 0xc9c39887709483) (w 0x165c181473185e6 0x159c15e86370c6a 0x16642d543038fde 0x18cc20a82f88acf))) (q (q (w 0x169418182bd06f2 0x16a2181c7ef065e 0xa4a181c3030b32 0x15842aa432f8ce6) (w 0x16a428f86228fdf 0x1fdc524c5610b5a 0x1a4c00e88010cb2 0x297c181856694bf)) (q (w 0x1ffc32d896e8607 0x144200ec01d0606 0x12da181c4b9118a 0x622462c4b90326) (w 0x9e4301496f80fa 0x2a5e094848694bf 0x1f02552c5eb0c25 0x2fc0074aaf833e))))) (q (q (q (q (w 0x75c1114027804e 0x204c2cf8808817f 0x2ae62d188089567 0x185c40181491019) (w 0x7ec1514acb8c32 0x2b5622a870c959b 0x18aa56bc5350b05 0x7fc1514adb8552)) (q (w 0x133c26582f883ff 0x2b860a484a28997 0x1daa57ac4c90c6d 0x17b440a4af98766) (w 0x101c227877095f7 0x113e17b840f0822 0x113c17c83750b55 0x22c48388150bda))) (q (q (w 0x201c1d283a900a2 0x20242d087e912d6 0x174a227c8130b3e 0x113c27e84f30656) (w 0x174e409859f1012 0x1dc61af80570441 0x16ec2d6854512bd 0x194c40985a10fd2)) (q (w 0x2bfe2568a2295fb 0x10442038afd1029 0x201c22785d305f2 0x101c2dd444f92d6) (w 0x1a2c17c85d38822 0x16aa57ec5ed0a6a 0x174c17c8b018b1e 0x201c40a85ed0a6a)))) (q (q (q (w 0x88a227c44f12d6 0x2a0c40a407980f2 0x11dc27f87c29607 0xf1c58185a90ac2) (w 0x113c4b582f706f6 0x2c160f4881488ef 0x36658285a501b1 0x3642c185351029)) (q (w 0x366581844f0ca6 0x20522d2c515101d 0x2bf6403896b15fa 0xd6c0fe80510441) (w 0x1fa423b80d915fa 0x174a06cc3830b46 0x194c40a84778a6a 0xeec17c4afd9606))) (q (q (w 0x2024227896b100e 0xef206ccafd01b2 0x12043e188d50ee2 0x20241dd85a10fd2) (w 0x113c06c88130b3e 0x3d407789068ee3 0x62a582c5f30882 0x622583c14301be)) (q (w 0x75c071802d021e 0x11f2016cb07120e 0xd54582802d152a 0x16843f488d5077a) (w 0xeec17c84070782 0x13e4403896b089e 0x167c4048771101a 0xb63e180d91026))))))) (q (q (q (q (q (q (w 0x11da06cc5530445 0x2bf417c410f8bda 0x163c2a185a686ab 0xd54016836d0776) (w 0x2742203c96b100e 0xe8c32a444f881e 0x16b42a3854b0446 0x204c2d087e9005a)) (q (w 0xe6c32a4407880e 0x101c01688150bda 0x204c4038354880f 0x101c404896b0b3e) (w 0x167c580881286ab 0x16a42a1857c88ef 0x163c016847706e2 0x20242cf881306aa))) (q (q (w 0xdc41af402d880e 0x1444470848486ab 0x5140a0890686bf 0x15fc1ba835a880f) (w 0x25241c944778b06 0x151e1e1852a88fb 0x28722a9c239053d 0xb4a3b8c0a5066e)) (q (w 0x191433648e18346 0x30414e466d8c96 0x1ec57c49d18542 0x1bf257cc7e911aa) (w 0x18642e54afd8252 0x90c34f87350462 0x2c160c987a08d3f 0x10fa583c2a90f41)))) (q (q (q (w 0x1a8a584c437004e 0x15542ad855d0396 0x2c361b883d49617 0x27e417c840f0939) (w 0x1106220843b064e 0x2c3e07781430315 0x25e627089790ca9 0x3a588c4e10ca9)) (q (w 0x102452e4b13817a 0xc9452ec4a3093e 0x2c5e11d85c0962b 0xef41aac3550751) (w 0xea4451843e9633 0x250e07789429147 0x9aa37bc1f90ded 0xb841de4b1b83aa))) (q (q (w 0x8142d44b1d85be 0x17ee04185fa963f 0x2662590c1db0ab5 0x3bc0c24999828e) (w 0x2c96185855a9647 0x2c561d58b15074d 0x18d4319837f09ad 0xce42c28580964f)) (q (w 0x2cae34d82149653 0xc2c4e788a3143d 0x8c012855a9147 0x110649d8440943f) (w 0x2cb607980ed11a5 0x2cbe001800901f9 0x155a520c1cb1481 0xa9c1474b318ac2))))) (q (q (q (q (w 0x1d52153c2c30456 0x17b443847558112 0x2632274cb1109d2 0xdd42c14b3380b2) (w 0x1ac3b24b358afe 0xb1c3e14b378f96 0x2cee25c85109673 0x2cf640685e310bd)) (q (w 0x16ec0628ac30475 0x1a3259fc5e50b7a 0x29442444b419376 0x193c322863f095a) (w 0x1a56333869494a3 0x23c25a1c1b705a1 0x21c0c44b458586 0x2d144834b4781c6))) (q (q (w 0x208c161880c968b 0x237e46f87c29693 0x29b25a5c1431255 0xb143f44a6d858e) (w 0x2d3613d8a6d0a66 0x1b5624486d50725 0x20aa581c27b1605 0x2c0c1618b4f9506)) (q (w 0x9ec15788df09ea 0x1ae25a8c1b705a2 0x87c011804d13a2 0x2d4e0f682a10442) (w 0x88410f804d154d 0xb440cf8b52954f 0x2ce45574b55855e 0x2af4557c27b033e)))) (q (q (q (w 0x2abc1684b5596aa 0x204a557cb55169a 0x294440a8341127e 0x1dac5a481930252) (w 0x1ec57c88d509f6 0x83c06f8221030a 0x235a5a6c80f11be 0x83c5a689b3010e)) (q (w 0x2d36104820111be 0x2d34110817f1605 0x14cc15d87a70402 0x67c1688aaf16a2) (w 0x2c0e13d8b5511be 0x237c110817f169d 0x204043800e82ff 0x20a25a6c8df1366))) (q (q (w 0x1b4c49f83930682 0x26144a386ff1056 0x1db44108b490326 0x1ec27f84fb103e) (w 0x8840c28065011a 0x12e40bf8b4d01be 0xaec10082090f52 0xb44327864d0c7e)) (q (w 0x247440e88df033e 0x67c58182c3104a 0x2d445aa8aaf11be 0x2ce43e0417f84f6) (w 0x251e280899e923b 0x267e15089d1154d 0x10542eb4aaf83da 0x176a581c6370c66)))))) (q (q (q (q (q (w 0x294259cc5bd0816 0x4a45a6c3410766 0xdde1bb860096a3 0x29a25aac1931699) (w 0x193431f83b30682 0x15e41884a698c9e 0x2d6629a855a96af 0xd720cec19d1561)) (q (w 0x2d6e25189f9011a 0x29a22ebc9c10bad 0x26cc15049c1895a 0x175c2ea4b5d83da) (w 0x12ac25687bc8bab 0x1ea45a688228baf 0x2d7e414881f0eda 0x2d8608f8145028e))) (q (q (w 0x47c0a0814316bd 0x23c45a688e896bf 0x1b9c37181630d9e 0x1b3e08f8b6116be) (w 0x20940a2814111dd 0x13d40d0818891d3 0x1e940c8878896bf 0x191431f8afe96c3)) (q (w 0x2d962a585ac96c7 0x2d9e3dd84550f09 0x2da643984550f29 0x16b25b5cb4d0ff5) (w 0x4a45b14b6d93ba 0x1e943c487f708aa 0x2dbe16287ff0fea 0x2dc604380811689)))) (q (q (q (w 0x20244078a690ed5 0x29a43b64b739026 0xb0c40f88251052 0x13fc32a4b7396e6) (w 0x2afe55f870a96eb 0x16a25bbc6d30725 0x17cc5ba4b798b1a 0x2dee389830096eb)) (q (w 0xe4a5bec3410721 0x17bc32a4b7f8682 0x2e0e0988b229703 0x2c8e27f81411645) (w 0x21c03d80810dcd 0x128c4fc835c8dcf 0x3d4043818a970b 0x2d6c5874b8789fe))) (q (q (w 0x270c5c3800f07d6 0x7ec0fc84ff0292 0x204c5a6880887d7 0x2c3e40787a7101a) (w 0x1fda5a6c4ab1031 0x1fd43f887a516d6 0x2c3c3b54b5b8ed2 0xa7a587cb5b058e)) (q (w 0x7cc1504b6b847e 0x1fd4163880c83e7 0x2e2627f8b80970f 0x2e2e3fb82c7101d) (w 0x21d2349c4ff0d25 0x2e362eb87b30972 0x193c325863f06ed 0x2e4616387fc971f))))) (q (q (q (q (w 0x278e29489e309b9 0x2e4e40582c70fe5 0x18925cac5cd0c65 0x179432a4b978b0e) (w 0x2e6e5418b6a9733 0x49c53f85871315 0x14043f88b0f0766 0x193432287fb1506)) (q (w 0x1f743f687f904de 0x1c2c33f87690f4a 0x14445c387fd1002 0x2e2c224864f0c7e) (w 0x5fc163878901ae 0x1b1253fcb751726 0x724244865d067e 0x161431581570cca))) (q (q (w 0x1ff453f873d15e2 0x1fb43fc8645170e 0x1c043a586f30fba 0x41406580c9018e) (w 0xbc01880330f4a 0x35c385867f020e 0xd141eb876904de 0x18fc28886ff0dd2)) (q (w 0x2e2c5ba8b930892 0x193c325817f0f12 0x2a0a0abc2c71002 0x55c3fe81c989f6) (w 0x69c0c681a30336 0x172c5c74157858e 0x2e6436487ff0e6a 0xd1424084fb07be)))) (q (q (q (w 0x31c32586ff0dd2 0x19fc08280cb0192 0x193c31f85110e16 0x35c0d38b8b0892) (w 0x6341378b751726 0xb1c3c4819b0f4a 0x2e440ab862102fe 0x5fc5cc828282af)) (q (w 0xfc08c433f9722 0x8a41c98a5104ae 0x1fc414f83b3140e 0x2e1c19f850102ea) (w 0xcc018802f02ae 0x41408380c70196 0x1bfc33f86a70da6 0x192c31f85110e16))) (q (q (w 0x634137864f0c9a 0x1e943ee87ed0ff2 0x35c0d187690336 0x5fc16387890892) (w 0x2dd45c981a71716 0x1a1c06289b6805f 0x52424e8635053e 0x12e45c3880109f6)) (q (w 0x1e9401784a5095a 0x69c5c5819b058e 0x154c40a402f96ea 0x1baa017c02f1736) (w 0x466327864b0c7e 0x1daa0abc2ff1519 0x285a12bc769058e 0xb4a19fc3430676)))))))) (q (q (q (q (q (q (q (w 0x2702343c78b02fe 0x7ec23b46c98326 0x26de0fd85828e6b 0x13724e0c5c31511) (w 0x25ca53fc2f305ea 0x29fc4f44973971a 0x29fe2f685be93d3 0xbe2544ca1f017d)) (q (w 0x265a1e4c3c9079e 0x2a3658989978042 0x2c3e329826b04ce 0xde4266890d09ad) (w 0x1f125c3c41509a2 0x185430c87d503ea 0x2e6e0f88a289723 0x1f3449184471135))) (q (q (w 0xbdc1ea4b9d8bf2 0x2e8615982cc973f 0x135a5d1c59915e1 0x2e1c31b4ba586f2) (w 0x2e9e15e8b878c66 0x2ea62cc87c91746 0x122254bc61f152d 0xf4417c4bab8682)) (q (w 0x2eb62b0892287a3 0x1f3a5d7c1e70ae1 0x43c44a4bb18956 0x2ece18285350f92) (w 0x14d43e485cf1129 0x22561828bb314f6 0x5aa1b6c53506d9 0x1ce428887a1031a)))) (q (q (q (w 0x1bc437486730dfe 0x1f442558447084a 0x187c3ed86571392 0x12c3e281670b1a) (w 0x160c51f81fd00a6 0x237435c835703d2 0xf8c20683e70f9e 0x136c3e687c907ae)) (q (w 0x14d42058229021e 0x28c40f4404b8bda 0x1ce44c185fc87cf 0x5bc54087a10aba) (w 0x195c11482010406 0x2e6c46f87c50c2e 0x27243e884471452 0x1ae445a82370182))) (q (q (w 0x1f3c3ed838b06ae 0x22742e184190ba2 0x43c205804b0b76 0x248c1b682f909b6) (w 0xc143e688950fb2 0x17b43e4830b061a 0x1102025c2fb0a6a 0xbdc531410f89ee)) (q (w 0x43c38c835b0c6e 0x7c454083290622 0x8dc06080bd0402 0x17b43e48005018a) (w 0x15c2bd804b0a6a 0x15ec572835a821f 0x2c1a186c04b00ae 0x239c08f828f02de))))) (q (q (q (q (w 0x59c2d18757052a 0x80c10081f10f82 0x8ec3ed89590cae 0xf8c2dd84190ba2) (w 0xc341a782f909b6 0xc3c18486991246 0x1f243e2810f0d72 0x12c3e585350bda)) (q (w 0x8a402b81e30fb2 0x141f8410f83ea 0xfb435c430d8622 0xd3c1864329861e) (w 0xfbc35c435785f2 0xd5c179830914de 0x43c2e0840b0652 0x17b43e4857b00ae))) (q (q (w 0x1ae2087c04b0a6a 0xdb648083ef06b2 0xe2c29a810f1451 0x103610281e8821f) (w 0xf9a212c44b0eb5 0x14d4179830906da 0xdb608785cf0096 0xbe41ab840d1669)) (q (w 0x14d43e4832906da 0xd5e08785cf0096 0x2a0401582370d71 0x29f21b6c5ed0aae) (w 0x2cd4206837106ea 0x43c2e787c905f2 0x2e6c1b643758a6a 0x17041ba85650a6a)))) (q (q (q (w 0x43c29a85ed06ae 0xc242b08a5886af 0x16f419480c50d72 0x17b43e483570b76) (w 0x12e087804b0a6a 0x14d402581f71451 0x43e2b182f88097 0x314184c70f0d71)) (q (w 0xd5e2b085da8653 0x7dc19485bd0816 0x17b42ad862103ea 0xca6025897b0a6a) (w 0xc2400282371641 0x16aa184c5ed0ab6 0xca43ed836d9752 0x7c40fa83090b82))) (q (q (w 0x14d42f681f7040a 0x12e29a8a290096 0x7de3e286190fb5 0x110c22386130fb1) (w 0xca62b082828613 0x24c21bac5a905a6 0x196c44743e784fa 0x14b2206c94f10fe)) (q (w 0x158e3298441834e 0x124e16281290925 0x205a34cc2af0541 0x1e2a387c44b0bea) (w 0x1c3e161870f0bea 0x1d6e40b844b0f15 0x179c161870f1325 0x225627a88da8e1f)))))) (q (q (q (q (q (w 0x225417c841514b5 0x201c27a8a650a52 0x22765ba880a912b 0x110c44a880f0892) (w 0x227446f489591be 0x203c22482c3050a 0xa1446f8895034e 0x1d6c44e48958586)) (q (w 0xa143c588df112a 0x19523adc70f0586 0x9f455248958e1e 0x237613e82d2913b) (w 0x1e1c3e6844b0fb2 0x1d6c44a84f509e2 0x111c2258796912b 0x1e74224887c9203))) (q (q (w 0x2b8c43449599202 0x11543c949838fb2 0x11543c34a3190c2 0x260c5188ae30fa2) (w 0x1d6c44a88dd12b2 0x16dc0628240912b 0x50c0a3800e9307 0x5440cd8152947f)) (q (w 0xb8c0618aa700a6 0x2564518886894b7 0x9a453ec27d14df 0x10ec02981510182) (w 0x5cc0b881750442 0x296c221819b034e 0x115413e87d884d3 0x6c40af87d1059a)))) (q (q (q (w 0x22541348787029a 0x536142870f0eb6 0x57e3c8844910a1 0x9a621d898311fd) (w 0x21a221dc96511a5 0x74c1358b7504fa 0x5d40a181470876 0x134110443b82e2)) (q (w 0x3c435c896580a6 0x184427b826901f2 0x10ec3ec87cd04fa 0x3e622184550892) (w 0x2dd413e89590f25 0x51c4ec81d304d6 0x10ee3c381710286 0x2dd413e895910c1))) (q (q (w 0x5c44cc81d304d6 0x3e621d80f90fa2 0x3e221dc1d50449 0x1c3c142814d14f2) (w 0x99a07cc8950eb6 0x71c3e6414d83aa 0x1e1c53c87d10892 0x11243cc49598e1e)) (q (w 0x112443d499990f2 0x7543ad49d98f36 0x17342e784de94b7 0x260c120849d13f2) (w 0x296c135826701da 0x29bc30884fb0336 0x69c14280f915c6 0x1c3c3ad889512b2))))) (q (q (q (q (w 0x2b8c537827d0886 0x22543ad8959034e 0x12765ba8a7c81f3 0x534131821d0599) (w 0x1c3c24e8b1b02ee 0x5363ad8895034e 0x16aa0bbc2bd0599 0x144c1d6821d8412)) (q (w 0xa94314875111b2 0x170c0c684ab059a 0x13e027821e84c7 0x98c16682bd0fb5) (w 0x1f64308827d0fa2 0x1e1c22187d108aa 0x2f412042638f9e 0x227224ec26b04ce))) (q (q (w 0x80447c44df8ac2 0x25663ad82cd113b 0x87c4b081ef011d 0x13c456381d50446) (w 0x112c3e681b90886 0x1e1c4ac827d0fb2 0x225407c814d04c6 0x1914327870f0eb6)) (q (w 0x13fc13440f98c7e 0x1fcc397861101ee 0x1fdc22a84490ffe 0x3e40b3878912da) (w 0xa14221870f0eb6 0x67c16940f9858a 0x3e4131c17f029b 0x1c3e198803684d3)))) (q (q (q (w 0x1cbe0bf81b705a5 0x1f643adc4470f99 0x2c6c2fbc5eb0bee 0xc242b087d8912b) (w 0x225407587cd088e 0x5fc39787d10bee 0x9a40b388df01f2 0x13c11140f9850a)) (q (w 0xbcc23888da809f 0xc262b0892684d3 0x259a2fbc04b0fad 0x1cd4367472f8102) (w 0x29ba367c2850292 0x2d7239ac4430c26 0x2c74367489582ea 0x504474800f0a72))) (q (q (w 0x66c0d188950316 0x1cbc45e8285031a 0x2c740b146cf957a 0x7e45894895801e) (w 0x233a474c29f0542 0x184a467c80b09fe 0x38c48349598ac2 0xb9429b496781be)) (q (w 0x9e17180268a6f 0x2cb212ec5f304b9 0x13fc45b40f781ee 0x260e27e89ce916f) (w 0x28c23aac5010ea9 0xb8420f49019202 0x259e0728966883f 0x13024e7c4ff156d))))))) (q (q (q (q (q (q (w 0x179425844c18ba2 0x27e627d8a268963 0xa9a4a1c4ff1285 0x17ac30842a78c32) (w 0x676071819c8c23 0x237a513c4fb1695 0xb8c3964a3196e2 0x1ce630b87388e5b)) (q (w 0x1cc21a2c5e30689 0x14042fd432d865a 0x1cc630e8bae8bf7 0x2b42506c8fd1419) (w 0x18643d64a5b85b6 0x15de27e85768f5b 0x228a1f4c53f07d1 0x270c52e48a389fa))) (q (q (w 0x19b631f866c9387 0x109252ec19316a1 0x13ac39044258bc6 0xd4627683508e43) (w 0x29c2500c61b1401 0x179c5404a718c32 0x231632c88c494f3 0x2c5253ec5011631)) (q (w 0x187c2494aa589f2 0x2ade2f08b0a8927 0x15f42bf805706b5 0x27d627c89f4958f) (w 0xd12568c5f31649 0x1684398434589ca 0x1bde00486f689cb 0x2802390c59f0e41)))) (q (q (q (w 0x1964538473189d6 0x29c60468a7c9403 0x2bea53ec2831261 0x69c2d24ae58586) (w 0x3e4327863f031a 0x65434345a58586 0x3e4327863f0a2a 0x1fa403d876b0b4a)) (q (w 0xb0c14288df058a 0x2b965728654960f 0xb0c583880f09ea 0x2c1e14288df0dfe) (w 0x17b4142891b11bd 0x2d3248dc2c3102a 0x27e4168880d057e 0x145434381910f4e))) (q (q (w 0x2c1c48d880f0a1a 0x193c31f86ff0b4a 0xb0c14288df01f2 0x246e4d982d08d0f) (w 0x5fc1bac20906e9 0x2792583c2d305a2 0xf6450349e589ea 0x1a417f83949617)) (q (w 0x25ea589c64f0c9a 0xbf418883230aba 0x205458583130066 0x4a44098a230912) (w 0x191431f8a5d095a 0x20443ef80f90c9e 0x67c3c5818d0de6 0x66c3d381a7101e))))) (q (q (q (q (w 0x10741c185a50e06 0x2c1c0d1876b1626 0x1b4c161828511be 0x2c2e05380050d0e) (w 0xa1446f84fb15c9 0x2b961428b0b1692 0xb0c16280bf0fd1 0x237c0a38b451617)) (q (w 0x1fa41428ae51462 0x3f258ac2c3058a 0x67c58a818b1616 0x2b945188b07083a) (w 0x13ec16182c50fd2 0x1222518c28511be 0x12b40948a23067e 0x191431f8a31101a))) (q (q (w 0x20443ef80f90c9e 0x69c407818d0de6 0x1dac589819b0f4e 0xa1446f8b070346) (w 0x28c634386d30586 0x17b429a8a390621 0x204c40a897b92f6 0xe0c0cd87a714ba)) (q (w 0xc8c2ae8313083a 0x1dac01985a50e06 0x3e451882fd0346 0x67c3c581a7101e) (w 0xb0c14288df160e 0x28c417382fd0dca 0x3e4327864d0c96 0x1ba436987df100a)))) (q (q (q (w 0x264c019c2c30d0e 0x202c27f86550586 0xa1446f82c30066 0xb9e28086548067) (w 0x2a0a191c0031521 0xa1446f85a58a02 0xce16180331012 0x2052343c2830599)) (q (w 0x16aa019c2c30066 0xb0c16287e91362 0xea2372c033075a 0x28c61d6899396ca) (w 0x2be440781a70d8d 0x237c01983ad0dca 0xce16182c5050a 0xc0a161c3ad0d8d))) (q (q (w 0xc0e32786450c7e 0x1b963f885011555 0xcc3b487f70766 0xb1416181a3034e) (w 0x21741d987829473 0x1d8c1d987ae94bb 0x2a4415483029523 0x26c2572c0f914ba)) (q (w 0x251401949b1811a 0xcc2f8887a95f3 0x2b9457c817b0caa 0x161451c85991362) (w 0x68c0d3819b0b56 0xb0e161818d075a 0xcc51cc1d512b9 0xeb42d5828502ce)))))) (q (q (q (w 0xdc41ad42c38586 0x1ff4189873c95cb 0xcec1a183d7142e 0x2d6c2448a231626) (w 0x4a425686d30de6 0x1fd43b487a50dfe 0x6340d1819b0a2a 0x62c0c087f709f6)) (q (w 0x193c322863f117a 0x1fcc3fc87dd01f2 0xc4e01988b7058a 0x2dbc3fe89c10cd9) (w 0xaec400897316c2 0x97c15282bd0ffe 0xb4c168826f04fa 0x13d427d81790fee))) (w 0xcc07280f90ca6 0x2be41898aab058a 0x72c0330586 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(14,95663820357678),(15,13355909257),(19,116009685147786),(22,119309226336310),(23,36889890439082396214408305104420814911),(25,12214329403),(33,74357941011906633402073300),(37,16309379230),(39,11745411211),(60,96218408689799),(78,9298276039463636992210),(90,8154433759264942268552),(91,14832328853),(95,11745214599),(104,534854176828931903333271257224),(108,135803042128014),(114,62265546468401255377526843),(116,1107986675685073031),(123,824246153117778006),(124,5973205051),(135,128107333386434),(140,240188176162233725026115518486),(141,15772115098),(154,102816283877533),(166,12349333657),(167,1013426478418354370),(171,2028466291749516073565333873770506),(175,7896134288640320413774),(177,927821796849270862),(179,102266259619903),(187,2072760),(191,12416393279),(193,133606502391997),(206,999886538719502471),(222,1324083581899038726),(227,16510574807),(228,16309248159),(232,1468216364308684806),(239,16309248215),(244,133606502392010),(245,1342130966160039946),(249,103366643630219),(251,138550948642939),(255,1058448728715903115),(270,1704125),(279,1378131176279400466),(280,1378133375302656018),(291,7627107077052457967527538069274708),(292,4237315833064344102634289852899956437501411394),(299,819750799357239312),(302,127558517186767),(305,10671562815),(308,8302034742800513499289),(319,9187496484833185874073),(330,21270122678717397669908923180881625114),(339,11585118260682304167978),(353,5436334139),(356,1801474489457229870),(371,16510476447),(373,16980541628),(384,2900067),(385,309517654397539365418002808861),(388,128105319743607),(390,65894353330339971014918343),(392,963883583378350214),(395,139104597401788),(401,981886983818403975),(404,128105521266840),(405,2040016),(406,9335052420275641114825),(407,130870721258093759498108954),(409,986391685037899935),(410,8006823787224095662220),(415,2028466291749516073564784185065478),(418,12618009843415447429145),(420,12175328513094859710474),(421,1139531116141191322),(424,6937411064062484277705970576605191),(426,579423041812259353445935464586),(427,138554908680404),(429,981897982156300426),(430,1053955576194228362),(431,21270122626719080242988137157841469472),(434,1704041),(438,16980476062),(439,128452353245149422426865676),(442,103916063948952),(443,21270102396309607517792518952217673760),(451,16510574751),(453,16309379274),(455,8265136760399987286172),(460,129757339050187),(478,932356186829086879),(484,1013426478418247825),(486,1843401),(488,954878033659445393),(494,1522263958689046546),(495,1522266157712302098),(498,8191345281055881117843),(499,16711639223),(500,36272091504896278249619508),(501,8080642281020750913695),(504,981902380739747986),(505,1089988771796639890),(514,126034796753829742013726740),(515,6899902026121131114550),(517,1108019114164265138),(518,138555109933185),(525,9335169527061367455961),(527,121510599155912),(530,316949224343168704206558650393),(541,100617059385486),(544,1013431976446263455),(550,1139544311555875029),(551,8302030249098034610370),(555,1013429227600052418),(561,1286177),(562,977399330331181209),(566,1121515617918664857),(567,1121520016837673154),(568,1013429226861772953),(570,16711418009),(571,8670987648019868237962),(573,74961702850856956909060248),(574,106691762288069591509319694),(583,16980074656),(585,21270041529267106657726320818088435741),(588,93698576846899878155403302),(590,9076888057641853968550),(600,1121529913046393045),(601,16980467920),(602,116562259992770),(603,21270183535851542438757256940415844384),(608,1139544312226996437),(610,9335110969269954388122),(613,1013431425616593053),(614,1139534415615557826),(616,1139532215182966941),(620,1135030266232520860),(621,1108019114164330709),(623,16711876791),(626,13355929156955920621615),(628,14630510679),(643,74357904023837396048199827),(665,851282044666724406),(667,16242262243),(668,124804368777350),(675,8302034753246746378385),(681,1094478076094660755),(687,197919140020264),(689,1112512817515856031),(691,2072784),(699,8634058129426297249996),(700,135255098466470),(708,200118431989836),(709,200119438647372),(713,1139539913509396685),(722,16309149855),(740,1675405039931916340),(741,1675407238955171892),(745,1108019114164297941),(746,1117027414004564156),(747,1134992874514653275),(748,1135044011537178840),(763,1925278),(765,932353985255563403),(773,1704141),(776,136905573990583),(785,1941664),(808,128150859795137595272052798),(814,14351864145614343323654),(815,74659249998991766704029835),(816,14499438098204019736582),(817,14647012050793696149510),(818,1747451634491129890),(819,14942159955973048975366),(820,15089733908562725388294),(821,1842027226665910306),(823,3481903),(824,21270122678717397780733520955170078752),(825,3547451),(826,124826313791197365041610814),(829,3318039),(830,3449113),(831,3547417),(833,3514653),(834,3547421),(835,136352059801752),(836,1805998429646946338),(837,129207784661197),(838,130568711434366853621465150),(839,16309272759),(840,3186983),(841,118209178230830),(842,11031450212346624032774),(843,3350827),(844,12550750362),(845,3547439),(846,3186995),(847,14905523218638552064018),(848,3350835),(849,21270102396305980408148146756421730326),(851,3547447),(852,3383611),(853,2744635),(855,20272958268203758727243901650770149402),(857,930969599633477189229053665305),(859,3187043),(860,86871217619078),(861,3187015),(862,139103993299101),(863,14647165200672710262850),(864,3285347),(865,3318091),(866,14942313105852063088706),(867,1704096),(868,264948488215860274008162443278),(869,999917878961684615),(870,133050705985670),(871,56523739143564525915127871),(872,1116972981198831736),(873,3383631),(874,20272958233536904782700072839973912590),(875,3481935),(876,3514703),(879,3187027),(881,1053922586415644778),(882,824254399991365678),(883,788217355763310608),(884,3383639),(885,21270041497080665636292930020198055958),(886,3449175),(887,3514711),(889,3383643),(890,3416411),(891,8929066404873044705419),(893,3514715),(894,94905289007684416478355482),(899,8191286701821508403339),(900,1090000867430719627),(902,309520677191744295699076333600),(903,114908629901446),(907,12617769117),(908,73450951463258936370118850),(909,3383659),(910,3416427),(912,302089711967283698051882541098),(915,999912930018443339),(918,8043735295270199910538),(919,102816082550923),(920,316948317316753594907674402878),(922,74357498204473872100819033),(924,94905288935628472513347613),(927,837771247530205330),(930,14832763085),(931,539798683541831705747122258066),(933,3416445),(934,12550815898),(935,1108019113090236533),(937,21270122686147456569133365357963624504),(938,114363102126215),(939,125733008155908336922640446),(940,126941933975522966097346622),(941,963857189796847705),(942,129359785614752224446758974),(943,15772434634),(952,8597119575042276073612),(982,316950432973840415854866948125),(1015,136905708290246),(1096,121510599205058),(1097,3449209),(1098,6457076578412705923150),(1099,871548477747684348347026112544),(1100,21270102396305980740333668465476108313),(1101,21270102396309607517792516752657547296),(1102,12685074607),(1103,106692426496977927421018174),(1104,21270122678717397780733518756146823200),(1105,1108003719725891726),(1106,1058448728514674830),(1107,1094478076094898346),(1108,999912926259798087),(1109,15839617219),(1110,128657491705979),(1111,8302034753247082201248),(1112,136351656632407),(1113,136353804632183),(1114,8965991420966902775942),(1116,1900749),(1117,15772016779),(1118,123705729663118),(1119,9335110974767915237570),(1120,2040044),(1121,9335174032860487762098),(1122,2535603292888472296341775027773457),(1123,1013431976446255264),(1124,1818839),(1125,8191322730618527359118),(1126,16711647415),(1127,55012028466726227921256502),(1128,8191286710067912761498),(1129,963850593868234838),(1130,6715330993791345016878),(1131,55011991514685236757053486),(1132,3514721),(1133,1013431976446206112),(1134,16711606432),(1135,102266796490815),(1136,12349333649),(1137,1135026965348048954),(1138,104878816136379232241926170),(1139,3416379),(1140,58639839069350577686372486),(1141,136905506881749),(1142,125733008043305150890770464),(1143,1008886590141939808),(1144,837749804301860922),(1145,9335065929974340403360),(1146,118211460325578),(1147,2072736),(1148,12282355882),(1149,119861130412127),(1150,122060556427459),(1151,968375087236792470),(1152,1008923974476701785),(1153,1135043459901522039),(1154,117659959279735),(1155,819735405792378934),(1156,1135007169977966679),(1157,1107986125593895062),(1158,1139532216458084546),(1159,9150593984536427307062),(1160,2892119),(1161,1117015867252465760),(1162,128108138315905),(1163,113811198918815),(1164,14315123807345938333762),(1165,11745362062),(1166,100067236364351),(1167,1117010367815278650),(1168,136350046019671),(1169,136353804435575),(1170,1013429225385042039),(1171,136351656951927),(1172,8191142586633432547467),(1173,8191075032088930623635),(1174,8191196629828960985235),(1175,1139547611231617208),(1176,1532088),(1177,139100771729562),(1178,716150965162065966),(1179,8191142586083341156491),(1180,8191196638075298168971),(1181,1108007568553828502),(1182,932341340804694166),(1183,133606502391978),(1184,16510623951),(1185,986406526632845459),(1186,12282355854),(1187,932333094467453063),(1188,2892111),(1189,138549069357177),(1190,1135030815182258254),(1191,136354475286653),(1192,136354475524225),(1193,123156040745056),(1194,127556637876399),(1195,128656686170223),(1196,136905708208312),(1197,16510378150),(1198,15906234534),(1199,13960077478),(1200,123708951093414),(1201,118761685901459),(1202,11745321099),(1203,716156463526002742),(1204,113812004266123),(1205,1777865),(1206,15100919854),(1207,8191286701821508370577),(1208,1053965469784858720),(1209,1135030266030686301),(1210,15772238013),(1211,16577724512),(1212,1835103),(1213,8966176093292985958600),(1214,1900653),(1215,8191322730068637335705),(1216,124524082331790107717861432),(1217,118211393175694),(1218,1933393),(1219,2023510),(1220,16576872534),(1221,3122240455364105195389349438561857214248787978),(1222,247607957051741242705001398278),(1223,113647623803040771750133816),(1224,13872496542762679066649),(1225,999913480378441870),(1226,114856992344515369245704252),(1227,11745288327),(1228,8634085116382599127127),(1229,9150422825756194070571),(1230,16980345020),(1231,873801694353678506),(1232,129207784136843),(1233,8670969634171181908110),(1234,1062972671187845264),(1235,106692426492474327390945336),(1236,139103993348266),(1237,9335110970919423123616),(1238,139100838338653),(1239,3481963),(1240,130306020860063),(1241,12685009038),(1242,74961296747737513472761911),(1243,1058470170803527855),(1244,139102986403949),(1245,130870721258093759498174506),(1246,15839396041),(1247,16980344989),(1248,1108019110942253139),(1249,8191340771957957787802),(1250,40710203821436259967096535114588864568),(1251,1013431972620615830),(1252,123709823844559),(1253,139104597278907),(1254,16510574799),(1255,1013428124329910414),(1256,103366643761299),(1257,16309248207),(1258,1013431426891710658),(1259,930969599633477189228986564633),(1260,1089994265327247447),(1261,2028404386284037923460473700827142),(1262,123709286916290),(1263,8191075032088930558091),(1264,1094477526070509718),(1265,623989790068521253647527706780),(1266,1013397887760097422),(1267,1094477526070542490),(1268,76170628670473784838586524),(1269,16979853469),(1270,117661570195551),(1271,8043744272225300602907),(1272,2072609),(1273,139100771664026),(1274,1058466322915647686),(1275,135255098466502),(1276,986376289995956366),(1277,1094498968359362743),(1278,21270122678717397780733520955706949664),(1279,21270122678717397670044048764036431898),(1280,309517654397566396361548759069),(1281,309520677191744295698673778750),(1282,693282995252667918627511648273),(1283,2028466290842674116885172300431366),(1284,135253957615782),(1285,16980541660),(1286,70730351792736862400528588),(1287,986391685037965471),(1288,139103993200841),(1289,2596440612436383308479007469862934),(1290,103366442328217),(1291,2028466291749516060052333485178886),(1292,136905574121656),(1293,127557913182402),(1294,7674746342559779528844),(1295,135255097991303),(1296,12765709902292852490266),(1297,2596450515956845183492593700569114),(1298,8191070525190499868814),(1299,986376289995923603),(1300,15772434602),(1301,2596420805395754710868862205214752),(1302,871548477747684348347361263641),(1303,139100570255517),(1304,999912927938068561),(1305,174245343525700791347576193596172657754141),(1306,1818743),(1307,102816686514329),(1308,15906300079),(1309,55918722804413952234209420),(1310,930969599633477182631983898649),(1311,986394981693612166),(1312,1107986675684237351),(1313,21270122678717397669908923731241484314),(1314,21270122678717397669908921531949793302),(1315,21270122686145037905733796470563684377),(1316,16711950559),(1317,76171477328801311168807090),(1318,1310777),(1319,1121520017039089872),(1320,240187873635572358946872336410),(1321,1540129),(1322,307044494512725194975226642484),(1323,139103993299131),(1324,74357498213481072832348354),(1325,30226318708694410943070226),(1326,9298086833846011830353),(1327,930969599633477182631983783961),(1328,2596440612436530886939045735743510),(1329,76171477328801312108347602),(1330,123709555318943),(1331,15839371409),(1332,2170458015767001613512579800506382),(1333,247615211787444229074806390802),(1334,102266258841655),(1335,1117015867252736089),(1336,70730204160225930347012234),(1337,1013431976244936864),(1338,1933417),(1339,8191160601031942029459),(1340,1121523865732169902),(1341,16712106200),(1342,136351992692888),(1343,134156727763122),(1344,1108013066850058414),(1345,1990878),(1346,133606502162635),(1347,1013431975707648145),(1348,135255098253447),(1349,1108019665059864627),(1350,873796745745850506),(1351,139102986543292),(1352,7600761199081552486428),(1353,139104060407995),(1354,2040030),(1355,104575551798932480008347677),(1356,136905506955477),(1357,1013431976714690720),(1358,16980476124),(1359,16980345037),(1360,124524082349806706055938108),(1361,1925328),(1362,8080606260471344087182),(1363,873794546387083410),(1364,16617195862012337906097615151594356742),(1365,1818807),(1366,32947139744648418761965634),(1367,106665245892783),(1368,8191075032088662122631),(1369,1053955574717079606),(1370,1121524414548639938),(1371,40878345185219534017054552869594128406),(1372,927841586245976111),(1373,1121515618656944322),(1374,1532064),(1375,3936217655110472940055403155513522409217073162),(1376,136904366022857),(1377,15772434619),(1378,15168364745),(1379,8707921672962785788108),(1380,16309379259),(1381,6715331000391569465398),(1382,1058448728716075162),(1383,9076770979996205572249),(1384,124259244040358),(1385,74357498213482722636710082),(1386,2535600817613336264246904549015577),(1387,133606435012778),(1388,1121531562716496025),(1389,940873120095352194018654511133),(1390,8929070911221921112234),(1391,1089974476467519658),(1392,8191340772507713495199),(1393,14429905055),(1394,981899631557959818),(1395,129758144512205),(1396,1094478076094898330),(1397,9076640358011872919699),(1398,21270122626719080242988137157304254490),(1399,15839338695),(1400,1933513),(1401,1900625),(1402,1139540463198052540),(1403,1067481768373346442),(1404,96216797405243),(1405,16577380406),(1406,94905289007702009469853725),(1407,2596450515956808276490345509003290),(1408,15772287181),(1409,1139547061408858300),(1410,711654509541335057),(1412,609133602681357529796647903370),(1414,8265082710607321956496),(1415,67404772608979124291420298),(1416,2015327),(1417,100948516031621766676881415),(1419,74357904041848494076903570),(1421,1107986675685253270),(1422,113812541137055),(1423,1900715),(1424,9076816006644751515782),(1425,968376734960574611),(1427,76473561110659443088392348),(1428,129204025663563),(1429,130870278536229392593797158),(1431,963870386017198219),(1432,136905708290214),(1433,16616688715103144019930474951534026758),(1434,129207784546474),(1435,927828394320977935),(1436,9298276041113441419442),(1437,871548477895258300936769241117),(1438,981902378725728346),(1439,9187577560622870315190),(1440,21270122678717397669908923731241484330),(1441,15101034649),(1443,8191142586633432539271),(1447,14899691578),(1449,103366643802270),(1450,264948488215860274008162517009),(1451,74357276798504594272731270),(1452,1108019114768122022),(1454,102816082509966),(1455,1013397337601654926),(1456,6420169582762187407393),(1457,240187873930756292923244126234),(1459,9150287705671201398812),(1460,9150566928848098377817),(1461,8929070911221920907410),(1462,127558450053314),(1465,318541518000517326504456077089272659968014),(1466,1761439),(1467,124825649582289029129912334),(1468,16980467944),(1469,3342435),(1470,826977195650700046106884694086),(1471,826977195650700046106884694030),(1472,16309272791),(1473,8191322730618527391891),(1474,70730351788228314701971594),(1475,9335115465721481019580),(1476,16309215391),(1477,1008906383766847551),(1478,1135026963334570077),(1479,299616551934913580619765579808),(1480,94018848399483),(1481,963870387493060671),(1482,1139547611231781052),(1483,940873120095352198417707925581),(1484,16712098014),(1485,15772434607),(1486,35560053824913100907286041381799657504),(1487,8265100726655300206736),(1488,16980074680),(1489,2072777),(1490,8265136760400524222620),(1491,1139540462124204226),(1493,856691383371008017142481805338),(1494,128107467227255),(1496,981871588574765149)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2095307,get4 s2095307 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2095307 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb1407289450fe1 0x280443540e58066 0x1ffa12fc7b110c2 0x1574137827d0c06) (w 0x81410085a9059a 0x3e4162864b0c7e 0x280440043138066 0x1ffa336c5850b32)) (q (w 0x324599861114be 0x5640ad85c3018e 0xaf440084b9118a 0xdf423c820d054a) (w 0x2bc42ae83d505ee 0x191433685a90b56 0x1fe43ee80330c96 0x1c2c34287890fda))) (q (q (w 0x1b4c58987031126 0x18fc07c85150dfe 0x1fcc3f887f70c9e 0x47c16182c50ed2) (w 0xc4c0d1819f0f4a 0x63428a87031126 0x193c161863f01f2 0x180a063c2c50fee)) (q (w 0x1c0c449820d94ea 0x2d843ff85150627 0x9bc0bf827d0412 0x192c31f82d305a2) (w 0xb0c01980f90c9e 0x2dd4063437d858a 0x31e16287f706fa 0x66c1bec2bb05a1)))) (q (q (q (w 0x11e44b680c688f3 0x31e16280e515f2 0x1ffc28a866d0625 0x9bc0bf827d16c2) (w 0x3e4327864b0c7e 0xb143d282c30066 0x19b6555803281cb 0xb14019868f0ff9)) (q (w 0xcc4a280c70a02 0x1cf644e8032818f 0x1cf4168817b1555 0x25b239ec0c70066) (w 0x230245bc73d058a 0x5ec336496d8412 0x22dc3fb80e505a6 0x31c162873d08f2))) (q (q (w 0xb4404c85aa818f 0x13c1008205011e 0x59c4a281d5043e 0x3960198285018e) (w 0x16ac29b839d0ab5 0x9b40f88205046e 0x21435c81d5043e 0x31c0b3894501ca)) (q (w 0x1f42042c033050a 0x236428f80e58a2a 0x157430187410caa 0xb442d485ab031a) (w 0x74c10f8201040a 0x193c325863f010a 0x9bc3ec82c301f2 0xcc06381670bea))))) (q (q (q (q (w 0x23640724085850a 0x180c047874112c2 0x16ac0c6855d0132 0x80410282d10b52) (w 0x84130821f009e 0x18fc1378945010a 0xcc07c864f0c96 0x1f6414281670586)) (q (w 0x17c41204085818e 0x14010826b04ca 0x19542f887d68133 0x26435c800d161e) (w 0x59c0428223009e 0x7541428033018e 0xa1406381670066 0x2662928958810b))) (q (q (w 0xa140b381d50939 0x21413e80c70bd6 0xcac04240e58066 0x17ac13e80988483) (w 0x173431387da8133 0x16a430785850b86 0x1d2c2b086450c7e 0x2643e885150e02)) (q (w 0x634152824101ca 0x9f42f582d3059a 0x18fc16180c7010a 0xce01980f90c9e) (w 0x14aa042c4f5138d 0x66c5174099883e 0x3962568aec818f 0x156a07cc5f51635)))) (q (q (q (w 0x13fc49d424196ae 0x3de00388d301ee 0x392130c3410ae9 0x39632786450c7e) (w 0x2742132c1ed11f1 0xb0e01987c503da 0x2c162c1f9133d 0xcc3e282c30d72)) (q (w 0xe7622a8b8e8587 0xa82161c2cb0585 0x1c00281ed154e 0xcc3e282cb0586) (w 0xdb62cc836c8587 0x2af224ec0bb0295 0x24c401987c50586 0x87a161c0330f8a))) (q (q (w 0xaec166452583e2 0x189e0ea895e8bd7 0x2262336c3370071 0x193c325863f0766) (w 0x22e04580be8d73 0x2fe1e283c10375 0x6ee111854b0751 0x1cf610f82010599)) (q (w 0x247244cc51f1555 0x22de161816707ce 0x23fa4acc0bb053d 0x17445d2496181d6) (w 0x2af40b349c78b56 0x8d459c4a2f8586 0x247444c85aa94bf 0xa7411a87d69133)))))) (q (q (q (q (q (w 0x24740b38899040a 0x22661618a2f0596 0xa7c1eb811f1445 0x1f5c11a85f10b7e) (w 0x191431f8b8f0b86 0x634161891d02ce 0x26743ed4a23945e 0x1f3c51184a50956)) (q (w 0x22dc3ec87d108aa 0x5fc16588990f0e 0x59c4988a2f04de 0x24c40b348998586) (w 0x1d3c5ce4a238586 0x16ac27b8495075a 0x8d4327863f0d1e 0xa7c14e82050be2))) (q (q (w 0x1a3e3ec826f046a 0x1f5a3a7c5991605 0x59c44c818d0d1e 0xb0c48e8a2f0596) (w 0xa720b3ca23116e 0x13bc55542cb840a 0x1f44161891d1132 0x12bc438416782ce)) (q (w 0x1540a5468f8f72 0x267a44cc9d10542 0x1640ad48b783f6 0x17c42df4059808a) (w 0x29d60d682d09447 0x28b2161c2c31239 0x52a516c64f0c7e 0x1344d94aed82c2)))) (q (q (q (w 0x23fa57cc29d0546 0x270431448ff81e2 0x1d24583c4871383 0x185c3ae86750df6) (w 0x185c33a8aa09617 0x17bc27e86549543 0x2c6602587d4962b 0x2c9630a8b1b8fae)) (q (w 0x9dc22580d70d45 0xd0409486d48d47 0xc42324c6490c8e 0x29e236ac4f709f2) (w 0x2340dd4a798ac2 0x2a263298a88965b 0x2cce27b84fd10a5 0x1ac1a0847d0a1d))) (q (q (w 0x7401987ea88fb 0x79c2d086ae8a1f 0x11f2357c0330c3a 0x208c3b6881f095a) (w 0x25e441487a9104a 0x2d1630e829288fb 0x2d2601982c71005 0x23025a5c2b30539)) (q (w 0x1ac42c4b4d8b32 0x2d5e32d867096a3 0x1e6c32d845513f9 0x1d825adc97910f6) (w 0x22825b0c1930322 0x4a43d04b658cb6 0x2dc62cf8b7c96df 0x2df64098b7f1011))))) (q (q (q (q (w 0x11f2595cb2b0d19 0x1684282881f0766 0x1ea43b681931052 0x2e3e0d182d088fb) (w 0x612521c0331485 0x1a8439b40218042 0x90c11785c90d43 0x17262f18866845f)) (q (w 0x25e1988097006d 0x1cde2d185a110ad 0x298a5cec4f502cd 0x2ea617282e305e2) (w 0x2ebe0198abd103d 0x882511c2351445 0x17b44a04bb380f6 0x187c4728488976b))) (q (q (w 0x2ede10580a091cb 0x2ee627a81a7030d 0x267a5ddc35310a1 0x7e457c4bbd8412) (w 0x2efe29a85c895f3 0x6f25e0c07b030d 0x12e43d841bd8d22 0x2f0e09989de8d23)) (q (w 0x23025e2c5611431 0xf4c2d54bc7840a 0xcbe197868c9793 0x2f2e27983c30a59) (w 0xfc25e6c44311d5 0x27025e7c5c10816 0x12ac33a8a030e92 0x12e41d986709383)))) (q (q (q (w 0x15b42444bd18f62 0x1bd4583456d8c56 0x6c41be4b078e96 0x2f560d482d097a7) (w 0xdf25ebc1a906f9 0x100c1f44bd9835a 0x564314836b063a 0x12e4288862b0a26)) (q (w 0xfa62708a8286d7 0x1e4a0ddc1bb0b59 0x21925edc7b117ae 0x824428893f0b3e) (w 0xb4448d808d0402 0x5ec5414bdd833e 0xb3419485a897bf 0x2f7c1108201040a))) (q (q (w 0xdd4168432997ba 0x1f345ee83298652 0x25cc585437590ce 0x138427a885f13de) (w 0x195c2f68655070e 0xb4443488b3054a 0xcc0cf8bd708ea 0x20843e683750c42)) (q (w 0x179453789fc97bf 0x23b25f0c9790bba 0x27bc4288b070766 0x19541c3850110be) (w 0xaa425c86590c32 0x12e45f088ed8f62 0x21843ba87b10cb2 0x69c0d1819b12f2))))))) (q (q (q (q (q (q (w 0x2182583c6190066 0x138427a877511da 0x26cc2f6865500f6 0x2f7c58382d106fa) (w 0xdd641087cd06ea 0xecc42889b10b55 0x196425c8671075a 0x25e443087750f62)) (q (w 0xcc0d381a30336 0x219a4d8c8210c32 0x13d4430437586ea 0x1dd42f681930caa) (w 0x2f5c48d87b100f6 0x1ec3ba4b07831a 0x118c3d8818f1366 0xb443e68b070f26))) (q (q (w 0xdd64338375031a 0x11c2583c3c90a59 0x31411d43b98772 0x2f8e1d6832a97bf) (w 0x290a5f2c4790f99 0x27bc47d88b3129e 0x2f7423a8085127a 0x8ec05e80c1144e)) (q (w 0xdd41148619033e 0x20843d882a90f9a 0xca619487cc97bb 0x1d240ac80c906d5) (w 0x1ac4354868311b2 0x217c4f7873902b3 0x2f844d885e1070e 0x25e443086590972)))) (q (q (q (w 0x202c0198835034e 0x1f341ba82290c32 0x1e4c41087b10552 0x26c65f28bdd0652) (w 0x19c4324893f10c9 0x196425c83b310be 0x218442884fb0eea 0x614032807b12f2)) (q (w 0x3041108085127a 0x8ec1008209017a 0x2f7419489b105a2 0xdd441086190066) (w 0x8f45f287b10f9a 0x64c5ed423d86ea 0x218403d8775032a 0x2f406080850302))) (q (q (w 0x1f3411e818d0476 0x2bc4268423d86ea 0x263a194c5990c6e 0xcc42d643758b86) (w 0x2bc44864337866e 0x263e0ee85fe8c93 0x14a24d8c4ad152d 0xf225edc8af08d2)) (q (w 0x2f76294852b08d6 0x21425f0c5cd0c69 0x2e1c2d54be58682 0x20dc2cc8be795e2) (w 0x8f611e886b057a 0x19c228dc51b11ed 0x2fa6019861f095a 0x24fc59f85851329))))) (q (q (q (q (w 0x2fae29a8a78932b 0x16ac4b5837f05f1 0x265629a899497db 0x16aa2d7c7710b5d) (w 0x7341294771976e 0x2ede332827584ea 0x1dd25f7c2a505a1 0x2fb42954227844e)) (q (w 0x7344ed4bf194e6 0x231a5f9c1e5039e 0x169442848c789e6 0xa40c045a58b46) (w 0x27bc18880250336 0xe1c2bc855b0a02 0x2fd608f85351506 0x217c096812b1319))) (q (q (w 0x7243f08863106a 0xb440cd87b0931b 0x2fde14982a50552 0x86c0e781cd131a) (w 0xa9c2d286190066 0x1ec45378a32931b 0x25e40c6819b033e 0x1432519c8610cb2)) (q (w 0xe245038bf988a2 0x18a411485c51382 0x239c3ae88d9051e 0x196430c87570e96) (w 0x2eda1c4c4ab0066 0x4ac32e83890512 0x13ec428885f00de 0xfc0c386530a02)))) (q (q (q (w 0x1f844318835023e 0x239c153868d0d4e 0x25e430c85a50eae 0x19401988610cb2) (w 0xe245f782928713 0x1a6c3ab88e7131a 0x25e430c85a50d1a 0xe2601988610cb2)) (q (w 0xce436f83dd0909 0x17142e385810cca 0x4ac31586290b0a 0x2a0c27d885f0956) (w 0x218c146828b04ea 0x1d2c3ae86fb0fc2 0x169434686a70eae 0x218432c89790c32))) (q (q (w 0x79c43281e30066 0x2884594862a84eb 0x1d2c3ae86fb0956 0x276a145c6590eae) (w 0x234c0088077044e 0x6140c4804d0286 0x13ec3f08863106a 0x964069828b10be)) (q (w 0x2fcc10c82d304de 0x1f8443188351486 0x169434686a70d36 0x218432c89790c32) (w 0x21940f281e30066 0x1f344058bef03ce 0x8f43f9882110d6 0x9dc0718792844f)))))) (q (q (q (q (q (w 0x2ec0a3825911a6 0x13ec0c4818701a6 0x1864019828a851b 0xa1c24c82ce8517) (w 0x217c1458499854a 0x89c0328213051a 0x78c0f3886504ea 0x1a343538a330712)) (q (w 0x1fcc40580330b4a 0x1f344108619047a 0x21ac430865912f2 0x9d643388b310d2) (w 0xa360cd838713dd 0xa340e4837d13dd 0x239c5fb428d8bca 0xe2601986190eae))) (q (q (w 0xdac52182430c51 0x66c3d882a90972 0x23643418835031a 0x18643ab874b0eba) (w 0x217a1b5c0330cb2 0x16942f2828b070e 0xdac11382130932 0xe240f181e710ca)) (q (w 0xcc34686a7051a 0x25e441086191016 0x17e443588610cb2 0x1fcc3e685a504ea) (w 0xa344104213847a 0x562113c2750f9a 0x23b20acc4b90cb2 0xaa40ac82910452)))) (q (q (q (w 0x67c3ba87b10f26 0x20d40c681a30336 0x23020acc6190066 0x1ec2145c62b0b0a) (w 0x1d2414584b906fa 0x186401982930d52 0x1bcc510428b8cb2 0x13ec3a4833910be)) (q (w 0x2efc54a89950b06 0xa2c0f181e710ca 0x202c32c86190fe6 0x84c113815917de) (w 0x21ac11e88210bca 0x17e443089790f9a 0x79c5a0415984ea 0x219a109c0330b42))) (q (q (w 0x13d4541415982b2 0x9d64c38654844f 0x562145ca4d04b1 0x236a0acc7cd044e) (w 0x11bc296422788de 0x14b4267846e851b 0x564433436b8a56 0x14d4542857c82b3)) (q (w 0x168c43288510b1a 0x56411e87f30b42 0x16f41ba85568713 0x26e21bac5ed0a6a) (w 0x11442f8573098e 0x9bc0bb4499825a 0x13ec4f744cf84b2 0x1f340c0818b0336))))) (q (q (q (q (w 0x133c032811f01a6 0x79c5a284cf8436 0xe2443345a58066 0x171e13782cc8b8b) (w 0x133e01984cf0525 0x78c469c595127d 0x169443284cf11db 0x1a9c3ab88e70d36)) (q (w 0x133e32d80330d1a 0x16964f781c90f99 0x18dc2688a091379 0x1c4418084e50b0a) (w 0x169415f84990cce 0x2fcc1ba829310ca 0x20d4114822d049e 0xcc41b87e110c6))) (q (q (w 0x16960e781cb0bda 0x84c14788ed10c9 0x1c7447384cf0b4a 0xcc3ac88930eae) (w 0x20842e288670cb6 0x56411e87f31016 0x218443488b312f2 0x2c841828850851f)) (q (w 0x463f9801100de 0x276c0368bbb0ebd 0x218c41a821b0022 0x202c41080330fc2) (w 0x102c17c823d0fe6 0x14d40ac85930452 0xd4c3af4011906e 0x261c1c387cc899f)))) (q (q (q (w 0x20842c9c61f10be 0xa3e0ac8b4d051e 0x9bc3e689b5059d 0x17162c68b028b4b) (w 0x1fcc2d0838910ca 0xa3c1528159047a 0x217c020848a8713 0x17fc0ee801113b6)) (q (w 0x16f42e085c307ae 0x1f8443188350a6a 0x1d64449875d0df6 0x96400a82150452) (w 0x1fcc10d880b0d4e 0xcc346869b047a 0x170c4c740119042 0x1614020863313b6))) (q (q (w 0x372020c4e50aea 0x1c442e1867b1322 0x10429883010b7a 0x96400a801110ca) (w 0xa1c10d82150b8e 0x20d4114822d0512 0x1c7415287e110c6 0x1d6444986a70eae)) (q (w 0x196c346869b130e 0xe24433803310d2 0x25e4430828f1166 0x2084405823d0fe6) (w 0x1694129401182b2 0xa3c152880b0022 0x22cc1c4868d0d4e 0x25e443088690cb6)))))))) (q (q (q (q (q (q (q (w 0x162a008c8210066 0xc04272857506ce 0x199433586b70e56 0xa1c127837510ca) (w 0x1f8443182290456 0x560e681cb0c42 0x1062f68bf50f99 0x114334872b0b15)) (q (w 0x1884272857506ce 0x49424c87b0808b 0x19a45bd804481bb 0x1f8441a82550156) (w 0x11615280dd0066 0x197435a81210559 0x11413886650d12 0xa54020886501ba))) (q (q (w 0x18843f08863106a 0x1a9c3ab871d054a 0x2192020c0330d1a 0x1040f181e711a6) (w 0x224c3ab871d002a 0x73c0e580330eb2 0xe240088867039a 0x208443488b30cb6)) (q (w 0x56411e87f31016 0x2d34147886112f2 0x46410859302b2 0x560d283d30a55) (w 0x2fb2020c1b90a8d 0x13d43e64045881e 0x2ae00888671506 0x14a206ec2bd1685)))) (q (q (q (w 0x17c459c4121899a 0x56629a8240824b 0x16ac2d6859b1569 0x7761e583d0834b) (w 0x3e4133804f1519 0x13c58740f983aa 0x8ae2378528842b 0x21620dac1b517b9)) (q (w 0x21ba11ec8850b3e 0x285a138c6150c2e 0x177c44542878b0e 0x1c342d08b1a8513) (w 0x1614124428f8f9e 0x9261d683b50b56 0x144c22383b310b5 0x18544fe42958a22))) (q (q (w 0x81415042ad8b42 0x16843ea43758412 0xed629a8b348713 0x22121e5c61710e1) (w 0x12c4ab43d18c2a 0x170c22188c488df 0x1266329860f0c26 0x13963d084fb0f65)) (q (w 0x284a2a3c5d70972 0x111617e84450762 0x24c22c5c5a310a9 0x7b415045938502) (w 0x144422387808b4b 0x2a4444b4295852a 0x297444b45c78f76 0xa542e384b9111e))))) (q (q (q (q (w 0x171e0fd8698852b 0xa3c2d184f90f95 0x111c4fe8b530f82 0x1f6c15787d90a8e) (w 0x6342c9840d1162 0x1f6a307c19f0352 0xb0c0cf860f164a 0x9ec498460f833e)) (q (w 0x1ee2307c60f0cd3 0xf2c446467b8972 0x1a2630a88788797 0x183e0cf860f0fa1) (w 0x1ad60b28161053d 0x88235bc4ab1541 0x35c3c347c183da 0x218e2d1870c8fc3))) (q (q (w 0x744fe85a310b1 0x186c44248978796 0x165444c858091a7 0x165628084f903ea) (w 0xdda165c2b70595 0x18cc31b85c3094a 0x23b630d88789133 0x26724c6c20515b9)) (q (w 0x26b44fe498f856e 0x157457949958ea6 0x15c2bd8af6933b 0x1e0c2558776935b) (w 0x26e61bc83d4936b 0x1f6a4decaf10b56 0x1340a549c19762 0x18da4f7c09f13b7)))) (q (q (q (w 0x111c14746498c92 0x140427c87d90fb6 0x28ce1148a42851f 0x293642981290f5d) (w 0x17f2542c61910e9 0xb2a29dc53f0a76 0xb7c2aa453f931a 0xd8c24445fd85ca)) (q (w 0x12a43ab86710dea 0x2636469887086c7 0x52a074c65301d1 0x7ca546c003000a) (w 0x194c46141f3856a 0x2bc458685aa9543 0xc0028152956b 0x2b76170875e82a7))) (q (q (w 0x33626180cd02d5 0x5ae16084d3151d 0x221a261c61f1509 0xdd42d5499b9336) (w 0x84c520821a950b 0x1a3434d865303ce 0x13e428087ce9483 0x1f2c27d8852951f)) (q (w 0x2b4c13f4af3951e 0x1986330867895a7 0x2c43318681025d 0x1f0c27d880c825f) (w 0xa2614488668cc7 0x18d233cc1d90a71 0x14262528509138a 0x1432340c3b117f1)))))) (q (q (q (q (q (w 0x1cec2848603133a 0x1d7433a899511b2 0x27162c78a668a13 0x9c443a861b1111) (w 0x299e223860284e3 0x452284c4470a11 0x21aa57bc40f082e 0x8242d449099212)) (q (w 0x2224255886e961f 0x2ca657882f8964b 0x194c2dd8bdf0b79 0x105426884d69683) (w 0x1346319863715e2 0x199a56ec2e515b9 0x14d45634667825a 0x15843298ad2968b))) (q (q (w 0x199e095866695a7 0x2b1a5a9c3af142d 0xec450b4ae795ce 0x1214036806f075e) (w 0x9fa1c8c3970722 0x2b4e569827f88ce 0x194c02182f514b1 0xe661cc897496f7)) (q (w 0x22125d8cbab0fa9 0x1d925dbc82b0c3a 0x2efe3e58bbb8766 0x14fe159853f1605) (w 0x27aa581c2bd0e9d 0x12b42494bdd8352 0x1d3a5efc7a10f8a 0x2fb615982cf0502)))) (q (q (q (w 0x13dc1d9875b16c9 0x1f2c3e787650fb2 0x2f561588bd48eb7 0x2f463ba8bd110d5) (w 0x91c33383d90915 0x2a04223855d06a2 0x13fc0088b4d1116 0x20ac3f388450ca6)) (q (w 0x14dc3eb86210682 0x1d6437686750e76 0x1c4432886d70dea 0x15d418086c10e66) (w 0x7441581e70682 0x2edc3ab871d110a 0x734037821a848f 0xa9c510866b0cce))) (q (q (w 0x1c443898247111a 0x20541a085750602 0x79c3f388451106 0x239c00e88851056) (w 0x1a6c3ab871d0dea 0x1ee2037cbb70d1a 0x13ec3eb41cd86fa 0x1cdc037821b90e2)) (q (w 0x222a037c01d10b2 0x1bc2e485e104fe 0x18aa037c8150a6e 0xa9417e82ff050e) (w 0x2fb41688391111a 0x49c27f819f10ce 0x1bd436b84890fae 0x1d5c32887310e92))))) (q (q (q (q (w 0x234c1a084ad0cea 0x22143f38883003a 0x86e10d8bd50f72 0x1724123c4ff0fad) (w 0x205442c806f0436 0x1be43d801d0e6e 0x86e4448b4d110d 0x19644278ad30819)) (q (w 0x9fc5a6888a84ff 0x21ec03785370cb6 0x9fe1a08bde80df 0xa1e3ea861d0f89) (w 0x1f2a153c19f11ed 0x1cdc3ad87d504fe 0x18dc5d285aa84ff 0x13dc22682bd0b32))) (q (q (w 0x6340d9827f1166 0x1bc00e8bdd11ee 0x10f2180cb4d054e 0x13421c8c0e107da) (w 0x166431b85ab06f2 0x9fc45984f7057a 0x23dc0c681a90366 0x745a6830105ca)) (q (w 0x17844064301854e 0x249c13f448b90e6 0x20b430e888684ff 0x19ae27d82868ccf) (w 0xc0618086c1915a 0x23dc0cf8b4d12a1 0x186c43943018602 0x26f44c74711910e)))) (q (q (q (w 0xc0455e81b30b32 0x1eec57e88728603 0x1c4e4168887111e 0x1d5c39d88e70bfe) (w 0x249c2ffc8ad0cea 0x2c8412086d509fe 0x8ec2e1800503b6 0x1cdc3298b391682)) (q (w 0x1c4a36ac26f003a 0x1bfc473850d088e 0x22b44b986750eae 0x13fc27d80111166) (w 0x10f4070823a8e67 0x207a070c6530b7e 0xf5c3988487149a 0x1f3c3ea844301c2))) (q (q (w 0x1bfc37a85c30a1a 0x1cdc33a87570bfe 0x25cc49388ad04de 0x38639b87330a06) (w 0x19d439d8a670fb1 0x4445982870e6e 0x150c39980e109ee 0x2bc41d6855d0daa)) (q (w 0xaec10485ab0b52 0x11d4169826f05a2 0xc04037801d0e6e 0x38630c882880df) (w 0xa04243c96d0599 0x17fc143827e8bff 0x6340d481b3033e 0x1f6a037c01d00de))))))) (q (q (q (q (q (q (w 0x19642068475033e 0x20ba037c30100de 0x204a13fc61d0c2a 0x2f4236ac8030c3a) (w 0x21ac42888650c2a 0x2efc33847339166 0x13dc4b98271124e 0x6342c9840d0e66)) (q (w 0x183c0cf81b30352 0xc0400e8737157a 0x18543ed406f80de 0x13ec43643018faa) (w 0x178419781290fa2 0x103443e82a50f6a 0x203c23a82d106fa 0x79c30e88f7104a))) (q (q (w 0x67c3e84593904a 0x7439b85930e67 0x1ccc55e806f10f2 0x9ec169406f80de) (w 0xa2452087c48b27 0x3444b0475b803a 0x9ec0bb40d181d6 0x26ea469c06f01d7)) (q (w 0x145423e870b03ce 0x6cc16948e7915a 0x1f145d682129377 0x9ec2434213803a) (w 0x151459c49bd80de 0x84a133c65304ce 0x8242d482670452 0xa9400e87370eb6)))) (q (q (q (w 0x110c068421384fe 0xf5401b88e705ee 0x16ac57880e9075a 0x13dc4b082290412) (w 0x234c3ea89bd0426 0xb3415281a9031a 0x26ec169819f166e 0x34600e806f04f6)) (q (w 0x344074c6590fb5 0x9ec46982d3033e 0x2c143b240d180de 0x53613d814c8427) (w 0x346068866900dd 0x34413d873305a5 0x2d24287406f80de 0x34648e819f157a))) (q (q (w 0x28ba133c19f02cd 0x1bc0688267029a 0x99e1d9877e80df 0x25d21eac4c311c5) (w 0x6cc261c591156a 0x19a603782d3059a 0x1cce3e2861f0f9d 0x1c2404d810b0301)) (q (w 0x28a41ad853500e6 0x1644100820712ea 0x13ec0cf8b8f138a 0x1c2426182d08e13) (w 0x14d43eb44c3833e 0x6cc16882011452 0x20ac30c888c8e13 0x2c340f487d68eb7))))) (q (q (q (q (w 0x1c242c885ab15e2 0x1be03786690986 0x872261c1b31579 0xa3c00e4669878a) (w 0xe2448286708e13 0x16ac1d687db0cb2 0x6340d489730412 0x34400e850105a6)) (q (w 0x1bc27c88ad09fa 0xaec109870891a7 0x4446982811166 0x140406882bd0cd2) (w 0x14043e8806f09fa 0xeec2d5466980de 0x13e4425859909a2 0x196c1c485088777))) (q (q (w 0x1404166826f0776 0xe2627e8b4d1166 0x22b400880d1003a 0x1bc27e866909f2) (w 0xeee03785010fa2 0xa040c688b3051d 0x13f400882cd05a2 0x14041dd87d10023)) (q (w 0x19a403780d1003a 0x1f6422389948777 0x9bc140818d1166 0x12ca268c2cd05a2) (w 0x18dc3198415096a 0x142656e858d057a 0x1bc1dd85910731 0x344008801c8733)))) (q (q (q (w 0xe6403783bb0a12 0x4603785010fa2 0xe6615980d109a1 0x1664137818d1131) (w 0x1c442238ba105a2 0x2d3445982b30732 0xacc28084f90b2a 0x445ea806f09fa)) (q (w 0x741c4806e8733 0xe2600882b301a2 0x1bc1cc86390b2a 0x1f340088bd50566) (w 0xe6603784fd0a02 0x16642e884b50b55 0xe6441f853f05d6 0x1bc00882b3169a))) (q (q (w 0x13f41c488648733 0xe642d0864300de 0x16521c4c0d1003a 0x21e21ddcbd50566) (w 0xe642d083bb0712 0x44068801d00de 0x2af430787cc8713 0xe24037850109fa)) (q (w 0x183c55e40118022 0x3ae07580108713 0x84c167c2bb059d 0xaec50a4399831a) (w 0xaa42b084988777 0xa3a24cc7a10c2e 0x14043e681671246 0x1f1424c828f89fa)))))) (q (q (q (q (q (w 0x26ec3b283990712 0x1f6c54784fd0f9a 0x4413d83bb01d6 0x72008c06f0a02) (w 0x443e840eb82ce 0x46037850101d6 0x1be438861f1055 0x3ae406861f1005)) (q (w 0xe263c381910f41 0x216a1ccc3ad0acd 0x2eaa1ddc79108aa 0x17dc5d844998c36) (w 0x29d42cc89a489a3 0x5ae28282bf02d6 0x1d8215fc4551059 0xeec1d9878108aa))) (q (q (w 0x5aa284c5110a26 0x271c31b416b8a02 0x1664175874f0a7f 0x13ec0b5827d057a) (w 0x5ae15e82cd0a0a 0x2d843c281950ec5 0x183e15e8b8e8b2b 0x1f520b5c16b06d9)) (q (w 0x29d42fb8b3716fe 0x1bfc36983830c8e 0xecc53a87648cd3 0x26d2334c6690e13) (w 0x145428883b314ea 0x226633487118902 0x2264469c28f0f95 0x168c44f87109133)))) (q (q (q (w 0x12041ea889911a6 0x1e7c22a888e8e23 0x1bfc33486749133 0x22642558a750a12) (w 0x29bc27e83bb0b46 0x141410780110e22 0x19a624083d504fa 0x1bfc3798b6f09a1)) (q (w 0x14443e287cb09a3 0x14144b983d5051e 0x13443e247118902 0x1eb41a08b1a89a3) (w 0x1e3244fc3bb16ce 0x16144c242bf857e 0xeec268889f0a26 0x4415f8a6f09fa))) (q (q (w 0x4444c8505041e 0x14144b983d5041e 0x19a41ddc7110902 0x13dc3e644d184fa) (w 0x2ccc42846698f9e 0x24840fb86748e23 0x227e57986ff0b46 0x19a444f87090a29)) (q (w 0x1344579827d09a2 0x29bc27b8b688e13 0x1a4443548d38a0a 0x1a46282897309ee) (w 0x1f6a334c89f0cd1 0x238e288889f8a8e 0x134446987090cd2 0x9f4282820f0022))))) (q (q (q (q (w 0x12ac52e44d194a6 0x1dd2384c5150a22 0x1c441d9877709ee 0x134626882cc8e23) (w 0x142628484ab1131 0x1dde3cf844910d5 0xa54281813f1509 0x9f42828711083a)) (q (w 0x227a09fc515075a 0x234c288813f14ea 0x1344282820f0022 0x1c2209fc2cd04fa) (w 0x19b44f742958a12 0x8141058a8d13a2 0xeb42d685ab06ea 0xa5453a85d70a26))) (q (q (w 0x83c008813f0902 0xb3413e84d10a0a 0x4fe166827d051e 0x1f5c3ae8b91114d) (w 0x1f3c2d184f71246 0x9f446c87db0f96 0x1426268813f059a 0x1f540f1853104c1)) (q (w 0x1f5c2fb88a714be 0x1f6c3e586170b46 0x1bfc38d86530a12 0x134409f82cd04fa) (w 0x27e105809e827f 0xb3413e828f027d 0xa3e4b6813f94a6 0x4433488d311c5)))) (q (q (q (w 0xaec1dd8505041e 0x4fc157813f051e 0xa3c15d8388851f 0x4fc282820f0022) (w 0x1d940ca8786827f 0x66c13e82ce851f 0xeee0cd82d2859f 0x2f12268c479027d)) (q (w 0xaa4284c6290b86 0xf5441187b310ea 0x25cc28887010e96 0x9f428445d78a0a) (w 0x2b5c4464509854a 0x2eac0f183391112 0x217409482930912 0xa94284882f0f7a))) (q (q (w 0x1bcc3a585d7119a 0x1c2c37f87010ce6 0x13444b985010a22 0x13ec1ea827d0a0a) (w 0x158439a45d7827e 0x83c00886530bae 0x9f409f850509fe 0xa2444b45d787ce)) (q (w 0xeb412f4669841e 0x16a42d685df0b0a 0x9b429a85450e26 0x217a092c91f024a) (w 0x1ec212fc8730bbe 0x97c39c87bb0bbe 0x247c48181250452 0x164455a838a824b))))))))) (q (q (q (q (q (q (q (q (w 0x5e409289fd0e6e 0x19cc3298b8f05a2 0x29bc33485110e16 0x13444b9820f0022) (w 0xf5427f85010a0a 0x2192092c13f09f6 0x97c336c7b115fa 0x22842ef891f1206)) (q (w 0x24fc1d687370e26 0x49410482010b56 0x1444385867307aa 0x29bc26889730cd2) (w 0x175c282820f0022 0x4fc27d84ff0a02 0x8d40ba829e824b 0x19a409282af157a))) (q (q (w 0x83c00885d714de 0x13444b9850109fe 0x49609f84fb0a0a 0x247c38985df0cd9) (w 0x2372268c25f1206 0x1eba2ebc125031a 0x1342334c7910322 0x19cc33a8289127e)) (q (w 0xeb4286870b0dfe 0x25cc33485ab0b46 0x140415d82090402 0x4453784fb07aa) (w 0x294c27f8505041e 0x4fe092813f0bae 0x4fc268c2af14a5 0x14244664125824a)))) (q (q (q (w 0x112428887010e96 0x44417878d1042 0x13fc3228033041e 0x13ec28282cf12e6) (w 0x1ea40c8812502ce 0x4416783e70f1a 0x59c0198505041e 0x60c23e413f824a)) (q (w 0x20ac1dd82d30346 0xb34152862b0b0a 0x13fc2808a6f0c8a 0x12ac51687010e96) (w 0x59c27d8823105e 0x141410780110f1a 0x4fc0928033105a 0x29a429a88288307))) (q (q (w 0x20743b6806b16f6 0x208c27f8501103e 0xb3e0b384fb0066 0x20ac1678b0f171d) (w 0x275c30185c30aba 0x1c0c449818304de 0x208c41684ab145a 0xcc417878d1042)) (q (w 0x4fc53784fb0c96 0x13fc282820f0022 0x222a0c1c12502ce 0x16a4167c55d0c06) (w 0x5d414f8375046a 0x1c0c449826f157a 0x24c438b89730a22 0x4fc53784fb0c96))))) (q (q (q (q (w 0x13fc282820f0022 0xabc0c1812502ce 0x2f643b6413f8306 0x1e340c881950f52) (w 0x2e3c38b85948307 0x4409f8183055e 0x59c0198505041e 0x105c0674125824a)) (q (w 0x49209fc16902da 0x9fc070412582d6 0x4960928aaa81c3 0x22320b4c5cd1415) (w 0x384444416b87a2 0xde426a40e184fe 0x60e09e849a82db 0x2222133c26710b1))) (q (q (w 0x2dda13fc82f03ce 0x26021bac6ff0766 0x187c42943bb8cea 0xaf42e243d1903e) (w 0x126e019882a88fb 0x2082284c99910c9 0x61a2e2c78d0892 0xb422ebc073028e)) (q (w 0xcc401c466d961e 0x1dfa01cc09b0142 0x6c04b409b96a2 0x4627080108037) (w 0xa4204bc13b03e5 0xcc14941f38066 0xa4e01982c88523 0x3da164c5f31145)))) (q (q (q (w 0x13e44d1400b8016 0x1c262758b7081ef 0x10200ac4f50029 0x138c4d8404189e6) (w 0x151e31085468e23 0x2f0a389cb4d1605 0x13ec2eb41998332 0x1c8630d87208baf)) (q (w 0x9a239ac0bd12b1 0x177c4eb426985da 0x1a0632d86808e73 0x1ae23d7c61915b5) (w 0x178435146b9832a 0x14f629e8aac8d47 0x23923d9c5011659 0x7045f948978066))) (q (q (w 0x226632d889a8383 0x1ada017c02f1239 0xcc19746b78cb2 0xab632c82ac865f) (w 0x16ea2b6c6150ad9 0x232a44dc5350bda 0x232e0cf88a389fe 0x2a068c64f01a1)) (q (w 0x69c4f2400b801a 0x3e62fa80f88c9f 0x1262273c4e70d01 0xbc55e449989d6) (w 0x138e27186b6805f 0xe4a160c2c10651 0x3240ae43298766 0x57617a8b9e8193)))))) (q (q (q (q (q (w 0x13ae07980ed001d 0x7ca340c12915fd 0xe1c43646b78ce6 0x1e6430e878c870f) (w 0x238e17185ba91bb 0x1ef2472c2af171d 0x13404847bd8252 0x240e238852c91cf)) (q (w 0x2476294846b115d 0x239e45e88e70109 0xcd629683351439 0x247e432844b0f31) (w 0x2092490c4bf0a55 0x143a4acc821088e 0xcdc01b4961855e 0x84e10987d0866f))) (q (q (w 0x476296870f0239 0x882387cb7502cd 0x2a2c54b498183e2 0x265635486f303e6) (w 0x21ca4acc9591059 0x187443c4999895a 0x8cc47f49a3904a 0x17c09e813e91ff)) (q (w 0x80c01c405f801e 0x1ec51240398442 0xf5c25286ea827b 0x16fa09fc4a3093e) (w 0x8043a744a387c2 0x187447846eb9352 0x30c2e049a98dc6 0x12643e549b18182)))) (q (q (q (w 0x1f3c4e089bd8faa 0x271e26d84d4938b 0xd4e1a989c313e9 0x128a4e1c1b113d5) (w 0xfb42e044a38ba2 0xe924e8c5f1046e 0x10da1d2c2df05c2 0xf924ebc2e305be)) (q (w 0x69c29543e58286 0x2b424f7c4e113cb 0xc2c4b18b090a72 0xb841a684568617) (w 0xfa43eb445791ea 0x28563f087cc92c7 0x15da22fc45f13ad 0x258a2bbc8f506e6))) (q (q (w 0x258a47ac979034e 0x3d455849ef93de 0x28962f98b10943b 0x258c4bc84e10881) (w 0xa8e1f582a28883 0x25e44f689d513dd 0x15dc1f5ca2511f6 0x258c4bc84e113ca)) (q (w 0x23ee27083a48aef 0xfaa283c0ef0a0d 0x15dc220897908ae 0x113c47a852a88af) (w 0xfac47d897909c2 0x25e2227c44108ae 0x13a443383eb176a 0x27544f2444f889e))))) (q (q (q (q (w 0x258c4bc84e1074a 0x251a1d2c44f07d6 0x117422043eb81c6 0x2162220c3a512f2) (w 0xfa4227c86709da 0x25ac46344418882 0x23d422083a512f2 0x1e9c37e8802874b)) (q (w 0x68429444419026 0x115e14182d28343 0x2c5a22ec0e316bd 0x3617282e3001a) (w 0x2c441f485f3089d 0xe961d289790782 0x204a1f4c58d158d 0x1ef443a444f8bc2))) (q (q (w 0x1f2c39887d489c3 0xf3426544e98f9e 0x13b60ae816c879b 0x1f422bbc15d09a9) (w 0x17bc283428f851e 0x4a415488968a0f 0x221a37ec341074a 0x13c4541444f889e)) (q (w 0xcc5198b0a8f7b 0xbd426a48f5874a 0xdd428948fb85e6 0xdd61d283b300d6) (w 0x251e437859f10a5 0x1c6429a837f138d 0x1d161bc874492c7 0xebc4e2812b14b5)))) (q (q (q (w 0x19c437a83f708a2 0xcc3ab84e90e1a 0x1f2c3e9828507aa 0x6b42bb4451874a) (w 0x754168874512be 0x143c26c82bb0aef 0x1f642288927024a 0xe9414287d1094a)) (q (w 0x6341be84d888a3 0x23ac0b6445188a2 0x1074228816d8656 0x253a228cb890f7a) (w 0x258c3de845102da 0xa0a228c7bd0bde 0x2f640d484ed0c4e 0x143c0b6837d0bd6))) (q (q (w 0x258c1d284d90e6e 0x2f5c5b444ed8bde 0xf5401984a513fa 0xe9426c886d050a) (w 0x4942bb850e929f 0x253a2bbc3a509b2 0xaec2bb848b14a6 0x5b443684d9050a)) (q (w 0x13b4228886d0cb2 0x1f6a228c7bd050a 0x23d2228c4511712 0x8ea276c2a90252) (w 0x664371457787da 0x1cfe05e873e91eb 0x18442dd85770b79 0x2f5c23f45778bde))))))) (q (q (q (q (q (q (w 0x2a0c28b88fb09b2 0xcaa308c451081e 0x114630884511122 0xcc3ab86f51379) (w 0xe945b78285115a 0x21542cf88788c23 0x25e62c68af0929f 0x14d41bf844d09ad)) (q (w 0xbcc1c749c58e32 0x1ade35b870a871f 0x10d621a873f1541 0x21e2390c1e70e41) (w 0x143c0f3899b0cb6 0x16a239fc3a5050a 0x10f42a1855112ba 0x136c251823b017a))) (q (q (w 0x13c42f7874509ae 0x271e3a284d68947 0x25443e789270c21 0x1294251850f0e6e) (w 0xe9414284ff09e2 0x128c20489c68947 0x271454184f108a2 0xb0454184f108a2)) (q (w 0x2e1c4af44a388a2 0xe3c0ea82bd12ba 0x2544092461189e2 0xa14308850f0fa2) (w 0xe94278845109fe 0x114416084a31506 0x10dc21a843c8947 0x15942a182f90812)))) (q (q (q (w 0x15dc15e8b9506fe 0x128c2e6892f0c1a 0x10d622882850bde 0x103c5418517138d) (w 0x25ac17c44a3886a 0x10d420784a309a6 0x4a44ca443588a2 0x117a228c3a50c3e)) (q (w 0x17bc5d484d509e2 0x1f2222fc2ef05e2 0xa1421a800d0016 0x1362005c5ef083a) (w 0xd043ea44358f7a 0x128e1d284850f96 0x23ec207832b08fd 0x5840b285a489a7))) (q (q (w 0x4ba28bc7c502cb 0x121424c803f00d2 0x1bfc36986f30726 0xd042cf83b30a26) (w 0x75c03c403f874a 0x4ec09c800e80d3 0x13541bc84d280f3 0x4be0b6840f08ce)) (q (w 0xdf209cc4ff12fd 0x17bc32a84ff0a2e 0x161c2b7413b8016 0xfd426d8a5b0a62) (w 0x139c058874509aa 0x1bd438e86ff0932 0x178450187570cea 0x209409288031692))))) (q (q (q (q (w 0x17bc252841d079a 0x4ec287882704e2 0x20a41a0859f086a 0x2c4178657103e) (w 0x2c6005882d074a 0x24c40b08ae90505 0xf34541801106fa 0x4ec05881618562)) (q (w 0xf3409740b1886a 0x2c621a80b1025f 0xac40b0816505a1 0x10d400580b11046) (w 0x156a058c435025e 0xa0a097c30f03ae 0x1054511413b8352 0x1ef44b141618812))) (q (q (w 0x1f12058c0b10bde 0x2c5c0816589fe 0xacc3a38b4a82db 0x10d61d289fe879b) (w 0x134e1f685b70799 0x5b426ac2b30d0d 0xacc55745178162 0x2c40b685170022)) (q (w 0x2c45a68b8109e2 0x2ba402988a68a2f 0x154423f843c8a87 0x3c44e88aeb04f6) (w 0xe3c1e684d311fe 0x58411a85ef164e 0x1ad424740f18566 0x2e0427884ff01e2)))) (q (q (q (w 0x145c0b682350162 0xb42058c0b1169a 0x43451b40f18a42 0x24ec07884d708fe) (w 0xbbc17882ed13ae 0x3c427f87c881e3 0x117c2dd862f0b9a 0x2c417282e3103a)) (q (w 0x221a005c5ef0016 0x2222058c85b0b3e 0xdda078c85d0b3e 0xe9428a410d874a) (w 0x5b61d2851082c3 0x1212176c3a50911 0xe942894377874a 0xf361d2850c871f))) (q (q (w 0x10aa214c3a50851 0xe94213442b874a 0xe4e1d28392884f 0xe5a1cac3a50729) (w 0xe944fe4397874a 0x11fe1d28a4488bf 0x19d2242c3a5148d 0xe943a94489874a)) (q (w 0x14361d2868c89a7 0x1d5a288c3a50eb1 0xe943ae4513874a 0x145e1d286508a2b) (w 0x1eb2212c3a50849 0xe945004521874a 0x761d2801c8aef 0x22822dbc3a51189)))))) (q (q (q (q (q (w 0xe942494611874a 0x18be1d288988927 0x2df2328c3a50ce1 0xe942874671874a) (w 0x19d61d28a428a1f 0x2d92346c3a5112d 0xe945ab46b5874a 0x15b61d2856c8e8f)) (q (w 0xab23a9c3a517d1 0xe9459542ad874a 0xd8e1d283628eaf 0xa52197c3a5065d) (w 0xe940924295874a 0xca61d28328824b 0x25823acc3a51675 0xe941dd475d874a))) (q (q (w 0x12de1d284b68777 0xd7a09fc3a5027d 0x1bec28a435f874a 0x1eb65a6888c874b) (w 0x19b23dec1a70fad 0x88400e481d8ac2 0x230244bc06500d6 0x1ef416848998b22)) (q (w 0xb9447148a192da 0x238e50a87c2918b 0x69247dc591158d 0x82416641a593ba) (w 0x23fe2d685ab0c12 0x147c336860905a5 0x179446288ff0caa 0x6964508a99034a)))) (q (q (q (w 0x2e3a346c1290d19 0x13fc51a48a192da 0x205247fc5c90fae 0x2db226fc8ff09be) (w 0x158442384df08d2 0x9040f8853688d3 0x2aaa034c069043e 0x2054234828909e2)) (q (w 0x108452d424191fe 0x12a41c7442187ee 0x91c5554469875e 0x91e47f88150512) (w 0x91c144c27d01f1 0x18ec4238125003a 0x21ec47f88150c96 0x15c4c142418482))) (q (q (w 0x61409886cc848f 0x1dc03986cc89bf 0x33606683f280ef 0x111c28a88d90799) (w 0x11d444543f38cb6 0x38c06f86cc91ff 0x12451d89ba925f 0x24bc03981870093)) (q (w 0x6440c9879b0efe 0x1f5c0c684630f72 0x6340c287d69277 0x14f43d7495d9276) (w 0xcec1a083fb09ce 0x124c27188d90e92 0xaa428a8489086a 0x11d4446840d1116))))) (q (q (q (q (w 0x141412088450c1e 0x12b401987fd0b46 0x50c415887100de 0x1f403b88590282) (w 0x1ee40c9877f027a 0x47c3eb818906fa 0x139e49d818d12ba 0x61409880770311)) (q (w 0x6443eb877f0f72 0x24ec273879b032a 0x4c403b44e7831a 0xcc55e882a8c1f) (w 0xb4410383349277 0x1ee40c7877f07a6 0x21ec0c6879b08c6 0x70410c495d89ce))) (q (q (w 0x143433a832f0d36 0x220c42c809b0b46 0x14b210cc241108a 0x634423896197e2) (w 0x4724b1c4e710f6 0x88208bc11701c6 0x84412c411d8102 0x864286832f0d4e)) (q (w 0x24bc08e87fd0b46 0x84642c824101a6 0x84445e801b0229 0xb4415481290402) (w 0x222c55e86571056 0x24ec08b826f0502 0x22343eb8593102a 0x105c3dc88710796)))) (q (q (q (w 0x14a426584bb0992 0xf4c4ee83c108d6 0x634423826912c6 0x45e4ae84e710f6) (w 0x2de29480b70229 0x8c20ffc14503fd 0x612108c5cb0d42 0x11540b64219833e)) (q (w 0x19643d6888a88d7 0x7c447c44bb8cb6 0xd561aa83aa8993 0x11243ac89110851) (w 0xca21d5c64b0c7e 0x139e1d9838f1292 0x1b3a2e5c64d0c7e 0x19411046a183ae))) (q (q (w 0x23e610380a48f5b 0x146626685191421 0x16ea488cb1f0441 0x1bec24c495d8bca) (w 0x179c2b085fc92c7 0xae615c8be092d7 0x210a090c8db0241 0x148c50848db9156)) (q (w 0x24341f2497f899a 0x22ac5c343e585f2 0xdc456348ab8b1a 0xc942aa43718afa) (w 0x12bc276498394b2 0x10ae377842a89db 0x16aa4cac2b114e9 0x151410f49c5878a)))))))) (q (q (q (q (q (q (q (w 0x1f3427a8aaa938f 0x9ec3c9819110c2 0x2ac5ec87b105a6 0x24aa4e8c4d1031a) (w 0x1344055492b8262 0x63c2c9879293af 0x1dd40c682bb0f62 0x275c0c682d113a2)) (q (w 0x9a4265891c93a3 0x2796255816c93af 0x27b643285e31025 0x12b443582b90f61) (w 0x267a15cc4a50956 0x20dc3d8c1ed055e 0x27f65e3829c93df 0xae41ba88e50ee9))) (q (q (w 0x2cf443088510682 0x274427d84f50a02 0x27bc00e86470c76 0x2ac459880b0b92) (w 0x17243e68a830c96 0xed417c42b99016 0x20dc540856503ea 0x173c05585dd13de)) (q (w 0xae44328535167e 0xae6459880b0b92 0x145a1dac96d155d 0x6dc00845c9935e) (w 0x27be27a801090a3 0xbb2062c0c5047d 0x2ef42d449ff895a 0x6ae0d589d69403)))) (q (q (q (w 0xea24ebc1490f99 0x2182508c07d0a02 0x195c32c8869034a 0x21464288a8290d3) (w 0x2abc55e81770506 0x2ac1598867106e 0x30c1f84a15969a 0x1222204c4090922)) (q (w 0x2aa248c6150b42 0x5d45414a23855e 0x20dc5578850944b 0x21460558a2310ce) (w 0x28b627781b10295 0xb4416688510505 0x2b2443248519446 0x15844284a238b42))) (q (q (w 0x217c2808be490a3 0x2a0c15089d70f9a 0x185428b89af0ade 0x82454088650a62) (w 0xae451182050b22 0x2ac50a886b10d2 0x261c40582c7041e 0x21442d4858510ce)) (q (w 0x202e0f68a008573 0xae43f9883710a2 0x252c3ec40ab8156 0xcc55e88028573) (w 0xdd62d183748fe7 0x194237bc5ed0ded 0x27fa41bc6590972 0xc9c20f48518252))))) (q (q (q (q (w 0x1992193c3a70752 0x17d448542ab8556 0x107e2e485748753 0x14322bac327118d) (w 0x1c4c20645c98d36 0xb742b788408beb 0x79c3ab456f85b2 0x20ac1208885176e)) (q (w 0x1d5e16488668d37 0x217e32b81a51115 0x211c266897f1355 0x21ae4a4816090d3) (w 0x2634037886914ad 0x14644c648698796 0x295c43483cb108e 0x146603783cb131a))) (q (q (w 0x21a642382b7116d 0x242e4c681f500dd 0x242c159812515bd 0x191431c8869003a) (w 0x21ec4c683cb00de 0x3044ed406f8a32 0x146637483448797 0x236a022c8910089)) (q (w 0x6bc11548698b1a 0x33a0d7c4cb150e 0x27043e840cf8826 0x132e0b3801c8457) (w 0x1ff246dc2350e25 0x9f4206887b024a 0x236c13282351262 0xb440ba87d091b7)))) (q (q (q (w 0x242e46d82af0e9a 0xb440ba81250fa1 0x252646d874d055e 0x242e4a4865b1215) (w 0x21f40928be70819 0xa74102890b1096 0x132c1f388db055e 0x99415782d102ea)) (q (w 0x2a132c8db0e9a 0x248a0efc1df162a 0x16d41d488f702f2 0x224c302855d0aae) (w 0x4340b6870303aa 0x9bc2e1865b0ca6 0x77c5378a5302ee 0x12942ea817704f6))) (q (q (w 0x166415e86330c6e 0x1d1432484d687cf 0x18cc31b84150582 0xf9c42582bd0b32) (w 0x132e27d87d887cf 0x66c3ec455790e6 0x114444545d586fa 0xa542db86ff0b86)) (q (w 0x13fc280819f14de 0x186432987810fb2 0xaa420685570956 0x99441685d50f76) (w 0xa560c683e7111e 0x12dc05983fb045d 0xaa425586190d02 0xa540d187d88167)))))) (q (q (q (q (q (w 0x13fc2c98a6e845f 0x2cc35b42958fb2 0x103412682950eb2 0x4a444782a90c32) (w 0x2ce132882d0f76 0x1e043ec827b11c1 0x2cc0c881930f3a 0x155c2ea87bb045e)) (q (w 0x6342c940b387ce 0xa5603d891a845f 0x63411785950712 0x143c117c18d06fa) (w 0x9940b2895888a3 0x5960b28820896f 0xb4c166817b1365 0x25140bd866c8aaf))) (q (q (w 0x155c13786030aba 0x224c0b285df0f8a 0x12ac25b816d0e06 0x2cc228840d105e) (w 0x596132850f07ce 0x251225bc89d05a1 0x189a2c9c4b702f6 0x13244ab45b7873e)) (q (w 0x9ec16645b78b6e 0xeb42d587870412 0x16dc22f874708aa 0x9941ea80b3081a) (w 0x2514240859307ce 0x115443545b78066 0xd043c383ad0726 0x1f5413d85ab0f96)))) (q (q (q (w 0x17dc07c8a3909fa 0x2ea42ef86470f9a 0x10342db86530482 0x1942c983e70166) (w 0x12ac3ed40f9928a 0x5942c983e701f2 0x3e6132850f08a2 0x5ec0b2c4f71245)) (q (w 0x804168817b0f9e 0x11460ea8945043e 0x5b22c9c39f0b55 0x9bc13d88d30626) (w 0x28e40ea895b042a 0x2cc206865308a2 0xd72189c3e7045e 0x2ec2ed84a105ee))) (q (q (w 0xfbc11b826d14fe 0x26140b042378ca6 0x157430188930e06 0x854137802512aa) (w 0xd760ea865312b6 0x2e3427b823700d1 0xd74007808f17b2 0x256c0278a39094a)) (q (w 0xb440bd81f10ca6 0x754111821f0402 0x88c51c822f0b26 0x256c10a827b11a6) (w 0x97a034c1d50ca6 0x5ba117c4f909fa 0x97c0a9843d019e 0x9b42dc8165000a))))) (q (q (q (q (w 0x23c4cb8a1f004a 0x9043488bd9045e 0xb440bd80690bbe 0x854100820304f6) (w 0x256c111804f043e 0xc4c252865303aa 0xf9c05980f9081a 0x2332012c20f04ca)) (q (w 0xa22012c025113a 0x253a027c025107e 0x166432440698992 0x13ec3e840b3857a) (w 0xbaa07cc025019f 0xaf416085990a7e 0xeea0b2c40d0bea 0x1a4137866d0aba))) (q (q (w 0x5342ab817b1202 0xcc3e884ff0a02 0x251443e8265104a 0x20fc02780f902ca) (w 0x13fc3e84069804a 0x9402780691226 0x21fc059886c809f 0x209402786190c3e)) (q (w 0x961328025107e 0x21ea027c27d090d 0x21543da85a309da 0x209443f891310da) (w 0x194c20683d5024a 0x1a613280250a1e 0x2bc42d589b90c6d 0x2e3c38b80690b32)))) (q (q (q (w 0x2ce27f84fb0a02 0x3e63e889510249 0x2cc15e82bb00d1 0x13c28084fb09fe) (w 0x2ce30f886c80d3 0x143c027806901f1 0x2092012c265004a 0x1a64cd873f0cb6)) (q (w 0x88a07cc0d70755 0x35c214414d8056 0x195210ac44902cb 0x23428083bd01b2) (w 0x265c44a40d982ce 0xabc39a422f92d2 0x7ec48b422f845e 0x504007814d06aa))) (q (q (w 0x8bc0c589390292 0x5360468501163a 0x140446880bb0311 0x2944411422f811a) (w 0x8de019811f0286 0x15c019808b11e1 0x20b212fc08d0442 0x16a42ae8561147a)) (q (w 0x814325863f0066 0x17140b087031126 0x28c411b893d01de 0x66c0cf87a90f1a) (w 0x193c1178825031a 0x534111822104be 0x140404680d90672 0x3660b3863f0066))))))) (q (q (q (q (w 0x5cc0b886a11149 0x58c2a98858829b 0x1f04157808702e6 0xcc40f872f175e) (w 0x1d7206cc16701b2 0x22a4072422f858e 0x2ac3fa844901f2 0x2dd408f81730292)) (q (w 0x140411782cd005e 0x1e940c680d10f12 0x2af40d387f70336 0xb1c12680330fd6) (w 0x8be16380f99002 0x1ffc2e182770739 0xacc5a68317094a 0x3443c4822f14ae))) (q (q (w 0x2af40d387f7031a 0xcc16387eb049a 0xb1c07c87f0845f 0x11245ba8b9281f3) (w 0x69c3fb80d10f12 0x8de01987eb157a 0x97e2808b810ff9 0x5b419e8347157d)) (q (w 0x5243fa84ad01ca 0x9dc5d0802f023e 0x1fe43f687dd0c7e 0x1da40c680d10f12) (w 0x1fdc0cd87a50346 0xacc3fd8abd034e 0xb1c11b80330fd6 0x2e643ff402f849a)))) (q (q (w 0x2ac06b8501005e 0x3443c4822f04be 0x3e43fe82c7049a 0x59c16380d90fe2) (w 0x59c37287e8805f 0x140442a40d9805e 0x18fc0928aab09ea 0x202457d82e681cb)) (q (w 0xbc06c80e501f3 0x3e40b340d982ce 0x1404555802f805e 0x278442c40e582ce) (w 0x20cc0a0800f03a6 0x3640178033103e 0x3645ae80e502ce 0x3e601980e5103e)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(5,1094496220117393614),(6,1108019112083669174),(8,123160269013145),(10,123709823377553),(13,14026924169),(14,11677450286),(15,13355909257),(16,8191075032088930541703),(18,15034212535),(19,116009685147786),(22,119309226336310),(23,12214452287),(25,516155),(28,6457081085311338004614),(31,11693373589761305511458679309651973396008871886865),(32,123709823770769),(33,74357941011906633402073300),(34,14832836802),(36,48362751964381782796779659),(37,16309379230),(39,2039991),(44,703177750375228977241928114187),(47,542276377045944303897824870534),(52,74962034901242087692312619),(55,16242131067),(59,1089958530797150351),(60,873801142584434822),(66,123705729695894),(69,13892968583),(75,12550643851),(76,68010268685087100091564192),(77,1089984369185382415),(78,9298276039463636992210),(79,1067467470628044936),(85,14362787926),(88,1117021364273741935),(89,1008926171553595451),(90,8154433759264942268552),(91,557140121031123836629127708808),(95,7711671356454748782744),(98,133055068422323),(99,139100570247325),(100,703177749821795129833250037772),(102,40213589250099018425955690768520855692),(103,123160269381728),(104,100067236323391),(108,11677581375),(110,16980385945),(112,138554170097787),(114,13892173887),(116,138549069357153),(117,981886985562972214),(120,1135035762783256687),(123,1058466322848465038),(124,675618018692808767),(134,2596448046424512636448182318333984),(135,128107333386434),(139,16242163745),(140,240188176162233725026115518486),(141,15772115098),(142,96218677239947),(144,9335065933273479266464),(146,100613904670767),(151,1108009767576920199),(154,102816283877533),(156,968361341596418201),(157,1116994424628584605),(158,8191142586083274047633),(159,302207133539606031787214812046776286314518),(166,71031291772861487533744191),(167,1013426478418354370),(169,981886983952621703),(171,2028466291749516073565333873770506),(172,74357904082383091088539782),(174,1008923428546789520),(175,7896134288640320413774),(176,12987084341976047943712),(177,927821796849270862),(178,103367511405016790554042393),(179,1294399),(180,139104933011676),(181,138554707361915),(182,12987084341976316444704),(187,2072760),(191,12416393279),(193,67103500542408132071235723),(204,999886538987937931),(206,999886538719502471),(208,8302034753247350349977),(210,2040033),(213,1013431974969450649),(215,75263934305752916883120273),(218,8302034753245873905809),(221,999913480378507406),(222,1751925546499235846),(224,247607957310063223079140941863),(227,16510574807),(228,16309248159),(230,16241655836),(232,1468216364308684806),(238,116562259886225),(239,16309264599),(244,133606502392010),(245,1342130966160039946),(249,11585104750433446281242),(251,138550948642939),(255,1058448728715944075),(262,113647734483505214007214136),(264,37481017324501010477375506),(265,1008893188419747873),(266,103367511445549187200376857),(268,999886538786676886),(269,128651182932074),(270,1704125),(275,75263934305755116376440992),(277,1135030266030702685),(280,1378133375302656018),(286,133056612122735),(288,1982583),(291,968387730814910603),(292,34712091304463106888760294527633512343390074191889),(299,819750799357239312),(302,127558517186767),(304,896305464738879200475201789994),(305,10671562815),(306,123160269119671),(307,1089984369185792081),(308,1013431975439237273),(312,138554170359931),(314,1818710),(319,9298212957725321977899),(323,128655343992955),(325,93697654509696192677724182),(326,75263934305757315601023136),(327,1008893188151312417),(328,11585104750433446215706),(329,219906553856046),(330,96218006151313),(337,66196621566123641020866714),(339,16979845273),(341,117270416639030957860732957),(342,2535593386648074910159461071314976),(348,138555109392513),(351,9150422813660022513722),(353,12215107647),(354,873801694353678475),(356,118211392749710),(357,139104127246514),(359,931005871872695614498237251640),(374,12765696388745191309338),(384,138554169868411),(385,309517654397539365418002808861),(388,128105319743607),(389,609133602681357534744449990790),(390,65894353330339971014918343),(392,963883583378350214),(401,981886983818403975),(403,8191349783555661750414),(404,100949364658410351719751694),(405,2040016),(406,9335052420275641114825),(407,316949526648482626907777875994),(409,986391685037899935),(410,68010268644528311743160460),(411,9664798854),(415,2028466291749516073564784185065478),(418,12618009843415447429145),(420,12175328513094859710474),(421,1139531116141191322),(424,6937411064062484277705970576605191),(425,71032583243130322325913754),(426,70730351783723065270190218),(427,138554908680404),(429,981897982156300426),(431,2596450515956845183492593700913184),(433,21270122678717397780720001908742553626),(434,1704041),(437,75263934305757314929655965),(438,2072734),(439,128452353245149422426865676),(440,8707921672962785812686),(442,316941969902739739749866799121),(443,12765696388745191374922),(446,1310877),(451,1108008664306548826),(452,711654513232846881),(453,16309379274),(455,12987084341976316379168),(456,74357903996815247387336851),(457,12322920481182758551566),(458,12322920481182758518798),(459,12322920480632667160590),(460,2072657),(466,12802616914984861286462),(468,100617260753046),(474,136902218309807),(476,8302012229201295851673),(477,2596450523211359417449391061450808),(478,932356186829086879),(484,1013426478418247825),(485,8043586647342552670351),(486,12987084341976316444752),(488,981897980947685454),(490,138553096355963),(494,1522263958689046546),(495,1522266157712302098),(498,626464763341983779591103438995),(500,9335110971468910543052),(501,932333094467477639),(504,981902380739747986),(505,2474753588802381252975614229086270),(514,126034796753829742013726740),(515,6899902026121131114550),(516,121510397894811),(517,1108019114164265138),(518,138555109933185),(525,9335169527061367455961),(527,2596450522304369891319141471076394),(528,35969232883215961527222290),(530,38690090862199362336251929),(531,12618104419557713788950),(532,12618104419557713690646),(533,15827837887833084313622),(538,2596450522304369823761299306692634),(541,100617059385486),(544,6369256027706776000641441565368346),(546,316948316947796188837672386582),(550,1139544311555875029),(551,1117021362663121002),(555,136351656968344),(558,1013397337601589383),(559,2596450522304369846279847602012192),(561,1286177),(562,977399330331181209),(564,106390194929469433955590176),(565,106390195037559124419411993),(566,1121515617918664857),(567,133604488495215),(568,1013429226861772953),(570,16711418009),(571,8670987648019868237962),(572,1302685),(573,74961702850856956909060248),(574,139104865894635),(575,2596450522304369688634067220054038),(578,2596450523211064165938328320229401),(580,15237587132714522099774),(581,1117012566570098778),(583,16980074656),(584,124826313804708163722133551),(585,2596440616365539814190241200594973),(588,12765628834750780792858),(589,16241868863),(590,8043492070650799120522),(593,856725236946700800222758133842),(600,1121529913046393045),(601,16980467920),(602,116562259992770),(603,12282355872),(605,16241401953),(608,1139544312226996437),(609,12550611089),(610,9335110969269954388122),(613,136354408915064),(614,1139534415615557826),(615,129207784661199),(616,1531937),(617,2596450523211359444474287360557112),(618,1139547057717428376),(620,1135030266232520860),(621,1108019114164330709),(623,599230080300786927219910983814),(624,9298140883638609731611),(625,309520677413163774677482979388),(626,122606016217116),(627,2596420805395902280315100656181262),(628,4746623651377128762809837198917694),(629,873798943695364234),(630,40878689812870283938162433041975697437),(643,8966117537701803843731),(644,8634085150470546735193),(646,15938563407515485061182),(647,12483674158),(648,15495841549746455822398),(649,15348267597156779409470),(650,15790989454925808648254),(651,15643415502336132235326),(652,15237447501882203758617),(653,139103322235101),(656,38690238400125353480118301),(658,15772016806),(665,851282044666724406),(667,16242262243),(668,124804368777350),(669,13872528070710259392600),(670,4021867635813772755010),(673,1094478076094898315),(675,1004388487199989853),(681,1094478076094660755),(687,197919140020264),(689,1112512817515856031),(691,2072784),(694,63145347830456800377835441619514777626),(695,13356496618756112220227),(698,68010268703101498869153934),(699,37782916796570231252451357),(700,135255098466470),(708,200118431989836),(709,1008919573678522415),(714,702645114417979425),(722,103366643802266),(727,8707800039484533383308),(738,7896044216647773003834),(739,129205167055002),(740,11179303436498420744254),(741,240188175830133774456746811406),(745,1108019114164297941),(747,986376289995858059),(748,1135044011537178840),(757,1507485),(763,1925278),(765,932353985255563403),(766,16510681283),(767,2039961),(773,1704141),(775,8928940290338240733327),(776,2596450522304369846277648041885728),(785,1941664),(791,299617157098822180734593597472),(808,2596450522304369846279847065141280),(814,14351864145614343323654),(815,74659249998991766704029835),(816,9998432544218889142278),(817,122607761047606),(818,1747451634491129890),(819,1117021362931589240),(820,7600761203479598972961),(821,1053964923049558139),(822,1900704),(823,3481903),(824,6774904225824438300009259652792334),(825,3547451),(826,316949526648482626907777941530),(828,1022417731935420554),(829,1089956880120029277),(830,3449113),(831,3547417),(833,3514653),(834,3547421),(835,136352059801752),(836,1053965466496622688),(837,129207784661197),(838,27808651491857247890653213),(839,1089990967061094493),(841,118209178230830),(842,11031450212346624032774),(843,3350827),(844,12550750362),(845,4908922536241863274557060963229734),(846,3186995),(847,14905523218638552064018),(848,56523739179598271273353279),(849,316949223900415307494430392345),(851,3547447),(852,3383611),(853,2744635),(855,32644945066126123295170586),(857,930969599633477189229053665305),(858,2474753588802381252973414735921184),(860,299612925157396176192720281617),(861,3187015),(862,139103993299101),(863,14647165200672710262850),(864,128657827250299),(865,3318091),(866,14942313105852063088706),(867,1704096),(868,264948488215860274008162443278),(869,999917878961684615),(870,133050705985670),(871,56523739143564525915127871),(872,1116972981198831736),(873,3383631),(874,1053944579600900150),(875,3481935),(876,3514703),(879,3187027),(881,1053922586415644778),(883,788217355763310608),(884,3383639),(885,1139547061408850146),(886,3449175),(887,3514711),(889,3383643),(890,3416411),(891,9113533845610140221579),(893,3514715),(894,309517351981630540618521722909),(899,8191286701821508403339),(900,12322906976431257542726),(902,309520677191744295699076333600),(903,1761343),(904,12765583798204147130397),(905,2072818),(907,12617769117),(908,73450951463258936370118850),(909,3383659),(910,3416427),(912,264948790484262719457119920175),(915,999912930018443339),(918,8043735295270199910538),(919,102816082550923),(920,316948317316753594907674402878),(921,119859250970747),(922,103366643605651),(923,128656685785135),(924,113643749955257344492765209),(926,12349464742),(930,1810637),(933,3416445),(934,12550815898),(935,139104865894588),(937,2596440616365724281634276830871581),(938,114363102126215),(939,1089984919344627798),(940,106390195055573522660458525),(941,138554706968699),(942,12685000750),(943,15772434634),(952,114359947894926),(955,9298122867041077305433),(982,11745443855),(983,114852675792881974466011165),(984,13020651695),(985,1049453076279582879),(990,16242188449),(992,12550791310),(1008,711652309847171095),(1015,136905708290246),(1017,100066296062006),(1029,127556369473711),(1038,2039968),(1051,2535603293493414835001407033311261),(1064,104576584839118605343219741),(1071,133056007512189),(1073,2535593383625538982174657308123168),(1076,139103993094250),(1096,121510599205058),(1097,3449209),(1099,765655371523170319),(1100,2040043),(1101,134156727967954),(1103,9298163402738406006877),(1104,16711409809),(1105,968361891486441614),(1107,1094478076094898346),(1109,1139539912368390332),(1110,128657491705979),(1111,8302034753247082201248),(1112,136351656632407),(1113,136353804632183),(1114,8965991420966902775942),(1115,1058452577677959343),(1116,1900749),(1117,15772016779),(1118,123705729663118),(1119,9335110974767915237570),(1120,2040044),(1121,9335174032860487762098),(1122,135256306770115),(1123,123709555335328),(1124,1818839),(1125,118208171548814),(1127,55012028466726227921256502),(1128,8191286710067912761498),(1130,6715330993791345016878),(1131,55011991514685236757053486),(1132,3514721),(1134,1053944577587634200),(1135,102266796490815),(1136,12349333649),(1137,963870386419859479),(1138,12550660241),(1139,68009678195595015816872070),(1140,58639839069350577686372486),(1141,136905506881749),(1142,1053965466362183771),(1143,1008886590141939808),(1145,9335065929974340403360),(1146,579423039635318341427201622122),(1147,2072736),(1148,936852637080494216),(1149,1058470171877425356),(1150,122060556427459),(1151,133051645632632),(1153,68010268644552503817666713),(1154,117659959279735),(1155,819735405792378934),(1156,1135024766056366199),(1158,1139532216458084546),(1159,9150593984536427307062),(1160,15570690190),(1162,128108138315905),(1163,113811198918815),(1164,14315123807345938333762),(1165,11745362062),(1166,8302034753245873963161),(1167,8634040080387332194393),(1168,9335065933273680707744),(1169,136353804435575),(1170,1013429225385042039),(1171,136351656951927),(1172,8191142586633432547467),(1173,8191075032089131950227),(1174,8191196629828960985235),(1175,1089958531266961546),(1176,1532088),(1177,139100771729562),(1178,716150965162065966),(1179,8191142586083341156491),(1181,16241655871),(1182,932341340804694166),(1183,133606502391978),(1184,16510623951),(1185,986406526632845459),(1187,1053962173397459034),(1190,1135030815182258254),(1191,1053965471932342368),(1192,136354475524225),(1193,123156040745056),(1195,128656686170223),(1198,1121530463943147730),(1199,13960077478),(1200,1013431975909277856),(1201,15827788350986566361114),(1202,11745321099),(1203,716156463526002742),(1205,2040003),(1206,2039997),(1207,8191286701821508370577),(1208,1053965469784858720),(1209,1135030266030686301),(1210,15772238013),(1211,16577724512),(1212,16980467913),(1213,8966176093292985958600),(1214,1900653),(1216,15772016782),(1217,74357498213481073033724098),(1218,1933393),(1219,2023510),(1220,16576872534),(1221,3122240455364105195389349438561857214248787978),(1223,16980345019),(1224,13872496542762679066649),(1225,999913480378441870),(1226,12550643857),(1227,11745288327),(1228,9150566911255912357917),(1229,9150639005139001606187),(1230,860241),(1231,873801694353678506),(1232,129207784136843),(1233,1053965470590263392),(1234,1062972671187845264),(1235,106692426492474327390945336),(1236,8633913976300372017275),(1238,130305953980587),(1240,1108019114163789971),(1241,12685009038),(1242,9298140877039728304144),(1243,1058470170803527855),(1245,12349284497),(1246,104580717400720310513917978),(1247,16980344989),(1249,16980385949),(1250,15839387793),(1251,128108339781802),(1252,123709823844559),(1253,139104597278907),(1254,16510574799),(1255,1013428124329910414),(1256,14362001441),(1257,16309248207),(1258,1013431426891710658),(1260,1089994265327247447),(1262,123709286916290),(1263,8191075032088930558091),(1264,1094477526070509718),(1265,623989790068521253647527706780),(1266,106390195055573522862243872),(1267,1094477526070542490),(1268,76170628670473784838586524),(1269,16979853469),(1270,1053959972763656298),(1271,122607224742041),(1272,2072609),(1273,139100771664026),(1274,1058466322915647686),(1275,135255098466502),(1276,986376289995956366),(1277,1094498968359362743),(1278,136901815656626),(1281,309520677191744295698673778750),(1282,693282995252667918627511648273),(1283,2028466290842674116885172300431366),(1284,135253957615782),(1285,16980541660),(1286,70730351792736862400528588),(1287,986391685037965471),(1288,936862535235395729),(1289,2596440612436383308479007469862934),(1291,2028466291749516060052333485178886),(1292,136905574121656),(1293,127557913182402),(1294,8191322730618527293575),(1296,12765709902292852490266),(1298,133601468604571),(1299,986376289995923603),(1300,15772434602),(1301,2596420805395754710868862205214752),(1302,68010305326346177365557386),(1311,986394981693612166),(1316,16711950559),(1317,76171477328801311168807090),(1319,1121520017039089872),(1320,240187873635572358946872336410),(1322,307044494512725194975226642484),(1323,139103993299131),(1325,30226318708694410943070226),(1328,2596440612436530886939045735743510),(1329,76171477328801312108347602),(1330,123709555318943),(1333,247615211787444229074806390802),(1334,102266258841655),(1335,1117015867252736089),(1336,70730204160225930347012234),(1337,1013431976244936864),(1338,12617752721),(1339,8191160601031942029459),(1340,136904365752494),(1341,16712106200),(1342,136351992692888),(1343,134156727763122),(1344,1108013066850058414),(1345,1990878),(1348,124259780649095),(1351,14966972506),(1352,7600761199081552486428),(1353,139104060407995),(1354,2040030),(1356,136905506955477),(1357,1013431976714690720),(1358,16980476124),(1359,16980345037),(1361,1925328),(1362,8080606260471344087182),(1363,873794546387083410),(1364,16617195862012337906097615151594356742),(1365,1818807),(1369,1053955574717079606),(1371,40878345185219534017054552869594128406),(1372,927841586245976111),(1373,1121515618656944322),(1374,1532064),(1376,136904366022857),(1377,15772434619),(1378,15168364745),(1379,8707921672962785788108),(1380,16309379259),(1381,6715331000391569465398),(1382,1058448728716075162),(1383,9076770979996205572249),(1386,2535600817613336264246904549015577),(1387,133606435012778),(1388,1121531562716496025),(1392,8191340772507713495199),(1393,14429905055),(1394,981899631557959818),(1395,1062978719844090062),(1396,1094478076094898330),(1398,66801195039290811095335050),(1399,15839338695),(1401,14966014030),(1402,1139540463198052540),(1403,8154420235271450837128),(1404,102816284008587),(1408,15772287181),(1411,68010268680585698883141777),(1415,1900733),(1417,100948516031621766676881415),(1418,16309215439),(1419,74357904041848494076903570),(1420,16308748394),(1421,1294442),(1423,1900715),(1424,9076816006644751515782),(1425,968376734960574611),(1426,9298212975316300472413),(1428,129756600828098),(1431,963870386017198219),(1432,136905708290214),(1434,129207784546474),(1435,927828394320977935),(1436,9298276041113441419442),(1438,981902378725728346),(1439,9187577560622870315190),(1441,15101034649),(1442,8966180598542149206220),(1443,8191142586633432539271),(1444,102266795712559),(1445,139100771729578),(1446,2072825),(1447,14899691578),(1449,136129065503738978077645951747797083570182),(1450,264948488215860274008162517009),(1452,1108019114768122022),(1453,40213690508615571774412528589986054176),(1455,1013397337601654926),(1457,240187873930756292923244126234),(1461,8929070911221920907410),(1465,318541518000517326504456077089272659968014),(1466,1761439),(1468,16980467944),(1473,8191322730618527391891),(1474,70730351788228314701971594),(1477,1008906383766847551),(1479,12617769105),(1482,1139547611231781052),(1483,940873120095352198417707925581),(1484,16712098014),(1485,15772434607),(1486,15101321279),(1489,2072777),(1491,1139540462124204226),(1492,1135043462049980611),(1497,96218677239953),(1499,133056611958907),(1500,123705729695886),(1501,711647912471961679),(1504,8191142586633432547473),(1507,2039979),(1508,15839535249),(1509,1013428677307007121),(1510,136905506857049),(1511,74357904041852894002430098),(1513,1843357),(1515,1286297),(1516,1286289),(1517,9187491980684071288992),(1520,1139547611231649980),(1521,2039889),(1523,139104060195004),(1525,1121529913650102446),(1527,1310781),(1528,8302034751597546324128)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2095307 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21c0b182330751 0xcc072881f01f2 0x3e601780d902ce 0x3e400189350d9d) (w 0x207c06c820f02ce 0x10ea07cc03301ca 0x3b40b1893503f2 0x39440f80f901e6)) (q (w 0x59c06c820f005e 0x217c446402f8066 0x14ac19684cc81b3 0x3961e088f31242) (w 0x1f2a076c65710b5 0x2aac01284f309ea 0x58e10089e681f3 0x3c29c82e313f5))) (q (q (w 0x2ba2117c73503a7 0x2d340b5416382c6 0x8de0a482a28467 0x8cc5db82b70e9d) (w 0x13bc012416b82d6 0x97e223816c8467 0x229a136c447110d 0x9f60b582af03da)) (q (w 0xb445558a2d10f1 0x18e439a84eb024a 0x5ac2a18ae91086 0x5040ec81d2824b) (w 0x2ba409289e10faa 0x9f4322801d0a86 0x8ba092c16b055e 0x229a0e9c2010a86)))) (q (q (q (w 0x992117c16b055e 0x9c4132caab09de 0x2a4c1328aec84fb 0x14001820505a2) (w 0x8bc14c827d01e6 0x5ac11781d30e9a 0x186c13287ce81e7 0x2b8c5e74125824a)) (q (w 0x5240a281410cf2 0x3cc4f08163024a 0x2aaa079c16b0be2 0x3cc45681258466) (w 0x1db430e877c81e7 0x17441f18a7e82c7 0x74e45680e102d6 0x22ba117c2bd01c1))) (q (q (w 0x12fc27788fd03a6 0x382119c0e1115a 0x16c432a42659416 0x22b40b583bf141a) (w 0x996132837b05f2 0x994070822f0c6d 0x6742eb89a8845f 0x74e0e9822e84cb)) (q (w 0x8be3d4861d0f6d 0x23744568a2704c9 0xa1c0c981630322 0x23f40e94163831a) (w 0x3840b1822f098e 0x63411989a3115a 0x8be4f5822e83a7 0x74e456866b03a5))))) (q (q (q (q (w 0x3840c68163045d 0x24844d141638d82 0x22b40e986c102c6 0x21b20b1c18d01c2) (w 0xabc0b141d391da 0x1b8a0b1c18d05a2 0x8be513819d0bae 0x4ba132c4ff0a0d)) (q (w 0x17344ae412f8be6 0xa2628088d084fb 0x1d62151cb13005d 0x7bc08e42c18cb2) (w 0x7be0cb892a823b 0x2142173c65913c9 0x13ec57042eb8c3e 0x8562f182148627))) (q (q (w 0xba18bcb55005d 0x1ae4017432d8d92 0x98630d8260867b 0xba1a3c4af0df9) (w 0x25ac1da435d8b96 0x39627980e4873b 0x432185c4fd0615 0x17f44c1410d8cb6)) (q (w 0xeae2ef83f28753 0x2d6a1dac16709d1 0x185c27643e38482 0xfe30d803e87cf) (w 0xf0c03e8501074d 0xfce0fd8220874f 0xc2a130c59f04c1 0x13e41a9430b8be6)))) (q (q (q (w 0xf9627d83e486a7 0x27f221dc26f1261 0x18e43594451855e 0x1a2443f44878c82) (w 0x13ec541816a8943 0x84225fc30104e2 0x95412184030152 0x35c13b8487020a)) (q (w 0x19fc22586410c8a 0x1ba439d86f10d4e 0x90e5a584be8423 0xa641028b9509a9) (w 0x3cc25f816b0486 0x283a121c4bf1266 0xacc25f42998566 0x100c0cf82d08807))) (q (q (w 0x1b1434f42438486 0x220430e88268807 0x210430e881a898f 0x12fc0b4816a8993) (w 0xc7c0548402899b 0x180c082825507fe 0x13343338277084a 0x5b40b084a506d2)) (q (w 0x19fc35386ff0e76 0x18e41a286f10dd2 0x131c0b186410c8a 0x90c36a80d70992) (w 0x29aa18fc44901e6 0x95410a831b0152 0x1a9c3748107020a 0xfe43a1873b0cfe)))))) (q (q (q (q (q (w 0x18bc086860106d2 0x199c53f82770b86 0x5ac32086450c72 0x131c456848102c6) (w 0x3cc36a80d70992 0x230a054c3d70892 0xc7c1eb80a90bca 0x2a612184bf02d6)) (q (w 0x23740cf88f7097d 0x8ca054c2430152 0x90c05489a3034e 0x272c2048a7e8153) (w 0x2ca20b1c2b3053e 0x432119c2e50e8a 0x18b4119410d888e 0x5ac20e81630ba2))) (q (q (w 0x8145494233897e 0x8ce25f8b4b0466 0x26c41f884950ca9 0xacc14f82330b82) (w 0x12fc20e81630ba2 0x186c421416382d6 0x17b40b142339076 0x2a6054828702d6)) (q (w 0x58e3ea861b0f9d 0x2a4c45682cb097d 0x5ac4568b150016 0x3cc05480ab097e) (w 0x2a405585ef038e 0x10da054c16b01e6 0x9455540f38b66 0x9428f8aa2804b)))) (q (q (q (w 0x197413c82aa838f 0x161409383bb0c56 0x12641a883db0aba 0x1bbc1da85ad0b56) (w 0x12bc37a874b0dae 0x1f6c28985170a2a 0x1f4c3e387bf0572 0x147c0b381b10f42)) (q (w 0x13c43e6844b1246 0x58c0db87870fb2 0x1f541a0838312ae 0x69c09287cf038e) (w 0x2aac1b680f9004a 0x21d20e3c025034e 0x1e02121c8730cae 0x7213cc7830cae))) (q (q (w 0x3e41c18b371236 0x2e7427a8065038e 0x1dc218dc0251556 0x94032831b07a6) (w 0x8242d7431b838e 0x195c4174207840e 0x71c25b431f905a 0x138432b87ba86a3)) (q (w 0xeea1b4c2430252 0x221c432891f0bbe 0xdb619c834112ea 0xed636b89230a2d) (w 0xed41c9836d0f9d 0x168c336855d0572 0x1d7427884f5173a 0x1b1c1d683511556))))) (q (q (q (q (w 0xf54168826f04f6 0x3e447b8abd05a6 0x71c18d8125004a 0x3e61f387a0804b) (w 0x23a012c04f0049 0x11ac3ec404f83ba 0x4960b487d112a2 0xd0417586f30dfe)) (q (w 0x1e8425687cb0faa 0x279a0e3c7cf0fa2 0x15cc08f892703c6 0x264401287c284f7) (w 0x1f1218dc6310b86 0x26f4244834104f6 0x16340b187d5038e 0x25443ec831b0b0a))) (q (q (w 0x1bcc38d889302d2 0x1f2c09286ff0e06 0x1e84256846f02ce 0x249a092c7cf0fa2) (w 0x1f6422a870d004a 0x2f8c1c741c782ce 0x1f6c0e384ad0cb2 0x11bc1c481df024a)) (q (w 0x13c43e887a109fa 0x13fc3c384f70f9e 0x10842e18b9684f7 0x128c18481230c1a) (w 0x1d2c2fb87d5137a 0x1bfc38086f30912 0x1f4c221845304f6 0x185c32c84ad02ce)))) (q (q (q (w 0x77c09287db038e 0x13f423783890bde 0x1f3c27887d10f42 0x9427f878709ee) (w 0xc6e4be862484f7 0x40e580d504a1 0x9bc11486e10ab2 0x28642df83dd0862)) (q (w 0xc6c2e183fb0c1a 0x128c091812707ae 0x1bcc3a584990612 0x1bfc38087d50d4e) (w 0x1c3417385f70e16 0x71c01287c304f6 0x4943ed86590c2e 0x59c2378389095a))) (q (q (w 0x1e1c3e787d10f42 0x10743e387bf0f96 0x13fc27b84fd0bde 0x2e6a092c1df09e2) (w 0x2b942c041c78a6a 0x16440f888bb0b56 0x9ee4d382e684a3 0x11ba18dc58f15cd)) (q (w 0x23ea1a8c4ff09fa 0xdb617b84fd09ee 0x1f443ed8ad50fb1 0xa821dac7870f9e) (w 0x4921f8c4771342 0x9425882830bd6 0x82400d85aa87f3 0x6cc16881151236))))))) (q (q (q (q (q (q (w 0x8842a58b1e87ff 0x441ff808f0446 0x2405e843d07f2 0x13f40128b17000a) (w 0x102c2e984f109fe 0x17bc1f085bb0832 0x13fc27887d087f3 0x138c152899e87ff)) (q (w 0x22d40fc82350586 0x13fc49341f98fb6 0x8d41a884ff03f2 0x18a404b897283f3) (w 0x12243a482c5054a 0x22d40fc848b10ea 0x10341788351025e 0x16ec2e184f10962))) (q (q (w 0x13dc1b6827107c2 0x102c1fc82350586 0xffc27f844d0bde 0x7e615882d0812f) (w 0x25c162c01114f9 0x102c25883f9046a 0x2c8204bc4f10bde 0x2ea453184330f62)) (q (w 0xbc611a80970bde 0xbc617881df131d 0x23141b6c6070879 0x17bc17182df0bfa) (w 0x17bc1b685ba87c3 0x15843d88a8086db 0x17bc07d82f107c2 0x3ee11c823509fe)))) (q (q (q (w 0x13c407d839d0021 0x2f8411540fb85e2 0x40c08087d902da 0x1a9c129825b04ee) (w 0xc2428a850d11b2 0x1f0c0b18915056a 0x1f443c381250096 0x442aa855b0396)) (q (w 0x3ec097830f02ce 0x13dc2f78229046a 0xd440ef84f109fe 0xadc16586368097) (w 0x10cc2aa835701f7 0x17bc02585c10b7a 0x1fba025c09703be 0x4062f785c10866))) (q (q (w 0x10cc2aa8a9f021d 0x17040808b3905c6 0x40604b81df0bde 0xfb4081c0250475) (w 0x1552087c04b0202 0x2a7c17c412f86da 0x3404b81df0af2 0x58e2f7804b004a)) (q (w 0x76c2b3804f1365 0x2b1417c85970c6e 0x25c0ef84fd02c6 0x2400284ff001a) (w 0x43c2f78025162e 0x17bc097404f8096 0x2cc42a588b8825f 0x298c56082f9025e))))) (q (q (q (q (w 0x3458b80bd009e 0x12c080810f004a 0x1cf2025c0970bde 0x23a027c0110502) (w 0x1f4204bc0050012 0xfdc52d40e981d2 0x43e18d83e88203 0xb12097c9270769)) (q (w 0xb9427887b1046a 0x116450d41638096 0xb940b18a7b0ac2 0x11440b1c04b0b6a) (w 0x10f420885da846b 0x87c1f685510b7e 0xa7415a814b093a 0x13dc2f781ed15f2))) (q (q (w 0x77c07d804b09fe 0x44097414b8e9a 0x13fc26882350296 0x3ec27b835109e2) (w 0x59c01281df02c6 0x9446f40fb89fe 0xa042a28612825f 0x13e2788467009e)) (q (w 0x17bc216845b1495 0x1f1449380f88297 0x13c20687cf0fb6 0x13fc27b85ef024a) (w 0x9407d835109e2 0x78c44b404f8096 0x1b4c38d832904c2 0xd041d9838f0dfe)))) (q (q (q (w 0x2c6411580e90eca 0xaec53a87cb0f9e 0x13c427b84fd009e 0x3ec097853106a2) (w 0x13c43e8804b09fe 0x9843e540f989fe 0xc74210416383ce 0xe3c20f84690256)) (q (w 0x3a44de82e70e42 0xd043e987db0456 0x1c8c37d88d90f96 0xf5409781e702c6) (w 0x1f3c3e287d50fa2 0xe44007412b8a62 0x87c01180750aa2 0xa04008814b1366))) (q (q (w 0x80416982e50bde 0x13c4231821305a2 0x12c07c818d09fe 0x8e07c8463024a) (w 0x4410f85450b51 0xb441008209024a 0x12c278818d08c6 0x143c2c0812a80eb)) (q (w 0x82c031822106b6 0x2f640b780970406 0x2e403a804f0576 0x8c11d80090182) (w 0x13c427f84f709fa 0x3ec025835103be 0x42421e4009804a 0xbe41418111060e)))))) (q (q (q (q (q (w 0x16742d985d1059a 0x23dc31b863517c2 0x17bc0128009057a 0x2602582e503be) (w 0x1f6a011c4ab10b9 0x214a025c7cf0c2e 0x2432a40238046 0x1aec38a404f8bde)) (q (w 0xe9c04c8bca80c7 0x1d628089e90786 0x14bc2be8373158d 0x266347888c812f) (w 0x2b6205ccb4d0eb5 0x2e6405c40c188da 0x3ee01280aa81f3 0xf54246838b01c1))) (q (q (w 0x42605c8b4d01f2 0x3e41ea84fb03ed 0x4240b480b881f3 0x187c43940b981f2) (w 0x27e207cc0b9105a 0x17dc1434109832e 0xdac1e781ae8223 0x4be1d284988257)) (q (w 0xa720a5c3410725 0x1f5a0b1c2a10796 0x37434341af89ea 0x6bc50585cd057a) (w 0xfc206ec0250a36 0x1e1a0efc29d0b6a 0x2af2101c7d90896 0x94e0b38235834e)))) (q (q (q (w 0xa7613b80250f4d 0xad62d489c70afd 0xade0cd81a31521 0x2a0a162c32b0f01) (w 0x178c1208775024a 0xeb422a82c4824b 0x1dac092865108be 0x167c32c8761004a)) (q (w 0x1de425c81550c2a 0x4960c68765033e 0x1c2400b866100e1 0x48c37f86d30726) (w 0x167c528838f024e 0x154c37340718682 0x78c15282210efe 0x12642b9862b023e))) (q (q (w 0x1c04379871b0e96 0xd0430a859f0dfe 0x11245ba8774858b 0x16ac2c282c502da) (w 0x67c3b08071075a 0xb1c12b82c30eda 0x943b581250066 0x12e432c87670ede)) (q (w 0x8c2038c18d0ef2 0x96412d8629048a 0x197435f801907f6 0xedc36d86dd0d3a) (w 0x29cc29584dd06c2 0x52c1cb83ad062a 0x2145dc80d300ca 0x1dbc28281a709ea))))) (q (q (q (q (w 0x120431087670ef6 0xa14012876b0682 0x143435386d90e62 0x126408f85130e96) (w 0x167c30a85150df6 0x1c60388abc8033 0x1d9409381230032 0x167c28a86fb0932)) (q (w 0x6625781550c2a 0x1dac2f1804f0ee9 0x640d28278824b 0x94310877f024a) (w 0x9e200cc07104a6 0x16b42c285210ac2 0x1940a583ad0b56 0x7437c86d70442))) (q (q (w 0x4a40f181e70932 0x643b68033068e 0x12bc1a0859f0c42 0x23041bd832a8033) (w 0x496223861080e3 0xcba0aac5ed16b1 0x18420e0c6750382 0x27e2118c3b3032a)) (q (w 0x8609b84fb0042 0x2092122c6ef084d 0x196410d40b38166 0xee4294425b8cb6) (w 0x3bc36842c38a56 0x13c05540ef81ea 0x3d612682410bc6 0x2b12162c0e70431)))) (q (q (q (w 0x16b417c832501e6 0x2aec4758a7b0012 0x3ce2b0896b00e2 0x5ec0bc86a10449) (w 0x1fca0bcc1fb0caa 0x143a112cabd14da 0x14d402142cb9692 0x10142e188150bda)) (q (w 0x48c50383f50196 0xa8c17e8a1716c6 0x2044380841d0892 0x1e9c068878b0fbe) (w 0xe541ba83430676 0x1b4c163806b0ce2 0x66c4b9838f0dfe 0xe0c0c6863f0902))) (q (q (w 0x68c12b83b30c9a 0x8940d38b8b005e 0x32e012862102ce 0x32c178cb750155) (w 0x2aa065c02502ce 0x59c01280cb0d26 0x161c5a287fa860f 0xd8402d836f0b0a)) (q (w 0xcfc5288127142e 0x8541a282fd0ffa 0x1e243d283070546 0x32c3f487f90fba) (w 0x1bfc38286d30dd2 0x25cc12b83b3071e 0x69c0cd81a31716 0x12040688225031a)))))))) (q (q (q (q (q (q (q (w 0xe0c31081670c7e 0x24fa065c025005e 0x170c312858503e2 0x1c041eb874b1136) (w 0x112406b816d0232 0x602068c63f0322 0x89604380e30646 0x95e01982630f19)) (q (w 0x17b40b381791579 0x200c068825682f3 0x59c019861702f2 0x34625580cb004a) (w 0x64422480d70231 0xabc0a682a08233 0x34424d8abd03f6 0x2aa068c0cb02ce))) (q (q (w 0x34601280d10e1e 0x2af40cd81790f71 0x71c24d414d82ce 0x34606880cb029a) (w 0x171a0a6c4ff1705 0x59c55e83f302e6 0x209427a8b4e82f3 0x34401980cb02f2)) (q (w 0x69c40e40d182ce 0x1eb45b9417982ce 0x16a40c681a3040a 0x9401783830cda) (w 0x5e441284ab0ac2 0xcc06880cb02ce 0x1ea415f830282f3 0x66c0cf82a5104a)))) (q (q (q (w 0xb4c166818d034e 0xcf20e3c1670066 0x1e342d482770aba 0x67c3b68585104a) (w 0xb4c47081c7034e 0x20b4012880302ce 0xa0a0e3c03302f2 0x940bc81c702fe)) (q (w 0x5fe5ba850882f3 0xbc1a1812714a1 0x262c06b82f0824f 0x68c440877d0876) (w 0x71e0b38025157a 0x95e0bc87c10195 0x35c0c584ff0155 0x19412b426381a6))) (q (q (w 0x49c0e3814b04af 0x19fc068802f0c9a 0xb9c37f86d30e16 0xa860bc8abd031a) (w 0x34401780190ef9 0x59c0bc8abd0346 0xa8412b86708033 0x193417386ff0da6)) (q (w 0x641d980d10706 0x5e455e818d005e 0x1bdc0774257804a 0xf5c21b84390bd2) (w 0x12641bb82fb023e 0x5fc27f83410e12 0x110c22a84490156 0x1b4c0cf81a7005e))))) (q (q (q (q (w 0x18fc1c786ff0de6 0x3be0128abd031a 0x197433282ab0191 0x28ac1ae8123002e) (w 0xba419d805b14a2 0x1a14093864d04ae 0x63431f838f0e16 0xbc00c83b301de)) (q (w 0x2af40d3819b12e6 0x32c06881790902 0x32630b862102ce 0x6fc0e182610fc9) (w 0xb5c384884082ff 0x1c6c0bf80c9037f 0xecc1c786ff0da6 0x344017863f0032))) (q (q (w 0x69c0cd8973031a 0x18840b38179157a 0xfc3db40c98902 0xfe3d187ab0ec6) (w 0xa4c1318273020d 0x5c08f81230002 0x1c240a5849900ca 0x5e0e2802f0c9a)) (q (w 0xd74091c0650f81 0x5c40981c70676 0x49c01881c5041e 0x19fc01981a3007e) (w 0x1bfc37986d30e16 0x25cc01783b3071e 0x12040b381a70336 0x9455e818d0c7e)))) (q (q (q (w 0x3bc37f86d3037e 0x6406483b3071e 0x18fc0198617007e 0x63406880cb005e) (w 0x69c0cd89730346 0x18840b38179157a 0x20fc3d840178902 0x5c0b38abd034e)) (q (w 0xcb200bc0cb02f2 0x1e643b087850246 0x34406580170f2e 0x67c0d1819b034e) (w 0x5e0b38179157a 0xa0c0cf81a902c5 0x24c41578221073a 0x120401281ed157a))) (q (q (w 0xc622a827a8033 0x4ba01fc41d130d 0x1bc12080d90132 0x172410b40c990e2) (w 0x90442c809b0b46 0x6640a686cc8197 0x50436640d1943a 0x21c04086cc81df)) (q (w 0xfcc18b88848247 0x47c0a4817310e2 0xcc415825310f6 0x68c3bf819b0f72) (w 0xb1c3fe81671276 0x462093c025102a 0x8dc5c2886707ae 0x5c25c887109f6)))))) (q (q (q (q (q (w 0x49c5668933111a 0x21ec3cd87b90e5e 0x94c0cf819b0ffa 0x9440a893b058e) (w 0xbc1c180331056 0x7b4415411982ce 0xce4189412f8066 0x5c25c84e710e2)) (q (w 0x27cc110888d00ca 0x21ec3dc877f025e 0x94c0cd81a3018a 0x18fc012893b031a) (w 0xcc415802f0c9a 0xbe093811902ce 0x1ff416380251029 0xabc199402f805e))) (q (q (w 0xf8c2298248818b 0x16841568749106e 0x1dfc08d88850922 0x66c0d1879b0f72) (w 0x9044418845033e 0x1bc25d87fd005e 0x223443d88710956 0x218c42c411993e6)) (q (w 0x219c008850113b2 0x21c408c8b23030a 0x1ff40178241018a 0x21443d89f3111a) (w 0x276411840c58282 0x2164433877f0b46 0x13fc0d1879b00de 0x60400884fb0a02)))) (q (q (q (w 0x1ff401782410316 0x466042887b0976 0xac43cd81910f71 0x63408b82d10022) (w 0x2f4042887b018a 0x316012823f0282 0x117c1f189d91311 0x21ec25d802f0482)) (q (w 0x19542f382828237 0x2dac05e811902f6 0xb440cf829b004a 0x222a05ec0c5052e) (w 0x19544c385e7090a 0x205401780cb0a02 0x2f416640cb804a 0x2f63eb80c5052e))) (q (q (w 0x222a062c2771115 0x2f43a64119952a 0x4be0cf8abc824f 0x4d43dc414d8fae) (w 0xa6444641358322 0x58e25684b910e2 0x68c03e801f0145 0x3bc14f401f9422)) (q (w 0x168444281ff0eaa 0x28c08d86548147 0x1c9c17640a38a02 0xbec14f811f02e6) (w 0x1bcc4ec80d714c2 0xeb41c786ff04ea 0x69c43d81630146 0x205412087d70a02))))) (q (q (q (q (w 0x21c4037879b004a 0x6343fe80bd029a 0x1f5a051c2af0f72 0x2af4051811b8336) (w 0x4d609a87d68147 0x45c09a81af10f5 0x295c44641358f36 0x52c25284ab110a)) (q (w 0x168c04d8267071e 0x8d443d88e510b2 0x1b6446c81350fae 0x28c42c85a30a2a) (w 0xbc120806f10e2 0x28e0a680bd0ffa 0x1f5a05ec7131119 0x28e05181270292))) (q (q (w 0x12ec43d871301b1 0x1ef407240a38146 0x12ec43d80d9108e 0x1614252841a81cb) (w 0xb4415286af0d1a 0x4a43eb81a70242 0x21c41a088470f72 0x39442c81a503ce)) (q (w 0x21ec06c80dd1386 0x2bd2072c82b0976 0x1bac2a088bf057a 0x2214090c58d0caa) (w 0x1ff442381a501ca 0x12ec43d80d901ba 0x2ee43eb40e58146 0x13cc5f84127823e)))) (q (q (q (w 0x96209ac3c1118e 0xb4c152826f0382 0x53628686a705a2 0x1b1a0b1c7bd06f9) (w 0x168c42c817f8782 0x5fa0c0c7fd0f7a 0xc8c473417f8f7a 0x5fc0a680d3010a)) (q (w 0x58c3dc81290302 0x220c42287bd0fae 0x9440a802f0482 0x394438806f1056) (w 0xf720b1c7fd0146 0x19dc36f865d01b6 0x18a41fd833b00ba 0x26421a849302b6))) (q (q (w 0xcbc0f282bd111a 0x54405382d1054a 0x34c04288bd009a 0x9440a88450fce) (w 0x145434181b90126 0xbc2d185130e96 0x1ee4094824100de 0x13d408b88711056)) (q (w 0x9044418845029a 0x1bc0128815005e 0x1ee409485a30372 0x1763eb88711056) (w 0x1f5c042860f1179 0x21140a6408581a6 0x6e401288151106 0xbc12085a3010a))))))) (q (q (q (q (q (q (w 0x7bc0958456810b 0x49c3eb807709ea 0x94423805d010a 0x1760dc806f1056) (w 0x21645e580450081 0x211c0b181b900ba 0x10607280a30ffa 0x168444285911389)) (q (w 0x1764648866808b 0x15042d383bf174d 0x2d3432a86eb0b1a 0x1ff442385a1110a) (w 0x1ee40cd814c810b 0x97c21384ad0906 0x21145a6888b088e 0x45c01288151106))) (q (q (w 0x145446c86ef0a02 0x1e6a053c02f0482 0x205405380d7054e 0x20ac3fe8085004a) (w 0x394438806f0146 0x1f5c280804110f6 0x67c47f408590b2 0x90438689d9088e)) (q (w 0x157a053c87b005e 0x73c18c81d100c6 0x281410a82590062 0x19fc22380d704ee) (w 0x1bfc374870b0d4e 0x19b2031c4ab04be 0xb4c13786030aba 0x224c031879b033e)))) (q (q (q (w 0x222c223825f0e06 0x29c022877f152a 0x904042888d0956 0x9440a87fd005e) (w 0x10443d80e510e2 0x21643eb8501022e 0x21643eb850100ba 0x117c1d88100808b)) (q (w 0x220c25687530e22 0x145446c84690df6 0x2232031c02f0482 0x129425588850d7a) (w 0x99c04d86510296 0x1b641c1819b01a2 0xbc12085a30a2a 0x532042c4ff022e))) (q (q (w 0x18c13380af0346 0x1ee409487530e22 0x211427f8117010a 0xe0c01288151106) (w 0x9042d185150df6 0x2d4a031c867005e 0x1b640a68393025a 0x21619f85a30a2a)) (q (w 0xe3450b84a90799 0xbf417f808500da 0x276406b8215068a 0x63408b89ef0f36) (w 0x205444188450fce 0x145446c86ef004a 0x18c01782410b46 0x10443d80450fae))))) (q (q (q (q (w 0x20ac037887101ca 0x212036c7fd0146 0xbfc256838d056e 0xd1422f8611088a) (w 0x1e6c4ec80d7042a 0x205444188450fce 0x14543778383004a 0x18c2d1802f0482)) (q (w 0x29c44682a710f6 0x168c3eb806300da 0x394020887b008a 0x20ac3fe806f10e2) (w 0x3340c140418146 0x24409c8051008e 0x42409b802100ee 0x23dc44684b90f72))) (q (q (w 0x129402084fb144e 0x8415d805e808b 0x23dc4464021908e 0x250c01087b9106e) (w 0x184402289d910ce 0x45c28283830ca2 0x1ff42d1804109f6 0x8601784bb0482)) (q (w 0x81c01a8a270d99 0x99c2eb82d111f2 0xe0c0208021075a 0x26240b8843e8043) (w 0x129417d849f10ce 0xce422189d908aa 0xca41188651072a 0x1dfc133809b0f36)))) (q (q (q (w 0x1b6401081a3033e 0xe0c01782410a2a 0x12ec28287fd0b46 0x8602084fb022e) (w 0x5ac3ad80b908f9 0x1f5c0518021006b 0x9a44ea891c8043 0x211c0db804589de)) (q (w 0x1460128456808f 0x104010887b008e 0x12f411389d4808f 0x211c02384ef17b6) (w 0x1ef4020802110f6 0xd4a010c02110f6 0x2243668143077e 0x153432f80f713ea))) (q (q (w 0x21644e684cf0be6 0x11e07f80410042 0x222c26983fb07bd 0x179c4ec83450dc2) (w 0x73c03389870002 0x1a6c10b822d049e 0x205442287e70196 0x79c04980ff004a)) (q (w 0x19bc28886ed1056 0x168443d84bb0a2e 0x9040b5802f110a 0x9dc04a81068003) (w 0x276406b888b0d6a 0x19f407f89870bce 0xbc43d84bb0a22 0x9440a80010482)))))) (q (q (q (q (q (w 0x22142d0816b0902 0x69c5f885628003 0x211c32a80010782 0x1f5c02384f9022e) (w 0x1ff4051802110b2 0xf1400f40018082 0x1dfc07f802110b2 0x1c1a000c7d70002)) (q (w 0xfac51386cd028e 0x1e6c02087d709f2 0x7e01088590002 0x1e6c00f819f0fad) (w 0x24bc26f40018002 0x7c0998928803f 0x7e0008197168e 0x1952010c2af11d1))) (q (q (w 0x1cbc3eb40418a9e 0x2ec01040478002 0x442380470d9a 0x844cb80008043) (w 0x11e13b82588043 0x17e25d80d910f5 0x18e43384f71191 0x2e6a033c92f0fad)) (q (w 0x1a5c39540418082 0x16c2b581eb0b12 0xf60ad862b007a 0x12e443d83c11325) (w 0x404687b9111a 0x1d2c01e405b8a02 0x2304062825880db 0x15dc38585850d4e)))) (q (q (q (w 0x22340178241071e 0x35c3ab407780be 0x264c1d6807701a6 0x88c0e58025102a) (w 0x21ec3cd805b0002 0x20ac0d3819f0446 0x404687b9031a 0x14f202dc7d70a02)) (q (w 0x18ac1d883af07fa 0x1d241c782c10c52 0x99a042c4b90dfe 0x115410640898346) (w 0x222a048c24104ee 0x1c0c44980911182 0x18ac2c28089071e 0x1ee443d84b9031a))) (q (q (w 0x1154195888a8113 0x23641c782c1075a 0x75440a80890ea2 0x12e40c680010446) (w 0x67c3cd87b910f6 0x592048c7b90552 0x2243cd40938896 0x1d2c012819f102a)) (q (w 0x1ec133838f0e02 0x1ef443d80910972 0x1ee415487d700b6 0x22340c6882b0002) (w 0x1a52044c75b00be 0xa440f981eb015a 0x16a446082ce8123 0x69c169826f0b22))))) (q (q (q (q (w 0x1f5c310805f0482 0x188402f832f047a 0xa4435688930482 0x6dc16140958c32) (w 0x6c4044409b89e6 0x29e2798a9a8147 0x2b6000808d0fad 0x2b41e084f30ae9)) (q (w 0x188414280a3014e 0x22ec0338114814f 0x260400d8283082e 0x18ac2c285ab13ba) (w 0x17c42384a50bb2 0x416980250c42 0x19c0d7852880cf 0x29c11e80950886))) (q (q (w 0xa4419786a90e92 0x28c02f86190482 0x28c5f782850c42 0x222033c621050a) (w 0x26141c740958236 0xdf43dc84b90412 0x1ac446c809505a2 0x17c30c82850522)) (q (w 0x19e033887b0c42 0x1f5a031c06310e1 0xa9415487b90e2e 0x15244e6406780ce) (w 0x12cc2d6895f047a 0x39c16440958002 0x111c22a88670f36 0x14044c983ad02c2)))) (q (q (q (w 0x8f405682230fae 0x11f4051c8d90002 0x482053cb4d1116 0x2be5a680dd108e) (w 0x8f405683c10375 0x21ec06e8001015e 0x223414886b1014e 0x91c18540a780ce)) (q (w 0x222c223808b10ce 0x211c0568b4d0442 0x22aa057c4430002 0x35c43340bb92f2) (w 0x15743cd825904ba 0x88c301819f0396 0x90405680af0fae 0x9440a82d1005e))) (q (q (w 0x1d0429b82cd04de 0xf0443d80a30d4a 0x2ec5a6888b047a 0x29c15285670002) (w 0x2f2051c067111a 0x164415a406780ce 0x411e80a783e2 0x8841d08582815b)) (q (w 0xcac2b083a8815f 0x41288537017b 0x13fc27d85010ca6 0x64c0e640c58fae) (w 0x1f5c27a887b031a 0x2b4092888a8197 0xbc12080cb018a 0x13fc43384fb00de))))))))) (q (q (q (q (q (q (q (q (w 0x140442c83b30976 0x1be3eb84f510f6 0x1f5c03d81a31235 0x1be000806f0efe) (w 0x90430884470231 0x12ec0378117005e 0x2f8c02ec06f00ba 0x3161cc805c815b)) (q (w 0x6cc0d6867b07c5 0x14140378117005e 0x223431180ad1116 0xeb42d58267018a) (w 0x1ecc3eb40ad80ba 0x1741d680ad0b5a 0xabc45b405d8002 0x5ac4238035015b))) (q (q (w 0x12ca01ac05d0002 0x66c144405d8176 0x17cc1f280fc8177 0x25432a834b077e) (w 0x24f4144887100b6 0xa14033811f0252 0x78c0378117108e 0x16e3dc8001122e)) (q (w 0x8439780ef1279 0x47c05d40958002 0x254415806700b6 0x78c111808b03aa) (w 0x45c0008917011a 0x2de202dc03500de 0x18a04ac6550a92 0x222c13b86a30062)))) (q (q (q (w 0xbc120855d0ac2 0x72c25d806f022e 0x26b44d24063911a 0x261c06b813f069e) (w 0x2a5432a88c914de 0x1ec033812910e2 0x90410f822303c6 0x141403781170002)) (q (w 0x1ee411e879b0976 0x16c012881508f2 0x18c33640bb806a 0x11e405d80950112) (w 0xd411e879b00de 0x16c0128815050a 0x244342805880c7 0x1bcc06a870b1442))) (q (q (w 0x21403b838f0d52 0x1ee443880990552 0x99c0988143111a 0x2a9c0e580950efe) (w 0x28c0f1821f1766 0x9440a8063023e 0x83c42388450fce 0x12ec03781170002)) (q (w 0x167c11e879b0c86 0x18e01a805b10b2 0x8f403180ad1055 0xd4000884700b6) (w 0x1bc010821900b7 0xac1aa823c8043 0x48c36681fb0446 0x840a48141154e))))) (q (q (q (q (w 0x1bc00088470e5e 0x78c0514021806a 0x45c000823d122e 0xd432184bb00de) (w 0x19a031c0211056 0x20ac08b891703c6 0x47c03780010042 0x1c04342806c80ef)) (q (w 0x264154838f0e16 0x2a9c04a8143111a 0x99c05181e3043e 0x4f43bf806300ee) (w 0x211c08f8965125e 0x12ec08b8001041e 0x7c3dc80350c86 0x84415806f00b6))) (q (q (w 0x37c044818480db 0x88410f8123012a 0x1de037801f0002 0x224262858d1349) (w 0x4a409e818510e2 0x78c0fe8067125e 0x141408b800100ee 0x1bc02d801f0f72)) (q (w 0x19e03680211056 0x245c49e81fd125d 0x1b402d800100ce 0x21c402b8aa480cf) (w 0x23449e8129125e 0x19c11e8063122e 0x1ee4010882b00da 0x4423805b003e)))) (q (q (q (w 0x7e3eb803500de 0x1bc0f88041043d 0x80410f40218002 0x7c43d81a705a2) (w 0x28fc06440358002 0x9640698185023e 0x216411e850d0d4e 0xaec47b891700be)) (q (w 0xd40e581d70402 0x69c16882d304de 0x40178241108e 0x84442816b00de) (w 0x9440a801f10f6 0x6dc48140018fae 0x862ef8124803f 0x1a1a017ca830001))) (q (q (w 0x201ac025161e 0x12a448c404182aa 0x2d343ce405b894e 0x17e32c879f0cb6) (w 0x94141819f0f91 0x1ec417282e304fa 0x18e15982cd05a2 0x19e17282e1136d)) (q (w 0x1e5a031c0630001 0xacc5a1405f80be 0x1be5a68a7c80db 0xba036c02500da) (w 0x1bc031806d0022 0x14040174063804a 0x14040d1896e80df 0x21606e802e80ef)))))) (q (q (q (q (q (w 0x21e2034cb4d00d1 0x21e2044c25b034a 0x195c13f825b010a 0x22610780891336) (w 0x222432b81a5110d 0x96c43c808900c6 0x209432c827e8113 0x2240f3820f00d2)) (q (w 0x2460d2831e80d3 0x25642786571095 0x24204cc0ed10b9 0x2240f38085157a) (w 0x24455e80688123 0x1f1403682b88123 0x79c04881a7034a 0x13c000406d8112))) (q (q (w 0x1a4031840c809f 0x289434c408980da 0x3a403481e30002 0x2245a6806d0122) (w 0x1b612d887880d3 0x9440786591031 0x206432b88168113 0xf2423983348123)) (q (w 0x9404840a3960e 0x2b64b6840c8123 0x15c205dc5610819 0x1b431e863912fa) (w 0xbe45e6842880db 0x72c2ac8a0905f6 0x35c35386ed04b2 0x9bc02f87250e3e)))) (q (q (q (w 0xb34055819f00da 0x19b42d6853100e2 0x453c896b01e6 0x83c012863f0c76) (w 0x2b4044840d00d2 0x3a420685e70176 0x115a036c1a500bf 0x1eec1a38243008a)) (q (w 0x1a401280990576 0x17c157831f012a 0x4d40368657110e 0x1c6036809500be) (w 0x1c4044c1a70571 0xe4a038c05f00da 0xd04148806b0d56 0x90c1b483ad129a))) (q (q (w 0x18e422b80450d8e 0x22404a80250c7a 0x1c444482bb063e 0x1a4157806d04f2) (w 0x2f22034c2a500be 0x1a602f80690412 0xb340db81a50505 0x1a402f802505a2)) (q (w 0x1a62e0800080bf 0x940bb813b11ed 0x196c425406b969a 0x17b4000406d907e) (w 0x2f9c2cc805e80e3 0x17c5a682bd00da 0xb340db82828113 0x2a0a04cc02505a2))))) (q (q (q (q (w 0x402f808901ba 0x22628f8b0100bf 0x2b602f853511f5 0x427984ef0112) (w 0xf1c2c780968113 0x13cc2778443015a 0x27204bc05f0a6a 0x109c05683d705ee)) (q (w 0x13c4055863b0de2 0x13bc27980dd004a 0x1a9c14540bb80be 0x2ea062c63f0c76) (w 0x37404880c5012e 0x11dc10082d08123 0x2440e581590006 0x13c447186530a6a))) (q (q (w 0x13bc27984f5004a 0x40d2808900be 0x2b5c0004089805e 0x25e1eb82448123) (w 0x2ee2b488690129 0x2062c7190001 0x6e44b040c9927e 0x25ec00040cb87a6)) (q (w 0x3460db891c819b 0x2240db851d0d8d 0xf1c056800081ab 0x26c06880d50a5e) (w 0x2ec04481b7008a 0xf04062409b80be 0x6dc022809b0b56 0x1644044805f0176)))) (q (q (q (w 0x17a044c1a500be 0xaf402e409b9132 0x22404d840d00be 0x17e0368be680bb) (w 0x2036ca7f0001 0x166402f40898392 0x17e15e8b4d0132 0x3a04cc40b0001)) (q (w 0xcdc08e8af701be 0x2d1c022874509ba 0x14406880cb0356 0x25415c81a709ea) (w 0x18fc02e801d081a 0x25640e800f80be 0x3a40bd8a95001d 0x741108095034a))) (q (q (w 0x3c02f863f00ba 0x2e12007c00f178e 0x14d4544405d89f6 0x1e6430a879e80bf) (w 0x2d3427d8300812b 0x26c5a682708137 0x228423183888137 0x20ba056c4630b2a)) (q (w 0x63423a40bb82f2 0x1fc28140ad815a 0xabc0ef407f8022 0x32e27784f303ea) (w 0x2772068c51f1579 0x2a643298025001a 0x1e8206ac00101a2 0x194c00083e717a6))))))) (q (q (q (q (q (q (w 0x13bc3e780dd0fb6 0x13d406a89230f8a 0x206ac00f09e2 0x13d406a80d988de) (w 0x2068c0d109e6 0x16fc00040d58b76 0x3a629a800081cb 0x5b2076c00f02c1)) (q (w 0x3c30140ef801e 0x3f61f7800081ef 0xf32080c00f071d 0x173c0004109801e) (w 0x45e11c8000822b 0x117a08cc00f1425 0x27ec000411b801e 0x48e007847e8243))) (q (q (w 0x204ec09d0001 0x3c244412591d6 0x4ae00784d2824f 0x1442096c00f0a19) (w 0x3c2894131801e 0x4d600785148267 0x209bc4db0001 0x7a400041398982)) (q (w 0x10e02180008277 0x209fc5d30001 0x3c3084141967e 0x5360078ab68297) (w 0x20aac00f0925 0x3c328415b9672 0x58e5d4800082c3 0x15b20b2c00f0e71)))) (q (q (q (w 0x2f3c000416b801e 0x5c65f5800082db 0x14ea0bbc00f0ea5 0x3c1b14179801e) (w 0x606007844482ff 0x1eba0c1c00f0775 0x3c1af4197801e 0x2e00580008333)) (q (w 0x20d1c00f0869 0x994000400d801a 0x400783e6834f 0x6ae007841e8353) (w 0x97a0d6c9d30001 0x5a400041af801e 0x26004800082d3 0xf2018c00f0061))) (q (q (w 0x3cc000403d801e 0x6c6007823081e7 0x2007c00f0041 0x17c000402182b2) (w 0x566564800080bf 0x682000c0cb0001 0x266443e40cb89ea 0x203400b88188343)) (q (w 0x12bc4b181348373 0xa420ddc59f002e 0x4a425782a902d6 0x168400e416b8c32) (w 0x5c3fa41bf8c9a 0x208a00bc801003a 0xc9a05dc0330176 0x241a0bec50102fa))))) (q (q (q (q (w 0x6740e0ca270bae 0x1f0c331878b0ed6 0x71603188188387 0x71e14088e10f85) (w 0x22ba00ac015101d 0xbdc0c6880709ea 0xa5400841c98f86 0x73e10e8b8e839b)) (q (w 0x203c0c9876b0f86 0x6a20e8c7a70392 0x2e3c4878533007e 0x27c440c81c705a6) (w 0x7340ce81c1101a 0x1e2c0c9876b0f86 0x7560c6880f0322 0x64c3b581dd03a1))) (q (q (w 0x201c17b81c9101e 0x1bfc08441c98f4e 0x6343f9812703aa 0x27c440c880f0972) (w 0xf1455c87e883a3 0x2e3c10081d11766 0x7044068617075a 0x27c440c818d033a)) (q (w 0x5420e7c7a7039e 0x11940d388cf00e6 0x22cc45882af1196 0x7040e781c7171e) (w 0x63440381b5033a 0x13d40e641a78392 0x520d3c18d034e 0x1e9c0d3878b0322)))) (q (q (q (w 0x203c23880ca802b 0x1dac0c781930f16 0x7243d38807002a 0x12040e140158f86) (w 0x203c26c81910326 0x1e9c00a89f1031a 0x201c1e9801e8197 0x44c05241a789ea)) (q (w 0xde41c08a6505a6 0x32c00a818d034e 0x2c051847a814b 0xbdc25e838100ea) (w 0x544f8818d100e 0x2e05280cb09ea 0x13d440383d30519 0xa0c0c6800b0196))) (q (q (w 0x2e052818d05a6 0xcc401b801b08b9 0x11cc140852d016a 0x244409403789ea) (w 0x224446388090376 0xdc4e788b3100e 0x2064565811f031a 0x51c406805500a6)) (q (w 0x63c3c58b5f12ce 0x32c5dc800b0ed6 0x14e3d3801513e2 0x20240dd80c51025) (w 0x7c296817d06fe 0x2b2c0a3880d00a6 0x2ee44598967023e 0x206440389cf16be)))))) (q (q (q (q (q (w 0x1e2c01b84f513e2 0x32c005876b031e 0x14e0c687a7002a 0x34c21381570851) (w 0x20c04088e71012 0x1f7c40880030076 0x126409d88128077 0x1d61bf8373094a)) (q (w 0xfac203813b0881 0x47c03a880911aa 0x19cc01d89670432 0x4d409686ef0df6) (w 0x249440680ab0c2e 0xdfc221802d08c2 0x14b41b084bd06e6 0x20643f98807003e))) (q (q (w 0x63c3c584f513e2 0x54065800b0ed6 0x7e029818d0f4e 0xe541b382fd0a79) (w 0x19cc0cb816b02aa 0x200c3a486d90df6 0x2af40938135025a 0x20c46b88090b46)) (q (w 0x2bdc4b380df01c6 0x120430b89e307ea 0x27c440c87f3100a 0x6c1d68065094a) (w 0x7c448805309ea 0xdc45980ab100e 0x2c3b5818f0f16 0x6343d380150196)))) (q (q (q (w 0xb4022880c805b 0x1e2c403818d0196 0x1e9c005876b031e 0x39c05b88ce805b) (w 0x224400d802d083a 0x63c3c58053003e 0x201c27a800b0ed6 0x32c3d38015031a)) (q (w 0x392005c4630f86 0x34436340158452 0x12ac30b81608037 0xb65d1890c803f) (w 0xb403180710019 0xb62cc8a9d049a 0x135a01bcaef13ed 0x2f9c17785ab0a46))) (q (q (w 0x166431b8633082a 0xb401dc2bd11ee 0xe243e8402d80d6 0x1edc0c9877c808b) (w 0x562e1801480a7 0x163409c803705f1 0xde074868b00e2 0x6e2035cb9b1641)) (q (w 0x9444a74075858e 0x29612889468147 0x2c205ac15f10a9 0x5144ef40b78656) (w 0x3960df8b1a8197 0xe1a089c42b0269 0x1bec3a4867302d6 0x4e609a8127025a))))) (q (q (q (q (w 0x25dc30584b5129e 0x3d40198879107e 0x1ed417b8025101e 0x5ac044886c828b) (w 0x14c417d814c828f 0x98404980d704ee 0x2ac42a879714de 0x13c280801110da)) (q (w 0x21f4038802f0112 0x3d40a3887f169a 0x740f38025101e 0x35c02341478066) (w 0x1bbc0a38878808f 0x49c3a481350df6 0x4cc38e812d0ce6 0x203c07a803312e2))) (q (q (w 0x11e43da4147804a 0x26920a3c14702ab 0x824046807b028a 0x51c16889531366) (w 0x3d40198138828b 0x245a09cc025101e 0x21fc09c894f178e 0x21e44bb802d0506)) (q (w 0x67c0a38025101e 0x209423c87b5028a 0x253c09c41459346 0x25dc100887f122e) (w 0x1ed40a282cd057a 0x268c43c814708f2 0x51655e8139904a 0x51e09c81ed122d)))) (q (q (q (w 0x17427d80270315 0x64397886d0292 0x9e0a381390446 0x6443680fd00b9) (w 0x21c0b988ef0272 0x51c0a280270102 0x21e40df80278fa2 0xe1406d842880bb)) (q (w 0xec40d182ed067e 0x4d437d86ef0a16 0x1c42ac40818bc6 0x60c0e582fb0aba) (w 0x1e1c13b80470126 0x4d4377812d0d4e 0x1cca043c1670bc2 0x21a025c04b00c6))) (q (q (w 0x21e2fc87cd0406 0x1f1c01789ef14f9 0x18540d581e71036 0xb1c12682dd05b2) (w 0x83c0df85e10bf2 0x36c3d887ec81b7 0x36e16a8063109a 0x5d42f187e10225)) (q (w 0x1a6455e80c1106a 0xb1c102859b0012 0x202c3f681bf1182 0x15844268615005e) (w 0x36c42485e7169a 0x30616d82d505ae 0x143c0df81e70355 0x15a426482dd05b2)))))))) (q (q (q (q (q (q (w 0x20c206dc81b0066 0x1942d58397073e 0x78c2b782210b0a 0x4cc0d586d90e3a) (w 0xb7416c82d7026a 0x14043e340658ad2 0x1324032859f1062 0x3d406d80330ad2)) (q (w 0x19601780c11036 0x30603281591081 0x1fb442685a31405 0x20f441c8b9b021e) (w 0x140427a84fb1062 0x206c01980f5005e 0xb6c16c80e90182 0x1963e380651082))) (q (q (w 0x19603280251009 0x21fa060c1b308e9 0x48459040db80c6 0xb8c16f823300ce) (w 0x1e03882e5000e 0x1d7a033c0010475 0x19c02182f706b6 0x250432a800902da)) (q (w 0x1040ec80e900e2 0x1aa001c003000a 0x9400180e900e2 0x1060748a288007) (w 0xc32033c14f06e1 0xd3417c406b885e 0x33207ec2df060a 0x35404e8a4f0c0e)))) (q (q (q (w 0xc074807100d6 0x9ac11d406b810a 0x1401580290c12 0xc44066800100d2) (w 0x293c2938043061a 0x1ac00180e900e2 0x274396815a8003 0x2b1c06282f30002)) (q (w 0x3a4038806701fa 0x15c042800305be 0x2b1a000c0410276 0xbdc09f81371392) (w 0x607480710002 0x104000857b0ebd 0x94482400181d2 0xb440d9808e8007))) (q (q (w 0x884104835903ae 0x7c40648091043e 0x13e427782830022 0x140a002c02509f6) (w 0x1f404f40298012 0x3a40f880ae8057 0x2424173880e8083 0x295202bc0ab0bc6)) (q (w 0x19e03284a9094e 0x15940fa8b3505f1 0x194c0a08a81022a 0x3a4138406981d2) (w 0x1ae13883d51586 0xbc03ec4fb0fb5 0xb4401406b80d6 0x2ea019c0250066))))) (q (q (q (q (w 0xce0b380330112 0xabc2d28175005d 0xce0b38033157a 0xcc0448075002d) (w 0xb2a00bc167004a 0x5c012803300c6 0xce27780ce802f 0x13ec03ac4f901b1)) (q (w 0x84c088800f010b 0x132c01984ef09f6 0x2eec00b84f701f6 0x1204579803309f6) (w 0x23e2408af2801f 0x84c5dd889f0201 0x23c01984ef09f6 0x4042528168811f))) (q (q (w 0xcc27784fb0426 0x23c1cc808f001e 0x241406c81268067 0x13dc27d84f9004a) (w 0xcc37f80b9002e 0x1124076400f801e 0x2a5424b80908067 0x24600b8254811f)) (q (w 0x1c3204ec0170235 0x5c091409f802e 0x2ee00b8126815f 0x4c2062c0170255) (w 0x5c09940c9802e 0x3b600b813481ab 0x7207ec0650d89 0x5c0a5401d802e)))) (q (q (q (w 0x44600b814c8203 0x14f2089c01702c1 0x5c0bf411580ca 0x48600b81828237) (w 0x20da091c0170755 0x5c1da4127802e 0x4b600b81b08257 0x7a02dc06500b5)) (q (w 0x5c023401f802e 0x5e00b8080808f 0x2ba032c2290121 0x3ca00ac0c5002a) (w 0x177c049403f807e 0x11e2ef80468103 0x82049c5df0219 0xe0c051402180e2))) (q (q (w 0x1e8409387da80e3 0x2f8c08040a38fa2 0x6341be8594818b 0x4360c6845681e7) (w 0x23603d808d0ee5 0xe2079c0ff01e5 0x634079807b03ae 0x1ec111403981fe)) (q (w 0x654046822280f7 0x14943be408d8072 0xe403d808d0b3e 0x2f640224039832a) (w 0x141401c807b851e 0x81c168403981fe 0x6341be8669078a 0xe400e85a301fe)))))) (q (q (w 0x2340378772811b 0xe400e85a301ca 0x26540fb4039832a 0x23646c810880df) (w 0x14a072c0390b15 0x14e0c681f90bae 0x1b8c0c280e30f31 0x13ec02981490322)) (q (w 0x45c0fc82710f6e 0x14e054818d00c6 0x1b04081814314ed 0x2a40c68053115a) (w 0x538faa 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15772426458),(1,14362591351),(2,1117021915171217593),(3,119859855188091),(4,1827031),(5,12214255649),(6,135253017968822),(7,1004423125910388880),(8,123160269013145),(10,40878020478496873888184271371046936598),(11,11145176661763119439317336480616995798389522440218),(12,12550791259),(13,15101321376),(14,1425454),(15,37783285790007848596013088),(16,1058463574002024582),(17,9298140911124588765262),(18,183),(19,128657894269024),(20,1008928926708908190),(21,8744693553470945501320),(22,2072631),(23,222),(24,2535600817613114903318019631743001),(25,12986944724889504055321),(26,16644898968),(27,139103993290946),(28,61029405171737),(29,16980328604),(30,34713830762588592094803829655904039933038968389649),(31,2040023),(32,129207583236271),(33,9076897086833623220436),(34,1008893188419813409),(35,11437526309087280939033),(36,48362751964381782796779659),(37,14631026811),(39,215),(40,16644309144),(41,1053909939884138529),(43,7140032169972929745491322313834528),(44,703177750375228977241928114187),(45,14315123814493904920648),(46,128657893744736),(47,129207582974087),(49,2072763),(50,11437787534908165906454),(51,307044494512783751117506412596),(52,75264303245134691697082542),(53,16912449659),(54,16376283314),(55,1134993978053238907),(56,8265123225955363192911),(58,122610244632687),(59,113810125013137),(60,873801142584434822),(61,123155906756641),(62,138553432170620),(63,554664543258038152060606750863),(64,12618117929805699014681),(66,14967070831),(67,64683361205124174755774519),(68,1794207),(69,13892968583),(70,1932097572630626384),(71,1121525514529751195),(72,11437512781245968695318),(73,36574286124867380379582496),(74,1135035759159369752),(75,15828256739641262792726),(76,135255098564786),(77,136904902959227),(78,36876591425296876782157856),(79,37783285790007848596078624),(81,5111721865016146605630745020596256),(82,981897980209389658),(83,1925295),(84,15704932475),(85,14362787926),(86,16710901793),(87,36876591425274334310449174),(88,1117021364273741935),(89,1008926175781675104),(90,8265105228602035347534),(91,1053956675839393903),(92,16711630971),(93,227057339383918),(94,1121531562313826510),(95,7711671356454748782744),(96,16711360657),(98,75260133808049886935580704),(99,139100570247325),(100,230905630081134),(101,8191196629828960919691),(102,1058473470143873224),(103,123160269381728),(104,15101321425),(106,228706606825582),(108,13825720431),(109,123157852684384),(110,16980386015),(112,138554170097787),(114,8265069147571167174681),(116,1925347),(117,981886985562972214),(118,235303676592238),(119,1585320401323098144),(120,1135035762783256687),(122,974903),(123,13872496543862660726840),(124,119859250684024),(125,1753174),(126,1824012830304206920),(128,36876591425296876513656864),(129,12483715218),(134,136351656902689),(135,1139539913509388494),(136,609134810942670958924904456214),(137,36876591425296876782092320),(138,490950639137423432),(140,292183168969494213759305252886),(141,302093036956032014048943144986),(142,11745353867),(144,36876702141797263689318456),(145,36876702105761319039459408),(146,16711876821),(149,5111781306087595885938740365738016),(150,302093036956032012399809863697),(151,12550660249),(158,8191142586083274047633),(169,981886983952621703),(170,123155973406748),(172,1925307),(173,1135043462049841330),(174,1008923428546789520),(177,138555110113475),(178,13872496542762007986201),(181,940939013525403961419945697309),(184,136904969732270),(187,292187098310467369028666261533),(188,1693419988264460376),(192,35666890738838463496585238),(203,14020088505352482938909),(204,302086689431369227345536303136),(206,999886538719502471),(208,9150593986731289845789),(210,2040033),(212,74353550123803356908970013),(214,1794255),(215,12987052816778924843040),(222,1751925546499235846),(223,11677851755),(226,102816552026166),(230,8265145735710384529553),(233,1053965472737747040),(247,999886538988003475),(252,12550668445),(257,1116979579207753815),(264,6957173540361199186782824117305369),(265,1008893188419747873),(266,12618009843414642122777),(269,128651182932074),(274,539798078636118969273008988295),(277,1135030266030702685),(279,579423041848941148218592469098),(296,129207247683759),(310,9150638961153368858711),(312,138554170359931),(323,128655343992955),(327,1008893188151312417),(328,11585104750433446215706),(334,702628066148712473),(347,7600783725326026547228),(354,999917325447807129),(371,12987070831177367224352),(373,12765583798203610259485),(374,12765696388745191309338),(384,138554169868411),(405,2040016),(420,12175328513094859710474),(434,1704041),(462,16711639215),(478,932356186829086879),(488,981897980947685454),(490,138553096355963),(501,932333094467477639),(531,12618104419557713788950),(532,12618104419557713690646),(551,1117021362663121002),(561,1286177),(570,16711418009),(572,1302685),(579,113643565487816607464349721),(583,16980074656),(592,1135035763991208032),(602,116562259992770),(609,12550611089),(626,122606016217116),(644,8634085150470546735193),(652,15237447501882203758617),(675,1004388487199989853),(699,37782916796570231252451357),(708,200118431989836),(722,103366643802266),(738,7896044216647773003834),(763,1925278),(765,932353985255563403),(767,2039961),(817,122607761047606),(822,1900704),(825,3547451),(831,3547417),(834,3547421),(844,12550750362),(847,14905523218638552064018),(851,3547447),(864,128657827250299),(865,3318091),(867,1704096),(869,999917878961684615),(873,3383631),(881,1053922586415644778),(884,3383639),(886,3449175),(889,3383643),(890,3416411),(893,3514715),(900,12322906976431257542726),(904,12765583798204147130397),(921,119859250970747),(923,128656685785135),(933,3416445),(934,12550815898),(955,9298122867041077305433),(984,13020651695),(1038,2039968),(1100,2040043),(1105,968361891486441614),(1110,128657491705979),(1112,136351656632407),(1120,2040044),(1125,118208171548814),(1134,1053944577587634200),(1137,963870386419859479),(1138,12550660241),(1146,579423039635318341427201622122),(1147,2072736),(1156,1135024766056366199),(1160,15570690190),(1163,113811198918815),(1165,11745362062),(1174,8191196629828960985235),(1176,1532088),(1179,8191142586083341156491),(1187,1053962173397459034),(1195,128656686170223),(1202,11745321099),(1206,2039997),(1208,1053965469784858720),(1209,1135030266030686301),(1218,1933393),(1230,860241),(1242,9298140877039728304144),(1245,12349284497),(1247,16980344989),(1250,15839387793),(1256,14362001441),(1269,16979853469),(1270,1053959972763656298),(1299,986376289995923603),(1316,16711950559),(1335,1117015867252736089),(1336,70730204160225930347012234),(1351,14966972506),(1354,2040030),(1364,16617195862012337906097615151594356742),(1369,1053955574717079606),(1374,1532064),(1383,9076770979996205572249),(1421,1294442),(1426,9298212975316300472413),(1431,963870386017198219),(1438,981902378725728346),(1446,2072825),(1485,15772434607),(1504,8191142586633432547473),(1507,2039979),(1515,1286297),(1516,1286289),(1521,2039889)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2095307 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x622071c4fb045d 0x63403981870092 0x1e640c9877d0faa 0x12623187b70322) (w 0x1cdc07680170119 0x4f442b811f003a 0x1b8c06f8077030a 0x22043f2819d0092)) (q (w 0x27b4409805313a2 0x21bc256804f004a 0x1df40c8879901c6 0x1edc0c687d50326) (w 0x304443401788c6 0x1e640e68017088e 0x1f540c981910efa 0x13c4e884630f6e))) (q (q (w 0xaa00bc505031a 0xf144e280770216 0xae00e87371376 0x2af44b280df02a1) (w 0x67c0158bc1027a 0x12603182708057 0x5c0bb81131052 0x22b2029c86f095a)) (q (w 0x1b8a039c271091e 0x1de0ce892d0196 0x23dc4448115032d 0x73403b8829095a) (w 0x67c071886f0a0a 0x1bec388811b07ee 0xc7405d80ed0e92 0xac039801700a6)))) (q (q (q (w 0x73403b88290252 0x67c071886f0a0a 0x7bc47a40538f6e 0x7340298077833a) (w 0x204c07a8505033e 0x3d44094053804a 0x234015809c811b 0x1dc3db84ad00a6)) (q (w 0x38c0e6886f00e6 0x67c01280170a0a 0x22b451381028057 0x204a029c19f0152) (w 0x2c92039c025005a 0xecc42b8073035a 0x1df400b8101013a 0x47437140778056))) (q (q (w 0x2360cf8bd7044a 0xbec069842910c9 0x20c2fd81891196 0x4439b83eb0dc6) (w 0x1bfc374808d003a 0x1414044886f05ce 0x14c03b819f002e 0x1b0c3944083850a)) (q (w 0x1641b383490b12 0x1edc154819705d6 0x7400885a303de 0xac3be80170a0a) (w 0x1660cf8a2710de 0xaa4094803d0521 0x1641078bd70f6e 0x1a1433986f30e96))))) (q (q (q (q (w 0xb9c38586ff0e02 0x20c513886f164a 0xac3be819f002e 0x2224142805300ee) (w 0x9b4432402b80e6 0x1b8a01ec5f30bce 0xb14365804d0186 0x2445180e7159e)) (q (w 0x11d4443404d833e 0x67c0268865088e 0xae0158443007a 0xae015812f1051) (w 0x27b422784670099 0xae012802b0bba 0x1f5201ec0491159 0x2674090402b8056))) (q (q (w 0x19403640498202 0x24c38585c30d4e 0x13ec3ea404d81de 0x9dc0244053805e) (w 0x204c00b809f0436 0x21bc0158799004a 0x15740184049807a 0x9dc0168889006a)) (q (w 0x1e64029886f0bf2 0x5c01288130056 0x11e42bb87b68063 0x641d685851052) (w 0x221c10d80b71182 0xe0c02487d50062 0xc6029886f002e 0x16a410289170fa9)))) (q (q (q (w 0x24da01ac8870ac2 0x14041de8b2f00aa 0xd442b404994e2 0x7840de805a806b) (w 0x6bc07b83210026 0x1bfc39d8107008e 0x1bc4374867f0d4e 0x9dc06b80810232)) (q (w 0xbec02487d48027 0x5c44080350026 0x2194029886f041e 0x94409802b0f32) (w 0x4e027803110ae 0x142422a803f110d 0xac3cc85050026 0x4e012881301ea))) (q (q (w 0xc654a85010fa9 0x24201ac09b1529 0x142406240498d4e 0x9400b850513da) (w 0x7401887370056 0x4e01a803f0026 0x1dda00bc00901f5 0x245378797169a)) (q (w 0x6a423c87848057 0x194c012878b0bc6 0x243ca802b0f26 0x23943b040318f0e) (w 0x1e2c2f1801f0766 0x1e4401885c5004a 0x1e5c3c987870a02 0x7e00487950056)))))) (q (q (q (q (q (w 0xae2cf88990a11 0x29bc3c385010f22 0x1e5a00fc01f0012 0x7c0048a6f015a) (w 0xc627d8786803f 0x112407d401f803e 0x55201ac009003e 0x1f445a6887f0352)) (q (w 0x2094012880f0bc6 0xd443688610ca6 0x2af201fc00914de 0x2bc114874d02ea) (w 0x185c3e8893104de 0x178c06b8b4d10fe 0x21b401f8025101e 0xd4430801f14de))) (q (q (w 0x7e01a80cf0012 0xfe0fa808f0d31 0x2d2027c4fb00f5 0x7c0048a6f0056) (w 0x10602080268057 0x94020817112e1 0x24537801f006a 0x80c00b401f8056)) (q (w 0x7a00bc01f09ea 0x1e1a00bc0171492 0x4058401f89ea 0xbd4021402b8656) (w 0x2432980e9019a 0x27aa01ac4fb0a02 0x68428087bb056e 0x27408087d9111e)))) (q (q (q (w 0x5c43980f9013e 0x2401280ab1162 0x2064063829c8083 0x203404f84ad0f86) (w 0x2ac458826f04ee 0x14c1b2812080a7 0x5c04e8101075a 0x2401280ab1162)) (q (w 0x12437840538082 0x15607481108093 0x35c329821505f6 0xebc07e405984ee) (w 0x121c200822d0d3e 0x24401980ef02f2 0x1a9c37f873b020a 0x1bc437482110cfe))) (q (q (w 0x14041e8818100b2 0x188406b82770096 0x10402983d501d6 0x9405588b1002e) (w 0x22b402940338012 0x3a408740338066 0x1bfc1eb85188083 0x72025c0ef009a)) (q (w 0x216c2d180e91736 0x1f0a026c7d90a02 0x194c02a405384ee 0x7202dc2fb00ab) (w 0x2024032c5a304a2 0x1ce012827700db 0x594125832100cd 0x41c07782e702f2))))) (q (q (q (q (w 0x19fc37f873b020a 0x85408c86f10dd2 0x2ac06b805b01ae 0x29400e40678012) (w 0x1b403388530b46 0x1342fb850100e6 0x9405588b1002e 0x1e82026c0330012)) (q (w 0x1294256822b137e 0x14c3e1804b0f9e 0x22c400b88e30fb2 0x14e00480250156) (w 0x12c01684ab01e1 0x2c455980d704ee 0x1340298501128e 0x2ac45880170066))) (q (q (w 0x4aa016c009004a 0x18c447403380c6 0x852026c873013e 0x56c17d82290092) (w 0x35c32980e900aa 0x66c0fc404984ee 0x12c031805392e6 0xcc0e280d704ee)) (q (w 0x22c4016804d013e 0x2400b80250156 0x18c029812a8067 0x203406b82770096) (w 0x22c400b804d0066 0xb400480250156 0x1360ac802c8067 0x204c00cc019037d)))) (q (q (q (w 0x6600c888680a7 0x18c07885010fb5 0x6413b804b0956 0x5c026805301ae) (w 0x2401280ab1162 0x12200cc033005a 0x21cc05588b1002e 0x240318025101a)) (q (w 0x169404580788093 0x12c0df8973055e 0x18c024894710de 0x21cc406827701ae) (w 0xb401980191076 0x9405588b1002e 0x25c00a40198012 0x20200ac65301da))) (q (q (w 0x187c30b821100b6 0x35c13b886d03a6 0x17c0e58020805b 0x168c353801d008e) (w 0x140404088550de2 0x5402a87d105f6 0x2405580d7005a 0x5402e880f04ee)) (q (w 0x203c13b80d7005a 0x6443e80090156 0x9405588b1002e 0x120433140198012) (w 0x17da010c0250032 0x52016c01909f6 0xb43ec8277050e 0x2ac45880170042))))))) (q (q (q (q (q (q (w 0x2400c84fb11c6 0xce0ac802d804a 0x9dc00a80630601 0xb401080330fb2) (w 0x238c05588b1002e 0x94004801909f6 0x6600c84fb00ea 0x6543c08bd90f75)) (q (w 0xd2010c0190322 0x121c07b85c30aba 0x1ccc02c86e90e76 0x7e4272402d84ee) (w 0x6440c6806b0c2e 0x5401680630032 0x22c400b802104ee 0x94055800b01ae))) (q (q (w 0xb600c80390012 0x9dc00a89eb00dd 0x13ec272828f0fb2 0x63445880170902) (w 0x94055800b01ae 0x640c880390012 0x9dc01e80148067 0xe4019802d0042)) (q (w 0x2c06b88b1002e 0x2401280ab0032 0x2cc30b80da8043 0x8a404c402d90da) (w 0x18435382f90122 0xe6c04080a10de2 0x15417d83050746 0xa4022828f01d2)))) (q (q (q (w 0x35c41f818d0ca6 0x2c010887d04ee 0x9405588b10032 0x72019c0170012) (w 0x1404072885500e2 0x5c01680150066 0x2405580d71162 0x2c010887d04ee)) (q (w 0x6402780250032 0x1b0403184a0805b 0x9dc016805d002a 0x2c06b802110fa) (w 0x9405588b10032 0x2005c0170012 0x1f6200ac00b09de 0x21a00cc00b09ea))) (q (q (w 0x9400487c312ae 0x13cc00a82710032 0x2c27780dd09ea 0xdc1c180408017) (w 0x1e1a00ac00b0f1e 0x5400cc7910a02 0x27ac3c240158016 0x42814021895a)) (q (w 0x27a000c3830012 0x13d43cb810d00ca 0x177c00b87950002 0x9400487930f3a) (w 0xe0c00580150f3e 0x2c00c800b0062 0x25403188dc8003 0x12b415b8020802b))))) (q (q (q (q (w 0x27c080809d0f3e 0x140427d87970f2a 0x177c00b878709ea 0x400a87930f3a) (w 0x6200ac0090016 0x43cc80150b3e 0x63402840018016 0x2400140018002)) (q (w 0xc04f87da8007 0x42818b4d151e 0x2e3e88009002e 0x31200acb4d0001) (w 0x1f4400080170006 0x26c01f80b88007 0xe000800b0006 0x432980e90179))) (q (q (w 0x2f8c384400b8012 0x4c1a081990846 0x12ac37f86d30016 0x20245a6890900ae) (w 0x190459e85e3101e 0x2401280ab002e 0x2e00084fb0a02 0x8c0968bd91369)) (q (w 0x140400b809d12e6 0xc00a800b09f6 0x1c0538068802b 0x1e27d809b0172) (w 0x209408f8bc70d31 0x1ed44b981a905da 0x2aa45a6887f08f2 0x109c17f83d907b6)))) (q (q (q (w 0x21dc42a80d70852 0x1bb4436880f0fc6 0x35406480150dea 0x5c329800b000e) (w 0x2401280ab0002 0x69400184fb0a02 0x54c0ed40038002 0x494207841302de)) (q (w 0x2fc10585591222 0x16a41cd839f096a 0x1584195896d0cda 0x94329800d0002) (w 0x5c40098878800f 0x4012839d037e 0x242818003000e 0x1cdc110801c800f))) (q (q (w 0x19b40748bc702f6 0x243298561017a 0x4003800b8a02 0x1e00180850006) (w 0x13bc06884f30055 0x42fc8003000e 0x63440e80008007 0x63440e40038006)) (q (w 0x27c5a6879e800f 0x1e2c2f18797002e 0x1e540048793004a 0x1e1a006c0010006) (w 0x4006800b0006 0xc0188001000e 0x2f5c000c003003e 0x45eb82128007)))))) (q (q (q (q (w 0x40db801a800f 0x15841cf89108017 0x1fc48d400d8656 0x44004818d000e) (w 0xec3ed40138002 0x1f143e78b1b02d6 0x1d2c0008bd70f42 0x1bfc38086730de6)) (q (w 0x111c25680ef0e16 0x1f3c5eb87d90f42 0x2407d80010fa2 0x3401440138026) (w 0x3600080110026 0x5742a285db0085 0x2432986c70cda 0xb44100821f11ee))) (q (q (w 0x73428080010022 0x4e000800d033e 0x34009819f08e9 0xa040b1400d8002) (w 0x432989310f62 0x44006801380c6 0x2614051400d8002 0x23dc10480e101b2)) (q (w 0x6cc16882d3000a 0x13ec27c8001001e 0x2405588b1001a 0x130c000400f804a) (w 0xc009800e802b 0x42ff80010022 0x26142a38122801f 0x38401380d90fb2)))) (q (q (w 0x23dc104800500fa 0x54168800305a6 0x3c0c680070182 0x13e427d80250156) (w 0x40048011001a 0x2f0016 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z885 := (m.upC 17 0 [16, 19] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1861 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h57 h86 h95 h96 h115 h120 h125
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u86 (R u82 Z902 82) 86)
  have u84 := (R u86 (R u82 Z906 82) 86)
  have u90 := (R u86 (R u82 Z910 82) 86)
  have u114 := (R u86 (R u82 Z912 82) 86)
  have u22 := (R u86 Z1076 86)
  have u88 := (R u120 (R u96 (R u86 Z1223 86) 96) 120)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u51 := (R u115 Z2594 115)
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u120 (R u96 Z3299 96) 120) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u119 := (R u127 (R u120 (R u115 Z2837 115) 120) 127)
  have good : Claims4 f s2095307 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4033,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u86 (R u82 Z1107 82) 86),(R u34 Z2135 34),Z3094⟩,⟨⟨Z340,Z4143,Z340,Z340⟩,(R u96 Z1439 96),Z2276,Z3445⟩,⟨Z571,(R Z1769 u51 51),(R u127 Z2428 127),Z3759⟩,⟨(R Z771 u95 95),(R u98 Z1949 98),(R (R Z2750 u119 119) u125 125),Z3916⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4054,(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R (R Z1179 u88 88) u95 95) u119 119),Z2173,Z3177⟩,⟨(R Z403 u88 88),(R (R Z1497 u95 95) u125 125),(R Z2327 u125 125),Z3561⟩,⟨Z624,(R u34 Z1812 34),Z2474,Z3806⟩,⟨Z810,Z1999,(R u63 Z2821 63),(R Z3940 u15 15)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4093,(R u1 Z207 1),(R u1 Z207 1)⟩,(R (R Z1286 u81 81) u90 90),Z2222,(R u63 Z3237 63)⟩,⟨(R u65 Z449 65),(R u86 Z1546 86),Z2361,Z3635⟩,⟨Z656,Z1866,(R u115 Z2622 115),Z3863⟩,⟨(R u18 (R u1 Z838 1) 18),(R u120 Z2045 120),(R Z2964 u125 125),(R Z3963 u15 15)⟩⟩,⟨⟨⟨Z288,Z4115,Z288,Z288⟩,Z1375,Z2256,Z3319⟩,⟨Z542,(R u98 (R u65 Z1692 65) 98),Z2382,Z3703⟩,⟨Z701,Z1905,(R u120 (R u115 Z2678 115) 120),Z3895⟩,⟨(R u18 Z986 18),Z2093,(R u63 Z3025 63),Z3995⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4038,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u86 (R u82 Z1120 82) 86),(R u98 Z2148 98),Z3112⟩,⟨⟨Z344,Z4161,Z344,Z344⟩,Z1453,Z2300,Z3489⟩,⟨Z597,(R u115 Z1782 115),Z2448,Z3763⟩,⟨(R Z775 u95 95),Z1962,(R (R Z2776 u22 22) u56 56),Z3922⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4060,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1235,Z2195,Z3200⟩,⟨(R u1 Z414 1),Z1510,Z2331,Z3589⟩,⟨Z628,(R u98 Z1828 98),(R Z2484 u128 128),Z3816⟩,⟨(R u96 Z815 96),(R Z2009 u119 119),(R (R u120 (R (R Z2907 u88 88) u119 119) 120) u128 128),Z3945⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4099,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z1306 18),Z2230,(R u63 Z3242 63)⟩,⟨Z471,(R (R Z1574 u15 15) u32 32),Z2367,Z3642⟩,⟨Z660,Z1875,(R u115 Z2629 115),Z3873⟩,⟨(R (R u18 (R Z900 u2 2) 18) u22 22),Z2052,(R Z2989 u57 57),(R Z3968 u15 15)⟩⟩,⟨⟨⟨Z307,Z4122,Z307,Z307⟩,(R Z1390 u95 95),Z2261,Z3327⟩,⟨Z546,(R u34 Z1724 34),(R u63 Z2394 63),Z3716⟩,⟨Z718,(R u34 Z1916 34),Z2700,Z3900⟩,⟨Z1043,Z2102,(R u127 Z3050 127),Z4017⟩⟩⟩,⟨⟨⟨⟨Z88,Z4042,Z88,Z88⟩,Z1130,(R u98 Z2157 98),(R Z3120 u128 128)⟩,⟨Z349,Z1470,Z2309,Z3498⟩,⟨Z610,Z1794,Z2458,Z3773⟩,⟨Z790,Z1979,(R u120 (R u86 Z2783 86) 120),Z3928⟩⟩,⟨⟨⟨Z158,Z4079,Z158,Z158⟩,(R Z1260 u57 57),Z2201,(R (R Z3224 u125 125) u128 128)⟩,⟨(R u1 Z424 1),(R u96 Z1529 96),Z2341,Z3595⟩,⟨Z645,(R u98 Z1838 98),Z2488,Z3842⟩,⟨(R u96 Z819 96),Z2016,Z2941,Z3950⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4103,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1362,Z2240,(R u63 Z3247 63)⟩,⟨(R (R Z510 u66 66) u90 90),(R (R u96 (R (R Z1656 u88 88) u95 95) 96) u128 128),Z2374,Z3675⟩,⟨Z669,Z1888,(R u115 Z2636 115),Z3878⟩,⟨(R Z940 u51 51),(R u120 Z2056 120),Z2997,(R Z3972 u15 15)⟩⟩,⟨⟨⟨(R Z321 u15 15),(R Z4130 u57 57),(R Z321 u15 15),(R Z321 u15 15)⟩,Z1398,Z2267,Z3337⟩,⟨Z554,(R u98 Z1732 98),(R u127 Z2414 127),Z3724⟩,⟨Z751,(R u98 Z1932 98),Z2722,Z3905⟩,⟨(R u86 Z1053 86),Z2112,(R u127 Z3057 127),Z4022⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4049,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1154,(R u98 Z2163 98),(R u63 Z3128 63)⟩,⟨Z388,Z1481,(R Z2323 u125 125),Z3540⟩,⟨Z615,(R u34 Z1802 34),Z2463,Z3800⟩,⟨Z805,Z1986,(R u120 (R u86 Z2794 86) 120),Z3935⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),Z4083,(R (R Z191 u66 66) u84 84),(R (R Z191 u66 66) u84 84)⟩,Z1280,Z2218,(R u63 Z3232 63)⟩,⟨(R u65 Z440 65),Z1536,Z2345,Z3613⟩,⟨Z650,Z1852,(R u34 (R u18 Z2551 18) 34),Z3854⟩,⟨(R u96 Z823 96),Z2039,Z2958,(R Z3958 u57 57)⟩⟩,⟨⟨⟨Z249,(R Z4111 u57 57),Z249,Z249⟩,Z1366,Z2252,(R u63 Z3267 63)⟩,⟨Z528,(R u34 (R u1 Z1666 1) 34),Z2378,Z3686⟩,⟨Z694,Z1898,(R (R u115 Z2645 115) u119 119),Z3883⟩,⟨(R u115 Z963 115),Z2065,(R (R Z3016 u90 90) u114 114),(R Z3979 u15 15)⟩⟩,⟨⟨⟨Z332,Z4136,Z332,Z332⟩,Z1414,Z2271,Z3384⟩,⟨Z558,(R (R u98 (R Z1745 u66 66) 98) u114 114),(R u127 Z2422 127),Z3738⟩,⟨Z757,(R u98 Z1942 98),Z2733,Z3909⟩,⟨Z1063,(R u34 Z2122 34),Z3071,Z4026⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4034,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u86 (R u82 Z1108 82) 86),(R u34 Z2137 34),Z3096⟩,⟨⟨Z341,(R Z4147 u57 57),Z341,Z341⟩,(R (R Z1444 u84 84) u90 90),Z2283,Z3456⟩,⟨Z575,(R Z1770 u51 51),Z2430,Z3760⟩,⟨Z772,Z1958,(R (R Z2752 u119 119) u125 125),Z3917⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4055,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R (R Z1180 u88 88) u95 95) u119 119),Z2184,Z3194⟩,⟨(R Z404 u88 88),(R (R Z1499 u95 95) u125 125),(R Z2328 u125 125),Z3572⟩,⟨Z625,Z1824,Z2476,Z3808⟩,⟨(R u96 Z811 96),Z2002,(R u63 Z2826 63),Z3941⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4094,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1297 18),Z2223,(R u63 Z3238 63)⟩,⟨(R u65 Z450 65),(R u63 Z1566 63),Z2362,Z3637⟩,⟨Z657,Z1867,(R u115 Z2623 115),Z3864⟩,⟨(R u18 (R u1 Z840 1) 18),Z2046,Z2965,(R Z3964 u15 15)⟩⟩,⟨⟨⟨(R u86 Z293 86),Z4116,(R u86 Z293 86),(R u86 Z293 86)⟩,Z1381,Z2257,Z3321⟩,⟨Z543,(R u98 (R u65 Z1694 65) 98),(R u63 Z2385 63),Z3704⟩,⟨Z704,(R u34 Z1906 34),(R u120 (R u115 Z2679 115) 120),Z3896⟩,⟨Z1023,Z2096,(R u63 Z3037 63),Z3999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4039,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u86 (R u82 Z1121 82) 86),(R u98 Z2151 98),Z3113⟩,⟨⟨Z345,(R Z4165 u57 57),Z345,Z345⟩,Z1455,Z2302,Z3493⟩,⟨Z599,(R u115 Z1789 115),Z2450,Z3764⟩,⟨(R Z776 u95 95),Z1964,(R (R Z2779 u22 22) u56 56),Z3923⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4062 u57 57),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1236,Z2196,Z3201⟩,⟨(R u1 Z417 1),Z1519,Z2332,Z3591⟩,⟨Z637,(R u98 Z1829 98),(R Z2485 u128 128),Z3817⟩,⟨Z816,(R Z2010 u119 119),(R (R u120 (R (R Z2909 u88 88) u119 119) 120) u128 128),Z3947⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4100,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z1308 18),Z2233,(R u63 Z3243 63)⟩,⟨Z472,(R u96 Z1644 96),Z2368,Z3644⟩,⟨Z666,Z1880,(R u115 Z2630 115),Z3874⟩,⟨Z917,(R u120 Z2053 120),(R Z2990 u57 57),(R Z3969 u15 15)⟩⟩,⟨⟨⟨Z310,Z4123,Z310,Z310⟩,(R Z1392 u95 95),Z2262,Z3328⟩,⟨Z548,(R u34 (R Z1729 u2 2) 34),(R u63 Z2396 63),Z3718⟩,⟨Z719,(R u34 Z1917 34),Z2704,Z3901⟩,⟨(R Z1046 u22 22),Z2103,(R u127 Z3051 127),Z4018⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4045,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1141,(R u98 Z2158 98),(R Z3122 u128 128)⟩,⟨Z353,Z1471,Z2313,Z3505⟩,⟨Z611,Z1799,Z2459,Z3774⟩,⟨Z792,Z1982,Z2787,Z3929⟩⟩,⟨⟨⟨Z159,Z4080,Z159,Z159⟩,Z1273,Z2207,(R (R Z3225 u125 125) u128 128)⟩,⟨(R u1 Z426 1),(R u96 Z1530 96),Z2342,Z3596⟩,⟨Z646,(R u98 Z1839 98),(R (R Z2512 u51 51) u57 57),Z3847⟩,⟨(R u96 Z820 96),Z2020,Z2946,Z3951⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4104,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1363,Z2241,(R u127 Z3258 127)⟩,⟨Z512,(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128),Z2375,Z3680⟩,⟨Z670,Z1892,(R u115 Z2640 115),Z3880⟩,⟨Z960,(R u120 Z2057 120),Z3003,(R Z3973 u15 15)⟩⟩,⟨⟨⟨Z328,Z4131,Z328,Z328⟩,Z1402,Z2268,Z3339⟩,⟨Z555,(R u98 Z1735 98),(R u127 Z2416 127),Z3733⟩,⟨Z752,(R u98 Z1936 98),Z2724,Z3906⟩,⟨(R u86 Z1057 86),Z2114,(R u127 (R u115 Z3061 115) 127),Z4023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4051,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1155,Z2166,(R u63 Z3138 63)⟩,⟨(R Z400 u88 88),Z1490,Z2324,Z3543⟩,⟨Z616,(R u34 Z1803 34),Z2465,Z3801⟩,⟨(R u96 Z806 96),Z1989,(R u120 (R u86 Z2795 86) 120),(R Z3937 u57 57)⟩⟩,⟨⟨⟨Z194,Z4084,Z194,Z194⟩,(R (R Z1282 u81 81) u90 90),Z2219,(R u63 Z3233 63)⟩,⟨(R u65 Z443 65),(R u96 (R u86 Z1540 86) 96),Z2356,Z3620⟩,⟨Z652,Z1854,(R u34 (R u18 Z2557 18) 34),Z3858⟩,⟨Z825,(R u120 Z2040 120),(R Z2959 u125 125),Z3959⟩⟩,⟨⟨⟨Z262,Z4112,Z262,Z262⟩,Z1367,Z2253,(R u63 Z3270 63)⟩,⟨Z532,(R u34 (R u1 Z1668 1) 34),Z2379,Z3689⟩,⟨Z695,Z1900,(R (R u115 Z2646 115) u119 119),Z3884⟩,⟨(R (R Z964 u81 81) u84 84),Z2077,(R (R Z3017 u90 90) u114 114),(R Z3980 u15 15)⟩⟩,⟨⟨⟨Z334,(R Z4138 u57 57),Z334,Z334⟩,(R u96 Z1426 96),Z2273,Z3428⟩,⟨Z559,Z1746,(R u127 Z2424 127),Z3739⟩,⟨Z759,(R u98 Z1943 98),Z2736,Z3910⟩,⟨Z1064,(R u34 Z2125 34),Z3074,Z4029⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4036,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u86 (R u82 Z1109 82) 86),Z2140,Z3097⟩,⟨⟨Z342,(R Z4159 u57 57),Z342,Z342⟩,Z1447,Z2297,Z3458⟩,⟨Z588,(R u115 Z1778 115),Z2435,Z3761⟩,⟨(R Z773 u95 95),Z1959,Z2753,Z3918⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4056,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R Z1181 u95 95) u119 119),Z2191,Z3198⟩,⟨(R Z405 u88 88),Z1500,Z2329,Z3578⟩,⟨Z626,(R u98 Z1826 98),Z2479,Z3809⟩,⟨Z812,(R Z2005 u119 119),(R u120 Z2897 120),Z3943⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4097 u57 57),(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1299 18),Z2228,(R u63 Z3240 63)⟩,⟨(R u65 Z452 65),(R u63 Z1568 63),Z2363,Z3639⟩,⟨Z658,Z1868,(R u115 Z2624 115),Z3866⟩,⟨(R u18 Z885 18),(R u120 Z2047 120),Z2977,(R Z3965 u15 15)⟩⟩,⟨⟨⟨Z300,Z4119,Z300,Z300⟩,(R Z1388 u95 95),Z2258,Z3323⟩,⟨Z544,(R u98 (R u65 Z1695 65) 98),(R u63 Z2388 63),Z3706⟩,⟨Z713,(R u34 Z1910 34),(R u115 Z2681 115),(R Z3897 u15 15)⟩,⟨Z1037,Z2097,(R u127 Z3045 127),Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4040,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R u86 Z1126 86) u88 88),(R u98 Z2152 98),(R Z3118 u128 128)⟩,⟨⟨Z346,(R Z4166 u57 57),Z346,Z346⟩,Z1464,Z2304,Z3495⟩,⟨Z601,(R u115 Z1791 115),Z2456,Z3765⟩,⟨Z777,Z1965,(R u120 Z2781 120),Z3924⟩⟩,⟨⟨⟨Z139,Z4063,Z139,Z139⟩,Z1247,Z2197,Z3220⟩,⟨(R u1 Z420 1),(R (R Z1526 u22 22) u32 32),Z2333,Z3593⟩,⟨Z638,(R u98 Z1836 98),(R Z2486 u128 128),Z3823⟩,⟨(R u96 Z817 96),Z2011,(R (R u120 (R (R Z2910 u88 88) u119 119) 120) u128 128),Z3948⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4101,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1341,Z2235,(R u63 Z3245 63)⟩,⟨Z498,(R (R u96 (R (R Z1654 u88 88) u95 95) 96) u128 128),Z2369,Z3654⟩,⟨Z667,Z1881,(R u115 Z2634 115),Z3875⟩,⟨Z922,(R u120 Z2054 120),Z2992,(R Z3970 u15 15)⟩⟩,⟨⟨⟨Z316,Z4124,Z316,Z316⟩,(R Z1393 u95 95),Z2265,Z3333⟩,⟨Z550,(R u98 Z1730 98),(R u63 Z2399 63),Z3719⟩,⟨Z721,(R u34 Z1922 34),Z2710,Z3902⟩,⟨(R u86 Z1051 86),Z2106,(R u127 (R u115 Z3055 115) 127),Z4020⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4047 u57 57),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1151,(R u98 Z2160 98),(R u63 Z3126 63)⟩,⟨Z372,Z1473,Z2315,Z3524⟩,⟨Z613,(R u34 Z1800 34),Z2460,Z3793⟩,⟨Z795,Z1983,(R u86 Z2788 86),Z3930⟩⟩,⟨⟨⟨Z172,Z4081,Z172,Z172⟩,Z1274,Z2209,(R (R Z3226 u125 125) u128 128)⟩,⟨(R u65 Z434 65),(R u86 Z1534 86),Z2343,Z3602⟩,⟨Z647,(R u98 Z1840 98),(R u115 Z2525 115),Z3848⟩,⟨Z821,Z2026,Z2947,Z3952⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4105,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1364,Z2242,(R (R u127 (R (R (R Z3263 u95 95) u119 119) u125 125) 127) u128 128)⟩,⟨Z520,Z1659,Z2376,Z3682⟩,⟨Z671,Z1893,(R (R u115 Z2641 115) u119 119),Z3881⟩,⟨(R u115 Z961 115),Z2059,(R (R Z3013 u90 90) u114 114),(R Z3976 u15 15)⟩⟩,⟨⟨⟨Z329,Z4132,Z329,Z329⟩,Z1403,Z2269,Z3341⟩,⟨Z556,(R u98 Z1736 98),(R u127 Z2418 127),Z3735⟩,⟨Z754,(R u98 Z1937 98),Z2726,Z3907⟩,⟨(R u86 Z1058 86),Z2117,(R u127 (R u115 Z3062 115) 127),Z4024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4052,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R Z1176 u88 88) u95 95),Z2170,(R u63 Z3139 63)⟩,⟨Z401,(R (R Z1495 u95 95) u125 125),(R Z2325 u125 125),Z3553⟩,⟨Z617,(R u34 Z1810 34),Z2466,Z3803⟩,⟨Z808,Z1991,(R u86 Z2799 86),Z3938⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4085,(R u1 Z200 1),(R u1 Z200 1)⟩,(R (R Z1283 u81 81) u90 90),Z2220,(R u63 Z3234 63)⟩,⟨(R u65 Z446 65),(R u96 (R u86 Z1541 86) 96),Z2357,Z3632⟩,⟨Z653,Z1860,(R u34 (R u18 Z2560 18) 34),Z3860⟩,⟨(R u18 (R u1 Z833 1) 18),Z2042,(R Z2960 u125 125),Z3960⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u22 22),Z4113,(R (R Z270 u2 2) u22 22),(R (R Z270 u2 2) u22 22)⟩,Z1369,Z2254,Z3317⟩,⟨(R Z534 u15 15),(R u34 (R u1 Z1669 1) 34),Z2380,Z3691⟩,⟨Z697,Z1901,Z2647,Z3885⟩,⟨(R u18 Z983 18),(R Z2088 u57 57),Z3018,Z3981⟩⟩,⟨⟨⟨Z335,Z4139,Z335,Z335⟩,(R u96 Z1427 96),Z2274,Z3434⟩,⟨Z562,Z1751,(R u127 Z2425 127),Z3756⟩,⟨Z761,(R u98 Z1944 98),(R (R Z2747 u119 119) u125 125),Z3913⟩,⟨Z1065,(R u34 Z2131 34),Z3092,(R Z4031 u57 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z4037,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u86 (R u82 Z1119 82) 86),(R u98 Z2145 98),Z3111⟩,⟨⟨Z343,Z4160,Z343,Z343⟩,Z1452,Z2299,Z3488⟩,⟨Z590,(R u115 Z1780 115),Z2446,Z3762⟩,⟨(R Z774 u95 95),Z1961,Z2761,(R Z3919 u15 15)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4057,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1188,Z2193,Z3199⟩,⟨Z406,Z1507,Z2330,Z3579⟩,⟨Z627,(R u98 Z1827 98),(R Z2482 u128 128),Z3813⟩,⟨(R u96 Z813 96),(R Z2008 u119 119),(R (R u120 (R Z2906 u119 119) 120) u128 128),Z3944⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4098 u57 57),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u18 Z1303 18),Z2229,(R u63 Z3241 63)⟩,⟨Z460,(R u63 Z1571 63),Z2365,Z3641⟩,⟨Z659,Z1872,(R u115 Z2628 115),Z3868⟩,⟨(R u18 Z891 18),(R u120 Z2051 120),Z2978,(R Z3967 u15 15)⟩⟩,⟨⟨⟨Z303,(R Z4121 u57 57),Z303,Z303⟩,(R Z1389 u95 95),Z2259,Z3325⟩,⟨Z545,(R u34 Z1720 34),(R u63 Z2390 63),Z3708⟩,⟨Z716,(R u34 Z1911 34),(R u120 Z2690 120),Z3898⟩,⟨Z1038,Z2100,(R u127 (R u115 Z3049 115) 127),(R Z4011 u57 57)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z4041,(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,Z1129,(R u98 Z2154 98),(R Z3119 u128 128)⟩,⟨⟨Z348,Z4167,Z348,Z348⟩,Z1469,Z2307,Z3496⟩,⟨Z609,(R u115 Z1792 115),Z2457,Z3771⟩,⟨Z788,Z1970,(R u120 Z2782 120),Z3927⟩⟩,⟨⟨⟨Z146,Z4064,Z146,Z146⟩,(R Z1259 u57 57),Z2198,Z3222⟩,⟨(R u1 Z421 1),(R u96 (R u86 Z1528 86) 96),Z2339,Z3594⟩,⟨(R Z639 u15 15),(R u98 Z1837 98),(R Z2487 u128 128),Z3830⟩,⟨Z818,Z2013,(R (R u120 (R Z2911 u88 88) 120) u128 128),Z3949⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4102,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1343,Z2236,(R u63 Z3246 63)⟩,⟨(R (R Z509 u66 66) u90 90),(R (R u96 (R Z1655 u95 95) 96) u128 128),Z2370,Z3668⟩,⟨Z668,Z1886,(R u115 Z2635 115),Z3876⟩,⟨Z934,Z2055,Z2994,(R Z3971 u15 15)⟩⟩,⟨⟨⟨Z319,Z4128,Z319,Z319⟩,Z1394,Z2266,Z3335⟩,⟨Z551,(R u98 Z1731 98),(R u127 Z2411 127),Z3722⟩,⟨Z722,Z1929,Z2721,Z3904⟩,⟨(R u86 Z1052 86),Z2109,(R u127 Z3056 127),Z4021⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4048,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1153,(R u98 Z2161 98),(R u63 Z3127 63)⟩,⟨Z386,Z1478,Z2317,Z3525⟩,⟨Z614,(R u34 Z1801 34),Z2462,Z3794⟩,⟨Z804,Z1984,(R u120 Z2793 120),Z3931⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),Z4082,(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,Z1277,Z2217,(R (R Z3227 u125 125) u128 128)⟩,⟨(R u65 Z437 65),(R u86 Z1535 86),Z2344,Z3610⟩,⟨Z648,(R u98 Z1841 98),(R (R Z2539 u81 81) u114 114),Z3849⟩,⟨(R u96 Z822 96),(R Z2037 u56 56),Z2948,Z3956⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4109,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1365,Z2250,(R u63 Z3265 63)⟩,⟨Z522,(R u34 (R u1 Z1663 1) 34),Z2377,Z3684⟩,⟨Z677,Z1894,(R (R u115 Z2642 115) u119 119),Z3882⟩,⟨(R u115 Z962 115),Z2064,(R (R Z3015 u90 90) u114 114),(R (R Z3978 u15 15) u57 57)⟩⟩,⟨⟨⟨Z331,Z4133,Z331,Z331⟩,Z1404,Z2270,Z3372⟩,⟨Z557,(R u98 Z1739 98),(R u127 Z2420 127),Z3737⟩,⟨Z755,(R u98 Z1938 98),Z2732,Z3908⟩,⟨(R u86 Z1059 86),(R u34 Z2119 34),(R u127 Z3063 127),Z4025⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4053,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R (R Z1177 u88 88) u95 95) u119 119),Z2172,(R u63 Z3140 63)⟩,⟨(R Z402 u88 88),(R (R Z1496 u95 95) u125 125),(R Z2326 u125 125),Z3560⟩,⟨Z618,(R u34 Z1811 34),Z2470,Z3805⟩,⟨(R u96 Z809 96),Z1993,(R u63 Z2820 63),Z3939⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4086,(R u1 Z205 1),(R u1 Z205 1)⟩,(R (R Z1285 u81 81) u90 90),Z2221,(R u63 Z3236 63)⟩,⟨(R u65 Z447 65),(R u96 Z1542 96),Z2358,Z3633⟩,⟨Z654,Z1861,(R u34 (R u18 Z2561 18) 34),Z3861⟩,⟨(R u18 (R u1 Z836 1) 18),(R u120 Z2043 120),(R Z2961 u125 125),(R Z3961 u15 15)⟩⟩,⟨⟨⟨(R u86 Z281 86),Z4114,(R u86 Z281 86),(R u86 Z281 86)⟩,Z1370,Z2255,Z3318⟩,⟨Z539,(R u98 (R u65 Z1689 65) 98),Z2381,Z3697⟩,⟨Z700,Z1903,(R (R Z2670 u51 51) u56 56),Z3886⟩,⟨(R u18 Z985 18),(R Z2089 u57 57),(R u63 Z3024 63),Z3983⟩⟩,⟨⟨⟨Z336,Z4140,Z336,Z336⟩,Z1430,Z2275,Z3439⟩,⟨Z565,Z1764,(R u127 Z2427 127),Z3758⟩,⟨Z765,(R u98 Z1948 98),(R (R Z2748 u119 119) u125 125),(R Z3915 u57 57)⟩,⟨Z1069,(R u34 Z2134 34),Z3093,Z4032⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
