import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s1240926 : Store4 := (node (node (node (node (node (lf 17314168838) (lf 66528306159701) (lf 17314168838) (lf 17314168838)) (node (lf 15906218155) (lf 3490135) (lf 15906218155) (lf 15906218155)) (lf 106115490054320) (lf 14765744338)) (node (node (lf 1269787) (lf 136905574121656) (lf 1269787) (lf 1269787)) (node (lf 11437260579666835947542) (lf 3457387) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 6107521035) (lf 139103053766813)) (node (node (lf 123705863938201) (lf 8658034753) (lf 123705863938201) (lf 123705863938201)) (node (lf 136902151184565) (lf 3416479) (lf 136902151184565) (lf 136902151184565)) (lf 16443449557) (lf 15101264032)) (node (node (lf 3288670247) (lf 3326245) (lf 3288670247) (lf 3288670247)) (node (lf 106115557187757) (lf 1785946) (lf 106115557187757) (lf 106115557187757)) (lf 66526426882073) (lf 892973))) (node (node (node (lf 5033517067) (lf 68727597867061) (lf 5033517067) (lf 5033517067)) (node (lf 12953460909) (lf 3318163) (lf 12953460909) (lf 12953460909)) (lf 178126521466952) (lf 68725987057755)) (node (node (lf 14698127515) (lf 14020102025498824769596) (lf 14698127515) (lf 14698127515)) (node (lf 101167352135846) (lf 3482023) (lf 101167352135846) (lf 101167352135846)) (lf 15906611405) (lf 123709890863261)) (node (node (lf 12953329817) (lf 3187075) (lf 12953329817) (lf 12953329817)) (node (lf 11584834534455804051482) (lf 3383707) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 12617996333166656897094) (lf 196819561496614)) (node (node (lf 12416524455) (lf 3375425) (lf 12416524455) (lf 12416524455)) (node (lf 139101174472885) (lf 2064508) (lf 139101174472885) (lf 139101174472885)) (lf 136904298930391) (lf 1657395038865129552))) (node (node (node (lf 1728667) (lf 1135041812513849524) (lf 1728667) (lf 1728667)) (node (lf 12550856883) (lf 3473761) (lf 12550856883) (lf 12550856883)) (lf 14228750536) (lf 68725987057741)) (node (node (lf 1288081174635479066) (lf 139104060407996) (lf 1288081174635479066) (lf 1288081174635479066)) (node (lf 1515577) (lf 3375481) (lf 1515577) (lf 1515577)) (lf 50033618231379) (lf 794719)) (node (node (lf 160532187676712) (lf 3547567) (lf 160532187676712) (lf 160532187676712)) (node (lf 103366643761306) (lf 3506559) (lf 103366643761306) (lf 103366643761306)) (lf 118761685926038) (lf 860201)) (node (node (lf 15637881001) (lf 3195205) (lf 15637881001) (lf 15637881001)) (lf 4362592315) (lf 136904298930377) (lf 1666395641519816754))) (node (node (node (lf 5838675991) (lf 13872528070710125199416) (lf 5838675991) (lf 5838675991)) (node (lf 16443154611) (lf 3424615) (lf 16443154611) (lf 16443154611)) (lf 1646665) (lf 139103322218715)) (node (node (lf 6509830169) (lf 1056893) (lf 6509830169) (lf 6509830169)) (node (lf 106115288719541) (lf 3187075) (lf 106115288719541) (lf 106115288719541)) (lf 16309248211) (lf 106390194929471084095537184)) (node (node (lf 12081004712) (lf 3490079) (lf 12081004712) (lf 12081004712)) (node (lf 68723839311901) (lf 1490998) (lf 68723839311901) (lf 68723839311901)) (lf 53332287348821) (lf 199018853187658)) (node (node (lf 3288703019) (lf 3162443) (lf 3288703019) (lf 3288703019)) (lf 516151) (lf 1794139) (lf 16376553650)))) (node (node (node (node (lf 4764917767) (lf 66528306159669) (lf 4764917767) (lf 4764917767)) (node (lf 12685025453) (lf 3391835) (lf 12685025453) (lf 12685025453)) (lf 106115490054304) (lf 120960977617050)) (node (node (lf 6107144219) (lf 136905573990584) (lf 6107144219) (lf 6107144219)) (node (lf 11437260579116744491030) (lf 3375473) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 1486237360156401674) (lf 139103322218709)) (node (node (lf 12953329821) (lf 1056865) (lf 12953329821) (lf 12953329821)) (node (lf 136902151184553) (lf 3441021) (lf 136902151184553) (lf 136902151184553)) (lf 16443482325) (lf 942179)) (node (node (lf 3825541159) (lf 3162411) (lf 3825541159) (lf 3825541159)) (node (lf 106115557187741) (lf 1835104) (lf 106115557187741) (lf 106115557187741)) (lf 66526963769369) (lf 8389500973))) (node (node (node (lf 1269911) (lf 139104933028083) (lf 1269911) (lf 1269911)) (node (lf 12953460905) (lf 3375457) (lf 12953460905) (lf 12953460905)) (lf 1679561) (lf 53332555816989)) (node (node (lf 8117414157133615939732) (lf 14020102025498287898684) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 101167352135830) (lf 3506545) (lf 101167352135830) (lf 101167352135830)) (lf 6510223437) (lf 139103322218653)) (node (node (lf 15100813465) (lf 3350935) (lf 15100813465) (lf 15100813465)) (node (lf 103916399583387) (lf 3408255) (lf 103916399583387) (lf 103916399583387)) (lf 12617996333166656897046) (lf 1908841)) (node (node (lf 15637749927) (lf 3522881) (lf 15637749927) (lf 15637749927)) (node (lf 106115557073053) (lf 119861129461846) (lf 106115557073053) (lf 106115557073053)) (lf 136903762043033) (lf 1657395038865129520))) (node (node (node (lf 1728691) (lf 1135043461982617780) (lf 1728691) (lf 1728691)) (node (lf 133603213631667) (lf 3490145) (lf 133603213631667) (lf 133603213631667)) (lf 5839069255) (lf 68725987057693)) (node (node (lf 1288081174635479062) (lf 1056831) (lf 1288081174635479062) (lf 1288081174635479062)) (node (lf 31339772813337) (lf 3424633) (lf 31339772813337) (lf 31339772813337)) (lf 63228026216531) (lf 778331)) (node (node (lf 1417385) (lf 3383707) (lf 1417385) (lf 1417385)) (node (lf 102816283967642) (lf 3539327) (lf 102816283967642) (lf 102816283967642)) (lf 14497276054) (lf 8121032745)) (node (node (lf 1342104577746755594) (lf 3293509) (lf 1342104577746755594) (lf 1342104577746755594)) (lf 532543) (lf 123709622395033) (lf 1666395090623021106))) (node (node (node (lf 47832447000599) (lf 13872528070709319761976) (lf 47832447000599) (lf 47832447000599)) (node (lf 12685090997) (lf 3457383) (lf 12685090997) (lf 12685090997)) (lf 5436416071) (lf 123709890977949)) (node (node (lf 6510092321) (lf 8658067553) (lf 6510092321) (lf 6510092321)) (node (lf 106115288719529) (lf 3219847) (lf 106115288719529) (lf 106115288719529)) (lf 14564368595) (lf 106390194929471084095471648)) (node (node (lf 1368103) (lf 3522847) (lf 1368103) (lf 1368103)) (node (lf 68723570810909) (lf 1523770) (lf 68723570810909) (lf 68723570810909)) (lf 53332287348809) (lf 199018853187626)) (node (node (lf 4094009387) (lf 3359063) (lf 4094009387) (lf 4094009387)) (lf 96718788228421268288241696) (lf 51133398278219) (lf 16309174450)))) (node (node (node (node (lf 4765048839) (lf 68727329415253) (lf 4765048839) (lf 4765048839)) (node (lf 15906250925) (lf 3440987) (lf 15906250925) (lf 15906250925)) (lf 106115489988768) (lf 14765744282)) (node (node (lf 50031738724379) (lf 136904768684216) (lf 50031738724379) (lf 50031738724379)) (node (lf 101717107957911) (lf 3441009) (lf 101717107957911) (lf 101717107957911)) (lf 1679437) (lf 123709890928797)) (node (node (lf 15100813469) (lf 1056833) (lf 15100813469) (lf 15100813469)) (node (lf 136902151184537) (lf 3539325) (lf 136902151184537) (lf 136902151184537)) (lf 1761367) (lf 6644359207)) (node (node (lf 3825606697) (lf 3522871) (lf 3825606697) (lf 3825606697)) (node (lf 139101174472891) (lf 1982578) (lf 139101174472891) (lf 139101174472891)) (lf 123709622509781) (lf 15906472108))) (node (node (node (lf 1466519) (lf 136905641320629) (lf 1466519) (lf 1466519)) (node (lf 1466419) (lf 3408225) (lf 1466419) (lf 1466419)) (lf 1745097) (lf 68725718605853)) (node (node (lf 2214813719) (lf 139104597409980) (lf 2214813719) (lf 2214813719)) (node (lf 101167352037526) (lf 3359091) (lf 101167352037526) (lf 101167352037526)) (lf 6510223433) (lf 9298154428528259072156)) (node (node (lf 123708011454617) (lf 3482023) (lf 123708011454617) (lf 123708011454617)) (node (lf 103366643826858) (lf 3441023) (lf 103366643826858) (lf 103366643826858)) (lf 12617996333166656798742) (lf 991337)) (node (node (lf 12416589993) (lf 3547567) (lf 12416589993) (lf 12416589993)) (lf 139101174472877) (lf 136904298930389) (lf 1657395038864932912))) (node (node (node (lf 10537345173) (lf 2039929) (lf 10537345173) (lf 10537345173)) (node (lf 1482805) (lf 3514795) (lf 1482805) (lf 1482805)) (lf 5839052807) (lf 123709890978005)) (node (node (lf 1318945) (lf 210015311609918) (lf 1318945) (lf 1318945)) (node (lf 66524279136281) (lf 3449251) (lf 66524279136281) (lf 66524279136281)) (lf 14698602707) (lf 778327)) (node (node (lf 1482921) (lf 3408159) (lf 1482921) (lf 1482921)) (node (lf 1548349) (lf 1245208) (lf 1548349) (lf 1548349)) (lf 14430126230) (lf 15638003880)) (node (node (lf 1409195) (lf 3342661) (lf 1409195) (lf 1409195)) (lf 4228341815) (lf 136904298930329) (lf 134706483585203))) (node (node (node (lf 14429659287) (lf 136904835801273) (lf 14429659287) (lf 14429659287)) (node (lf 16443187381) (lf 3359083) (lf 16443187381) (lf 16443187381)) (lf 15638143177) (lf 139103053766869)) (node (node (lf 53330676293661) (lf 8658067521) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115288719513) (lf 3375485) (lf 106115288719513) (lf 106115288719513)) (lf 14832804051) (lf 15101296856)) (node (node (lf 3691307015) (lf 3178789) (lf 3691307015) (lf 3691307015)) (node (lf 68723570745373) (lf 1572928) (lf 68723570745373) (lf 68723570745373)) (lf 66526963769431) (lf 1941613)) (node (node (lf 4094042157) (lf 3408215) (lf 4094042157) (lf 4094042157)) (lf 96718788228421268019740704) (lf 12765570287955625001034) (lf 2007157)))) (node (node (node (node (lf 5033385995) (lf 68727597867093) (lf 5033385995) (lf 5033385995)) (node (lf 1450033) (lf 3490139) (lf 1450033) (lf 1450033)) (lf 106115221553312) (lf 1810525)) (node (node (lf 6107389979) (lf 14020102025498824900700) (lf 6107389979) (lf 6107389979)) (node (lf 100617327796375) (lf 3457393) (lf 100617327796375) (lf 100617327796375)) (lf 5436448843) (lf 139103322218701)) (node (node (lf 123708011454621) (lf 3162371) (lf 123708011454621) (lf 123708011454621)) (node (lf 1531963) (lf 3359103) (lf 1531963) (lf 1531963)) (lf 48934106488855) (lf 196819561496646)) (node (node (lf 11879653543) (lf 3391803) (lf 11879653543) (lf 11879653543)) (node (lf 139100906021021) (lf 2031736) (lf 139100906021021) (lf 139100906021021)) (lf 123709622509769) (lf 7047094321))) (node (node (node (lf 1728663) (lf 1117027414004367540) (lf 1728663) (lf 1728663)) (node (lf 102816619602099) (lf 3440993) (lf 102816619602099) (lf 102816619602099)) (lf 1745101) (lf 68725987057749)) (node (node (lf 10551960982613844508694) (lf 139104597278908) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 100617260679318) (lf 3424627) (lf 100617260679318) (lf 100617260679318)) (lf 1728595) (lf 6510338139)) (node (node (lf 15101075617) (lf 3514795) (lf 15101075617) (lf 15101075617)) (node (lf 103366643826842) (lf 3473791) (lf 103366643826842) (lf 103366643826842)) (lf 14497276114) (lf 860233)) (node (node (lf 15637815465) (lf 3178821) (lf 15637815465) (lf 15637815465)) (lf 139101174472861) (lf 123709622493337) (lf 1666395641519816786))) (node (node (node (lf 3691192343) (lf 13872528070710125199448) (lf 3691192343) (lf 3691192343)) (node (lf 7852236853) (lf 3359079) (lf 7852236853) (lf 7852236853)) (lf 1468220762355195910) (lf 123709890977997)) (node (node (lf 6509830173) (lf 8658067577) (lf 6509830173) (lf 6509830173)) (node (lf 66524816023577) (lf 3506553) (lf 66524816023577) (lf 66524816023577)) (lf 16309215443) (lf 106390194929471084095537232)) (node (node (lf 1482925) (lf 3440927) (lf 1482925) (lf 1482925)) (node (lf 68723570860061) (lf 1277980) (lf 68723570860061) (lf 68723570860061)) (lf 1777753) (lf 136355079848104)) (node (node (lf 1417261) (lf 3211591) (lf 1417261) (lf 1417261)) (lf 516155) (lf 136903761928345) (lf 16376553682))) (node (node (node (lf 14429905047) (lf 136905574121688) (lf 14429905047) (lf 14429905047)) (node (lf 16443220149) (lf 3391851) (lf 16443220149) (lf 16443220149)) (lf 6107537483) (lf 139103053766861)) (node (node (lf 10805813401) (lf 1056889) (lf 10805813401) (lf 10805813401)) (node (lf 136902151184567) (lf 3391869) (lf 136902151184567) (lf 136902151184567)) (lf 14832836821) (lf 15101296800)) (node (node (lf 1376423) (lf 3309861) (lf 1376423) (lf 1376423)) (node (lf 106115557187765) (lf 1753174) (lf 106115557187765) (lf 106115557187765)) (lf 53332287348761) (lf 1024109)) (node (node (lf 12684992683) (lf 3424599) (lf 12684992683) (lf 12684992683)) (lf 106115557105825) (lf 12765570287955625000986) (lf 68727597867123)))))
set_option maxRecDepth 65536 in
private def p1240926 : Prog := (q (q (q (q (q (q (q (q (w 0xa5a176c137029d 0x740a842978592 0x54600580ce803b 0xaca135c25104d5) (w 0xad415242ef856a 0x73410b42a58566 0x94c1638234842f 0xb1e16482c684a7)) (q (w 0x17a178c2350516 0x1a605780ab00d2 0x2be11a82c70561 0x85a163c25104b5) (w 0xb4411a40af815e 0x8d412882d285a3 0x9c018425184b6 0x3c607882da84b7))) (q (q (w 0xa9610d82a503d5 0x3e401c80170065 0xafc160828c802f 0xbd614a829285e7) (w 0x9d2133c2c104cd 0xbde13081090496 0x442166c2cd0469 0x41217cc1a70346)) (q (w 0x3b60768231010a 0x95c13fc2b504fd 0x9ee164827a85f7 0x44217ec2a9059d) (w 0xb0415f419f833e 0x93e127825885ff 0x98212cc26f0211 0xa0a125c0510496)))) (q (q (q (w 0x9f613e82618582 0xb6a180c1b505bd 0x6cc17540f781ee 0x36417442eb836a) (w 0x3cc16e430385ae 0xc16128803281e7 0xc1e06f808f0199 0xb9a126c24d054d)) (q (w 0xa720aec2df02ba 0xad4157429d8592 0xab616482ac854f 0x91a157c1b105c5) (w 0xab415842c98572 0x91c00041f183e2 0x6740cf42478492 0xa60148182833b))) (q (q (w 0xa7a0cfc2a90541 0xae413c42498582 0x48e084812304de 0xa6213cc0e5045d) (w 0x59c0884299856a 0x5c4088429f82ca 0x89404e82108543 0x440c042a9843e)) (q (w 0x3c0a742ad830a 0x88c03881d48613 0xb241374223843e 0x142000c1090002) (w 0xa54155426f85ee 0x6d400c802e8557 0x6d604981fa805f 0x6fa12ac2c104a9))))) (q (q (q (q (w 0xbc40dc42c9809e 0x8f406c80fa85e3 0xbde0ef81d8847b 0x212ac2550505) (w 0x5b415042838262 0xa4e15582928543 0x73e0e7812d03d1 0xca155c0cf05b5)) (q (w 0xb52019c14b05f6 0xb2c11a42fb8072 0x39e07382d68617 0xb2a186c18905e1) (w 0x42215fc2bf0582 0x3e416c427584ea 0x8d417e829a8583 0xa0214dc1cd038e))) (q (q (w 0xafc1154281852a 0x9b413242bf846a 0x8d405082d304cb 0x9b601d82dc8143) (w 0x6da064c0d70191 0xa1206bc1e90526 0xb62142c2b3056a 0xa4e07b80f90126)) (q (w 0x52a159c04b05a9 0x4c0fc42b584fe 0x7e613981088027 0x84a139c0b705a9) (w 0x2660fb81fb0132 0xb6a109c0370371 0x39e013802301ce 0xb82143c295050d)))) (q (q (q (w 0x13407942958366 0x5040a181bc8597 0xc3e02780f285fb 0xc460bf802305ad) (w 0x5a10bc23f042d 0x6bc18640178362 0x35e12180d6835f 0x1420d8c25d00a1)) (q (w 0x9c4084405184be 0x97616982348213 0x98a11ac2cf0469 0xaec084425f8572) (w 0x7e614481f88213 0xc420d7c23b035d 0x7da11dc1870352 0x4ec0de426385fa))) (q (q (w 0x98e0888263027a 0xb74138c0bf05b1 0x94064428981ea 0x3260d98252804b) (w 0xba159c1610565 0xd402082d5004e 0x4e00981f68083 0x6fa0fbc0b70479)) (q (w 0x9416b81a90082 0xb44185824f04ce 0x2640d381bc804b 0x2ba020c263021e) (w 0x6a60ab82e10366 0xb9c0fe81fb0526 0xaf2020c0130082 0x7ec14982e10192)))))) (q (q (q (q (q (w 0x8f60ef82268193 0xba40fe81870192 0x6f400980410416 0x4840f181d88193) (w 0x44c0fc828300a2 0x18c059805d038a 0x284051814d0262 0x24c16c801b0296)) (q (w 0xb6c124828104ca 0x9418582d104ba 0x5d416f82eb05aa 0xa4c064815702d2) (w 0x98c09281fb011a 0x10410582e905c2 0x3c034401b8026 0x4c00d81f50582))) (q (q (w 0x33c03f8074801f 0x984185402581a6 0x6cc09782e10476 0x6c13181bd05c2) (w 0x6a41734041801e 0x4c0fe8041001e 0x1a600c814a80bb 0xbac16a82d10502)) (q (w 0x1740b4817505be 0x4bc007804102ae 0x69c164400f8036 0x8dc12082e905ba) (w 0xba200dc26305ce 0x6c10580418472 0x602007c013001e 0x98c0078139032e)))) (q (q (q (w 0x6e13c82e8801f 0x17617b819f0469 0xba03fc1650601 0x11c16a82d70046) (w 0xafa050c035009a 0x58415a40a383be 0x94401740b384ae 0x49605e82d48193)) (q (w 0x5840bf8285042d 0x53c16f412f8266 0x13416a8023025e 0xb5c09e813f030e) (w 0x7fc0ca82e1034a 0x68c174800f05ca 0x9cc10c412f8222 0xb0c12982ef0596))) (q (q (w 0xb741818229057a 0x4fc0c381c1025e 0x3c17281ff034a 0x73408881a305d2) (w 0x4440ca82e10366 0x5fc13e814a825f 0x4c609981610032 0x4f6099802302fd)) (q (w 0x88a097c12f05cd 0x4bc0888143027e 0x4fe07c8270825f 0x30606080c300b1) (w 0x8c017825502fd 0xbe01a804d05aa 0x30e16d80f10511 0x162078c12f0379))))) (q (q (q (q (w 0x414117809d00da 0xb5204ec0ed0206 0xb14025826b03ee 0xb740c680d90452) (w 0x2ca025c03503fe 0xb5409980a10032 0x4bc0df404d809a 0x36613d80688167)) (q (w 0x8c098818d0035 0x11416b80f701e6 0x3ec06c82688037 0xba405b822f01aa) (w 0x6c026804b05ba 0x4cc02282d7006a 0x50416f82d50166 0x3c40ab816502de))) (q (q (w 0xb94173812f0222 0xc3c059401b801e 0x6fc01a80c88047 0xb7c16a81830042) (w 0x3c40b2813b02de 0x44400d82e10046 0x1fc0de401b825e 0x6e09781110036)) (q (w 0x44400d816d01e1 0x8e0bd81ee8037 0x162025c30902a5 0x1fe074804d8116) (w 0x342059c1ff0479 0xbcc11540b781ca 0xb7406282d48193 0x34609a814e818b)))) (q (q (q (w 0x1ca06cc1cb03d1 0x6a039c1b104be 0x402074c10d021e 0x5ac17d40ed81c2) (w 0x52c016817e81e3 0xb44016c281050e 0x3ee16f8133035e 0x3c60ab80f1035d)) (q (w 0x3ea086c0210061 0x48a078c15701e2 0x76c10280fb8012 0x4ac02e8111844e) (w 0x6dc0e181df025a 0xc2c14582bd0492 0xb940ab80f104a6 0xbc2078c2e305d2))) (q (q (w 0x55c17181238072 0xbc2097c16b05aa 0xb609982d1005a 0xb94171812f05be) (w 0x674156412f82ae 0x55c091413182ee 0x4bc170813105aa 0x9ba078c0f105c6)) (q (w 0x3c4025412380c2 0x72c08a81c6825f 0x7bc0fe821f048e 0x1c08f82590386) (w 0xa64153817d02fe 0xb340ad8159050e 0xb94099802d05a2 0x3c4171812f05be))))))) (q (q (q (q (q (q (w 0x1740ef8110800f 0xc2c1248253057a 0xb8406882de805b 0x36609380d88223) (w 0x73c0fe802d043e 0x70c02e81df044e 0x45612982bd0546 0xdc17881470609)) (q (w 0x49e15681a105ae 0xa640e181cb038e 0x312097c2e5059a 0xbc40f3815f01fa) (w 0x94c14582690376 0xf406240fd8162 0x71c16b80fd0072 0xa6415681270342))) (q (q (w 0xba40978225059a 0xb8408881c3022a 0x3c4171800705ca 0x1413b8116800f) (w 0x4ac10081c90212 0xa6c05781cd025a 0x70c0db82cd0532 0x51417382530516)) (q (w 0x140ab804a800b 0x1e40ed400585ca 0x18c02881e103d6 0x80c10d81c903f2) (w 0x734096812b0402 0xac415181c3015e 0x924166829904a6 0x140ae81b70616)))) (q (q (q (w 0xb9417382530516 0x1fa002c00705c6 0x2c408381030112 0x40a003c21b05ba) (w 0x2fc081403d8086 0x18e0fe801280a3 0x77c12982bd044e 0x4a03cc00505d2)) (q (w 0xb9c03c807f8416 0x1941254079800a 0x9d40f5821b00fa 0xa8c158812b025a) (w 0x28c06b8209040e 0x7340ef80af04a6 0x19603c82e305d2 0xd401d82b1000d))) (q (q (w 0x1940e682f104a6 0x72003c2e300f2 0x5740b182d5026e 0x1c03c8157042a) (w 0xaaa002c00505c6 0x1e01080e7004e 0x9340ed81cf01f5 0xc2c11a805d0492)) (q (w 0x6440c781df0386 0xb9417180050312 0x4e4014401d85d2 0x64c17082d7003a) (w 0x61c17182e90312 0x244003401d800a 0x96c00b82db05b2 0xfc01540078062))))) (q (q (q (q (w 0xc416a80e7002a 0xb5c00e8187000e 0xb4412780050316 0xb44127810d05c6) (w 0x4340c2400785c2 0x1c0c382d1049e 0x2bc1734007800a 0x79200ac1fd0416)) (q (w 0x4cc0a44017821e 0x9b4077809c8043 0x7401b82d7006a 0xb8c0028187000e) (w 0x1e0ff80ae800b 0x6600c81330065 0xc08982050001 0x4cc01081ef0296))) (q (q (w 0x60ab816905be 0x1ec102811b0245 0x71c0e481eb012e 0x72c051822703d2) (w 0x40de82a9030e 0x934090811f03b6 0xa64153824905fe 0xc2c11a805d0502)) (q (w 0xb940e182d1059a 0xba40ef800501d2 0x6f402281ac8003 0x42c0b880038382) (w 0x140748001001e 0x8c02e400185c2 0xb840e181ff0166 0xc2c17f82cd054e)))) (q (q (q (w 0x76174800105ce 0xb9c0ab8063015d 0xc00e82e50002 0x74172800f0216) (w 0xab2000c00501d2 0xb9a001c2a1032e 0x140ab8003000e 0xe17482e50002)) (q (w 0x46415480d90059 0x65c059801b05ce 0x93400181bd030e 0xc2c11a805d05fe) (w 0x1407482e50386 0x40bc82e903be 0x5c409c80988007 0xc007800101d2))) (q (q (w 0x13c16e4003800a 0x66c0518303000f 0xc0e081bd030e 0x600282e90002) (w 0xd416f801905a9 0x1400082f9037e 0x140b8816902ea 0x39c018400382ae)) (q (w 0xbe40df822f006a 0x97416380050002 0xb6404680a88033 0xb5409980b503e6) (w 0x640b3817305be 0x72410d805b0162 0xbbc0e181cd03fa 0xb340578299054e)))))) (q (q (q (q (q (w 0xb94002800305ce 0x4f2001c15705c2 0x12c16882df050e 0xb5c172818705c2) (w 0x1400181bd0356 0x5400940038002 0x66001800102ae 0x6e001807f0001)) (q (w 0xb7c00982b30029 0x70400d82e705da 0x1400180010032 0x4e0cc82ac8007) (w 0x600280010006 0x2001c133005d 0x10400040058486 0x11c00182d6802b))) (q (q (w 0x95c13f80688007 0x91416e40198142 0x6fc09980190037 0xbe416f82d505ca) (w 0x5c40b48175001e 0x1417182e10002 0xb9a007c157002a 0x3e000800f047e)) (q (w 0xb94025800305bd 0x61c00781c105c2 0x6f403f800505c6 0x5400282e3001e) (w 0x1a001c0010036 0x400182e70482 0x14171800f0382 0x90c00982e28007)))) (q (q (q (w 0xc000823905d2 0x16406f80f68003 0x40c03780830007 0xb5a002c21d020e) (w 0x38c07b40078086 0x64c06481b8801f 0x40406a800f05ae 0x8cc0ea806f03be)) (q (w 0x400280350002 0x4740ab82e305d2 0x37c02c4005843a 0x77c115401381da) (w 0x6e414682ff002b 0x6600782d70326 0x41c080803501aa 0x8cc0eb806f00e2))) (q (q (w 0x55c17182e90002 0x842002c005023a 0x92a00dc2210282 0x4ac096827503a2) (w 0x7b406d80dd040a 0x77c0f5822b044e 0xa44146824d05fe 0xf416b81930372)) (q (w 0x21c0ab82e90466 0x408180350202 0x22402c401d85ca 0x884106808b0043) (w 0x141718101003a 0x8e04f8220803b 0x8cc00cc0350031 0x9e06a82e90002))))) (q (q (q (q (w 0x9c08380830099 0xb8c00e802302ae 0x4fc0004005800a 0x8e0448104803b) (w 0x2aa002c01d0009 0x37413740278016 0x4ac09681d3040e 0x7b40f582270456)) (q (w 0xa44146824d05fe 0x1640c980950372 0x22c021808905ae 0xd404380010466) (w 0xb8c080810303be 0xa014c2e702ae 0x20c00080038116 0xbd4109402b820e))) (q (q (w 0x35400c802a805b 0xb8c00082330052 0x12416a401982ae 0xb6405c80208053) (w 0x414036800101f2 0x86c01682b68043 0x2c40ab80010466 0x3d405d82d88057)) (q (w 0x38c07582db00b2 0x64c015402d8136 0x8401682d7039a 0xb6021802b8002) (w 0xa3c17781cd0435 0x64c018c1b9005f 0xac01a802d05ae 0x2c40ab80010466)))) (q (q (q (w 0xba400282e70032 0x3c16b400585c6 0x8cc059400f8326 0x64c00340198002) (w 0xe409282d8800f 0xa015c1b901f2 0xe08181070106 0x77c0f5402d8002)) (q (w 0xa4412682250396 0xd400082330372 0x9c0674033810e 0xb9c00c82e50526) (w 0x3dc07c82d90066 0x8cc0dc828d05fe 0xb40008101006a 0x6617482e3000a))) (q (q (w 0xbfc00c80d50029 0x411981b9051a 0xba4171802d006a 0x23c02f80a8802b) (w 0x894037808900b2 0x407b80f905b2 0xb9c0b180288033 0x660808019004f)) (q (w 0x894035801f0159 0x3e400982df05b2 0x12416a80f702be 0x9c00c80ff0002) (w 0xb8c002802d002a 0xb8c174802d000e 0x4e04480c0800b 0x560008233005d)))))))) (q (q (q (q (q (w 0x6606180e10181 0x6417380150055 0x2c400082330042 0x540078020802b) (w 0x2f4160400f8002 0xb9c0b182d5002b 0x640098104803f 0x3e000800f003e)) (q (w 0x2c400082330061 0x3c00e82e7006a 0x1c17482e3000a 0xba41718005001e) (w 0x58c00e82e6800f 0x1400a82d5000e 0x83a002c2e30002 0x1e118822d0286))) (q (q (w 0x792007c1f10431 0x402009c22f0252 0x2fc112401581ca 0x1615780048033) (w 0x7605d80b900b1 0x7e02b8075060d 0x33a010c0930151 0x38401140278022)) (q (w 0x13c160801d01ee 0x740278002803b 0x22c04780588007 0x8cc007401d8112) (w 0x4e009822c801f 0x4c0038017041d 0x4c04280068027 0x6600d8018802f)))) (q (q (q (w 0x33200dc0f70001 0x2fc054402381ca 0xae07280128053 0x19c03780210031) (w 0x6d200cc0bb00aa 0x860728093004e 0x162006c00d02a1 0x20401540278102)) (q (w 0xae0728007016e 0x20c06f801900b1 0x1400180008033 0x18400480728007) (w 0xa740e481d903b6 0xa9410182b1052e 0x2340b0800f0436 0x2c405e802305aa))) (q (q (w 0x1dc07681dd004e 0x1c00b81c300a6 0x394063801f0026 0x417381cd05ca) (w 0x552004c00305be 0x9c01180a50022 0x1c00b805301da 0x39400f802b0026)) (q (w 0xc01080030012 0xa7c15740038036 0x261568294800f 0x240cb800701a1) (w 0x1e14a8301055e 0x1c00140018002 0x14400c81068007 0x1e02880e5017e))))) (q (q (w 0x26053800b01a5 0x2406580a70049 0xa40014009801a 0x24400480f30466) (w 0x2607c82d901ee 0x3cc16082330005 0x1400e80148007 0x1c18780bf0156)) (w 0x3cc16080090006 0x101ee 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1240926 : (runProg 5 (evenMask 217) (s1240926,get4 s1240926 0) p1240926).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  intro h23 h59 h61 h71 h72 h103 h119 h125
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u69 := (R u103 (R u72 (R u71 Z330 71) 72) 103)
  have u67 := (R u103 (R u72 (R u71 Z333 71) 72) 103)
  have u79 := (R u103 (R u72 (R u71 Z335 71) 72) 103)
  have u87 := (R u103 (R u72 (R u71 Z336 71) 72) 103)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u104 := (R u119 (R u103 (R u71 Z1994 71) 103) 119)
  have u101 := (R u119 (R u103 (R u71 Z2000 71) 103) 119)
  have u99 := (R u119 (R u103 (R u71 Z2003 71) 103) 119)
  have u55 := (R u119 Z2806 119)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u119 Z3250 119) 127)
  have u123 := (R u127 (R u119 Z3257 119) 127)
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u95 := (R u127 (R u119 Z3261 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3963 u23 23) u79 79) u87 87)
  have u17 := (R (R Z3981 u23 23) u87 87)
  have u81 := (R (R Z3982 u23 23) u87 87)
  have u33 := (R (R Z4020 u23 23) u87 87)
  have u97 := (R (R Z4021 u23 23) u87 87)
  have u50 := (R (R Z4026 u23 23) u87 87)
  have u114 := (R (R Z4027 u23 23) u87 87)
  have u73 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u81 81) u97 97)
  have u9 := (R u73 Z406 73)
  have u120 := (R u127 (R u119 (R u103 Z2840 103) 119) 127)
  have u117 := (R u127 (R u119 (R u103 Z2846 103) 119) 127)
  have u115 := (R u127 (R u119 (R u103 Z2849 103) 119) 127)
  have u51 := (R (R (R Z4028 u23 23) u87 87) u115 115)
  have u53 := (R (R (R Z4029 u23 23) u87 87) u117 117)
  have u56 := (R (R (R Z4030 u23 23) u87 87) u120 120)
  have u113 := (R (R (R (R (R Z2537 u81 81) u97 97) u114 114) u115 115) u117 117)
  have good : Claims4 f s1240926 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33),Z2968,(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33)⟩,⟨(R u82 Z1109 82),Z3722,(R u82 Z1109 82),(R u82 Z1109 82)⟩,(R (R Z1654 u95 95) u128 128),(R (R (R Z2323 u101 101) u111 111) u125 125)⟩,⟨⟨Z618,(R (R Z3119 u123 123) u128 128),Z618,Z618⟩,⟨(R Z1364 u59 59),Z3806,(R Z1364 u59 59),(R Z1364 u59 59)⟩,(R u53 Z1872 53),Z2365⟩,⟨⟨Z816,(R u63 Z3271 63),Z816,Z816⟩,⟨Z1433,Z3875,Z1433,Z1433⟩,(R u98 Z2157 98),(R (R (R Z2486 u104 104) u111 111) u128 128)⟩,⟨⟨(R u18 Z971 18),Z3496,(R u18 Z971 18),(R u18 Z971 18)⟩,⟨Z1528,(R (R Z4024 u23 23) u87 87),Z1528,Z1528⟩,Z2233,(R u56 (R u53 Z2757 53) 56)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z2978,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u72 Z1222 72),Z3756,(R u72 Z1222 72),(R u72 Z1222 72)⟩,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2332⟩,⟨⟨(R u73 Z651 73),(R Z3200 u61 61),(R u73 Z651 73),(R u73 Z651 73)⟩,⟨(R (R Z1389 u95 95) u123 123),Z3830,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,(R u98 Z1948 98),Z2370⟩,⟨⟨(R u72 Z820 72),Z3318,(R u72 Z820 72),(R u72 Z820 72)⟩,⟨(R Z1470 u61 61),Z3881,(R Z1470 u61 61),(R Z1470 u61 61)⟩,(R Z2191 u59 59),(R (R (R u51 Z2616 51) u55 55) u59 59)⟩,⟨⟨(R u82 Z998 82),Z3614,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z1539,(R (R Z4033 u23 23) u87 87),Z1539,Z1539⟩,Z2255,(R u56 (R Z2880 u55 55) 56)⟩⟩,⟨⟨⟨(R u73 (R u65 Z450 65) 73),(R Z3016 u114 114),(R u73 (R u65 Z450 65) 73),(R u73 (R u65 Z450 65) 73)⟩,⟨(R u73 Z1273 73),Z3761,(R u73 Z1273 73),(R u73 Z1273 73)⟩,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2343⟩,⟨⟨(R u15 (R Z748 u7 7) 15),(R (R Z3227 u125 125) u128 128),(R u15 (R Z748 u7 7) 15),(R u15 (R Z748 u7 7) 15)⟩,⟨Z1394,Z3858,Z1394,Z1394⟩,Z2065,(R u63 (R u15 Z2392 15) 63)⟩,⟨⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z3339,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R (R Z1497 u95 95) u125 125),Z3885,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,(R (R Z2219 u111 111) u123 123),(R u56 (R u51 Z2654 51) 56)⟩,⟨⟨(R u82 Z1011 82),Z3633,(R u82 Z1011 82),(R u82 Z1011 82)⟩,(R u63 Z1557 63),Z2266,(R (R Z2934 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u15 Z519 15),(R Z3093 u59 59),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u82 Z1323 82),Z3787,(R u82 Z1323 82),(R u82 Z1323 82)⟩,Z1799,Z2358⟩,⟨⟨(R u15 Z784 15),(R u63 (R u56 Z3266 56) 63),(R u15 Z784 15),(R u15 Z784 15)⟩,⟨Z1421,Z3866,Z1421,Z1421⟩,(R u73 Z2109 73),Z2458⟩,⟨⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z3465,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1516,(R (R Z4017 u23 23) u87 87),Z1516,Z1516⟩,Z2224,(R (R (R u53 Z2721 53) u55 55) u61 61)⟩,⟨⟨(R u18 Z1077 18),Z3661,(R u18 Z1077 18),(R u18 Z1077 18)⟩,(R u63 (R u15 Z1572 15) 63),Z2276,(R (R (R Z2960 u113 113) u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z2969,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u82 Z1113 82),Z3735,(R u82 Z1113 82),(R u82 Z1113 82)⟩,(R (R Z1655 u95 95) u128 128),(R (R Z2325 u111 111) u125 125)⟩,⟨⟨(R u15 Z622 15),(R (R Z3120 u123 123) u128 128),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1367 u59 59),Z3826,(R Z1367 u59 59),(R Z1367 u59 59)⟩,(R (R Z1874 u33 33) u39 39),Z2367⟩,⟨⟨(R u72 Z817 72),(R u63 (R u56 Z3272 56) 63),(R u72 Z817 72),(R u72 Z817 72)⟩,⟨Z1438,Z3876,Z1438,Z1438⟩,(R u98 Z2160 98),(R u53 (R u51 Z2499 51) 53)⟩,⟨⟨(R u18 Z972 18),Z3517,(R u18 Z972 18),(R u18 Z972 18)⟩,⟨Z1529,(R (R Z4025 u23 23) u87 87),Z1529,Z1529⟩,Z2242,(R u53 Z2762 53)⟩⟩,⟨⟨⟨(R u73 (R u65 Z443 65) 73),Z2992,(R u73 (R u65 Z443 65) 73),(R u73 (R u65 Z443 65) 73)⟩,⟨(R u72 Z1225 72),Z3758,(R u72 Z1225 72),(R u72 Z1225 72)⟩,(R u98 Z1735 98),Z2333⟩,⟨⟨Z720,(R Z3201 u61 61),Z720,Z720⟩,⟨(R (R Z1390 u95 95) u123 123),Z3831,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,(R u56 Z2025 56),Z2371⟩,⟨⟨(R u72 Z821 72),Z3328,(R u72 Z821 72),(R u72 Z821 72)⟩,⟨Z1481,Z3882,Z1481,Z1481⟩,(R Z2193 u59 59),Z2647⟩,⟨⟨(R u82 Z1000 82),Z3619,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z1540,Z4114,Z1540,Z1540⟩,Z2259,(R u56 (R Z2881 u55 55) 56)⟩⟩,⟨⟨⟨(R u73 (R u65 Z452 65) 73),(R Z3017 u114 114),(R u73 (R u65 Z452 65) 73),(R u73 (R u65 Z452 65) 73)⟩,⟨Z1274,Z3762,Z1274,Z1274⟩,(R u51 Z1754 51),Z2345⟩,⟨⟨(R u15 (R Z749 u7 7) 15),(R u63 Z3236 63),(R u15 (R Z749 u7 7) 15),(R u15 (R Z749 u7 7) 15)⟩,⟨Z1397,Z3860,Z1397,Z1397⟩,Z2076,(R u63 (R u15 Z2398 15) 63)⟩,⟨⟨(R u82 Z906 82),Z3341,(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R (R Z1499 u95 95) u125 125),Z3886,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,(R (R (R Z2221 u99 99) u111 111) u123 123),(R u56 Z2665 56)⟩,⟨⟨(R (R Z1044 u17 17) u23 23),Z3639,(R (R Z1044 u17 17) u23 23),(R (R Z1044 u17 17) u23 23)⟩,(R u63 (R u15 Z1563 15) 63),Z2267,(R (R Z2938 u59 59) u61 61)⟩⟩,⟨⟨⟨Z522,(R Z3096 u59 59),Z522,Z522⟩,⟨(R u82 Z1325 82),Z3789,(R u82 Z1325 82),(R u82 Z1325 82)⟩,(R u34 Z1800 34),Z2359⟩,⟨⟨(R u15 Z787 15),(R u63 Z3267 63),(R u15 Z787 15),(R u15 Z787 15)⟩,⟨Z1425,Z3868,Z1425,Z1425⟩,(R u98 Z2145 98),Z2459⟩,⟨⟨Z917,Z3467,Z917,Z917⟩,⟨Z1519,(R (R Z4018 u23 23) u87 87),Z1519,Z1519⟩,Z2228,(R (R (R u53 Z2722 53) u55 55) u61 61)⟩,⟨⟨(R u18 Z1081 18),Z3716,(R u18 Z1081 18),(R u18 Z1081 18)⟩,Z1629,Z2281,(R (R (R Z2964 u113 113) u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z2971,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u82 Z1115 82),Z3737,(R u82 Z1115 82),(R u82 Z1115 82)⟩,(R (R Z1656 u95 95) u128 128),(R (R (R Z2326 u101 101) u111 111) u125 125)⟩,⟨⟨Z628,(R (R Z3122 u123 123) u128 128),Z628,Z628⟩,⟨Z1370,Z3828,Z1370,Z1370⟩,Z1905,Z2368⟩,⟨⟨(R u72 Z818 72),(R u63 (R u56 Z3273 56) 63),(R u72 Z818 72),(R u72 Z818 72)⟩,⟨Z1439,Z3879,Z1439,Z1439⟩,Z2170,(R u51 Z2610 51)⟩,⟨⟨(R u18 Z981 18),Z3579,(R u18 Z981 18),(R u18 Z981 18)⟩,⟨Z1530,(R (R Z4031 u23 23) u87 87),Z1530,Z1530⟩,Z2250,(R (R (R Z2802 u114 114) u117 117) u120 120)⟩⟩,⟨⟨⟨(R u73 (R u65 Z446 65) 73),Z2995,(R u73 (R u65 Z446 65) 73),(R u73 (R u65 Z446 65) 73)⟩,⟨Z1235,Z3759,Z1235,Z1235⟩,(R u98 Z1736 98),Z2339⟩,⟨⟨(R u15 Z725 15),(R (R Z3225 u125 125) u128 128),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R (R Z1392 u95 95) u123 123),Z3833,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,(R u56 Z2028 56),Z2380⟩,⟨⟨Z822,Z3335,Z822,Z822⟩,⟨(R (R Z1495 u95 95) u125 125),Z3883,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,(R Z2195 u59 59),(R u56 (R u51 Z2652 51) 56)⟩,⟨⟨(R u82 Z1007 82),Z3620,(R u82 Z1007 82),(R u82 Z1007 82)⟩,Z1541,Z2261,(R u56 (R Z2883 u55 55) 56)⟩⟩,⟨⟨⟨(R u73 Z486 73),Z3071,(R u73 Z486 73),(R u73 Z486 73)⟩,⟨Z1288,Z3763,Z1288,Z1288⟩,(R u51 Z1766 51),Z2356⟩,⟨⟨Z777,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z777,Z777⟩,⟨Z1404,Z3861,Z1404,Z1404⟩,(R u73 Z2103 73),(R u63 (R u15 Z2401 15) 63)⟩,⟨⟨(R u82 Z907 82),Z3462,(R u82 Z907 82),(R u82 Z907 82)⟩,⟨Z1500,(R (R Z3922 u23 23) u87 87),Z1500,Z1500⟩,(R (R (R Z2222 u99 99) u111 111) u123 123),(R (R (R Z2696 u114 114) u115 115) u120 120)⟩,⟨⟨(R (R (R (R Z1072 u69 69) u81 81) u87 87) u117 117),Z3641,(R (R (R (R Z1072 u69 69) u81 81) u87 87) u117 117),(R (R (R (R Z1072 u69 69) u81 81) u87 87) u117 117)⟩,(R u63 Z1566 63),Z2268,Z2948⟩⟩,⟨⟨⟨(R u73 Z542 73),Z3117,(R u73 Z542 73),(R u73 Z542 73)⟩,⟨(R u82 Z1329 82),Z3801,(R u82 Z1329 82),(R u82 Z1329 82)⟩,(R u98 Z1839 98),Z2361⟩,⟨⟨Z793,(R u63 Z3268 63),Z793,Z793⟩,⟨Z1426,Z3873,Z1426,Z1426⟩,(R u98 Z2148 98),(R (R (R Z2482 u104 104) u111 111) u128 128)⟩,⟨⟨(R u51 Z937 51),Z3488,(R u51 Z937 51),(R u51 Z937 51)⟩,⟨Z1520,(R (R Z4019 u23 23) u87 87),Z1520,Z1520⟩,Z2229,Z2753⟩,⟨⟨(R u18 Z1087 18),Z3718,(R u18 Z1087 18),(R u18 Z1087 18)⟩,Z1631,(R Z2297 u61 61),Z2965⟩⟩⟩,⟨⟨⟨⟨(R u1 Z212 1),Z2977,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1182,Z3739,Z1182,Z1182⟩,(R (R Z1657 u95 95) u128 128),Z2329⟩,⟨⟨(R u15 Z634 15),(R Z3198 u61 61),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1381,Z3829,Z1381,Z1381⟩,(R u34 Z1906 34),Z2369⟩,⟨⟨Z819,Z3317,Z819,Z819⟩,⟨Z1447,Z3880,Z1447,Z1447⟩,Z2179,(R (R (R u51 Z2615 51) u55 55) u59 59)⟩,⟨⟨(R u82 Z997 82),Z3591,(R u82 Z997 82),(R u82 Z997 82)⟩,⟨Z1536,(R (R Z4032 u23 23) u87 87),Z1536,Z1536⟩,Z2254,(R u56 Z2878 56)⟩⟩,⟨⟨⟨(R u73 (R u65 Z447 65) 73),(R Z3015 u114 114),(R u73 (R u65 Z447 65) 73),(R u73 (R u65 Z447 65) 73)⟩,⟨Z1262,Z3760,Z1262,Z1262⟩,(R u98 Z1739 98),Z2341⟩,⟨⟨(R u15 Z747 15),(R (R Z3226 u125 125) u128 128),(R u15 Z747 15),(R u15 Z747 15)⟩,⟨(R (R Z1393 u95 95) u123 123),Z3837,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,Z2064,(R u63 Z2385 63)⟩,⟨⟨(R u72 Z823 72),Z3337,(R u72 Z823 72),(R u72 Z823 72)⟩,⟨(R (R Z1496 u95 95) u125 125),Z3884,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,(R (R (R Z2217 u99 99) u111 111) u123 123),(R u56 (R u51 Z2653 51) 56)⟩,⟨⟨(R u82 Z1009 82),Z3632,(R u82 Z1009 82),(R u82 Z1009 82)⟩,Z1542,Z2262,(R (R Z2933 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u15 Z518 15),(R Z3092 u59 59),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u18 Z1306 18),Z3784,(R u18 Z1306 18),(R u18 Z1306 18)⟩,(R (R Z1768 u33 33) u39 39),Z2357⟩,⟨⟨(R u15 Z781 15),(R u63 Z3265 63),(R u15 Z781 15),(R u15 Z781 15)⟩,⟨Z1413,Z3863,Z1413,Z1413⟩,(R u73 Z2106 73),Z2456⟩,⟨⟨(R u82 Z910 82),Z3463,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1510,(R (R Z3943 u23 23) u87 87),Z1510,Z1510⟩,Z2223,(R (R Z2699 u114 114) u120 120)⟩,⟨⟨Z1076,Z3644,Z1076,Z1076⟩,(R u63 (R u15 Z1569 15) 63),Z2269,(R (R (R Z2959 u113 113) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u73 Z554 73),(R (R Z3118 u123 123) u128 128),(R u73 Z554 73),(R u73 Z554 73)⟩,⟨(R u82 Z1332 82),Z3803,(R u82 Z1332 82),(R u82 Z1332 82)⟩,(R u53 Z1860 53),Z2363⟩,⟨⟨(R u72 Z814 72),(R u63 (R u56 Z3269 56) 63),(R u72 Z814 72),(R u72 Z814 72)⟩,⟨Z1427,Z3874,Z1427,Z1427⟩,(R u98 Z2154 98),(R (R (R Z2485 u104 104) u111 111) u128 128)⟩,⟨⟨(R (R (R (R Z966 u67 67) u81 81) u87 87) u115 115),Z3495,(R (R (R (R Z966 u67 67) u81 81) u87 87) u115 115),(R (R (R (R Z966 u67 67) u81 81) u87 87) u115 115)⟩,⟨Z1527,(R (R Z4023 u23 23) u87 87),Z1527,Z1527⟩,Z2230,(R u56 (R u53 Z2755 53) 56)⟩,⟨⟨(R u82 Z1107 82),Z3719,(R u82 Z1107 82),(R u82 Z1107 82)⟩,Z1646,(R Z2299 u61 61),Z2966⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1240926 ok1240926)
