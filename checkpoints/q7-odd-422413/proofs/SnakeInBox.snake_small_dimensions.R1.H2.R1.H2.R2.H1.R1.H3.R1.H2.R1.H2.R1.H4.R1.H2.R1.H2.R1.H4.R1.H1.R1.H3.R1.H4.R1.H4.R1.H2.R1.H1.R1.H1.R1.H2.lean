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
private def s1240926 : Store4 := (node (node (node (node (node (lf 90119) (lf 62128917192781) (lf 1711436585663037532) (lf 90119)) (node (lf 53330676293657) (lf 123709622509769) (lf 3227973) (lf 53330676293657)) (node (lf 7852204085) (lf 1859683) (lf 3277173) (lf 7852204085)) (node (lf 35738222010417) (lf 7584211047) (lf 136354475212896) (lf 35738222010417))) (node (node (lf 1466523) (lf 120410953392339) (lf 2072769) (lf 1466523)) (node (lf 15436415143) (lf 121510733439179) (lf 3473751) (lf 15436415143)) (node (lf 101167352037526) (lf 13208364209916567371846) (lf 3441021) (lf 101167352037526)) (node (lf 14228750536) (lf 16175177937) (lf 14228750536) (lf 14228750536))) (node (node (lf 31338296188951) (lf 16443449557) (lf 3359007) (lf 31338296188951)) (node (lf 12483657899) (lf 123709890978005) (lf 3228003) (lf 12483657899)) (node (lf 9150449853405299277976) (lf 13282160193960348811304) (lf 1490998) (lf 9150449853405299277976)) (node (lf 15638012103) (lf 68727597867123) (lf 15638012103) (lf 15638012103))) (node (node (lf 51131384569883) (lf 118761685827734) (lf 3424567) (lf 51131384569883)) (node (lf 62126769446953) (lf 6376087639) (lf 3506539) (lf 62126769446953)) (node (lf 68723839311901) (lf 129758144315562) (lf 136351656640566) (lf 68723839311901)) (node (lf 1679437) (lf 1135043461982617780) (lf 1679437) (lf 1679437)))) (node (node (node (lf 13490135177) (lf 1712333) (lf 16980549869) (lf 13490135177)) (node (lf 15100813469) (lf 136903762043033) (lf 3162439) (lf 15100813469)) (node (lf 16443220149) (lf 194621209395299) (lf 3375481) (lf 16443220149)) (node (lf 11806208975238779502624) (lf 62129856946281) (lf 136355146301546) (lf 11806208975238779502624))) (node (node (lf 10537345173) (lf 14698586323) (lf 1974497) (lf 10537345173)) (node (lf 3825541159) (lf 120410617757850) (lf 3391835) (lf 3825541159)) (node (lf 66524816023607) (lf 128108608643271) (lf 3408255) (lf 66524816023607)) (node (lf 1468220762355195910) (lf 1666395641519816786) (lf 1468220762355195910) (lf 1468220762355195910))) (node (node (lf 7969822190145161560200) (lf 1761367) (lf 3178789) (lf 7969822190145161560200)) (node (lf 4094009387) (lf 121510733455517) (lf 3408231) (lf 4094009387)) (node (lf 11584834534455804051482) (lf 132506789404841) (lf 1785946) (lf 11584834534455804051482)) (node (lf 15638012041) (lf 68727329415221) (lf 15638012041) (lf 15638012041))) (node (node (lf 8117414155484147122316) (lf 66526426882133) (lf 3359035) (lf 8117414155484147122316)) (node (lf 1466419) (lf 53332555800657) (lf 3162479) (lf 1466419)) (node (lf 106115557187757) (lf 62129722712109) (lf 131953878499386) (lf 106115557187757)) (node (lf 14832738507) (lf 1693419988130267224) (lf 14832738507) (lf 14832738507)))) (node (node (node (lf 1712265) (lf 16175079633) (lf 1139544861982818492) (lf 1712265)) (node (lf 1417385) (lf 9150593986187843240136) (lf 3195211) (lf 1417385)) (node (lf 34638441930791) (lf 16242262243) (lf 3473785) (lf 34638441930791)) (node (lf 12953526433) (lf 62129856716849) (lf 12953526433) (lf 12953526433))) (node (node (lf 5838675991) (lf 16309215443) (lf 3326211) (lf 5838675991)) (node (lf 11879653543) (lf 68725987057755) (lf 3318163) (lf 11879653543)) (node (lf 66524816023577) (lf 127558852591782) (lf 3539327) (lf 66524816023577)) (node (lf 127008023060679) (lf 134706483716307) (lf 127008023060679) (lf 127008023060679))) (node (node (lf 3959644171) (lf 47834326425623) (lf 3326247) (lf 3959644171)) (node (lf 11879686315) (lf 139103322218709) (lf 3178857) (lf 11879686315)) (node (lf 103366643826842) (lf 1925227) (lf 1966192) (lf 103366643826842)) (node (lf 58829979607051) (lf 13724936101522781667380) (lf 58829979607051) (lf 58829979607051))) (node (node (lf 1288081174635479062) (lf 66526426882121) (lf 3375425) (lf 1288081174635479062)) (node (lf 12550840499) (lf 12986944728738600517712) (lf 3408241) (lf 12550840499)) (node (lf 139100905971869) (lf 13429788191944845393964) (lf 123159932829786) (lf 139100905971869)) (node (lf 15906513101) (lf 16712114409) (lf 15906513101) (lf 15906513101)))) (node (node (node (lf 1728661) (lf 50033618231379) (lf 210014103650366) (lf 1728661)) (node (lf 1368103) (lf 12765570287955625001034) (lf 3277139) (lf 1368103)) (node (lf 11437260579116744491030) (lf 61029942616103) (lf 3219847) (lf 11437260579116744491030)) (node (lf 178126521466952) (lf 13577312605488510992464) (lf 178126521466952) (lf 178126521466952))) (node (node (lf 12282175639) (lf 14564368595) (lf 3482023) (lf 12282175639)) (node (lf 15637881001) (lf 68725718605853) (lf 3490145) (lf 15637881001)) (node (lf 106115288719513) (lf 62129454243913) (lf 128653061865496) (lf 106115288719513)) (node (lf 5973286983) (lf 134156727894194) (lf 5973286983) (lf 5973286983))) (node (node (lf 14698127515) (lf 12617996332616565440534) (lf 3195187) (lf 14698127515)) (node (lf 15906349229) (lf 9298167940976408625308) (lf 3359083) (lf 15906349229)) (node (lf 68723839311931) (lf 130307900334283) (lf 123157516910646) (lf 68723839311931)) (node (lf 15772262603) (lf 136905641320629) (lf 15772262603) (lf 15772262603))) (node (node (lf 4362346521) (lf 66526963769369) (lf 3522881) (lf 4362346521)) (node (lf 16308986035) (lf 15101305049) (lf 3506545) (lf 16308986035)) (node (lf 532543) (lf 139104127639757) (lf 136354072559706) (lf 532543)) (node (lf 14027415751) (lf 1121530463204868280) (lf 14027415751) (lf 14027415751))))) (node (node (node (node (lf 17314168838) (lf 62128917192777) (lf 1711436585663037500) (lf 17314168838)) (node (lf 10805813401) (lf 123709622509721) (lf 3260741) (lf 10805813401)) (node (lf 7852236853) (lf 63229100089443) (lf 3309941) (lf 7852236853)) (node (lf 35738222010401) (lf 7449960551) (lf 128658296356966) (lf 35738222010401))) (node (node (lf 1728667) (lf 133605092925651) (lf 2040049) (lf 1728667)) (node (lf 15436529831) (lf 120960977617098) (lf 3490135) (lf 15436529831)) (node (lf 100617260679318) (lf 13208364209916567371814) (lf 3539325) (lf 100617260679318)) (node (lf 1630279) (lf 16175145169) (lf 1630279) (lf 1630279))) (node (node (lf 6789122479188201341064) (lf 16443482325) (lf 3440927) (lf 6789122479188201341064)) (node (lf 15704883371) (lf 123709890977997) (lf 3309923) (lf 15704883371)) (node (lf 1531963) (lf 13282196222757367775272) (lf 1523770) (lf 1531963)) (node (lf 14564335817) (lf 66528306159701) (lf 14564335817) (lf 14564335817))) (node (node (lf 8117288054694580748428) (lf 118211594469526) (lf 3473719) (lf 8117288054694580748428)) (node (lf 1369129474381414440) (lf 778331) (lf 3539307) (lf 1369129474381414440)) (node (lf 68723570810909) (lf 129207784521898) (lf 119859250413626) (lf 68723570810909)) (node (lf 5436448843) (lf 2039929) (lf 5436448843) (lf 5436448843)))) (node (node (node (lf 5033385995) (lf 15101206729) (lf 16980549853) (lf 5033385995)) (node (lf 12953329817) (lf 123709622493337) (lf 3211591) (lf 12953329817)) (node (lf 9002857885867424759956) (lf 133606435250403) (lf 3408249) (lf 9002857885867424759956)) (node (lf 11806208975238511067168) (lf 62129856946257) (lf 136355548954736) (lf 11806208975238511067168))) (node (node (lf 12147990677) (lf 16309199059) (lf 1974465) (lf 12147990677)) (node (lf 3825606697) (lf 1810525) (lf 3440987) (lf 3825606697)) (node (lf 66524279136281) (lf 127008828350631) (lf 3441023) (lf 66524279136281)) (node (lf 1468229558448218118) (lf 1666395641519816754) (lf 1468229558448218118) (lf 1468229558448218118))) (node (node (lf 1269787) (lf 48934106587207) (lf 3260709) (lf 1269787)) (node (lf 4094042157) (lf 139103053766861) (lf 3424615) (lf 4094042157)) (node (lf 11584834533905444192282) (lf 136904835915977) (lf 1835104) (lf 11584834533905444192282)) (node (lf 8560262142083443769480) (lf 68727597867093) (lf 8560262142083443769480) (lf 8560262142083443769480))) (node (node (lf 2214813719) (lf 53332287348809) (lf 3391803) (lf 2214813719)) (node (lf 63225878470707) (lf 53332555800609) (lf 3211631) (lf 63225878470707)) (node (lf 106115557187741) (lf 68727060930637) (lf 136351925076026) (lf 106115557187741)) (node (lf 15906480331) (lf 1693419988130267192) (lf 15906480331) (lf 15906480331)))) (node (node (node (lf 1712289) (lf 1843409) (lf 909407) (lf 1712289)) (node (lf 1482921) (lf 9150593986187708924056) (lf 3244363) (lf 1482921)) (node (lf 11437260579666835947558) (lf 1892455) (lf 3506553) (lf 11437260579666835947558)) (node (lf 869298094524989600) (lf 62129722695761) (lf 869298094524989600) (lf 869298094524989600))) (node (node (lf 47832447000599) (lf 16309248211) (lf 3350935) (lf 47832447000599)) (node (lf 12416524455) (lf 53332555816989) (lf 3375457) (lf 12416524455)) (node (lf 66524279021593) (lf 127008761233574) (lf 1245208) (lf 66524279021593)) (node (lf 15503909063) (lf 134706483716275) (lf 15503909063) (lf 15503909063))) (node (node (lf 6107127819) (lf 12617996333166656897094) (lf 3162411) (lf 6107127819)) (node (lf 12684992683) (lf 123709890928797) (lf 3211625) (lf 12684992683)) (node (lf 103366643761306) (lf 61030211084331) (lf 1982578) (lf 103366643761306)) (node (lf 1486237360156401674) (lf 13724936103172250435636) (lf 1486237360156401674) (lf 1486237360156401674))) (node (node (lf 1318945) (lf 66526426882073) (lf 3408193) (lf 1318945)) (node (lf 12550856883) (lf 12986944728738600517664) (lf 3441009) (lf 12550856883)) (node (lf 139100905906333) (lf 139104396091627) (lf 126458467762266) (lf 139100905906333)) (node (lf 15906611405) (lf 16712114393) (lf 15906611405) (lf 15906611405)))) (node (node (node (lf 1269911) (lf 63228026216531) (lf 2072825) (lf 1269911)) (node (lf 1324087979945549830) (lf 12765570287955625000986) (lf 3359063) (lf 1324087979945549830)) (node (lf 101717107957927) (lf 57731273252903) (lf 3375485) (lf 101717107957927)) (node (lf 1679561) (lf 13577312605488510992432) (lf 1679561) (lf 1679561))) (node (node (lf 14429659287) (lf 14832804051) (lf 3514795) (lf 14429659287)) (node (lf 1400875) (lf 68725987057749) (lf 3514795) (lf 1400875)) (node (lf 136901614280857) (lf 62129454243881) (lf 131951596797976) (lf 136901614280857)) (node (lf 7047094345) (lf 134156727763122) (lf 7047094345) (lf 7047094345))) (node (node (lf 120409073885339) (lf 119311441748167) (lf 3326259) (lf 120409073885339)) (node (lf 15906218125) (lf 6510338139) (lf 3391851) (lf 15906218125)) (node (lf 68723570860061) (lf 129207851638955) (lf 126456051843126) (lf 68723570860061)) (node (lf 129207314784459) (lf 139104664576213) (lf 129207314784459) (lf 129207314784459))) (node (node (lf 6509830169) (lf 123709622509781) (lf 3547567) (lf 6509830169)) (node (lf 4094074931) (lf 15101272273) (lf 3359091) (lf 4094074931)) (node (lf 4228341815) (lf 130307900154029) (lf 126458870415456) (lf 4228341815)) (node (lf 1712331) (lf 2072701) (lf 1712331) (lf 1712331))))) (node (node (node (node (lf 4764917767) (lf 15101206733) (lf 1711436585662906428) (lf 4764917767)) (node (lf 106113677893785) (lf 136903762043081) (lf 3293509) (lf 106113677893785)) (node (lf 16443154611) (lf 194620672491619) (lf 3342709) (lf 16443154611)) (node (lf 11806208975238779568176) (lf 1648379043718709350) (lf 136354877866086) (lf 11806208975238779568176))) (node (node (lf 1728691) (lf 14430150867) (lf 2040033) (lf 1728691)) (node (lf 1384489) (lf 120960977617050) (lf 3539287) (lf 1384489)) (node (lf 1515577) (lf 13208364209916567142438) (lf 3359103) (lf 1515577)) (node (lf 56630687899719) (lf 1085497268139327664) (lf 56630687899719) (lf 56630687899719))) (node (node (lf 7969714099905612644488) (lf 16443416725) (lf 3490079) (lf 7969714099905612644488)) (node (lf 1417261) (lf 123709890977949) (lf 3342691) (lf 1417261)) (node (lf 33539064487963) (lf 136905372803303) (lf 1572928) (lf 33539064487963)) (node (lf 15638077641) (lf 66528306159669) (lf 15638077641) (lf 15638077641))) (node (node (lf 8117414157133615939732) (lf 1777753) (lf 3506487) (lf 8117414157133615939732)) (node (lf 12953460909) (lf 778327) (lf 3178861) (lf 12953460909)) (node (lf 68723570745373) (lf 1941613) (lf 123157785346106) (lf 68723570745373)) (node (lf 6241787981) (lf 66528306077785) (lf 6241787981) (lf 6241787981)))) (node (node (node (lf 5033517067) (lf 16174948553) (lf 16980549821) (lf 5033517067)) (node (lf 15100813465) (lf 123709622395033) (lf 3342663) (lf 15100813465)) (node (lf 34638441930803) (lf 15705358563) (lf 3424633) (lf 34638441930803)) (node (lf 12953559225) (lf 62129856946225) (lf 12953559225) (lf 12953559225))) (node (node (lf 1237015) (lf 133605361377491) (lf 1843393) (lf 1237015)) (node (lf 7046832169) (lf 53332555817045) (lf 3490139) (lf 7046832169)) (node (lf 66524816023605) (lf 127558852821190) (lf 3473791) (lf 66524816023605)) (node (lf 14430052551) (lf 1666395641519685682) (lf 14430052551) (lf 14430052551))) (node (node (lf 1946378251) (lf 48934106587159) (lf 3309861) (lf 1946378251)) (node (lf 7315267629) (lf 121510733389981) (lf 3457383) (lf 7315267629)) (node (lf 102816351084699) (lf 136904835915945) (lf 1884262) (lf 102816351084699)) (node (lf 1663051) (lf 68727597867061) (lf 1663051) (lf 1663051))) (node (node (lf 10551960982613844508694) (lf 66526963769431) (lf 3522875) (lf 10551960982613844508694)) (node (lf 1378133375436881971) (lf 53332555735073) (lf 3285391) (lf 1378133375436881971)) (node (lf 139100906021021) (lf 68727060930605) (lf 119861129461846) (lf 139100906021021)) (node (lf 13758980237) (lf 1693419988130136120) (lf 13758980237) (lf 13758980237)))) (node (node (node (lf 936845490254872712) (lf 1974481) (lf 909375) (lf 936845490254872712)) (node (lf 1482925) (lf 1794139) (lf 3342667) (lf 1482925)) (node (lf 11437260579666835947542) (lf 61029942616163) (lf 3539321) (lf 11437260579666835947542)) (node (lf 630857) (lf 62129722499121) (lf 630857) (lf 630857))) (node (node (lf 5838659591) (lf 1744981) (lf 3416479) (lf 5838659591)) (node (lf 11342766217) (lf 68725718605909) (lf 3408225) (lf 11342766217)) (node (lf 106115288719541) (lf 1908841) (lf 123155503644696) (lf 106115288719541)) (node (lf 126458200129735) (lf 133605898215603) (lf 126458200129735) (lf 126458200129735))) (node (node (lf 6107389979) (lf 12617996333166656897046) (lf 3326257) (lf 6107389979)) (node (lf 11611234445) (lf 123709890863261) (lf 3309929) (lf 11611234445)) (node (lf 102816283967642) (lf 13355938164705535475786) (lf 2031736) (lf 102816283967642)) (node (lf 1486246156249423882) (lf 139104933028083) (lf 1486246156249423882) (lf 1486246156249423882))) (node (node (lf 4362346525) (lf 66526963769429) (lf 3440961) (lf 4362346525)) (node (lf 133603213631667) (lf 12986944728738600452128) (lf 3457393) (lf 133603213631667)) (node (lf 4362592315) (lf 132507057873101) (lf 128657491050586) (lf 4362592315)) (node (lf 15906480269) (lf 136905641107641) (lf 15906480269) (lf 15906480269)))) (node (node (node (lf 1466519) (lf 1522266157846528083) (lf 2072817) (lf 1466519)) (node (lf 127005875314855) (lf 12765570287955624935450) (lf 3408215) (lf 127005875314855)) (node (lf 101167352135846) (lf 61029808365639) (lf 3391869) (lf 101167352135846)) (node (lf 1745097) (lf 13577312605488510795824) (lf 1745097) (lf 1745097))) (node (node (lf 118209782161559) (lf 16443416787) (lf 3547567) (lf 118209782161559)) (node (lf 1342104577746755594) (lf 68725987057741) (lf 3539297) (lf 1342104577746755594)) (node (lf 136902151184537) (lf 66528037642313) (lf 1277980) (lf 136902151184537)) (node (lf 7047159881) (lf 133605831098546) (lf 7047159881) (lf 7047159881))) (node (node (lf 14698373275) (lf 118761685926086) (lf 3359031) (lf 14698373275)) (node (lf 1450033) (lf 6510338135) (lf 3441003) (lf 1450033)) (node (lf 68723839311925) (lf 129758144512202) (lf 128655075131446) (lf 68723839311925)) (node (lf 15772377291) (lf 139104664576181) (lf 15772377291) (lf 15772377291))) (node (node (lf 6510092321) (lf 136903762043093) (lf 3178821) (lf 6510092321)) (node (lf 7852171315) (lf 15101272225) (lf 3391859) (lf 7852171315)) (node (lf 516155) (lf 1135039063399170220) (lf 128657893703776) (lf 516155)) (node (lf 13960298694) (lf 68727329366109) (lf 13960298694) (lf 13960298694))))) (node (node (node (node (lf 4765048839) (lf 16174948557) (lf 1711436585126035516) (lf 4765048839)) (node (lf 12953329821) (lf 119311441666201) (lf 3342661) (lf 12953329821)) (node (lf 16443187381) (lf 194621209362531) (lf 3252619) (lf 16443187381)) (node (lf 11806208975238779568160) (lf 1974385) (lf 131957099724906) (lf 11806208975238779568160))) (node (node (lf 945853788618670228) (lf 133605361361107) (lf 2040001) (lf 945853788618670228)) (node (lf 3288670247) (lf 120960977551514) (lf 3359067) (lf 3288670247)) (node (lf 35737953558569) (lf 13208364209366475784230) (lf 3383707) (lf 35737953558569)) (node (lf 56630687883271) (lf 1990771) (lf 56630687883271) (lf 56630687883271))) (node (node (lf 7969822190145161576596) (lf 9003002018649834406036) (lf 3522847) (lf 7969822190145161576596)) (node (lf 3288703019) (lf 139103053766869) (lf 3359079) (lf 3288703019)) (node (lf 11584834534455804051498) (lf 132506789404873) (lf 1753174) (lf 11584834534455804051498)) (node (lf 15638143177) (lf 68727329415253) (lf 15638143177) (lf 15638143177))) (node (node (lf 8117414157133615939724) (lf 53332287348821) (lf 3522871) (lf 8117414157133615939724)) (node (lf 12953460905) (lf 1843297) (lf 3244397) (lf 12953460905)) (node (lf 106115557187765) (lf 68727060930667) (lf 126456320278586) (lf 106115557187765)) (node (lf 7315628109) (lf 66527500640313) (lf 7315628109) (lf 7315628109)))) (node (node (node (lf 13758603405) (lf 1712329) (lf 16980484317) (lf 13758603405)) (node (lf 160532187676712) (lf 136903761928345) (lf 3162443) (lf 160532187676712)) (node (lf 31339772796951) (lf 16242229475) (lf 3449251) (lf 31339772796951)) (node (lf 12953559201) (lf 62129856913489) (lf 12953559201) (lf 12953559201))) (node (node (lf 3691192343) (lf 14698602707) (lf 3162371) (lf 3691192343)) (node (lf 7046897705) (lf 53332555817037) (lf 3539291) (lf 7046897705)) (node (lf 66524816023593) (lf 127558852821158) (lf 3506559) (lf 66524816023593)) (node (lf 15503794375) (lf 1666395090623021106) (lf 15503794375) (lf 15503794375))) (node (node (lf 6107144219) (lf 48934106488855) (lf 3326245) (lf 6107144219)) (node (lf 7315365933) (lf 139103053766813) (lf 3506535) (lf 7315365933)) (node (lf 103366643826858) (lf 1117024664621220008) (lf 1917034) (lf 103366643826858)) (node (lf 58829979623499) (lf 13724918087124272185396) (lf 58829979623499) (lf 58829979623499))) (node (node (lf 1288081174635479066) (lf 53332287348761) (lf 3350935) (lf 1288081174635479066)) (node (lf 102816619602099) (lf 53332287299617) (lf 3375473) (lf 102816619602099)) (node (lf 106115557073053) (lf 13429734148749316948012) (lf 128657222615126) (lf 106115557073053)) (node (lf 14832771277) (lf 1693419987324829752) (lf 14832771277) (lf 14832771277)))) (node (node (node (lf 1466517) (lf 1728595) (lf 778303) (lf 1466517)) (node (lf 12081004712) (lf 51133398278219) (lf 3162451) (lf 12081004712)) (node (lf 11437260579666835849238) (lf 61029942616135) (lf 3187075) (lf 11437260579666835849238)) (node (lf 696393) (lf 62129454063665) (lf 696393) (lf 696393))) (node (node (lf 5838921751) (lf 7852466261) (lf 3449251) (lf 5838921751)) (node (lf 15637749927) (lf 68725718605901) (lf 3440993) (lf 15637749927)) (node (lf 106115288719529) (lf 66528037642343) (lf 126454038577176) (lf 106115288719529)) (node (lf 1646665) (lf 134156727894226) (lf 1646665) (lf 1646665))) (node (node (lf 12550643867) (lf 12617996333166656798742) (lf 3162419) (lf 12550643867)) (node (lf 15906218155) (lf 9298154428528259072156) (lf 3342697) (lf 15906218155)) (node (lf 1548349) (lf 13355938164705535475754) (lf 2064508) (lf 1548349)) (node (lf 14698520779) (lf 136905641320661) (lf 14698520779) (lf 14698520779))) (node (node (lf 6509830173) (lf 66526963769417) (lf 3506497) (lf 6509830173)) (node (lf 16308953267) (lf 12986944728738332016672) (lf 3482023) (lf 16308953267)) (node (lf 4362592311) (lf 132507057873069) (lf 131956025983066) (lf 4362592311)) (node (lf 8707854109071898132620) (lf 16712016057) (lf 8707854109071898132620) (lf 8707854109071898132620)))) (node (node (node (lf 1728663) (lf 1522279352254496851) (lf 2072801) (lf 1728663)) (node (lf 12215189671) (lf 12765570287405265141786) (lf 3424599) (lf 12215189671)) (node (lf 101167352135830) (lf 61029808136231) (lf 3416479) (lf 101167352135830)) (node (lf 1745101) (lf 13577312605488242360368) (lf 1745101) (lf 1745101))) (node (node (lf 14429905047) (lf 14832836821) (lf 3383707) (lf 14429905047)) (node (lf 129205167038635) (lf 68725987057693) (lf 3162467) (lf 129205167038635)) (node (lf 136901614182553) (lf 66528037642281) (lf 123155772080156) (lf 136901614182553)) (node (lf 14564270279) (lf 2007157) (lf 14564270279) (lf 14564270279))) (node (node (lf 33537319477275) (lf 118761685926038) (lf 3408183) (lf 33537319477275)) (node (lf 62126769446957) (lf 794719) (lf 3457387) (lf 62126769446957)) (node (lf 68723839311917) (lf 129758144512170) (lf 131953610063926) (lf 68723839311917)) (node (lf 128657491853515) (lf 134706483601589) (lf 128657491853515) (lf 128657491853515))) (node (node (lf 35736342732825) (lf 119311441764505) (lf 3195205) (lf 35736342732825)) (node (lf 4094107701) (lf 1013430876934635680) (lf 3424627) (lf 4094107701)) (node (lf 516151) (lf 7584211051) (lf 131956428636256) (lf 516151)) (node (lf 1712209) (lf 68727329366077) (lf 1712209) (lf 1712209))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6822c6c3810a99 0x8c412e458f8386 0x7640d081ad0b23 0x15341c085508b27) (w 0x165e29384c68b2b 0x97a2ccc5270881 0x8240fb459b8076 0x6c0a880c101aa)) (q (w 0x15ec19b858083ef 0x7640fb83608b3b 0x167e02a806c83ef 0x15ac16d807d02f2) (w 0x6c0a845a18af2 0xfac21c85108b47 0x10f423c4511899a 0xecc0fb825e88f3))) (q (q (w 0x6840ec835d0762 0x10342058409035a 0x5420fbc26507b6 0x143c28645a58096) (w 0x16422d4c4750b4f 0xa4a0fbc26503ee 0x7f41d8825d0386 0x102420f841b06ba)) (q (w 0xc2c196459187b6 0x16b611882628b57 0x98a2d7c41f0a95 0xa1c0d045b18076) (w 0xd740ec8593050f 0xf6c20485b10762 0x16c60bb85408b27 0x1c42d9c5990a11)))) (q (q (q (w 0x143c25b45b587da 0x16e617b85b78a1a 0xef22ddc33707d1 0x16f61188263003a) (w 0x10622dfc5990965 0x4a41f645c18702 0x14bc2e0858b0abe 0x111421f843b0a12)) (q (w 0xb7c0bc80710882 0x149420c45c380fa 0x5e42da45c5887e 0x14dc16d80810262) (w 0xfc2e185850ae6 0xc2c1d88263005a 0x16442d781dd0b7a 0x107420d83bf0b26))) (q (q (w 0x149c259459183ee 0x16be29385248b27 0xbdc2dac4190966 0x170e2cb85088b7b) (w 0xe0419b85bb0642 0x12cc29384688b8f 0x17262ca841888d3 0x15422e5c4390999)) (q (w 0xefc2a685550b8e 0x6cc0d1841d0836 0x6840ec835d0602 0x2822e6c409035a) (w 0x2ce091811f0166 0xf6c0fb85cd0b21 0x16460bb841883ef 0x2dc2e6c0f7013d))))) (q (q (q (q (w 0x173e0d78333065a 0x10642d7c5af0a11 0x7de0fb85468ba3 0x1b22e9c1dd0545) (w 0xd3a2d9c3eb0b66 0xf42ae45d5816e 0x9e4094825f0a72 0xcdc2dd83eb04ca)) (q (w 0x175e03e82f28a73 0x98a2ecc0210549 0x16442ae45db803a 0x142421f80f70a4a) (w 0x6cc2c183810a72 0x17642ba82db0bb6 0x161c20583bf077a 0x15f420d8589083a))) (q (q (w 0x8c40fb856f083e 0x77a29cc1f70ade 0x6c14982a50336 0x1576131825d0076) (w 0x7f40e182090341 0xec40d9825d0aba 0x7dc2b78539061a 0xf6c205841f0836)) (q (w 0x14e610781a083ef 0x139a2aec43d088d 0x6641b884810a0e 0x139e07a811e86e3) (w 0x77415183b106b9 0x14f22b7c40b0812 0x5e4037818700c2 0x152c16e826d05e6)))) (q (q (q (w 0x10dc2208475096e 0xfac284850d087e 0x50402280730aaa 0x27c034811f024a) (w 0x64011809701aa 0x2dc0e481c7003e 0xcb419983bd066a 0x7640d081af0b9e)) (q (w 0x106c1df830b06ba 0x10342058421083e 0x6620483dd07b6 0x1860c5839105ed) (w 0x10fc292858d0831 0x2ca06ac3ed0a12 0x15320a0c03901ee 0x17442dd41c98032))) (q (q (w 0x102e1df838107bb 0x14ea23ac0390165 0x4a4205855f0282 0x6420e826d0262) (w 0x10620a0c2dd0392 0x10f4298440b8a5e 0x16822bac4470832 0x106c2aa457d806e)) (q (w 0x167a0a0c1410b07 0x161e16e807d006e 0x94a2c4c2dd0b91 0x14942c4458d8346) (w 0x9b41f68509087e 0x10741df81410b06 0x11d42ac41418032 0x9cc09480e90a6a)))))) (q (q (q (q (q (w 0x11ac2dd83eb0296 0x14a421f84350a12 0xefc02a84190a4a 0x11ae17083810176) (w 0x156409480370b65 0x6c29f80b300ea 0x3e40a8804b00ae 0x15c4170846b0aca)) (q (w 0x5042bf85810b3a 0x107c20e841b077e 0x72400c856f081a 0x92c190401982f2) (w 0x12a426585bb053e 0x10fc21a84370a12 0x106429285290a56 0x15c41c082e100aa))) (q (q (w 0x15fc2c0857b0b3a 0x2ce01c811e80eb 0x4c409485370ab6 0x5062dd83ed024a) (w 0x156c092802d023d 0x1542c380d500da 0xb740ba857300fa 0x504284843f0882)) (q (w 0x10fc29285c104da 0x5d413681410a12 0x26409140d585ba 0xb41288561064e) (w 0x111414f85a10afa 0x10dc21d84a90996 0x14a4295852f086a 0x15e41c080550832)))) (q (q (q (w 0xb740ba80d50b0a 0xb740ba806e81ab 0x157a0a0c05500fa 0x4c4094853b0166) (w 0x10fc28483ed024a 0x15dc13681410882 0x5d403a80d50b16 0x1d620f841d0836)) (q (w 0x9b40bc85d107d1 0x15a416e8381066e 0x1d42b285670ad6 0xc2c1d981cd029e) (w 0x641af83610602 0x107c20e841b077e 0x15bc20481f7081a 0x6621085450a9e))) (q (q (w 0x1f403ac05500dd 0xcc405c811c8167 0x5d42a140b9813a 0xbdc1f3839e81ab) (w 0x11c425984ef0316 0x72628b84568283 0xf82089c1290225 0x55c2d24107820e)) (q (w 0x1ec017807083ef 0x147c25a432782fe 0x10fc28d43e78a3a 0x5d60ba81888813) (w 0x1182206c4bb0971 0x147c2394435886e 0x149c25344378a3a 0x15c02c856288af))))) (q (q (q (q (w 0x11ae219848688c3 0x7f223ac44f0332 0x14ac20c45358366 0xa1e13f82868a6f) (w 0xfb229dc2050341 0x143c24f453f8b52 0x156e293849a8ab3 0x6822afc4f70a59)) (q (w 0x147c28e42cb8596 0x10ee21d84448ac3 0x113a2b1c47d0331 0x95a219c08f0866) (w 0xc2c1af444f8936 0x126e28f84a886bf 0x95c19285cb0941 0x159617285468943))) (q (q (w 0x15b22b3c17d0a85 0x155a2b4c2e505c6 0x15122b5c53d02c2 0x89412f417982f2) (w 0x12ec297456d84fe 0x15c62ba80708adf 0x15ce0b380ef029d 0x15de01c80f3023d)) (q (w 0x153a21cc43909e9 0x15522bcc55106fe 0xd82136c54704da 0x1362069c0d301b2) (w 0x15ee28484d98a4e 0x13ea27fc50f09fd 0x10dc0c3457d8a4e 0x160616f854a8aff)))) (q (q (q (w 0x10ba204c40909f5 0x147c27e442f8a2e 0x1504094854489f7 0x10f621e846c89fb) (w 0xd722c2c3c10809 0x3041b1458783ba 0xb1e16382ca8b13 0x8bc15442cb8546)) (q (w 0xa922c5c0c100ba 0xb3e167859180b2 0x136a26fc4f709bd 0x145c24b44db8a3e) (w 0x145c247449788fa 0x6640e9847d091f 0x167e0d7832c8b3b 0x97c0d6827b0341))) (q (q (w 0x6b413045a184c6 0x8b415445a58502 0x170628784ca8b67 0x682105c20b0a75) (w 0x6c152453b83ae 0x9ec14081a08b93 0xa9c01182a28b97 0x176e28f849c8b9f)) (q (w 0x9722eec023054d 0x27c19745df803e 0x10fc28d84068bc3 0xc217847c887f) (w 0x3d4091442f8332 0x55607a81548bc7 0x13e22f2c475011d 0x90c1db44f98976))))))) (q (q (q (q (q (q (w 0x7f22f3c227054a 0x17a60d1820b03ba 0xeec12f824107c1 0x1b42df82f28bd7) (w 0x16cc151804b0556 0x7a415245b3845a 0xc403645bf8552 0x3d41de42e585ca)) (q (w 0x10642d783ec8bdb 0x16d417945af8782 0xa6424d85288bdf 0x17c616d82b10832) (w 0x61a2f9c161030d 0x10fc253453f8a7e 0xd9c1aa443f8532 0x5f403645f586fe))) (q (q (w 0x864217417d80aa 0xa3414581a0885f 0xbcc0c183ec8bef 0x17ee0d982628bf3) (w 0xeea2fec2b10539 0x11bc24a45ff8032 0x125600181d50862 0xd72300c0f50a85)) (q (w 0x18160ec860386f2 0xe6a27cc4f90971 0x23c19d860781c2 0x66424284b1089a) (w 0x101c11b810302be 0x1826277851b0802 0x16c406a80f50771 0x4041e481870aa6)))) (q (q (q (w 0x16021e4c15d077e 0xf2420145b185ce 0x80c1cc43c982ba 0x5e40c543398672) (w 0x1514070839b015e 0x11d2305c4ef08e2 0x182c179808f046e 0x100410182010966)) (q (w 0x11d62d8851b0aae 0x1134047833f0c0d 0x9d40cc84850962 0x151423a841b0aaa) (w 0xbcc101820109de 0x101a23ac5b10966 0x16c417a847502ba 0x146c25985450aae))) (q (q (w 0x25c1bb834e88eb 0x150a1bbc3df07ae 0x55c0a945b182a2 0xdcc2ab46078a86) (w 0x46418f84188c17 0x12e425d852f08ca 0xbca18fc03702fe 0x1ec299460d84f2)) (q (w 0x1846034853c8c1f 0x15be20c856f0945 0x1064158860b0b29 0x12ec259852f05e6) (w 0x5f422084450a4e 0x111629484188883 0x11062a185670881 0x155c0b6c16d0a79))))) (q (q (q (q (w 0x113a305c2b10566 0xc7e259831f0a4e 0xbca227c2b10bdd 0x14a218fc037063e) (w 0x1064309c51d0a3e 0x155c15884010c2b 0x66230bc3bf07b6 0x11c2994487890e)) (q (w 0x95c092804100e6 0x12d424e83ed05e6 0x100428e851f0a16 0xf6c12285570562) (w 0x95a020c3bf0482 0x1004016851d0bb6 0xf6c2ab82b10082 0x5fc2a045db877e))) (q (q (w 0xb8c03d84408c33 0x90401f825e8883 0x10642af84cc8c37 0x15442ca83370642) (w 0x187601e85328abf 0x186e30d80f70775 0x155c30fc07d089d 0x109c20d85950a8a)) (q (w 0x97a310c2db0846 0x18961dd8623803a 0x45a313c3d704fa 0x13f208bc3eb0632) (w 0x185c2ca81170856 0x147c285845f02fe 0xb6c15884010a3a 0xefc2a6854106ca)))) (q (q (q (w 0x45e1ed8557005a 0x14241f5842d09f9 0xc0419084c70a4e 0xdf419b80d706c6) (w 0x152c21485510b2a 0x97412f81a3022e 0x67c1df824107b6 0x170c1f741178a9a)) (q (w 0x15442ca83370642 0x164c22e45c38a9a 0xbc03d811505e6 0x10dc203445d82fe) (w 0x155c158845c886f 0x98c0d185c306e6 0x7409582db01d2 0x1504132827f0a66))) (q (q (w 0x45c1db83010776 0x155408b83bb0c46 0x9fe2a4861b0c4e 0x152c1b9c01d0b41) (w 0x155408b83bb04fe 0x15240cf861b0c4e 0x151403e8570822f 0x5e401b8595084e)) (q (w 0x15042a38423084e 0xeec212854b01ee 0xf9c200427f87ae 0x155c15882f108bb) (w 0x4522c9c3bf07b6 0x5fc09284f708c6 0xe6402184f5006e 0x165419b80130022)))))) (q (q (q (q (q (w 0x8540ff854d0aa2 0x110429980e906ca 0x7401b80f9002e 0x9b42aa85470a82) (w 0x9b42c983bb01ee 0x6d40fe836503fe 0x84c2a5401184fe 0x15a40da81fd0022)) (q (w 0x128a008c549022e 0x184c20340138976 0x10f429840438832 0x52e20c814b022f) (w 0xa8c12180210775 0x462008c0110552 0x1040bd831b04a2 0x150c1f482990a82))) (q (q (w 0x117c25380f7003a 0x147c29380f90a16 0xac4200851d0a36 0x3a41df81cd06ca) (w 0x155c1eb8555077a 0x1061ac83b707b6 0x16ec2a0817b0ba1 0x15442ca80f70a86)) (q (w 0x152c2a6842901f2 0x15541df83bd0082 0xedc2a4854d07ae 0x146c200404186b2) (w 0x14f429282b90a4e 0x15040bd80690832 0x842a180d901b6 0x3e42ca837d01ee)))) (q (q (q (w 0x152c2ab83650852 0x15242b4804104da 0x9141df83bd033e 0xedc1eb83db0486) (w 0x188c2ec854706b2 0xedc1de82410486 0x150a008c01106b2 0x11ec233404181f2)) (q (w 0x106408a853100d3 0xce019812b01b3 0x100a06dc07d0a89 0xbc208cc4190c26) (w 0x44a0bdc39909f2 0x12aa128c3ef0632 0x150a13fc50d0a1e 0x6cc12e4319829e))) (q (q (w 0xc2c1db82410637 0x173419744418022 0xdde185809106ee 0x10a42a5826d0bb5) (w 0x25c1a4832d0346 0x151c2b4837706fa 0x67c1b285490882 0xf5c2aa83bd07be)) (q (w 0x4418583b707b6 0xd2401085e68693 0x46008830b077a 0x15041a4c17f0831) (w 0x147c29480f706ef 0xef41df84010a3a 0x18421efc557076e 0x55c010801700ee))))) (q (q (q (q (w 0x1494293851b080e 0x1512220c4190bde 0x13bc21383390c12 0x106422085250a4e) (w 0x15342ca85510c32 0x13dc29683488883 0x155419b8321099a 0x15440fe81a30882)) (q (w 0xd262a685410b2a 0xd220dac1b503f9 0xc0415882db01ee 0x110601f811e8693) (w 0x16ec22083f50aa9 0x6d401f825f04ca 0xddc1dd83bf0a9a 0x147428f850b0a52))) (q (q (w 0xd241dd83bf0802 0x7ac0f0836507be 0x15440fa81f103e6 0xac416d83750b2a) (w 0x440d083790aae 0xdde07c80c08693 0x10621efc42d02f1 0x14b41ef83f585c6)) (q (w 0xcdc19084cd09ee 0xd8c18084250aaa 0x16542a6855106ee 0x47427e83ea88bf) (w 0x131c293842d0a12 0xcdc04983210142 0x10942aa810707c2 0xeec1de83bf0602)))) (q (q (q (w 0x15440fe81a308be 0x47222fc5950a9a 0x7ac22f40a18142 0xde41ba837b03e2) (w 0xd242a580110342 0x5fc07a85408693 0xa8c2a4445f8ace 0x7cc0f5834908c7)) (q (w 0xd8a1a4c0110342 0xd2418583bd06ee 0x440d081eb06f6 0xd2611881b48023) (w 0xc660ab81590631 0x14f21a4c1f10691 0x55c025805f00ca 0x3d406a405f80e6))) (q (q (w 0x128e11581a086ef 0x14ca263c2330a91 0xfbc09884f5811a 0xd222c9c5450a12) (w 0x421a4c01103d6 0xc821a4c3490946 0x4dc08e45c3866e 0x174601283b88b9b)) (q (w 0xf640d0837b012d 0xdec2c443d9847a 0x521bdc1a103d6 0x147c25a82f300e6) (w 0xb6c15884010a3a 0xcbc05a80b1098e 0x155c1a681f103ea 0x8f41ea83d90342)))))))) (q (q (q (q (q (q (q (w 0xc2c0088365077e 0xd2418585d10692 0x10942a540158022 0x66200ac015016b) (w 0x9ac13381f58902 0x6cc24985470a0e 0xa6414d800b03aa 0x7841968527094e)) (q (w 0x10040d0834d0a36 0xd441df823d07b2 0xd24185821706ca 0x106c2ab82b105b6) (w 0x9400843d58022 0xd2418583d50772 0x4426380b5002a 0xcb42ea8332802b))) (q (q (w 0xf84084815087ab 0xde401180250772 0xc2c00881a106f6 0x4411580150692) (w 0x7fc0e681b48023 0xeec1f9825e802b 0x155a011c0f7007e 0x186431040258836)) (q (w 0xbbc2b841098046 0xd2601d860e85df 0x149c25982ef05ea 0xb6c15884190a4a) (w 0xfc30c8025005a 0x1654084826504be 0x16cc0178532804b 0x99414485410c32)))) (q (q (q (w 0x160412f802300ee 0xb3429e82e70036 0x15242df81db0546 0x8e05a81a1004a) (w 0x764012c2090369 0x7bc0da402f8342 0x2d62a481db0546 0x68410581d90369)) (q (w 0xba173c54b0213 0xb0c15140238046 0xbbe10481fc805f 0x132c1bcc3210346) (w 0x5fc20c852b0a1e 0x6840ec835d0602 0x41c08f437b8022 0x3d41dd803f07b3))) (q (q (w 0xf414943f38ace 0x1062240c25d04c6 0x133427b852d07e6 0x150424081a30642) (w 0x155419b82db06f6 0xd74180854b07f6 0xdee00881a103b2 0x3041dd809507c1)) (q (w 0x15242df805d0042 0x440ec836106f6 0x6621bdc3fb0342 0xdec2a643f3890a) (w 0xdee01185950aa2 0x1522242c1310a65 0x14b41ef83f5005e 0x68c19084cd09ee))))) (q (q (q (q (w 0x8141ae81fd0602 0x154419b859503b2 0xc041db402f8a9a 0xef408283e087eb) (w 0x11ac2284105876e 0xdea04dc09b0332 0x15540d08011005e 0x2a404d402f8046)) (q (w 0xf2c0d281a70222 0xfbc20c83210646 0x144c29784cf0b76 0x7fc17884b90976) (w 0x9b415881d9036a 0x15342aa833703c2 0x684173854705c2 0x41418085510b2a))) (q (q (w 0x2d4017802307f6 0x17fa017c1a1005e 0x151204dc35101f2 0x106406a80b58842) (w 0x133427b852d0136 0xd7418083790137 0xb6c0d0801103b2 0x155419b85950a96)) (q (w 0x155c2a685510046 0x1fc0c34023805e 0x107c011407f8262 0xb2a011c02f0aae) (w 0x8c2a440d583b6 0x684017855701aa 0xbe06683708047 0x17ba066c07705e5)))) (q (q (q (w 0x108c011411180f6 0xb9e01d85328597 0xdc6132827904be 0x9c29e802b0bd5) (w 0x12c027802d01f2 0x2cc03780710a86 0x12f423d844705b6 0x1f40bc837105e6)) (q (w 0x81c0da842b0a8a 0xfec01181a103b2 0xac416d82cb0aaa 0x9e01184290a96) (w 0x8c013841d0aad 0x13c0b68542804f 0x2542f540b380aa 0x174010801b0182))) (q (q (w 0xd842df80d50846 0x6840ed80230022 0x662011c0270a92 0x8c0da40d5892e) (w 0x15240ed82a303de 0x188a011c1a1004e 0xac4088402784fa 0x5b608a85408223)) (q (w 0xbd2165c4bb0959 0x149429384b300fa 0x109c2a283798832 0xdee20d85570562) (w 0xdea1bbc3770c31 0xa542b481b503fe 0xddc21185950a96 0x18221bdc4270a8a)))))) (q (q (q (q (q (w 0x92c10083210726 0x12cc2f782f504d6 0x143c26585250a4e 0xa6403e84190a56) (w 0x147c254837b039a 0xac41bb84190a52 0x155c2a885950a8a 0x152c20d8423084e)) (q (w 0x15342a382950ad2 0xedc1808027084a 0x9e01183d70776 0xdee0ee80210551) (w 0x150a08bc1170831 0x2ec025814d0296 0x52e07483610552 0xeec013837b0a91))) (q (q (w 0x91a013c02307ae 0x16541ee4247802e 0x157c2a6437b8aa2 0xdee1bd854c87bb) (w 0x10ba223c2e30a91 0x7342f885fd00a6 0xbc40ff8201036a 0x149c28f84b30952)) (q (w 0x6940d385250a52 0x15442ca83dd0832 0x69e15885470a9a 0x10b41ee83770a89) (w 0x93c1f744518852 0x93e2a084fd022a 0x150c0ac80550291 0x119c236824f01ea)))) (q (q (q (w 0x14c4293847b0a12 0xcdc1bb84190a4a 0x11442a885950a8a 0x3a42a68429085a) (w 0x69e22f81a6849f 0xc04127854b04da 0x15542a383bb076e 0x1f418f4451804e)) (q (w 0xbcc2348148863f 0xbc2233c07d00aa 0x2ec0ff814708d2 0x119a234c361036a) (w 0x150407a854302b2 0xddc15880e9063e 0x114418fc42b0a8a 0x1554127854b04da))) (q (q (w 0xeec2a3854d004e 0x17ba228c3b70602 0x151420f854b00fa 0x119e20e85950842) (w 0xddc23382ab048d 0x10842a5854504da 0xeec2288557083e 0x1002123c0270046)) (q (w 0x11f40cc836b056e 0x12fc29385170a36 0x106418482710a4a 0xe9c1bb824f06f6) (w 0x10a42ca855106a2 0x472228c42d0a8a 0xc8c09284fd0132 0x143c28484cb07d6))))) (q (q (q (q (w 0x11ae292852b0a4e 0xc0423581790831 0x165419b8451077a 0x8d4214842d0aa2) (w 0xefc2a680270aaa 0x114601183db0aae 0xbcc2fe805f0809 0xac425b84ab0a42)) (q (w 0x16ec18f855080bf 0x73402f850f0a1a 0xece1df83b306ba 0x12dc02f801505e1) (w 0xc5c30f40158562 0x47c016825702f2 0x494215854509fa 0x16ec1f483ed0aa2))) (q (q (w 0x54287849f0a1a 0x11442a5826d0766 0xf6c12282430aae 0x8c0088247077e) (w 0x151c2a680270aaa 0x152c13281a6802b 0x69e2aa8547049e 0x15142a084fd04a1)) (q (w 0x152c18f81a6848f 0x151c2a68555049e 0x45c0a441a784ca 0x119c30585430166) (w 0x152c2a2815706ee 0x107c21084110b2a 0x3a40d38557083a 0x8fc1db83bb0602)))) (q (q (q (w 0x4400a82650482 0xf7200ac0270046 0x188c1de830102f2 0x9ec216825d0346) (w 0x9c2aa80230852 0x15442ca85c2822f 0x117c08841498a9a 0x1802088c54b0b2a)) (q (w 0x11940c3824702b2 0x12e425d84770a26 0x4c4040844f05e6 0x444215854506ee) (w 0x189413282870a66 0x8c0cf83bb01d2 0xac42a680270aaa 0x44600a81170a96))) (q (q (w 0x9e4299803d0c31 0x15342a883dd0b8e 0x13f4098861c834f 0x12dc2eb42478a8a) (w 0x91c1f6850d0a1e 0x69c215854506e2 0x9741de81a30602 0xefc120862304be)) (q (w 0x45c2a582b10222 0x5401385550046 0x68c04d81488223 0x10742ca801504ba) (w 0xedc18080270aaa 0x8c088855707b6 0xfbc2d481868137 0x14cc0ab81310102))))))) (q (q (q (q (q (q (w 0x99411f82870822 0x151419b83770136 0x10842a883bb0a96 0x155c20e83db083e) (w 0x67c00880150222 0x153401385550046 0x20616085d2802b 0x440ee845f0295)) (q (w 0x165400a85490776 0x53423485428137 0xb241b082a90ad6 0xddc2e981dd0556) (w 0x26c20e842b0a8a 0x3a4040854b04da 0x9c01180110776 0x174a040c0150a92))) (q (q (w 0x8c040809b8486 0x1892040c0150a92 0x152404085d3047e 0x152404d8023002a) (w 0x152a00ac023002a 0x15a416e85d30582 0x67c1b940818a8e 0x1444190409b8102)) (q (w 0xcdc0d183bf0602 0x97412383bb077a 0x10b42d0809b0aa2 0x2042c0842904f6) (w 0x8c0cf80150826 0x562a680270aaa 0x3dc048834f0bc1 0xf5c011c0f90182)))) (q (q (q (w 0x9e21483bd076e 0x9c040c1d90341 0x541af830b06ba 0xcd41f440278022) (w 0xfb407b84fc8123 0x9b402f850f0a1a 0x15541db83bf077a 0x1524215831b05b6)) (q (w 0xf5c2ab802303ba 0x9041ed82450486 0x7341db83bd06be 0x54008830b06ba) (w 0xd7404080270a96 0x5600880150616 0xb7c19340238946 0x17e01d856c804f))) (q (q (w 0x44a040c2e302f9 0xb6c227409b82ee 0xe21880028223 0x23a089c449011d) (w 0x113404741178896 0x52623f8198811f 0xe120a5c4830331 0x13a41c2414d89d6)) (q (w 0x5f6298841882ef 0x12fa0ccc52d0831 0x145c24441a78a2e 0x93e28b8452848b) (w 0x11620bbc51702ed 0x146424842518a32 0x52628c814885b7 0x7d216ec5070981))))) (q (q (q (q (w 0x13b408b41f58a0e 0x52e276814a822f 0x115216fc4b107e5 0x11bc22d431788de) (w 0xe2378002863f 0x1822030c41500c1 0x9a416f43278702 0x67c084426984e2)) (q (w 0x68c0fe41098046 0xd7e118801484e3 0x76425141098212 0x44185835d002a) (w 0x107c2ab41098212 0xcdc1cc836706c3 0x1554084854f0706 0xfaa1b8c551084a))) (q (q (w 0x14241cd84030302 0x11142e284390ac2 0xd9c17183738332 0x15541df8377066e) (w 0xedc2a285570aa2 0x107c2148425077a 0x15341c1830d085a 0xe16084854f0a92)) (q (w 0x66421c821106e1 0x1534084854f0706 0x9cc27a421183fe 0x8442e282ff0b26) (w 0x15442aa8377066e 0x10a421283b90a8a 0x8f42a38569085a 0xe1411d82230472)))) (q (q (q (w 0x153c2a68383061a 0xef2108c1a10212 0x89c2f383718042 0x42418681a10422) (w 0x3de07b85408423 0x17ca1c2c0890a79 0x17441db43b38262 0xfce2e2847087af)) (q (w 0x126c20281f70535 0x7de2e284450a36 0x1742209c03104a9 0xcdc2a28373077e) (w 0x4141b383df05c6 0x10942ab85510aaa 0x1524216841f0852 0x153c2a68383061a))) (q (q (w 0x1066108819f0212 0xb0c218c1d70545 0x84420c84498466 0x37c070808e8423) (w 0x164c1e6839b04d2 0x15142e2837309de 0xee411e83bc84d3 0x10660ef81fc847b)) (q (w 0x662225c31b0a8d 0x15442bc85f509be 0x17642a4444d8a9e 0x114618d8564889f) (w 0x114e11382230ad1 0x114422ac27b0ac9 0x5e4226445188a6 0xddc30a44538aae)))))) (q (q (q (q (q (w 0x90c2b583bb080e 0x90e2ab82ab05a6 0x1c422cc0350005 0x9a419e848708b7) (w 0x155411a81cf03a2 0xd9c205843b084a 0x10a42a8841f0aae 0x10ca0e7c073085a)) (q (w 0xdcc201833f02be 0xedc1e484c5077e 0x11c41d38301060e 0x118a134c5c50a36) (w 0x9a422981cd039e 0x5e410982ff00e6 0x1554189831b0a8e 0x155c2a883670486))) (q (q (w 0x151421485790a9e 0x73e20f8425085a 0x3a41bb803301ed 0x9042a385330776) (w 0x15140e7827b0516 0x10942aa8579085a 0x684108822b0852 0x68410884510212)) (q (w 0x3de10b83f48067 0xaac16a856b0085 0xae402141cf87f6 0x15141fd853d0ad6) (w 0x10dc0c442438112 0x73c12182fe84d3 0x15142a8857906ce 0xf7c102842d0852)))) (q (q (q (w 0x73e084854f0066 0x151415c81610085 0x3e41dd4205885a 0x10040ac83bf0a86) (w 0x94c10b8297080e 0x90e0e681fd0346 0x4141ea82170b19 0x4c12185f50602)) (q (w 0x111420584db0ac2 0x15441b383fb0a8e 0xdce0e685348487 0x1bc0ab804b00cd) (w 0x138c23c855d030e 0x7b41ea83010bea 0xdcc03c85350366 0x90c14185330262))) (q (q (w 0x15142aa82050a7a 0x109417d82fd05f2 0xcc0cf8211085a 0xd9c2bc81cf04ca) (w 0xf7c084854f0aa2 0x4260f5853480cf 0xcc2033c42900cd 0x1b20e7c3350132)) (q (w 0x19c1b041eb8aea 0x15e41b3804280cf 0x10c2021c54f0aa2 0x340e941ed845a) (w 0x16c2a141d386ae 0x61c29e820582b2 0x4c403c82118be6 0xbee10b82a48487))))) (q (q (q (q (w 0x1522172c57505c9 0x19e01980670892 0x111c16181ed0ac9 0x1002019c03300ce) (w 0x1012033c3a90812 0x5e42e241ed8ac2 0x15142b584050a36 0xb4c2ab82ab085a)) (q (w 0xb442ab85530782 0xb8c2ca80330342 0xb8e0d082c10a92 0xb8a027c04f0535) (w 0x112a171c5550852 0x146c22b804f0436 0x10b42a2856b080a 0x15541e0853d0556))) (q (q (w 0x8fc2ab80330aa6 0xb042a482d30476 0x13e17181a105a2 0xb8c027831b0ad1) (w 0x684160823b047e 0x3a41d6404f884a 0x7de22281f709f6 0x84e027821305fd)) (q (w 0xd8c168c0d706f9 0xecc29942d386ba 0x1014291808d08f2 0xf042a282b902c2) (w 0x5e41c2808d80e6 0x10b420f85570426 0x58601985530aaa 0xfb4284855b0825)))) (q (q (q (w 0x15142ab81310782 0x9942aa842d083e 0x151c10d828b0a66 0x154c0d0816104f6) (w 0xb7c26a41618066 0x94c18e83a885c7 0xc76216854485fb 0xc0c2dd857b0be9)) (q (w 0xfcc12143318782 0x8842e4825e8487 0x15e412184f486c3 0x462121c2a50ba6) (w 0x4662a7857906ce 0x155c10982290485 0x684216841f0a8a 0x5842a48555009e))) (q (q (w 0xb92109c42907be 0x15e418e804b00f2 0x14cc21482a50ba6 0x9ec11c828b0a8e) (w 0x5842a483df0426 0x15920b0c04f0342 0x58422a844706c2 0x1792027c04f0342)) (q (w 0x13a0b0c36d06d6 0x774169404f884a 0x90e08f84fc8427 0x1502057c0af0681) (w 0xeba075c54301d6 0xa6213dc35d0602 0x73414c428b842e 0x54185821706ba))))))))) (q (q (q (q (q (q (q (q (w 0xb961b3840085a7 0x98218ec21704b9 0x33c1b743418bbe 0xcb2067c401080a) (w 0x10121b0c1b1068e 0x15142ab83c10bf2 0xd821b6c42b083a 0xdbe00883618616)) (q (w 0x4121bbc42b01b5 0xc2c1ae43858616 0xf7e21080da8767 0xfa41f7810107a1) (w 0xf461d884808203 0x52a10fc21f04a5 0x85c24c8015036e 0x87e2a98253043e))) (q (q (w 0xfce0d082270029 0x2be1f480af07d9 0x2ba087c10f01d9 0xcb21fac14909a6) (w 0xea2204c3a90602 0xb4036421d843a 0xe7c0f3802e80db 0x2ba017c3370732)) (q (w 0xbca057c0cf032a 0x52067c40507ce 0x9720f3c385033a 0x540d885ab038e) (w 0xe7e06a821c8363 0x15da172c3c105c9 0xdf2209c3ed024a 0xd8c00880d70336)))) (q (q (q (w 0xcba008c30b0766 0x3321d9c3330382 0x33602d853d057e 0x4562a0812b0229) (w 0x440f381cd0515 0x10c610b82528257 0x1fa21bc4850b5d 0x13d403fc53d0ad6)) (q (w 0x3840c244498a8a 0xf341e58161025e 0x1122097c407080a 0x86c0fb41858112) (w 0xa841c244498782 0x156c21842a18022 0x5a405f8152870b 0x112e18083a88863))) (q (q (w 0x10de1328283086d 0xeb607482170759 0x68208ec0f50239 0xb42164c2cd0592) (w 0x7ce1ae836303e6 0xaec15e82e30685 0xbd417b80ad037a 0x10e42068399073a)) (q (w 0x101a0dec1990816 0x8142b542cd87ce 0x85c15142058312 0xb461ba835c8547) (w 0x9f6142827d0341 0xa1611f81ef0b1d 0xb8e03e84270a89 0x6f618983e3037a))))) (q (q (q (q (w 0x5d21bac22f04b9 0x76c301417582b2 0x44c12780bc83b7 0x6740cf804e817b) (w 0x5c40b98096849f 0x55c0a285b082e3 0x5ce2bf8404828b 0x65e1e781970685)) (q (w 0x84405f80d302a5 0x4ec09f8545012e 0xfe41718427024a 0x3d405040d38aae) (w 0x6cc0ec82ee8277 0xa26144860e827f 0x94c138c1cd04e1 0xa62177c21b0be2))) (q (q (w 0x156c22b825304e2 0xd0e104853484e3 0x173c1a2832903e5 0x173a1f3c1b503fa) (w 0x7741f3445183e6 0xa1614285ce87cf 0xb2c12a806b0535 0x7fc17744538026)) (q (w 0x102c259801305e2 0x12c03742ef8b8a 0x94c10b82a908ab 0x118e0d9832c88bf) (w 0x6d2232c00d0b39 0x174a233c1fd037e 0x114c2f744698472 0x11ae10d84538816)))) (q (q (q (w 0x4442ca813f0af1 0x1514132827d00fa 0x9c425985d6827f 0x6aa237c26508db) (w 0xc24a848d032a 0xa6c002800b032b 0x11de12a82530532 0xbc4259855b08ae)) (q (w 0xdfc1c0846f03fe 0x4fc2a3821b08d6 0x154c2a2855104ca 0x17bc1a18594827f) (w 0x99413e807d03ae 0xd0e21385450846 0xdfe0fe81a308bd 0x15742ad81dd050a))) (q (q (w 0x17bc25e84b30af2 0xd0c2a3807d05e6 0x155c2a2813f0a92 0x994211841b084e) (w 0x6cc1a0413f8a96 0x17e02f81a0850b 0x14cc01d8261035a 0xe0611281a08687)) (q (w 0x117e2b1848f03a9 0x7f40d1806b04b1 0xebc07e83d280d7 0x1ec17940fd8752) (w 0xf1c03343d384de 0xc141c5820303ea 0x124c16d82dd029a 0xa6c0f1800b03aa)))))) (q (q (q (q (q (w 0x140ca40678532 0x656005825304aa 0x9820eac22f0635 0xc840d181e38692) (w 0x740a841f58a8e 0xa7410b804b04be 0x55c1ff81cd03ee 0x5d40c4835d0a86)) (q (w 0xd941b383950a9e 0xbd41018201064e 0x171424d84790966 0x1654222817d0222) (w 0x1f4142854d061e 0x108c2a8813f0a96 0x106c2ab84270a8a 0x117a0fbc5490aa6))) (q (q (w 0x1ac00582f50402 0x99c25981cd0536 0x17c42ac849b04d6 0x14dc22282ef0b8a) (w 0x2c22f406b8436 0xa6414d826b04ce 0x42a16dc45704e2 0x101c0ab856b0056)) (q (w 0x78407882db0a36 0x35c060837d012e 0xca41ae836306ca 0xae1a8855703fa) (w 0x150c09385770a81 0x62c0ba815f0866 0x14cc21f83c9090e 0x9bc1c582010722)))) (q (q (q (w 0x11e417982f504d6 0x146c24d84b5095e 0x3c610d829908ae 0x10fc1d780e90631) (w 0x3c41c5830106b6 0x13fc25a807d05ea 0x684255849b046a 0xac0e681d90532)) (q (w 0xd2c1a683f107ee 0x1ac10d84270a8a 0x154420d855706a2 0x4941fc402b8846) (w 0x10041c883bf0316 0x12cc28d82f501e3 0xdf40f082db08e2 0xd741b1836501ae))) (q (q (w 0x3a40a2410b86a2 0xebc1b584070096 0x15f416d85610536 0x86c25984b508ae) (w 0xebc07f810e824f 0x62c0ba818904b2 0x72423c855909fe 0xe442b184af0956)) (q (w 0x9ac13380670402 0xc0409382f305ea 0x7f40d1807d0216 0x155c1a8806b0436) (w 0xe2c07840678aa2 0x11e425a851b05ea 0x1f4257849b08ae 0xac03381cd0532))))) (q (q (q (q (w 0x108c2a8835100d6 0x106c2ab84270a8a 0x11d2015c3130436 0xd9c2e2815f00fa) (w 0x19e2a785790086 0x151421185510056 0xae20d8557084e 0x2fc074837d04f5)) (q (w 0x5642a1815302a2 0x7841b5840702ae 0x2c135826708be 0xa6414d804b032a) (w 0x156c22b857d0ac2 0x1f417a84b3096a 0xc4c10d85570aa2 0x15e40ff81fb06a2))) (q (q (w 0x108c01581ff06f2 0x2e20d84270a8a 0x804193836700d5 0x17141bc826b03fe) (w 0x2c2a6859505de 0x152c2a481f70a8e 0x15142118551027e 0x154c20d8557084e)) (q (w 0xd9c2c3854e8017 0x80c100832706ca 0x17142f784b305ea 0x15442a6830f0b2a) (w 0x1514211807d03aa 0xae20d8557084e 0x14f4037804d08b5 0x80424385cf0592)))) (q (q (q (w 0x12cc135826705ea 0x5f42e285ef0aba 0x934038404d8a8e 0x3c60ee845080d7) (w 0x3a4069812301d5 0xb41d483af077e 0x9bc299806b04b2 0x15742ad857d06fe)) (q (w 0x68c25e84b308f2 0x9a2035c1dd03fa 0xe442e782c90ad6 0xcac03582f50716) (w 0xf9c02680f10602 0x7740fe807d035e 0x109c2a284230aa2 0x151c2a9841b0aae))) (q (q (w 0x19c2a8402b8056 0x155a033c5450aae 0x604203406b840a 0x155c108806b071a) (w 0x8ec0f7853880d7 0x158403582a9054e 0x12cc25a84790b8a 0xac0ff82f5097a)) (q (w 0x774078830f00fa 0x15442a2800b00ce 0x152c211841b084e 0x83c163400b827e) (w 0x19e01680708057 0x1ae14c821704c6 0x12f4259855d08ae 0xa1c299807b05e6))))))) (q (q (q (q (q (q (w 0x6cc29a81cd03b2 0x140d540d384ca 0x1002002c25504a6 0x3ae1e083e90712) (w 0x2ba085c21b08ed 0x6b41a040af8782 0x156c2be82fc821f 0x4fe11f8468824f)) (q (w 0x17142b085a701d5 0xbc425984b5096e 0x54e2ee85d2828b 0x57e10781dd058e) (w 0x17ea069c0d30509 0x684112806780ce 0x15741ef81818412 0xbc40a284bd0aae))) (q (q (w 0x155414282650386 0x34c0ff85510016 0x6562a585490aa6 0x99413c82e704c1) (w 0x584054832483ab 0x9d40ea80ff0346 0x10141f5840104ee 0x153419b83c106f6)) (q (w 0x171428d85090aa2 0x7862ca85370b82 0xbcc13282790685 0x7842ab860507be) (w 0x1654205840d061e 0x15542a581950aa6 0x99405741958016 0x85c26884e50636)))) (q (q (q (w 0x15842d383a902ee 0x12dc180857d0b8a 0xbd423184b3096a 0xc4c06981ff0746) (w 0xf041bb838706a2 0x47a057c41d0aae 0x91c27e83ab01d2 0xfa41f68315024a)) (q (w 0x12cc25b857d0b4e 0xb420bbc5ef05e6 0x14cc02f81e183b2 0x5dc1328279021e) (w 0xf04057854d061e 0x10741bb842b0aae 0x154c2a58549032a 0x51202fc00b0aaa))) (q (q (w 0x15542a9854b03aa 0x14d40ff81b30016 0x2be2a8805f03ba 0xac0bbc22f0ba5) (w 0xc6a015c1dd0a6a 0x8340d08221027e 0xac2ab80af040e 0xae02f81dd0a6a)) (q (w 0xd741b180d70b15 0x17c015830f03ba 0x17e1ef85568057 0xdb4179855101d6) (w 0x9c425985090a36 0x1172057c21b08d6 0x1dc02682f30716 0x5142e782c90a7a))))) (q (q (q (q (w 0x54a026c5530782 0x15ac067413f83ba 0x1544215854500fa 0xb242ab83c1009a) (w 0x7f40d7813f058e 0x154c057854903ba 0x57c2ab404d8a8e 0x115c0858549028a)) (q (w 0x7fc17884b30ab6 0x3b2057c3510626 0x9440ac815d0252 0x53420283ed0756) (w 0xd742e283c10602 0x10ac1d085570a8a 0x7740578551083a 0x15842d3810b0a92))) (q (q (w 0x12dc2ad84570afa 0x7fc17884b3096a 0xd442a98313009a 0x146c1b6404d8a8e) (w 0x49c057c4b30a12 0x165420e85570782 0x33e2a6821b08d6 0x3c41548385015d)) (q (w 0x30420781a300ba 0x151c2a9813f03fa 0x7741ae836301ae 0x165419b817a80bb) (w 0x1740ff83a10aa2 0x15240ee835d06ca 0x1342a6830f019e 0x152c015854704da)))) (q (q (q (w 0xae00585550aa6 0x27c110803f0bf5 0x14d40e381d70342 0x3b2026c0b7050a) (w 0x15ac2c2405d80aa 0x30616382c90aae 0x67c24084570515 0xf540ef809f015e)) (q (w 0xa1429a8373038e 0xccc23180b703aa 0x15242a585550366 0x2de0e283d4813f) (w 0x13404f40cf8746 0x6cc2318333019e 0x33e0d18408813f 0x9c41e082530746))) (q (q (w 0x2bc2ab855b0afa 0x86c2358579083a 0x146c172805e81af 0x15442bc85ef0b8a) (w 0x16dc179405f8a9e 0xcd403e83e901e3 0x1184152410b865a 0x101406081590ad6)) (q (w 0x1f417984b50ac2 0x68c0d78253042e 0x15142ad83c10216 0x107421580af0aae) (w 0x9b406b854900be 0x15542a5809f0a8e 0x154c01583110016 0x1c24581a880bf)))))) (q (q (q (q (q (w 0x8041e183230292 0xf741bd83370406 0x14dc2e0854d0aa2 0xd2410b826280fb) (w 0x27e0fe81cd0532 0x7f40eb828703c5 0x522060c07b0a66 0xd5a06bc48b0402)) (q (w 0x23c1b4839b018e 0xfbc19182df0152 0x80c10083c3078a 0xc0c2a8837b066e) (w 0x17042e2850909de 0xe0c22284db0a6e 0x2bc03e40c78a9a 0x1f62e284b305e2))) (q (q (w 0x1c17a80d70351 0xf7419b832303ea 0x1714259854d0aa2 0x9dc13285370b82) (w 0x85c2cd40d784ea 0x10742ab83c10752 0x99413c853301ae 0x14dc27f824900fa)) (q (w 0xbc405780c680fb 0x1714259807d04da 0x17c2a683830606 0x15542a5802b0a9e) (w 0x9c2005c5530016 0x33c129402b8436 0xd2c0d785aa80bf 0x152414c8217002a)))) (q (q (q (w 0x165400881cd03ba 0x12cc22b800b0b8a 0x27c0d6835e80fb 0x33e0d68014815f) (w 0x2bc2a480c1045a 0xa142ca840b0596 0x7fc179800b0512 0x35e2a5807d05e2)) (q (w 0x8a085c1af0045 0x76408585ab0696 0xa429e40238022 0x1cc09e80770092) (w 0x36e06d8009051e 0x541e9810b8a66 0x49e1798453042e 0x77403d810b0369))) (q (q (w 0x35c2a381270a92 0x7fc011859505e6 0x2c2a5807d05e2 0x17d407b829880fb) (w 0x135c282819681af 0xe7405680cb0866 0xf3a056c1030732 0x155207bc2df0a06)) (q (w 0xefc1eb410b85c6 0x42c17941278802 0x152c03e85790b6a 0x1f62aa841b0aaa) (w 0xc2c2d580b701a5 0x7fc04f40b78366 0x34e25982cb05e2 0x15e408885c50816))))) (q (q (q (q (w 0x1f42ab83e3016e 0x2de0d9854b0016 0x12cc06081ff05e1 0x15e4085c5c50bde) (w 0x2dc2a4822d03ce 0xf8c005854b0366 0xe2c09340b780fa 0x114c25a851b05e2)) (q (w 0xc2c10b849b08ae 0x151c2a881e70256 0xd412b41278aae 0x7f400180358346) (w 0x121c06b81cd03a2 0x7fc1008203077e 0xb2c26d82f10802 0x864259851b0026))) (q (q (w 0x114c2e2840b088a 0x49c2a7857906ce 0xe2a385570aa2 0x1132008c1dd0021) (w 0x69c247830703a6 0x80410183cb0ac6 0x146c26d82f10802 0xd9c2e284450966)) (q (w 0x1524008854f0af2 0xe9c18980b70006 0x1f42ab83e30aa2 0x38a001c54b0016) (w 0x60c1cd80cb0156 0xc5c2a7804306ce 0x8041018487015e 0xb2c17883ef03fe)))) (q (q (q (w 0xf2c25984ef0a12 0x4441bd85c50816 0x15442a683370b2a 0x67402c82d88023) (w 0x542e982a90336 0xdea02cc22d03ba 0x16418683b7077e 0x155c0088549045a)) (q (w 0xc2a5800b00fa 0x101c065839a8023 0xb7c0548161011e 0xc0410082030646) (w 0x17041db82f107de 0x12cc27785090a36 0x85c10c83bf079a 0x114c1bd85c50a6e))) (q (q (w 0x15442a683370b2a 0x7f40d1821e815f 0x4c17881ff0402 0x171420583cb0966) (w 0x7742ca855106f6 0x10ca05bc3a70a92 0xe6c1f780cb0156 0x14241008203090e)) (q (w 0x5ec1e683cb09de 0xd9c1bd85c50086 0x151c05780b70a9e 0x15342ca83370022) (w 0x2c2a585570006 0x6c2001c07d0aa2 0x18041dd40118462 0x14cc1ed807b0102)))))))) (q (q (q (q (q (q (w 0x70c016803d0902 0x6cc2a5831b0bf6 0x102c06985ee8103 0x2ae0d9854b0b8a) (w 0x15e4055810b0a91 0x2c2a581b30022 0xc2c00c83d68157 0xd4217401986a2)) (q (w 0xd540e681d103fa 0x140418381010726 0x80c2b1814b034e 0x136c17881ff0402) (w 0x86425985090026 0x114c2e2840b088a 0xe9c00c854f0af2 0x151c18983fb0aa2))) (q (q (w 0x16ac0e281fc806b 0x7740ed83f3035e 0x13f41f640af8616 0x73c1f740b7877e) (w 0x3d42a084fd0136 0x14ca069c54501d2 0xfb427e81310826 0x35e2a283bb077e)) (q (w 0x8cc03b82cf0a79 0x2bc2bc85b505e6 0x152c05580350a92 0xd6005800300fa) (w 0x16542da83df05e5 0xe2a58003006a 0x2b4081820101ed 0x1714277851b0802)))) (q (q (q (w 0x8c2a783670086 0x9ac1898551074e 0x155c142854704ce 0x15e201ac2650aaa) (w 0x8e2aa80350046 0xd6081823701ed 0xc01185950b69 0x100203ec54b0016)) (q (w 0x97201ac407006a 0x151c055c231019e 0x2b600182650016 0x7340ee85f10a91) (w 0xc840d1824b03fa 0xb7c1c984c30612 0xd440ff8201006a 0x92067c26704d6))) (q (q (w 0x8ac2f881a1039a 0x165406d8015042e 0x8cc06d8014804b 0x33c17a80250a92) (w 0x171429b851b0b82 0x15342aa8551074e 0x9bc29982490b2a 0x155c011807d015a)) (q (w 0x962a5800b0006 0x140419d80cb022d 0x8041e78399073a 0x100401a82370206) (w 0x10c277851b0672 0x942a783670b8a 0x155c011854d0b2a 0x154400583a70a96))))) (q (q (q (q (w 0x8e2aa841b0006 0x166a012c2650509 0x9b413c85330462 0xc011826507c6) (w 0x7f2001c00b0a96 0x8e0ec801504b6 0x6bc0d082390029 0xd618585ab03c2)) (q (w 0x1f618d83b108c5 0x2b61a4823104bd 0x32e2a2846d0a8d 0x33e00184230aa9) (w 0x36e01d82310bf5 0x1522071c1df0a69 0x96c116849b013e 0xe0c08284450bde))) (q (q (w 0x153c06d854d061a 0x66c0cf80230526 0x33c1f1800b0a96 0xb4c2a4402384ca) (w 0x27e02c836f06c2 0x27c071822d00cd 0x684111801480cf 0x7f40e6806a813f)) (q (w 0x1642a4809f037e 0x152c143853300f6 0x153c1c185ee80b3 0x19c2a6805900d7) (w 0x12f4259855d08ae 0xa1c299807b05e6 0xc005854b0046 0xfc08a402384ca)))) (q (q (q (w 0xc3407485fb005a 0x90403483b70776 0x27c25e85330446 0x83417882870342) (w 0x152c01181ff040e 0x99406780030016 0x66c0cf82908047 0x101c1b283a480b3)) (q (w 0x150c0ba815901ba 0x10ac2a280f900cf 0x155c14a84190652 0xedc1dd81e7089e) (w 0xf8c120823f0472 0x8cc07c80d6813f 0x10ac20c854500ce 0xa441a381bf006a))) (q (q (w 0x155c001800b013e 0x33c1f1802300b2 0x12d42b084bd08f2 0x152c17984b70b4e) (w 0x181c0c4403584ca 0x10ac06e854502ea 0x4141ac835b074a 0x12c00a819d038e)) (q (w 0x1524138829d042e 0x115c132855703ba 0x1534233806b039a 0x12f42598479006a) (w 0xc005854b05e6 0xf8c011854704ca 0xc2a58377019e 0x101c1a981468047)))))) (q (q (q (q (w 0x106020803582b2 0x8e00182150045 0xf412380e902d9 0x8c412f83bd005a) (w 0xbcc13c85330856 0x12cc29b8435061a 0x2ac2a783830b8a 0x16605682850a9a)) (q (w 0x5418581e10945 0x10ac065854880d7 0x9b403581b503ba 0xf8c10a8015042e) (w 0x150c0ac8404802b 0x15141dd80d7077e 0x34c01a854280d7 0x10ac2a2806b01d2))) (q (q (w 0x1a42ab854f0bde 0x12d42b084bd087a 0x1ae17984b70b4e 0x27e1dd8123016d) (w 0xb404f80e90081 0x17b42a040418a8a 0x3a401a809b0a86 0x10404c832b077a)) (q (w 0x68c12b842b0a8a 0x155c2a785ef00d6 0x156c25e843d00d2 0x169c25a85610966) (w 0xdfa01ac2f3096e 0x9c42a482270a76 0x15742ad8035042e 0xddc17984bd0966)))) (w 0x541f1826d0a8e 0x83 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1080987062180216894),(2,846849518089057878094811643976),(5,1089994261434957886),(8,133606435250391),(9,3514711),(10,4929222291818579475921147580366940),(12,139104530292967),(17,9298167938769465606206),(18,15503908953),(19,157236672782361),(21,1022601340835518593685573533783),(23,500916249596007454154219261456565037301832),(25,16309297352),(26,188590986498657720310478521193660456839536240321085472),(32,2810224689523184807560229445572573479712817214),(33,72544182816105883194867772),(38,8597223190273526988967),(39,15101165768),(44,4929222286076218370442241516470334),(46,11289817230366640332827),(47,61483731963610805967747849626655055954),(48,58492522465417467091385158907046854688),(51,63144820767613896805240712396754395168),(54,10552217705386803986458),(58,10551960998558776647712),(62,9039999098385984061655),(63,96723363430811550276370457),(64,389325069623559590555019286231982844338267),(70,4564017578460587901919727410724893),(71,222104838832168),(72,1693481561117065304),(79,7626787713307810655442106802184280),(80,1035929081647349928),(87,1139544312159985883),(89,139100905234459),(90,2072640),(92,1040440377856114857),(94,2140056523923073073162),(96,8080642292567165902881),(99,39881505127372566143727799411218718782),(102,871575983245312024711900414040),(103,1008872293537644606),(106,186372858675272),(108,33248928306542126614069270),(113,8634116677871190278348),(117,7708246618080573860065766055575640),(120,13909281932424078098464),(126,921139219441970303187357958226),(128,931043344219167655751412547668),(130,9298276039463033012434),(131,1135043461982617785),(132,1067480119709925581),(135,14497276105),(137,213308745809960),(140,594281945629638485871178530876),(142,1094477526137757862),(149,57494222599009442308622323429696831579),(151,63144820480378256494233441151901745212),(157,8966153550553824026792),(159,15772385499),(160,560805447551327495981420038560181316354080),(170,1094477526070542490),(176,37783101318056363772248104),(184,139100905865373),(185,309520072064607570598071566368),(187,129207382008023),(188,1572927),(190,237501894344766),(192,708171525870361576051837485088),(194,96723363741598963670655038),(204,233103847833662),(211,3187043),(222,41376906914943116114518246873719504958),(228,3186995),(234,968382779656773721),(245,4058707068668082339862),(246,1878069771875614780),(249,9298240006267967611082),(261,15101231313),(265,9298240006267967594700),(270,916177787583101432530488442964),(286,133605831123122),(289,7084378484502506184761),(290,3187015),(291,968379483135352889),(295,1843413),(310,136353803935833),(312,1022601340060746334840560476242),(318,136903762043084),(319,3088731),(322,15503917271),(323,119311441690777),(336,5111781311830805532668081095794900),(337,120960977551443),(358,1589839395187032124),(367,222656742391880),(370,114852565094406983399596124),(381,120960977158227),(398,118761685827667),(399,3350835),(408,309521584070648513799190675530),(412,111225344864161881983295561),(440,133605831098523),(442,120411020517574),(443,16174030881),(447,56830298131232406746903514391735943200),(448,118211661627592),(463,7504778790200465546214546518671432),(470,1666447872617250931),(473,127008761258150),(488,41211037661392760617339565255314423991),(490,9150666051479267770566),(492,76171477324280667164786838),(494,72544035224141094166511678),(495,16979337249),(506,7626485627525516440342995218825288),(517,235302871089214),(518,3514721),(524,1053962173532438726),(536,1058452027854921882),(537,224853617901608),(539,37388939196686751627108085766554132542),(540,3481969),(541,3514655),(544,118209849516210),(546,228705801322558),(547,1785951),(548,31073240002289115171012515719541350462),(549,1666456664482406482),(550,72544182816108082352439358),(554,1288114711887855648),(555,3383643),(556,224855966539786),(557,123623217016592192866877450),(560,86322065391674),(561,127558852821207),(562,3320792277422894022699),(572,3547457),(576,614085967264501865862003212471),(579,224306009833544),(589,3416411),(592,2231322579063163345058535966031894),(620,3383659),(621,3416427),(627,1094477526137757846),(636,3023201),(637,3416435),(638,105565331071033),(666,127008023118026),(667,230904824578110),(668,14228791500),(671,299616551602750575809202159648),(684,3449175),(685,3383639),(686,3547423),(688,3416445),(689,213310893555784),(690,1753183),(691,1523775),(693,138548934615101),(695,188573626908734),(696,495447640218271766),(697,869297544702107818),(700,16108044399),(702,3383667),(704,1835103),(705,2072696),(712,120960977617053),(714,16108011631),(715,3383655),(716,3383583),(719,127558852821193),(720,1013428127752880278),(721,103366643826839),(722,123709488177302),(723,3449209),(725,1094503917638443206),(726,133605092802710),(727,309521584070634995852476137528),(728,103366039650362),(730,194071185047614),(732,13909281932423809597472),(733,13872496542763753201752),(734,33249039131139350811099168),(736,3449191),(738,227056533880894),(740,120960977617047),(741,123709622509772),(742,869295345343209638),(743,14765744330),(753,1094477526070509718),(756,1058469622188769351),(758,1094498968359362743),(759,33249039131141550371225632),(763,123709622419609),(765,127008023134358),(774,106389936675054052161355801)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s1240926,get4 s1240926 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s1240926 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x15341c183770bdd 0x153c1f1826d0082 0x167a00ac215002a 0x1502020c30b068e) (w 0x1d401b854302aa 0x12c082835b00e2 0x1524138829d042e 0xf8c0fe81cd03ba)) (q (w 0xf641dd403788ae 0x3e404f406981ea 0x19c1f180690146 0x95c129802d042e) (w 0x10401b81a30382 0x156c106819d0aae 0x8cc20c40378a8a 0xe0c2a681af006a))) (q (q (w 0x10ac01b854f0bde 0x11e42ae85610b4e 0x12f425984b5096e 0xf8c136854705e6) (w 0x16400a820d0336 0x2c2a5802306ee 0xc20e80cf0006 0x171409585948007)) (q (w 0x1542d8400b88ae 0xbda00ac04b0166 0x1340ff839909f2 0x6cc2318333066a) (w 0xd5c19c84648047 0x66422684db0872 0xd9c2bc8303088a 0x1ba01ac54f0aa2)))) (q (q (q (w 0x11642b8403780a2 0xaf415d8203090e 0x1461a284628083 0x1561f481ff0b71) (w 0x4fa02cc1b303a9 0xac42a480678556 0x1ae2a5800300d3 0xd41b380230a99)) (q (w 0x1ac2a783110af2 0xac42a482bd0576 0x15442a9854b0006 0xd4142854c8047) (w 0xaac011826502ee 0xac42a482bd0576 0x154c2a580030aae 0x94c06682fa8047))) (q (q (w 0xdc12281ab0a86 0x80c02085630002 0xaf415d82ab05ee 0x152c00182b10a92) (w 0x4c21d85c50966 0x6f413640018816 0xd9c2a6800105d2 0x4fc2a78579006a)) (q (w 0xaac2a880230a8e 0xac42a482bd0576 0x155c2a9854b0006 0x8e03380028003) (w 0x155402683c100a9 0x118c0288333066a 0x6ec06a40378366 0x15541e083e9043a))))) (q (q (q (q (w 0x142427d82f70846 0xe0c2e284450966 0xaec01b854d0606 0xc1588549057a) (w 0x151c2a785570a96 0x14402c8554806f 0xf0413b839e8083 0x111427d84230aaa)) (q (w 0x1042a683030706 0xaf415d8547006e 0x155c2a580030562 0x6ec1fa40378a9e) (w 0x12cc28482f707d2 0x14610b85908083 0x1561f4833500be 0x1bc02582290549))) (q (q (w 0x16619683470342 0x1460d1805104a5 0x7fc1bf81d700b2 0x154289840d05ee) (w 0x152415f853d0556 0x15f42ad85990562 0xe1c18983c10082 0x152c00182bb057a)) (q (w 0xc4401b84230aaa 0x154c000855700d6 0x85c22a82a48083 0x7341aa83fd0752) (w 0x13ec17b81ff06fe 0x12cc21d801309b6 0xe0c2e2840b088a 0xaac020854d0606)))) (q (q (q (w 0x152c00182b10a92 0x1ac18880370a9e 0x1062a980010aae 0x924020842304d9) (w 0x40358311006e 0x62ab85530a96 0x401bc2330b21 0xac415f85490a7a)) (q (w 0xc155854b0aae 0x150407980148003 0x1bc03a80270a86 0x7641438533004f) (w 0x42a58535050a 0xa140e181808083 0x151c25e855d0082 0x4c405a40418a92))) (q (q (w 0x169c205838f07de 0x14cc01384430876 0x76413e82870aaa 0xbdc0ff8535050a) (w 0x15242a385510082 0xf52020c54b0002 0xcb414281c70836 0x6cc00080410622)) (q (w 0x106000841d0a8e 0x2cc014808300c9 0x9e013806f0a66 0xacc29e80010556) (w 0x1654205843b0006 0x31c2c140558a96 0x115402a40598a96 0x10742ca840b0876)))))) (q (q (q (q (q (w 0x10600085490082 0x160c1748277005d 0x15442ca85c509de 0xd44012854d083a) (w 0x152c2a482ad07f6 0xf742c1402f8006 0x1562a683030002 0xc8c19b831d01f9)) (q (w 0x91428181a9000e 0x68c0dc856305be 0x41fd855100aa 0x152c00182ad055e) (w 0x13ec18182650a8e 0xe0c29b85c1088a 0x153c012841d0a9a 0x42a38041005e))) (q (q (w 0x172003c5490aa6 0xa7c1d7812d0252 0x13ec25b853700c2 0x12742ac84790936) (w 0x9141828005094a 0x121c2b1831f034e 0x494121402f8436 0xebc1f7802d01d2)) (q (w 0x156c2be85a704aa 0xbdc18084b3096e 0x6dc101833d07aa 0xabc2108545005e) (w 0x15441898351055a 0x7f420d8555039a 0x154c2a480070436 0xbe2a580030002)))) (q (q (q (w 0x12013c455004d 0x9a002c563048a 0x4159853d0556 0x152425e855d0006) (w 0x152c01781ff05ee 0x1062ae8026805f 0xbc0d18253094a 0xc159853d0556)) (q (w 0x154c003821b0a96 0x420e80010a92 0x102c21d8026805f 0xaac017841d0b2a) (w 0xc159853d0002 0x12013c5490a96 0x12cc00982f70406 0x15442bc85c50816))) (q (q (w 0x4189841d000b 0x152c00182ad055e 0x15242a980070436 0x107402c402f804e) (w 0xe0c2e284b305ee 0x9c2a7802f0a9a 0x9e2a9854b0002 0x9c136841b0001)) (q (w 0x1e2a580070492 0xa942fd804b00d9 0x9417b4027845e 0x7fc01385990966) (w 0xc442318333009a 0xaac2a581b30046 0x1a012c0070006 0x10ec22a40278046))))) (q (q (q (q (w 0x10742bc802f8816 0xc1558217054a 0x12e0138001000e 0x1419683c30121) (w 0xbdc12981e50346 0x102c25985090026 0x10742aa85790b8a 0xc2a5804b0836)) (q (w 0x942a383130002 0x9e2a980270622 0x94013841b04d9 0x16f2012c0010a96) (w 0x165409f854f018e 0x152c20d841d0aaa 0x400380030556 0x752013c553004a))) (q (q (w 0x153c18183dd0346 0x10742aa826d00ce 0x400385530836 0x9c2a580250a9a) (w 0x10428a40078006 0x9616f85030202 0x5c420881f10211 0xf5424083b50172)) (q (w 0x107420d819b033e 0x88c29c40278366 0xbdc25e855d0102 0xaac01380e303fe) (w 0xc2a482b30a7a 0x1c008841b0a96 0xf441ea40278002 0x70c0e2807c8083)))) (q (q (q (w 0xf6c020819b01c6 0x440d9841b004e 0x9e0008007083a 0xbdc1f783970315) (w 0x171420685a708e2 0x9c27e840b0a6e 0x151420d85550a96 0x442bc85510842)) (q (w 0x9e0008007083a 0x7ac06c80e90029 0xb4123803d0a82 0x99413c82610a66) (w 0x6cc0088579004e 0x10842a480070a96 0x420d8555083a 0x4041c983548023))) (q (q (w 0xb7c0d38503060e 0x136c17b82030ac6 0x111414b840d0b4e 0x15e4002840b0a6e) (w 0x151c13680190a9e 0xe9c1fd83130022 0x152415682af000e 0x106c2aa854b0006)) (q (w 0x16000841d0aa2 0x16d417b82030049 0x61c08183ea8023 0x37c0708433025a) (w 0x17142d384710282 0xba413b84870a6e 0x4419b82ad055e 0x142a68595066e))))))) (q (q (q (q (q (q (w 0x10742aa85450aa2 0xacc29e841b0842 0x152c2a482af055a 0xe9c1fd80030556) (w 0xa92002c001000e 0xc1558233005e 0x10742bc8005000e 0x140038001015e)) (q (w 0x8cc1b882a48003 0xc1558023061a 0x60008005000e 0xcb2002c1b30181) (w 0x13bc1cc833500a2 0xd9c20585c50026 0x142a885790a8e 0x417682eb06ee))) (q (q (w 0x4fc2a782bf0a7a 0xc15885490556 0xddc01a40058a96 0x4fc18880050a9a) (w 0xaf415d80010556 0x152c00182b10a92 0xa8c12940058aa6 0x118c0d181f90a8e)) (q (w 0x13bc1cc8335065a 0xd9c20585c50026 0x4fc2a783110af2 0xbb417582ab0aa2) (w 0xc15885490002 0x1e2ab80050a96 0x4fc00380350a99 0xaec1558005042a)))) (q (q (q (w 0x155c1588549057a 0xdc2a9854b0006 0xac415f85490a7a 0x152c00182ab0aae) (w 0x1610d82548007 0xc00083df0a95 0xe10d82528003 0x15c0a8801700c9)) (q (w 0x1e0ab81590a86 0xac29982830a8d 0x10140b9851b0262 0x10b42a283c1000e) (w 0xbfc13284250aaa 0x4044824f0416 0x11c400381868023 0x14cc20c800b0262))) (q (q (w 0xcc0cd828d037e 0x10a42ab80110aa6 0x10942aa842d0a8a 0x224127820b05fe) (w 0x18a008c5490002 0xa408f800f0042 0x13f429980390bee 0x151404481250262)) (q (w 0x4e1e0853e801f 0xa04243845b0a8d 0x4c2a98033036e 0x11c42cc806f00a6) (w 0xad4003800f030e 0x155c2a48011056e 0x10942aa842d0a8a 0x93c10582ff04ca))))) (q (q (q (q (w 0x154a008c0010112 0xdc003800f0026 0x10b42a285570022 0xbfc13284250aaa) (w 0x4044824f0416 0x7f40d18002800f 0x15e428481d90ab6 0x154c1e085af07da)) (q (w 0xa342fb85470066 0x3c03c85330506 0x155421685450852 0x82c17f8265084a) (w 0xe0008089049e 0xdc00785af0aa5 0xc2a4813f0af2 0x82c17f8265000e))) (q (q (w 0x10b40448557049e 0x421285550852 0x56422485428007 0x142428d812f01d6) (w 0x93c105802b08e2 0x5642d840078002 0x74092817302ae 0x2402280490036)) (q (w 0x1c13985330052 0x2241e0810f0a8e 0x1e2a481b70002 0x150c02b80f902a1) (w 0x4ba007c15702b2 0x10c00584710a36 0x15140038553001e 0x15542148551085a)))) (q (q (q (w 0x6dc17c82ab084a 0xb142a482d5009e 0x1e2ab80010006 0xcd414c827f07d5) (w 0x3e0fe81cb039a 0x6bc12c85950add 0xf0410d800f0346 0x41c2a383bb0aa6)) (q (w 0xec00f801d024a 0x240228049005a 0x1c03c85330052 0xb1417c804f0a92) (w 0x155400182ab05aa 0x10b421484250a8a 0x4127820b0112 0x7642bc40038aae))) (q (q (w 0x82c2e584370a6a 0x10b42a28429049e 0x1e00084250aaa 0x994003802b0a8d) (w 0x17142ca824f0416 0x7ca003c0010852 0x151c0f4821b0896 0x1c17f828505ae)) (q (w 0x146c2be85c50b2a 0xae404684050086 0x14f4127820b0a92 0x10b42a2856b0852) (w 0x10942aa83c10006 0x1542003c5570002 0x6bc18740098232 0xb0c0fe81f3009e)))))) (q (q (q (q (q (w 0x1c004813f03ba 0x15142aa856b0782 0xe9c2168429084a 0x155c000824f0416) (w 0x17a41ee40078006 0x2615082130602 0x17142ca85ab0af1 0x6fc299807f08e2)) (q (w 0xcc00181c7051a 0x151421480070aa6 0x42128555085a 0xd9c005854e801f) (w 0x11c42398561080e 0xb5c15c82ff030a 0x155c127820b0a92 0x154c019819b0a7a))) (q (q (w 0x15542148551000e 0x10b42a2856b084a 0x2e00780030002 0x66c1278009027d) (w 0x2c21285550852 0x1c2a980010066 0x11e40c282fe800f 0x15e4021817d0556)) (q (w 0x93c105800f000e 0x10942aa84290aae 0x421685450ad6 0x6000841f0006) (w 0xe15f82cd05e5 0x3b2003c167012d 0x72418283ab021a 0xcfc2198113098a)))) (q (q (q (w 0x542004c16302b6 0x2e02d82a5075a 0x3e1e683cb02c1 0xfa42dd81650011) (w 0xf0420282e507da 0x12d42b084b30afa 0xfba004c4b70b4e 0x1002008c33f0266)) (q (w 0x5a4003401387ca 0xee411e8106800f 0x105c07883ec802b 0x6e136854a8033) (w 0xee2002c2e10009 0xa00ec23d07c2 0x4d404b4003882e 0x10542504021826e))) (q (q (w 0xecc1a74023882e 0x9e400c4025865e 0x25406185728033 0xa601e811e804f) (w 0x52015c137012d 0x274186401581ea 0x2c408e402f803a 0x3bc04b40338276)) (q (w 0xde06480bc806b 0xe607280e70069 0x53a01dc00905e5 0x105c306404181ea) (w 0x1613980048087 0x47c090809d0069 0x1162b38000806b 0x4d401580bf0081))))) (q (q (q (q (w 0x3c0f6402b831a 0x12615d82de801f 0x54273801f0bd9 0x7e15e8048802b) (w 0x64a009c01305e1 0x52024c08701ca 0xe4050404b8616 0x1260b78048809b)) (q (w 0xbe049802f0b99 0x11a026c0e70099 0x5e01e8029002e 0xd2014c46102a1) (w 0x64c02480390b46 0x2140c9403582d6 0x142a4403982d6 0x1c022403d8ab6))) (q (q (w 0x3407f8036800f 0xd5c20183eb0152 0x15842d3832306aa 0x13c4279859709b2) (w 0xc0c1e0839b09de 0x154c2a7833706ce 0x15442aa85570a9a 0xc34013801c808f)) (q (w 0x24021404981ea 0x14f429982bf04f2 0x154c2a580870116 0x155c2aa80010aa2) (w 0x1084216842b00e6 0xee15f803a8013 0x2407a85a309cd 0xea004c18f0322)))) (q (q (q (w 0x29c01b403b80ee 0xc8c1ab800d01f6 0xc0c19884030756 0xcdc023854f06ce) (w 0x14242be84d90b2e 0x15342dd850b0ac2 0x15442aa85530782 0xde03482f2801b)) (q (w 0x14cc09c804d0071 0x14f4006803700f6 0x36289840d0076 0x6c0a1854d0b76) (w 0x10542a5842b0aa2 0x15542a983c10002 0xde210842d0aae 0x46c2ad80050051))) (q (q (w 0x14cc01285090062 0x49409c813707da 0xf040a18311006a 0x154c01d853d02d6) (w 0x162aa80010aa2 0x1424018805b0079 0x841f685330862 0x1401a81250272)) (q (w 0xf0401b803b0a7a 0x42a885530a96 0x10ac2a3801b0aaa 0x24210842d0aae) (w 0x50c00683e8800b 0x154c1e080010b2a 0x15542a8854d066e 0x14cc09c8016801b)))))))) (q (q (q (q (w 0x3400bc26504f2 0x155c21585550a96 0x140048421085a 0xac40058548801b) (w 0x1ec00c857d0556 0x4e41f685330a12 0x14f40b58035024a 0x152c21585510076)) (q (w 0x10b42ab85530782 0x152c00b80010842 0x10b4002800d0aaa 0x3c00140058012) (w 0x69426482bf00ee 0x5ac01183230a7a 0xb404c80a502ae 0x47409d83010326))) (q (q (w 0x5419b803309ce 0x1084024854d0056 0x152c21585510aaa 0x4a001c415085a) (w 0x23c00f82df0402 0xfbc1e583cd067a 0x146c299801107da 0x49409c85a7081a)) (q (w 0x64c26e84e109b2 0x31405d80d106ae 0x25c1b380410602 0x9c2a78007003a) (w 0x1054001804b005e 0x155400085510a96 0x155c21585470036 0x3d40048421085a)))) (q (q (w 0xac2204003800a 0x1407a84210092 0xcac2d640078006 0x9c00e803f0bc6) (w 0x3d400180070096 0xe0228421000a 0x1682002c5cb0b01 0x8bc2e485a50702)) (q (w 0x15942e781d70b02 0x6b41ba4007888e 0xb0416180050342 0x111c2b28581000e) (w 0xa000c001000b 0x15040bc8427000a 0x102fe 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h23 h59 h61 h71 h72 h103 h119 h125 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u69 := (R u103 (R u72 (R u71 Z330 71) 72) 103)
  have u67 := (R u103 (R u72 (R u71 Z333 71) 72) 103)
  have u79 := (R u103 (R u72 (R u71 Z335 71) 72) 103)
  have u87 := (R u103 (R u72 (R u71 Z336 71) 72) 103)
  have u8 := (R u72 Z353 72)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u95 := (R u128 (R u127 Z3252 127) 128)
  have u64 := (R u128 Z3264 128)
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
  have good : Claims4 f s1240926 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z2025,(R (R Z3198 u61 61) u64 64),(R u1 Z8 1)⟩,⟨Z796,Z2254,Z3635,Z796⟩,⟨(R u18 Z1303 18),Z2488,Z3847,(R u18 Z1303 18)⟩,⟨Z1617,(R u63 Z2811 63),Z4139,Z1617⟩⟩,⟨⟨(R u73 (R u65 Z449 65) 73),Z2091,(R u128 (R u127 Z3294 127) 128),(R u73 (R u65 Z449 65) 73)⟩,⟨(R (R (R Z966 u67 67) u81 81) u87 87),Z2307,Z3721,(R (R (R Z966 u67 67) u81 81) u87 87)⟩,⟨(R (R Z1392 u95 95) u123 123),(R Z2615 u59 59),Z3876,(R (R Z1392 u95 95) u123 123)⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u128 Z2899 128),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩⟩,⟨⟨Z571,(R u98 Z2157 98),Z3460,Z571⟩,⟨(R (R (R Z1070 u69 69) u81 81) u87 87),Z2356,Z3769,(R (R (R Z1070 u69 69) u81 81) u87 87)⟩,⟨Z1446,(R Z2670 u50 50),(R (R Z4017 u23 23) u87 87),Z1446⟩,⟨(R u98 Z1828 98),Z2966,(R u98 Z1828 98),(R u98 Z1828 98)⟩⟩,⟨⟨Z681,(R (R Z2221 u111 111) u123 123),Z3575,Z681⟩,⟨Z1200,(R u63 Z2394 63),Z3808,Z1200⟩,⟨Z1516,(R (R Z2750 u119 119) u125 125),Z4048,Z1516⟩,⟨Z1905,(R Z3017 u114 114),Z1905,Z1905⟩⟩⟩,⟨⟨⟨(R u72 Z185 72),(R u103 (R u72 Z2041 72) 103),(R u128 Z3214 128),(R u72 Z185 72)⟩,⟨(R u72 Z818 72),Z2259,Z3642,(R u72 Z818 72)⟩,⟨(R u82 Z1332 82),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3858,(R u82 Z1332 82)⟩,⟨(R Z1630 u64 64),Z2860,Z4160,(R Z1630 u64 64)⟩⟩,⟨⟨(R u73 Z486 73),(R u73 Z2097 73),(R u128 (R u127 Z3298 127) 128),(R u73 Z486 73)⟩,⟨(R u18 Z972 18),(R (R Z2328 u111 111) u125 125),Z3735,(R u18 Z972 18)⟩,⟨Z1401,Z2623,Z3882,Z1401⟩,⟨(R (R Z1768 u33 33) u39 39),(R (R Z2933 u59 59) u61 61),(R (R Z1768 u33 33) u39 39),(R (R Z1768 u33 33) u39 39)⟩⟩,⟨⟨Z617,Z2170,Z3488,Z617⟩,⟨(R u18 Z1081 18),Z2362,Z3786,(R u18 Z1081 18)⟩,⟨(R Z1470 u61 61),Z2680,(R (R Z4024 u23 23) u87 87),(R Z1470 u61 61)⟩,⟨(R u98 Z1841 98),Z2972,(R u98 Z1841 98),(R u98 Z1841 98)⟩⟩,⟨⟨Z722,Z2226,Z3589,Z722⟩,⟨Z1235,Z2446,Z3818,Z1235⟩,⟨Z1528,Z2757,Z4061,Z1528⟩,⟨(R u98 Z1936 98),(R (R Z3092 u59 59) u64 64),(R u98 Z1936 98),(R u98 Z1936 98)⟩⟩⟩,⟨⟨⟨(R u72 (R u71 Z386 71) 72),(R u103 Z2045 103),(R Z3228 u125 125),(R u72 (R u71 Z386 71) 72)⟩,⟨(R u82 Z906 82),Z2270,Z3663,(R u82 Z906 82)⟩,⟨Z1346,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3862,Z1346⟩,⟨(R u128 Z1651 128),Z2869,(R u128 Z1651 128),(R u128 Z1651 128)⟩⟩,⟨⟨(R u15 Z519 15),(R u73 Z2106 73),Z3327,(R u15 Z519 15)⟩,⟨(R u82 Z997 82),Z2332,Z3756,(R u82 Z997 82)⟩,⟨Z1413,(R (R Z2645 u119 119) u123 123),Z3886,Z1413⟩,⟨Z1780,Z2946,Z1780,Z1780⟩⟩,⟨⟨(R u15 Z632 15),Z2185,Z3506,(R u15 Z632 15)⟩,⟨(R u82 Z1103 82),Z2367,Z3793,(R u82 Z1103 82)⟩,⟨(R (R Z1496 u95 95) u125 125),Z2700,(R (R Z4030 u23 23) u87 87),(R (R Z1496 u95 95) u125 125)⟩,⟨Z1872,(R Z2990 u50 50),Z1872,Z1872⟩⟩,⟨⟨(R u15 (R Z749 u7 7) 15),Z2231,Z3614,(R u15 (R Z749 u7 7) 15)⟩,⟨(R u73 Z1267 73),(R Z2456 u64 64),Z3827,(R u73 Z1267 73)⟩,⟨Z1545,(R Z2778 u50 50),Z4124,Z1545⟩,⟨(R u98 Z1943 98),(R u128 Z3108 128),(R u98 Z1943 98),(R u98 Z1943 98)⟩⟩⟩,⟨⟨⟨(R u73 (R u65 Z441 65) 73),Z2065,(R (R u63 (R (R Z3247 u59 59) u61 61) 63) u64 64),(R u73 (R u65 Z441 65) 73)⟩,⟨Z917,(R Z2297 u61 61),Z3703,Z917⟩,⟨(R Z1367 u59 59),Z2601,Z3868,(R Z1367 u59 59)⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z2880 u64 64),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩⟩,⟨⟨(R u73 Z541 73),(R u98 Z2145 98),Z3335,(R u73 Z541 73)⟩,⟨(R u82 Z1011 82),Z2339,Z3762,(R u82 Z1011 82)⟩,⟨Z1426,Z2653,Z3935,Z1426⟩,⟨(R u34 Z1801 34),(R (R Z2960 u123 123) u125 125),(R u34 Z1801 34),(R u34 Z1801 34)⟩⟩,⟨⟨(R u73 Z651 73),(R Z2196 u59 59),Z3555,(R u73 Z651 73)⟩,⟨(R u82 Z1120 82),Z2381,Z3801,(R u82 Z1120 82)⟩,⟨Z1504,Z2732,Z4041,Z1504⟩,⟨(R u103 Z1881 103),Z2995,(R u103 Z1881 103),(R u103 Z1881 103)⟩⟩,⟨⟨(R u15 Z783 15),Z2242,Z3619,(R u15 Z783 15)⟩,⟨(R u73 Z1280 73),(R u128 Z2473 128),Z3831,(R u73 Z1280 73)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z2787,Z4131,(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u103 Z1985 103),(R Z3121 u123 123),(R u103 Z1985 103),(R u103 Z1985 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33),Z2028,(R (R Z3199 u61 61) u64 64),(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33)⟩,⟨(R u72 Z814 72),Z2256,Z3637,(R u72 Z814 72)⟩,⟨(R u18 Z1306 18),Z2499,Z3848,(R u18 Z1306 18)⟩,⟨Z1618,(R u63 Z2817 63),Z4153,Z1618⟩⟩,⟨⟨(R u73 (R u65 Z450 65) 73),Z2093,(R u128 (R u127 Z3295 127) 128),(R u73 (R u65 Z450 65) 73)⟩,⟨(R (R (R Z969 u67 67) u81 81) u87 87),(R (R Z2323 u111 111) u125 125),Z3722,(R (R (R Z969 u67 67) u81 81) u87 87)⟩,⟨(R (R Z1393 u95 95) u123 123),(R Z2616 u59 59),Z3879,(R (R Z1393 u95 95) u123 123)⟩,⟨Z1746,(R u128 Z2902 128),Z1746,Z1746⟩⟩,⟨⟨Z612,(R u98 Z2160 98),Z3463,Z612⟩,⟨(R (R (R Z1072 u69 69) u81 81) u87 87),Z2357,Z3773,(R (R (R Z1072 u69 69) u81 81) u87 87)⟩,⟨Z1447,(R Z2671 u50 50),(R (R Z4018 u23 23) u87 87),Z1447⟩,⟨(R u98 Z1836 98),Z2968,(R u98 Z1836 98),(R u98 Z1836 98)⟩⟩,⟨⟨Z719,(R (R Z2222 u111 111) u123 123),Z3577,Z719⟩,⟨(R (R Z1203 u8 8) u23 23),(R u63 (R u15 Z2398 15) 63),Z3809,(R (R Z1203 u8 8) u23 23)⟩,⟨Z1519,(R (R Z2752 u119 119) u125 125),Z4055,Z1519⟩,⟨(R u34 Z1906 34),Z3071,(R u34 Z1906 34),(R u34 Z1906 34)⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),(R u103 Z2042 103),(R u128 Z3215 128),(R u1 Z212 1)⟩,⟨(R u72 Z820 72),Z2262,Z3644,(R u72 Z820 72)⟩,⟨Z1337,Z2525,Z3859,Z1337⟩,⟨(R Z1631 u64 64),Z2862,Z4163,(R Z1631 u64 64)⟩⟩,⟨⟨(R u73 Z491 73),(R u73 Z2100 73),(R u128 (R u127 Z3299 127) 128),(R u73 Z491 73)⟩,⟨(R u18 Z981 18),Z2329,Z3737,(R u18 Z981 18)⟩,⟨Z1404,Z2636,Z3883,Z1404⟩,⟨(R (R Z1769 u33 33) u39 39),(R (R Z2934 u59 59) u61 61),(R (R Z1769 u33 33) u39 39),(R (R Z1769 u33 33) u39 39)⟩⟩,⟨⟨Z618,Z2172,Z3493,Z618⟩,⟨(R u18 Z1087 18),Z2363,Z3787,(R u18 Z1087 18)⟩,⟨(R Z1473 u61 61),Z2681,(R (R Z4025 u23 23) u87 87),(R Z1473 u61 61)⟩,⟨Z1850,Z2977,Z1850,Z1850⟩⟩,⟨⟨(R u15 Z725 15),Z2228,Z3591,(R u15 Z725 15)⟩,⟨Z1248,Z2448,Z3820,Z1248⟩,⟨Z1529,Z2767,Z4063,Z1529⟩,⟨(R u98 Z1937 98),(R (R Z3093 u59 59) u64 64),(R u98 Z1937 98),(R u98 Z1937 98)⟩⟩⟩,⟨⟨⟨(R u72 (R u71 Z388 71) 72),(R u103 (R u72 Z2046 72) 103),(R u63 Z3244 63),(R u72 (R u71 Z388 71) 72)⟩,⟨(R u82 Z907 82),Z2275,Z3665,(R u82 Z907 82)⟩,⟨(R Z1363 u59 59),Z2594,Z3863,(R Z1363 u59 59)⟩,⟨(R Z1653 u95 95),Z2871,(R Z1653 u95 95),(R Z1653 u95 95)⟩⟩,⟨⟨Z522,(R u73 Z2109 73),Z3328,Z522⟩,⟨(R u82 Z998 82),Z2333,Z3758,(R u82 Z998 82)⟩,⟨Z1414,(R (R Z2646 u119 119) u123 123),(R (R Z3922 u23 23) u87 87),Z1414⟩,⟨(R u103 Z1789 103),Z2947,(R u103 Z1789 103),(R u103 Z1789 103)⟩⟩,⟨⟨(R u15 Z633 15),(R Z2191 u59 59),Z3517,(R u15 Z633 15)⟩,⟨(R u82 Z1107 82),Z2368,Z3794,(R u82 Z1107 82)⟩,⟨(R (R Z1497 u95 95) u125 125),Z2704,(R (R Z4031 u23 23) u87 87),(R (R Z1497 u95 95) u125 125)⟩,⟨(R (R Z1874 u33 33) u39 39),(R Z2991 u50 50),(R (R Z1874 u33 33) u39 39),(R (R Z1874 u33 33) u39 39)⟩⟩,⟨⟨Z777,Z2233,Z3615,Z777⟩,⟨(R u73 Z1273 73),(R Z2458 u64 64),Z3828,(R u73 Z1273 73)⟩,⟨Z1546,Z2781,Z4127,Z1546⟩,⟨(R u98 Z1948 98),(R u128 Z3109 128),(R u98 Z1948 98),(R u98 Z1948 98)⟩⟩⟩,⟨⟨⟨(R u73 (R u65 Z443 65) 73),Z2076,(R u128 (R u127 Z3291 127) 128),(R u73 (R u65 Z443 65) 73)⟩,⟨(R (R Z938 u17 17) u23 23),(R Z2299 u61 61),Z3716,(R (R Z938 u17 17) u23 23)⟩,⟨Z1369,Z2604,Z3873,Z1369⟩,⟨(R u98 Z1735 98),(R Z2881 u64 64),(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩,⟨⟨(R u73 Z542 73),(R u98 Z2148 98),Z3337,(R u73 Z542 73)⟩,⟨Z1023,Z2341,Z3763,Z1023⟩,⟨Z1436,Z2654,Z3936,Z1436⟩,⟨(R u34 Z1811 34),(R (R Z2961 u123 123) u125 125),(R u34 Z1811 34),(R u34 Z1811 34)⟩⟩,⟨⟨Z654,Z2198,Z3561,Z654⟩,⟨(R u82 Z1121 82),(R u63 Z2385 63),Z3803,(R u82 Z1121 82)⟩,⟨Z1510,Z2745,Z4044,Z1510⟩,⟨Z1886,Z2997,Z1886,Z1886⟩⟩,⟨⟨(R u15 Z784 15),Z2250,Z3620,(R u15 Z784 15)⟩,⟨(R u18 Z1293 18),(R u128 Z2478 128),Z3833,(R u18 Z1293 18)⟩,⟨(R u63 Z1566 63),Z2789,Z4135,(R u63 Z1566 63)⟩,⟨(R u103 (R u71 Z1988 71) 103),Z3177,(R u103 (R u71 Z1988 71) 103),(R u103 (R u71 Z1988 71) 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R u103 Z2039 103),(R (R Z3200 u61 61) u64 64),(R u1 Z103 1)⟩,⟨Z815,Z2257,Z3639,Z815⟩,⟨(R u82 Z1323 82),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3849,(R u82 Z1323 82)⟩,⟨(R Z1628 u64 64),(R (R Z2829 u23 23) u39 39),Z4156,(R Z1628 u64 64)⟩⟩,⟨⟨(R u73 (R u65 Z452 65) 73),(R u73 Z2094 73),(R u128 (R u127 Z3296 127) 128),(R u73 (R u65 Z452 65) 73)⟩,⟨Z970,(R (R Z2325 u111 111) u125 125),Z3724,Z970⟩,⟨Z1394,(R Z2619 u59 59),Z3880,Z1394⟩,⟨Z1754,(R Z2908 u119 119),Z1754,Z1754⟩⟩,⟨⟨Z613,(R u98 Z2163 98),Z3465,Z613⟩,⟨Z1076,Z2359,Z3774,Z1076⟩,⟨Z1453,Z2678,(R (R Z4019 u23 23) u87 87),Z1453⟩,⟨(R u98 Z1837 98),Z2969,(R u98 Z1837 98),(R u98 Z1837 98)⟩⟩,⟨⟨Z720,Z2223,Z3578,Z720⟩,⟨(R u72 Z1222 72),(R u63 (R u15 Z2401 15) 63),Z3810,(R u72 Z1222 72)⟩,⟨Z1520,Z2753,Z4056,Z1520⟩,⟨(R u34 Z1916 34),Z3085,(R u34 Z1916 34),(R u34 Z1916 34)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R u103 Z2043 103),(R u128 Z3216 128),(R u1 Z213 1)⟩,⟨(R u72 Z821 72),Z2267,Z3651,(R u72 Z821 72)⟩,⟨Z1342,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3860,Z1342⟩,⟨(R u128 Z1645 128),Z2863,(R u128 Z1645 128),(R u128 Z1645 128)⟩⟩,⟨⟨Z512,Z2102,(R u128 (R u127 Z3300 127) 128),Z512⟩,⟨(R u18 Z983 18),Z2330,Z3739,(R u18 Z983 18)⟩,⟨Z1407,(R (R Z2641 u119 119) u123 123),Z3884,Z1407⟩,⟨(R u103 Z1777 103),(R (R Z2935 u59 59) u61 61),(R u103 Z1777 103),(R u103 Z1777 103)⟩⟩,⟨⟨(R u15 Z620 15),Z2174,Z3495,(R u15 Z620 15)⟩,⟨(R u18 Z1089 18),Z2364,Z3789,(R u18 Z1089 18)⟩,⟨Z1490,Z2682,(R (R Z4028 u23 23) u87 87),Z1490⟩,⟨Z1852,Z2978,Z1852,Z1852⟩⟩,⟨⟨(R u15 Z747 15),Z2229,Z3596,(R u15 Z747 15)⟩,⟨(R (R Z1256 u9 9) u17 17),Z2450,Z3823,(R (R Z1256 u9 9) u17 17)⟩,⟨Z1536,Z2768,Z4114,Z1536⟩,⟨(R u98 Z1938 98),(R (R Z3094 u59 59) u64 64),(R u98 Z1938 98),(R u98 Z1938 98)⟩⟩⟩,⟨⟨⟨(R u72 Z405 72),(R u103 (R u72 Z2047 72) 103),(R u63 Z3245 63),(R u72 Z405 72)⟩,⟨(R u82 Z910 82),Z2276,Z3670,(R u82 Z910 82)⟩,⟨(R Z1364 u59 59),Z2595,Z3864,(R Z1364 u59 59)⟩,⟨(R u34 Z1719 34),Z2875,(R u34 Z1719 34),(R u34 Z1719 34)⟩⟩,⟨⟨(R u15 Z530 15),Z2117,Z3331,(R u15 Z530 15)⟩,⟨(R u82 Z999 82),Z2335,Z3759,(R u82 Z999 82)⟩,⟨Z1421,Z2647,Z3931,Z1421⟩,⟨(R (R Z1796 u67 67) u97 97),Z2958,(R (R Z1796 u67 67) u97 97),(R (R Z1796 u67 67) u97 97)⟩⟩,⟨⟨(R u15 Z634 15),(R Z2193 u59 59),Z3551,(R u15 Z634 15)⟩,⟨(R u82 Z1108 82),Z2370,Z3799,(R u82 Z1108 82)⟩,⟨(R (R Z1499 u95 95) u125 125),(R Z2721 u61 61),(R (R Z4032 u23 23) u87 87),(R (R Z1499 u95 95) u125 125)⟩,⟨(R (R Z1875 u33 33) u39 39),Z2992,(R (R Z1875 u33 33) u39 39),(R (R Z1875 u33 33) u39 39)⟩⟩,⟨⟨(R u15 Z780 15),Z2235,Z3616,(R u15 Z780 15)⟩,⟨Z1274,(R Z2459 u64 64),Z3829,Z1274⟩,⟨(R u63 Z1557 63),Z2782,Z4128,(R u63 Z1557 63)⟩,⟨(R u98 Z1950 98),Z3113,(R u98 Z1950 98),(R u98 Z1950 98)⟩⟩⟩,⟨⟨⟨(R u73 (R u65 Z446 65) 73),(R (R Z2086 u9 9) u33 33),(R u128 (R u127 Z3292 127) 128),(R u73 (R u65 Z446 65) 73)⟩,⟨Z952,(R Z2300 u61 61),Z3718,Z952⟩,⟨(R (R Z1389 u95 95) u123 123),Z2606,Z3874,(R (R Z1389 u95 95) u123 123)⟩,⟨(R u98 Z1736 98),(R Z2883 u64 64),(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩,⟨⟨Z548,(R u98 Z2151 98),Z3339,Z548⟩,⟨(R (R Z1044 u17 17) u23 23),Z2343,Z3764,(R (R Z1044 u17 17) u23 23)⟩,⟨Z1439,Z2664,(R (R Z3943 u23 23) u87 87),Z1439⟩,⟨(R u34 Z1813 34),(R (R Z2964 u123 123) u125 125),(R u34 Z1813 34),(R u34 Z1813 34)⟩⟩,⟨⟨(R u73 Z663 73),(R (R Z2217 u111 111) u123 123),Z3572,(R u73 Z663 73)⟩,⟨Z1182,(R u63 Z2388 63),Z3805,Z1182⟩,⟨Z1513,(R (R Z2747 u119 119) u125 125),Z4045,Z1513⟩,⟨(R u103 Z1892 103),Z2998,(R u103 Z1892 103),(R u103 Z1892 103)⟩⟩,⟨⟨(R u15 Z787 15),Z2252,Z3632,(R u15 Z787 15)⟩,⟨(R u18 Z1297 18),(R u128 Z2480 128),Z3835,(R u18 Z1297 18)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z2805 u114 114),Z4136,(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R (R u103 Z2005 103) u111 111) u119 119),Z3194,(R (R (R u103 Z2005 103) u111 111) u119 119),(R (R (R u103 Z2005 103) u111 111) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R u103 Z2040 103),(R (R Z3201 u61 61) u64 64),(R u1 Z104 1)⟩,⟨(R u72 Z817 72),Z2258,Z3641,(R u72 Z817 72)⟩,⟨(R u82 Z1329 82),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3854,(R u82 Z1329 82)⟩,⟨(R Z1629 u64 64),Z2859,Z4158,(R Z1629 u64 64)⟩⟩,⟨⟨(R u73 Z455 73),Z2096,(R u128 (R u127 Z3297 127) 128),(R u73 Z455 73)⟩,⟨(R u18 Z971 18),(R (R Z2326 u111 111) u125 125),Z3733,(R u18 Z971 18)⟩,⟨Z1399,(R Z2620 u59 59),Z3881,Z1399⟩,⟨Z1766,Z2912,Z1766,Z1766⟩⟩,⟨⟨Z614,Z2166,Z3467,Z614⟩,⟨(R u18 Z1077 18),Z2361,Z3784,(R u18 Z1077 18)⟩,⟨(R Z1469 u61 61),Z2679,(R (R Z4023 u23 23) u87 87),(R Z1469 u61 61)⟩,⟨(R u98 Z1839 98),Z2971,(R u98 Z1839 98),(R u98 Z1839 98)⟩⟩,⟨⟨Z721,Z2224,Z3579,Z721⟩,⟨(R u72 Z1225 72),Z2435,Z3813,(R u72 Z1225 72)⟩,⟨Z1527,Z2755,Z4059,Z1527⟩,⟨(R u34 Z1922 34),Z3091,(R u34 Z1922 34),(R u34 Z1922 34)⟩⟩⟩,⟨⟨⟨(R u72 Z288 72),(R u103 (R u72 Z2044 72) 103),(R u128 Z3217 128),(R u72 Z288 72)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2269,Z3661,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1344,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3861,Z1344⟩,⟨(R u128 Z1648 128),Z2865,(R u128 Z1648 128),(R u128 Z1648 128)⟩⟩,⟨⟨(R u15 Z518 15),(R u73 Z2103 73),Z3317,(R u15 Z518 15)⟩,⟨(R u18 Z985 18),Z2331,Z3741,(R u18 Z985 18)⟩,⟨Z1412,(R (R Z2642 u119 119) u123 123),Z3885,Z1412⟩,⟨(R u103 Z1778 103),(R (R Z2938 u59 59) u61 61),(R u103 Z1778 103),(R u103 Z1778 103)⟩⟩,⟨⟨(R u15 Z622 15),Z2179,Z3496,(R u15 Z622 15)⟩,⟨(R u18 Z1094 18),Z2365,Z3791,(R u18 Z1094 18)⟩,⟨(R (R Z1495 u95 95) u125 125),(R Z2699 u114 114),(R (R Z4029 u23 23) u87 87),(R (R Z1495 u95 95) u125 125)⟩,⟨Z1860,(R Z2989 u50 50),Z1860,Z1860⟩⟩,⟨⟨(R u15 (R Z748 u7 7) 15),Z2230,Z3613,(R u15 (R Z748 u7 7) 15)⟩,⟨Z1262,Z2453,Z3826,Z1262⟩,⟨Z1540,(R Z2776 u50 50),Z4119,Z1540⟩,⟨(R u98 Z1942 98),(R (R Z3096 u59 59) u64 64),(R u98 Z1942 98),(R u98 Z1942 98)⟩⟩⟩,⟨⟨⟨(R u73 (R u65 Z440 65) 73),Z2064,(R u63 Z3246 63),(R u73 (R u65 Z440 65) 73)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2281,Z3697,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R Z1366 u59 59),Z2600,Z3866,(R Z1366 u59 59)⟩,⟨(R u34 Z1720 34),Z2878,(R u34 Z1720 34),(R u34 Z1720 34)⟩⟩,⟨⟨(R u15 Z531 15),(R u34 Z2131 34),Z3333,(R u15 Z531 15)⟩,⟨(R u82 Z1000 82),Z2337,Z3760,(R u82 Z1000 82)⟩,⟨Z1425,Z2652,Z3934,Z1425⟩,⟨Z1799,(R (R Z2959 u123 123) u125 125),Z1799,Z1799⟩⟩,⟨⟨(R u73 Z650 73),(R Z2195 u59 59),Z3553,(R u73 Z650 73)⟩,⟨(R u82 Z1109 82),Z2380,Z3800,(R u82 Z1109 82)⟩,⟨Z1500,(R Z2722 u61 61),(R (R Z4033 u23 23) u87 87),Z1500⟩,⟨(R u103 Z1880 103),Z2994,(R u103 Z1880 103),(R u103 Z1880 103)⟩⟩,⟨⟨(R u15 Z781 15),Z2240,Z3618,(R u15 Z781 15)⟩,⟨(R u73 Z1277 73),(R Z2460 u64 64),Z3830,(R u73 Z1277 73)⟩,⟨(R u63 Z1560 63),Z2783,Z4129,(R u63 Z1560 63)⟩,⟨Z1955,(R u128 Z3115 128),Z1955,Z1955⟩⟩⟩,⟨⟨⟨(R u73 (R u65 Z447 65) 73),(R (R Z2089 u9 9) u33 33),(R u128 (R u127 Z3293 127) 128),(R u73 (R u65 Z447 65) 73)⟩,⟨(R (R (R Z964 u67 67) u81 81) u87 87),(R Z2302 u61 61),Z3719,(R (R (R Z964 u67 67) u81 81) u87 87)⟩,⟨(R (R Z1390 u95 95) u123 123),Z2613,Z3875,(R (R Z1390 u95 95) u123 123)⟩,⟨(R u98 Z1739 98),(R Z2884 u64 64),(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩,⟨⟨(R u73 Z554 73),(R u98 Z2154 98),Z3341,(R u73 Z554 73)⟩,⟨Z1058,Z2345,Z3765,Z1058⟩,⟨Z1440,Z2665,Z3952,Z1440⟩,⟨(R u98 Z1827 98),Z2965,(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩,⟨⟨Z674,(R (R Z2219 u111 111) u123 123),Z3574,Z674⟩,⟨Z1197,(R u63 (R u15 Z2392 15) 63),Z3806,Z1197⟩,⟨Z1515,(R (R Z2748 u119 119) u125 125),Z4046,Z1515⟩,⟨(R (R Z1903 u69 69) u97 97),Z3001,(R (R Z1903 u69 69) u97 97),(R (R Z1903 u69 69) u97 97)⟩⟩,⟨⟨Z789,Z2253,Z3633,Z789⟩,⟨(R u18 Z1299 18),(R Z2483 u111 111),Z3837,(R u18 Z1299 18)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R u63 Z2808 63),Z4137,(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2011,Z3195,Z2011,Z2011⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
