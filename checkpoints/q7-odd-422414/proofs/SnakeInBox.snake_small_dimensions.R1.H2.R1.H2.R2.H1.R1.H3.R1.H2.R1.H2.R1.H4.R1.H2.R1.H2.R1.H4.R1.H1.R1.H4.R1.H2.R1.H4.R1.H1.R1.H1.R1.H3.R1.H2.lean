import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s2568379 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 128656685744206) (lf 155655) (lf 155655)) (lf 15906250925) (lf 53331750412305) (lf 13724936101522781667380)) (node (lf 113811198697611) (lf 12685090997) (lf 1540278906820018198) (lf 3244303)) (node (lf 101715094462613) (lf 95509714816837451367415836) (lf 68725987057741) (lf 3473761)) (node (lf 123705863905425) (lf 7047028807) (lf 136904835915977) (lf 136349643374616))) (node (node (node (lf 13355901063) (lf 126458870415456) (lf 13355901063) (lf 13355901063)) (lf 1450033) (lf 132506252353741) (lf 1693419988130136120)) (node (lf 6493974569610265067656) (lf 100617327796375) (lf 53332287348761) (lf 3440943)) (node (lf 120407060603027) (lf 7084401006900703232156) (lf 123709890863261) (lf 3285391)) (node (lf 10847144907794660253702) (lf 1663051) (lf 129758144512202) (lf 1753174))) (node (node (node (lf 9597722763) (lf 138554706460786) (lf 9597722763) (lf 9597722763)) (lf 132503030849681) (lf 120410953392339) (lf 876635)) (node (lf 12013756563) (lf 136901614297257) (lf 119311441666201) (lf 3440961)) (node (lf 103914386186389) (lf 12953559217) (lf 123709823844512) (lf 3219847)) (node (lf 11342766217) (lf 1679437) (lf 1080994218401956012) (lf 119858981978166))) (node (node (lf 112710479126669) (lf 133603213615283) (lf 7852499029) (lf 139104597278908)) (node (lf 47832446984199) (lf 103916399648939) (lf 6241869907) (lf 3440975)) (node (lf 35736342732825) (lf 12027736546106405347334) (lf 128108608643271) (lf 133050571571216)) (node (lf 129205167055019) (lf 1695823) (lf 7852679267) (lf 136351925076026)))) (node (node (node (node (lf 1204363) (lf 138552290541646) (lf 1204363) (lf 1204363)) (lf 8707709976289488486540) (lf 53331750363153) (lf 139104664576213)) (node (lf 927837190414786694) (lf 16443220149) (lf 118211661586583) (lf 3490073)) (node (lf 119307817394325) (lf 103916399665309) (lf 123709890978005) (lf 3162467)) (node (lf 1008911880453062808) (lf 7047028745) (lf 132506789159081) (lf 113260167282716))) (node (node (node (lf 84122371432583) (lf 136354475212896) (lf 84122371432583) (lf 84122371432583)) (lf 62125695688745) (lf 123709085524113) (lf 136905574121688)) (node (lf 7674638256168252850312) (lf 35737953558581) (lf 53332287332377) (lf 3162419)) (node (lf 120409073868947) (lf 1581231) (lf 9298167940976811344076) (lf 3482023)) (node (lf 127004935774343) (lf 129206509478091) (lf 129207784521898) (lf 1917034))) (node (node (lf 10403045515) (lf 106114751733905) (lf 133604958691475) (lf 2072701)) (node (lf 29139004497941) (lf 136901614280857) (lf 136903762026649) (lf 3547567)) (node (lf 103914386137229) (lf 106115557171361) (lf 1859683) (lf 85771570872336)) (node (lf 15637815465) (lf 7315628109) (lf 1657386792527921200) (lf 131953610063926))) (node (node (lf 918828892453707914) (lf 133603213598867) (lf 16443416787) (lf 3227907)) (node (lf 118207768879239) (lf 12550824091) (lf 120960977617098) (lf 3162451)) (node (lf 53330676293661) (lf 127008023060679) (lf 127558852591782) (lf 1245208)) (node (lf 1053937981860438154) (lf 1504245711217672206) (lf 7718199347) (lf 119859653066816)))) (node (node (node (node (lf 9597689991) (lf 136353804124246) (lf 9597689991) (lf 9597689991)) (lf 1360113478899417102) (lf 132505178595533) (lf 139104933028021)) (node (lf 82209907429036952849072136) (lf 1396146674501828646) (lf 972895731106496662) (lf 3260709)) (node (lf 119309428007049) (lf 139100906021021) (lf 139103053766869) (lf 3359079)) (node (lf 1417385) (lf 13490512009) (lf 1117024664621220008) (lf 128653330300956))) (node (node (node (lf 92919001391241) (lf 136354877866086) (lf 92919001391241) (lf 92919001391241)) (lf 62126769446957) (lf 8265082710607389065360) (lf 1121530463204868280)) (node (lf 3422740499) (lf 66524816023607) (lf 66526963769369) (lf 3359031)) (node (lf 981886983818403986) (lf 105565600006318) (lf 1843297) (lf 3342709)) (node (lf 819750800968704134) (lf 129206375243915) (lf 132507057873101) (lf 2064508))) (node (node (lf 13624369291) (lf 7084346957107568115856) (lf 133605361344659) (lf 8389500989)) (node (lf 99516339658901) (lf 136901614182553) (lf 136903761928345) (lf 3293509)) (node (lf 6936696433977169445004) (lf 178126521466952) (lf 16242229475) (lf 102264245534736)) (node (lf 8560118009301034123400) (lf 15906480331) (lf 132507057856689) (lf 113262180548666))) (node (node (lf 43433863553039) (lf 1482805) (lf 14564368533) (lf 3326211)) (node (lf 819738705199775878) (lf 35738222026781) (lf 990912328639266970) (lf 3424599)) (node (lf 53330676293649) (lf 118211393151111) (lf 66527500755017) (lf 113259898847256)) (node (lf 4094042157) (lf 114363102445710) (lf 133605898215603) (lf 131954281152576)))) (node (node (node (node (lf 10134610055) (lf 131956025983066) (lf 10134610055) (lf 10134610055)) (lf 97318524510351) (lf 114912858284177) (lf 1135043461982617780)) (node (lf 97316510998665) (lf 12416639155) (lf 53332287348821) (lf 3162411)) (node (lf 7969822186296669536392) (lf 139101174472877) (lf 139103053766813) (lf 3539303)) (node (lf 1368103) (lf 15638143177) (lf 130307900334283) (lf 1490998))) (node (node (node (lf 900812294652502150) (lf 138554169589866) (lf 900812294652502150) (lf 900812294652502150)) (lf 106114751783085) (lf 8855446076609772716176) (lf 1024059)) (node (lf 14161191059) (lf 66524816023577) (lf 123709622509769) (lf 3522871)) (node (lf 51131384569877) (lf 1441187618913452064) (lf 1585320401054597152) (lf 3449251)) (node (lf 3288670247) (lf 129207314768011) (lf 130307900154029) (lf 102266795671606))) (node (node (lf 86321394720907) (lf 1466419) (lf 1089990970954113170) (lf 139104664395965)) (node (lf 30238247673875) (lf 4094124075) (lf 9150562459341049888920) (lf 3162443)) (node (lf 8117414155484147122316) (lf 14228750536) (lf 1612345848116297798) (lf 123154966773776)) (node (lf 129204361732267) (lf 14027432077) (lf 132506990543024) (lf 126456320278586))) (node (node (lf 113809185431691) (lf 12416622771) (lf 1761367) (lf 3514795)) (node (lf 48932092846089) (lf 68723839311925) (lf 53332555816989) (lf 3244381)) (node (lf 106113677893777) (lf 1035941177416278150) (lf 13282160193960348811304) (lf 126454038577176)) (node (lf 11611234445) (lf 62127843434573) (lf 1099011914909499570) (lf 117661569302606))))) (node (node (node (node (node (lf 141838208024582) (lf 131955220676686) (lf 141838208024582) (lf 141838208024582)) (lf 12684992653) (lf 62127843434513) (lf 139104933028083)) (node (lf 113811198697607) (lf 12416622741) (lf 119311441748167) (lf 3490065)) (node (lf 119307280507029) (lf 106115557187757) (lf 53332555702301) (lf 3490145)) (node (lf 123708011454617) (lf 7047094345) (lf 136904835915945) (lf 1277980))) (node (node (node (lf 13356032135) (lf 128657893703776) (lf 13356032135) (lf 13356032135)) (lf 35737416622125) (lf 123709085556881) (lf 1693419987324829752)) (node (lf 7674566190327676371080) (lf 12282290327) (lf 66526426882121) (lf 3457327)) (node (lf 102814874558603) (lf 9298010295745849426076) (lf 139103322218653) (lf 3375473)) (node (lf 127005338443943) (lf 58829979639883) (lf 129758144512170) (lf 1785946))) (node (node (lf 10403029131) (lf 106114751766673) (lf 133605092925651) (lf 876603)) (node (lf 14161240211) (lf 136901614297241) (lf 136903762043033) (lf 3473729)) (node (lf 121506572230805) (lf 12953559201) (lf 123709823778976) (lf 3244411)) (node (lf 15637749927) (lf 6241755211) (lf 1135037413930401964) (lf 123157516910646))) (node (node (lf 112711552868493) (lf 133602810945683) (lf 7852433429) (lf 139104060407996)) (node (lf 100615582834835) (lf 103916399648923) (lf 121510733439179) (lf 3457359)) (node (lf 53328528777241) (lf 118211393167559) (lf 127008828350631) (lf 136349106503696)) (node (lf 129204361715851) (lf 1504246261309063238) (lf 7852679251) (lf 138550948364346)))) (node (node (node (node (lf 9799024774) (lf 123159664394326) (lf 9799024774) (lf 9799024774)) (lf 1433647) (lf 62128917192721) (lf 139104664576181)) (node (lf 927837190347636870) (lf 16443154581) (lf 118761685926086) (lf 3522841)) (node (lf 101715094446217) (lf 139100906021045) (lf 123709890977997) (lf 3228003)) (node (lf 1008911880453062800) (lf 14027399367) (lf 136904835670185) (lf 119857237147676))) (node (node (node (lf 110510650499207) (lf 138553498501216) (lf 110510650499207) (lf 110510650499207)) (lf 35737416622097) (lf 132505178546321) (lf 136905574121656)) (node (lf 7674638256168252833928) (lf 66524279136309) (lf 66526426865689) (lf 3277107)) (node (lf 120409073868939) (lf 1532087) (lf 8265136760400524181660) (lf 3506545)) (node (lf 127005875364007) (lf 113813212455051) (lf 1941613) (lf 1966192))) (node (node (lf 11476787339) (lf 132504104607913) (lf 133605361377491) (lf 8389566557)) (node (lf 46731190542357) (lf 106115288604825) (lf 136904298930377) (lf 3178821)) (node (lf 121506572181645) (lf 106115288670369) (lf 194621209395299) (lf 1179664)) (node (lf 12416524425) (lf 6241755149) (lf 1657386792527724592) (lf 136351656640566))) (node (node (lf 1171471) (lf 837769598330101906) (lf 14295916693) (lf 3260675)) (node (lf 118209782161559) (lf 12550758555) (lf 990912328639266970) (lf 3293523)) (node (lf 35736342700049) (lf 118210990497927) (lf 127008761233574) (lf 100065759117336)) (node (lf 1417261) (lf 114363102478534) (lf 134706483716307) (lf 123158187999296)))) (node (node (node (node (lf 10134560903) (lf 123159932829786) (lf 10134560903) (lf 10134560903)) (lf 1360113478899384334) (lf 114912858316945) (lf 1135043461982863572)) (node (lf 88520417992841) (lf 1396146674501828630) (lf 118761685827734) (lf 3309861)) (node (lf 6789122479188201341064) (lf 106115557138589) (lf 121510733455517) (lf 3424615)) (node (lf 1482921) (lf 14564335817) (lf 1925227) (lf 131951865233436))) (node (node (node (lf 110511187435657) (lf 138553901154406) (lf 110511187435657) (lf 110511187435657)) (lf 35737416572945) (lf 8855378520966094717072) (lf 1024115)) (node (lf 5570224147) (lf 66524279136297) (lf 123709622509781) (lf 3424567)) (node (lf 981886983818403978) (lf 1581121) (lf 1585320401323098192) (lf 3252619)) (node (lf 1035923583082487942) (lf 129207314800843) (lf 132507057873069) (lf 105564793733166))) (node (node (lf 13624500363) (lf 8855301943827497320616) (lf 981902380739747986) (lf 8389369917)) (node (lf 117108525703317) (lf 7084382990303170461848) (lf 9150593986187843240136) (lf 3342661)) (node (lf 8117288054694580748428) (lf 1679561) (lf 16242262243) (lf 105562780467216)) (node (lf 1400875) (lf 13758980237) (lf 132507057660081) (lf 117660227125306))) (node (node (lf 43433863536651) (lf 7852171315) (lf 16443482325) (lf 3350935)) (node (lf 963870386017198226) (lf 68723839311931) (lf 120410617757850) (lf 3473751)) (node (lf 88521223381137) (lf 127007486173319) (lf 66527500754985) (lf 117657945423896)) (node (lf 7315267629) (lf 113813011087502) (lf 134156727894226) (lf 133053792796736)))) (node (node (node (node (lf 11208351879) (lf 133055537627226) (lf 11208351879) (lf 11208351879)) (lf 11879702695) (lf 132506252353743) (lf 2039929)) (node (lf 114910844559501) (lf 101717107957927) (lf 66526426882133) (lf 3244331)) (node (lf 7969822190145161576584) (lf 139101174472861) (lf 139103322218709) (lf 3211625)) (node (lf 56628003282983) (lf 14564270217) (lf 130307900334251) (lf 1523770))) (node (node (node (lf 2885787659) (lf 133057014022256) (lf 2885787659) (lf 2885787659)) (lf 132503030849709) (lf 1728595) (lf 942187)) (node (lf 10403111059) (lf 101717107974297) (lf 136904298930391) (lf 3277117)) (node (lf 51131384569869) (lf 1441187618913386528) (lf 123709890896033) (lf 3506553)) (node (lf 7046832169) (lf 981897982156300426) (lf 139104396091597) (lf 105565330604086))) (node (node (lf 95118293049483) (lf 11289920815357093109778) (lf 1744981) (lf 139104127525053)) (node (lf 30238247673863) (lf 12685107379) (lf 9150593986187843141784) (lf 3244363)) (node (lf 8117414157133615890572) (lf 1630279) (lf 1612345848116297766) (lf 126453501706256)) (node (lf 102815948431499) (lf 15906611405) (lf 132506722107568) (lf 128655343566906))) (node (node (lf 96216999387271) (lf 12685058227) (lf 1540279456911474758) (lf 3547567)) (node (lf 84628054252200188107210772) (lf 35738221912093) (lf 68725718605853) (lf 3318163)) (node (lf 123705863938193) (lf 1035945575462789254) (lf 136905372803303) (lf 128653061865496)) (node (lf 15906218155) (lf 53331750412361) (lf 133605831098546) (lf 119860592590926))))) (node (node (node (node (node (lf 1138823) (lf 133054732320846) (lf 1138823) (lf 1138823)) (lf 15906349229) (lf 62128917192781) (lf 136905641320661)) (node (lf 783705509597364358) (lf 16443187381) (lf 119311441748119) (lf 3522833)) (node (lf 101715631349911) (lf 106115557187741) (lf 68725987057693) (lf 3514795)) (node (lf 123708011454609) (lf 7047159881) (lf 136905372803273) (lf 102265050841116))) (node (node (node (lf 7305658333200028598407) (lf 131956428636256) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 62125695688749) (lf 132505178579089) (lf 136905641238745)) (node (lf 7674638247921714299016) (lf 828762948696850582) (lf 66526426882073) (lf 3506479)) (node (lf 120407060603019) (lf 1581243) (lf 139103053717661) (lf 3441009)) (node (lf 100616656707719) (lf 12175328519691929477130) (lf 129758144315562) (lf 1835104))) (node (node (lf 11476770955) (lf 132504104607917) (lf 118211795902611) (lf 745531)) (node (lf 14161436819) (lf 106115288703129) (lf 136904298930389) (lf 3506497)) (node (lf 121506572230797) (lf 12953526449) (lf 123709555343520) (lf 3383707)) (node (lf 12416589993) (lf 7315497035) (lf 1135039063399170220) (lf 126456051843126))) (node (node (lf 112711552966797) (lf 133603213631667) (lf 14564368595) (lf 1139544861982818492)) (node (lf 118207768879251) (lf 103916399583387) (lf 121510733439131) (lf 3490127)) (node (lf 35736342732817) (lf 127007486189767) (lf 127558852821190) (lf 138548129792016)) (node (lf 129205167022219) (lf 1504246261309063182) (lf 7852679219) (lf 113262583201856)))) (node (node (node (node (lf 1543626759) (lf 128657222615126) (lf 1543626759) (lf 1543626759)) (lf 26941189316623) (lf 101553901283135817486237712) (lf 134706483601589)) (node (lf 1187857) (lf 9002857885867424759956) (lf 972895731106496662) (lf 3178789)) (node (lf 119307280490633) (lf 103916399599773) (lf 139103322218715) (lf 3309923)) (node (lf 434221) (lf 14564270279) (lf 1080992019110232232) (lf 123155772080156))) (node (node (node (lf 92919001325703) (lf 128658296356966) (lf 92919001325703) (lf 92919001325703)) (lf 62126769446959) (lf 132506252353681) (lf 136905573990584)) (node (lf 1204243) (lf 35737953558569) (lf 66526963769417) (lf 3309875)) (node (lf 837755303000948874) (lf 1532079) (lf 9298154428528259072156) (lf 3539313)) (node (lf 127005338427527) (lf 129207314784459) (lf 13429788191944845393964) (lf 1982578))) (node (node (lf 13624270987) (lf 132503030800529) (lf 120410953375891) (lf 8389566525)) (node (lf 86321931657363) (lf 136902151184553) (lf 123709622395033) (lf 3195205)) (node (lf 121508719730837) (lf 869298094524989600) (lf 133606435250403) (lf 95667175669776)) (node (lf 15637881001) (lf 14027432139) (lf 1657386792259289136) (lf 138550679928886))) (node (node (lf 25839664226315) (lf 1089971177462849682) (lf 14832836821) (lf 3285391)) (node (lf 118209782145171) (lf 846779546229620890) (lf 120960977617050) (lf 3342675)) (node (lf 53328528744465) (lf 127007083520135) (lf 1908841) (lf 102264782405656)) (node (lf 4094009387) (lf 936862535504150670) (lf 134706483716275) (lf 126456722931776)))) (node (node (node (node (lf 11208302727) (lf 126458467762266) (lf 11208302727) (lf 11208302727)) (lf 1360112928808026126) (lf 123709085573321) (lf 1135043461982863540)) (node (lf 97316511015049) (lf 1396146674501730326) (lf 118211594469526) (lf 3326245)) (node (lf 7969714099905612644488) (lf 139101174472885) (lf 139103053766861) (lf 3457383)) (node (lf 1482925) (lf 15638077641) (lf 7315742763) (lf 138548935098396))) (node (node (node (lf 110512261243017) (lf 133056611369066) (lf 110512261243017) (lf 110512261243017)) (lf 62126769446953) (lf 8855446076609906966672) (lf 1024107)) (node (lf 10134659219) (lf 66524279136281) (lf 136903762043093) (lf 3473719)) (node (lf 981886983751221386) (lf 35737953509409) (lf 1585320401323098144) (lf 3375481)) (node (lf 1035927981128999046) (lf 120410416439435) (lf 139104127639757) (lf 113261375242286))) (node (node (lf 7453250302387237781643) (lf 8855234388183685070992) (lf 1089988771796639890) (lf 68727329366077)) (node (lf 954862087519248530) (lf 9150449853405433594024) (lf 8265118743802991411352) (lf 3162439)) (node (lf 8117414157133615939732) (lf 1745097) (lf 1892455) (lf 113259361976336)) (node (lf 58827831894059) (lf 14832771277) (lf 132506990739664) (lf 119859250413626))) (node (node (lf 43433863536647) (lf 7852204085) (lf 14832803989) (lf 3449251)) (node (lf 963870386017198214) (lf 68723570860061) (lf 1810525) (lf 3490135)) (node (lf 106113677893785) (lf 127008023044231) (lf 66528037642313) (lf 119856968712216)) (node (lf 11879686315) (lf 1712209) (lf 134156727894194) (lf 136352327729216)))) (node (node (node (node (lf 13355835527) (lf 136354072559706) (lf 13355835527) (lf 13355835527)) (lf 11745452199) (lf 123709085573265) (lf 1693419988130267224)) (node (lf 114910844559497) (lf 101717107957911) (lf 53332287348809) (lf 3309867)) (node (lf 7969822190145161560200) (lf 139100905971869) (lf 123709890928797) (lf 3244397)) (node (lf 56628540203047) (lf 15638012041) (lf 130307900137643) (lf 1572928))) (node (node (node (lf 2885804043) (lf 136355548954736) (lf 2885804043) (lf 2885804043)) (lf 106114751783081) (lf 47834460741651) (lf 942171)) (node (lf 12013723795) (lf 136901614297269) (lf 123709622509721) (lf 3350935)) (node (lf 103914654638235) (lf 1441187618644951072) (lf 123709622460577) (lf 3539321)) (node (lf 11879653543) (lf 1053955576194228362) (lf 139104396091565) (lf 113261912113206))) (node (node (lf 112710479093899) (lf 133602945179827) (lf 6241820755) (lf 139104597410012)) (node (lf 47832447000599) (lf 12685107371) (lf 9150593986187708924056) (lf 3342667)) (node (lf 1318945) (lf 47834058006599) (lf 1612345848116068390) (lf 128652524994576)) (node (lf 129205167038635) (lf 14832738445) (lf 1085497268139327664) (lf 131953878499386))) (node (node (lf 113809185431687) (lf 12148170901) (lf 1540279456911474710) (lf 3227913)) (node (lf 84628054252200188107210760) (lf 68723839311917) (lf 68725987057749) (lf 3375457)) (node (lf 123708011454621) (lf 1035945575865442438) (lf 132506789404873) (lf 131951596797976)) (node (lf 12685025453) (lf 62127843434569) (lf 2007157) (lf 123159127523406))))) (node (node (node (node (node (lf 1204359) (lf 136353267253326) (lf 1204359) (lf 1204359)) (lf 15906218125) (lf 62128917192777) (lf 136905641320629)) (node (lf 927837190414786698) (lf 12685058197) (lf 119311441649815) (lf 3424537)) (node (lf 101715094462601) (lf 139101174472891) (lf 105181121517887267174711324) (lf 3539297)) (node (lf 864779649611399312) (lf 5973286921) (lf 136905372803241) (lf 105563585773596))) (node (node (node (lf 9740205152083657170950) (lf 133055940280416) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 35737416622121) (lf 132506252353737) (lf 136905641238713)) (node (lf 7674638256168252850316) (lf 1515577) (lf 66526963769429) (lf 3522863)) (node (lf 120409073885339) (lf 1581239) (lf 139103053652125) (lf 3457393)) (node (lf 127005875314855) (lf 120410416455883) (lf 1062978719843958954) (lf 1884262))) (node (node (lf 13624254603) (lf 132503030833297) (lf 133605361361107) (lf 13946297028757492023354)) (node (lf 7748434236364146507923) (lf 136902151184565) (lf 123709622493337) (lf 3522881)) (node (lf 121508719763613) (lf 12953460897) (lf 1013430876934635680) (lf 83572547584016)) (node (lf 11879653513) (lf 6241787981) (lf 1657386792527921232) (lf 128655075131446))) (node (node (lf 918828891648401546) (lf 133602945163411) (lf 14832804051) (lf 3162371)) (node (lf 100615582834823) (lf 12550824107) (lf 121510733373595) (lf 3211601)) (node (lf 53328528777233) (lf 113812943986823) (lf 127558852821158) (lf 85772107743256)) (node (lf 837765199746654346) (lf 1504246261309030414) (lf 7718330419) (lf 117660629778496)))) (node (node (node (node (lf 4764917767) (lf 133055269191766) (lf 4764917767) (lf 4764917767)) (lf 1360113478899417126) (lf 123709085573325) (lf 139104933028053)) (node (lf 82209907429036952849072140) (lf 1499191) (lf 118761685926038) (lf 3195173)) (node (lf 119309428007061) (lf 139100906021037) (lf 123709890977949) (lf 3342691)) (node (lf 160532187676712) (lf 15638012103) (lf 1117020816129196200) (lf 126454307012636))) (node (node (node (lf 110511187370119) (lf 131956831289446) (lf 110511187370119) (lf 110511187370119)) (lf 62125695688721) (lf 8855446076609906966728) (lf 136904768684216)) (node (lf 3422724115) (lf 35737953558553) (lf 53332287234073) (lf 3326259)) (node (lf 981870491076804746) (lf 1499311) (lf 9298167940976408625308) (lf 3309941)) (node (lf 127005875298439) (lf 120410282221707) (lf 139104396091627) (lf 2031736))) (node (node (lf 11476885643) (lf 132504104607889) (lf 133605092909203) (lf 8389501021)) (node (lf 117108257235091) (lf 136902151184537) (lf 136904298930329) (lf 3227973)) (node (lf 121508719730829) (lf 696397) (lf 15705358563) (lf 100065222246416)) (node (lf 15637749897) (lf 14832738507) (lf 132507057856721) (lf 105565599039546))) (node (node (lf 25839664226311) (lf 1089973376620322962) (lf 16443449557) (lf 3293443)) (node (lf 118209782145159) (lf 1548349) (lf 120960977551514) (lf 3359063)) (node (lf 53330676293657) (lf 127008023109831) (lf 66528037642343) (lf 105563317338136)) (node (lf 7315234859) (lf 114363102478478) (lf 134706483585203) (lf 128655746220096)))) (node (node (node (node (lf 13355786375) (lf 128657491050586) (lf 13355786375) (lf 13355786375)) (lf 11879702699) (lf 132505178595529) (lf 1117027414004367540)) (node (lf 97317584773263) (lf 1396146124410372118) (lf 1777753) (lf 3211559)) (node (lf 7969822190145161576596) (lf 106115557073053) (lf 121510733389981) (lf 3506535)) (node (lf 12081004712) (lf 14027399305) (lf 7181262891) (lf 1425454))) (node (node (node (lf 900812294115631238) (lf 136355146301546) (lf 900812294115631238) (lf 900812294115631238)) (lf 62126769446929) (lf 8855446076609906933904) (lf 1024091)) (node (lf 10403094675) (lf 35737953542169) (lf 119311441764505) (lf 3506487)) (node (lf 1286173) (lf 1441187618913452080) (lf 1585320401323032608) (lf 3424633)) (node (lf 1035927981531652230) (lf 129206509461643) (lf 139104127639725) (lf 131953073193006))) (node (node (lf 9887797121271134789642) (lf 8855301943827363070096) (lf 1089990970819895442) (lf 139104664527069)) (node (lf 1237015) (lf 1531963) (lf 9150593986187843240088) (lf 3342663)) (node (lf 8117414157133615939724) (lf 1745101) (lf 57731273252903) (lf 119856431841296)) (node (lf 10994736881380184383498) (lf 15906513101) (lf 132506990739632) (lf 123157785346106))) (node (node (lf 9961593089371192508422) (lf 7852171285) (lf 9003002018649834406036) (lf 3482023)) (node (lf 963870385950048390) (lf 35738221977629) (lf 68725987057755) (lf 3539287)) (node (lf 123705863938201) (lf 963883583378350214) (lf 66528037642281) (lf 123155503644696)) (node (lf 12684992683) (lf 53331750412365) (lf 134156727763122) (lf 138551351017536)))) (node (node (node (node (lf 11208417415) (lf 138553095848026) (lf 11208417415) (lf 11208417415)) (lf 792729753094504590) (lf 132505178595473) (lf 1693419988130267192)) (node (lf 114910844690577) (lf 12416639143) (lf 66526963769431) (lf 3359023)) (node (lf 102814874558611) (lf 139100905906333) (lf 139103322218701) (lf 3342701)) (node (lf 56628003266567) (lf 8560262142083443769480) (lf 129207851638955) (lf 1687630))) (node (node (node (lf 5033287691) (lf 136355683172466) (lf 5033287691) (lf 5033287691)) (lf 132503030849705) (lf 12470512453668838203410) (lf 942139)) (node (lf 14161207443) (lf 101717107875993) (lf 136903762043081) (lf 3375425)) (node (lf 121506840682651) (lf 12953559225) (lf 123709823844560) (lf 3187075)) (node (lf 12416524455) (lf 1053962173263995018) (lf 132507057627309) (lf 117659958689846))) (node (node (lf 95118293082253) (lf 102816485367955) (lf 7852433491) (lf 139104597409980)) (node (lf 47832446984211) (lf 12685107355) (lf 1794139) (lf 3359055)) (node (lf 18143888220177) (lf 56630687948871) (lf 1612345298024710182) (lf 131951059927056)) (node (lf 129204227498123) (lf 15906480269) (lf 1990771) (lf 133053390143546))) (node (node (lf 113811198713999) (lf 16443154611) (lf 1540279456911376406) (lf 3244301)) (node (lf 84122774184073) (lf 68723839311901) (lf 53332555767837) (lf 3440993)) (node (lf 106113677861009) (lf 1646665) (lf 132506789404841) (lf 133051108442136)) (node (lf 11879686285) (lf 62128917192783) (lf 68727597867061) (lf 126457662455886))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1eca421c44b0915 0x1d4a3d9c22f046e 0x1d363d9874d045a 0xd623d9c3ff07c5) (w 0xe2c1f748458726 0x3a4005484787e6 0x212e3a685cc9093 0x1afc426c7450e21)) (q (w 0x20842b78828909f 0x214e258877890a3 0x1d1435f48558ade 0x2166025808490af) (w 0x1b1a42dc41307dd 0x217619e86c78cf6 0x1ebc42fc4b10ed1 0x20c4429882090c3))) (q (q (w 0x218e2b787ae90a7 0x1b04432c7390e6d 0xcf4434c61f10cf 0x21b61c984dc90d7) (w 0x2a437c54d0ac9 0x13041ac4871889e 0x21d63a2869e90e7 0x1cde39b87390dfd)) (q (w 0x21e631088778a72 0x2a43dc56f0c39 0x1d1439a487d8032 0x22063a286fc90ff) (w 0x1564441c84d0e69 0x1d2a442c56f10f6 0x1a4a443c7ab0816 0xd440c786d10df6)))) (q (q (q (w 0x222633b87148d27 0x1ac234fc8570d3d 0xecc274485790fe 0x222e1ca859090ff) (w 0xfc2446c1c30b21 0xf34422488f8032 0x1c8a449c3f11123 0x10641ac48958e8a)) (q (w 0xeac1ac44138826 0x1b3c399871c8757 0x1a0a44bc3510b5a 0x83a341c72b0e0a) (w 0x17ac2d04899833a 0x1c8a44ec4e91137 0x8b419e489f90ea 0x228e32287a29143))) (q (q (w 0x7843cd48a58f36 0x3a424941e18f2e 0x190432187d4914f 0x224e44983f29153) (w 0x842425c56f1095 0x7563cb879b03aa 0x1aa2455c2690015 0xac414846a98e7e)) (q (w 0x22be1428618915b 0x8a611485770b91 0x15de1c583930925 0x197a458c27904d5) (w 0x1fda459c1f703f6 0x22d63f487eb0a1a 0x169245bc5af0ba9 0xc6c0ab48b98b5e))))) (q (q (q (q (w 0x22f623288909177 0x13bc27685410a86 0x2306261862e917f 0x1682461c6030bed) (w 0xb140cb48c58b5e 0x23261948796918f 0x1c0a465c2bf0225 0x233e36288cd8e0a)) (q (w 0x234e19d88d18a6e 0x1512371c7290dc5 0x1c143724729884e 0x1aca46ac6a50dcb) (w 0x49400546758cea 0x48c00546b38242 0x1f8a46cc11f11af 0x1e9246dc7d50c6e))) (q (q (w 0x10541ac48dd8a6e 0x151428f851b11bf 0xdbc1f548e18a82 0x237e28588de91c7) (w 0xd6428f840f0a85 0x239647084cd098e 0x239e28f851b06b1 0x13ba463c2cb118d)) (q (w 0x21ca474c515074e 0x233c19d4873896e 0x23b6228800a91d7 0x19dc35148ef8772) (w 0x4c2351c6c30426 0xd62098c1330012 0x1d143584133881e 0x23c642b82948d63)))) (q (q (q (w 0x1afa479c8670c41 0x23de14a88f58d62 0x1bc233cc6790d6d 0x1d1437746f18e72) (w 0x1cb247cc7350ddf 0x1a9a47dc5cd0cf6 0x23f6109867b8cf6 0x1eba47fc51506b1)) (q (w 0x1bbc37e4901893e 0x1e7446987a49207 0x1fac158882891a7 0x19b435549058f86) (w 0xd42336c69104b6 0xb2c0cb49078d96 0x63c33986949213 0x1a56301862c8ce7))) (q (q (w 0x242e10988750df9 0x2a486c44d091d 0x180c2fa490f876a 0x244e2a685a29223) (w 0x1b7a48ac6a30675 0x245e37e87458e8a 0x176248cc6030c51 0x2224379491b8b76)) (q (w 0x11d40a680d4923b 0x1340424287850e 0x205a48fc3f107d6 0x22a645487db0c8a) (w 0x13a2490c7390dc1 0x6ac2b44923876a 0x1eb4132879a924b 0x249e3d886330c72)))))) (q (q (q (q (q (w 0x54a494c56f0ab9 0x1114247492b8a2e 0x70c2ed492d896e 0xe542c7492f837a) (w 0x176a498c5d90bae 0x1c9a499c3930732 0x16942a949358cee 0x13ec409493780a2)) (q (w 0x169227dc78d1056 0x171249cc1f7040a 0x8ac19e493b87ae 0x24fe44f85c8927b) (w 0x176c2eb83d70b85 0x250e220848c9283 0x2a4a2c1c504a1 0x252603e894780f2))) (q (q (w 0xe7a4a5c37107e5 0x7d40cb494d839a 0x25460e28196929f 0x1a34333c73f0ccd) (w 0x17624a9c18f0006 0xe6c01b49558442 0x84434f833a92af 0x256e1c5837a92b3)) (q (w 0x188a4aec02107e1 0xfba42bc29510ae 0x14ba4adc3f312b6 0xac43c0495f88ce) (w 0x105c1ac4961855e 0x259605d800a92c7 0x157a4b3c2b50c41 0x19dc35a4969833a)))) (q (q (q (w 0x13c02885a892d7 0x25be1d983f292db 0x25c6025804d0b51 0x25ce205822f0b99) (w 0x168a4bac56f0c45 0x225436f49778b5e 0x1c9c33b86c28dbf 0x17f417786608cef)) (q (w 0x22562d7865c8e4f 0x1ebc4bcc2b10f39 0x23fe28888fe92f7 0x24fc108497d89d2) (w 0x4a422684f292ff 0xa4a4c1c00b1303 0x261e19c898591ea 0x262643980e50919))) (q (q (w 0x19724c5c12909d9 0x1c524c6c6630512 0xa2430b471592d6 0x197a4b5c6630cba) (w 0x9ec135498f8bfa 0x264e20b83f09323 0x265617785ab0cc5 0x8424cbc57d0ba9)) (q (w 0x11cc3314999913e 0x1ba639f86e89337 0x237a36cc73f0db1 0x106c29f48df8a12) (w 0x267e1d984f2933b 0x1ede3db822b0ebd 0x1eda4d0c20b045a 0x1bbc39147b78e9a))))) (q (q (q (q (w 0x269615a87f49347 0x123c1b184b306b1 0xd8c24949a7892a 0x112c27949a98972) (w 0x26b639c87129357 0xfca49fc93f0425 0x142c1ac49af86de 0x23c6478861e9363)) (q (w 0x26ce00f80230929 0x123c4dac46d06b1 0xfaa4dbc3d50aee 0x65412b49b986c6) (w 0x22f645e849284af 0x17542ec81c90b1d 0x26f623783589377 0x26fe25984b906b1))) (q (q (w 0x12524e0c1fd0641 0x132c1ac49c386e2 0x271e441855a938b 0x26c24e4c46706b1) (w 0x1c5414a49cb8a12 0x9e416947158aba 0x18b40e6858c939b 0x105409949cf8c52)) (q (w 0x26664cc85ca8267 0x1a9a4e8c41b07d5 0x199c36546a791f6 0x1862333c3510006) (w 0x274e32c88fb8512 0x275602d831702a1 0x17d24ebc42706b1 0xf542a049d98a92)))) (q (q (q (w 0xd5c26c89db8a8a 0xe4c2a049dd86a6 0x11bc32e49df8a86 0x278e1c6837693c3) (w 0x14e24f2c8eb0a69 0x1c1439549e78816 0x27ae225848e93d3 0x27b628a83ad09dd)) (q (w 0x17ca453c873114d 0xecc1f549ef88e6 0x27ce250853493e3 0x18a24fac50d0cc1) (w 0x18b24fbc58b097e 0x123a4fcc629039a 0xcf24fdc495071a 0x19b40c749fd91ea))) (q (q (w 0x27fe13985e50cdb 0x28061ea83dd0149 0x280e27983cf09d9 0x281606082e30259) (w 0x150a2b1c5630aa1 0x15a2503c1850846 0xef2504c3950716 0x282e27684e900a2)) (q (w 0xce2506c205032d 0x23cc19c4a0f85fe 0x15040bd84329423 0x284e1ab83550a7e) (w 0xe250ac24b0bad 0x176a50bc0170722 0x240c29c4a198af6 0x131c1ac4a1b88fe))))))) (q (q (q (q (q (q (w 0x15b42ed4a1d899a 0xae419e86230442 0x131626289c4943f 0x188a4e2c42113ad) (w 0x21de2b784b110ee 0x275e1ac84410775 0x2ac05380110071 0xe61b784948023)) (q (w 0x2886028804907dd 0x1c0a511c5b50b41 0x16dc30c470393d2 0x19e437a49e9832e) (w 0x28962d981968cf3 0x171a513c2cd032d 0x15fc2b34a2987fe 0x28b60de81b29457))) (q (q (w 0xd42517c1fb03cd 0xa408946d38da6 0x17140d48a2a9463 0x60c4724a2b832e) (w 0x17140fd85a89467 0x1bd638286f4946b 0x2a51bc1e51155 0x1b2435c4a39876e)) (q (w 0x122c010848e8d73 0xfbc00e83ea9477 0xdc400c83f2947b 0x1b7c2e34a3f9386) (w 0x122a520c3ff0f66 0xdea521ca3b06f2 0x172a522c3eb147a 0x9d43004a4787fe)))) (q (q (q (w 0xf6c1eb853e84eb 0x1c2439f86ca9493 0x65a365c54b06a2 0x1bec39747098582) (w 0x292e1a886010da2 0x11f2526c56f0ab1 0x18ba527c6ff0de2 0x29462c18567037e)) (q (w 0x17d2529c279032d 0x69c2b34a558532 0x1b3c1a84a578b06 0x159c01183768d9f) (w 0x22342b54a598aca 0xb84135488d8aca 0x296e2bd862885c3 0x169252ec6030cb9))) (q (q (w 0x291252fc1d30742 0x142c2744a618752 0x240c2994a63875a 0x1b441a84a6588fe) (w 0x17ec13f86188da3 0xeb44be4a678be6 0x225e0f9889694d3 0x65a535c7370c39)) (q (w 0x13243164a6d8b0e 0x29c609584f294df 0x11da539c56d0ab1 0x144432e447781a6) (w 0x168402983ba94eb 0x24843894a778b46 0x248628d865c8e27 0x22043884a798c12))))) (q (q (q (q (w 0x150c23685448e23 0x29ee284887e9103 0x197253ec56d0bad 0xd7c3d94a7f91ce) (w 0x2a0e05e800a9503 0x1752542c36f0915 0xabc19e4a878af6 0x1ede19987b69513)) (q (w 0x24b24e9c47313a5 0x1474509492d81ca 0x2a2e19787969427 0xa337c66f0005) (w 0x19a400146718ce2 0xe33580028cd3 0x63a335c68d031d 0x1a440c7468d8d1e))) (q (q (w 0xd463668350831f 0x1a1a323c7430c8d 0x1c1434446878e72 0x1a1636486848d13) (w 0x1b52345c6c90d15 0x1cfc34c468f8e7e 0x1a363a0868c8d23 0x1c2a1a8c74106a1)) (q (w 0x1ccc33e46998e66 0x19a639986688cfb 0xa364c7330d9d 0x1c840c740038e42) (w 0x1b3637d86ea831f 0x1b42337c6fb0cdd 0x1af435746cf8df6 0x19c635e86708d5f)))) (q (q (q (w 0x156235ec04f126d 0x6bc13546d1923a 0x2c1ba84528dab 0x7dc0cb46eb818a) (w 0x1c1614e88b08df7 0xce2385c1fd032d 0xf6c2ec472185e2 0x1ce633b85ca8e67)) (q (w 0x11f239fc24b032d 0x1cfa3a0c62111f2 0xe9c522473f848a 0x24de2dd89ba8e87) (w 0x17ea4f7c46713dd 0xefa546c5f508d2 0xfc41f58a8f809a 0x176c10085c29523))) (q (q (w 0x8142e045c38baa 0x24864908a938cc2 0xcea17ec2fd0ce5 0x114a179c2f30cee) (w 0x19c43874a95818a 0x2a5e0bd85428e1f 0xcea54cc5210846 0x219c3114a9b8e72)) (q (w 0x15b454fc33d153b 0x2a862ec85d50442 0x9424ecc25913b1 0x1764331857f03fa) (w 0x2a551c5bb0baa 0x1b1c19c4aa586ea 0x1d0606e8740954f 0xf8a513c2c7144d)))))) (q (q (q (q (q (w 0x1982554c5c70dbe 0x7ec2e24aab88d2 0x2abe51a85a0955b 0x2a558c0dd08f9) (w 0xad43a04ab38036 0x2ad62d78a768e83 0x1cd419c87270c41 0x1bdc37786c7156f)) (q (w 0x1a3438d85789573 0x123c51d89648af3 0x2aee18981968e37 0x197255ec281032d) (w 0x2afe3078a939526 0x2aba560c60f0cb9 0x19dc2e64aaf8766 0xd7c2ac4ac3867a))) (q (q (w 0x2b1e1448662958b 0x1682564c01d0929 0x5a44f24acb879e 0x2b3e481847a959b) (w 0x2b46292852706b1 0x2b4e304844308ed 0x65a4f0c46d13c1 0x25aa56ac24d048e)) (q (w 0x5bc19c4ad793c2 0x122c05f845695b3 0x15f42b24adb8926 0xe3c1c585d495bb) (w 0x17641ca85d695bf 0x1b36366870c95c3 0x188a571c54d0b41 0x110c2f9427584ea)))) (q (q (q (w 0x9d430e4ae58c12 0x2b9e30585f484eb 0xf8c01f800d0ce1 0x2cc21f4ae987ce) (w 0x1bb2575c47b08fe 0x11fc059843f15d2 0xf441de40b388f6 0x2bbe090800a95db)) (q (w 0x141e36486f90a0d 0x1be62d883ad0b41 0xdd4578c0e90929 0xf8c01f83a495e7) (w 0xf4c0514af587ce 0x17341e4889695ef 0x14d21e4c56f0b8e 0x2a9c3834897919e))) (q (q (w 0x27ec151856895f3 0x26aa57dc3690afa 0xee42774afd824a 0xe841f24aff8256) (w 0x15ac1c785669603 0x2c1616f86629607 0x7a2527ca4f0a69 0x2b320f4c1fb00a6)) (q (w 0x226c44a4b0785e2 0xf3c53b489b8b5e 0x124a584c54d15c6 0x2b7c2454b0b86ea) (w 0xe4c1cc88b6961b 0x2c462f28292961f 0x2c362d78b0f1619 0x2a589c5eb0cbd))))) (q (q (q (q (w 0x31a58ac0e901ca 0x2c4c53b4b17819a 0x13bc06184549627 0x2c6e4e285429633) (w 0x2c761dd800908a5 0x2c7e1aa838b15b5 0x2b6e1aa836915b5 0x1ca2590c36b0015)) (q (w 0x15f42a84b23961e 0x2c962d788b714ee 0x46c08e80b501a9 0x2c9e1878196816b) (w 0xd62393c7270671 0x2ab2594c5170a26 0x2ab62d085a907b6 0x1b6657a86d9120d))) (q (q (w 0x1972595c0230361 0x2cac2b24b2d8b76 0x18bc14f8b2b8ace 0x168214fc56714a2) (w 0x16141ac4b2f8b62 0x12fc25a83589663 0x13442648358896b 0x11b41ea88449667)) (q (w 0x2cd64e48a42908b 0x254259bc5b10ba9 0x2c642744b3983fa 0x16dc49c86629633) (w 0x2cf616881969677 0x18ba59fc5b506b1 0x4842764b41859e 0x2d1618d86629687)))) (q (q (q (w 0x2d1e30882bd0c55 0x198a511c3ad1445 0x19825a4c5b7061e 0x2d363088b4b8616) (w 0x2d3e4f685b51609 0x65a5a8c6710db9 0xb043174b5394a2 0x175c0e2862e96ab)) (q (w 0x46a5abc5af0b0e 0x2d6e1688b598062 0x9425aec611032d 0xbcc2e64b5f83ea) (w 0x2d864e288b685e7 0x2cda5b1c3f50bb5 0x27e40cb4b37938a 0x2d9e5288b2a96cb))) (q (q (w 0x29725b4c4510bf5 0x91c2ee4b6b91fe 0x2dbe102866096db 0x13a25b8c2ef154d) (w 0x29725b9c3db07a2 0xc5c55d4b758a2a 0x112c5b984b49577 0x2de61ea835896ef)) (q (w 0x2dee30382610bed 0x2dd625a8b7716e9 0xd3c21e8b510749 0x2cc23d803f001a) (w 0x1d1437787b307ce 0xffc2998a650dfa 0xfe02f80a0801b 0x297432f83110a55)))))))) (q (q (q (q (q (q (q (w 0x16f432f43a58c06 0x17cc54a85f494cb 0xa7e2a6829e952b 0x16325a8c00501e1) (w 0xdbc2b24b778392 0xfac1c68a4496fb 0x2e06232887e96ff 0x124a5c1c3a906b1)) (q (w 0x273a447c371111e 0xd625c2c3550c1e 0x16dc32f4b878c1e 0x11cc234887e9713) (w 0x2ac62508ab09717 0xd6255fcabf06b1 0x2cf2560c8ff1582 0x2ca42774b3d8592))) (q (q (w 0x11ec0078360971b 0x16d44b5400f88fa 0x12c1f7436186b2 0x2e461db85a9171f) (w 0x2cba5c0c46d1701 0x33c0634b2f8752 0x1cde39b85349727 0x2e5618c8315032d)) (q (w 0x19ca5cbc3550a55 0x2a118c231046a 0x11241ac4b998256 0x2e7600d81b09737) (w 0x13b25cfc3cf1369 0xe3c1f54ba18182 0x113c076848e9747 0x2e9e30285f2974b)))) (q (q (q (w 0x4a42794ba98886 0xea442d4bab88a2 0x238c1e885d490b7 0xfaa5d6c4110af6) (w 0x10444b14baf8752 0x105c2c285c292c7 0x105c4dc4bb186b2 0xa7e2bd829e9767)) (q (w 0xd62530c35314c1 0x2ed62d78b0f13c2 0x176a42ec85d0e0d 0x2a3c1f84bb7838a) (w 0xfba547c36f11c6 0x15fc50a4bb9810a 0x2ef62fe85f69777 0x13b24e4c3cf1391))) (q (q (w 0x111c33085f905c6 0x1b3c3974bbf8c12 0x2f0e38185389783 0x11445a14bc58b8e) (w 0x6bc1b985689687 0x2f262328456978f 0xdbc24980bf1509 0x11a42378a849797)) (q (w 0x15941cc888c979b 0x29ae5358538979f 0x2f461ab85bb12d5 0x18ba5e9c5bd032d) (w 0xd625eac58305a2 0xd5c2e04bd787ae 0x2f6e38185cc97b3 0xfc24f3c40b13ce))))) (q (q (q (q (w 0xd8c2454bdd86ce 0xd825f0c44b17bf 0x2c3c548436191ce 0x18b25f1c353071a) (w 0xf6c32f4be58c22 0x161c3128359172a 0x2e1a5f3c46d0732 0x2e5433186610b76)) (q (w 0x18a25f4c5850b0e 0x132c4734beb908a 0x19825f6c5450a86 0x182c32f4bef8c16) (w 0xd641ed85d497e3 0x2fd62de8a2697e7 0x17525fbc40f0989 0x2fe62dd865d0c4a))) (q (q (w 0x156a5f3cbe717d1 0xf4c0334be98a92 0x22362a6888c87a7 0x2a5fdc9050c3d) (w 0x124a5fec01f017e 0x19043e34bff86e2 0xecc22884f29803 0x301615c87ca9807)) (q (w 0x224a603c54d0b51 0x270c1b8849308ca 0x88c113866a9813 0x148428e83589817) (w 0x303e27c8b06981b 0x17ca48dc4251235 0x1534608c46f08ca 0x305604083f29827)))) (q (q (q (w 0x198260bc46508a5 0x177c2b14c1984f6 0x26c623689b08ac7 0x306e27780c309d1) (w 0x136a60ec9df09b1 0x9d226bc4d706aa 0x10742a142759782 0x8b42b78a9e89b7)) (q (w 0x188c441855c953f 0x55c05b815a9107 0x73c1ce80109783 0x80433140118156) (w 0x219443d4c1f83fa 0x2b8c2a68a349843 0x308e1cc8358946b 0x309613086070be9))) (q (q (w 0xd62613c1fd0bb1 0x171a614c8e906ca 0x1b941fc83e3078a 0xf1642687230e2e) (w 0xabc48284c30eed 0x30ae1968796920b 0xfb2616c1670f05 0xfc2617c37100fa)) (q (w 0x13b2618c37100fa 0x196c1764c3391fe 0x204041800a986b 0x30e620b83ea986f) (w 0x9b261dc3d71721 0x6d410f4c3d84fe 0x30fe190819103fa 0x123a620c3250f39)))))) (q (q (q (q (q (w 0x2ff42494c4392ca 0x8ec4984c458916 0x1a9c1094c478322 0x31261e684308d4f) (w 0x312e1ac846d09d9 0x124a47bc8f70679 0x119c5bc4bc99792 0x9aa5bcc4f309de)) (q (w 0x31362fd85f304fe 0xde245ec8bd07e1 0x313e24a848f071a 0x17ea628c44b0bf5) (w 0x314e22585f304fe 0x17ea4a9c1ed12a5 0x314e2258c5304d6 0x23da625ca031895))) (q (q (w 0x70c0d848f7855e 0x1f0a62ac5650ad6 0x11942494905920a 0x171262bc3711386) (w 0x28bc2d04c5987b6 0xe642b44a2f8b52 0x123c4fd8c4a98b7 0x317e1b7856a98bb)) (q (w 0xfcc1f7838b16f1 0x318e1b4835898c3 0x16a2632c36f18a9 0xf6c2954c678766) (w 0x1692634c6610cbe 0x1a443354c6b8b56 0x1a4611688f68cd7 0x2a22636c3d50871)))) (q (q (q (w 0x22f401c4a89845a 0x83a45ec36f135e 0xe3c2494c6f8d3e 0x1ac41484c718732) (w 0xd241694c738d7e 0xd2631689f90502 0x15aa63ac2050b89 0x312a63bc01b003a)) (q (w 0x312e24a848f06d2 0x31aa63cc51909dd 0x119c22a4c7b83a6 0x31fe0ce882098fb) (w 0x30ca4c9c3671325 0x30ca640c359088e 0x2aae1aa85111556 0x320e2a2851d0265))) (q (q (w 0x239a62dc36518b5 0xf3c1df4c8586ca 0x29ce5398628990f 0xdea644c38f06f5) (w 0x16142ea4c8b871a 0x168c2db8196991b 0x27e4458827905ce 0x12d454a4c8f8c5a)) (q (w 0xb6c2d4866109c6 0x180c2f985f505ce 0x22c4611862a9923 0x3146478c911847) (w 0x323e30185f50be6 0xf3c13d82e10b4d 0xb862da865d0cbe 0x65c2db830f0cbd))))) (q (q (q (q (w 0x18b44fc88b104f2 0x169c6088c8e8b4f 0x17d42f980c505c2 0x176c2e242e18c06) (w 0x18ac1698191038a 0x2ccc1ac88910732 0x309419285a30b52 0x3141708c2305ce)) (q (w 0x169e60885f50be6 0x308e2d183d10b51 0x100c11b82f30f61 0x18e440442f38e96) (w 0x18e43fb42f385e6 0x5743d5879b05e6 0x1354052854305e7 0x6b42b58375142e))) (q (q (w 0x2c0f38a3d18ee 0xb9c13581950326 0x120c1bb47f7818a 0x140f18b9118aa) (w 0x1fdc1798112991f 0x28f4010827d1162 0x31dc10b8017014a 0x79c00581ad0ad6)) (q (w 0x314173826b032a 0x163464781e70652 0xf5c1e883df0b62 0x6540c9835307b6) (w 0x31461182e704d6 0x15ac2c642f38ada 0x120c10b821d0bb2 0xec41e68a9503ce)))) (q (q (q (w 0x18ac17985a1075a 0x9ac4588193032a 0x169c1a98c2305ce 0x17d42f980c505c2) (w 0x8b44bf421d9822 0xec6038874a85e7 0x8b43ce45a78f3e 0x25fe20185cc8fef)) (q (w 0x1f0a5e2c3ff1789 0x1840554c7f98fe 0x1e8c27b87b09923 0x325628285349927) (w 0x1f3264bc5b30b45 0x31523e6c7c10c6e 0x32661dd800506ee 0xa4435a89350b8d))) (q (q (w 0x15b412c87ab0f9a 0x66463b83f107ea 0xedc00583730ad6 0x2ea4223832d1932) (w 0xa9c17089cf06b2 0x16ac2d48c23192e 0x65c45881dd0b46 0x18a44fc862d04f2)) (q (w 0x17d42f980c5043a 0x1e941af8a408f9b 0x1e843d587a70f3e 0x2a5455784e30a7e) (w 0x29062d583a10be6 0x1ec4557c6370f45 0xe54520844b1753 0x168c3e683550b02))))))) (q (q (q (q (q (q (w 0x15b41708c230b52 0x65c45881dd192e 0x18a44fc862d04f2 0x17d42f980c5043a) (w 0xffc11687e4843b 0x1e0a3e6c5c70b92 0x32663ce8a4182d2 0x13bc2e283571529)) (q (w 0x14c0278aad0b42 0x139423384569937 0x327e2fa87ac993b 0x15aa39bc7370c41) (w 0xd7c3f34ca18a9a 0x15342b347e78fda 0x3296426855a9947 0x185a653c46708a5))) (q (q (w 0xbc08a499b9336 0x2dbe5b7865c9953 0x168a655c5bd188d 0x266c30a4cad8b6e) (w 0x100420588028c2b 0x13dc27c87949337 0x13e62d9893089ef 0x176a031c0630155)) (q (w 0x102c43b4795938a 0x1d141f24caf82da 0x32ce2d785d69963 0xef2627c44f189d) (w 0x207a65ac4f31406 0x13de27b878b0a0a 0x170265bc6030cbd 0xd542964cb987b6)))) (q (q (q (w 0x13dc27d452d86a6 0x197c65c866089ef 0x123c51d80f089f7 0x32ee2d287a89973) (w 0x8441f281d30746 0x1eb265ec79700e2 0x10a41ac4cbf94ba 0x173c21744238846)) (q (w 0x65a660c3d7072a 0x8ec0cb4cc383f6 0x23fc295423f847e 0x11cc56883d511ce) (w 0xee409284ee998b 0x10d41a98436998f 0x10de1ff8536886b 0x1ec431b89cb0f45))) (q (q (w 0x15bc2e44cc991ce 0x333612681969997 0x5fc667c0330229 0x334e31e87a299a3) (w 0x2f344b14cd58f5a 0x335e5468358979b 0x1e6c3d186f904c2 0x18e431b87a90f5a)) (q (w 0x225266cc6350c66 0x2d2a563c5af158e 0x190c3d6879b0c16 0x1ec456387a90c76) (w 0x33143314b4b99b2 0x15ec2eb4cc58cbe 0x309e2de8c2699b3 0x19ec3a28b011979))))) (q (q (q (q (w 0x5c429b87070dfa 0x9143cb879d0b4e 0x1e941fa82210476 0x1d2c20b879f084e) (w 0x198c27a8ae10856 0x165c65d4cbd8b7a 0x1d1410883e50742 0x14dc38386fd0cf6)) (q (w 0x8ec0fa87970b4e 0x1e0c0b38ae10442 0x13d465e87a30a32 0x1e941fa85bd0cc6) (w 0x1d2c20b879f084e 0x7f457044278856 0x1eb2213c5bd084e 0x19743048cbd8c7e))) (q (q (w 0xc3c3cd88e7138a 0x336e2de8427198a 0x2cec66ec6430f51 0x336c2188c4907aa) (w 0x109c662830f0f36 0x127c5354b3b8b7a 0x24c42fe8bcd0f42 0x1444560865d0f5e)) (q (w 0x1e944b1841107ea 0x228c2eb856d0836 0x6443a581651676 0x1e7418f878303fa) (w 0x331418c830f0f36 0x4b2208c5bd084e 0x13a46198b3b80a2 0x12c43d08769125a)))) (q (q (q (w 0x175c2b68a6b093e 0x197423485fd0f5e 0x19143d18ac10a22 0x10943d2835902d2) (w 0x1e0c3ce8411085a 0xc7c0fe83190f36 0xfd42138cc5061e 0xc2c32f44118b7a)) (q (w 0x19043d444278c22 0x161447f892d8f46 0x109c2d78b4d0bb6 0x173e2e78bea9583) (w 0x1e740b7885d0a69 0x2ccc15382c70ed2 0x1844314862b092e 0x132c314485d89ea))) (q (q (w 0x174442e87a511ce 0xf6c2e78ac10442 0x173e3088b4d084e 0x175a560c1c50bb9) (w 0x27e43178657038a 0x161c5db4bcd8b0e 0x17525f5c845176f 0x21145f5862b0cae)) (q (w 0x14fa5e6c587179a 0x2d8c29c4beb938a 0x5bc19c86c5119a 0x714177879d0ed2) (w 0x198415382cd05a2 0x2d8e24b85870c56 0x16bc66dc63b0f51 0xfd42ea4cdf8f5a)))))) (q (q (q (q (q (w 0x338636288cd0a72 0x338419d82210bad 0xbbc188878302d2 0x161c24b8cdf0cc6) (w 0x31045e68b630c06 0x13142108bf896c7 0x2d8e5e68b630f4a 0x180c5fcc63b0f59)) (q (w 0x2d8c5ab89f90f52 0x32f22e7c5cf032e 0x27e42e7879b0c06 0x337e308862896c7) (w 0xa0433088ff1145 0x197a670c5850c22 0x33843164ce38b5e 0x2d8c0cb861119be))) (q (q (w 0x2cb25b1c5cf0f36 0x337266fc4c511ce 0x1eb2670c625112a 0x25546074ce58be6) (w 0x16ec32f83150f3a 0x11b43d1878306b2 0x338447f8ad1108a 0x18940cb8cdf0f4a)) (q (w 0x173c3cd85870b0a 0x21724aacb63092e 0x13143d285db0442 0x21142ea88450b76) (w 0x21745e6819690bb 0x337242ec95516c6 0x14e25e6c79b116e 0x27143d2817111d6)))) (q (q (q (w 0x125c66289e105de 0x1d2c3ce839307ea 0x88456a824b0ba6 0xa9c3154cdf979a) (w 0x14e438386c70672 0xb343154ce182de 0x19841778ce10f3a 0xd643b487a50c1e)) (q (w 0x175c2dd8b33098a 0xe4c1fa849719be 0x2d8c2e78197179a 0x18aa2e7c85d12aa) (w 0x173c30886610502 0x1eb22e7c95510ba 0x10ac1ac45f98bf2 0x255618e866090bb))) (q (q (w 0x18b45b1c4b5182d 0x8742fa80c50532 0x8725e6c59907a2 0x164252ac54d14aa) (w 0x303c3c14cdf8732 0x29fc56887a30f4a 0xcac3cd8a5d11fe 0x303e30183270f3a)) (q (w 0x303c670c6390f61 0x8b4195879b092e 0xc9c3ce832f0f2e 0x15344e74c0f8f56) (w 0x18e43cd4ce78bea 0x339c3018ce099d3 0x303e195879b181e 0x339e1cc838d10dd))))) (q (q (q (q (w 0x68c1358009145d 0x28dc0cb8ceb834e 0x15342f985fb0c0e 0x17bc64d800a99db) (w 0x323c0054c9b818a 0x33be2288aae991f 0x181c0cb81a7191e 0x308c6768c9b0bea)) (q (w 0x1ec42dc83d70a9a 0xd641d48ae30b6a 0x326c2fa4c8f9826 0x323c2b34c9b8be6) (w 0x2b8c2da8c9b0c4a 0x304c1ac8b2f0752 0xd941b9836f0a9a 0x15343038b52991f))) (q (q (w 0x2b8c2a68c3a9937 0x295c0cb4c3b876e 0x30ec51a82e104ba 0x296c062800b076e) (w 0x15346478c9b0bea 0xea45cd4c3b86e6 0x7ec0ef8ae30016 0x2e6e1b283731876)) (q (w 0xedc1ac84490015 0x15345cd85a91846 0x159a5cdc36506e6 0x16e467681970b06) (w 0xd6461183a915c6 0x2e6c2f986050c0e 0x2e6e1b283730a9a 0x299c6778b910015)))) (q (q (q (w 0x2b8c1eb85b50f62 0x2e462a683570752 0x16a451b86450f35 0x11243d1800b076e) (w 0x11262a68a8d088e 0x65c2bf8ceb0acd 0x16a451a81fb146e 0x1ec261dc54d15c6)) (q (w 0x18245d44c8f8c6e 0x27bc22485f310fe 0xd945cd8b9106b2 0x1e8a224c54d06e6) (w 0x2c0c1bb86451896 0x15340cb81e70346 0x2e463cd80530892 0xeec331835714cd))) (q (q (w 0xe3c1bb8c4b1612 0x6440fb81d91656 0x99c06080bd1722 0x153400380c504c6) (w 0x2e46029859d0892 0x15fc331870b0bb1 0x2e6e19781e68e17 0x9ac38585910322)) (q (w 0x1bac5338a950c16 0x2c241dd8357079a 0xdb41ba8a590b3a 0x11240298b910016) (w 0x249c13546eb8a9a 0x111c2f9860d0c12 0xdb437583ad06b2 0x14c2a68b910016))))))))) (q (q (q (q (q (q (q (q (w 0x1c22946eb85ce 0xdd4438470b86ee 0xd641d6870a90e3 0xdb44768a76924f) (w 0x2a34438892706a6 0x167402986eb0bf6 0x2a375c4490a9a 0x23bc58e48ed8772)) (q (w 0x2e4646a8212963b 0xc941d8874d07d2 0x25c4023826b014a 0x2a1f4c3a10012) (w 0x1e5c1f483bb1742 0x65c0de81a70346 0x16bc2db86570f56 0x17cc2fd8a6704fe))) (q (q (w 0xe445818199163a 0xd541c5836906da 0x168c224879f06b6 0xfa62a686eb1846) (w 0x30405e8c4b06ed 0x325c2c84ba1800e 0xdd45158a590322 0x18343048ba10016)) (q (w 0x11241dc84470be6 0xfa41ac8a8d0b46 0x2e862a686eb1846 0x141bb8ae5191d) (w 0xd645d087a30776 0x15343758c2307d2 0x183461d43e98892 0x2a342218ae50be6)))) (q (q (q (w 0x234a375c54d06ae 0xbd41ff822d02d2 0x1e0c3d284f70f3a 0xa2c0ac8a49064e) (w 0x2cac12e85f50512 0xf6c3cb81930b22 0x1e72145c7ab0f62 0x29419383b105e6)) (q (w 0x159c2b681c9039e 0x65c2fa826b034e 0x299c241828b0c32 0x16c41eb85b50f56) (w 0x1e5c3cd86eb06b2 0x13c0f2804506ee 0x14004897103c6 0x7ec2d584490f3e))) (q (q (w 0xfa42d481d315c6 0x2cfc533428b8a9a 0x15341ba88710dd6 0x299a17ac3e915c6) (w 0x15341ac870b0b6a 0x28ac1308ce889ef 0x16a457181fb0f62 0x1bae2a68a8d06ae)) (q (w 0x171c1fe83f904e9 0x1bcc37789350e6a 0x4643b484a508f6 0x17cc0e6843b08d6) (w 0x16bc30487ab0b22 0x116c60986eb0c92 0x15b400b802109ee 0xbd43d08a5906ee))))) (q (q (q (q (w 0xd6c2a685df0516 0x16ac3d784490f3e 0x28aa145c3e915c6 0x111c2f9860d0c12) (w 0x128c36443fd86ae 0x2bd423d86db0936 0x171c39187450dde 0x10ec052874b0806)) (q (w 0x1eac2c88a670392 0x1be41ef83d70b6a 0x5c1fe83590782 0x29641bb856d18ee) (w 0x1e7c1ad85930f42 0x7ec2d587af0892 0x15341f485a915c6 0xbd21bbc28b09be))) (q (q (w 0xa2c1bb89ab009e 0xa2e2a683e90b52 0x83c2d382210149 0x176c3d54215842a) (w 0x1d2c1d883e70806 0x182c67042f5814a 0x65c595825d0bea 0x1a9437282f5037a)) (q (w 0x1143cb879b042a 0xd6c4b881e303ca 0x74c57181fb0f3e 0xe3c1c583e90b52) (w 0x2c0c0cc84490722 0x13c21bbc54d0516 0x17ec53380c10cae 0x1d021fec4510be6)))) (q (q (q (w 0x4643b4845b894a 0x17ec21d8bfd0172 0x68c3cc8a2f04d2 0x182c0cb81bf034e) (w 0x15342d48ae303f6 0xcac51741a38bfa 0x12943a087990356 0x2ff405c81190ed2)) (q (w 0x68c53388af0876 0x2c1fe8a950bfa 0xe4458187a106ee 0xd541c6836906da) (w 0x1ebc1f48ae30516 0x7ec5a941a38a9a 0xdb458e8ae30b52 0x11242a68353071a))) (q (q (w 0x69e0d186070c0a 0x308c57185831985 0x69c1ac892714b2 0x1814224854d10e2) (w 0x33b20d3c1a30c0e 0x65c2c185670046 0x68c2a68ae303f6 0x8c1d68aae8047)) (q (w 0x181c30283591846 0x33a2011c54d0346 0x17ec011836d1156 0x8e3d8854d034e) (w 0x15342fa825d0439 0x28bc6098926834f 0x9ac14c832f0c5a 0x15342f985f5018a)))))) (q (q (q (q (q (w 0xa2c132821c8517 0x314005836d034e 0x8c2f985f510e2 0x8e0d184490a9a) (w 0x65c2db88b31225 0xb842fa825d14ae 0x17ca0d3c54d0c06 0x168c2d483b9179a)) (q (w 0x68c0d3802303be 0xa6c317428b8a9a 0xd641c685811606 0x77c611828b0c0a) (w 0x8c12e8a57032e 0xa2e2a681a3034e 0xe342c0832d16cd 0x9ac51b8c2306b2))) (q (q (w 0x142a686050c0e 0x68c0d380230012 0x1534145821d0516 0x235410a428b8346) (w 0x1e5c0de81c105ea 0x78c02281971276 0x6643cf81d303f6 0xd641b48b1c842b)) (q (w 0x1422485a91846 0x17ec0d181a70046 0xa6e2a6828b151a 0x25c4224835b0429) (w 0x160c2b3805315c6 0x8c14d81df032e 0xa2c2fa8607034e 0x294210ac54d0346)))) (q (q (q (w 0x8542d883591266 0x65c2c18567037a 0xa6c02981df15c6 0xa2c2fa8a8d0c0e) (w 0x15340d181a70046 0x16c42be83588047 0x16441a98a348347 0x181c10ac60b0346)) (q (w 0x65c12e85f5151a 0x78c0ef8ae318aa 0x15ac0e1800500a6 0x78e011886f0a9a) (w 0x79c06281ad0015 0x181c61285f30bea 0x2c0d681e68517 0x17cc2fa80c504c2))) (q (q (w 0xa6c30682148537 0x7ec2ce81970516 0x21bc2a6856b0386 0x79a10ac1e30046) (w 0x83a17ac1ab0656 0x2c412d86a91816 0x19ec35c82950522 0x1e74158861f0e7a)) (q (w 0x1e5c0f382d7064a 0x664437856d0bbe 0x1ebc2fe827103a6 0xa2c14d82f50f32) (w 0x8c2b581e3032a 0x18e40f0428b8a9a 0x182c3d8828b0416 0x15342b581950536))))) (q (q (q (q (w 0x31520f0c1e30046 0x1c2c0857b181e 0x11a42f784530c32 0x7840cb81d9042a) (w 0x8c2b5886f0386 0x1b54005428b8a9a 0xa2a17ac0c50537 0x18941ac83ad188a)) (q (w 0x17d454686190b02 0x85457181e305ea 0x7840cb864903ba 0x21bc2a6856b0386) (w 0x99c62a428b8046 0xa6e2b5829b000e 0x228a17ac4f50cc5 0x76414d85fb08a2))) (q (q (w 0x65c0ee879b03c6 0x15342b581c303c2 0x17621b6c02310de 0x28cc3d243778822) (w 0x102c3cf87690f3a 0x17344bf82b50562 0x21d443287230c3e 0x1d2c117820f0d42)) (q (w 0x31dc0d780a50f32 0xdb41ca839d0016 0x1ebc1bb87ab0b22 0x17f414587b10c06) (w 0x1e5c14d85f50bf6 0x7d40fc81d903ba 0x78c10a81e1032e 0x70c0cc856d03a6)))) (q (q (q (w 0x8c437854d0ad6 0x12ac3988600835f 0x188c30f82250ce6 0x24d439a85c90452) (w 0xad414886b50d62 0x315400f81190ed2 0x1e642b581990416 0x6b447788a283b3)) (q (w 0x9f43cd81d90f2e 0x96412e826104f2 0x9c430585f30bea 0x16445e78197073a) (w 0x16bc2db87af0f56 0x15b42ef8649034e 0x8c437856b0386 0x6bc2d185ab0b52))) (q (q (w 0xcb413541a78a9a 0x24fa0d5c1950356 0x2943a585a7045e 0x15b414d8971076e) (w 0x8c2b5819910de 0x6bc2d185ab0b52 0x19aa0d6c7970a9a 0xf40eb82ab0566)) (q (w 0x1ae410782130522 0x8bc2e4872d0cf6 0x315463b80a50e96 0x6b416b82650f32) (w 0x17d412c81ab0f2e 0xd541ca839d0c32 0x15b42c987af0b22 0x21bc2b581c30332))))))) (q (q (q (q (q (q (w 0x6543d585ab0046 0x1714103820103d6 0x6bc2d181a71846 0x111c5d441ab8a9a) (w 0x16041ac86050be6 0x308c011886f0356 0x69e0d3854d035e 0x68c0cb89ef1695)) (q (w 0x70c0d3857d192e 0x168c011886f0ad6 0x2a320d3c54d035e 0x325c0d1819704c6) (w 0x8c437856b0386 0x69c2a681af0b46 0xd54302888c8347 0x6b62c083588357))) (q (q (w 0x65c2db81ab14ce 0x70c06282630be6 0x168c011886f0ad6 0x69c2a681af1846) (w 0x182c2e241a78346 0xd642c089e9032a 0x68c0d385f5151a 0x70c0d785a31846)) (q (w 0x1534011886f0ad6 0x68e19781b28047 0xfba0d3c2a30925 0x1fc1f741ab8766) (w 0x33843cd41af883a 0x1f2c252876a83b3 0x127c252877683c3 0x1e04250882883c7)))) (q (q (q (w 0x12c43b941e383c6 0xd5c21941f99016 0x7e4408421586aa 0x12843fc41f983c6) (w 0xe3c52142258ee2 0xe5c01b42298916 0x10c1ef806684c7 0x9960aa815b0cc6)) (q (w 0xa2e1a98a1d0e51 0x8441f28a5f0f51 0x1e7c2d3840103aa 0x1eb20eac7970e96) (w 0xe4401b429b8046 0x1d2c0b887a48547 0xfa62da866286db 0x4ca1fec50f117d))) (q (q (w 0x1512224c5430966 0x34408e449b937e 0x19841eb89bc8947 0x12ae1c98845198a) (w 0x1352278c4b91361 0x327227bc35306ae 0x11c1e945678186 0xdb61b6879c87a7)) (q (w 0x32322b5c60914e9 0x12dc5694591882e 0x1aa61c98b1e8c1b 0x2412364c39317c5) (w 0x64427c46d58666 0x1b6e1a9874289f3 0x222375c511177d 0x3d2043c087000a))))) (q (q (q (q (w 0x1832044c0f3000e 0xd4c59240f38a4a 0x183628a8b4e81eb 0x17d22e0c1fb0b81) (w 0x2b22385ca8d0c32 0x1c09647418032 0xecc6304743800a 0x202420087648ee7)) (q (w 0x1fe61af855c8f03 0x20ca405c3cd0775 0x9d2408c80906be 0x2e7c2a1427590ca) (w 0x119c219853e90e3 0x79a446c35506ae 0x234e2d185a100a6 0x1ff246ac2890c55))) (q (q (w 0x1e9a477c7590806 0xedc4ad490590c6 0x17c42794927800a 0x16f41bb493f8aa6) (w 0x26f62de866286ef 0x27a62de861514c9 0x2424f7c521137d 0x63c35d46838d06)) (q (w 0x7860f087be831f 0x1aee2c683951745 0x1eb23dfc56f0c3d 0x112c2f94a2b84c2) (w 0x28d62258a3a9467 0x65a51bc12709dd 0xee45384a498062 0x296662c85a494af)))) (q (q (q (w 0x26d230ac6150cbd 0x26d62478495071a 0x13ec30a8bd90c2d 0x183c236862c94bf) (w 0x29d61858b2694e3 0x1d2a54ac0eb0ed1 0x106c2ed4aaf845e 0x2b4e1af879e9593)) (q (w 0x1ea2059c35f0165 0x18cc31a87ad0046 0x129406e8856963b 0xaf43844b1f856a) (w 0x13c02989aa8e13 0x2cae169862c964b 0x1ef259fc6a3066d 0x176a5a5c7ff033a))) (q (q (w 0x17625a7c62f0956 0x183c1ac85bb198a 0x2d4c5f3862c96a7 0x173a5a7cb4f0b0a) (w 0x173a5a7cb4f048a 0x18aa5a7cb4f0632 0x2fd45a74b538c06 0x2e86473854096cf)) (q (w 0x2992513ca27169d 0x2d3c2eb86278c4e 0x2d9c5138319048a 0x18fc31d87da944f) (w 0x1c560ce87148fb7 0x2d3e0b381630e8d 0x56c0aa804300cd 0x1f2c0ce883096cf)))))) (q (q (q (q (q (w 0x2efe2258c5c9747 0x2f361c783991085 0x2f661c583931085 0x84c107803d12a5) (w 0x187c2f0855a92a7 0x156c2fe89d88bc3 0x19d44d6861f115a 0x98457349d990ca)) (q (w 0x2f9e0ee8cac97c7 0x17125fac22d0675 0x11bc30943df87be 0x544030852897fb) (w 0x1abc398452982aa 0x26843a687f08d5f 0x26860e282528e9b 0x29c05181c704a5))) (q (q (w 0xabc4c28a889817 0x30ee05e848e981f 0xf9a625c46f09b1 0x1b1c56c4c5986be) (w 0x323e27e86ce95b3 0x75a17cc2f905f9 0x13f436942fd807a 0xbf410944fd8a02)) (q (w 0x140464742fd841e 0xacc1558672991f 0x187c32a85c88557 0x1956228898a8567) (w 0x169264dc3b31479 0x32762d883a98752 0x16c4656c3ad0b49 0x33ae20e85449987)))) (q (q (q (w 0x15142a0851d0845 0x242618b890899db 0x18b2677c40f0db5 0x2872678c607058e) (w 0x15fc6594cf3881e 0x33de06680f699eb 0xd6267ccae111fd 0xf5c50e4cfb87d2)) (q (w 0x33fe20c8bdc99fb 0x150a680c1330a7d 0x1e52681c5410956 0x17f444a4d058b0a) (w 0x11be23786609a0f 0x15042a184c70845 0x2036321880c9a13 0x18a2685c6030cc1))) (q (q (w 0x31b41f74d0d8cae 0x18fc4074c6d908e 0x24cc1ed8358901f 0x12b42994d0f8bb2) (w 0x4cc26285449a23 0x131228ec51d0a42 0x344e2a185450a42 0xb8268ac60f12c5)) (q (w 0x28244cb4d178a9a 0x346e30486609a33 0x343a68ec5af0bb1 0x33f456b4d0f88da) (w 0x33f628685430a82 0x347e2f9845104d5 0x3182690c5b50989 0x348e2d48971009e))))) (q (q (q (q (w 0x34960fa82010b49 0x17642ed85bf1661 0x1096212885c8b7f 0xa0432f45bf8b7e) (w 0x2b84662485d850a 0x38c0054b318bb2 0x2d4c1cc8b769a4f 0xe645684b778d2a)) (q (w 0x34a634a8b531a16 0x2b9a695c07107c9 0x265a12ec54d04ba 0x10ac2ed4d2d8856) (w 0xa9c57c4d2f8afa 0x19a4340807695f3 0x1a062878a9680ef 0x150254bc58906b1))) (q (q (w 0x6046844d31898a 0x18d431b88169a13 0x34d6319881a9a67 0xcf269bc5f70f59) (w 0xc02119c2ad0466 0x16e42d2418f831e 0x16e631b8d348603 0x87269ac35f12d1)) (q (w 0x18ba69cc5ef0be2 0x34f61ac8d3b8b16 0x34fe10281fd19b1 0xd7424e83fb1435) (w 0x16fe12385be86bb 0xda180c1dd0601 0xffc3af4d41873a 0x21023afc99b0eaa)))) (q (q (q (w 0x16e62dc881f0c7a 0x266e15780dd130d 0x18ac236839909a9 0x30143b54d438c5a) (w 0x26943b74c0592c2 0x3743b4496192c2 0xea62da83a8934b 0x20d25b2c60316c9)) (q (w 0x16826a2c63d0c82 0x329437e4d479706 0x352e18789bc9a93 0x8ac3b182b10e9d) (w 0x176a3a7c33b0672 0x33d40cb4d4d8b12 0x14c2ce8aec99eb 0x291e1168a4695db))) (q (q (w 0x353e5238703086d 0x354621b87031451 0x2f6e1ff8bdb086d 0x354e21b88cf1141) (w 0x140e28184ff0da5 0x31626aac6030f59 0x1eb25c8c19d1722 0xc7c4de4d578d2a)) (q (w 0x356631c881e937b 0x18ba33ec67d0cfd 0x192c508467f8af6 0x18ec40d4d5b8ca6) (w 0x4ba40bcd45102e 0x4d2097c005000e 0x18b26a2c005000e 0x18fc4024d5d8c1e)))))))) (q (q (q (q (q (q (q (w 0xd642c2862e9abf 0x358e06881129ac3 0x2b1a6acc6451ab1 0xafc5ac4d6589ea) (w 0x16dc18f8cb6857f 0x359e068811696b3 0x8226b4c0590145 0x35ae02f81dd0b66)) (q (w 0x1d222cbc59707c9 0x1e9a6b6c16902e2 0xfec6884d6f833a 0xb24303862c9a23) (w 0x1d1437780b29ae3 0x1fe60ce87f89ae7 0x34cc40f86411071 0xac424f8622903f))) (q (q (w 0x1ef415888069073 0xb442c1862a9a67 0x35de0b487889aeb 0x1bbc6b9845d08f5) (w 0x15bc00685cd0e46 0x361af849f07fe 0x25062eb82051281 0xdda546ca8d0f59)) (q (w 0x15b45f4437783fa 0xd642da8d4697d3 0x34f65c28d3c9a8f 0x253a315c6070c55) (w 0x31643d34d798392 0x190c41a4d7b8f3e 0x27a241ac7db0fbe 0x190c3cd4d7d8632)))) (q (q (q (w 0x190c41b4d7f8f52 0xc5427d4d818fc2 0x190440e4d83832a 0x165c1084837906e) (w 0x1c1c37e867b0e8a 0x2abe55787aa9b0b 0x1ea432186350fc5 0x1ee432187c69b0f)) (q (w 0x1ea431a87b08f8f 0x30b6616874a9b13 0x1eaa46dcd5911b5 0x2f540cb4d5987fe) (w 0x2426162890897ab 0x210631f86391081 0x21043f186330fbd 0x74c2d589988fc7))) (q (q (w 0x1e9c00687ae9083 0x363cf87ab0f42 0x26663be816f0fe1 0x1f7e31e86450fbd) (w 0x1f7c3ea863f1035 0x1f7e0b787688fab 0x206e3ba86450ed9 0x362e3e086450f71)) (q (w 0x58e3b481630f05 0x20ba5ddc5af1775 0x12c44034d8d86be 0x2fe43d44d8f8ee2) (w 0x15bc106855c97f3 0x1e9c6bd800d06be 0x1d1442687ad0046 0x1bf46bf86430c7e))))) (q (q (q (q (w 0x1e7c3d583ff0a72 0x363d087af0f36 0x1d22106c35b0ad1 0x15765a7876702da) (w 0x5b63a5816d0ed1 0x5e60bc82430699 0x13523b3c3b3145d 0x2d4c34a8c110b16)) (q (w 0x35ee0ca8d7c969f 0x2ab2469c5af11a5 0x2ab627784f30be2 0x20b63ec86431059) (w 0x22ba533cc1114cd 0x2e2c30c48af9716 0x8241a5815a9afb 0x5e2104c31700b6))) (q (q (w 0xf442ec4179862e 0x124a1a5ca8f11c6 0xe41b785f1179e 0xc5c02d8158979f) (w 0x13720acc209009e 0x1004658420986ae 0xdbc2494cb18dfa 0x364e0f285a89b23)) (q (w 0x2e22406c80d0fa5 0x19143fd4b898632 0xe3426e47fb8fa2 0x224a6cac48f092a) (w 0x112c3d64d9786de 0x8424389e29b33 0x366e100825493c7 0x36760ba8abb0699)))) (q (q (q (w 0x279a4b9c56f12e5 0x5d41a64d9f845e 0x81c1ef4da1860a 0x1d36105874c87bf) (w 0x35aa6bdca271af5 0x146c4904d6b848e 0x27a60ca89e89243 0x3412446c4651119)) (q (w 0x15342f94d0586aa 0x35ae1868d6a9b47 0x2f22490c6091241 0x279a5e4c741003a) (w 0x1d4411789e78ade 0x36963ee87d90fc2 0x1da26d3c6330f61 0xd6c4f84da9894a))) (q (q (w 0x2b4e56987a69b57 0x36b63ec835f0fa1 0x1d863b0863f0ea1 0x1dfe3bf863f0ed9) (w 0x36be3bd86430ed9 0x1d5e3a886450ead 0x22062a2888109b1 0x2c6a6d8ca1d0a89)) (q (w 0x150a263c541098e 0x127c3eb4db38a1a 0x127c61047d38fa6 0x36d661687a49843) (w 0x98e2a282630239 0x8662d2821907dd 0x112c53189bf1485 0x36e622584e89b6f)))))) (q (q (q (q (q (w 0x36ee3ec86451029 0x1da43c1815f0e95 0x32f665e879a82bf 0x209e3eb863f104d) (w 0x1ebc3d289e70e95 0x20ec31f87dc93cf 0x20fc31f87e09077 0x127c40787d2907f)) (q (w 0x286a3e9c827107e 0x1f44407c35f07fe 0x203c4114dbd8fae 0x203e6de86431002) (w 0x208a6d4cda90f5d 0x2432411c7d70c86 0xffc62c40ed81da 0x316615c8a9e921b))) (q (q (w 0x1e723efc7df0f39 0x7040d94dbd93ca 0x36fe19587e28383 0x1db63e7816f0ed9) (w 0x17da6e0c32b03b1 0x192c4f24dc388e6 0xecc60d464b8c9a 0x371e03c89269b8b)) (q (w 0x1e726e4c6410fd1 0xae43b44dcb864e 0x1e5c3d38dcd953e 0xcea42fc85f1b96) (w 0x371c6bf4c6f98de 0x3629889e7001a 0x13d428c8b070e91 0x1d443aa83b509de)))) (q (q (q (w 0x10ec27a8a4e8e93 0x203a527c4f309de 0xed4416849f0a62 0x127c4528a4f0772) (w 0x35c42f80eb0f42 0x2f0c2e6480f8656 0x1e41db83ee905b 0x2f0e19588a490bf)) (q (w 0x26ac29a8acf0f41 0x20d421d84f506b6 0x217c27984ef07da 0x1e22567c3b500f2) (w 0x13bc27a8519160e 0x1f4432188010772 0xfd41ff8749159e 0x15bc1168d9f105a))) (q (q (w 0x31846af87d08e93 0x25c427784f517b6 0x112c2a888350772 0x125c24f87a1091e) (w 0x1e5c116856f0e92 0x203c5e1879d0f4e 0x1d261958dc1064e 0x146427783b91afd)) (q (w 0x22943ce81690f06 0xcac6e083270e92 0x3340b981128e93 0x1dfc6018dae901f) (w 0x20d23bfc00b0ee2 0x153a567c5510ece 0x99c22885fb133e 0x4240544c03959e))))) (q (q (q (q (w 0x6cc0e18a2d073e 0xa941be80c70066 0x2efc13384511902 0x18fc400880513da) (w 0x22c3e887550c86 0x1dfc693800b1806 0xae41fa83ff114a 0x2a7c6cf882d054e)) (q (w 0x22e3cb856f045a 0x6ce3ea8ba50015 0x1e840d980ed0015 0x1e9c0458497093e) (w 0x372c3a4832b1b82 0x32f428c8b428117 0x5a40058783114a 0x37043a48dcb0116))) (q (q (w 0x3ac006408b8656 0x3626f822d1b9a 0x3ae6bf81ab0f3d 0x1d5432181ab0eb9) (w 0x70405241ab9b4a 0x17c415241b3945a 0x201427a85a909d2 0x190c31f8b071002)) (q (w 0x6cc1f787d10f12 0xfd41ff800d0356 0x2a7c6cf882d054e 0x10c028822d0ade) (w 0x1244528125009e 0xc9c3cb832b0f3a 0x20d2006c7a70116 0x123c22585510b52)))) (q (q (q (w 0x127c25887a1152a 0x13c452800d092e 0x36195808b00a2 0x125c24f848f0f41) (w 0x17f46d588848357 0x17ec2fb85490a9e 0x9d436041b3959e 0xbc4583833b09fe)) (q (w 0x6cc3e887890c7e 0x15bc09680c10186 0xffc202840715de 0x19242b7882d07ea) (w 0x6ce3cb87a7045a 0x25940d580c30015 0x1e7400688a50366 0xc9c6e0832b0116))) (q (q (w 0x22940928782801b 0x2c09087828357 0x340b481ab114a 0xcac193808b0f3a) (w 0x110c2fb400d8f56 0x6ae0b981508117 0x6ce3e786450fd1 0x13b2006c32f0019)) (q (w 0x255c08941c18a32 0x191440c4275822e 0x343d7437d8fba 0x1d261338b68801b) (w 0xd62029c053171d 0x16240cb475d926e 0x25dc0fb89e88eff 0xf444dd478991a6))))))) (q (q (q (q (q (q (w 0x1f4654883eb06a6 0x24c40e181cd0549 0x28b40e6c5af1966 0x7dc46947dd854a) (w 0x196c67c41f792ee 0x13d44f282211003 0x23b4279480585de 0x125c24f87a101da)) (q (w 0x9fe13f8c1881db 0x20661c683910231 0x1e723f3c7e70fc9 0x1e2441a4805900a) (w 0x36fc2a8800d0656 0xcac6bf4885865e 0x94421585d491db 0x64c0ca856d1262))) (q (q (w 0x11cc30c861d06b2 0x17ec2fb85990bfa 0x2c37f826710ca 0x3b427a83b90a6a) (w 0xc9c2768a0309e6 0x2f0c442800d11da 0x24de4b183ea8c3b 0x204640886391b59)) (q (w 0x1bbc23d835b126e 0x13bc27a85350dfa 0x2c3d083b9093e 0x10ec228844b088e) (w 0x255c197861c92af 0x22145e1800d0656 0x2b540ea461d91da 0x19ec3a2865f0c16)))) (q (q (q (w 0x1c1c37e88050442 0x13d447f853515c2 0xc9c27680ed133e 0xcbc19585af1786) (w 0x3447688850c3a 0x197c42e832081db 0x17ac2f881df0fba 0x16842d2851901ae)) (q (w 0xee424f889b149e 0x1144225800b0f42 0x16bc195832f01da 0x2f0c44288ed0c3a) (w 0x1f52076c00d064e 0xcac41a41d58656 0x198c090832083bf 0x311c273800b158e))) (q (q (w 0x16bc3c4896d0b42 0x36fc19581d503be 0x3b400683270aa2 0x30406185fa83ab) (w 0x187619588a883bf 0x35fc30e8b9901d9 0x3b40ea854f03be 0x16942d781d88c3b)) (q (w 0xcac0058051009e 0x1e2630e800d01da 0x65c60f84e71a49 0x182c3ee81cd038a) (w 0x30c09485f703b2 0x343c480c10176 0x2f0c0ea861d01da 0x5bc3a340ed865e))))) (q (q (q (q (w 0x107c42f41cd82e2 0x18761958cbc83ab 0x1d1e3e7863f0fe5 0x35fc0ec83b918f1) (w 0x38c58b47899932 0x1e24005845104ce 0x32643ef861d0656 0x1acc19380ed1786)) (q (w 0x3b41938bc31932 0x3b6232835881c7 0x35b43c381670ea5 0xecc5bc89f08c3b) (w 0x1e264748abe8f0f 0x1eaa09ec13d13e9 0x4cc51e47dd9b9a 0x20160038bc88fe7))) (q (q (w 0x20d61a985b514fd 0xfc2045c6090115 0xacc19b4885809a 0x213436387230e6a) (w 0x110c4d342b38e32 0x13a244dc40f0266 0x4ac2774957875e 0x2884277496d875e)) (q (w 0x8b435149a7876a 0x2f2c00546a39142 0x262e226898a945b 0x17224abc9571415) (w 0x69c2b44a95845a 0x2b3e1dc84e8834f 0xe540d34aef9416 0x2c1e2208132834f)))) (q (q (q (w 0x26fa58bc0d70525 0x310c2764b69874e 0x2e6611b874a971f 0x1e825d2c32d0f35) (w 0x24840994bc9934a 0x300e20d8bcb881e 0x24bc10d80150361 0x15f42ed8569073e)) (q (w 0x306602981e6802b 0x5dc08286950a59 0x310e0ce88ac8a5b 0xd844df844b14c5) (w 0x310c41743618966 0xdac2464c438f92 0x2a40ff8068891b 0x138c29f41ff8146))) (q (q (w 0x31e66318842988f 0x18b44fc89cd0be9 0x33e66068540939b 0x122a693c3bf07e5) (w 0x19dc19b4d5f8716 0x35b62238a7a866f 0x25ba1efc3df0b49 0xa0c06a4da586e6)) (q (w 0x1eea6d6c1150236 0x64249496192c2 0x5ac3b4401d803a 0x5b60b687a49b7f) (w 0x1ff43f281710ea9 0x1c4658853682e3 0x5ac3ac4cb18802 0x1d920b5c1cd0eee)))))) (q (q (q (q (q (w 0x73640487811a56 0x176c2ec85871449 0x1cce1ea87328ecb 0x1e061ea83db1375) (w 0x20261e78d250e65 0x1c12512c58716a9 0x15842f94705817a 0x5f46894b558c52)) (q (w 0x2d565aa848a9a57 0x15126e3c4290a89 0x229a6e6c4290302 0x32643d24dcf86d6) (w 0x37461ea85d49933 0x123c62680bd0bf5 0x3340728114989b 0x37562d78ae09ba7))) (q (q (w 0x15341ed8ae50a55 0xd4c5cb4b099612 0x35666ac879e972f 0x27326ebc1930641) (w 0x2fb429685f5053a 0x16041ca8c710a9e 0x180c314869511ce 0x29563018a54853b)) (q (w 0x1fac41288ef1585 0x228433b87cc9bb3 0x1f7e3ef87a48f9b 0x2c0c249801f18a9) (w 0x371a6edc54d06d2 0x2c341ac4185830a 0x128a589c5af1626 0x239a6e3c26b1162)))) (q (q (q (w 0x35dc3f24ddd8972 0x2e5c58487809aef 0x3786602833c9bbf 0x1e0a4ccc3ff1331) (w 0x378e3ce876902c2 0x2cd63c089bf1669 0x32c26f2c3251149 0x30ec65c43a38746)) (q (w 0x2e964518ba49877 0x1d4a6e1c4671b85 0xe8e3f287ef0746 0x1b563f586d51bb1) (w 0x2a2246bc8d702a1 0x1dc40b78de7912e 0x1ff43f288030f7a 0x37ae0df85689bd3))) (q (q (w 0xe8a6f6c22d17b5 0x36821d1c53711d6 0x152451748eb8596 0x276615889d89bdf) (w 0x37c6233846d1485 0x2caa6f9c5a70421 0x119c2398b7b13f2 0x17344ec87249657)) (q (w 0x376a6fac56f045a 0x1a1c3604ddb99ce 0x2c425386668d0f 0x15c429a807500e6) (w 0x233410988ad052a 0x1b1443a86b113b2 0x67419e86bf0d82 0x129c34945718562))))) (q (q (q (q (w 0x1a4e60087c08ccf 0x147c1968ddb06b1 0x2ea42a68b0915ca 0x1dfc5b047c1914a) (w 0x2cd4589830b061e 0x1dfe5d4851b0a3e 0x2d2c45089d90d81 0x2c263ff856f0f7a)) (q (w 0x1c942a283f50b99 0x2d2c58489d902ba 0x1ffc6ee856f045a 0x201c69987bd1006) (w 0x15bc4ec4b358fca 0x228436087a7033a 0x1e5c3d587af0562 0x1f04452877f065a))) (q (q (w 0x1c43534b4b925a 0x1fc43a9874d0806 0x1e645a5879c8ea7 0x1e0c0b2874a9697) (w 0x37742a284231803 0x37de0ae8ba90a36 0x108c3dd819d0ea5 0x1fc46ee856f0a8a)) (q (w 0x5746fb87ed0fea 0x146c3cb8b351696 0x24b419687c10efe 0x200a3a9cba9114a) (w 0x1dfe4038d331612 0x14d468882f70ccd 0x199e36086ff0672 0xde400b801d1401)))) (q (q (q (w 0x27fc31043798926 0x35c0588379092e 0x219433a8c43052a 0x1d3411382230cce) (w 0xac40ce85710442 0x20f43c9882f104a 0xde63bf83c109ea 0x2144360819d13b1)) (q (w 0xac46a988a11042 0x228c27a83790f5e 0x37b21bcc77f172e 0x1f0c3e287c90ade) (w 0x377c3bf83790f96 0x37c4196852b0f2e 0x1f044528ba909ea 0xde63a98b97125a))) (q (q (w 0xde21e0cd770ff9 0x1c721bcc7531932 0x15c62a585ad0d32 0x37d21bcc3790f39) (w 0x1e9c6ac87ab033a 0xcb43cb8ddb0f4a 0x1ebc3cc892d1626 0xc44292852715a2)) (q (w 0x2ea41bc8523114a 0x199e2a48d4886f3 0x1dd21bcc3790f39 0xde238ec77b0c82) (w 0x26ea1bcc8a5064a 0xa723a9c5af198a 0x7145bb429d8976 0x1dee2368b2a8eeb)))))))))) (q (q (q (q (q (w 0x1d7c4f283a30fd1 0x2d4a1d1c74d0aba 0x1dfe0cb85871582 0x72c05583a30f49) (w 0x27e45a984971342 0x6243cb86030b06 0x153c16d89108747 0xf743bf8a750746)) (q (w 0x196c185830f07aa 0x1dec634852b05de 0xa7430188a509ea 0xe8e5d28ba906f2) (w 0x37c43bdcb2718d1 0x2ea41bc8603114a 0x119c3bd477f972e 0x27e4164877f16aa))) (q (q (w 0xa741d184c30d2a 0x2ea41bc8603114a 0x166c09782ec853b 0x14b41a48cb701e2) (w 0x31c42278d3917da 0x239c3148229072a 0x1f0430188a50976 0x2ea41bc829d05c2)) (q (w 0x1fac0b586d4825f 0x27945ed87f08693 0x37a43a683490aba 0x5ac48a4349892e) (w 0x1f0c3f58821033a 0x161c2ea43a38e9a 0x15b400883488a5b 0x169c6de83a28693)))) (q (q (q (w 0x2d4c0e580ab0e9a 0x62429687750692 0x27e424b84c31932 0xc3c1ea83dd032e) (w 0x14ac177865b0616 0x4bc5cb8df118d2 0x229427a832d0f2e 0xde414e87c10c06)) (q (w 0x4be45283251752 0x373c080810511ad 0x24444e6826918e2 0x34a427d854f040e) (w 0x12d431485810b0a 0x1eaa082c6030622 0x1d343ce8dd90f9a 0x4fc0a2801106da))) (q (q (w 0xb244d0879705da 0x166c0cb832d04c2 0x16ac08282e10b6e 0x15b469482a713ee) (w 0x18a42c285231982 0x2b443018527096a 0x148c1d283250622 0xde409785270a4a)) (q (w 0x22941958ba9114a 0x30344f78ada8023 0x4be5e48798820b 0x22c209fc6d108f5) (w 0x181c4a841458532 0x161410086290c5e 0x17620e5cd05191a 0x512103c5b31a4a))))) (q (q (w 0x72a14ec0c105d2 0x147c4e288e7098a 0xe9c47141cb8a36 0xde600c88048693) (w 0x4121d1c05902a5 0x12bc36941058a1e 0xa1416943a58952 0x12a61ad83e6850b)) (w 0x257c07907e1 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,220453289410566),(6,9150666050926625734753),(7,846849518089030855946956030024),(8,1094496220117393614),(10,72846304000435343800713398),(14,118761685377159),(17,16309379303),(28,1040449725517127830),(31,53199119357155448965939336),(41,114363102224523),(49,62871706577759590912499848),(59,2877773149089082458118),(67,113261375783055),(68,117659959230615),(69,1139544310817661106),(89,56831271426894235342291427456484769871),(90,534854176828936409132123234440),(113,9150620989088540336225),(117,986402680086839374),(118,119311173255368),(121,9335146994218279608473),(122,626470808782878213465190285513),(130,8929264586899236511901),(151,117659959230487),(152,119859250954395),(153,123709286916303),(158,76473561115163589048770715),(159,31435871780660690543067206),(162,102266997989522),(172,584374196584054767858239045771),(175,85772108693537),(177,85772108308513),(181,1008889889078911009),(182,123155504037921),(184,8265069192107898028065),(188,869295894763380881),(194,1013428676904624273),(199,37478951172067865624117276),(209,1035928530884812934),(211,69823436044573509705842871),(213,56825306493165181198278796),(214,1121524415823773900),(215,1013423729169260689),(217,119859653853248),(224,1139531116342124698),(229,9335174031211086225629),(230,827020116169976890161529176111),(234,1085496716705276043),(236,2064570),(239,133605830647955),(240,9150548930945954291766),(241,1117015863091470423),(244,1067481768171782315),(251,76473450479738993235148974),(252,1117015867252736089),(255,515044717463179285298995609736),(259,1085496716772851885),(260,9150593986187239162008),(262,127558852329543),(266,1080981022584717456),(268,71335294263840300300902575),(270,9187577560622870315190),(274,7896134288640320413774),(276,8597218685024632193230),(280,1842034374364004401),(281,11806208971389213605905),(287,132503232192687),(299,8855301946026721869968),(302,9335147005214604058805),(305,4564077006535383658608659358941318),(306,626464157735231702525732356240),(314,455612715245090992391564951686),(319,139102986346675),(322,9039769388963176186008),(323,121508719665298),(325,1085491218744606873),(333,15772475506),(334,12416606363),(335,75264598474127207284015278),(337,896308694488260742),(341,1842038771873669164),(345,888878731603387024313852297264),(351,65288746528717261354746001),(368,9335174031210683580598),(377,34156139369243293977493518),(378,139104060145757),(380,1842040971433844776),(382,747805852612901954708832616486),(384,1058458625931436205),(411,1661864000654606384),(420,8523382168583667310797),(421,596757829619378413292138127536),(424,216059672625224),(430,3579060206902842753046),(432,626472621950201671078523887816),(438,123158188392481),(443,139104395698349),(444,1089990971020664967),(446,131956026589296),(465,66496823744058005491163275),(466,1837521980254421017),(468,1139539912234213546),(469,954876934080757899),(472,79170139185167),(480,8265069192108703334433),(482,13245271208861257801798),(484,61147003124512628533347499552801423432),(489,111611974123661),(495,9298240006266356580493),(500,1139539913106628796),(510,1013430323420307610),(520,139104395862189),(521,116562259992721),(529,123709286916241),(530,132505379938449),(531,1139547610761617589),(538,1080987069898670224),(539,12987016787981905813536),(548,8302025744398761451680),(557,4464634531228745654297),(567,1139531666568159420),(571,73752592536779443454320793),(582,7969961829224621981831),(589,1013428127618662560),(593,65288783476248604570755208),(596,1504311682318065678),(597,139102785249468),(599,936862535235281035),(602,136903762043084),(610,136904298930380),(611,1085491220019675289),(619,1117015867454570648),(621,1013430876330262673),(632,1013431426891849943),(635,1008925627905581208),(636,9150670557278186635437),(637,9335151511563211866284),(638,1837537373954220104),(641,1837521980522823709),(643,37480131907821365445066780),(654,9187491980133442781341),(660,41875225666782005104206695762565955729),(662,1121528814205796521),(686,702645114417979425),(689,124807925784691),(691,133055739748507),(693,1139544312226996437),(696,37480906756652950337716268),(699,118211527385238),(700,33853797224871843798024232),(712,1121528814205788361),(715,12322906970383876186126),(723,113259361722383),(732,16913416410),(735,1121528812594897041),(736,1080994218401956011),(737,9298244509318241714380),(743,139104932995244),(752,931039112868091513011654033446),(764,1099002567986659442),(774,1139539913039519931),(778,9335169527061367193780),(782,864776900026572833),(787,76473745654669618575777965),(789,1121529913448792245),(803,14610379815411035881530),(805,37783248837967956473675808),(810,1094495670428459155),(819,1589895470011703334),(820,218254266155014),(821,164380478373928),(822,34456525915544702910005266),(823,222652312666118),(824,224851335921670),(825,224853617901608),(826,3449143),(827,3023169),(828,2810167),(829,3547439),(830,2203913),(831,1121528813870317752),(832,1013430326641533073),(833,111526358554691710335696904),(834,3547409),(835,2629913),(836,3514649),(837,3547417),(838,216057524879400),(839,3187015),(840,279794095952418218034696757270),(841,128657491673142),(842,1139547611231617208),(844,3252579),(847,2629935),(849,34154552733070276633559054),(851,34155991687194967395319822),(852,1089990971021205705),(855,3055923),(856,3383607),(857,120407060603014),(860,3547447),(861,8855486620551492485288),(862,1090000867430719627),(867,3547457),(868,9335137988668561154249),(869,4206335084797742383176),(870,2908499),(871,222656742391880),(876,6774587278111916776881606179225670),(877,8486488679886492393677),(879,3023183),(881,3481935),(882,3514703),(884,3187027),(885,9335147000265996673211),(887,3383639),(888,3449175),(890,3514711),(892,1085496717980950733),(893,103915929821352),(897,3023201),(898,102266997989527),(900,136901614297260),(901,9298276039463032750258),(903,195164521971718),(904,2941281),(905,2941263),(906,31435871654542306642878486),(909,972895731106144394),(910,128657491427352),(912,11806208973589243494429),(915,96723400612527874823880736),(916,1085491219751575712),(921,132505983885488),(923,36574286124867380446691360),(924,1445717610041311280),(927,132504104632497),(928,118211594018951),(929,102265051635847),(930,3383631),(931,133053793386560),(932,1094498968963309715),(934,1080969473349263407),(935,792356585258722879859044245536),(937,76473708761182573486997692),(939,119859250855952),(942,76473708761179823500034248),(943,1080977169931051089),(944,133053390389264),(946,9187564045424129376432),(947,71032730817082911062605962),(950,7084387477404552478753),(953,1058466322848104590),(954,76473745663680668939722921),(960,9150670554528803823816),(963,8670956116774760267930),(964,5132066196407619980652129329676442),(970,1085495068646342832),(985,12322934001327489499206),(987,1080959577744744497),(991,13872496542763753201720),(995,128655344189494),(998,34231515393912578560979619022712987680),(1000,614091105900292572028834799814),(1001,9150675054829426393177),(1002,16242131130),(1005,15704998003),(1006,594257162502703872842423197728),(1007,123158188458017),(1009,16913416378),(1011,8486466157489234174016),(1017,1013426478284095623),(1019,105560699969583),(1020,108202698242195238399959087),(1021,119860593377358),(1024,9335137990317962666160),(1028,1085496717645291693),(1029,981899631557959818),(1030,128657223270486),(1031,55616380669045303061651592),(1032,9298194954326089850951),(1035,16242262234),(1036,7416487435122425118868),(1037,119859250921496),(1039,16913350874),(1041,128657894359136),(1043,133055940870240),(1046,34155991763778153507848224),(1050,1139544861915750605),(1051,136355147104376),(1052,113643491624268673533354039),(1053,133057014612080),(1055,136355683713144),(1056,71635164107590728847581198),(1057,1094495120471548102),(1058,14832836817),(1059,113813011112078),(1060,968358042658816138),(1061,911181903773496907051444265040),(1062,3383655),(1063,2941249),(1064,9150621011627119288416),(1065,9150621011629736509529),(1066,69518842983037269615321177),(1067,36573843362457421347078166),(1068,783720353071489158),(1069,1058459725644046478),(1070,139104060121269),(1071,1058460275534078091),(1072,136349643186265),(1073,136347026006119),(1074,3449209),(1075,3088705),(1076,1445722008624889912),(1077,36574286156377732283760672),(1078,9150593986187708997784),(1079,1094503917638443206),(1080,8302012228651271651488),(1081,119311441690777),(1082,3383599),(1083,299615645461932312132019552281),(1084,36574286124865180886564896),(1085,13872496542763753201752),(1086,83022926962826),(1087,1058466873409683663),(1088,74961702814824861019668632),(1089,36573843430029008950460454),(1090,936862535571259531),(1091,131951059804241),(1092,3481959),(1093,1117024664621293736),(1094,8855450582408893153424),(1095,972895730972352647),(1096,119311240405195),(1097,977397681265098894),(1098,1139544862318485724),(1099,1445708812874612768),(1100,11142297321521979711530),(1101,8966131047950527881366),(1102,74055672631994579234283722),(1103,3023151),(1104,11806425149669892284448),(1106,1786042),(1107,968386083359498375),(1108,15705260218),(1109,1094477525801844870),(1110,11437526296992653131814),(1111,76171477324293313964662969),(1113,139104596893867),(1114,8154325639884241059904),(1115,1139543212648366288),(1116,1139543212648120490),(1117,76472675527300427052957836),(1118,1040449725315334286),(1119,1013430877135569050),(1120,1121523864993988761),(1121,1139547611231568050),(1122,1139543212648317130),(1123,106115288629401),(1124,1581102),(1125,55314591967526261657600136),(1126,3514721),(1127,2892097),(1128,1445708812874547232),(1129,76473450479738993033724076),(1130,1121523863249158325),(1132,102814874558598),(1133,16913219770),(1134,1585390220311396384),(1135,1013431426891784399),(1136,1139534415280070816),(1137,1040449725382910154),(1138,1139534414675706009),(1139,139103322218696),(1140,1139531116141191322),(1141,7121285482350571135129),(1142,1917111),(1143,8265069165717538734161),(1144,36574286156372784414244886),(1145,1445722008624758840),(1146,2629943),(1147,19647073926779507122053142),(1148,3088727),(1149,1135043461982617789),(1150,1950085030084919310),(1151,139103053766856),(1152,136345952133207),(1153,2892119),(1154,136354877808745),(1155,213310893555784),(1156,869298644347756697),(1157,1589797059895279630),(1158,100949475365906288218857486),(1159,986402131471908998),(1160,1139547611231699122),(1161,1094504467595583658),(1162,19647258394225192422604814),(1163,2892111),(1164,1139547611231748312),(1165,1139543210634641553),(1166,2941271),(1167,7674777888649368436870),(1168,76473524289237686672859340),(1169,990912328639307915),(1170,1044962120432017583),(1171,8671005660219421343883),(1172,13208413754460270542886),(1173,66196252509633430609363084),(1174,1917146),(1175,132505111175335),(1176,9150670557827942449320),(1177,132505715417264),(1178,3481969),(1179,1085484072322023622),(1180,129206173802669),(1181,1135039063399211180),(1182,11806208971939372072977),(1183,8634098664021563957402),(1184,9298244509318241558704),(1185,8080646800016091431062),(1186,7084382987553988771984),(1187,932325396946477190),(1188,113809252556943),(1189,968387732895285383),(1190,65289669010057027776749704),(1191,98967926169768),(1193,6125438744705404038538038238920710),(1194,1139544860908757149),(1195,8634067138824709456011),(1196,19647258394225192691040270),(1197,8486466158039661658246),(1198,936862532081139847),(1199,9298167940976341516444),(1200,9150449851754151936057),(1201,132505379938511),(1202,85222285721734),(1203,13872496542762075086873),(1204,13208332681418425950255),(1205,9335169527061367455956),(1206,990912328303599755),(1207,1058466322848465038),(1208,129207784038539),(1209,111225640025575111036100625),(1210,13872496541113814548536),(1211,1139543212648317098),(1212,105561236906039),(1213,136352327213111),(1214,1139531116342493384),(1215,13577312602188029493265),(1216,986406529451647123),(1217,8080642289267893158022),(1218,1445686270402904086),(1219,19647258430258388293386262),(1220,7933045819780329840787),(1221,990912328974688403),(1222,139104060407989),(1223,139104060145781),(1224,851282596369686674),(1225,1085481323139809415),(1226,139102985756733),(1227,1085497268072218825),(1228,72542633411202530060918817),(1229,26296534923593984359268377),(1230,1085491220020134095),(1231,1058466323049865370),(1232,8855301948225745174700),(1233,3023191),(1234,83568722632727),(1235,990912328505090187),(1236,1013428127551529110),(1237,1094495120404332698),(1238,3449191),(1239,1040449725315760270),(1240,1013431426891849928),(1241,118211594215559),(1242,995413729243398294),(1243,995413729243439254),(1244,968388282987135177),(1245,9150670557827942711496),(1246,1139543211641249949),(1247,123709622509772),(1248,7084401006900703273116),(1249,968389382498336903),(1250,132506252378321),(1251,1697914241036337190),(1252,121510196502728),(1253,123709890977992),(1255,9187577558973267247304),(1256,1085491219147604166),(1257,136355885326525),(1258,58337054090517623562469515),(1259,64987548258139110620332170),(1260,1042418959786412277015595376678),(1261,123709555318944),(1262,9150598488137598763160),(1263,123709823721632),(1264,139104060383445),(1265,119310837670039),(1266,29319845722916825407553568),(1267,614085964644618292200747696160),(1268,9335169527061702738093),(1269,1094495120471548054),(1270,1139539913039519898),(1271,1013431426757615773),(1272,1058466322915647686),(1273,12986944727638752886809),(1274,1139544861244612796),(1276,136905573990569),(1277,118211594494102),(1278,1400655221998616608),(1279,4316799350066922192914),(1281,120410617782426),(1282,851278746333962378),(1283,1013430876196315281),(1284,127007620407462),(1285,8634067138824709456076),(1286,130304812941480),(1287,11806479192865420607517),(1288,36574286084320138514333728),(1289,8855450584058294812829),(1290,1085497268139204777),(1291,109412682498185),(1292,1121528813870252208),(1293,29319698144468883111936022),(1294,123709622419609),(1295,7626978365443625745080110658355225),(1296,114363102093451),(1297,1139539913509396685),(1298,1121528812863414441),(1299,139104932995265),(1300,13577312604388730871887),(1301,102816485367922),(1302,8523368657784717525126),(1303,8670987639222433071242),(1304,55616491349509745386070151),(1305,1099011914909573335),(1306,1094495120471548039),(1307,990912328102273181),(1308,1058459725509836934),(1309,118761685926023),(1310,114363102478471),(1311,968389382498762887),(1312,85768417058849),(1313,8486475169637500305608),(1314,8486466158589753508040),(1315,111225344855148633803726895),(1316,810742501195522185),(1317,37481017459623294560436276),(1318,13208413754460270772294),(1319,542278793642921171429886263318),(1320,1121523315976634537),(1321,101716839465128),(1322,9335174031210683621561),(1323,1058466323049701515),(1324,76171182131344440615600298),(1325,1121530463808970968),(1326,1139547611231781084),(1327,626472622208523650349258932396),(1328,8671005660219488985293),(1329,1058469622188753101),(1330,1139544862318100653),(1331,9298276039463033053394),(1332,9335110967620082966728),(1333,36574286156395326617550880),(1334,1121528814004240556),(1335,1121530461929537689),(1336,1139547609755197624),(1337,108208048433055081740124230),(1338,139100906021032),(1339,8707921672962785788108),(1340,1139544312227045589),(1341,8670983144970466771151),(1342,132506990280809),(1343,1139544861982859464),(1344,100949475365906288218857546),(1345,98416425255046),(1346,1040450275608510671),(1347,1121528814205984976),(1348,96718234826095207838384153),(1349,1499182),(1350,124259109585010),(1351,70730683825120790760251596),(1352,8634058125577939419334),(1353,9335151511563212128460),(1354,13577312604388730609711),(1355,1085495617529675945),(1356,123708816728209),(1357,34156139261156903793066016),(1358,1445722007819452472),(1359,299615645461891771489036132384),(1360,596758433233301074223644999712),(1361,5132046386646391757549858316468368),(1362,1040449724778430602),(1363,1950094376806318112),(1364,34156139369251542462447686),(1365,1139531116543705242),(1366,623995230898868868974619549850),(1367,131951059410991),(1368,12618009843415447429145),(1369,91819019985034),(1370,76473450479738995181469900),(1371,8357145114802306061043868258205728),(1372,849303339624973870246088081440),(1373,106115557032093),(1374,103916265373864),(1375,76473745650166570851860680),(1377,34155991687204313848217632),(1378,13208337187768711700559),(1379,1139543212648267957),(1380,1085495068646301872),(1381,1062978719844114637),(1382,29319845722916825407553565),(1383,1058466873409683595),(1384,139103053611165),(1385,126457662332999),(1386,132503232192657),(1387,9335169527061367455961),(1388,15975317252734481530905),(1389,8929264583050610270409),(1390,1085494518957547718),(1391,132506990485703),(1392,132506990485680),(1393,1094504467595583690),(1394,1139544311555875029),(1395,1139544311555596466),(1396,123624987840968476690931730),(1397,846853145309220565352855535686),(1398,130305953980587),(1399,8117553796213143863435),(1400,968389381894381703),(1401,1040449725516685447),(1402,827043686533867342118183862342),(1403,62871706699349633019265160),(1404,1589872377649922080),(1405,8892371093253520957623),(1406,8966104026352293486731),(1407,1058466873409495179),(1408,1504313881341321230),(1409,127008761258150),(1410,1139540462862295195),(1411,8302021239699354034383),(1413,1040450275608019079),(1414,9335137998014275797193),(1415,1139543212648243401),(1416,11437508310082001494038),(1418,118207768879242),(1419,1396198901371297842),(1420,8929215044004330766538),(1421,1085491220020101280),(1422,1892477),(1423,4464580488031405129753),(1424,968384434159108234),(1425,9335137998014946812064),(1426,1094495120404078731),(1428,121510733349021),(1430,1139544862318362829),(1431,1085496717980852429),(1432,1139543212715114672),(1433,136903761952921),(1435,8892389116998885998797),(1436,103916265439409),(1437,914332989407846546),(1438,136901614207129),(1439,19647258430254539801411598),(1440,1121523865061171353),(1441,1094495670428213395),(1442,1139540462862344349),(1443,1139547610493149365),(1444,1139539913106481325),(1446,1139547609687875765),(1447,5132066197314019215469570044534936),(1448,819738705199775883),(1449,1139547611231748280),(1451,9335174030111171870889),(1452,9335174031210683146397),(1453,75263602025646816876478609),(1454,1139547611365474472),(1455,7084346957107501006992),(1456,9335137998015416770772),(1457,9187460452737296728210),(1458,9335174031209408135340),(1459,544755279439118145865691332752),(1460,8302021240799134081227),(1461,9335174031210750632136),(1462,8892393620597372199057),(1463,139104597278893),(1464,1950162546862784544),(1465,130306826453197),(1466,9335174031209609765079),(1467,76473745663680668939780273),(1468,986403230916870298),(1469,1121529911972421813),(1470,1044962122311327951),(1471,8486479672687237652682),(1472,1058466323519676623),(1473,1058462474557808840),(1474,9335174029561080512725),(1475,1139547611365736648),(1476,1139544861915488429),(1477,1103511116020621519),(1478,986399382491603098),(1479,66499000725604620498452614),(1480,255041945181199821217651351566),(1481,64383048328715367900954771),(1482,139101174472872),(1483,1008927827197239452),(1484,79172421034033),(1485,837770147548979338),(1486,819750800968704143),(1487,121510599155912),(1488,1139534415280013472),(1489,9150620988537844391975),(1491,1121529913046376658),(1492,2064602),(1493,1094495119531794579),(1494,9187564043225576104141),(1495,1058460275534569670),(1496,76171514199766512648708300),(1497,1085485721589465289),(1498,1139543212648243404),(1499,1121528812326559913),(1500,62871780481830024744353926),(1501,9335137998015349399721),(1502,133604757094517),(1503,1094495120403939478),(1504,8117414157133615882380),(1505,1786039),(1506,34156139369260888915304480),(1507,1044962121035997319),(1509,76473524289237686672826575),(1510,1094502817254269129),(1511,614091710584567810178229362838),(1512,9335169527061703000269),(1513,1139543212782157992),(1514,9187518998980616093849),(1515,130306356682952),(1516,1094495120404390089),(1518,936862535436583047),(1519,972895731106570441),(1520,8966104026902922125513),(1521,1139544311555645621),(1522,1139547609419415733),(1523,1139539913509134509),(1524,1612416774937829414),(1525,1085491220020134100),(1527,1139544311153000629),(1528,1139544312226742453),(1529,8892375600151817486536),(1530,11806425149670160719904),(1531,1121520016837714127),(1532,1982698),(1533,7626800096939443895885715120914528),(1534,1135043461982863577),(1535,972895730904776839),(1536,85771571175457),(1537,9335147004664445804751),(1538,1116992773347090489),(1539,1094503917571096746),(1540,968387729405624455),(1541,4868293345967603203088656224075916),(1542,123709890822301),(1543,279794095952431733781381193750),(1544,133605831155925),(1545,1094503917571219669),(1546,932356186829086859),(1547,981904030141407378),(1548,7674777882052298899627),(1549,120960977551507),(1550,614086269680446730454357508248),(1551,139102986313901),(1552,127243907148985244444270679),(1553,129207784546474),(1554,1121529913046163637),(1555,1139543210836074669),(1556,76473081472792229632860314),(1557,1531950),(1558,85771571437601),(1559,7933036814230610911367),(1560,968388282986668167),(1561,1139531116342476954),(1562,76473302842714567560478874),(1563,113811198722191),(1564,1085481323207401670),(1565,7969961829223347151000),(1566,1103514961828012178),(1567,313091682872998208164800610350533086134406),(1568,1531968),(1570,972895730300936330),(1571,8302021240249109840075),(1572,8265082710607321956496),(1573,9150688561780017922200),(1574,73450582442805770187129014),(1575,73450730012249808406995078),(1576,1094498968963571890),(1577,73450582456316567458594962),(1578,8523413684433464967302),(1579,968391031765778567),(1580,299615645461891771488432029721),(1581,1040450824827379878),(1582,986406529988247702),(1583,1040455773166624934),(1584,986402131404865678),(1585,1040449725651321031),(1586,69823804979453883109982342),(1587,1058470171944542378),(1588,76473561110659443088392348),(1589,129206173646957),(1590,72543814313632103021019278),(1591,19647258394225192691089440),(1592,128107534688406),(1593,1445686270402904102),(1594,1135039063399170237),(1595,127008760782983),(1596,73450766923757856256327884),(1597,129206173147179),(1598,1089992620221554834),(1599,8486511180284925698087),(1600,9335146996416699236506),(1601,8302030247448095752349),(1602,9335092956520846581959),(1603,1053963823470960778),(1604,1049465171377447046),(1605,1035947225669755014),(1607,1824026575072108616),(1608,62871706577752443885592712),(1609,138553095626845),(1610,12987070831177165439005),(1611,1085496717980573866),(1612,123158188490785),(1613,1058466322915647623),(1614,1085496716705767594),(1615,134155586650226),(1616,1094503917571063974),(1617,1094503917638443174),(1618,1860043827621675046),(1619,995415378779332754),(1620,65289410570967669760229511),(1621,9335169526511208620205),(1622,1062978719374221482),(1623,36574175471427282584936465),(1624,29319845682389375690997777),(1625,1139543212648366256),(1626,8634062630277010899082),(1627,1139547611231781052),(1628,7969961829223346929810),(1629,129755929460842),(1630,1982650),(1631,1139547610761887858),(1633,1085496717511073962),(1634,1139540462124204220),(1635,1058466873409249419),(1636,15101305032),(1637,13577348635934797389872),(1638,1085466478122467473),(1639,65289410570967669760229521),(1640,65289410719586457463455889),(1641,1785971),(1642,1982682),(1643,1094498967956816050),(1644,1121528814205984944),(1645,1917043),(1646,1916987),(1647,1117024664621359272),(1648,2064443),(1649,1139544862318485692),(1650,134155586912370),(1651,1094503917571219657),(1652,1523837),(1653,1013428677307007121),(1654,1013428674152865937),(1655,8486515704233438339277),(1656,1121529912375124149),(1657,1013429227197423769),(1658,76473450479741741410156716),(1659,64684246671374755394920582),(1660,1013428676837245085),(1661,9335110968169972957372),(1662,76473708765680674817704089),(1663,932355633516232839),(1664,1013430876934668495),(1665,1139534415548350624),(1667,1139543212648267893),(1668,123709823328401),(1669,1139547611231649980),(1670,9335174027911947329752),(1671,1085489020795486384),(1673,1121520016233332893),(1674,9335174032310597722319),(1675,9335174031210683621558),(1676,1085497268072161446),(1677,1139544311153205436),(1678,1139543212648169648),(1679,604188189753721874775044161715),(1680,9335174027912148689113),(1681,8670987648569691422859),(1682,129206173704365),(1683,70730204160229230425260170),(1684,9335174031207529119901),(1685,1121520016233603229),(1686,1085497268072161425),(1687,1085494517279621265),(1688,1121520017038999712),(1689,9150512902143969075257),(1690,108202661326189092844003375),(1691,134154512908402),(1692,9187573052623585460403),(1693,1121515067961442473),(1694,626472924366146531820909822121),(1695,1121528813870096557),(1696,1049431081818857606),(1697,75264635291046463315312792),(1698,119859250946183),(1699,9335110971468507898056),(1701,1139543211641364653),(1702,1085481872895901865),(1703,279807093454708262015361998880),(1704,34156139369260889183739936),(1705,279803768724178326555694850080),(1706,139104933027954),(1707,1139547609419415666),(1708,131955220553809),(1709,37783396393906147640672288),(1710,1139547609419653304),(1711,972895731106586825),(1712,9187564034979037544632),(1713,55617266144289887205113992),(1714,1139543212647948381),(1715,65288783476248604570755222),(1716,62870046285209169762017416),(1717,8892389092256384262289),(1718,8966176089445030863055),(1719,126447528566823),(1720,1121529912375025817),(1721,8376917447770257617167462351634511),(1722,1121530463137374361),(1723,7600923335265207566369),(1724,128105185681579),(1725,1139543762806513837),(1726,76171477324293313964662964),(1727,1917114),(1728,136355146842232),(1729,9335151511563211907253),(1730,106691651544554202632413198),(1731,16913350842),(1732,2064618),(1733,119859251167286),(1734,8855473044873370263623),(1735,9150512885652569923662),(1736,1040450275608486038),(1737,1058470170803527819),(1738,74961665925842512922214550),(1739,8523373161384681005198),(1740,120410953375858),(1741,8855504605810728960144),(1742,7121271971551621914777),(1743,34155991763778151293124625),(1744,7121285486749087408281),(1745,1099011915513651410),(1746,8671010166567827783815),(1747,2064499),(1748,136349643120727),(1749,1058466322915647559),(1750,534854175943384603354314457224),(1751,128655343943704),(1752,1013424279059169433),(1753,1139534415481405600),(1754,123155772473377),(1755,601709891971112877298493800648),(1756,1094495670428688586),(1757,126458468450406),(1759,83567246057489),(1760,2064567),(1761,133605495578802),(1762,1058466873409659027),(1763,4381461043096104420541146531512456),(1764,119859653206080),(1765,1499200),(1766,1013428676904296593),(1767,968386083560824967),(1768,1085497268139434189),(1769,65289927079803932852248712),(1770,1139543212648112304),(1771,7084401006900166336668),(1776,96723215973969593341706272),(1777,105563586494497),(1778,1786049),(1779,2292152473388800892537029227970585),(1781,1044962120432033961),(1783,8670879544034477555811),(1785,11142761241211866308650)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568379,get4 s2568379 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568379 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x242368c0ef17fd 0x31c42c640918816 0x228434380fa8da7 0x1b563078a5a8d0f) (w 0x28623bdc9170a6d 0x20e2100ca870402 0x2114055477f8ada 0x26c0ad4793822a)) (q (w 0x1f062918d028137 0x4360a9810d0155 0x292a3f4c6bf156d 0x192c2308277080a) (w 0x188429c85350aea 0x1b1443288cd0c46 0xae445086870d82 0x245c1f34277845a))) (q (q (w 0x1804357825a880b 0x192e17f8bf48aeb 0x27c2343c4b10a69 0x11f2357c393071a) (w 0x32d2402c43b0dde 0x1d72451c129017e 0xd5c2108b370afe 0x2a5c5b048b186a6)) (q (w 0x18b4140866091af 0x80c05549178c22 0x173c3d7495183fa 0x27de5a68196939b) (w 0x1bea1ddc3cf0775 0x1bee316828113f2 0x2982500cc851521 0x16444b18359150e)))) (q (q (q (w 0x16442c28d0c9433 0x4bc240459191fe 0x2b7c04b83f0952f 0x30144b04ab78bb2) (w 0x2b0606a811492c3 0x2e82114c2290c51 0x271454347298e52 0x239c29d80f49613)) (q (w 0x7c67b40f58a1a 0x23040e8811d0236 0x289412682d10062 0x2dbc2e74a258b0e) (w 0x29445ab85529627 0x2c222a9c5871232 0x91c0c34a518daa 0x233417a85369613))) (q (q (w 0x8ec3da893d0d8a 0xfd43aa87fd02e2 0x16fc69f8a5119b2 0x1f940cb85bd0402) (w 0x296c30885530daa 0x65a0b8c67f054e 0x18440b889630402 0x5c652d86d50aa6)) (q (w 0x18a42de8bb716b9 0x2f4a17ac5d50c5e 0xbd22a9c2f50b0e 0x23a440b45bf94da) (w 0x18b430783591442 0x32dc2a889770c4e 0x16fc61385d903ea 0x2c17a85850aa6))))) (q (q (q (q (w 0xd641e78bb88c4f 0x161432f86630c1e 0xbd412386270012 0x17642df8c270476) (w 0x164464342f58aa6 0x25dc0028a3d183e 0x7d46138cb70aa2 0x154c2df82f50bb2)) (q (w 0xbd40ca85ce85eb 0x154e47f866085eb 0x23720b8c17105e9 0x1e7419c86c5119a) (w 0x106c1fa82ef06da 0x258a17ac171083e 0x5c417a82a71aba 0x1f5c390878c85eb))) (q (q (w 0x16f466245918fd6 0x5c417a85cf082e 0x13d468a8b1285eb 0x33120b8c17105ea) (w 0x5ac3f542f58b5e 0x14693455d8aba 0x16841e68a768b7f 0x19fe0b8879e8c4f)) (q (w 0x1b5647f8b6f13ed 0x2b0a390c5830b02 0x34cc3f24755845a 0x205e11b85ca8f6b) (w 0x131e1458c0d098d 0x232e01680e71195 0x354a46ec57f0bb5 0x11d406a49f7854e)))) (q (q (q (w 0xd541c98ac094a3 0x235614088d494b7 0x94e0c9819504a5 0x18ba163c2c70c55) (w 0x1a52142c629050a 0x314136462b9666 0x29de205853694db 0x239c560c4cd1b99)) (q (w 0x14e2593cd091627 0x184427d4b2b87fe 0x15f43ca44fb832a 0x15e23cac8e70a36) (w 0x2ccc31845798376 0x2cd623684d48c63 0x21aa263c177098d 0x17642ea82210ada))) (q (q (w 0xe5c0c58a5a90d7 0x17bc17484ec94b7 0x13940618452966f 0x15246524b4b88ce) (w 0xe2c66b4b558d7e 0x1502437c86f0a9a 0xf3c1f54b579396 0x28242288ab296bb)) (q (w 0x104a5b0cb7909e6 0x30404285f708e6 0xfcc5b084e50016 0xba42fb4ba187d6) (w 0x2ca41ac874308e6 0x13945d0801b1412 0xfac1ea83f316c2 0x1d3448a879c96c3)))))) (q (q (q (q (q (w 0xbb4177832506da 0x105c50481991afe 0x301c5bc893f0f2e 0x1e40248c5511be) (w 0xfac5b080050096 0x1f1249fc3f300d6 0x287a4bac7cb12ea 0x180250fc6bf0e6a)) (q (w 0x117c2f18aeb0c6e 0x178e39886ed08f6 0x1b72376ca790265 0xd3c21e8af515d2) (w 0x1d143778d7308f6 0x14e437e86450c86 0xe345cf434f86be 0xd821c6c3ef07e2))) (q (q (w 0x2cec27643618972 0xac43e7443d89d2 0x133443846dd8fc2 0x26c2398cceb083a) (w 0x21c66758d091582 0x23945308ae30b71 0x12f420e88710e62 0x34246758a1d07b6)) (q (w 0x16e643888e5103e 0x207e0c885bd1261 0x19fa107c22d041d 0x16c450c4871976a) (w 0x1f8c28687d49363 0x19de33b8a468fab 0x258c47f8b8b1129 0x1040344a19882e)))) (q (q (q (w 0x2b8e1d98d22948f 0x2fd2574c3cd15ed 0xbc08c46778cee 0x2bde0b98cce95eb) (w 0x22da509ca13085d 0x46259dcd1d0392 0x230422a80bf0172 0xd4c01a8b3305a2)) (q (w 0x211a2c5c58b06aa 0x5dc2a14b618766 0x27f44564ba18a46 0x24c08b49fd8562) (w 0x47c0a840938232 0x17942f4845a8233 0x17961ff887688b7 0x26a2f4c56f0e29))) (q (q (w 0x16d4318409b813e 0x184616484270c22 0x178638c873d0bc1 0x1562318c17f0155) (w 0xf9c1fd83f70d96 0x13ca365c6e31112 0x343a38ac4ef12be 0x2f143d24877908a)) (q (w 0x2e963a68df292bf 0x2ee63d5897f0e95 0x303454c817b1a61 0x1fde3fb87aa978b) (w 0x1e924afc95f0f55 0x48c1d14bc99926 0xe8e0ae8c9906da 0x1d7e3af88ef1049))))) (q (q (q (q (w 0x1f663ec86391065 0x1eaa419c6451025 0x2f4e36388ef9142 0x11fa5edc40307cd) (w 0x2ffe2508bed81ba 0x30161f983cd07e1 0x239a60fc74309dd 0x23846d985430d92)) (q (w 0x10ec23d46c98836 0x2f4c3ce4c4386b6 0x21a643488a097a7 0x154a639cc731141) (w 0x14d22a9c3550c1e 0x11046194c85893e 0x225c19c4c8786aa 0x3ec09c8338912f))) (q (q (w 0xf8425a81708273 0xbb419681e8991b 0x1f3c32187ee83d3 0x32964f985909927) (w 0x330630484470bed 0x3262662c4af123d 0x190c3c84ccf8382 0xb2c1a64cd78f0a)) (q (w 0x7a42774cf78492 0xc4409385190cc6 0x340e1838c9883d3 0x7a4682c3251931) (w 0x34366bf815d1b66 0x3424687cc010f39 0xc1c681850d1bc6 0x18245eb4d0383d2)))) (q (q (q (w 0x14344ef89f50cc6 0x2fe40f48d031a0a 0x24b46bf8d0d02ba 0x180c2f94d039b12) (w 0x19fe513867e8be7 0x33da64bc1dd192d 0xd5c490417f82fe 0x2f4628a8bd09243)) (q (w 0x255a075c0eb1149 0x248c57749579246 0x2bbe1a98dce9247 0x16e2451c0091145) (w 0xd4c3c045b98302 0x21c651388708f03 0x1f32662c0051989 0x5cc51247cd8666))) (q (q (w 0x2ade20f8ab6944b 0x4e2509c3551425 0x12c413b413982c2 0x38e30d80e284ef) (w 0x284a1b0c4bb06c1 0x12f451a4a1386ae 0x1ece1d087b299ef 0x15d23f7cdc90fdd)) (q (w 0xa4c1398463015e 0x37415a896701f6 0x1bdc35c868b094a 0x153a231c6ef0e6a) (w 0x2ae423e45758b06 0x6742b78b1e9573 0x34361928d7e9a0b 0xbb239bc49f0e6d))))))) (q (q (q (q (q (q (w 0x32dc5a583db0b82 0x153c2bd8a750cc2 0x2444301891913f2 0x35fc23c8d8917f2) (w 0x344624b87af0b83 0x1b5626882d10da9 0x27cc17789f50f49 0x1a2c37e83390272)) (q (w 0x11f437b86ef0d8e 0xa9c36a812f0ed2 0x1c845a9413988f2 0x1e8c0f487830272) (w 0x23b43ce87a90c82 0x10ec6bf8d0d1a06 0x153c2e086031a22 0x36245fc87af1222))) (q (q (w 0x19841ed8cb68273 0x170646187ae88f3 0x4e66c48bf90272 0x13d428687370f49) (w 0x282c5b98b048dab 0x25e43cc472189da 0x35fc1f087209a23 0x344436a47219b12)) (q (w 0x2fe42fb85fd0e42 0x34346c48d0311da 0xbec2bc47218272 0xce419e862305ee) (w 0x1c1c37f86c710ca 0x1e0c24f8c851aa6 0x143427a879d0f4a 0x30ac2aa837f0a32)))) (q (q (q (w 0xce44678c848af3 0x1b5268ac79d0f4a 0x15e42a785f50bfa 0x35fc6868d0317f2) (w 0x23b46888d890272 0x14541ac81391a1a 0x2fe439084471b12 0x21e436387268af3)) (q (w 0x17d659583ff0e0e 0x2e9236acb2b0f49 0x1e5c20185a70b2e 0x1e94593832d0e96) (w 0x21d41f087ab0bea 0x165e3ce87e90e8a 0x2c9c1968aa31439 0x19822fac9c517d6))) (q (q (w 0x159412685eb14ea 0x16ec1ac857d1a5e 0x1982393c4251542 0x14e42fe870716e2) (w 0x1c9c3a5840110f2 0x2b4c2cb85f50f4a 0x1fa4377847b06b6 0x10ec1f08ab9134a)) (q (w 0x1e5a2cbc79d088e 0x172c1968595174a 0x1afc3618875126a 0x1d2c1fa8237067a) (w 0x2fac593853f0f56 0x129424f87690f4a 0x1e743d48597092e 0x362468188ed0f32))))) (q (q (q (q (w 0xf8409c8d7f1a1a 0x15e45fc8721088e 0x4e468688ed1a22 0x26745e5853e8af3) (w 0x36246608bf88b2b 0x17d647a88ac8b2f 0xbdc13985570672 0x10ec5758601001e)) (q (w 0x17dc34786e90e5e 0x17f448386cf0a0e 0x18841e384610706 0x1cf464285390c46) (w 0x2fe42ef86f70e0e 0x137c6c486491a06 0x34443ce87990af2 0x4e424f88ed1a1a))) (q (q (w 0x1b9c119840c84e7 0x140c1a882310ce6 0x1eaa118c4ff078e 0x101c1ac874b1236) (w 0x14e4118837f0812 0x8c6110849f190a 0x37c2ab89ff1159 0x10ec1c0847d001e)) (q (w 0x19cc2fb86d70bc6 0x188c31081bb0bfa 0x1bf437f86ef10ca 0x36245fc82f70462) (w 0x1e642cb8d7f05ae 0x7c435c849f0af2 0x9cc3638339067a 0x343409c8d110f3a)))) (q (q (q (w 0x2f72007cd0311da 0x28741ac81871292 0x269c0058a3d074e 0x4cc32a8db30266) (w 0x3c3d2850d0b2a 0x165c3cf81e90f06 0x34346c48bf90af2 0x2ef2007c92d1afe)) (q (w 0xbc44548a110896 0x3c3d08d0305ae 0xebc4b241bb97f2 0xda463c8c3312fa) (w 0x28d4421848f0a9e 0x3624045844b18a2 0x7c65fc800f0f42 0x25b44c58af30015))) (q (q (w 0x153c260887311fe 0x1a4c2258c5103e2 0x36244b082b10f8e 0x2fe4476800f0f42) (w 0x2a92118c3330c36 0x112c5df84950256 0x1d2c48d887284e7 0x3ec1158bd30ed2)) (q (w 0x405786970342 0xa4c0dc866d0d1a 0x1a2c24b8333052a 0x9ca000c2210d72) (w 0x406b8bbf0252 0x35fc2aa85df0f32 0xbdc17d86c7067a 0x6ec3108a110e7a)))))) (q (q (q (q (q (w 0x17dc2a784970bfa 0x340c2258c5103e2 0x23b400787a11b12 0x6496823117f2) (w 0x2be3c886410f15 0x36246bf81e90f05 0x211c56840018002 0x104c61841a18022)) (q (w 0x3104000892c8373 0xb7c32c84ec8003 0x60008d7e8377 0x3c3d0844b0b81) (w 0x44968bf91b12 0x146cb8c448003 0x319462f8c7706de 0x211c5eb83ee83d3))) (q (q (w 0x8c60be854083e3 0x10842328bb51415 0x2fba139cdb31636 0x2b4c49442f7862a) (w 0x1e843d787ab0f4e 0x20ac31c87d685f7 0xd46569847a8667 0xdfe024804d16f1)) (q (w 0xe0642688110ab1 0x1f5a1c1c7050bed 0x1a1c3d743af8eda 0x35e42ea44078f4a) (w 0x308c2d886270bb2 0x4c4021815a8813 0x9a42fd4131826a 0x12409a440d889e)))) (q (q (q (w 0x342c5068a5c8843 0x5740ab8c9888c3 0x20a44288bfa89ff 0x34443d74503904a) (w 0x155636e87b88a0f 0x155e3d387bf0f5d 0x1fc2204c4091569 0x1fb43fa876f0bca)) (q (w 0x32ba2bcc7eb0fca 0x1da43d5874b056a 0x1e943d387990f5e 0x1e9c3ee87ae8b2b) (w 0x342c1028a5c8b2f 0x17065cc87aa840b 0x39440745e38f3a 0x17ee4398dd28bcb))) (q (q (w 0x1b1432788cd14ed 0x180611b833b1536 0x1dc44038d8f18b1 0x31a313c7ff1006) (w 0x182c4aa40c781ca 0x4c609881548c83 0x1fa2327c35f08f5 0x196645682b10d62)) (q (w 0x1a1e2778c7d09e5 0x29c0528173142d 0xf9c3898928814f 0xa5c33c84808d17) (w 0x1a366c688028cf3 0x1b1c19e822110ed 0x20340b789f30e0e 0x12fc64988231b5e))))) (q (q (q (q (w 0x24641538bb509a2 0x32f45a98a270396 0x7642c2835309ea 0x11b44228bf28d1f) (w 0x14bc1ed8dd08d27 0x18a44e58b290c0a 0x1a5e46d8cbd0d26 0x181c1ac8809032d)) (q (w 0x161c6c38cbd0c0a 0x85c19846078d2e 0x202466183450e12 0x1ae646d8d870e66) (w 0x5743e7893d0ea1 0xdc0e681150c72 0xa9c1a28ad505a6 0x1c14c82790e0a))) (q (q (w 0xb3c6bb41cd828a 0x14dc29983e3044a 0x8fc0e68796844b 0x1b9411283f50bb2) (w 0x156435f86fd0e2e 0x1c5440883810742 0x3042d987a1133e 0x9e40a28197091e)) (q (w 0x2e9c2fb85490e0a 0x1ae41ac844708ea 0x161c2b684f50c5a 0xccc2bd87d91652) (w 0x181c46d86971396 0x7363478cbd1b0e 0x1e843ec8811027d 0x2c940278a030876)))) (q (q (q (w 0x152410b81e700a6 0xd6469286f91986 0x11b443b8b9f108a 0x15b42bd81cd092e) (w 0x32f446d8d870d2e 0x86460c413f8d1e 0x32345cf8845193a 0x338c0fe85af144e)) (q (w 0x180c47f801110ee 0x4445483e10cfe 0x32f409f868f11fe 0x240a288c2839b) (w 0xf842d283bb1392 0x16bc33f86950df6 0x305a10cc60319c6 0x85c2fb81e70012))) (q (q (w 0x2e7c4e085a504f6 0x86443b81fd15a2 0x1a3c45485af19c6 0x32f409f8603144e) (w 0x1a3c09f88ff039a 0x59c0558756827f 0x1c5c466853502ba 0x15b40e783dd0ab6)) (q (w 0x21145a9816786b2 0x1dd4166849708da 0x273c6dd8549033a 0xb846c58797032e) (w 0xc9c19483151a2e 0x204c454813f09ea 0x180c568878b11ce 0x345a0e6ccbd11fe)))))))) (q (q (q (q (q (q (q (w 0x64c46a858d04ba 0x2b440e68320842f 0x4fc47f88a9042e 0x2e7c49c41cd997a) (w 0x7344598913139e 0x23fc454813f0c8a 0x73632d8cbd0c06 0x125c5a98af90a69)) (q (w 0x6cc4e7858d02d2 0x6444598b891226 0x8664548cbd0c06 0x36ec2a4819d02cd) (w 0x2ddc5388497108a 0xb846c5879716a6 0xca416689f91a2e 0x8641908197064e))) (q (q (w 0x85c0e687850fae 0x4fc27a82ef0cb6 0x23fc4738ad11152 0x2e120b3ccbd0c06) (w 0x31a423684671b46 0x22a456888e702ce 0x32f4301813f11fe 0x73652988c282cf)) (q (w 0x3742ac891d0901 0x443fd87a106be 0x206c2a485990d76 0xaf416482e11b16) (w 0x16046dd856d027e 0x16dc0e6843b02ce 0x27e40cb8cbd1152 0x16dc26289190d2a)))) (q (q (q (w 0x32f430188a9172e 0x2a5a10cc16706a6 0xd7c2ac87170dea 0x1e3c0b48d50844b) (w 0x89441787ed1042 0xb243cf82e10a92 0x10ec0cb8cf1057a 0xe3c0e687a113e2)) (q (w 0x15b45e68581072a 0x180c48c869513f2 0x3745274225997a 0xf043fe87bd0ee2) (w 0x14d44cc853284bb 0x1ddc0b0859084f7 0x1bf413d878d0fd6 0x9ee37b86ef0d8e))) (q (q (w 0x11f43e280dd0ef1 0x139412e827b0c9e 0x73421d84e304bb 0x32f40c982c7168e) (w 0xa9c286813f09ea 0x13cc0608144839b 0x10ec12e427b9186 0xb34170859904f6)) (q (w 0xa9c0e681970582 0xe6435787a11a86 0x125c67384d1097e 0x4fc27a85b7044a) (w 0x16ac0b38cbd0c06 0x32dc6bf82190a1a 0x146445241cd997a 0x20142fb41cd839a))))) (q (q (q (q (w 0x261c19c82590d7e 0x6cc05580dd02d6 0x51c0a7881b1b16 0xb340e283210a32) (w 0x32f430181970582 0x196c42e82a705de 0x233429a87a4828f 0x53e26584970d8a)) (q (w 0x5ae1ff834f08fd 0x1bbc3f687e50fce 0x1f3c37e8a550d5e 0x164465287f11926) (w 0x32f42ef814f0672 0x1e842658497054e 0x25442ae414f897e 0x225c3bb421982ba))) (q (q (w 0x14ac10c814f0ede 0x1e840a3831f0632 0xe4c26584bf0736 0x4fc27a849709a2) (w 0xbbc0b3835506a6 0x1e5a0a3c1cd054e 0x27c4197879f1aa6 0x1df43b787771b5e)) (q (w 0x17241fc8570829f 0xd7c11687550ab2 0x27c4197879f0f2e 0x208c41288210c86) (w 0x24d446689f30fae 0x1afc36186c5109a 0x15b432485df0672 0x5aa112ccbd1232)))) (q (q (q (w 0x1bf43cf87e70dde 0x1fb44f984a113e2 0x1fc445a8c930f9e 0xb4c10c814f044a) (w 0x192409f84f50bbe 0xe542c082a705de 0xc7c0f5839d071e 0x180c4fc81970632)) (q (w 0x137c0e6865b10ba 0x59c5e687a10a1a 0x53e65e81471232 0x1f9c21b87110ab1) (w 0xb844f885490f3e 0x1fc445a8c930fda 0x24642b6864909ea 0x1b2a0b5c4df197a))) (q (q (w 0x294417868d00d6 0x27c43cf875f07fe 0x153c68f42198b26 0x862112ccbd0002) (w 0x86629a85370932 0x233410c8ac51041 0x1afc36186c5109a 0x13d42ef816b0672)) (q (w 0x1e8428689190ada 0x1e7c65e82e10a92 0x5943ac416b93e2 0x59630e878d0fd6) (w 0x8940b5815d12a2 0x14345e6814f0586 0x160415382ef027e 0x24641ce838f072a)))))) (q (q (q (q (q (w 0xc6410181fd063e 0x180c0a389f9032e 0x32f40b3865b10ba 0x1a5209fc8a5039a) (w 0x4fc5a981478732 0x4fe0ec8cbd02ce 0x18ba0a7c3b915f9 0xee45c74167898a)) (q (w 0x5ae6dc844b1476 0x7361f183c30db1 0x1bdc3b48ad90f49 0x4bc21d847d0f3a) (w 0x20cc1d7420389d2 0x5be0d9881b02de 0x96435f88051185 0x3740b7899b0672))) (q (q (w 0x80c40d8d8b0366 0xb3416082e10b32 0x125c68582ef054e 0x12d43d084c51666) (w 0x29746bf85b513f2 0x76409f8cbd0c06 0x119427488a482df 0x2d3c1cc859906b2)) (q (w 0x12d4262816f16a6 0x16d430189f91666 0x32f40ec8a5d1afe 0x51c10b416f827e) (w 0x5bc0cb828111aa 0x29746858d7f0b5e 0x32f409f81d9040a 0x9fc07685f6827f)))) (q (q (q (w 0x1b1c5fa40ed8c16 0x1ffc6658806828f 0x20720b7c5cb07fe 0x80e09f87e10c8a) (w 0x13f210bc08316c1 0x86629a853907f6 0x8963b482b90f5d 0xd8c4b188851765)) (q (w 0x4fc011890484bb 0x1e8213dcd7f197a 0xa6624b849f146a 0xffc6ac807d01d5) (w 0x38c14c89e714d6 0x2294193879d045a 0x8c3d3813f0f5e 0x9ec3cb8d7f197a))) (q (q (w 0x378a011c7a50f56 0xff2075c3070622 0x10a45e2427b824e 0x1cc40d742b99a26) (w 0x4660668118857b 0x1074211842d1425 0xb0654c849b137e 0x119c099888511c5)) (q (w 0x378a161c36f150a 0x133c67542bd857a 0xb364738da6858f 0xc94183c63f0f35) (w 0x7860f089748667 0x1c6038822f1721 0x6b628f851b0359 0x21aa1c0ccb70f59))))) (q (q (q (q (w 0xa0c08a439d8562 0x291c05442838236 0xeee2de8996875f 0x21e0c60313f1) (w 0x129450f43c384b2 0x16bc53c88d687f3 0x1d8c2b7875a87f7 0xcde19b85ca87fb)) (q (w 0x172a214c403102d 0xd8c5c144bf845a 0x146e0038c4e89fb 0x9865fc82610001) (w 0x18b22acc3571361 0x111c5c085f7053a 0x105c4b18b790c0a 0x1a0c2e6429d8766))) (q (q (w 0x2af21c2c385070e 0xe1e68586950782 0x422aec5251a35 0x198c28a83cf11c6) (w 0x2a3c00845718b76 0x26cc57d81b08b1b 0x182c330858d0896 0x15a4497821b032e)) (q (w 0xda42be89330776 0x12ac2b88359176a 0xeee5e88bb48437 0x15c65c086af06b1) (w 0x9422c6c8b70fe1 0x1d022c8cd1d1676 0x2b044e545b38896 0x15b42b7858c8c0f)))) (q (q (q (w 0x1e445c874c8b1b 0xe1a30ec04d0096 0x2b2c55a4387840a 0x13146a1467f8b5e) (w 0x18ae301862b0d2a 0x1a0e2d088410b51 0x4ec013867d00ad 0xe1407c83cb0076)) (q (w 0x1d2c0f68091011e 0xcf419d85390a6e 0x1cac46686850d8e 0x19ec109819b033e) (w 0x14c41b6806b0e5a 0xee0e78d40804f 0xdbc02bc3b71829 0x339c1ac408f945a))) (q (q (w 0xf5427440919826 0x2f6422584311892 0x4ee19387de81f3 0x111c3a18b2910fd) (w 0xdb20cdc3550ee6 0x2fdc2a0419f864e 0x36fc3a5433b8a3a 0xf2e1e88662870b)) (q (w 0x11e21e8c40b0c01 0xf3c51e444b8c06 0x11e6195813e879f 0x25721e7c3d5079d) (w 0x2ba461745318032 0x1f41b888a70826 0x39c62b815d0052 0xaee15d8d628c03))))))) (q (q (q (q (q (q (w 0x34c08a846d0135 0x17c0fe80a30826 0xd9c269409b807e 0x232c15f802501a6) (w 0xaec04d8197034a 0x1f401486011932 0x11e4193815d033e 0x258c3e8402581ce)) (q (w 0x1eac013884a8137 0x1e943d787a7110e 0x1eba013c7970f6e 0x84435288cd190a) (w 0x279416c879a833f 0x6960cf87af093e 0x1d0a15fc5b31811 0x1f8c223887f0a26))) (q (q (w 0x28644b18b790656 0x2f0c1d98a3d082e 0x2394012436791da 0x8b4416451382ba) (w 0x2e0415f84d28c03 0x134e3008a8a857f 0xdf41018dbb0ade 0x372c67987a5057e)) (q (w 0xfd447680e70a26 0x222c5e38393092e 0x180623c83670322 0x135c23280ef1385) (w 0x1bb4301c47910da 0x180647685b70c02 0x19c6a281530641 0x3b42558b8108e2)))) (q (q (q (w 0x1074099840f0a7a 0xe4c4228005064e 0x3b641987d680cf 0x15b42b78bc71b75) (w 0x80c07684d3081f 0x144c6e582bf06fa 0x1804033860301ce 0xd9c23c84970726)) (q (w 0xdf2033c3f511da 0xafe1018367081e 0x134a012c0250275 0x80c07682bf093e) (w 0x1e846e5836706fa 0xa643d7413b804a 0x19c368813b08f2 0x31ac25f42bf87ea))) (q (q (w 0x25f2207c79703ce 0x20c10b83f31886 0x1c043778935081e 0x372c15f85390dfa) (w 0xecc01287a1000a 0xfd403386d10276 0xd9c3d287ab11da 0x85e44e86648107)) (q (w 0x106403587b70349 0x85c27a88ff16c2 0x24e42db832f0f2e 0x4ec1d987a50106) (w 0x23b41b38479004a 0x1b443d08dcb07ea 0x35b41be402580ce 0x19842d582ef1536))))) (q (q (q (q (w 0x57429d860914f2 0x2384099832f0f6e 0x19c6e58025083a 0x961fa88ed06ce) (w 0xbbc2d5815d1535 0x8dc330865d11c2 0x21fc3b084691702 0xfd43ea841d0266)) (q (w 0x9465e406799aa 0x9464d88a4804b 0x2dbc190402591da 0xcac01240838cc2) (w 0x4ee00580259b82 0x1c1c11b88fd0f2d 0x14cc3b089250332 0xfd420983951412))) (q (q (w 0x1f4c49b89f11076 0x38c0358a2d06ca 0x23fc4138b610d5e 0x306c27a85110faa) (w 0x20fc3a383b30016 0xc9c5fc87e319aa 0x85e195813f004a 0x3494209881f0045)) (q (w 0x2d8464c81e710b2 0xc9c4be850d065e 0x1534195813f004a 0xecc60d84730e92) (w 0x17f4000899f0242 0x85c13384510bee 0x35f40ca8b9a8047 0x4fc22885f70046)))) (q (q (q (w 0x85c13380010656 0x8e012800b1786 0x22bc0c981a30549 0x15342d286571afa) (w 0x1d241d9887f0bee 0x99c000813f08a2 0x9419580230016 0x104c04241a39786)) (q (w 0xd940f8832f13e2 0x306c2a8851111fe 0x33541d985a50b52 0x2c0d18bf90fc6) (w 0x8e19580250046 0x1abc0248d910d0d 0x68e1da800916c2 0x1f4c39186ef08f5))) (q (q (w 0xd6c3cb8067097e 0xcbc2d5883b0f42 0xfd450c88bd12de 0x13bc4d380490d7a) (w 0x68c4be88ff0876 0x1f8c3a38ae30aa2 0xcac09f832717f2 0x249a033c023076a)) (q (w 0x13c0248d7f180e 0xed41958db909de 0x1edc0d287a08347 0x1ac03c8bcf0f2e) (w 0xd944238937182a 0x335c411816901c6 0x144447f85190a1a 0x46498d871b02)))))) (q (q (q (q (q (w 0xcac09f8025064e 0x19c0d184f5076a 0x9c0cf41698046 0x18742d78c010f4a) (w 0x13d409f85190a1a 0x2043cb807900d6 0x1e841da804b0b4a 0x1e745df81d9004f)) (q (w 0x67e571854d0092 0xfbc49384e5136d 0x2b8c2a6819f0ee6 0xcac19381a302d2) (w 0x22940338023076a 0x268c24040238656 0xedc02985a480cf 0x2fc05d899e80a7))) (q (q (w 0x8c5e1813b0177 0x1e745f080268277 0x153447f8b610d5e 0xc9c0d181d915c6) (w 0x9e09d8bc30656 0x1243c38393034d 0xecc4d7836f11c6 0x10ec03384be82d3)) (q (w 0x1e5c1ad897d1076 0x2d841fa8a190b56 0x288435e832f12de 0x5a43d086870092) (w 0x9c3f187470aa2 0xecc05d813b15c6 0x8c06b832b064e 0x28241f540279786)))) (q (q (q (w 0x143441180e306ca 0x36046c381a311fe 0x243c150832b027e 0x99c5e180250046) (w 0x2c0138bf90002 0x9c5fc800104ce 0x2b045ab4023804a 0x306c60f800a804b)) (q (w 0x19e0c98256804f 0x26fa09dca671475 0x107c298416994c6 0x22844678b2a833f) (w 0x150c67985408347 0x26444e985f6834b 0x2e7400f8c08834f 0x18b210bcc5f18ca))) (q (q (w 0x110c302848f0706 0xedc5d9823786b2 0x357c5214257896a 0xa8636f897e84cf) (w 0x1f0c3bb8b1f1051 0xb060bd82c0857f 0x29da1b3c49f1929 0x1d9a117c22f1216)) (q (w 0x146451b438395c6 0x4360b9810c881f 0xe8427a877b07c9 0x27a20b9c4f309da) (w 0xa521f2c591184e 0x12945f6441f856a 0x11e6164828c88e3 0xbd2240c1830349))))) (q (q (q (q (w 0x15a217acd1d1baa 0x36c20dec1c9037a 0xa845ed44d38306 0x9761aa825c8543) (w 0x6b61c381ad1231 0xb0c008850918f1 0x144e5ec89ca8587 0x173229dc5230a81)) (q (w 0x4219ac61f066a 0x278426c45138a26 0x1eb229ec5af161e 0x112c3d645919942) (w 0x8de25a82368897 0x22ea170c2e10f59 0x31443d645f78a32 0x1ebc68287a68c03))) (q (q (w 0x180e3b487990f56 0x2084412856f057d 0x280215fc82918fe 0x314276461d8a1a) (w 0x143413f826b0182 0x1ca2062c8a90002 0x9ce28686c904e6 0x360a332c50d09d9)) (q (w 0xc6c3e0467d8c16 0x1a3646187ac8d0b 0x2f92347c4b51a79 0x100c0384695896a) (w 0x44558bf880e3 0x1eb234bc009000e 0x147c30e451b8a36 0x2c9c0128ba88c3b)))) (q (q (q (w 0x32646f18d0f02ba 0x1ae66648d08804b 0x326401284cd1a1e 0xa2c35c40259bc6) (w 0x1aee02f81968d73 0x1eb2365c9130f59 0x15343d6460b8c16 0x184e2ef86128a9b)) (q (w 0x1eb230bc5df0c2d 0x17b43d646cf9156 0x17c62f887ac8bdb 0x9b22f5c5eb0f59) (w 0x177c22b426d8bbe 0x182630487ac88af 0x1eb2221c4430f59 0x177c22a4447888e))) (q (q (w 0x11662ef845888ab 0x1eb2228c4510f59 0x17bc3d6444f889e 0x9be2ef826e8bdf) (w 0x1eb2302c6050f59 0x177c35e426984d2 0x1b464d587ac8d7b 0x1eb22a8c5df0aa1)) (q (w 0x24843d646d794f2 0x1b762ef896a8db3 0x1eb236fcae50f59 0x15ac3d640f381e6) (w 0xa7e14f87ac8ad7 0x1eb2373c5df15b5 0x2dd43d646e99086 0x1bee2ef8b188ddb))))))))) (q (q (q (q (q (q (q (q (w 0x1eb2354c5df0d51 0x177c56b46ff9756 0x1c2660887ac8e0b 0x1eb2388cbe10f59) (w 0x2d0c3d646eb8dd6 0x1c5662987ac8e27 0x1eb210ec21d0f59 0x32043d64721984a)) (q (w 0x159e2ef85668e4f 0x1eb2395c9110f59 0x28d43d6470b8e16 0x1cc651987ac8e5f) (w 0x1eb2399c5df13d1 0x177c30a474395ce 0x1d1e2ef8a5e8c2b 0x1eb23a4cb530f59))) (q (q (w 0x2dac3d6475196f6 0x1d665ec87ac8eaf 0x1eb23adcbbf0f59 0x2f343d6476197c6) (w 0x1db62ef8cfc8ecf 0x1eb23b8cd0b0f59 0x345c3d647759a52 0x1dee60387ac8ef3)) (q (w 0x1eb232ac6550f59 0x36dc3d6477d9b46 0x1e1e55687ac8f0b 0x1eb23c5c5df1af5) (w 0x22c3d6478d969e 0x1e3e2ef8bd08117 0x1eb21bcc5df06f1 0x77c3d647919136)))) (q (q (q (w 0x4600887ac83bf 0x1eb23dbcc4d0f59 0x2d643d647b99b72 0x1f0663c87ac8f7b) (w 0x1eb23e2c9d90f59 0x17cc3d647c79a72 0x1f4648c87ac8be7 0x3d20e5c1cb0f59)) (q (w 0x177c61e40f58bbe 0x1f5643787ac8fa7 0x1eb23ebcca30f59 0x2cdc3d647d9927e) (w 0x162e2ef858a8fbb 0x1eb23f1c5df17f9 0x6843d647e59982 0x1f9e5d387ac8343))) (q (q (w 0x1eb2343c5df0d0d 0x2d943d64205840a 0x5ae0b587ac8fd3 0x1eb21fdc3fb0f59) (w 0x19043d642f785ee 0x118623087ac8c83 0x1eb21e0c3c10f59 0x53c3d642998532)) (q (w 0xa7614e87ac829f 0x1eb2206c40d0f59 0x15743d6421b8436 0x18ae31587ac8abb) (w 0x1eb2048c0910f59 0x95c3d641a7834e 0xf962ef83e484af 0x1eb23f5ccf70f59))))) (q (q (q (q (w 0x27ac3d64387870e 0x3e607c87ac8ffb 0x1eb23ffc5df14d9 0x300c3d6413b8276) (w 0x66e0cd87ac9007 0x1eb21ddc5df0775 0x177c08245b38b66 0x177e6e187ac820b)) (q (w 0x1eb2161c2c30f59 0x144c3d641ad835a 0x8de11b87ac8a27 0x1eb2402cbf10f59) (w 0x35c43d6467d8cfa 0x362c15882028f5b 0x181e3038d08901b 0x32d2407c88d08ad))) (q (q (w 0x221c2e548119b32 0x55a409c7ab0f4a 0x82240dcbc1026a 0x145437d420986a6) (w 0xb5237dc357075a 0x5ec67642d58502 0x5f422482309047 0x148420a849a8893)) (q (w 0x10560be8449181a 0x34aa224cc830a81 0x4219dc17d0676 0x133460648258a1e) (w 0x5f60be8684904f 0xc445d083d70cc5 0x20ae1d68a368d0b 0x9fc33082db04d5)))) (q (q (q (w 0x1fbc1ce8836905f 0xe040fe88009067 0x1d642ea4801840a 0x25e439b47678ece) (w 0x197c2fe87af0f4a 0x91c12281fd02ca 0x143428c84f50b7a 0x23fc2de87a115c2)) (q (w 0x5962de88ff0ece 0x198a3b3c1fd103d 0x20042de816506ee 0x10ac5b641658b7a) (w 0x336c64b813e8857 0x296a400c1650aa2 0xa140d88007003e 0x336468c88450476))) (q (q (w 0x6541478801150e 0x23fc2c2842b0322 0x1e2c28c850d0b7a 0x352c09f428582ca) (w 0xddc3994285850a 0x187a0b2c165050a 0x59466942858bfa 0x10ae18f873286ef)) (q (w 0x2cc22c2c5bd1661 0x1e2e2de8733848a 0x91c2c2480186da 0x147c1ac45859002) (w 0x1fbc0b0871c9003 0x2004591828b015e 0x18243c585850a46 0x5942de86630cbe)))))) (q (q (q (q (q (w 0x92057c37702ba 0x2be057831f0632 0xc7c2de8cd30701 0x2b7c56e416182ca) (w 0x10ae0b0842a8517 0x3b22c2c1651259 0x233429b805105da 0x1b141fa89631016)) (q (w 0x1e74158833d10d6 0x1914154818e81db 0x1b1c3a78233067a 0x17542b6855b0e32) (w 0x2e8c658880712c6 0x207441888290ec6 0x15242f680ed0fea 0xe843cb89770d96))) (q (q (w 0x884123823b129e 0x19242c282f51a4a 0x7ac0c88195051e 0x58409b80af02ca) (w 0x198c29184f50aba 0xc7c215865f0bfa 0x16f418f87330b7a 0x4de18c878a81db)) (q (w 0xac430f88670671 0x6cc659856d02c3 0x2bc0b282031152 0x33720c7c2d7026e) (w 0x197c239852b1012 0x63c0fe866302ca 0x5820c7c0ed0b7a 0x198c3f081fd14fa)))) (q (q (q (w 0x8ce05785bd1a96 0x11cc29583d51065 0x16f4454830f0cbe 0x4dc07680af02ca) (w 0x1d9a11dc18f0466 0x18242338ce30efa 0x8cc11d88090a56 0x63c1bb80ed02ca)) (q (w 0x14ac40487ee8467 0xc3c331865f08e6 0x5942de82330f9e 0x63e0c7813701da) (w 0x63c1c0830f027d 0x22a20c7c3770b7a 0x207c18788b30d96 0x5942de8a6503fa))) (q (q (w 0x4fc1bb818f0bfa 0x63c2fe8a65061e 0x72e0e58204831f 0x63c0e58795103d) (w 0x2034435420586ee 0x59414782030366 0x17f416b8137015e 0x16f410281fd0cbe)) (q (w 0x63c2de86d7138a 0x27142ec420586ee 0x1b5c102866303fa 0x8161bb818f0b7a) (w 0x17f45f584971421 0x19743f085550f9e 0x72c2de86d71a96 0x309c4c7886a8467))))) (q (q (q (q (w 0x16f43f085550f9e 0x15244e3861e8477 0x6743f78be70b1a 0x17f41ce831f8fda) (w 0x59411d830f0cbe 0x239c4cb8cab0f2e 0x271405782050466 0x63c0e585bd0dae)) (q (w 0x141c09b828f06ee 0x4dc0c783770396 0x2fa445b439d851e 0x1afc41b884d17ce) (w 0x20c45d1897b0672 0x1e5c11d839d0fea 0x239c4e289971956 0x72c2de86d702ca))) (q (q (w 0xddc0c782050466 0x63e14780af026e 0x5943fa831f0365 0x265c65587970bfa) (w 0x197c23989c511ce 0x63c17783810cc6 0x6ce09b83770b7a 0x2e8c19e8b5512ed)) (q (w 0x8844a7856d1062 0x65427c88b710d6 0x6cc49685bd0322 0x1e5c2fe80af02ca) (w 0x271447389971956 0xe04331865f08e6 0xddc2de818f05de 0x4dc1478507051e)))) (q (q (q (w 0x63c17783770702 0x202449641378b7a 0x4dc32f84730a56 0xbbc076866302ca) (w 0x2012076c5bd031e 0x24b209bc31d19a6 0x4de28c81370b5e 0x596123805f0155)) (q (w 0x5940cb824d1a99 0x2b442128033026e 0x14940ae836d0fbe 0xd640198630826f) (w 0x246a0c7c24f084a 0xc5452441b3849e 0x11d4463834d023a 0xcc1d7420588da))) (q (q (w 0x8142128359031e 0x6cc12787a502c6 0x1e64057815d1b6a 0x4dc0c7cc99064e) (w 0x4de0c785191bca 0x1f7c0c7c5191bc9 0x8166f181b38a46 0x816102850d1bc9)) (q (w 0x814119c1630f49 0x143466941b38366 0x2c4c0d942059b6a 0xccc64c41b3840a) (w 0x199466742058366 0x1b0c49a85c88477 0x193a123cbf5045a 0x1bbc1ff8d7308be))))))) (q (q (q (q (q (q (w 0x77c05e875a863f 0xd6205ec7150c02 0x1be42d7856b0516 0x152453941df8a9a) (w 0x336c2b88cd28517 0xb6016811286ef 0x75a1cec2b10671 0xfd42e343af83de)) (q (w 0x11ce27a84368857 0x57a205c40b102d 0xdb227ccd0f09a6 0x23e43114525928e) (w 0x9741d589368aab 0xeae28781a484bb 0x161620e81810a8d 0x362400085ef1525))) (q (q (w 0x14c4602844712c6 0x844b783f309c6 0x8c05f80f70032 0x64010896f19b6) (w 0x163601180bf01ee 0x16ac1778507066d 0x2ea453f8661139e 0xfd43d5879d0bc6)) (q (w 0x16441aa84810a62 0x329c23483f3077e 0xd5c00c8089182e 0x116400f800508a6) (w 0x2fc07b80210b1a 0x10e429843378046 0xd5401180f7066e 0x2fc2c6845306ae)))) (q (q (q (w 0x6401085be866f 0x10e444a8ba88873 0x329c01180f7066e 0x1634229846906ae) (w 0x8b42e64337817e 0x1bcc3cb879d126a 0x229423e832d064a 0xe1c3d7849f0ade)) (q (w 0x1e943d186370f62 0x164406b87a70f56 0xfd41df8021003e 0x1e8421d853107e6) (w 0x116400c8021000a 0x16140cf845306ae 0x163419b8c17194e 0x8c05f80f70112))) (q (q (w 0x6e4257800a8113 0x110c24480bf0826 0xbb446d419f8112 0xcde2d289390b6e) (w 0x10e60ce856f0d4d 0x1e643d387ab0f5e 0x231c0e8445380d6 0x65c22982210e9a)) (q (w 0xf5c1ac8395066e 0x17c43cb81b707ea 0x12402583eb0b4a 0xedc4b8825d0102) (w 0x315219bc4430016 0x1692047c08f0a9a 0x21641db839717ae 0x30da22cc085123e))))) (q (q (q (q (w 0x116419b44af817e 0x67c22180bf095e 0x121424480e9011e 0x2ea219bc0230112) (w 0xf5c1ac83950fa2 0x247c42c83b70b4a 0x30dc22cc443010a 0x122424280bf066e)) (q (w 0xcde04480e9033e 0x2e544638d9d18d1 0x12bc3a68452895f 0x1e5c22c83f51276) (w 0xfac2d285eb1b36 0x25c412e80810096 0x64c0ca800b076e 0x67c22180bf066e))) (q (q (w 0x121424480e9011e 0xfca047c0230112 0x2fc074808f1472 0x1652047c0890912) (w 0x16440cf8ba90fa2 0xd641ca8963003e 0x110c2448019180a 0x8c04780f1111e)) (q (w 0x334c0448485017e 0x67e0ba8152811f 0x1c0449a8aaf1025 0x14646da87a50a6e) (w 0x16ac0d881911276 0x13bc2d28a0909ea 0x12c1bf85510f2e 0xecc57180570092)))) (q (q (q (w 0x2c4f883f512de 0x27c400c89370826 0x3664220896f0766 0x122401180bf011e) (w 0x2fc43e40198112 0x22466d8d98811f 0x6600c892d0032 0x11040998c4707d9)) (q (w 0x2fc43e8191925a 0x640448489090a 0xcde669844284bb 0x23c4b783f10266) (w 0x64044848904ba 0x4cc2208336811f 0x640478489198a 0x2040c8425d8112))) (q (q (w 0x64047825d00ae 0x6604484850912 0x329a02bc3b518c1 0x674348408989c6) (w 0x361c13f826a811f 0x12dc44941918002 0x494279425d890e 0x645ef4337876a)) (q (w 0x67c0d3815086ff 0x32741ac825701a6 0x10466987b70a9e 0x5d4193804b0092) (w 0x95e1928a85066e 0x334c19280f311b5 0xcdc12b83ef12c6 0x6419b8cd284af)))))) (q (q (q (q (q (w 0x18646e38d3687e7 0x54423a80ff01a2 0xc6c46d445382ae 0x11602283de88b3) (w 0x177a1efc32508b1 0x34c0ca815b04d6 0x13c2d281f11276 0x121e02280491442)) (q (w 0x8dc1ed83d500a5 0x114243845302ae 0x6454287b70a9e 0x2b440798cfa808b) (w 0x1edc2a783df008a 0x5d412b83f3064a 0x6419b837f150a 0xc9c00280f701e2))) (q (q (w 0xc9466987b6808b 0x1141db854f066e 0x1407b8019150a 0x334c0d34045864e) (w 0xc9c0a8819f060a 0x14e02e833702ea 0x21cc029804904b9 0x6402281030986)) (q (w 0xc9c00280f101ee 0x264447d8d36808b 0xc9c00881310636 0x5d4091812519a6) (w 0x1162029c4b70986 0x5d40a883051256 0x14c43981a780ba 0x3c407b84850206)))) (q (q (q (w 0x14e0228327000a 0x236c2208b291245 0xd646d0834d0636 0x69c0ba8035038e) (w 0x14078810701ee 0x184c1464103864e 0x69e374826f0a32 0x95211bc4570021)) (q (w 0x54402d80590652 0x41c0818d9d1576 0xc9c00280f102ea 0x4744ea88c68207) (w 0x1407881750206 0x42081c053064e 0xc946c3425799a6 0x15412b85f70772))) (q (q (w 0x7d40bc808702ae 0x5d41a6823900b6 0x11c5a0845280ab 0x366436883250382) (w 0x7241998175064e 0x4041a680d1032e 0x674345404782ea 0x36ec1be82030ff6)) (q (w 0xe7c1ad83691b16 0x10d43af832506b2 0x440ab854100ba 0x1e5c2d3804719a6) (w 0x65c0bf81c9047a 0x5d407b834d00aa 0x3fc0808053008a 0x3c408180d301a2))))) (q (q (q (q (w 0x236a023c327000a 0xc6c02ac001198e 0xc9c1828991060a 0x11e0818047029a) (w 0xdf2043c12507bd 0x3fe1018dbb0872 0x3fc4968cd30ef5 0x169c3af83270f32)) (q (w 0x40e1a682210f2e 0x8f408e81430a82 0xb2c0bf834d038e 0x95c0ac414382ea) (w 0xb0a0acc1250202 0x40c2a089db020a 0x9546cd80ff02b2 0x50c3cb81750442))) (q (q (w 0x1440928123009e 0x40412b813081ff 0xd3419480fe8207 0x48c04381750206) (w 0x1140298047024a 0xc9c00280f701e2 0x1e5c2d383270f32 0x1d7a07fc0450652)) (q (w 0x5d407f83f50a8a 0x14078804500a6 0x128c0cb40ff864e 0x5d41a68179013a) (w 0x41c1a280a0820b 0x4c456888da820f 0x65c05180d10066 0x3fc0838179020a)))) (q (q (q (w 0x50c021804902ea 0x494091804f010e 0x114029804700a2 0x11e193800501e2) (w 0xd62029c5871181 0x99c0e88443006a 0x21e43987d5036e 0x3fe01a80310861)) (q (w 0x6dc1ac8cc70dcd 0x4740e880d3029a 0x16c4439808701fe 0xc9c50a89410bb6) (w 0xc6c19484c7000a 0x5d4165824b069a 0x290c235811c810f 0x15207fc87306b2))) (q (q (w 0x16240e780ff0f02 0xc6c02980870afe 0x92c192826b069a 0x5d419381930596) (w 0x1af4092801080a7 0x17462a815102b6 0x130c43984c10b1e 0xec2e884a313c6)) (q (w 0x56a02ac0d1000a 0x128c439869300ba 0x1760688005006e 0xe4424581a7046d) (w 0xd542608b67023a 0x154460805d06a6 0x93c122819701a2 0x5d41938d9d064a)))))))) (q (q (q (q (q (q (w 0x40a02acabb0652 0xc9402d8151024a 0x2aec02a8101118e 0x5d4022804700a6) (w 0xc9c00280f701e2 0x32e2023c849008b 0x145c11b4053896a 0x37420f405586ae)) (q (w 0x17634b8d7e80b7 0x13d4563823f1a39 0x14d43d883f5110e 0x21e24f83670a72) (w 0x364206ec4831915 0x12d407fca850032 0x552082cbad0207 0xbd2083cb290242))) (q (q (w 0xcf41ce822105de 0x341c0b041438562 0x37542b682ef15a2 0x5362d785d705ea) (w 0x2462a68b2f0121 0x16bc5da8bad0e09 0x15b4142415981fe 0x120c6f5874882c3)) (q (w 0x65c3f4868d0b06 0x5d6187830b05b6 0x3fa0d3c1a90b21 0x1c240f441b78976) (w 0x1c420e4c54d01fe 0x36641d9897d0d5e 0x14345878bea839f 0x144455f41d186aa)))) (q (q (q (w 0x7d630e853e83d3 0x35541c38b2d0969 0x3fc42288e28407 0x150c26384328473) (w 0x277c59388e50d0a 0x10942ec423d8a46 0x19d4588861e848b 0xaac38f424b90ca)) (q (w 0x138c4da425d8b5a 0xb7c2378358850b 0xaae2478c5d13f6 0x257c3d388630f55) (w 0x16ac2cc85650c4e 0x120c3d287df0e0a 0x125c1b08873096a 0xecc3ce83ad1b4e))) (q (q (w 0x124a158ccdb19a6 0x31c445b82b11642 0x262c15589d70aee 0xc9419682850f2e) (w 0xecc1d683071b4e 0x622142ccdb19a6 0x169c0ff80a5068e 0x7fa052c06900d6)) (q (w 0x229c43682ab8312 0x2bbc01580a48563 0x13bc1ac850d0aee 0x16a45f382eb190e) (w 0x1e5c4a585a7081e 0x18340358285065a 0xc1c6d38cdb19a6 0x137401582b08587))))) (q (q (q (q (w 0x229c4df84b50882 0x15441ba8b0b092a 0x103c192860d0586 0x1e5c4a585a71b4e) (w 0xc1c1428cd3065a 0x26040058cdb00d6 0xae6698307050a 0x165a142cc350b45)) (q (w 0x12ac6af42c390c2 0xc9458681891816 0x2f9c142806905ba 0xcb4072844d00d6) (w 0x23fc28c850d0252 0x7fa142c5a71316 0x62424588910736 0xa142a8832506d2))) (q (q (w 0x146447f87970b4e 0x394643832d0a1a 0x2c094898b089a 0x2a0c4c183ad0766) (w 0x1ac6d38cdb19a6 0xb0a0ffc3070056 0xe541c989a10c5e 0x2940c4842f0142)) (q (w 0x1a42d3806b0f4a 0x32e2142cde30f3a 0xd8429f84230882 0x9fc13642c3800e) (w 0xa16504828485bf 0x25bc00f8013085e 0xcb43cb806b0042 0x3a4669812719b6)))) (q (q (q (w 0x333219bc02b03fe 0x6240508337158e 0x1e5c2d382c3064a 0x1ac010896f065a) (w 0xac077801301d2 0x1a466d8da703fe 0x369c5a48cd3024e 0xc94155406999b6)) (q (w 0x169c161812700d2 0x844b7832d0f2e 0x3bc00980e900d6 0x336c6d381ff0056) (w 0x16d4656406999a6 0xac20c4ccdb19a6 0x159c0298cb9064a 0x624034850d0a22))) (q (q (w 0x4c07780071b4e 0xcb43cb85a701d2 0xac0ff802112de 0x334c093806b19b6) (w 0x1094142405385d6 0x3a400f80130556 0x25bc19687970b4e 0xd64035802b0042)) (q (w 0x336c02989ed190e 0xc4419281ff19a6 0x14fa034cda7061e 0x1e5c2d380690846) (w 0x336c010896f065a 0x7fc6d38c8700d6 0x334c02984ed090a 0xb7c17642b18056)))))) (q (q (q (q (q (w 0x13bc158866315da 0x844b780ef000e 0x14c0358cdb0056 0xac60ff8da719a6) (w 0x29605283250509 0x7c00985b70b5e 0x1ac010896f01d2 0xd64015832d0f2e)) (q (w 0x336c02989ed190e 0xac428c850d03fe 0xbb2142cda719a6 0x10943e980a503ba) (w 0xc9403482ab0cbe 0x7c00980ef000e 0xcb43cb85a701d2 0x1ac015802112de))) (q (q (w 0x14c4f68c8706b2 0x146428681ff19b6 0xa146d38cd30562 0x1f32009c63f0f36) (w 0x15b43d58d4f0f6a 0x6c42a883690ad2 0x1e940c986951b26 0x1e5c13682790f3a)) (q (w 0xcb419582ed040a 0x23fc2d585af0cb6 0xc943b984f50a1a 0x2bfc20781890b4a) (w 0xee418381e50256 0x1ac00980050012 0x4e6d38cdb19a6 0xe1200fc4e70cc5)))) (q (q (q (w 0x863ef8de30582 0x3652015c4451725 0x1e72029c48f08da 0x15d43a44069870a) (w 0x5a40b540a58f1a 0x58464f40ef9b32 0x664000854d0fae 0x2194149829504b2)) (q (w 0x25f46c341618cea 0xdd4005812b00a2 0x1d6c4fd84950182 0xa6c49680011b32) (w 0x5a633f8ac680a3 0x10220d8c49f0a71 0x104c42f416982d2 0x9e607289b483ff))) (q (q (w 0x69202dc19d00b5 0x5de0bb8449104e 0x69624d851f0a85 0x31a142c0e5091d) (w 0x2402240c7889e 0x8de11b8ca6808b 0x3312155ca271919 0x30fc33142b186ca)) (q (w 0x23fc22081f1131a 0x494196884712fa 0x26bc011804f0652 0xb0e0408005076a) (w 0x57464c82bd1a1d 0x154457187da857b 0x2041da89af065a 0x17142e9821e85bf))))) (q (q (q (q (w 0x9ac0c98195036a 0x153c29785a50bbe 0x1ee405e89cb07aa 0x13c09282c305be) (w 0xfbc4238009000a 0x2041da89af065a 0x2041da8c610046 0x211c47f8190836b)) (q (w 0x2409583b50102 0x286c3d241918046 0x141c68a87ae8587 0x4ac0c88d8685bf) (w 0x4bc0f182c28323 0x19c0d7809f022e 0x1984041846b0502 0x18a42e2897d11fe))) (q (q (w 0x15c45c585d31a4a 0x158c1eb81f1043e 0x2b8c2d2877b0ac2 0x211c19482bd0322) (w 0xfbc1fa8c1506b6 0xed4040895b0f42 0x3dc0958125009e 0x6d401180050012)) (q (w 0x19e1da808118c2 0x1e743d8864b0f05 0x11ec31489008103 0x20e3d0835b1912) (w 0x1d2c3d389730f5d 0xc940ec409f8f56 0x1429285f70323 0x10403c8db50012)))) (q (w 0x30720d7c15d00ae 0x54c118833b08d6 0xeac287806909d6 0x15c0208079076a) (w 0x134a020c1af02ba 0x57c24088df0a16 0x1e40d780411a1e 0x4180ae)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1917106),(1,220453289410566),(6,9150666050926625734753),(7,15704932439),(8,995415378846400626),(9,14429347855),(10,72846304000435343800713398),(12,14161666199),(14,118761685377159),(15,9335115471219240435867),(16,968379483202002977),(17,1695927),(18,12886179873),(19,8117553791813754781834),(21,64987621918987124745617555),(22,55616823422429918951276679),(28,1040449725517127830),(29,128102769434758),(31,53199119357155448965939336),(32,8080637788414830272545),(34,106113409409163),(35,7932969232745121374354),(40,127008022642802),(41,74961665952865759953879190),(42,66801084584032741841150098),(43,986402128183541899),(45,93696215596118192817561625),(46,1917075),(49,62871706577759590912499848),(51,120410416210059),(52,105563317993505),(56,34155954825249060334985233),(59,2877773149089082458118),(64,96723363592960381536296992),(65,6937188268709247135724861441974354),(67,7139990065199669933380776849834013),(68,995413179554685074),(69,1139528917520367730),(71,279805581116675472230868787222),(72,8892389116448593272946),(73,65288783350142316842197135),(77,614091105900292572029103235270),(79,111230326070596808081154095),(82,5132066194593862289307869608345714),(83,515043206896254627164032450700),(87,1139543208486166561),(89,56831271426894235342291427456484769871),(90,534854176828936409132123234440),(93,1058466322848080019),(94,8338914727845095194738),(98,1139539363686203574),(99,64986330538815023928729714),(110,1035947225468428422),(113,1035928528602734689),(117,1139514622124163105),(118,139104395567159),(119,8670983145520625279090),(121,9335020892325443477618),(122,626470506330017346576241139827),(124,67707926540712351242518642),(127,127008090284239),(129,1121523315238363340),(130,1121528813870309583),(131,66196068168295132548989075),(134,4462667441651053929332178511077516),(140,56826413324833400894414988),(151,117659959230487),(152,544759510679549847462585991314),(153,123709286916303),(155,1139543211910078497),(156,128654806810711),(157,76171477238713925323776114),(158,76473561115163589048770715),(159,2039994),(161,792358098593123057195991621664),(162,102266997989522),(163,15975389310328519385120),(166,5132046387853694033956232042569760),(167,8670956121169920614514),(172,626470506330044367624853905523),(175,85772108693537),(176,127247965455200005283831830),(177,85772108308513),(178,72845455256526777952116872),(179,1121523865665241272),(180,9335137998015014060238),(181,8670960626972531286130),(182,123155504037921),(183,911198830801286066893874798640),(184,76473745654660274002067534),(185,542281211494560396289652293646),(186,76473745609623726764548210),(187,123708950945945),(188,869295894763380881),(190,139103321989277),(191,869298093518168209),(194,1013428676904624273),(196,139101979623539),(199,139103053553821),(200,2064577),(205,581898015011997952937150177394),(207,66498041229166870657138828),(208,626464461073684928479320195186),(209,279803768576604373966018437152),(210,1139534415212970144),(211,8671010155020405497970),(213,56825306493165181198278796),(214,9335174024612942643314),(215,8265127747150062641185),(216,12987052816778589241376),(217,9335065932719696273441),(219,1121523315909517519),(220,968390482009923719),(221,9335156003616356540603),(222,127006882013353),(224,1139531116342124698),(228,71032915266509249380204658),(229,9335174030110500429938),(230,6774587279018832520536411041497158),(231,9335110967620418527346),(232,9335137998014946959561),(234,1085496716705276043),(236,2064570),(239,9335137998015349612658),(240,7626800098753644282063944331755574),(241,1117015863091470423),(244,626472924366164547869290889416),(248,1067469673812541582),(250,76473192207307014848250063),(251,76473450479738993235148974),(252,1117015867252736089),(255,1058462474557333643),(256,1121528813870252205),(257,9335174030110165229682),(258,1139532212229529633),(259,1085496716772851885),(260,1117015867454496920),(262,127558852329543),(263,11142342363015744405542),(266,1080981022584717456),(267,69823804979453883109982376),(268,123323420671523352985853984),(269,626470506182407361891413753970),(270,9187577556224219463794),(274,136349642924089),(276,75264635318065312367788238),(279,279803768724034196522601160718),(281,123155772538913),(283,8154442781860782784658),(284,1040453024387555530),(285,9335038905077034336289),(286,9335065914028267380889),(287,132503232192687),(290,1085497266796888209),(291,34156139369243294849949728),(293,127243907144476693860114454),(297,1080969475833340078),(299,121510666363086),(302,307045703770685282121968705580),(304,15705006261),(305,4564077006535383658608659358941318),(306,626464157735231702525732356240),(307,8486475169637500330190),(308,102816350888050),(310,819754100241612915),(311,837769598262722675),(313,1139543211977171104),(314,455612715245090992391564951686),(315,2454453846526542553223684694417430),(316,8154429269961918849171),(317,1013430325232271517),(319,139102986346675),(321,7969808679346279465096),(322,972895731106128019),(323,121508719665298),(325,108208048433061136637419590),(332,8080281956762583310425),(333,15772475506),(334,75264524660120517112094834),(335,75264524660127114651353202),(336,34155991682703462462791694),(337,896308694488260742),(341,9335174030109829619916),(344,8523332624589249691787),(345,888878731603387024313852297264),(348,1121520013012082833),(349,55315034689386229911437448),(351,5030631862445970836595770831593519),(352,123709487816849),(355,9187491972433707212945),(358,123709890822259),(362,9150449855604658192552),(367,614085966415816465603772252192),(368,9335174026812032729202),(377,34156139369243293977493518),(378,1139543212648005808),(379,1139531664957284466),(380,1842040971433844776),(381,108208011521560239842902054),(382,747805852612901954708832616486),(384,1058458625931436205),(387,1523827),(399,68623768606604394096035635098511138895),(409,1581171),(410,7627097171416228316218063256559649),(420,8523382168583667310797),(421,596757829619378413292138127536),(423,18943588268311194510422012578471608343),(424,12618608887587232473170),(430,3579060206902842753046),(438,123158188392481),(443,119310904819827),(444,981902925864427635),(447,972895730905194647),(448,1139547610761625714),(449,8670987648569691291822),(451,1139547609688113266),(454,995414828620832910),(462,11806461178467179749408),(465,67707963330605608711839777),(466,1837521980254421017),(468,1139539912234213546),(471,10994750418568285085706),(472,79170139185167),(477,76473708761182572748939379),(480,1139547609419292786),(481,1916979),(482,13245271208861257801798),(484,61147003124512628533347499552801423432),(485,1139531665762771132),(487,121509928083591),(488,37783101264002722077868049),(489,111611974123661),(495,119859720986781),(498,5132063720829809704225343093735539),(500,1139539913106628796),(508,1020135437826175645975857856537),(509,76473450479738444485828722),(510,9150620967646654177296),(514,1589814654229069838),(515,12987624843750588809241),(517,13577312604388260847633),(518,1017931725836279922),(519,1139531115805499549),(520,139104395862189),(521,116562259992721),(522,1013428127551463581),(528,981886983751221391),(529,123709286916241),(530,132505379938449),(531,1139547610761617589),(532,13577312604387052888081),(533,1657439569421631592),(539,12987016787981905813536),(542,8117553796211801292946),(545,118211795902578),(547,120410819158130),(548,1013428677307007133),(549,1139547608681250930),(551,118211661160562),(552,120410684416114),(554,963886882650996851),(557,4464630027627306311705),(560,9335174018562608398450),(561,6957173539756478022558477596229657),(568,12618117929805699014681),(569,12987503185538090393632),(571,73752592536779443454320793),(572,75264635128894884081246356),(582,7969961829224621981831),(589,1013428127618662560),(593,65288783476248604570755208),(596,1504311682318065678),(597,139102785249468),(602,136903762043084),(607,13577312604387119996975),(610,136904298930380),(611,132506251927705),(619,1117015867454570648),(621,1013430876330262673),(632,1013431426891849943),(635,1008925627905581208),(636,8301971694052447485985),(637,9335174029561348718773),(638,8670938105125499658439),(639,67707963330606158870315041),(641,7626800101776549316084055187292256),(643,136352328237113),(649,8302030246898474532978),(653,8486470661086043594866),(654,9187491980133442781341),(658,67707483715237151939543073),(660,41875225666782005104206695762565955729),(662,1121528814205796521),(664,114363102060679),(669,1139534415279685789),(670,76473708761182572614697112),(678,129208120270962),(680,15436898419),(681,1139547609620979900),(682,1544801199621603384),(683,13873068562588793446456),(684,9187564045424532250829),(686,1139527816330846322),(693,1139540462795399282),(696,1058466323519627468),(699,118211527385238),(700,41210936217157393979016444960349552672),(709,9187428918740993122419),(714,74962256289213461229142160),(723,113259361722383),(729,986406525491798130),(732,123708950913169),(736,131951059542065),(737,9298244509318241714380),(743,139104932995244),(751,121510330515570),(752,130568453148416927244681254),(754,64986551913254707258335368),(756,299615645461810701747874029590),(757,134705409843314),(758,134705409581170),(759,134704335839346),(760,124808731189362),(761,1139547610090717298),(762,11843354666614263267366),(764,1099002567986659442),(765,64987289796530653948436616),(768,1017933926738837618),(769,74962256289190369471160367),(770,136905641074802),(771,123709756219537),(772,139104664330354),(773,139104664068210),(774,1139539913039519931),(776,76473745627647470988599449),(778,9335169523759611019379),(779,1117027411990839411),(782,76473192207307015183794383),(787,41210936217151951820151936521968410656),(789,76473745564587181741637746),(800,1139531664151781490),(803,14610379815411035881530),(807,12618036865563303231567),(810,990912327095312498),(812,5131994359914411147643331310567456),(818,1139534415481421978),(819,1589895470011703334),(820,218254266155014),(821,164380478373928),(822,34456525915544702910005266),(823,222652312666118),(824,224851335921670),(825,224853617901608),(827,279807093454649707523289243680),(828,26297162157928486757777430),(829,3547439),(830,9335133493863415980146),(832,1013430326641533073),(833,581900130225930512271197724686),(835,8080637785666051260531),(836,3514649),(838,1139547609016713330),(839,626472924366146531271154008233),(844,3252579),(847,2629935),(849,34154552733070276633559054),(852,981902930294153331),(856,3383607),(857,120407060603014),(860,1085491215993086097),(861,810740302440702093),(867,3547457),(868,1139543211977072800),(870,2908499),(871,842271545871089778),(872,986406529451376754),(873,8855486620552029077654),(874,12987516696336368525344),(875,1139540463198052466),(876,9335133493865563725938),(877,8486488679886492393677),(878,9335169523761758765171),(879,1139534964968824946),(881,3481935),(882,3514703),(884,986407080079966322),(885,9335070435223637811314),(886,9335174018015335997554),(887,3383639),(888,3449175),(890,3514711),(893,9335110967620351402099),(895,986399381619105906),(897,3023201),(900,124259378307186),(901,9298276030114096889970),(903,195164521971718),(905,990912325082046578),(909,972895731106144394),(912,1121520564580032626),(915,9335038901779036323954),(916,1139543211977146528),(917,1139547610090455154),(919,986407080079450226),(920,1099002568590942322),(923,36574286124867380379582496),(924,1445717610041311280),(927,132504104632497),(928,118211594018951),(929,1139534962686836850),(930,3383631),(931,626472622134709627167352127603),(932,1139547610493157490),(934,1080969473349263407),(936,1121511768487010418),(937,76473708761182573486997692),(938,34155991687204313848209440),(939,9335174027361318928498),(940,986406529921523826),(941,986406526230118514),(942,76473708761179823500034248),(943,1080987069696835665),(944,1139534963089514610),(946,9187564045424129376432),(950,76473708689116178658041971),(952,1139547609687883890),(953,1058466322848104590),(954,9335174000970690699378),(956,9335174026812368273522),(957,1058472919582457970),(959,113647623771502378138214455),(962,581901340000777810079152406642),(963,623994324019964650324212531314),(964,5132066196407619980652129329676442),(967,9335169526510470668403),(968,8302003222002040750194),(969,4482848325663525781442146834940040),(982,1121515066619011186),(985,12323339334091253866566),(988,990912328974811250),(990,9335174026808475754610),(991,13872496542763753201720),(992,69823546729544850863652978),(994,1042382087290659613793833115686),(995,9187537010630480781426),(1000,1139547610493419634),(1004,4685783854137226491796772124737650),(1005,15704998003),(1006,9039895508444775866482),(1007,123158188458017),(1009,1135043461982658675),(1010,1139531116543623282),(1011,1121520566325100658),(1012,9335174016363585175666),(1013,8302021239695461113970),(1017,1013426478284095623),(1019,131954280636463),(1020,108202698242195238399959087),(1022,986407080079573106),(1023,950359589014364275),(1025,9335106467318923386994),(1026,1139540460714762354),(1031,594279228978066643760893263987),(1032,70730241089747271422132338),(1033,13577884625315765780528),(1036,7416487435122425118868),(1037,544759510679549847462585925770),(1039,9335169526511208628397),(1041,123709554925713),(1042,8302030246898272804978),(1045,8670960626971792859293),(1046,34155991763778153507848224),(1047,9335151500564605853842),(1050,1139544861915750605),(1052,113643491624268673533354039),(1058,14832836817),(1062,3383655),(1063,2941249),(1064,9150621011627119288416),(1065,9150621011629736509529),(1066,69518842983037269615321177),(1067,36573843362457421347078166),(1069,1058459725644046478),(1074,3449209),(1076,299616552525263421529146122272),(1080,9335174030111171772494),(1081,119311441690777),(1082,3383599),(1085,13872496542763753201752),(1087,1058466873409683663),(1088,74961702814824861019668632),(1089,36573843430029008950460454),(1092,3481959),(1096,119311240405195),(1097,977397681265098894),(1098,1139544862318485724),(1100,11142297321521979711530),(1103,3023151),(1104,11806425149669892284448),(1105,8634062628076712550547),(1106,1786042),(1110,11437526296992653131814),(1112,76473708761182573151494313),(1115,1139543212648366288),(1119,1013430877135569050),(1122,1139543212648317130),(1123,106115288629401),(1124,1581102),(1126,3514721),(1127,2892097),(1128,1445708812874547232),(1129,76473450479738993033724076),(1132,102814874558598),(1133,16913219770),(1134,1085494517749383337),(1135,1013431426891784399),(1136,1139534415280070816),(1137,1040449725382910154),(1140,1139531116141191322),(1141,7121285482350571135129),(1143,11806997106822568337440),(1144,36574286156372784414244886),(1145,1445722008624758840),(1147,19647073926779507122053142),(1151,139103053766856),(1152,136345952133207),(1153,2892119),(1156,869298644347756697),(1158,100949475365906288218857486),(1162,19647258394225192422604814),(1163,1139547609688113333),(1169,990912328639283339),(1171,8671005660219421343883),(1174,1917146),(1176,9150670557827942449320),(1177,132505715417264),(1178,3481969),(1179,1085484072322023622),(1182,11806208971939372072977),(1185,8080646800016091431062),(1186,7084382987553988771984),(1188,113809252556943),(1190,65289669010057027776749704),(1191,98967926169768),(1193,6125438744705404038538038238920710),(1195,1053963273782313099),(1196,19647258394225192691040270),(1197,8486466158039661658246),(1200,1116998272919207993),(1201,132505379938511),(1203,13872496542762075086873),(1204,13208332681418425950255),(1207,1058466322848465038),(1211,1139543212648317098),(1214,1139531116342493384),(1216,986406529451647123),(1218,1445686270402904086),(1220,7933045819780329840787),(1222,139104060407989),(1224,851282596369686674),(1225,1085481323139809415),(1226,139102985756733),(1230,1085491220020134095),(1231,1058466323049865370),(1236,1013428127551529110),(1238,3449191),(1244,968388282987135177),(1245,9150670557827942711496),(1246,1139543211641249949),(1247,123709622509772),(1248,7084401006900703273116),(1249,968389382498336903),(1250,132506252378321),(1253,123709890977992),(1254,139104395559032),(1255,9187577558973267247304),(1256,1085491219147604166),(1261,123709555318944),(1262,9150598488137598763160),(1263,123709823721632),(1270,1139539913039519898),(1271,1013431426757615773),(1272,1058466322915647686),(1274,1139544861244612796),(1275,458071970269077539887304269856),(1276,136905573990569),(1277,118211594494102),(1278,36572404367797585294180384),(1279,4316799350066922192914),(1281,120410617782426),(1282,851278746333962378),(1283,1013430876196315281),(1284,127007620407462),(1285,8634067138824709456076),(1287,11806479192865420607517),(1292,9335137998014544224463),(1293,29319698144468883111936022),(1294,123709622419609),(1296,114363102093451),(1297,1139539913509396685),(1298,75264524574524632911257745),(1300,13577312604388730871887),(1301,102816485367922),(1303,8670987639222433071242),(1304,55616491349509745386070151),(1307,990912328102273181),(1309,118761685926023),(1310,114363102478471),(1311,968389382498762887),(1312,85768417058849),(1314,8486466158589753508040),(1317,37481017459623294560436276),(1318,13208413754460270772294),(1319,542278793642921171429886263318),(1320,995394484165582994),(1323,1058466323049701515),(1324,76171182131344440615600298),(1328,8671005660219488985293),(1329,1058469622188753101),(1332,9335110967620082966728),(1335,1121530461929537689),(1338,139100906021032),(1341,8670983144970466771151),(1343,1139544861982859464),(1344,100949475365906288218857546),(1348,96718234826095207838384153),(1350,124259109585010),(1351,70730683825120790760251596),(1352,8634058125577939419334),(1353,9335151511563212128460),(1354,13577312604388730609711),(1356,123708816728209),(1358,1445722007819452472),(1359,299615645461891771489036132384),(1360,596758433233301074223644999712),(1361,5132046386646391757549858316468368),(1363,1950094376806318112),(1364,34156139369251542462447686),(1365,1139531116543705242),(1368,12618009843415447429145),(1369,91819019985034),(1371,8892393606853006991505),(1373,106115557032093),(1375,76473745650166570851860680),(1376,123708548259985),(1377,34155991687204313848217632),(1379,1139543212648267957),(1380,1085495068646301872),(1382,29319845722916825407553565),(1383,1058466873409683595),(1384,139103053611165),(1385,126457662332999),(1386,132503232192657),(1391,132506990485703),(1393,1058470171944542347),(1396,7564079388915934544008),(1399,118210990121095),(1400,968389381894381703),(1402,65289410679054060817121415),(1403,65289410557456870878118033),(1408,1504313881341321230),(1409,127008761258150),(1410,1139540462862295195),(1411,8302021239699354034383),(1412,72844864978737964850053272),(1414,9335137998014275797193),(1415,1139543212648243401),(1418,118207768879242),(1419,1396198901371297842),(1422,1892477),(1423,4464580488031405129753),(1427,139103321661585),(1428,121510733349021),(1429,12987016787981637378080),(1433,136903761952921),(1434,8265136759850902552728),(1436,103916265439409),(1437,1139543212648169641),(1438,136901614207129),(1439,19647258430254539801411598),(1440,1121523865061171353),(1442,1139540462862344349),(1444,1139539913106481325),(1445,121510397894811),(1446,1139547609687875765),(1448,819738705199775883),(1453,75263602025646816876478609),(1454,995409880751382726),(1455,7084346957107501006992),(1456,1058466322848489614),(1457,9187460452737296728210),(1460,8302021240799134081227),(1465,130306826453197),(1468,986403230916870298),(1470,1044962122311327951),(1471,8486479672687237652682),(1475,1139547611365736648),(1476,1139544861915488429),(1477,1103511116020621519),(1478,986399382491603098),(1480,255041945181199821217651351566),(1482,139101174472872),(1487,121510599155912),(1492,2064602),(1495,1058460275534569670),(1496,76171514199766512648708300),(1498,1139543212648243404),(1499,1121528812326559913),(1500,13577884581332616077360),(1501,9335137998015349399721),(1504,8117414157133615882380),(1508,138553499271261),(1514,9187518998980616093849),(1523,1139539913509134509),(1525,1085491220020134100),(1530,11806425149670160719904),(1535,12618009843414642122777),(1536,85771571175457),(1542,123709890822301),(1543,279794095952431733781381193750),(1547,981904030141407378),(1552,127243907148985244444270679),(1553,129207784546474),(1556,76473081472792229632860314),(1557,1531950),(1558,85771571437601),(1561,1139531116342476954),(1564,1085481323207401670),(1565,7969961829223347151000),(1572,8265082710607321956496),(1573,9150688561780017922200),(1578,8523413684433464967302),(1581,1040450824827379878),(1583,1040455773166624934),(1585,1040449725651321031),(1587,1058470171944542378),(1588,76473561110659443088392348),(1590,72543814313632103021019278),(1591,19647258394225192691089440),(1592,128107534688406),(1593,279794095989347741577211330592),(1594,1135039063399170237),(1597,129206173147179),(1599,8486511180284925698087),(1602,12987052816778924843040),(1603,1139531116678127770),(1604,1049465171377447046),(1605,1035947225669755014),(1607,1824026575072108616),(1608,62871706577752443885592712),(1610,12987070831177165439005),(1611,1085496717980688557),(1612,123158188490785),(1613,1058466322915647623),(1614,1085496716705767594),(1615,134155586650226),(1619,995415378779332754),(1620,65289410570967669760229511),(1628,7969961829223346929810),(1629,129755929460842),(1631,1139547610761887858),(1633,1085496717511073962),(1634,936862535235518603),(1636,15101305032),(1637,13577348635934797389872),(1640,65289410719586457463455889),(1641,1785971),(1645,1917043),(1646,1916987),(1647,1117024664621359272),(1648,2064443),(1649,1139544862318485692),(1650,134155586912370),(1652,1523837),(1653,1013428677307007121),(1655,8486515704233438339277),(1658,76473450479741741410156716),(1660,1013428676837245085),(1663,932355633516232839),(1664,1013430876934668495),(1666,36574175471421784959868953),(1671,105563586428961),(1672,105565331071033),(1673,1121520016233332893),(1678,1139543212648169648),(1680,9335174027912148689113),(1686,1085497268072161425),(1690,108202661326189092844003375),(1691,134154512908402),(1693,1121515067961442473),(1695,1121528813870096557),(1697,75264635291046463315312792),(1698,119859250946183),(1699,9335110971468507898056),(1701,1139543211641364653),(1703,279807093454708262015361998880),(1705,279803768724178326555694850080),(1706,139104933027954),(1707,1139547609419415666),(1708,131955220553809),(1709,37783396393906147640672288),(1712,9187564034979037544632),(1714,1139543212647948381),(1715,65288783476248604570755222),(1716,62870046285209169762017416),(1717,8892389092256384262289),(1719,126447528566823),(1722,1121530463137374361),(1727,1917114),(1730,106691651544554202632413198),(1731,16913350842),(1732,2064618),(1737,1058470170803527819),(1738,74961665925842512922214550),(1740,120410953375858),(1743,34155991763778151293124625),(1744,7121285486749087408281),(1746,8671010166567827783815),(1747,2064499),(1748,136349643120727),(1749,1058466322915647559),(1750,534854175943384603354314457224),(1753,1139534415481405600),(1754,123155772473377),(1762,1058466873409659027),(1769,65289927079803932852248712),(1770,1139543212648112304),(1771,7084401006900166336668),(1776,96723215973969593341706272),(1777,105563586494497),(1779,2292152473388800892537029227970585),(1783,8670879544034477555811)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568379 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19c4e588df0561 0x237c28584f8836b 0x2c1c2a1421f8a1e 0x1040d7821f09d6) (w 0x15c03c83b502ba 0x6be1da84ee8083 0x133426589d10c05 0x362206ec7a101ba)) (q (w 0x6bc28688df13e2 0x1e1c63a82ec843f 0x12c6c481d90b4a 0x142422a850d0a16) (w 0x6bc1da80570012 0xbb414388188463 0xd1c0c38331128a 0x2b2457182070be2))) (q (q (w 0x87c1c782310b86 0xed422a80dd0a8a 0x12c03c80670f2e 0x142446f89cb0a1e) (w 0x6bc0da850d0a16 0x8c002800901ee 0x26e41da84f300ae 0xed40d789cb11be)) (q (w 0x15445718cda81bb 0x13bc11c83b50da2 0x293c3d241af876a 0x36b409781e3036b) (w 0x322464583910fa2 0x1e8406e80411852 0x1a1c011800501ee 0x13cc23381af0012)))) (q (q (q (w 0xed4277851911fe 0x1e9c0ce822e81ef 0x78e3cc87ab0e96 0x3dc49b87d90f4a) (w 0x1e5c28c83250316 0x15c03c806b00ce 0x1a1c01180dd0082 0x119c27a81af0012)) (q (w 0x35fc1da84f309de 0x1bd404140f79b12 0x24dc1ad855f0e2e 0x1e943d381e3033a) (w 0xf6c2b887970f32 0x16943bd85490bd6 0x13d423380f715c6 0x13cc27786870876))) (q (q (w 0x12c02080dd035e 0x1402b806b00f2 0x19c01183b50012 0x1ee428881d88083) (w 0x1694493855103e2 0x12402783b515c6 0x2f2025c0410256 0xed4002895b0fb6)) (q (w 0x10409580490046 0xc1a024c04b0a9e 0x35fa025c0410256 0x4ac027804b0ef6) (w 0x1061da80410092 0x1260208dc50015 0x2f2025cd9909d9 0xa4574404f881a))))) (q (q (q (q (w 0x19e61c8a4480af 0x1b4a03cc50d158d 0x122041c7d10782 0x93446e40dd9936) (w 0x3a4014828281ef 0x1ee42cc80bc8317 0x198c19288a51afe 0xc9c1998163031e)) (q (w 0xc6c0ec41918322 0x1e940b18191060a 0x332450341638582 0x33220c8c4b9137e) (w 0x6160c88541030a 0x58e0ae81630466 0x148428786a90935 0x10540ae8825181a))) (q (q (w 0x6460b1816d02be 0x369c31b87b90f45 0x26fc1e6817d0f62 0x5b40c885410a86) (w 0x57e0ae816302be 0x12420b1c0450015 0xe5c6e9880f008e 0x131c60688250716)) (q (w 0x15042878545082a 0x6cc6d3416d897a 0x57c0b684bd0a82 0x64c131416d82ba) (w 0xc9c192814504d6 0x39407484750bbe 0x150428987910266 0x5b40a2c4bd0a8a)))) (q (q (q (w 0x5740c2815d02be 0xf345bc88da82db 0x52408684c110e6 0x44c0a0811b050e) (w 0x23ac18d85e5008e 0x9240bf80310596 0xd62086c15d02be 0x28405480610aee)) (q (w 0x4c4069810b0202 0x43c00e4101869a 0x50602f800b02b6 0x2aea0a4c6bb02ad) (w 0x4340cb4185821a 0x5740c2834d058a 0x2ca40a0419182be 0x2c0148aef007e))) (q (q (w 0x42c2bb80aa807f 0x4940ab81511652 0x64402f803f008a 0x5740c2834d02be) (w 0x41c2608cd0807f 0x61401f80e5019a 0x123a01fc15d02be 0x6ac3c980c30222)) (q (w 0x3340cb805f1036 0x29a0a0c00901ca 0x104c03085290842 0x119c11b835915a2) (w 0x4c4247849315ee 0x4444228c90814f 0x29e09880a710e6 0x52c11b84130155)))))) (q (q (q (q (q (w 0x40421081488263 0x43c085848f0262 0xb140a080a701a6 0xb140a08047069a) (w 0x5740af816d069a 0x43455d803f021a 0x3a4518403f864a 0x1f8c1c68010814f)) (q (w 0x54429380c1051a 0x130c43981071782 0xcc04a8099013a 0x34407285e5022e) (w 0x21145108010812b 0x9bc3f1828c8133 0x13040928ad10132 0x45c0a8815b0986))) (q (q (w 0x254005804500b2 0xc9c16280d1014e 0x5740af8325032e 0x2aec01f8243021a) (w 0x12ac031403f821a 0x10f2022c8730222 0x1ff41b480e511fe 0x1e9a031cd990dd2)) (q (w 0x18c1ad80d70bd2 0x18fc45286e90ffa 0xa9c31c87b1008a 0xb3c3d783270f32) (w 0xca43cb8243069a 0x65c0ae83250f36 0x11601f815f02fe 0x1143d580af03b1)))) (q (q (q (w 0x1e640bf8197064a 0xcfc022c15f064e 0xc6418181d880c7 0x33c4c84095808a) (w 0x26605a811d0116 0x22946bf8d9914d1 0xc9c04c84c110e6 0x65c19283230062)) (q (w 0x254022803f02ba 0xfe199815f00c6 0x1164698bbb0aa1 0x16ac14d8ccb0f4d) (w 0x18e18a88050cfa 0xcc69b827d0239 0x130430588ff1b32 0xc1c45282f711fe))) (q (q (w 0xfc162815d03b2 0x58a01fc32502be 0x4dc132409581ca 0x64c12a832503b2) (w 0xc4c1a680d1032a 0xb140b6803f1b6a 0x266194815d02be 0x3a4463802d032d)) (q (w 0x36d404a815e805b 0x36d204ac16d007e 0xc946a2409d9212 0x44c0e3834c815f) (w 0xa8c4c440b58596 0x2d40cb80650bf6 0x2bc04a800b0186 0x5740aa815b0086))))) (q (q (q (q (w 0x5b401f8db502be 0xfc6da83df0132 0x1acc6da404382da 0x67c1e98b8c815f) (w 0x9d40898035015e 0xc5c0168095013a 0xfc6da815f02ba 0xd6021809902da)) (q (w 0xbc00b894306b1 0xb40328873022a 0x5540ad80af01d2 0x57c0ae8043006a) (w 0x2640b6803f1b6a 0x13040748ca8805b 0xd61c88492805f 0x13040178095022a))) (q (q (w 0x36d40af815d1652 0x10e016816d007e 0x236a01ac4c10069 0x2b4416581c71b42) (w 0x36d40af8035006e 0x10c016816d007e 0x28840424035812a 0x2e7c422832918da)) (q (w 0x21cc1ee81510982 0x2746da802d022a 0xfc04a80350226 0x95c0ae815f02da) (w 0xf6c42280430bba 0xd4016811510e6 0xde0af815d012a 0xb2c01b85d919bd)))) (q (q (q (w 0xf6c4228113059e 0x57401a811510e6 0xd14016815f012a 0x57404a80350226) (w 0x21cc249403582be 0x95c0748371079e 0x57c0168043006a 0xd61928ce8805b)) (q (w 0x46c24980170075 0x130c1678b41008e 0x57c01680cd02ba 0x5e0b6803f1b6a) (w 0xde0af80e90129 0x22941f488730ff9 0x63c33086170002 0x9ac01b801701a6))) (q (q (w 0xb40668327064a 0x1ec46da831b0132 0x57c0b6803f006a 0x2a41ec80a0802f) (w 0xd622584b4805b 0x12f401bc2c100d1 0xee00b80250e5e 0x1f7c1b6805710e5)) (q (w 0x5c0ae87b90076 0x1f7a01dc5b30e5e 0xec4f78b290982 0xee00b80250e5e) (w 0x1f7c64c8aef1651 0x13c42a2403f802e 0x150a01fc15d007e 0xea021c03f02ba))))))) (q (q (q (q (q (q (w 0x10c64c8127060e 0xc446c44047802e 0xc1c00b8c991056 0x21cc030804702ae) (w 0x326401f803b02ba 0x5c02187df06da 0x2ac59c81568077 0x65c1b5894c807f)) (q (w 0x11e030805f06b2 0x11c02bc01d0145 0x62c08a811b01a6 0xdb407480290076) (w 0x57402187df1932 0xa402b403b802e 0x15141b6404382ba 0x10e00b815d0086))) (q (q (w 0x10c02bc5450fbd 0x15a021c01702ba 0xba02bc01702ba 0xbe2a38c0d0296) (w 0x46c08a80d3008d 0xbc1b680290316 0x574021805701d2 0x151464c402f802e)) (q (w 0xbe00b815d005e 0xaec05382d502b5 0x594126819701a2 0xa405584c301d2) (w 0x3264439806102ba 0x5c01784bd06da 0x17c46118d7e8087 0xfc0fe82a503ce)))) (q (q (q (w 0x1419581351036 0x2ac129801b000e 0x1840ae80a300f6 0x1a8200dc36d1932) (w 0x6743ce82130f8a 0x1e9a01fc06b0ade 0x6c3cc803f00a2 0xde402a80430f56)) (q (w 0x3a401d80070e82 0x2ac11084c30f5e 0x28c03e807b0f2e 0x21cc030815d0052) (w 0x12f400b836d1932 0xdc6f1401b805e 0x6c01bc7df005f 0x12f467c401b802e))) (q (q (w 0x574034836d1a1e 0xee00d8397002e 0xa43ef82c11bc5 0xba01dc0170076) (w 0x8dc246402f802e 0x4cc2a0850f181a 0x45400d800701a6 0x57401784bd01d2)) (q (w 0x29442a0403f8076 0x12f41418115007e 0x1c0ae802f01d2 0x18d465d402f8076) (w 0xf5c57486630f62 0x7140cb81fd129e 0xd64016818b0236 0x454069801d15de))))) (q (q (q (q (w 0x32643ef803b01d2 0x57400b836d0036 0x28ec1ac8055005e 0x34c209800715de) (w 0xec0ae80e9022a 0xbc1b68c990fbe 0x236a016c01b002e 0x2114241865d09d2)) (q (w 0x12dc43983d71122 0x6c01787df005a 0x2bc43ef403b802e 0x236a01fc017005e) (w 0xfc32e83071b32 0x21cc1eb88450076 0x5c00d87df005a 0x1ee4452403b805e))) (q (q (w 0x211401d82890c2e 0xb425b88910986 0x5c00d802f0fbe 0xfe1888ba88077) (w 0x211464c803b146e 0x1f7c01684b71122 0xee00b801b005e 0x22443318a371751)) (q (w 0x211401d84b707ae 0xb464c801b10e6 0x10e00b802f0fbe 0x10c40d83070f71) (w 0x21cc44883d90076 0x32640168845096e 0x1400d802f0fbe 0x1ec2002c01702ba)))) (q (q (q (w 0x326422681210476 0x27ec1ac401b802e 0x443548c0c805b 0xbe4df84490a82) (w 0x1e7201dc4c3070d 0xdfc4d44043802e 0xde00b8036808f 0x1563cb832f0f31)) (q (w 0x5aa02bc0e50a35 0x14ec46d8d870a1e 0x12f400b815d004a 0x53c0054037806e) (w 0x18e4321801b0f52 0x9401b879b114a 0x6e0028017060e 0xcc3ac804d1ad1))) (q (q (w 0x280c13c8b290016 0x49c6cc804b0da2 0x32643ef800502ba 0xde00d801706da) (w 0x7fc02c801102ad 0x12e00d815d0246 0x1b3c08f80cd018d 0x1f7c00d80050016)) (q (w 0x12a026c0171932 0x326401b804d007e 0xfe00b836d0036 0xc341db81d514b1) (w 0x3cc1d181510022 0x5740f2803f01a6 0x6c09180370fbe 0xdb464c804d00b2)))))) (q (q (q (q (q (w 0xde01b892d002e 0xfe068830902a1 0xcac025c26d05d9 0x2c09181db009b) (w 0x65402f830d0232 0x1f7c00d800502ba 0xdc00b836d1932 0x6c01f804c80bf)) (q (w 0xc446d3404d82ba 0x48c0048037009a 0x6c00b87df1932 0x240f28cda8013) (w 0x1e4a004c0370036 0x65c01885e5038a 0x394066803f02a6 0x574004800b023e))) (q (q (w 0x32643ef801b000a 0x2602f801706da 0xd640cb825f0055 0x3940668af70062) (w 0x2c43985fb023e 0x17c004805900c2 0x5743ef8c9906da 0x1600d8005002e)) (q (w 0x5dc25e8ceb1a1d 0x1400b815d0042 0x2b0416640098086 0x15142a085131a1e) (w 0x5c0218021097a 0x26004800502ba 0x276c004827b005d 0x57401084bd0a8a)))) (q (q (q (w 0x10c002801b002e 0x262da8cbe800b 0x321200bc3c9086d 0x35c028401b89ea) (w 0xe241e38a4a8043 0x259c31180cb0192 0x3f429c8535192a 0x1a24466873501f6)) (q (w 0x96414986b70d62 0x12c415a800119b6 0x1f442c088fe8057 0xfd4550402f870e) (w 0xde1a78a1a8063 0x5a201fc64d0e6d 0x111c3f340438a9a 0x17e1648d66809b))) (q (q (w 0x338a032c6bf0285 0x201a03dc60b063a 0x1d5a04ac437190a 0x2662688b330b6a) (w 0x8e204ec70f0a95 0x3fc0ac8b0f173e 0x26f432081968143 0x2a65ae8a90814f)) (q (w 0x2ae1fb85010a6d 0x19cc057c3a50431 0x33d205ac0ab056e 0x30647f8ac715aa) (w 0x30e50c88ff01b9 0x31e1ce81610d81 0x13bc0138b8b0279 0xecc28688e11a02))))) (q (q (q (q (w 0x146467040c98082 0x10641f540cb9932 0x25441e40cf86ca 0x255c0054095990a) (w 0x1d6410d801481a3 0x105c00a40d386d2 0x13c43e0401586ca 0x1ee2072c5090a16)) (q (w 0x3fc07280f396d2 0x5dc26d806881cb 0x16ac21540fb82ba 0x3262b880c881fb) (w 0x1d4c4e0881f0641 0x14fa03cc1d100f2 0x17f424b865d01fa 0x219449a87bf0c46))) (q (q (w 0x15bc19c86c10d86 0x40645883fa81fb 0x5ec21189df1101 0x41e2918b270582) (w 0x225433185eb03ed 0x2a7419c410b8b5e 0x24d44668016821b 0x1b0c36284a7095a)) (q (w 0xffc2b7839d021a 0x26c1b1875c802f 0x26e2a786df12c6 0xbd4498814d1bad) (w 0x43607685af0482 0x43e2d78b0d1375 0x2c30489930eb9 0x1434077411199ca)))) (q (q (q (w 0x312408584e881df 0x347412288ff138a 0x42e2d7856b1baa 0x5aa07cc0f9021d) (w 0x2cac21b849709ea 0x13d41fa80dc8227 0x32206ecc850362 0x1b5c5f540c999de)) (q (w 0x3e66cc80f8822b 0x30c50c8adf00cd 0x19e1d981cf0b5e 0x45e6cc89fb0f09) (w 0xd6c526807f1bdd 0x109208cc3eb07de 0x46e2d78b3b0ad6 0x1c8c32e85fd0669))) (q (q (w 0x1b843a285ab10ca 0x288a08ec3e31552 0x47208fc8350bd6 0x15bc1af84e90742) (w 0xfd43d7879f088e 0x5746d981070f56 0x9428780050f42 0x1c9418f8c20823b)) (q (w 0x298a090c49f0e46 0x8d419e411f823e 0xee008803a8247 0xe1a091c2ad0245) (w 0xbca092c009096a 0x4c61168959132a 0x36646aa86ed0451 0x3160628d86826b)))))))) (q (q (q (q (q (q (q (w 0x123c249844118c5 0x5060d48196827b 0x8120a4c60514dd 0x14645a2414b8a32) (w 0x1064223897c829f 0x1bf442681190826 0x46602083b301ba 0x25bc1ac819b06f5)) (q (w 0x1554238415196c2 0x28142cc85f882a7 0x29fc223892309d2 0x277c62584d913ea) (w 0x14344ee88bf0a82 0x16bc29e811482af 0x33bc2b841158a1a 0x11442a88a2e82b3))) (q (q (w 0x267c3b9894900fe 0x65a03fc0410766 0x9243d787ab00c6 0xd343ba8221049e) (w 0x2322031c31b02f2 0x127c2b7874b1b3e 0x19c3d087ab0232 0xc1c14d81cf0f4e)) (q (w 0x1e9409f8d7f0f5e 0x1ee2033c1d9114a 0x4661a483a707aa 0x30c2d78adf13e1) (w 0xd7c0e640c39432 0x127424c83ff086e 0x57e226828482b7 0x2f608986670179)))) (q (q (q (w 0x1e84569849f006d 0x1e7c3cd856f017a 0x1eac14d87a7064e 0x4fc3d740bd9ab2) (w 0xa6c3d3819d017a 0x201205ec7a5114a 0x16bc085873f0682 0x2f445281d90652)) (q (w 0x19c1838d7f1192 0x214a033c3270f32 0xda05ec49701fe 0xd0c17a403786be) (w 0x3bc0ac4113868e 0x5664708307114a 0x5143d080711191 0x5163d38b270e96))) (q (q (w 0x51445280ef02ad 0x5643cf830702fa 0x3bc45241458f56 0x55c06488a482af) (w 0x1294569815282b3 0xc1c0ac81570f42 0x5140c18769056a 0x1ebc3d587a70ade)) (q (w 0x9a0a2c327018a 0x2292013c3b30082 0x44c13941538186 0x65c5ca88048227) (w 0x44c0b485510202 0x44e2d780ed02a6 0x2120abc3070535 0x82c0f340858416))))) (q (q (q (q (w 0x586105825082b3 0x2a8a0b1c20b0661 0x82c14f41658416 0x5e61058c5482db) (w 0xe0a0bec23f0f2d 0x82c5af417f8416 0x6161058cc48307 0xf920c5c20b042d)) (q (w 0x21c3cb418f8416 0x64610581c8810f 0x42a022c20b0089 0x4343cb410b8416) (w 0x64e00287a0821b 0x2ec05b857119a1 0x9c09683a911fe 0xa9c5c4806302b2))) (q (q (w 0x21ec311807f0bfa 0x21343918735013e 0x2c7c2a487690ab6 0x104464819d02fe) (w 0x15bc0c9849f02ba 0xc1c3d387af0f56 0x972013c0670f4a 0x6743fc8883078a)) (q (w 0x28a42e681f31192 0x1e7c5698d590242 0x127c2c98649004e 0x1ebc3d5856f0326) (w 0x1e9418384df0f4e 0x9e0ec88a500ce 0x65c46480450235 0x4dc0a7898d185a)))) (q (q (q (w 0x1e9403380ed0b5e 0x4fc452802703b2 0x18b2013c79b19ba 0x9a022c581170e) (w 0xc9c3cc8d7f02ae 0x9c0898144804f 0x31409f81d902ae 0xc9c3cc8027064e)) (q (w 0x252442d8150804f 0x29041b680cb0e26 0x20e439d88cd01ba 0x1e943cd81cf0f42) (w 0x1e9c2b780270f3a 0x1ebc3d58307114a 0x2cc22e864e80c7 0x233459585330326))) (q (q (w 0x1cd439d87450dde 0x1e0a033c56f0c46 0x5c0b582f10a32 0x125c24f81930f42) (w 0x3564452864500ce 0x1eac18380630f3e 0x1ebc3d2879b0b26 0x9c283879d0f4e)) (q (w 0x53200bc649051e 0x912031c07b02fa 0x29041b6807b15aa 0x1fe2d7879d0f4a) (w 0x6742d382ef167d 0x18c331822115aa 0x16bc28c807b029a 0x3e404387a080c7)))))) (q (q (q (q (q (w 0x1b1446687a5021a 0x1fc03187830286 0xc1c0a985af0ad6 0x1e741478507002e) (w 0x58c01387af0f4e 0x7644528027051e 0x127c01881b0802f 0x3664212810e8063)) (q (w 0x18e2d7856b01f2 0x25a41ad80d70929 0x674358884d052a 0x117c366843e80f7) (w 0x11ec310854b01be 0x1bd439a8d3508fe 0x1ad435b86b11112 0x17042018ac280ff))) (q (q (w 0x1e0c30481070e96 0x3f417782f113ea 0x21e28687ab0ade 0x27e0ae853b0049) (w 0x277c08e811f0865 0x14341398db30192 0x1418381d9114a 0x29c03c40b382ba)) (q (w 0x3243cf80870202 0xc1c452850d01de 0x1e743cd801703b2 0x9c3d3828f0a0e) (w 0x9c3d3879d0166 0x1b1c2f04017802e 0x1eba059c56f1142 0x1eb43f44017802e)))) (q (q (q (w 0x9c3ce40b78f7a 0x49409a80108177 0x5e09f8016818b 0x32653083d50011) (w 0x17e02f8b5b032d 0x2dc59985270011 0x1a454c8de28013 0x27e04f84cf098a)) (q (w 0x3ea05bc17b0571 0x872065c15d0a3a 0x5246b040dd8516 0x3b42e740fb9666) (w 0x13242ef847681fb 0xc2086c605088e 0x5a089c143119e 0x114317401782ae))) (q (q (w 0x34844c640459666 0x28241ac411f922e 0x27e429f81bf0c1e 0x4b62c184c502ce) (w 0x832003c0070d0d 0xd540f441358332 0x52647f8788828b 0x55423580cd08a9)) (q (w 0x32fa066c5190382 0x1b142d588cd08e6 0x353a0a6cbf50cee 0x1dc41c084f50b56) (w 0x35fa0a6c14d05de 0x130c07f4017802e 0x1eac0a6879e829f 0x2ec20a6c79d0f4a))))) (q (q (q (q (w 0x1520a8c9630db6 0x5c3cc4055802e 0x55600c808282a7 0x54a0a2c3570289) (w 0x131c3c140238046 0x5662cc8b7e82af 0x23fc5b080cf0109 0x12602083b30092)) (q (w 0x33e60b8ca7070d 0x58e1f0855910e1 0x582048c09102d9 0xdc3d04167812e) (w 0x4d41f340378532 0xa6441641358426 0x1ebc006856f114a 0x1eac011879f07fe))) (q (q (w 0x534670400d8f4e 0x1e9414d822d001a 0x54c05d879b0f56 0x8c0138055060e) (w 0xb640a3400d9afe 0x169c5dc81310e5a 0x14340438225164e 0x1eac670856f045a)) (q (w 0x1e9c3cd879d0f3e 0x8c00680270f5e 0x229409f830700aa 0xc1c14d8d7e801b) (w 0x1d2a006c00d010f 0x191409040bb8542 0x15411685cd060e 0x340c987a51ab2)))) (q (q (q (w 0x8c3cf879d0f36 0x9c3d787a70ade 0x3408e88a48243 0x9c3d3879d0046) (w 0x4760ec83070242 0x4743cf85a70175 0x1e9c2b78055045a 0x1ebc006819315a6)) (q (w 0x21c013879d0046 0x2a043d2400d8f56 0x3609f800c8177 0x35fa08ec56d1529) (w 0xc1c45281d90216 0x10b434088a48243 0x146408d80a68263 0xc1c45281d91afe))) (q (q (w 0x3e401b40a7801a 0x38c18388a51afe 0x1ebc00687a50802 0x1e9c3cf80170f32) (w 0x8c3a586390f62 0x3bc08a40378f36 0x131c18388a51afe 0x3431c87b1006e)) (q (w 0x29e04380a70f36 0x2b3207cc1810d71 0x38c14c8ad51aca 0x1e411087a5006e) (w 0x22940ec8d7f0216 0x1ebc0068023060e 0x1e0c17880170f32 0x9c3cd879d014e))))))) (q (q (q (q (q (q (w 0x48201bc08700aa 0x39c01482bb15aa 0x32641b687a501c6 0x5c3cc87af001a) (w 0x15401b815d0046 0x3e46004017804e 0x1e740068017098e 0x378a00bc037004e)) (q (w 0x5c3ef80690262 0x21c0138037001a 0x5e0e585ce801b 0x802011c0ab015d) (w 0x12aa013c5cf0822 0x173c3e882011a7e 0x4fc00640378af6 0x15606785f2801b))) (q (q (w 0x3203cc2d70019 0x29e3ce8087864a 0x32055cc2b0019 0xc2c00640af9456) (w 0x39e0ee800c81c7 0x32085c1e50019 0x4ac00641158d9e 0x486094800c8237)) (q (w 0x32093c1270019 0xbb4006412985c6 0x4c6188800c8257 0x96a09fc07903ad) (w 0xcac006414780f2 0x5ae173800c82a7 0x320b6c2e90019 0xb6c006417b85d6)))) (q (q (q (w 0x5fe16e800c82fb 0x320c0c2690019 0xb94006419b861a 0x6a603c89fe833f) (w 0x320d5c0790c8d 0x1bfc00641af8c1a 0x7165a4800c8367 0x320e3cb4d0019)) (q (w 0x1bac00641c9960a 0x736390800c8397 0x320eac4270019 0x1e417e41d794ae) (w 0x76e3a8800c83b3 0x320eec7610019 0xc0400641e38caa 0x79e53a800c83cb))) (q (q (w 0x320f4cd6b0019 0x364c00641f191b2 0x7de451800c83e7 0x320fec7dd0019) (w 0x2f9c00641bb8376 0x80603c866c83ff 0x32102cc970019 0x1e423142078c22)) (q (w 0x836130800c8417 0x3210bc27b0019 0x103400640eb81d6 0x8766a5800c8433) (w 0x3203cc079075d 0x5d4006421f9056 0x89611e800c82eb 0x32114c9810019))))) (q (q (q (q (w 0x12c006422f881e 0x13c09d800a801b 0xf2c4be404b9b32 0x13e4fd802d11fe) (w 0x3564283849f00cd 0x1eac3cf87a70f5e 0x4a4272877080cf 0x1e8448083508253)) (q (w 0x56e0ad8b2a8277 0x1d2a118c20b08e1 0x15bc1594233964e 0x17bc5b98a0a846b) (w 0x49c50289f50cc6 0x17ca11bc50d0236 0x65a094c72b0252 0x18144e742399a76))) (q (q (w 0x378c05b8068847b 0x7860f087c8816f 0xafa11fc5f50739 0x1e840fc812f149e) (w 0x2bbc00542418452 0x353c31342438d0e 0x90c0dc879d0f4a 0x42c05582290016)) (q (w 0x228434f82108487 0x24c153879d045a 0x2ac3b9857100d6 0x254481813a8127) (w 0x2fc12080930f4a 0x90c3d086870172 0x13cc27a814b0876 0x16ac2ce866113ea)))) (q (q (q (w 0x2aac30a861706b2 0x5fc4f681d30156 0x24e66987ab010e 0x5fc30a81fb0e8d) (w 0x7400340938126 0x2ac3b98377010a 0x1d7c2d38682800f 0x185c2ce89f5000e)) (q (w 0x1d342a88aab0c2a 0x27b408580ab0126 0x336c3d5808702fe 0x2ca003cda719a6) (w 0x1e643d78d11033a 0x2ac04380a70f4e 0x22fc64c401d8f56 0x52c3ff812b0262))) (q (q (w 0x74669815d0476 0x1e6d38007010e 0x3600680ad12a5 0x760f6866b03b1) (w 0x13cc3cf83a10175 0x162c3d0899f0cca 0xd6415387690d1e 0x1afc55588a11512)) (q (w 0x1a9443a82ef0dca 0x39c44c8c6f032e 0x334c4f6800703a6 0x674053822d19b6) (w 0x21605587990f4e 0x168c27686570c59 0x4ac3b487ff1666 0x1a8c17782a7055e)))))) (q (q (q (q (q (w 0x2ac11689ed122a 0x2b043d240938f32 0x2a240ad83590ed2 0x1b9446686bf1556) (w 0x31bc352887505de 0x2ac0ce822d1132 0x179c4268968812b 0x6744508c730d7e)) (q (w 0x7bc3358078815b 0xbbc33d800c80f3 0x1e425f86770e5a 0x1da430387a51ab2) (w 0x2b415482ad055e 0x1d43d08ad3012a 0x24c00985a700e6 0x6740428c670f3e))) (q (q (w 0x29c11687a70f32 0x18f466d863b13da 0x1c055855119a6 0x332006cda70f56) (w 0x32643ef80858262 0x24e002815d013e 0x3466986330f62 0x1852003c087000e)) (q (w 0x173c4bb85af02fe 0x336c10286330f62 0x1e72003c551000e 0x2264043887500ca) (w 0x1ec44e6897703a6 0x18cc66d81950156 0x81c2d5811c801b 0x2a24283876903aa)))) (q (q (q (w 0x1c8c043879d0d46 0x67410988750d7e 0x1e92032c7ab0156 0x16ac27a850d1a9e) (w 0x2b428381d5038e 0x21c3cf8ad30f3a 0x1ac00987730f42 0x343d587b100ca)) (q (w 0x336c31987a70156 0x362a8800719a6 0x38c04382f50fed 0x2ac00682210f62) (w 0x1e643198cdb000e 0x26342ce812a801b 0x52c27780e304fe 0x340038da719a6))) (q (q (w 0x67c00f400799b6 0x364bb85af118a 0x48c107801d17e9 0x227c2e5401d845a) (w 0x74c1fa85ab1132 0xecc6338c9b0b42 0x1c411987a4803f 0x1e82032c0ab121a)) (q (w 0x288c1ac806515de 0xbbc37285530ed2 0x24543528507055e 0x1e7c0ce82130d46) (w 0x2ac3ce822d003e 0x7403c873880cb 0x56a00ec22d041e 0x1a9403cc6e5119a))))) (q (q (q (q (w 0x2c9c3d28d59003a 0xab415782a90ed2 0x1cc3d08ad3015a 0x1e7c03280130b4e) (w 0x2c3d5822d003e 0x18f4090811b001a 0x674043879d19a6 0x1c2a880ab0f4e)) (q (w 0x336c3cc8da70b26 0x15a41fa84a8800f 0xa542b68199116e 0x334c09e80d70496) (w 0xfd4580897c801b 0x74444a853f08d2 0x1e9439480f517d6 0xeec00687a10062))) (q (q (w 0x16bc3cf8cd30f1e 0x1d1435886c10b9e 0x50c36288cd0d7e 0x21c3ce80ed139a) (w 0x2a842dc8da8801b 0xc43d2841b031e 0x1e7405580a10f42 0x334a00ec5af010e)) (q (w 0x341d88d2d0182 0x1b14466801d0f3e 0x173c4e685070286 0x1e7405580ed0b5e) (w 0x360038cdb010e 0x7624b89bf0da9 0x23fc6198acf0e35 0x15b42b483690912)))) (q (q (q (w 0x7409e80d70496 0x1b1446686c119a6 0x2ac043879d1142 0x125c50e86d4803b) (w 0xc66ac81b0803f 0x85421485ab0db9 0x7c593853f0e96 0x303a00fc79f0f56)) (q (w 0x1963b4812f08b6 0xc43d2850d003e 0x74c0c4801d0f42 0x21d449a88cd0422) (w 0x1afc36186c50332 0x141c3d788a10d46 0x343d58cd3045a 0x1c66d80870f3a))) (q (q (w 0x65a00ec79f0156 0x143408f81c5025a 0x21d43a28134803f 0x22843aa86bf0ada) (w 0x1143b44095845a 0x254050c2a7055e 0x6bc00f87a51ab2 0x1eac669879f003a)) (q (w 0x336c043879d001a 0x12fa00ec0ab000e 0x21d449a821118f6 0x25611686bf0d86) (w 0x141c0a786fb0089 0x2a2449e8769054e 0xfd403e874b012a 0x1241b98c9b12de))))))))) (q (q (q (q (q (q (q (q (w 0x2ac669801d0766 0x1c66d80870f3a 0x19200ec00d0f56 0x233401887a5164e) (w 0x141c3d788a10d8a 0x4c3d085a70f3a 0x2ac00687ab010e 0x2f543b44031803a)) (q (w 0x125c25081c5038e 0x1e746a981a309ea 0x7c3d280a1010e 0x4c3d086fb0062) (w 0x21c3ce879f19a6 0x343d5800719b6 0x122006c01d0156 0x1ac0068cd31b4a))) (q (q (w 0x1c66d80ab003a 0x70c0c5400d8f32 0x1ec2009cc5f16fa 0x1e0068007163a) (w 0xce2006c0e309f5 0x88c11380b505f2 0x7635f86fd0046 0x7ca00fc8f30679)) (q (w 0x125c4114031876e 0x1e0a98006808b 0x27c04981271931 0x19609380848093) (w 0x21c3b682171bc5 0x1f7a042c00702ba 0x5740428c9900ca 0x1c0248007000a)))) (q (q (q (w 0x39c0cd812a800f 0x378c1638d0e8093 0x1ec2032c15d0196 0x21c3198cd3000e) (w 0x2161d98228800f 0x1c05587df0299 0x166c5a5812a8127 0xb4c32f80af03b6)) (q (w 0x355c1e0838703ce 0x2ed204ac2e11aaa 0x31404a809309ee 0x24e00381530ef2) (w 0x24c050c8350989 0x54c3bc80c5012a 0x140a049c0071aaa 0x5bc42840a782de))) (q (q (w 0x7a056c22d048e 0x17f4281886910aa 0x1ebc05685ab0cba 0x17f42d580a6803f) (w 0x7a053c6610cc6 0x219411680a705de 0x228436189350d82 0x2ac3ef89610af2)) (q (w 0x1ec3d3401f8022 0x1e640d586990a96 0x1c05584df1b32 0x15e445086bf003e) (w 0x164c00387ab0536 0x1f7c04989610c92 0x68c3d5401f8156 0x25842bc82bf0c4e))))) (q (q (q (q (w 0x1e840fc829b0fbe 0x24c00380ab003e 0x16942128c48803f 0x17ac0bf8b3b161a) (w 0x225433181970c12 0x5a40088ac7043a 0x18e00385af00c6 0x10a053c0070536)) (q (w 0x2ffa056c00703be 0x1e6456987af0416 0x2b432487690f4a 0x1f7c00f80a70f42) (w 0xa6a00fc093000e 0x17f42ab40a7800e 0x29c4df8835015b 0x1445086c110ca))) (q (q (w 0x4c40c340af8156 0x110c2d584230cc6 0x15041fa8267097e 0x1b0c49a80af0a7e) (w 0x1c07780111142 0x7c05380050f3a 0x2be055809312c2 0x16bc08081e70cc5)) (q (w 0x3bc00880af0f56 0x4600f8093000e 0x1eac3d38a9f0f5d 0x2be4b0879d1b52) (w 0x1a4075855d020d 0x65a059c007004a 0x2fac40285231612 0x1b5c0f389310e52)))) (q (q (q (w 0x2bc2d781010a7a 0x29c00887a10166 0x24c00380ab003e 0xabc3cc401182a6) (w 0x1ac400e401f8ed2 0x1802049c8f7052a 0x366412c807b0a92 0x743588ba90522)) (q (w 0x2ac0ce87b1000e 0x8c0398670803b 0x1b1443a88cd0426 0x36c00e833d0d7e) (w 0x1ec40ce809301b2 0x1e7c3d287990f4e 0x330a00ec0ab0ed2 0x36643ad802d02f6))) (q (q (w 0x1f7c00f801c8047 0x7600880a70f3a 0x1e9c3d8819d0125 0x1da43cf87a50f32) (w 0x74097801f0156 0x29c00887df0f3a 0x283c3408782803b 0x1d2c35f8ba9085a)) (q (w 0x8b411586b10f56 0x1ec405588f7052a 0x4bc08b8ba8805b 0x1e9c0ce802d01ae) (w 0x4400387690f32 0x29c00e879d0156 0x11fa008c79d003e 0xa5435b86f5008a)))))) (q (q (q (q (q (w 0x25843d3819d06be 0x1a43cf812f0572 0x140c980250f32 0x29c00e801102ba) (w 0x272008c1530156 0x7f4417401d80e6 0x1161e18c0e803f 0x35540528d4308c1)) (q (w 0x20440fb8b5080f7 0x24b40b680938eb6 0x29600880070002 0x5b4558843b0381) (w 0x3c496820b0f06 0x192407689cd0056 0x4bc0228d890f56 0x1e943cc80a50f42))) (q (q (w 0x1c3ef879d0ed2 0x24a015c0ab0022 0x1c000892d046e 0x14340fe89f48127) (w 0x31c177800f125a 0x3e00b87af055e 0x1ebc0078ad30461 0x4bc02287ab002e)) (q (w 0x1c32480930f42 0x36243cc87690156 0xae40598d88801f 0x3c0ae802500d2) (w 0x54c008802b0f3a 0x460038016801f 0x208441488510f89 0x1c05587c318fe)))) (q (q (q (w 0x1f0c0108044802f 0x2ac00280070eee 0x355405080948043 0x2ebc5b1402b800e) (w 0x113c04188450906 0x2ac0a981910032 0x20e0038125039e 0x1a340be80351875)) (q (w 0xd600381530106 0x20e31087bf0179 0x15dc1b1859907d5 0xea429583590cba) (w 0x34dc634801902fe 0x73c3d780830bfa 0x682041c0070116 0x167c108866300d6))) (q (q (w 0x4c409581d30b36 0x1c0e780ab0106 0x6440568c9e8127 0x28600381530156) (w 0x24c0f881b90b29 0x1eac04580a10106 0x2ac00381530322 0x21142984083806a)) (q (w 0x19840298cb901e2 0x6040a985ed0be2 0xff454a4053800e 0x4542d581b90816) (w 0x14c36f80310b46 0x21d4041817d02d6 0x1b0400b88650d7e 0x378436189350322))))) (q (q (q (q (w 0x1eac1168153006a 0x25843ce80ab000e 0x5e0078153006a 0x20e1f784fd07e1) (w 0xea44df804706b1 0x20c035821103a6 0x30ea023c0ab0266 0x11c221808b0966)) (q (w 0x8b445086bf10ea 0xd44b080170f3a 0x3c0a980ab0f56 0xa9c4774017800e) (w 0x1bdc1cc86c70e92 0x10ec232847d09aa 0x54c09787a10156 0x56201ac497000e))) (q (q (w 0x1a340be83810956 0x1de41708095006a 0x1e74007800702a6 0x5040bc4035802e) (w 0x7fc6a383651606 0x2ac2a68743151a 0x2052023c00702a6 0x13d4270819d10fe)) (q (w 0x78429a843b052a 0x1bbc43288cd08fa 0x1afc36086c50d62 0x1e8415f88ef0f42) (w 0x69a041c1f9025e 0x7fc08a819706e6 0x153402381dd0062 0x25840414031800e)))) (q (q (q (w 0x54c055879d006a 0xd600b800f0062 0x1fc43f68d050fe9 0xa52023c76f0f76) (w 0x1ac443281e11ade 0x4bc45086bf0d82 0x1eac3d08961008e 0x5c01a802b008f)) (q (w 0x3c01881530156 0xe040bf8c9c802f 0xae00385af0556 0x22dc087801918e1) (w 0x22a01ac5af1376 0x258c3a9808382fa 0x1c0158035082e 0x44c3d7402b8062))) (q (q (w 0xd62d787990f4a 0x22e4b087a10f3a 0x26ec55b8523030d 0x22c20d86c9133a) (w 0x16bc01581630a7a 0x3c0a98031002e 0x40c0ba844a802f 0x16cc005408b800e)) (q (w 0x2a440c283f103c6 0x14e429a83f509ea 0x228401086c5119a 0x2ac3d582090f3a) (w 0x258407f849706de 0x86003800f02a6 0x22c01080e51259 0x860038017001e))))))) (q (q (q (q (q (q (w 0x24b2045c17d0895 0x842a78d550e62 0x3652049c007002e 0x1e646cc86b1162e) (w 0x449686bf04b2 0x2584055879d1142 0x30ea04ac00702a6 0x24b46cc850d01e6)) (q (w 0x1b7c04980950002 0x54c3d580210a9e 0x860038017001e 0x31c17780530001) (w 0x41405580130f5e 0xe406b81530f32 0x12aa009c0071b32 0xe600389630106))) (q (q (w 0x8243ce8013151d 0x54c0828961002e 0x3c01080ff0072 0x59404b834a8027) (w 0x18740d28b69077e 0x238c0c283f10026 0x2ac07f836f0072 0x4e010800f002e)) (q (w 0x17cc37684830151 0x258c1f081710406 0x45201cc0070dbe 0x366430081110e82) (w 0x258c01c809b0082 0x4c2a786df0432 0x5c00780070042 0x13dc59a8abe8027)))) (q (q (q (w 0xb4c0df83c118b6 0x34007815300f6 0x22c09c4021800e 0x186c01081ad098a) (w 0x5c00380130f42 0x1f0c13b87ca8043 0x1c055876b0f92 0x1da402287aa8073)) (q (w 0x4bc3ce8039008b 0x4c01080170156 0x78c559403982a6 0x316c548818507e2) (w 0x7d426c835306ca 0xe440186d90c3a 0x3c00380ab0042 0x6d2010c013002e))) (q (q (w 0x22416983c1092e 0x23a4549850d0c56 0x17cc0c080cf0252 0x1e840068d550e56) (w 0x8400b854f025e 0x4c003800f02a6 0x4c0558021008e 0x9e013802182a6)) (q (w 0xd64393816d0fc9 0x7244744039800e 0xe647f80390b76 0x5c26b8015125a) (w 0x54c00980270042 0x6f40b34015801e 0xd541b289331126 0x19840be8d36808f))))) (q (q (q (q (w 0x11c26c8c4b08ca 0x1b2430e81f5043a 0x2ac01380151006 0x3c0098017000e) (w 0x258c5db40158042 0x734384807b05a6 0xf840a981710022 0x840098007001e)) (q (w 0x4600b80150a9e 0x1ebc1fc86b100b5 0x1e743b487990f4e 0x843d081cb12c6) (w 0x5400b854f0156 0x4c003800f02a6 0x4600b892d0022 0x443ef809f0165))) (q (q (w 0x2f246f387a48023 0x125c3ce87690f32 0x40c07f87ab0232 0x3c0a980ab036e) (w 0x1e62009c011000e 0x29c00ac79d008a 0x54c0558013025e 0x2440088d888027)) (q (w 0x1c00780ab0026 0x5e6cc8a3e8027 0x1e643d5808f0f4d 0x5c097879d0ed2) (w 0x54c1d981b30016 0x2ac0078041000e 0x21143dc40218026 0xdc42d983a707da)))) (q (q (q (w 0x180465c8115096a 0x1c0a98d990432 0x4bc00a40278082 0x2ac010854f004e) (w 0x56009800f02a6 0xa740d98c9b0015 0x8600380410766 0x153c026802702a1)) (q (w 0x3c00380150042 0x445d480130022 0x4414d8d888027 0x5c0054015800e) (w 0x23346ad8406802f 0xa543d286b70962 0x9e3d887af005a 0x366404289c30015))) (q (q (w 0x4bc6c48ba90082 0x1e9c0ce802701ae 0x1e7400a87690f32 0x54c055801312c2) (w 0x4e0088007001e 0x11c46c48dab1751 0x1e9c02d86b70dea 0x10743b487b1163a)) (q (w 0x1e6403480b70f5e 0x4400981930fbe 0x21c00781530156 0xecc0428016801f) (w 0xe02008c0070082 0xf043f481e70b6e 0x4e00780070f5a 0x5600780070132)))))) (q (q (q (q (q (w 0x36643fe81d71629 0x5e003800f0986 0x25a2013c3550479 0x2342016c081109e) (w 0x1e0c0408d590a0a 0x2ac3d287ab0f62 0x1e438b4045802a 0x18bc64789f6808f)) (q (w 0x1fe42a5856d0e1a 0x1e7c1ae80471a6a 0x1e943ce87b10f4e 0x2ac00384df0b26) (w 0x29c00a80170f42 0x2e4400e8d34809b 0x1e7c6ac822d008e 0x37c070879d0f4a))) (q (q (w 0x164c003804d0f4e 0x1e8405380ab09be 0x145c10f401d802e 0x2ccc00e87aa808f) (w 0x1e640078045008e 0x14dc3818812803b 0x1d2c1e886530ca2 0x1d343d2879d0f62)) (q (w 0x29c05580270826 0x1040058a3d07ea 0xecc00381b3002a 0x5ec2d24027803a) (w 0x2ccc26883d716f2 0x9c3d54045801e 0x1040058a3d008a 0x741d980070366)))) (q (q (q (w 0x9e0eb800a803b 0x1d941fa84050a6d 0x372026c9150442 0x14dc30286fd109a) (w 0x2b543b283f5084a 0xbfc282804d0b4e 0x1c00787ad0156 0x10040b9404d8f3e)) (q (w 0x7a43e385a70e96 0x3ec16881970092 0x1343c18127008e 0x1e943d3879f033a) (w 0x1eb43ce8ad30f62 0x8400a800f000e 0x5c3d080ab003a 0x842026c0a702a6))) (q (q (w 0x1bdc051867b00d6 0xa423c83510212 0x60c312843b07ba 0x280c27781970442) (w 0x2c29685d90baa 0x42c0b5817b02fe 0x7940d9804503a6 0x2ccc2d883ad1986)) (q (w 0x84003800f092e 0x8600b87a10156 0x74010804d0f31 0x1ff200ec0a702a6) (w 0x36640eb800f162a 0xd6c0164021800e 0x2c2a480e9092a 0xeb4023897d0096))))) (q (q (q (q (w 0x1e9c01088730982 0x36643d5805703ae 0x2ac00e800f000e 0x19c3d24021814e) (w 0x137c00380210f42 0x863cc801d014e 0x1eac3d7849f153d 0x1e7428387a50f4e)) (q (w 0x2ac01080110f42 0x8a010c01d014e 0x2c39780e9096e 0x1c6cc805703ae) (w 0xfc16f4023801e 0xd424f87b11ab6 0x1e7428387a50f5e 0x7401080230f42))) (q (q (w 0x19345534023814e 0x356c29a87370e0e 0x1e943d787b1093e 0x1e84061879d0a0e) (w 0x7401080230022 0x3240a6401182a6 0x2ac00984c31666 0x2ea4053800f000e)) (q (w 0x1f14360401d8022 0x1ebc450819d0ade 0x1e743cc85070f4e 0x2ac053801d000e) (w 0x2cea00ec1530f56 0x32fc00981e7108a 0x862d780070702 0x8e00380310085)))) (q (q (q (w 0xd43d0802b00c5 0x84011879d0a0e 0x2ea200ec01d0022 0x460a9801d0022) (w 0x16bc08081611261 0x3c59380070156 0x111c53d401d814e 0x36640af80268043)) (q (w 0x3c00387eb097a 0x1eac17f81568047 0x1e7c2d38071122a 0x1d2c115819d001e) (w 0x1fcc00540278156 0xecc02080210366 0x743d54021800e 0x543d081c500e2))) (q (q (w 0x2c9c077850d0e96 0x1e9c3cc800f0156 0x843cf80070536 0x181c01387a0802b) (w 0x1e9c3cc800f002e 0x5e01080070536 0x1eac17d822d0469 0x8c3d0802701f2)) (q (w 0x1ec400b85070f5e 0x440078021002a 0xa6c3d3819d0f3a 0x560558799000e) (w 0x4e00784cf0025 0x1a6c0a3818d027d 0x2c400186690d56 0x226414a806f00da)))))))) (q (q (q (q (q (w 0x1afc43a86b10426 0x141c3d7893d13fa 0x2c9c3a5822b0026 0x1e740088593001e) (w 0x1c14d87a7033a 0x545d480ab0f32 0x1c004400382a6 0x4dc3314009801e)) (q (w 0xf403b40118b5e 0xd7c33d82131132 0x220c39e80e101be 0x6742b7883910ae) (w 0x1e9c283822d093e 0x1eac3ce829b0f4a 0x4c400487af0022 0x23400380250156))) (q (q (w 0xc0c9879906da 0x6cc03e85248013 0x9409383b30ee6 0x46001836d000e) (w 0xd6401984a30471 0x2ccc093810d0092 0x4e003800f008e 0x10ec37187b309e5)) (q (w 0x5614b86790d6a 0x9640248b3d0025 0x1e9c0ce800f002a 0xa6c56981270156) (w 0x19ec0ec4013800e 0x7ac69a869d0e32 0x37c02f809d0cde 0x1cc03a801301ae)))) (q (q (q (w 0x1eac6ac822d1722 0x1e740c9815d0b26 0x1e6414d87a7033a 0x940238b330156) (w 0x4e00780070006 0x7a451287ad032d 0x44599879f0026 0x1c012800f008e)) (q (w 0x2ea43d2800306da 0x213469a40138012 0x188438587350a92 0x88c10081a904e2) (w 0x2ac0ce80070426 0x15242fc401584b2 0xd4469a85fd0876 0x219437889ad0c42))) (q (q (w 0x188200bc0070156 0x21340a387350bfe 0x2743378d350d5a 0x5200ec0070156) (w 0x5c350801d00e6 0xa5412c80b101c2 0x220c03f8573115a 0x137c008879f15a6)) (q (w 0x1e7400487b10b26 0x1c14d87a7033a 0x127c28380ab0f32 0xc0c980130f5e) (w 0x260048ba90f4a 0x1d341fa8b910f4d 0xae4689879f0762 0x5740558065014e))))) (q (q (q (q (w 0x2426387990326 0xc012800f02a6 0xacc0bb82fa8023 0x1ebc0ce822d0ade) (w 0x1e9c3d885070f56 0x894008879d0536 0x54c3cc8009098e 0xc0ae8005004a)) (q (w 0xe00780070156 0x2ccc6ba851508c1 0x1c006802f1aaa 0x261419e4005801e) (w 0x4c428c87708013 0x130c0aa803a801b 0x1cac2f9818100aa 0x24b2008c00f000e))) (q (q (w 0xc6c48003000a 0x1401b8d88800b 0x31ca002c003000e 0x5242688af5054e) (w 0x60400c800b01aa 0x514006812904b2 0x4439585f30082 0x7343ce800f029a)) (q (w 0x67400380030a9e 0x36243d580ab0f4e 0x3f46c4400d8006 0xc3cc8005001a) (w 0x261168008800b 0x5f464380d31865 0x360038d9902da 0x198a008c42501ed)))) (w 0x86c3e085bb0a2a 0x343f28d370376 0x6c0071b32 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1917106),(1,1925312),(2,1121519465403957280),(3,115),(4,279794095989347741577211281430),(6,9335137995815521018038),(7,152),(8,1085494518017761425),(13,12987503189936136970272),(15,76472675644406113468825714),(18,12886179873),(28,1139543211574419656),(32,14698537099),(39,76472638732920062295376022),(40,127008022642802),(46,1917075),(67,193),(85,46),(104,8634067138824708964486),(118,139104395567159),(147,14698127515),(152,16980091037),(169,183),(182,1466523),(190,1548467),(209,279803768576604373966018437152),(216,12987052816778589241376),(222,127006882013353),(229,1139534965237260402),(241,120960977100914),(262,1917109),(279,139102919409821),(287,36572404390318332344320032),(438,123158188392481),(530,132505379938449),(639,67707963330606158870315041),(643,136352328237113),(723,113259361722383),(812,5131994359914411147643331310567456),(915,9335038901779036323954),(920,1099002568590942322),(959,113647623771502378138214455),(1074,3449209),(1104,11806425149669892284448),(1110,11437526296992653131814),(1126,3514721),(1144,36574286156372784414244886),(1174,1917146),(1278,36572404367797585294180384),(1365,1139531116543705242),(1593,279794095989347741577211330592),(1663,932355633516232839),(1730,106691651544554202632413198),(1732,2064618),(1740,120410953375858)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568379 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (w 0x4e2008d850361 0x196200ac6570bb9 0x35c00440178036 0x2ac00680510f56) (w 0x4a004c799000e 0x443a585a70456 0x65c0b6817d1556 0x1e7c0d187ab01da)) (q (w 0x15a2006c49f0156 0x1b040cc88650efe 0x176a008c8a118e6 0x65c2be8417037a) (w 0x443d580ed0072 0x34020800b06e6 0x1e6405580090f42 0x15b400a400984b2))) (q (q (w 0x35c07488f101a2 0x3664398804f0bfa 0x3600381cb001e 0x343d0849f002d) (w 0x23343a581cb084a 0x88411582ef0f56 0x27f411f8c730d6e 0x153c3d3819d115a)) (q (w 0x83402e82590012 0x1e6400380ab0002 0x141c3ce80030f52 0xc6c440098f5e) (w 0x34004892c801b 0x54c00180050f4a 0xef403e8cfe800b 0x164030800b0e4e)))) (q (q (w 0x146411781e309fe 0x49c1b680030262 0x24b40038005004a 0x160018d890006) (w 0x3624496850d003d 0xc003800100ba 0x438153000a 0x0)) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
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
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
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
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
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
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h15 h55 h59 h61 h79 h95 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have good : Claims4 f s2568379 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4109,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 Z1115 82),Z2020,(R Z2990 u50 50)⟩,⟨Z342,(R u82 Z1325 82),(R (R Z2196 u47 47) u59 59),Z3385⟩,⟨Z594,Z1525,Z2343,Z3761⟩,⟨Z821,(R u34 Z1802 34),Z2681,Z3938⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4135,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1182,Z2051,(R (R Z3094 u59 59) u64 64)⟩,⟨Z400,Z1381,Z2230,Z3539⟩,⟨Z651,Z1547,Z2370,Z3823⟩,⟨(R Z940 u17 17),Z1852,(R (R Z2747 u119 119) u125 125),(R (R Z3970 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4166,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1218,Z2091,(R u63 (R u61 Z3138 61) 63)⟩,⟨(R u65 Z449 65),Z1429,Z2258,Z3616⟩,⟨Z703,(R u95 Z1634 95),(R (R Z2484 u111 111) u128 128),Z3868⟩,⟨(R u82 Z999 82),Z1905,(R Z2802 u114 114),Z4040⟩⟩,⟨⟨Z288,Z1268,(R u34 Z2134 34),(R (R Z3226 u125 125) u128 128)⟩,⟨Z532,Z1478,(R u61 Z2282 61),Z3683⟩,⟨Z789,(R Z1769 u33 33),Z2623,Z3915⟩,⟨Z1064,Z1958,(R u61 Z2917 61),Z4063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4113,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1126,Z2029,Z2997⟩,⟨(R Z351 u79 79),(R u82 Z1332 82),Z2211,Z3437⟩,⟨Z604,Z1532,Z2356,Z3765⟩,⟨(R Z826 u79 79),(R u34 Z1815 34),Z2692,Z3949⟩⟩,⟨⟨⟨Z172,Z4139,Z172,Z172⟩,Z1189,Z2055,(R (R Z3118 u123 123) u128 128)⟩,⟨Z404,Z1395,Z2236,Z3553⟩,⟨Z663,(R u127 (R u95 Z1588 95) 127),Z2376,Z3830⟩,⟨Z953,Z1881,(R (R Z2752 u119 119) u125 125),(R (R Z3976 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z231 65),Z1225,Z2100,Z3177⟩,⟨Z471,Z1436,Z2265,Z3620⟩,⟨Z714,Z1644,Z2488,Z3896⟩,⟨(R u82 Z1009 82),(R u34 Z1922 34),(R (R Z2881 u55 55) u64 64),Z4046⟩⟩,⟨⟨(R Z298 u66 66),Z1280,(R u98 Z2151 98),Z3321⟩,⟨Z547,(R u95 Z1485 95),(R (R Z2323 u111 111) u125 125),Z3697⟩,⟨Z793,Z1780,(R (R Z2645 u119 119) u123 123),(R (R Z3919 u15 15) u79 79)⟩,⟨(R Z1072 u81 81),(R (R Z1984 u47 47) u55 55),(R u61 Z2931 61),Z4069⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4122,(R u65 Z115 65),(R u65 Z115 65)⟩,(R (R Z1153 u31 31) u55 55),Z2040,Z3004⟩,⟨Z378,(R (R Z1363 u31 31) u59 59),(R Z2220 u123 123),Z3493⟩,⟨Z611,Z1536,Z2361,Z3784⟩,⟨(R u82 Z906 82),(R u98 Z1829 98),(R Z2699 u114 114),Z3956⟩⟩,⟨⟨⟨Z184,Z4156,Z184,Z184⟩,Z1197,Z2059,(R Z3123 u128 128)⟩,⟨(R u1 Z420 1),Z1401,Z2242,Z3572⟩,⟨(R Z667 u79 79),(R u95 (R Z1600 u79 79) 95),Z2435,Z3849⟩,⟨(R Z964 u81 81),Z1888,Z2782,(R (R Z3980 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z238 65),Z1229,Z2109,(R u61 Z3186 61)⟩,⟨Z497,Z1440,Z2269,Z3639⟩,⟨Z718,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3902⟩,⟨Z1021,(R u98 Z1937 98),Z2898,Z4053⟩⟩,⟨⟨Z310,Z1288,(R u98 Z2158 98),Z3327⟩,⟨(R Z559 u79 79),Z1503,(R Z2327 u125 125),Z3719⟩,⟨Z797,Z1790,Z2655,Z3928⟩,⟨(R u18 Z1087 18),(R (R Z2009 u111 111) u119 119),Z2958,Z4075⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4129,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1158,Z2044,(R Z3017 u114 114)⟩,⟨Z391,(R u95 Z1368 95),Z2224,Z3517⟩,⟨Z615,Z1541,Z2365,Z3792⟩,⟨Z917,(R u98 Z1839 98),Z2732,(R (R Z3964 u15 15) u79 79)⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4161,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1210,Z2063,(R u63 (R u61 Z3128 61) 63)⟩,⟨(R u65 Z441 65),Z1413,Z2254,Z3579⟩,⟨Z690,(R (R Z1629 u31 31) u64 64),(R (R Z2460 u47 47) u64 64),Z3861⟩,⟨(R u18 Z971 18),Z1898,Z2789,Z4034⟩⟩,⟨⟨Z275,Z1235,(R Z2116 u97 97),Z3222⟩,⟨Z515,(R u61 Z1456 61),Z2273,Z3661⟩,⟨Z722,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2615 u55 55) u59 59),Z3909⟩,⟨Z1053,(R u98 Z1944 98),(R (R Z2909 u119 119) u128 128),Z4059⟩⟩,⟨⟨Z330,(R u82 Z1316 82),Z2170,Z3337⟩,⟨Z585,Z1513,Z2333,Z3745⟩,⟨Z817,(R Z1795 u97 97),(R Z2670 u50 50),Z3934⟩,⟨(R u82 Z1108 82),Z2014,(R Z2963 u125 125),Z4103⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4110,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R u82 Z1119 82),Z2021,Z2992⟩,⟨Z345,(R u82 Z1328 82),Z2198,Z3397⟩,⟨Z595,Z1528,Z2344,Z3762⟩,⟨Z822,(R u34 Z1811 34),Z2682,(R (R Z3940 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4136,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1184,Z2052,(R (R Z3096 u59 59) u64 64)⟩,⟨Z401,(R u95 Z1384 95),Z2231,Z3540⟩,⟨Z652,Z1551,Z2371,Z3826⟩,⟨Z950,Z1866,(R (R Z2748 u119 119) u125 125),(R (R Z3971 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z225 65),Z1222,Z2093,(R u63 (R u61 Z3139 61) 63)⟩,⟨(R u65 Z450 65),Z1430,Z2259,Z3617⟩,⟨Z704,(R u95 Z1635 95),(R (R Z2485 u111 111) u128 128),Z3869⟩,⟨(R u82 Z1000 82),(R u34 Z1910 34),(R Z2804 u114 114),Z4041⟩⟩,⟨⟨Z289,Z1271,(R u34 Z2137 34),(R (R Z3227 u125 125) u128 128)⟩,⟨Z541,Z1479,Z2307,Z3684⟩,⟨Z790,Z1777,Z2636,Z3916⟩,⟨Z1065,(R (R Z1979 u47 47) u55 55),(R u61 Z2918 61),Z4064⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4115,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z1129,Z2031,Z2998⟩,⟨(R Z352 u79 79),(R u82 Z1334 82),(R (R Z2217 u111 111) u123 123),Z3439⟩,⟨Z605,Z1533,Z2357,Z3769⟩,⟨(R Z827 u79 79),(R u98 Z1826 98),Z2693,Z3951⟩⟩,⟨⟨⟨Z174,Z4140,Z174,Z174⟩,Z1190,Z2056,(R (R Z3119 u123 123) u128 128)⟩,⟨Z405,Z1398,Z2239,Z3559⟩,⟨Z664,(R u127 (R u95 Z1592 95) 127),Z2377,Z3831⟩,⟨Z961,Z1882,Z2753,(R (R Z3977 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z232 65),Z1226,Z2102,(R u61 Z3183 61)⟩,⟨Z472,Z1437,Z2266,Z3632⟩,⟨Z715,Z1649,(R (R (R Z2513 u17 17) u33 33) u50 50),(R (R Z3897 u15 15) u79 79)⟩,⟨(R u82 Z1010 82),(R u34 Z1923 34),(R (R Z2883 u55 55) u64 64),Z4048⟩⟩,⟨⟨Z300,(R Z1282 u81 81),(R u98 Z2152 98),Z3323⟩,⟨Z548,(R u95 Z1487 95),(R Z2324 u111 111),Z3704⟩,⟨Z794,Z1781,(R (R Z2646 u119 119) u123 123),Z3923⟩,⟨Z1076,(R (R Z2005 u111 111) u119 119),Z2946,Z4070⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4124,(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R Z1154 u31 31) u55 55),Z2041,(R Z3012 u114 114)⟩,⟨Z384,(R (R Z1364 u31 31) u59 59),(R (R Z2221 u111 111) u123 123),Z3495⟩,⟨Z612,Z1538,Z2362,Z3787⟩,⟨(R u82 Z907 82),(R u98 Z1836 98),Z2700,Z3957⟩⟩,⟨⟨⟨Z185,Z4157,Z185,Z185⟩,Z1199,Z2060,(R u63 (R u61 Z3125 61) 63)⟩,⟨(R u1 Z421 1),Z1403,Z2250,Z3575⟩,⟨(R Z668 u79 79),Z1606,(R (R Z2456 u47 47) u64 64),Z3854⟩,⟨(R Z966 u81 81),Z1892,Z2783,Z4019⟩⟩,⟨⟨(R u65 Z239 65),Z1230,(R Z2112 u97 97),(R u61 Z3187 61)⟩,⟨Z498,Z1441,Z2270,Z3641⟩,⟨Z719,(R u98 Z1735 98),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3903⟩,⟨Z1023,(R u98 Z1938 98),Z2901,Z4054⟩⟩,⟨⟨Z316,(R u18 Z1297 18),(R u98 Z2160 98),Z3328⟩,⟨(R Z561 u79 79),Z1504,(R (R Z2328 u111 111) u125 125),Z3721⟩,⟨Z814,Z1791,Z2656,Z3929⟩,⟨(R u18 Z1089 18),(R (R Z2010 u111 111) u119 119),(R (R Z2959 u123 123) u125 125),Z4076⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z4130,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u95 Z1160 95),Z2045,Z3071⟩,⟨Z395,Z1369,Z2226,Z3521⟩,⟨Z616,Z1542,Z2367,Z3794⟩,⟨Z924,(R u98 Z1840 98),Z2733,(R (R Z3965 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4162,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1212,Z2064,(R u63 (R u61 Z3135 61) 63)⟩,⟨(R u65 Z443 65),Z1423,Z2255,Z3602⟩,⟨Z691,(R (R Z1630 u31 31) u64 64),Z2476,Z3863⟩,⟨(R u18 Z983 18),(R Z1900 u97 97),Z2793,Z4035⟩⟩,⟨⟨Z281,(R Z1260 u17 17),Z2117,Z3223⟩,⟨Z520,(R u95 Z1474 95),Z2274,Z3665⟩,⟨Z723,Z1746,(R (R Z2616 u55 55) u59 59),Z3912⟩,⟨Z1057,(R u98 Z1948 98),(R (R Z2910 u119 119) u128 128),Z4060⟩⟩,⟨⟨Z332,(R u82 Z1319 82),(R (R Z2191 u47 47) u59 59),Z3339⟩,⟨Z588,Z1514,Z2339,Z3756⟩,⟨Z818,(R Z1796 u97 97),Z2678,Z3935⟩,⟨(R u82 Z1109 82),Z2016,(R (R Z2964 u123 123) u125 125),Z4104⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4111,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1120 82),Z2025,Z2994⟩,⟨(R Z347 u79 79),(R u82 Z1329 82),Z2200,Z3399⟩,⟨Z597,Z1529,Z2345,Z3763⟩,⟨Z823,(R u34 Z1813 34),Z2690,Z3945⟩⟩,⟨⟨⟨Z139,Z4137,Z139,Z139⟩,Z1186,Z2053,Z3111⟩,⟨Z402,(R Z1391 u123 123),Z2233,Z3542⟩,⟨Z653,(R u127 (R u95 Z1583 95) 127),Z2374,Z3828⟩,⟨Z951,(R Z1877 u33 33),(R (R Z2750 u119 119) u125 125),(R (R Z3972 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z226 65),Z1223,Z2094,(R u63 (R u61 Z3140 61) 63)⟩,⟨(R u65 Z452 65),Z1432,Z2261,Z3618⟩,⟨Z706,(R u95 Z1637 95),(R (R Z2486 u111 111) u128 128),Z3881⟩,⟨(R u82 Z1007 82),(R u34 Z1911 34),(R Z2805 u114 114),Z4044⟩⟩,⟨⟨Z293,Z1274,(R u98 Z2145 98),(R Z3228 u125 125)⟩,⟨Z542,Z1481,Z2309,Z3686⟩,⟨Z791,Z1778,(R (R Z2641 u119 119) u123 123),Z3917⟩,⟨Z1069,(R (R Z1982 u47 47) u55 55),(R u61 Z2919 61),Z4067⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4119,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1135,Z2034,Z3001⟩,⟨Z353,Z1337,(R Z2218 u111 111),Z3488⟩,⟨Z606,Z1534,Z2358,Z3773⟩,⟨(R u18 Z894 18),(R u98 Z1827 98),(R Z2696 u114 114),Z3952⟩⟩,⟨⟨⟨Z175,Z4153,Z175,Z175⟩,Z1191,Z2057,(R (R Z3120 u123 123) u128 128)⟩,⟨Z406,Z1399,Z2240,Z3560⟩,⟨(R Z665 u79 79),(R u127 (R u95 Z1594 95) 127),Z2380,Z3832⟩,⟨Z962,Z1886,(R Z2778 u50 50),(R (R Z3978 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z233 65),Z1227,Z2103,(R u61 Z3184 61)⟩,⟨Z486,Z1438,Z2267,Z3633⟩,⟨Z716,(R Z1658 u128 128),Z2525,Z3900⟩,⟨(R u82 Z1011 82),(R u98 Z1932 98),(R (R Z2884 u55 55) u64 64),Z4049⟩⟩,⟨⟨Z303,(R Z1285 u81 81),(R u98 Z2154 98),Z3324⟩,⟨Z554,(R Z1498 u125 125),(R (R Z2325 u111 111) u125 125),Z3706⟩,⟨Z795,Z1782,Z2647,Z3924⟩,⟨(R u18 Z1081 18),(R Z2006 u111 111),Z2947,Z4073⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4127,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R Z1155 u31 31) u55 55),Z2042,(R Z3013 u114 114)⟩,⟨Z385,(R (R Z1366 u31 31) u59 59),(R (R Z2222 u111 111) u123 123),Z3496⟩,⟨Z613,Z1539,Z2363,Z3789⟩,⟨(R u82 Z910 82),(R u98 Z1837 98),(R u61 Z2709 61),Z3960⟩⟩,⟨⟨⟨Z187,Z4159,Z187,Z187⟩,Z1200,Z2061,(R u63 (R u61 Z3126 61) 63)⟩,⟨(R u65 Z434 65),Z1404,Z2252,Z3577⟩,⟨(R Z670 u79 79),Z1623,(R (R Z2458 u47 47) u64 64),Z3858⟩,⟨(R Z967 u81 81),Z1893,Z2787,Z4022⟩⟩,⟨⟨Z244,Z1231,(R Z2114 u97 97),Z3195⟩,⟨(R Z510 u66 66),Z1442,Z2271,Z3642⟩,⟨Z720,(R u98 Z1736 98),Z2594,Z3906⟩,⟨Z1038,(R u98 Z1942 98),(R (R Z2906 u119 119) u128 128),Z4055⟩⟩,⟨⟨Z319,(R u18 Z1303 18),(R u98 Z2161 98),Z3333⟩,⟨(R Z563 u79 79),Z1510,Z2329,Z3722⟩,⟨Z815,Z1792,Z2664,Z3930⟩,⟨(R u82 Z1103 82),Z2011,(R (R Z2960 u123 123) u125 125),Z4077⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z4131,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u95 Z1166 95),Z2046,(R (R Z3092 u59 59) u64 64)⟩,⟨Z398,Z1370,Z2228,Z3524⟩,⟨Z617,Z1545,Z2368,Z3813⟩,⟨Z935,(R u98 Z1841 98),Z2736,(R (R Z3966 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4163,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1213,Z2068,(R u63 (R u61 Z3136 61) 63)⟩,⟨(R u65 Z446 65),Z1424,Z2256,Z3613⟩,⟨Z700,(R (R Z1631 u31 31) u64 64),Z2479,Z3864⟩,⟨(R u82 Z997 82),(R Z1901 u97 97),Z2794,Z4038⟩⟩,⟨⟨Z282,Z1265,(R u34 Z2122 34),(R (R Z3224 u125 125) u128 128)⟩,⟨Z522,(R u95 Z1475 95),Z2275,Z3670⟩,⟨Z777,Z1751,(R (R Z2619 u55 55) u59 59),Z3913⟩,⟨Z1058,(R u98 Z1949 98),(R Z2911 u128 128),Z4061⟩⟩,⟨⟨Z333,(R u82 Z1322 82),(R (R Z2193 u47 47) u59 59),Z3353⟩,⟨Z590,Z1515,Z2341,Z3758⟩,⟨Z819,(R Z1798 u97 97),Z2679,Z3936⟩,⟨(R u82 Z1113 82),Z2017,Z2965,Z4105⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4112,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1121 82),Z2028,Z2995⟩,⟨(R Z350 u79 79),(R u82 Z1331 82),Z2205,Z3434⟩,⟨Z599,Z1530,Z2354,Z3764⟩,⟨(R Z824 u79 79),(R u34 Z1814 34),Z2691,Z3946⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4138,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1187,Z2054,Z3112⟩,⟨Z403,Z1394,Z2235,Z3543⟩,⟨Z654,(R u127 (R u95 Z1586 95) 127),Z2375,Z3829⟩,⟨Z952,Z1880,(R Z2751 u125 125),(R (R Z3975 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z227 65),Z1224,Z2096,(R u61 Z3149 61)⟩,⟨Z455,Z1433,Z2262,Z3619⟩,⟨Z713,(R u95 Z1640 95),(R Z2487 u128 128),Z3895⟩,⟨(R u82 Z1008 82),(R u34 Z1916 34),(R (R Z2880 u55 55) u64 64),Z4045⟩⟩,⟨⟨(R Z296 u66 66),Z1277,(R u98 Z2148 98),Z3317⟩,⟨Z546,(R u95 Z1484 95),Z2311,Z3690⟩,⟨Z792,Z1779,(R (R Z2642 u119 119) u123 123),Z3918⟩,⟨(R Z1070 u81 81),(R (R Z1983 u47 47) u55 55),(R u61 Z2930 61),Z4068⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4121,(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R Z1151 u31 31) u55 55),Z2039,Z3003⟩,⟨Z377,Z1341,(R (R Z2219 u111 111) u123 123),Z3489⟩,⟨Z607,Z1535,Z2359,Z3774⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1828 98),(R Z2697 u114 114),Z3955⟩⟩,⟨⟨⟨Z176,Z4154,Z176,Z176⟩,Z1192,Z2058,(R (R Z3122 u123 123) u128 128)⟩,⟨(R u1 Z414 1),Z1400,Z2241,Z3561⟩,⟨(R Z666 u79 79),(R u127 (R u95 Z1597 95) 127),Z2381,Z3848⟩,⟨Z963,Z1887,Z2781,(R (R Z3979 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z237 65),Z1228,Z2106,(R u61 Z3185 61)⟩,⟨Z489,Z1439,Z2268,Z3635⟩,⟨Z717,(R u34 Z1723 34),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3901⟩,⟨(R u82 Z1012 82),(R u98 Z1936 98),Z2897,Z4050⟩⟩,⟨⟨Z306,(R Z1287 u81 81),(R u98 Z2157 98),Z3325⟩,⟨Z558,Z1500,(R (R Z2326 u111 111) u125 125),Z3716⟩,⟨Z796,Z1789,Z2652,Z3925⟩,⟨(R u18 Z1083 18),(R (R Z2008 u111 111) u119 119),Z2948,Z4074⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4128,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u95 Z1157 95),Z2043,(R Z3015 u114 114)⟩,⟨Z387,(R (R Z1367 u31 31) u59 59),Z2223,Z3500⟩,⟨Z614,Z1540,Z2364,Z3791⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1838 98),(R u61 Z2720 61),(R (R Z3963 u15 15) u79 79)⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4160,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1202,Z2062,(R u63 (R u61 Z3127 61) 63)⟩,⟨(R u65 Z437 65),Z1406,Z2253,Z3578⟩,⟨Z671,(R (R Z1628 u31 31) u64 64),(R (R Z2459 u47 47) u64 64),Z3860⟩,⟨(R Z969 u81 81),Z1894,Z2788,Z4030⟩⟩,⟨⟨(R Z272 u2 2),Z1234,(R Z2115 u97 97),Z3220⟩,⟨Z512,Z1447,Z2272,Z3651⟩,⟨Z721,(R u98 Z1739 98),Z2604,Z3908⟩,⟨(R Z1048 u17 17),(R u98 Z1943 98),(R (R Z2907 u119 119) u128 128),Z4056⟩⟩,⟨⟨(R Z322 u15 15),(R u18 Z1308 18),Z2166,Z3335⟩,⟨(R Z564 u79 79),Z1512,Z2332,Z3724⟩,⟨Z816,(R Z1794 u97 97),Z2665,Z3931⟩,⟨(R u82 Z1107 82),Z2013,(R (R Z2961 u123 123) u125 125),Z4078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z128 65),Z4132,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1178 u119 119),Z2047,(R (R Z3093 u59 59) u64 64)⟩,⟨Z399,(R u95 Z1372 95),Z2229,Z3536⟩,⟨Z650,Z1546,Z2369,Z3817⟩,⟨Z936,Z1850,Z2745,(R (R Z3969 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4165,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1215,(R Z2089 u33 33),(R u63 (R u61 Z3137 61) 63)⟩,⟨(R u65 Z447 65),Z1428,Z2257,Z3614⟩,⟨Z701,(R u95 Z1633 95),(R (R Z2482 u111 111) u128 128),Z3866⟩,⟨(R u82 Z998 82),(R Z1903 u97 97),Z2795,Z4039⟩⟩,⟨⟨Z287,Z1267,(R u34 Z2125 34),(R (R Z3225 u125 125) u128 128)⟩,⟨Z528,(R u95 Z1476 95),Z2276,Z3680⟩,⟨Z788,Z1763,(R (R Z2620 u55 55) u59 59),Z3914⟩,⟨Z1059,(R u98 Z1950 98),Z2912,Z4062⟩⟩,⟨⟨Z336,(R u82 Z1323 82),(R (R Z2195 u47 47) u59 59),Z3375⟩,⟨Z593,Z1516,Z2342,Z3760⟩,⟨Z820,Z1799,Z2680,Z3937⟩,⟨(R u82 Z1114 82),Z2019,Z2978,Z4108⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
