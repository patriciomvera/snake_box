import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s2573984 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 117659958689846) (lf 90119) (lf 90119)) (lf 11342766217) (lf 5436448781) (lf 63228563054643)) (node (node (lf 783713206178758790) (lf 138553901154406) (lf 783713206178758790) (lf 783713206178758790)) (lf 132503030849705) (lf 6241853525) (lf 8389566557)) (node (lf 84628054252200188107210772) (lf 106115288719529) (lf 120960977617098) (lf 3440961)) (node (lf 88521357615255) (lf 106115557171361) (lf 15504007335) (lf 3416479))) (node (node (node (lf 10134560903) (lf 131953878499386) (lf 10134560903) (lf 10134560903)) (lf 102816082649227) (lf 1504245711217672206) (lf 68727597867093)) (node (lf 12013723795) (lf 102816485367955) (lf 1540279456911474758) (lf 3195139)) (node (lf 32437673615371) (lf 1531963) (lf 123709890978005) (lf 3490127)) (node (lf 53328528777241) (lf 56630687899719) (lf 1117024664621465800) (lf 1982578))) (node (node (node (lf 1812062219) (lf 123159127523406) (lf 1812062219) (lf 1812062219)) (lf 12684992683) (lf 123709085573325) (lf 2039991)) (node (lf 17044108140563) (lf 12148170901) (lf 53332287348761) (lf 3408159)) (node (lf 120407194820747) (lf 102816283967642) (lf 9298167940976811344076) (lf 3539297)) (node (lf 1008911880453062808) (lf 7047094345) (lf 139104396091627) (lf 136349643374616))) (node (node (node (lf 112161729912970) (lf 126458467762266) (lf 112161729912970) (lf 112161729912970)) (lf 792729753094504590) (lf 63227757748243) (lf 16712114393)) (node (lf 118208171548823) (lf 12282388631) (lf 123709622395033) (lf 3359023)) (node (lf 121508719763613) (lf 106115557138589) (lf 123709555343520) (lf 3457393)) (node (lf 96218610196615) (lf 120410416455883) (lf 1657386792259289136) (lf 100066161770526)))) (node (node (node (node (lf 1204359) (lf 128655075131446) (lf 1204359) (lf 1204359)) (lf 15637815465) (lf 15906480331) (lf 134706483716307)) (node (node (lf 3422724115) (lf 138554169589866) (lf 3422724115) (lf 3422724115)) (lf 864788446912544936) (lf 14564368595) (lf 68727329366077)) (node (lf 6789122479188201341064) (lf 106115288703129) (lf 990912328639266970) (lf 3547567)) (node (lf 87971601793174) (lf 106115490054320) (lf 66528037642343) (lf 1294366))) (node (node (node (lf 11208351879) (lf 113262583201856) (lf 11208351879) (lf 11208351879)) (lf 837765199746654346) (lf 114363102478534) (lf 139104664576181)) (node (lf 14161436819) (lf 133603213598867) (lf 119311441748119) (lf 3326211)) (node (lf 87421711769747) (lf 3959840811) (lf 139103053766869) (lf 3359063)) (node (lf 106113677910173) (lf 118211393167559) (lf 7315742795) (lf 86871619387416))) (node (node (node (lf 5033385995) (lf 133054732320846) (lf 5033385995) (lf 5033385995)) (lf 15906250925) (lf 132506252353743) (lf 1892567)) (node (lf 30238650327059) (lf 16443187381) (lf 66526963769417) (lf 3522847)) (node (lf 6862900449933387776138) (lf 35738221912093) (lf 1843297) (lf 3359079)) (node (lf 1482921) (lf 14027399367) (lf 139104127639725) (lf 102265050841116))) (node (node (node (lf 43433863536651) (lf 136354072559706) (lf 43433863536651) (lf 43433863536651)) (lf 96218677297294) (lf 133605361361107) (lf 1024115)) (node (lf 100615985488019) (lf 31339772813337) (lf 9150593986187843240088) (lf 3522863)) (node (lf 8117414157133615939732) (lf 139101174472861) (lf 133606435250403) (lf 3309941)) (node (lf 127005338427527) (lf 129207314800843) (lf 132506789224625) (lf 117658348077086)))) (node (node (node (node (lf 1006706695) (lf 138550679928886) (lf 1006706695) (lf 1006706695)) (lf 58827026571307) (lf 14027432077) (lf 16309313715)) (node (node (lf 5570224147) (lf 136355683172466) (lf 5570224147) (lf 5570224147)) (lf 1080969475564863656) (lf 14832836821) (lf 139104127525053)) (node (lf 7969822190145161576584) (lf 136902151184553) (lf 53332555817037) (lf 3342661)) (node (lf 1318945) (lf 696397) (lf 13282196226605859799080) (lf 1572928))) (node (node (node (lf 13356032135) (lf 126456722931776) (lf 13356032135) (lf 13356032135)) (lf 3288703019) (lf 1712209) (lf 1135043461982863572)) (node (lf 86321931657363) (lf 4094074931) (lf 14430036119) (lf 3514795)) (node (lf 102814874558611) (lf 103916399648923) (lf 139103053766813) (lf 3539287)) (node (lf 123708011454623) (lf 127007083520135) (lf 129207851638955) (lf 113259898847256))) (node (node (node (lf 10403045515) (lf 123159664394326) (lf 10403045515) (lf 10403045515)) (lf 1433647) (lf 1080978823360118984) (lf 2039929)) (node (lf 47830836371463) (lf 9002857885867424759956) (lf 123709622509769) (lf 3260709)) (node (lf 51129237069845) (lf 106115557187757) (lf 1585320401323032608) (lf 3539303)) (node (lf 30239724216359) (lf 14564335817) (lf 1080994218401956012) (lf 119857237147676))) (node (node (node (lf 43433863667727) (lf 131956428636256) (lf 43433863667727) (lf 43433863667727)) (lf 35737416622121) (lf 133605361344659) (lf 942187)) (node (lf 118208171532423) (lf 31339772715033) (lf 6241869907) (lf 3359031)) (node (lf 1302559) (lf 9298010295745849426076) (lf 1892455) (lf 3424633)) (node (lf 1384489) (lf 981897982156300426) (lf 132506722107568) (lf 128653464518686)))) (node (node (node (node (lf 4764852231) (lf 119859250413626) (lf 4764852231) (lf 4764852231)) (lf 102816082665643) (lf 1695823) (lf 2007157)) (node (lf 10403094675) (lf 32439284424723) (lf 14832803989) (lf 139104060407996)) (node (lf 17044376608779) (lf 9150449853405433594008) (lf 53332555767837) (lf 3342667)) (node (lf 35736342749209) (lf 1745101) (lf 136905372803273) (lf 1835104))) (node (node (node (lf 110512261243017) (lf 136352327729216) (lf 110512261243017) (lf 110512261243017)) (lf 3288702989) (lf 62127843434569) (lf 1135043461982617780)) (node (lf 954848893111279762) (lf 7852204085) (lf 66526426882133) (lf 3522841)) (node (lf 120409073885339) (lf 103366643826858) (lf 123709890863261) (lf 3440993)) (node (lf 123708011454617) (lf 1035945575865450695) (lf 1062978719843958954) (lf 126454038577176))) (node (node (node (lf 13624369291) (lf 133055269191766) (lf 13624369291) (lf 13624369291)) (lf 1360112928808026126) (lf 1728595) (lf 1693419988130267192)) (node (lf 100615582834835) (lf 1396146674501730326) (lf 136904298930389) (lf 3309863)) (node (lf 103914654638235) (lf 139100906021045) (lf 123709890896033) (lf 3244397)) (node (lf 56628003266567) (lf 14564270217) (lf 62129454063665) (lf 131951865233436))) (node (node (node (lf 96217938911367) (lf 128658296356966) (lf 96217938911367) (lf 96217938911367)) (lf 62126769446953) (lf 1089990970954113170) (lf 876603)) (node (lf 7896026202252887867526) (lf 66524816023577) (lf 121510733439179) (lf 3522871)) (node (lf 1288047087694594070) (lf 1441187618913452080) (lf 1612345848116068390) (lf 3539321)) (node (lf 7046832169) (lf 5436448843) (lf 7852679219) (lf 138549069316126))))) (node (node (node (node (node (lf 155659) (lf 119858981978166) (lf 155659) (lf 155659)) (lf 15637749927) (lf 7315628109) (lf 16443662563)) (node (node (lf 927828394254614662) (lf 131957099724906) (lf 927828394254614662) (lf 927828394254614662)) (lf 132504104607919) (lf 5973385237) (lf 8389566525)) (node (lf 84628054252200188107210760) (lf 106115288719513) (lf 990912328639266970) (lf 3473729)) (node (lf 88521357615247) (lf 106115557105825) (lf 15503777959) (lf 3383707))) (node (node (node (lf 11208302727) (lf 133053390143546) (lf 11208302727) (lf 11208302727)) (lf 129205167055019) (lf 114912858300559) (lf 13724936101522781667380)) (node (lf 14161207443) (lf 133603213615283) (lf 1540279456911474710) (lf 3227907)) (node (lf 50029859659787) (lf 4094124083) (lf 123709890977997) (lf 3539279)) (node (lf 53330676293661) (lf 56630687948871) (lf 1117020816129196200) (lf 2031736))) (node (node (node (lf 2885804043) (lf 126457662455886) (lf 2885804043) (lf 2885804043)) (lf 15906218155) (lf 132505178595533) (lf 1990887)) (node (lf 30238650343447) (lf 16443154611) (lf 66526426882121) (lf 3440927)) (node (lf 120409073901723) (lf 1548349) (lf 8265136760400524181660) (lf 3162467)) (node (lf 434217) (lf 5436416009) (lf 132507057873101) (lf 138548666662936))) (node (node (node (lf 1171471) (lf 128657491050586) (lf 1171471) (lf 1171471)) (lf 96768768688294) (lf 12470512453668838203410) (lf 16712114361)) (node (lf 100615582834823) (lf 828762948696850582) (lf 136904298930329) (lf 3440943)) (node (lf 121508719730837) (lf 139101174472885) (lf 1013430876934635680) (lf 3482023)) (node (lf 127005338443943) (lf 129206509478091) (lf 132507057856721) (lf 102265185058846)))) (node (node (node (node (lf 1204363) (lf 131953610063926) (lf 1204363) (lf 1204363)) (lf 15637881001) (lf 13758980237) (lf 134706483716275)) (node (node (lf 5570207763) (lf 133057014022256) (lf 5570207763) (lf 5570207763)) (lf 1080961229026328744) (lf 14832804051) (lf 139104664527069)) (node (lf 7969714099905612644488) (lf 136902151184565) (lf 120410617757850) (lf 3178821)) (node (lf 87971601793166) (lf 106115490054304) (lf 66528037642313) (lf 1425454))) (node (node (node (lf 13355835527) (lf 117660629778496) (lf 13355835527) (lf 13355835527)) (lf 1053944579064430763) (lf 114363102478478) (lf 139104933028053)) (node (lf 7748434236364146507923) (lf 837769598330101906) (lf 14564384919) (lf 3350935)) (node (lf 87421711769739) (lf 3959840795) (lf 121510733455517) (lf 3424599)) (node (lf 123705863954589) (lf 127007486189767) (lf 130307900334283) (lf 100065759117336))) (node (node (node (lf 9597722763) (lf 136353267253326) (lf 9597722763) (lf 9597722763)) (lf 12684992653) (lf 132506252353741) (lf 1892535)) (node (lf 47830836371475) (lf 12685058197) (lf 66526963769369) (lf 3178789)) (node (lf 8043492070650799079562) (lf 68723839311901) (lf 1585320401323098192) (lf 3424615)) (node (lf 1482925) (lf 14564270279) (lf 139104396091597) (lf 105563585773596))) (node (node (node (lf 25840603750407) (lf 138553095848026) (lf 25840603750407) (lf 25840603750407)) (lf 1450033) (lf 120410819158163) (lf 1024107)) (node (lf 118208171532435) (lf 35737953558569) (lf 9150562459341049888920) (lf 3277107)) (node (lf 8117414157133615939724) (lf 139100905971869) (lf 15705358563) (lf 3342709)) (node (lf 1035927981531660455) (lf 120410416439435) (lf 132506990739664) (lf 119857371365406)))) (node (node (node (node (lf 2617319431) (lf 105565599039546) (lf 2617319431) (lf 2617319431)) (lf 58827831894059) (lf 15906611405) (lf 16309182643)) (node (node (lf 3422773267) (lf 138554706460786) (lf 3422773267) (lf 3422773267)) (lf 1466419) (lf 16443449557) (lf 139104597410012)) (node (lf 7969822190145161560200) (lf 136902151184537) (lf 68725987057755) (lf 3162439)) (node (lf 18144022470681) (lf 178126521466952) (lf 136905372803303) (lf 1687630))) (node (node (node (lf 7305658333200028598407) (lf 128655746220096) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 4094009387) (lf 53331750412365) (lf 1135043461982863540)) (node (lf 99516339658901) (lf 7852171315) (lf 972895731106496662) (lf 3547567)) (node (lf 120407060603027) (lf 103916399583387) (lf 139103322218709) (lf 3244381)) (node (lf 106113677893785) (lf 127008023109831) (lf 129758144512202) (lf 117657945423896))) (node (node (node (lf 11476787339) (lf 126458199326806) (lf 11476787339) (lf 11476787339)) (lf 1360113478899417126) (lf 1080987069898670284) (lf 66528306077753)) (node (lf 47832447049751) (lf 1499191) (lf 136904298930391) (lf 3309861)) (node (lf 51131384569883) (lf 106115557187741) (lf 1585320401054597152) (lf 3211625)) (node (lf 56628003282983) (lf 15638077641) (lf 1135037413930401964) (lf 123155772080156))) (node (node (node (lf 96217938911371) (lf 133055940280416) (lf 96217938911371) (lf 96217938911371)) (lf 62125695688745) (lf 981902380739747986) (lf 942171)) (node (lf 118209782210711) (lf 66524279136281) (lf 6241869851) (lf 3424567)) (node (lf 18144022454287) (lf 9298023808193998979228) (lf 57731273252903) (lf 3449251)) (node (lf 3288670247) (lf 1053955576194228362) (lf 1990771) (lf 131951999451166)))) (node (node (node (node (lf 2617434119) (lf 123157785346106) (lf 2617434119) (lf 2617434119)) (lf 129204361732267) (lf 1504246261309063238) (lf 68727597867123)) (node (lf 12013707411) (lf 63225610002451) (lf 16443416725) (lf 1139544861982818492)) (node (lf 32437673631771) (lf 9150418326558640242840) (lf 53332555702301) (lf 3359055)) (node (lf 53328528793625) (lf 14228750536) (lf 136905372803241) (lf 1884262))) (node (node (node (lf 92369178402950) (lf 138551351017536) (lf 92369178402950) (lf 92369178402950)) (lf 7315267629) (lf 62128917192783) (lf 2040051)) (node (lf 954862087250813074) (lf 7852236853) (lf 48934106603545) (lf 3244315)) (node (lf 102815008776339) (lf 103366643826842) (lf 139103322218653) (lf 3473761)) (node (lf 864779649745649816) (lf 963883583378350214) (lf 129207784521898) (lf 128653061865496))) (node (node (node (lf 13624500363) (lf 136353804124246) (lf 13624500363) (lf 13624500363)) (lf 97318524510375) (lf 63227757764691) (lf 1693419988130136120)) (node (lf 118207768879251) (lf 1396146124410372118) (lf 123709622493337) (lf 3326247)) (node (lf 121506840682651) (lf 103916399599773) (lf 123709823844560) (lf 3285391)) (node (lf 10846928735012546469894) (lf 8560262142083443769480) (lf 1657386792527921232) (lf 133051376877596))) (node (node (node (lf 113810124955783) (lf 131956831289446) (lf 113810124955783) (lf 113810124955783)) (lf 106114751783085) (lf 6241820755) (lf 745531)) (node (lf 7896026205551489900678) (lf 106115288719541) (lf 121510733439131) (lf 3277117)) (node (lf 1288047087694594062) (lf 1441187618913452064) (lf 1612345298024710182) (lf 3187075)) (node (lf 7046897705) (lf 7315497035) (lf 64329148424243) (lf 102266795671606))))) (node (node (node (node (node (lf 141838208024582) (lf 123157516910646) (lf 141838208024582) (lf 141838208024582)) (lf 12416589993) (lf 14027432139) (lf 16443662547)) (node (node (lf 927837190347636870) (lf 133056611369066) (lf 927837190347636870) (lf 927837190347636870)) (lf 132504104607917) (lf 6241820693) (lf 8389501021)) (node (lf 101715631349911) (lf 136902151184567) (lf 120960977617050) (lf 3506497)) (node (lf 88521357582479) (lf 106115288670369) (lf 1044962122311188646) (lf 1245208))) (node (node (node (lf 13355786375) (lf 136351925076026) (lf 13355786375) (lf 13355786375)) (lf 129204361715851) (lf 114912858267791) (lf 139104933028083)) (node (lf 12013756563) (lf 102816619585683) (lf 1540279456911376406) (lf 3285391)) (node (lf 50031738740763) (lf 4094124075) (lf 139103322218715) (lf 3293523)) (node (lf 53330676293657) (lf 12027736546106405347334) (lf 1925227) (lf 2064508))) (node (node (node (lf 5033287691) (lf 128656685744206) (lf 5033287691) (lf 5033287691)) (lf 12685025453) (lf 123709085573321) (lf 1990871)) (node (lf 47830836387863) (lf 12685090997) (lf 66526426882073) (lf 3473695)) (node (lf 120409073868947) (lf 35738222026781) (lf 9298154428528259072156) (lf 3309923)) (node (lf 160532187676712) (lf 7047159881) (lf 132507057873069) (lf 86871887822876))) (node (node (node (lf 25840603750411) (lf 131956025983066) (lf 25840603750411) (lf 25840603750411)) (lf 96768768688270) (lf 120410953392339) (lf 136905641238713)) (node (lf 118207768879239) (lf 1515577) (lf 136903761928345) (lf 3457327)) (node (lf 6936696433977169445004) (lf 106115557073053) (lf 1859683) (lf 3506545)) (node (lf 127004935774343) (lf 129207314784459) (lf 132507057856689) (lf 105563719991326)))) (node (node (node (node (lf 9799024774) (lf 133053121708086) (lf 9799024774) (lf 9799024774)) (lf 8560118009301034123400) (lf 14832771277) (lf 134706483585203)) (node (node (lf 1812127763) (lf 136355548954736) (lf 1812127763) (lf 1812127763)) (lf 1080969475564880044) (lf 16443416787) (lf 139104664527037)) (node (lf 7969822190145161576596) (lf 136901614280857) (lf 1810525) (lf 3227973)) (node (lf 87971601760398) (lf 106115489988768) (lf 13282160193960348811304) (lf 1490998))) (node (node (node (lf 11208417415) (lf 119859653066816) (lf 11208417415) (lf 11208417415)) (lf 1053937981860438154) (lf 114363102445710) (lf 139104933028021)) (node (lf 29139004497941) (lf 1089971177462849682) (lf 118211661586583) (lf 3449251)) (node (lf 102815008792731) (lf 3959775259) (lf 139103053766861) (lf 3473751)) (node (lf 106113677910169) (lf 113812943986823) (lf 130307900334251) (lf 102264782405656))) (node (node (node (lf 10403029131) (lf 138552290541646) (lf 10403029131) (lf 10403029131)) (lf 15906349229) (lf 132506252353737) (lf 1761463)) (node (lf 47832446984211) (lf 16443220149) (lf 123709622509781) (lf 3195173)) (node (lf 8043618171440365453450) (lf 95509714816837451367415836) (lf 12986944727638820388896) (lf 3457383)) (node (lf 12081004712) (lf 15638012103) (lf 139104396091565) (lf 113260167282716))) (node (node (node (lf 43432789794823) (lf 126458870415456) (lf 43432789794823) (lf 43432789794823)) (lf 35737416622125) (lf 133605361377491) (lf 1024091)) (node (lf 118209782145171) (lf 35737953558553) (lf 9150593986187843141784) (lf 3309875)) (node (lf 8117414155484147122316) (lf 139100905906333) (lf 16242229475) (lf 3252619)) (node (lf 1035923583082487942) (lf 129206509461643) (lf 132506990739632) (lf 123155906297886)))) (node (node (node (node (lf 1543626759) (lf 113262180548666) (lf 1543626759) (lf 1543626759)) (lf 58827026554891) (lf 14832738445) (lf 133605898215603)) (node (node (lf 5570453523) (lf 138555109113976) (lf 5570453523) (lf 5570453523)) (lf 32439284441139) (lf 14564368533) (lf 139104597409980)) (node (lf 1269787) (lf 136901614182553) (lf 53332555816989) (lf 3293511)) (node (lf 35736342749213) (lf 1679561) (lf 132506789404873) (lf 1753174))) (node (node (node (lf 92919001325703) (lf 131954281152576) (lf 92919001325703) (lf 92919001325703)) (lf 7315234859) (lf 62127843434573) (lf 1117027414004367540)) (node (lf 117108525703317) (lf 4094107701) (lf 1777753) (lf 3424537)) (node (lf 102814874558603) (lf 102816351084699) (lf 123709890928797) (lf 3318163)) (node (lf 123705863938201) (lf 118211393151111) (lf 129758144512170) (lf 119856968712216))) (node (node (node (lf 13624270987) (lf 128657222615126) (lf 13624270987) (lf 13624270987)) (lf 1360113478899417102) (lf 1080987069898670280) (lf 66527500640313)) (node (lf 47832446984199) (lf 1396146674501828646) (lf 123709622509721) (lf 3326245)) (node (lf 85837127663781805736280084) (lf 139101174472891) (lf 123709890961617) (lf 3309929)) (node (lf 30239724199943) (lf 14027399305) (lf 1135039063399170220) (lf 126454307012636))) (node (node (node (lf 113810124955787) (lf 136354475212896) (lf 113810124955787) (lf 113810124955787)) (lf 62126769446959) (lf 1089988771796639890) (lf 942139)) (node (lf 6715326495144419672198) (lf 66524816023605) (lf 6107586635) (lf 3473719)) (node (lf 17044242358287) (lf 1581121) (lf 1612345848116297798) (lf 3473785)) (node (lf 3825541159) (lf 1053962173263995018) (lf 7852679267) (lf 133051511095326)))) (node (node (node (node (lf 4765048839) (lf 126456320278586) (lf 4765048839) (lf 4765048839)) (lf 102815948431499) (lf 1504246261309063182) (lf 66528306159701)) (node (lf 14161191059) (lf 11289920815357093109778) (lf 9003002018649834406036) (lf 3162371)) (node (lf 50029859676187) (lf 9150449853405433495704) (lf 68725987057693) (lf 3440975)) (node (lf 53330676293663) (lf 1630279) (lf 132506789159081) (lf 1917034))) (node (node (node (lf 109962438189190) (lf 117661569302606) (lf 109962438189190) (lf 109962438189190)) (lf 7315365933) (lf 62128917192781) (lf 2040039)) (node (lf 954862087519248530) (lf 12416622771) (lf 53332287348809) (lf 3391773)) (node (lf 120407194820755) (lf 103366643761306) (lf 139103053717661) (lf 3490145)) (node (lf 1008894837821505688) (lf 1035945575462789254) (lf 1941613) (lf 131951596797976))) (node (node (node (lf 95118293049483) (lf 138552827412566) (lf 95118293049483) (lf 95118293049483)) (lf 97318524510351) (lf 47834460741651) (lf 1693419987324829752)) (node (lf 87421443301511) (lf 101717107957927) (lf 136903762026649) (lf 3162411)) (node (lf 103914386186389) (lf 139100906021037) (lf 123709823844512) (lf 3375473)) (node (lf 10847144907794660253702) (lf 1663051) (lf 1657386792527921200) (lf 136349911810076))) (node (node (node (lf 113811198697607) (lf 133056342933606) (lf 113811198697607) (lf 113811198697607)) (lf 132503030849709) (lf 7852433491) (lf 13946297028757492023354)) (node (lf 7896026205551422750854) (lf 101717107974297) (lf 121510733373595) (lf 3350935)) (node (lf 1288047087694561294) (lf 1441187618913386528) (lf 15638257891) (lf 3219847)) (node (lf 11879653543) (lf 6241787981) (lf 7718330419) (lf 105565330604086))))) (node (node (node (node (node (lf 1138823) (lf 126456051843126) (lf 1138823) (lf 1138823)) (lf 11879653513) (lf 14832738507) (lf 16443662515)) (node (node (lf 1812111379) (lf 136355146301546) (lf 1812111379) (lf 1812111379)) (lf 132504104607913) (lf 7852433429) (lf 8389369917)) (node (lf 101715094462601) (lf 101717107875993) (lf 120960977551514) (lf 3522881)) (node (lf 87421577519247) (lf 869298094524989600) (lf 1908841) (lf 1277980))) (node (node (node (lf 10134610055) (lf 138550948364346) (lf 10134610055) (lf 10134610055)) (lf 129205167022219) (lf 113813078204559) (lf 139104664576213)) (node (lf 14161240211) (lf 133603213631667) (lf 1540278906820018198) (lf 3293443)) (node (lf 85232590957988797898440714) (lf 4094124059) (lf 123709890977949) (lf 3342675)) (node (lf 88521357631641) (lf 12027736550504451858438) (lf 7315742819) (lf 85772107743256))) (node (node (node (lf 2885902347) (lf 131955220676686) (lf 2885902347) (lf 2885902347)) (lf 11879686285) (lf 132505178595529) (lf 1990839)) (node (lf 47832447000599) (lf 12416622741) (lf 66526963769429) (lf 3490079)) (node (lf 120409073868939) (lf 35738221977629) (lf 9298167940976408625308) (lf 3342691)) (node (lf 1417385) (lf 7047028745) (lf 139104127639757) (lf 100066027552796))) (node (node (node (lf 43432789794827) (lf 133055537627226) (lf 43432789794827) (lf 43432789794827)) (lf 96768768655502) (lf 133605092925651) (lf 1121530463204868280)) (node (lf 118209782161559) (lf 35737953558581) (lf 9150593986187843240136) (lf 3506479)) (node (lf 8117288054694580748428) (lf 139101174472877) (lf 194621209395299) (lf 3539313)) (node (lf 100617059360903) (lf 120410282221707) (lf 132507057660081) (lf 113260301500446)))) (node (node (node (node (lf 1105927) (lf 136351656640566) (lf 1105927) (lf 1105927)) (lf 1400875) (lf 15906513101) (lf 16309313747)) (node (node (lf 3422740499) (lf 138554572243056) (lf 3422740499) (lf 3422740499)) (lf 1080969475564880040) (lf 14295916693) (lf 139104664395965)) (node (lf 7969822186296669536392) (lf 106115288604825) (lf 53332555817045) (lf 3293509)) (node (lf 87421510402190) (lf 106115221553312) (lf 13282196222757367775272) (lf 1523770))) (node (node (node (lf 13355901063) (lf 123158187999296) (lf 13355901063) (lf 13355901063)) (lf 1053944578930204810) (lf 113813011087502) (lf 139104664330421)) (node (lf 46731190542357) (lf 3825639475) (lf 14430134423) (lf 3482023)) (node (lf 120407194837147) (lf 103916399648939) (lf 121510733389981) (lf 3490135)) (node (lf 123705863954585) (lf 118210990497927) (lf 130307900137643) (lf 105563317338136))) (node (node (node (lf 13624254603) (lf 119861129461846) (lf 13624254603) (lf 13624254603)) (lf 15906218125) (lf 1008921229322191048) (lf 1117025763931635894)) (node (lf 30238650327047) (lf 16443154581) (lf 119311441764505) (lf 3227941)) (node (lf 8043618172539877081226) (lf 106115557187765) (lf 1585320401323098144) (lf 3506535)) (node (lf 1368103) (lf 13490512009) (lf 139104127393965) (lf 117658213859356))) (node (node (node (lf 43433863536647) (lf 128657893703776) (lf 43433863536647) (lf 43433863536647)) (lf 62125695688749) (lf 120410953375891) (lf 1024059)) (node (lf 100615985488007) (lf 66524816023607) (lf 1794139) (lf 3326259)) (node (lf 8117414157133615890572) (lf 7084401006900703232156) (lf 16242262243) (lf 3375481)) (node (lf 1035927981128999046) (lf 129207314768011) (lf 132506990543024) (lf 126454441230366)))) (node (node (node (node (lf 2617368583) (lf 117660227125306) (lf 2617368583) (lf 2617368583)) (lf 10994736881380184383498) (lf 15906480269) (lf 1099011914909499570)) (node (lf 10134659219) (lf 63225610018867) (lf 16443482325) (lf 139104597278908)) (node (lf 17044376608787) (lf 9150449853405433594024) (lf 68725718605853) (lf 3162443)) (node (lf 53328528793629) (lf 1745097) (lf 132506789404841) (lf 1785946))) (node (node (node (lf 110511187370119) (lf 133053792796736) (lf 110511187370119) (lf 110511187370119)) (lf 4094042157) (lf 53331750412361) (lf 1135041812513849524)) (node (lf 117110136316053) (lf 3825639445) (lf 53332287348821) (lf 3490073)) (node (lf 120407060603019) (lf 846779546229620890) (lf 139103322218701) (lf 3375457)) (node (lf 123708011454621) (lf 127007486173319) (lf 129758144315562) (lf 123155503644696))) (node (node (node (lf 11476885643) (lf 131955757547606) (lf 11476885643) (lf 11476885643)) (lf 1360113478899384334) (lf 1080987069898653896) (lf 1693419988130267224)) (node (lf 87421443301523) (lf 1396146674501828630) (lf 119311441666201) (lf 3211559)) (node (lf 85837127663781805736280076) (lf 103916399665309) (lf 123709890961569) (lf 3342697)) (node (lf 56628540203047) (lf 15638143177) (lf 1974385) (lf 128653330300956))) (node (node (node (lf 113811198697611) (lf 138553498501216) (lf 113811198697611) (lf 113811198697611)) (lf 62126769446957) (lf 1089990970819895442) (lf 876635)) (node (lf 7896026205551489900690) (lf 66524816023593) (lf 6107586587) (lf 3506487)) (node (lf 10551681742394114621454) (lf 35738222010417) (lf 1612345848116297766) (lf 3506553)) (node (lf 3825606697) (lf 1679437) (lf 7852679251) (lf 136350046027806)))) (node (node (node (node (lf 9597689991) (lf 128655343566906) (lf 9597689991) (lf 9597689991)) (lf 129205167038635) (lf 1504246261309030414) (lf 66528306159669)) (node (lf 10403111059) (lf 102816619602099) (lf 1761367) (lf 3187075)) (node (lf 32437673615379) (lf 9150449853405299277976) (lf 105181121517887267174711324) (lf 3457359)) (node (lf 35736342732825) (lf 47834058006599) (lf 136904835670185) (lf 1966192))) (node (node (node (lf 1138699) (lf 119860592590926) (lf 1138699) (lf 1138699)) (lf 11879686315) (lf 62128917192777) (lf 2040023)) (node (lf 1237015) (lf 12685058227) (lf 66526963769431) (lf 3359007)) (node (lf 102815008776331) (lf 846779546229620890) (lf 139103053652125) (lf 3514795)) (node (lf 1008911880453079196) (lf 5973352521) (lf 13429788191944845393964) (lf 133051108442136))) (node (node (node (lf 112711552966797) (lf 123159932829786) (lf 112711552966797) (lf 112711552966797)) (lf 96218744414351) (lf 63228026216531) (lf 16712114409)) (node (lf 100615985504407) (lf 12416639155) (lf 136904298930377) (lf 3244331)) (node (lf 121506572230805) (lf 139100906021021) (lf 123709823778976) (lf 3441009)) (node (lf 100617059377319) (lf 12175328519691929477130) (lf 1657386792527724592) (lf 138548935098396))) (node (node (node (lf 113811198828687) (lf 136354877866086) (lf 113811198828687) (lf 113811198828687)) (lf 106114751783081) (lf 5704933397) (lf 2072701)) (node (lf 1253401) (lf 136901614297269) (lf 120410684874907) (lf 3375425)) (node (lf 1288046537603203086) (lf 1441187618644951072) (lf 15504007367) (lf 3342715)) (node (lf 12416524455) (lf 7315529805) (lf 7718199347) (lf 113261912113206))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x225e3c582750f21 0xe6a44cc43b0835 0xf24215489b87a2 0x394006489d885e) (w 0x228644b85e0913f 0x1bfc451c7830e91 0x1afe3c186be914b 0x22a60bc88a78dfe)) (q (w 0x1d2c455c7730dc5 0x21b42c48874915b 0x22c626587b8915f 0x1e0c37f48b38b12) (w 0x21c426587bc916b 0x4940bc48b7911a 0x22ee02980809173 0x1d3432c86af0ee9))) (q (q (w 0x1c1e35987068eeb 0x1b0a45ec4cb0f09 0x21b245fc74b0ee6 0x1c12458c87f1162) (w 0x2306363837f0d62 0x1c04461c7730ee1 0xdfc463c659118b 0x1dc43b9875e9193)) (q (w 0x232e26b839a8ebf 0x1dba466c7830dc1 0x1dcc39c48cf8d7e 0x154c3b8c77111a3) (w 0x23560ce855291a7 0x3246bc5890cad 0x1cda46cc0a1004e 0x23760be88db8d7e)))) (q (q (q (w 0x237e434867b1049 0x23863f5867b0fc5 0x1cda471c7830edd 0x228c3b748e58f06) (w 0x219433d882091cf 0x218433d881c91d3 0x196c462837e91d7 0x23be357874c91db)) (q (w 0x1bc2370c8b50dc1 0xfa428048b591c6 0x1dd63ba857691c7 0x10b4478c4051135) (w 0x23d63c1875c91e7 0x1d62364c6b30d91 0x16fc36787598eda 0x16fc3ac870c91ef))) (q (q (w 0x88c13445bf8726 0x23e60eb82528eb3 0xdfa47dc8cd0eb9 0x1d8c36248fd84ea) (w 0x19ec3cb48ff8dca 0x7f40f749018f1e 0x217a481c26504d2 0x3740c649058cf6)) (q (w 0x19dc33c8818920f 0x23ce479842e9213 0x1e62450c5891141 0x69c3e7490b833a) (w 0x132c42787b30a2a 0x6442a98551097e 0x154c32a85e08f9f 0x1bfc39b875d06fe))))) (q (q (q (q (w 0x243e154800c921b 0xb52488c0f3031d 0x23d43a4491385de 0x99402a85b68e93) (w 0x245e47f817a922b 0x1a5248cc2bd0555 0x63248dc2410486 0x149441d491d8362)) (q (w 0x17aa48fc82d105e 0xda40b549218b82 0x157c24488f09247 0x249628385050aba) (w 0x5f2493c5c10b65 0x732494c37d114e 0x13842b0492b8612 0x24be2248560925b))) (q (q (w 0x632498c35f0675 0x1fc0c5493381c2 0x24de039800c926b 0x1c1449cc73f0e79) (w 0x1c7e3b1871e9277 0x15823b1c287071d 0x1cfc390493d889a 0x73249fc6e70e43)) (q (w 0x914143894186c6 0x251635686f29287 0x5dc4a3c8db0aa1 0x4cc09b800c82ef) (w 0x4c409a800c9293 0x206433688269297 0x206c1af8876929b 0x252c4a48818929f)))) (q (q (q (w 0x254e355871092a3 0x14cc4aac4450735 0x255e2ae85610a6e 0x25524acc3b30851) (w 0x11042af49558a46 0x138426d839b0a6e 0x14cc1cd495b92ae 0x9241c6495d8a6e)) (q (w 0x25861b3869912bf 0x141a495c30f1255 0x232a4b1c52d07c2 0x11c400644cf899e) (w 0x259629289249197 0x95c372c6af0dc9 0x1d400649678e06 0x25ae220839a92d3))) (q (q (w 0xb624b6c7830de1 0x231432d496f916a 0x25ce4b686fe92e3 0x1ac437b497585b2) (w 0x25e636382d912ef 0x14942af88f10a01 0x25f63b9872a92f7 0x2606252897f8d86)) (q (w 0x1dbc394c7830e51 0x26164a286c29307 0xe6c31a840f0d25 0x1b1c4bb82da930f) (w 0x262e04f80fc9313 0xe32359c6b30dd1 0x26361b386e984f6 0x203a4c7c52d0735)))))) (q (q (q (q (q (w 0x26464028801097e 0x1b1a4c9c7290e6d 0xbbc43a46b18d62 0x732363c805105e) (w 0x265e1a7899584fe 0x266609f80750315 0x9924cdc27b0399 0x1a94375499d80fe)) (q (w 0xe4a352c6d1053a 0xc3c0e646eb8e16 0x71435586d4933f 0xe4c15b87110d57) (w 0x1b560518504856f 0x6224d0c0730315 0x269609d89a381ae 0x266a4d3c1470679))) (q (q (w 0x8fc19c499b84fe 0xcea4d4c3510712 0x233439b49ab86aa 0x26be49d837c935b) (w 0x324d8c143031d 0x4ec00649b38442 0x98a4dbc13f136b 0x1cc0c749b98446)) (q (w 0x88c2db49bb827e 0x26fe03f818e937b 0x7124e0c2830711 0xfac00648f791ee) (w 0x27164b3837c9387 0x1c6a4e3c13d0019 0x272639b87838f06 0x1d2c2bc49cb883e)))) (q (q (q (w 0x273e38f86c4939b 0x1bca356c6ad1399 0xa141c646f39156 0x2f24e6c3671157) (w 0x2746165849902c6 0x218a4e9c98102f9 0x2426484881f0cf6 0x1f524e8c09713a1)) (q (w 0x22224eac81d068a 0x15e24ebc7d70696 0x23040be49d98b12 0x12640af80bc9183) (w 0xb0405e415f8132 0x95c47f817c93b7 0x17b41e985a293bb 0x9fc13349df8bde))) (q (q (w 0x46c3ea49e183be 0xce24f1c81d0fde 0x1d824f2c34f053e 0x145c42f49e78d5e) (w 0x16da28bc7d310ee 0x17524f4c241049a 0xe6422b49eb881e 0xbc00649ed872e)) (q (w 0x27c61db842c93df 0xc6618e81c90631 0xc760e381cb0635 0xce419e80a50559) (w 0x27d620283f493e7 0x174a4fbc5ed10e1 0x27e62f885ed081e 0x6224fdc5a30be1))))) (q (q (q (q (w 0x27fe07089fd834e 0xc5a500c4650965 0xfca501c1c70396 0x2816282850b080e) (w 0xa22503c2a50675 0x1ec0064a09840a 0x200c0eb88609417 0x283e1da842e941b)) (q (w 0xdc24b4c07b12d1 0x3ac0064a11858a 0x10b250ac0f11427 0xb1419d4a178862) (w 0x8fc0e64a19857a 0x287637982589437 0xcec1a082410459 0x28863bd869c943f))) (q (q (w 0x288e0e280050d96 0x196a10ac211042a 0xd0c19d4a258996 0x28a603b800c944f) (w 0x125405e4a2b80fa 0x28be1ec803c945b 0x28c631e863f10a5 0x28ce44382ef1065)) (q (w 0x28d6400864710b1 0x28d432686451019 0x954370837c946b 0x1a7c34e8004946f) (w 0x1a7e1e483bc8d3b 0x28e607780e90019 0x63a51dc02f0859 0x197236ac13d0daa)))) (q (q (q (w 0x10aa51ec2d9116a 0x8ba34fc42f0d3e 0x8be1348267047e 0xdea51fc48b0a8d) (w 0xd5c0e64a418686 0xbb417787c09487 0x291e0a18504948b 0xe6a524c2bf0559)) (q (w 0xbcc32d4a4b888e 0x28961798a24949b 0x632527c1d70af5 0x1abc37a4a5180f6) (w 0x15c02c85ba94a7 0x295e1f4842e94ab 0x17b42f783d3089d 0x14c02a85ba94b3))) (q (q (w 0x2976177837e94b7 0x16d252fc5890cb9 0x23d438d4a618b82 0x1abe35787028e37) (w 0x73247ac6190d25 0x1abc3b04a6386b2 0x1a5a3b0c37f0d5f 0x1a4a532c6190686)) (q (w 0xbbc3f24a678b82 0x29ae326879494d3 0x16ca536c1fd03d9 0x1e40064a6f8d22) (w 0x18f431d856c94e3 0x191c325856c94e7 0x263e294898e94eb 0x11bc2854a778a02))))))) (q (q (q (q (q (q (w 0x28c0c44a79828a 0x29f6249863494f7 0xdec53fc97305ad 0x133c06d84b29503) (w 0x23d62de88f49507 0x1a4a542c1450a09 0x992543c699059a 0x992544c241048a)) (q (w 0xb40f74a8b83fa 0x2a36132826903fa 0x9a2547c2c30c69 0x294c3a64a9180ae) (w 0x1a4c16686348e9b 0x143447a4a538d32 0x2a5630c86949527 0xe2254bc48d08e9))) (q (q (w 0x111c2164a998602 0x2a7616182ac9537 0x3254fc5e70ba1 0x2a8e06e8aa181ae) (w 0x952552c5950bd5 0x50c1a048fb91f6 0x2aa624b8698954f 0x196a555c07f0f15)) (q (w 0x1dec38b4aad8c32 0x2abe0d881888e2f 0x2552558c3670399 0x15742b089558a42) (w 0x2ad6224855a9567 0xcea483c07b120d 0xd5434b4a419482 0xf3c1e6820c956f)))) (q (q (q (w 0x2aee13a879e9573 0x63a55ec2f31071 0x11b42854abf89fe 0x1d2e3b9874a9583) (w 0xe6a1d9c3b3085d 0x25bc32c4ac38a46 0x2b16248839a92df 0x10a2563c07f0855)) (q (w 0x72c1484ac98752 0x17bc10485a29597 0x13441cd45a38bd6 0x9141b74acd899a) (w 0x2b463798252959f 0x2b0a26fc4df0735 0x131432d4ac38a42 0xa3c0e3828c95a7))) (q (q (w 0x15e43a682d8851b 0x2b561128268851f 0x2b5e34b824d0ba1 0x11144b54ad98d26) (w 0x23ee47d85de92d7 0x257e4f5824d12bd 0x10a24f5c07f085d 0xb141c64adb8892)) (q (w 0x72c1458add871e 0x28843854adf8392 0xe2a385c393000a 0x246648c82ab057e) (w 0xa5614a82991445 0x1a3c31cc2cd0c71 0x1741b281649443 0xe2c102831a80bb))))) (q (q (q (q (w 0x11341cd4ae1871a 0x1584206855c889b 0xe541cc84eb15c7 0x62c04f891c95cb) (w 0x2ba6153834095cf 0x1572575c3510679 0x1a4a576c55f07a2 0x2b4416d4aef8926)) (q (w 0x2ae655c83bc95a3 0x153a578c1d70f71 0x1cfc3b249af935e 0x2bd60ff81cc95e7) (w 0x2bde29683e50a0d 0x2be602880290019 0x10a257dc1af1349 0x13042a74afd87d2))) (q (q (w 0x2c06292869695ff 0x712581c97306fd 0xacc2fc86a58d4a 0x5e44bf84a2960b) (w 0x2941988148960f 0x2c2e06281789613 0x15b2586c2fb1335 0x1a4a587c6450c92)) (q (w 0x1641f94b11849a 0x5f2589c5050a02 0x18d258ac2d7130a 0xdea58bc2c30c1a) (w 0x11442ad497192e2 0x2c6e20985d29633 0x17b258ec1430675 0x27242a54b1f850e)))) (q (q (q (w 0x17c2590c43b083a 0x264c2a94b238b26 0xe2a593c4a5164b 0x136c1cd4b298366) (w 0x136426f4b2b89c2 0x1136225844c89b3 0x17c42f582491635 0xb0c166833889bf)) (q (w 0x2cb646d85529637 0x46c0bc4b2f82f6 0x132c469865c9663 0x11941f848d38b12) (w 0x2a2c1344b338736 0x164028842a9517 0x2cde2e385b2966b 0x2bcc39e4b3987c6))) (q (q (w 0x2bce097818a8e7b 0x2cee2a989c90835 0xb5a4bbc9770e5d 0xc440e64b3d930a) (w 0x1cac468854e967f 0x128c4bf817c8e57 0x2cb6596817891a3 0x5e25a0c43b0bb5)) (q (w 0x2d0e06989819302 0xe2a5a2c4370aa5 0x90c1144b4786d2 0x2d2e1a98b289693) (w 0xe4a05bc0b7021d 0x239437847118e22 0x16ea472c54f0de3 0x1cba5a6c5d50486)))))) (q (q (q (q (q (w 0x1c2437c472f8e7e 0x10ac01584288df3 0x2d46105838e969f 0xe2a5a9c449169d) (w 0x7c0854b558372 0x176a5abc0dd031a 0x2d6621d88990e36 0x2d6e2148b4f0779)) (q (w 0x5e25aec43b0bbd 0x103c2ad4b5f81a6 0x1cd43b44b618826 0x2d8e1c986230e1e) (w 0x128a2bac5890ae9 0xe4a5b2c73912fa 0xf8c5ad470d8e1a 0x2da61cd896b16cf))) (q (q (w 0x2dae1f285230a01 0x152a5b6c04507bd 0xe4a5b7c4a51326 0x254c36d470f8e1e) (w 0x6c457143938726 0x8ee11d85be8db7 0x154a4a9c7710cad 0x51c28549cb9396)) (q (w 0x2dce06982d696e3 0x1a4a5bac39908a1 0x16c1f84b778a52 0xdea5bcc5b50b66) (w 0x2df632e8b7b918a 0x189c5bfc5330d25 0x157c24885609703 0x2e1629088e29707)))) (q (q (q (w 0x17b25c3c3530675 0x2840c44b898b0e 0x2e364ae86929717 0x8a25c7c3a31131) (w 0x325c8c32f0482 0x164c2f54b938142 0x2c662458b188b27 0x2e560c480510319)) (q (w 0x276a5cbc2ed06fd 0x125c51049db8136 0x1a9e35380049443 0x12354c6a90009) (w 0x1a8c00246a18d42 0x1a8e36581c4800b 0x712365c6cd0389 0x1b440e246cd8d9e))) (q (q (w 0x71636981c48d9f 0x1af233ec77f0cf9 0x1dcc35a46bd8f02 0x1ade39f86b68d6b) (w 0x1d0a35cc7090d71 0x1dec38946d18ef6 0x1b763bd86dc8da7 0x1b2a350c77d0d41)) (q (w 0x1db400246cb8efa 0x1b363b686cc800b 0x1b3a384c76d0e19 0x1cd438a46cf8eb6) (w 0x1c4e39a87248e1b 0x1c3a353c7350d4d 0x1bf4377470f8e6a 0x1aa637e86a88ddf))))) (q (q (q (q (w 0x2a7a37ec48d162d 0x12e43874715881e 0x10c445047258986 0x1cfe018800c8e6b) (w 0x174c12481c713f5 0x1d6e1bb86588e87 0x17ba3b6c34506f5 0x9c07c47738826)) (q (w 0x1df602b822c8ef7 0x287a3bfc14b0675 0x177a3c0c00b014e 0x7324fdc37d0d5e) (w 0x1a9c3764a9f850e 0x196c4c184a2962f 0x2e6e1428a9e9733 0x7125cec3e116b5))) (q (q (w 0x1be416b41c58e4a 0x2e7e2e585a28e4b 0xfd25d0c9cf02f5 0x2e8e216842900aa) (w 0x17ac2f882490ba5 0x2b5e56b8b7e974b 0x325bfc12d0675 0xbc0c64ba7827e)) (q (w 0x62c02581669753 0x279c2ef4bab8256 0x25c16580ba975b 0x2ebe0c4816702d6) (w 0x8b25d8c6a90e8d 0x231432e4bb380a6 0x161c5dac37f118b 0x2ede2f785eb04d6)))) (q (q (q (w 0xdc25dcc0090299 0x1a621b8c28b0392 0x11642824bbb86aa 0x2c2c2518115177b) (w 0x2f06261870a977f 0x2e625e1c70706f5 0xc2c59f4b99818e 0x1c1de842c967f)) (q (w 0x2f165ad83f500aa 0x16ca5e3c92b0715 0x123434b4bc98b7a 0x2f361af86969797) (w 0x16ca5e7c2430ba9 0xbcc5cc4b4d969a 0x1d5638787549733 0x196a5e8c5c116f1))) (q (q (w 0x29963b7837b14ca 0x2f4e39887290e0e 0x163636587530b19 0x32365c3e90a0d) (w 0x2d3c00640e381c6 0x43a3a9c4ff166a 0xd840e64bd5807a 0xe3c13585e097af)) (q (w 0xa2a329c2e50ca6 0x2f661c7838b048a 0x1d743b786530cb9 0xe32329c76f0cae) (w 0x1a4a5edc28506a2 0xf742804bdd8c56 0xfa45a64bdf88b2 0xdfc35785e0969b)))))))) (q (q (q (q (q (q (q (w 0x2f8616686988d5f 0x16ca5f1c3031651 0x68c4d74be5880e 0x2fa600c83a697cf) (w 0xe6a5f5c40d089d 0x2bba29fc53d0a7e 0x2fb65298aef8922 0x168a5f7c1a506f5)) (q (w 0xf242f54bf18c92 0xf4c2f64bf3879a 0x1c4c3a24bf58bde 0x10745f4841a8e8b) (w 0x197415c862297d3 0x5435442b98cae 0x2fde20f841b008a 0x129404884630e4e))) (q (q (w 0x10241f940918942 0x2fe6051800c8e4f 0x147a5fdc1330019 0x16ca28fc7090e66) (w 0x106a384c5c307ca 0x8ea399c41f16da 0x16242ed85e10806 0x1d5e35587568477)) (q (w 0xdec5b6c93b0a9d 0x2ffe1f7850697fb 0x2140c74c01828e 0x301627e833a9807) (w 0x301e1a0835d0459 0xcea604c3550679 0x153a605c6970c1a 0x180c2da4b6596ca)))) (q (q (q (w 0x303e09c833a981b 0xcf25f3c34517cd 0x304e1a08c119492 0x248260ac94702f1) (w 0xcf260bc3d107ae 0x306e1138c19826a 0x307628380a708e9 0x128260fc44d0abd)) (q (w 0x11642504c218746 0x1e0605487809847 0xe2c08889d10225 0xd4410f833c93a3) (w 0x307c266855c984b 0x30a660b893c984f 0x2c05383f30a0d 0x2c02615cb1308ea))) (q (q (w 0x16542b64c2d8686 0x30be2e0892116f2 0x44408980970179 0xd641ae81cc812f) (w 0x30ce355876a9863 0x14ae297852b0735 0x16cc2dd8413179d 0x30d629581c0979f)) (q (w 0x30de39987170dd5 0xe6a61cc5c30b65 0x226a26ec4e509ba 0x17aa272c491081a) (w 0x3074280489b8b86 0x30ee18a81cc983b 0x2cda61ec3690d31 0xd7434c4b3787ca))))) (q (q (q (q (w 0xd6434b4c3f8b92 0x32621c62d1883 0x3145934c45828a 0x1aa438c4c478336) (w 0x2f261ee8bc89893 0x18da503ca070019 0x18b40e642cd859a 0x312e11f82888c6f)) (q (w 0x24822cfc59f0399 0xa940064c4d889a 0x314614f81cc989f 0x5e244dc44d1135) (w 0x10242804c538186 0xd945eb4c558826 0x315e206839a97af 0x117462ccc4907bd))) (q (q (w 0x128402280150722 0x1ca444c841f0122 0x152c5b787370f06 0x173434a48998876) (w 0x316e1a8838896df 0x3072368c6d10d45 0x31765a68bcf0732 0x317e21483cb16b5)) (q (w 0x3072630c48911c5 0xf8c1cd4c6387c2 0x319e2e4869498cb 0x31a624b848d11c5) (w 0x2f764c78bdd0735 0x141a62ec3e918b9 0x171c5294c6b8a56 0x14c2154c6d8736)))) (q (q (q (w 0x31c61f685bb18df 0x170460b8aef09cd 0x31862488c6098e7 0x1a6a63ac3ab0851) (w 0xf8c61c4c778dfa 0x31e653c800c9873 0x238c28380a70ea5 0x1dc42a7475387d2)) (q (w 0x25061b389408ee3 0x1aaa63dc3970a85 0xb5a355c27704f2 0x34c0be45fb8bf6) (w 0x5140a3800c98fb 0x3206182838a98ff 0x13de25184f702f1 0x320e23881450a15))) (q (q (w 0x2d9a525c4431495 0x2bbc1cd4b67872a 0x139a642c5c1182e 0x62a643c3950732) (w 0x1d0a644c42f00b2 0xe323a1c5a30812 0x165c58f4c8b8352 0x32361548340963f)) (q (w 0x1412647c39d0949 0x1a5c30b8c918662 0x1da2649c62708d2 0x1cf42a9470f8e1e) (w 0x285a64bc5db192b 0x11ac2824a17873a 0x254e4a985529933 0x326e1cc85cb14a5)))))) (q (q (q (q (q (w 0x174264ec40f0735 0xeb42164c9f8732 0x5a412580609943 0x117c251424b82ce) (w 0x32962c485e09947 0x2342653c90f0675 0x622654c0c508be 0x25746364cab81d2)) (q (w 0xf2c60b8ba298db 0x30c58a4cad872a 0x32c63148696995f 0xb62659c6290d29) (w 0x104c2f54cb58df2 0x173459f4cb78736 0x32ee05484749973 0x2ad265ec44109b1))) (q (q (w 0x92434a4cbf8a4a 0x330e1a781cc9983 0x33160e481cb0515 0x182663c5650aed) (w 0x182c2dc440b8816 0x17d42d385669993 0x332e33b88088b4f 0xada666c2210679)) (q (w 0x7dc11c84010906 0x203a0aac15702aa 0x88c1a0415785f2 0xade2b485ba8473) (w 0x1fea200c2270681 0xbe45fe44838cde 0x1b8412a45698996 0x290e1ad8a42999f)))) (q (q (q (w 0x334629c85350735 0xd02669c1430a15 0x335e19e8cd5857e 0x98a66cc1390679) (w 0x2cac0dd4cdb8506 0x337e111833c99bb 0x11ca670c077085d 0xafc34b4ce38912)) (q (w 0x339e018826899cb 0x33a628380a70a01 0x14124e9c0c513a5 0x10b2675c4910912) (w 0x185c3274ced80fe 0x2bb42754cef8ad6 0x33ce151833899e3 0xfc2619cc330c45))) (q (q (w 0x33d62dd85b50812 0x13b267bc9c90839 0xae2274c4e9072e 0xc3c1c742b98e1e) (w 0x33e6184838a89db 0xaa419d436186c2 0x9d42c48bb499f7 0x33f62c181ee976b)) (q (w 0x239e32e88e70af1 0x33fe12282490d31 0x12c601784b101f1 0x98a680c20303dd) (w 0xd446614d0383c6 0xcf405283389987 0x341e12285ee9a0b 0x34264b183ab0735))))) (q (q (q (q (w 0x342e302848d0c69 0x1da414e866f0c45 0x176a376c2b30dda 0x1c8421a841b07f6) (w 0xfee451875d0e9e 0x10aa3b4c37d0f21 0x263c2824d0d8102 0x344603e800c9a1f)) (q (w 0x15da689c4470851 0x9f44ef47498e92 0x1acc12a4d15838e 0x3466202844e9a2f) (w 0x91468dc2bf06e5 0x25d64ba837e9a3b 0x142c283848b18ad 0x27d64fa842c98af))) (q (q (w 0x90c0e649eb93d6 0x34861198a229a3f 0x25d2691c2211825 0x1d4644497585da) (w 0x2ec65d885669913 0xcf41a0834f0559 0x16ec5a485b29a4b 0x349e07581889693)) (q (w 0x10bc21583c918ad 0x34ae0a0818a9a53 0x288a696c3e90b75 0x150a0e9c1d903a6) (w 0x76634b86950826 0x25d236ec6dd0d45 0x9d45cb4d2f84ea 0x1b863708252972f)))) (q (q (q (w 0xb52698c28518b5 0xb32699c6ff12da 0x9342ea42cd8d1e 0x34de13a8a369a6b) (w 0x63a69cc4750a15 0x141a69dc13d0146 0xcea69ec12f0a62 0x122c2834c07980e)) (q (w 0x3e269fcb7108ea 0x63a6a0c0070016 0xffc3874d439472 0x9242e8470f8c46) (w 0x351e24584749a8b 0x2a6a6a4c1d710d9 0x11a46874a9b875a 0xf342164d4b8736))) (q (q (w 0x343a5d2c447174a 0x2f2e1cb85291796 0x25aa6a6c1cf04a5 0x353e2ae85610a6a) (w 0x1a624f8c07b13e1 0xeac4ae4d518b9e 0x354e1e683bc8757 0x17aa6aac3cb0779)) (q (w 0x10242dd4d578b32 0x1c43c44d598b6a 0x20ea6aec7931ab7 0x20fa6afc82d0cda) (w 0x358e4268d618cda 0x325a1dcc3b90065 0x19b44324c978876 0x19b442f4d65911e))))))) (q (q (q (q (q (q (w 0x35244024d6790ee 0x10ec67b85529a93 0x35a61d189d299ef 0x22026b5c0d30945) (w 0x141a6b6c8610cda 0x20426b7c3e50a46 0x35ce4018d718cda 0x20543f3811b0f99)) (q (w 0x1fcc08d87d89aeb 0x19bc43b4d779042 0x14742a74d799036 0x35f606188c09af7) (w 0x1e426bfc5c50b69 0x34c58a4d819216 0x1fe433687ea9b07 0x361e21d841c9b0b))) (q (q (w 0x211c43d83a30841 0x362e13a88289b13 0x35642da8d350679 0x1ab6356871c9a6b) (w 0x1f9238ec3a3171e 0x6326c6c82900e2 0x364606e8d8f80f2 0x98a6c9c13d1345)) (q (w 0x29c257cc26515f2 0x24dc0c54a7180e6 0x365610c81cc926f 0xcf26cbc9b30679) (w 0x341457c4d99827e 0x367610c8d9b867a 0x367e27d848b08ed 0x368634a84970c69)))) (q (q (q (w 0x368e06b813b031d 0x7b23b8c7710cb5 0x36960c68a5100fe 0x142a6d3c4bf1055) (w 0xf3c01e4da98152 0x16d412683389b57 0x36b610f8a7505be 0x36be41883a31055)) (q (w 0xce26d8c6430c8a 0x7fc1314db3858a 0x36de0e68db5840a 0xd742e48da1187d) (w 0x36e645185769b43 0x27ca6ddc9c90aa5 0x122c2394dbd86ba 0x2aa655486349b7f))) (q (q (w 0x34526e0c0370215 0x17242da4dc38b9a 0xcf26e3c21b1b8b 0x7346e4c2191512) (w 0x18620b80609b97 0x98220bc2bd1b65 0x18ca6d9c20503fe 0x14543ef46339552)) (q (w 0x26dc40d4aa98a26 0x373e0d7818c9b9b 0x1e2a6e8c5c513bd 0xbec0e64dd38432) (w 0x375e22685f09bab 0x349a6ecc5c10bd9 0x4ec6934ddb8252 0x377603c818e9a4f))))) (q (q (q (q (w 0x1e0c2104ddf81e2 0x378e0a1833c9bc3 0x63a6f2ca190399 0xab419d4de78056) (w 0x37ae5c98c029bd3 0x37a26f3c0f11bcd 0xc046ea4de99432 0x1f4428e886a9bab)) (q (w 0x186c3d04aa99552 0x14c19e461b8f4a 0xcea6f6c13f0316 0x286a46cc18b11b2) (w 0x189434a4def840a 0x37ce1d187fe9be3 0x2362651c72b1945 0x28b408448d99bda))) (q (q (w 0x28b606e80350222 0x17426fac34f0715 0x1a541118df78826 0xb2420b8df98d2e) (w 0x37f610381089bf7 0x99a6ffc9b70315 0x88c67a4e0183fe 0x380e11185ba99eb)) (q (w 0xe3a677c64319dd 0x281257ac34f15ea 0x151253dc00b14f6 0x145a702c395072e) (w 0x381457645179552 0xd4457a82629c0f 0x1a546fb869695eb 0xd3c6fd838a9bef)))) (q (q (q (w 0x191427d8dbe9bf7 0xb41334e098c2e 0x9f40e64e0b804e 0x150a707c2811c1b) (w 0x14fc206895d131e 0x9246ce4e11892e 0xe5422a4d9d849a 0xe64227445388a6)) (q (w 0x384e10285ec88ab 0x177270ac43b0aa1 0x386613a8e178b12 0xe2270dc35f19b1) (w 0x2f845334e1d86aa 0x384434c4be18b82 0xd6434a4e118d2a 0xc4470e4e1f8c5a))) (q (q (w 0x388e226855a9c43 0x1a4a712c5c10d29 0x56c0de4e278bc6 0x38ae09c85049c53) (w 0x32716c36b0d2d 0x24fc12b4e2f87de 0x2e662628b989c63 0x10aa719c1e90019)) (q (w 0x19bc3fc4e3587d2 0x13143d64e378fc6 0x13143d54e39904a 0x13143db4e3b901e) (w 0x130443a4e3d897e 0x1eca71ece3d0f82 0x1ea271fc8510996 0xe5c5ba4e418996)))))) (q (q (q (q (q (w 0x38f471f885a96eb 0x390e47785769c7f 0x20e2722c05304c5 0x369e320864d1b4e) (w 0x1fa2723c3d50079 0x190432687f7097e 0x245611289149c93 0x24f2722ce4504cd)) (q (w 0x3572725c3951656 0x80c1334e4d8892 0xe545d24e4f8412 0xe541fa889c974b) (w 0x314e0c98c529ca3 0xe5426f85311745 0x8845c943d787ae 0x1e22729c33b067a))) (q (q (w 0x88c58d490b9216 0x395e29389249cab 0x39662af84cd12d5 0x1ffa72dcacd0ac1) (w 0x2d3c6864e5d80e2 0x397e21d85529a1b 0x1c52730c62f0735 0x125c16647158492)) (q (w 0x367e0538d9e859b 0x1e42027c04f0815 0x6cc1b0440b9216 0x242e0188cfc86c3) (w 0x1bb25bbc62716ed 0x111c6ab46ed8bf2 0x32b61e88cac99fb 0x2fc26d0c1cb1b41)))) (q (q (q (w 0x13046234bf18c7e 0x37ee0e58dfa988f 0x28b26e8c1c71ba1 0x4f453d4a2d8392) (w 0x2e761ca8b9c94f7 0x3ea649c5291925 0x348a07bc0f70012 0x2451640fb8016)) (q (w 0x30be1ca8c2e945b 0x27aa2b4c1a50ad1 0x6b43c449eb80fe 0x398e12185d09a47) (w 0x39962c086110ad9 0x2a3a62dc31d18b5 0x13f41fa4a8f8c0e 0x65c3ef4e6780b2))) (q (q (w 0x240a44e6990ee 0x14342824e6b800e 0x393e72781cc9cdb 0x34a25dcc0071771) (w 0xc741c44e6f87d2 0x39ce17d83889ce3 0xe8c2bc4e75839a 0x39e60e782669cef)) (q (w 0x1e5273dc40507e1 0xe8c4404e7d8746 0x192c0f64e7f909a 0x39441de4e818392) (w 0x1a7a741c9eb1ca3 0x9943c54e8580b6 0x3a2602b8af89d0f 0x3a2e44085891129))))) (q (q (q (q (w 0x1582746ca710319 0x3a3e572855f158a 0x1e5a748c1b10f31 0xe6458c4e938a2a) (w 0x10c43a94b19872e 0x3a5e06f81889d2b 0x16d42d9805b0451 0x2d1e0d48b469d33)) (q (w 0x2ea2c7c7570b1d 0x1ec54d40bb8936 0x16d46ac85d48eaf 0x79c07782e28bab) (w 0x1c1f6869e9d37 0x3a7e19782e29d3b 0x6f2750c09f0295 0x1440414ea38892))) (q (q (w 0x3a9e098800c9d4b 0xcea754c09f0675 0x72c4f28eab8efa 0x7b41714ead869e) (w 0x2eea0f6c009013e 0x17045dd4eaf8a4a 0x2a661438a989d63 0x2dba759c5cd0d31)) (q (w 0x1a6275ac5cd0c66 0x14e45664eb78a4a 0xe341a88dd49d73 0xb7419c4ebb871e) (w 0x27940e64ebd84c2 0x279412d83889d7f 0x1b3c37d4ec1869e 0xcf402c814a8d9f)))) (q (q (q (w 0x38ec40046fb9a0a 0x3b0e2c486589c77 0x36a60a28da90675 0x1aa2762c2231b35) (w 0x141a763c119022e 0xfbc5b84ec98272 0xcf41ad8c509d97 0xa9c19c4ecd8682)) (q (w 0xd4c09883369d9f 0x3b4e35587109da3 0x13a276ac6330d29 0x3b3c6d04ed78aae) (w 0x18d2767c351043e 0x327e6fb8ed5193e 0x13f437d4ed98592 0x38a6714838a9db7))) (q (q (w 0xce276ec1bd0715 0x296c3ac4edf854a 0x327c1248ed49dc3 0x175412485b49dc7) (w 0x39b622c8e6c9dcb 0x340a773c5890aed 0x51457c4ee984fe 0x3bb61d187e69dd7)) (q (w 0x2742048c3a30121 0x6e41c7855d040e 0x3bc61118ee89ddf 0xc3c779c1b9071d) (w 0xb342ab86669deb 0x13140638a3c859b 0x105c6db4a3d85e6 0x3bde1ac833a9b6f))))))))) (q (q (q (q (q (q (q (q (w 0x1ffa588cb110d2d 0xe2277cc84303ae 0x22b412b4efb850e 0x3bf60eb879a915b) (w 0x46c3e84eff8f1a 0x19e433888229e03 0x16c69c4f038f3a 0x378c0a1822d0016)) (q (w 0x12442a181bd1e06 0x19c42a788729a73 0x3c1612a86e71272 0x206440b8ca90f59) (w 0x83c109833d1046 0x1e2c6ae879d1e0a 0x14c40ad83d70f12 0xe6c1e58d39168e))) (q (q (w 0x136434b850d0922 0x18ec31f84b509ba 0x172c38a85e50cce 0xe2c0c886950b82) (w 0xe24142826b1382 0xe241428efb0c6e 0x199a1ebc9410427 0x1d542c8463789ba)) (q (w 0x37641aa8f028b23 0xa1c109859b0c76 0x19e43c7421387ae 0x1d560928f0087af) (w 0xce2654ccb90425 0x2cfc1094cb986aa 0x3bee1aa86949a73 0x84c34a86650bd9)))) (q (q (q (w 0x32a469c8367050a 0x19d4338881e8427 0x34c06187b28ccb 0xa3e0eb828e8f67) (w 0x1f22654c1a10f09 0x3144004d39823a 0x1e623d9c7b30f56 0x26b412a48018336)) (q (w 0x3c061b1838a935b 0x1072782c1d713b9 0x21fa49fc255127e 0x1082783c80f03ae) (w 0x3c2e1d18f0980e2 0x3482786c0d305b1 0x3c3e12b82530086 0x1d8613a87611c31))) (q (q (w 0x17d632c85f50aed 0x15da6e2c21f1b89 0x9c0c4474d8e9a 0x3c4e13a837c9e23) (w 0x210278ac29905b5 0x1c44ee4f1780e2 0x1bbe377876a9e33 0x1dae55d88971069)) (q (w 0x2e5a78dc5391655 0x13aa78ec2ed14fe 0xe8c20f44938926 0x24b60d7892c883f) (w 0x62a78fc1e104cd 0x23640c44f218362 0x3c8e021821691b3 0x95a792c3ef0b75))))) (q (q (q (q (w 0x2d12791c2531e46 0x7ec2c74b458992 0x3c9e098833a8b1f 0x1772365c1390d95) (w 0x38d2344c6590d12 0x4a44d14f2980c6 0x306e60d800c9347 0x2a124d3c227134d)) (q (w 0x100c2df4f2b88e2 0x16fe1f48b4e8807 0x142a796c3eb0855 0x3cbe23886170b62) (w 0x16da798c3e916a5 0x3cd62e18f3387c6 0x3cde2e183e50b6d 0x3ce62d183cd0bd5))) (q (q (w 0x24924cfc365133d 0x2e7279dc527036e 0x148c6314f3d8882 0x73c4894c638732) (w 0x3d06067869c9e7f 0x37627a1c4411655 0x91c0b24f458b2e 0x3b4e21e8ed29e8f)) (q (w 0x34027a4cbf5131d 0xcac0bc4f4b8052 0x103c5954f4d8d7e 0x3d464b5855a9e9f) (w 0x2d527a9c6250d2d 0x6b42764b558612 0x3d5621d88d289db 0x3d027abc67510b1)))) (q (q (q (w 0xc2c1c54f418192 0x25ac26c85609eb3 0x13627adc5350a72 0x3d762af85610a72) (w 0x292a7afc0270109 0x1943534f618c56 0x189c34b4f6380d6 0x3d9e2e085ee9ecb)) (q (w 0x3da6466875d1c31 0x38227b5c7b30fd1 0x2fb2704c617014e 0x14942af855d1e9e) (w 0x3db622485f09e9f 0x9527b7c95d0ab9 0x15c6944f7191fe 0x16da7b9c5bb14b6))) (q (q (w 0x1a527bac23f0492 0x7347bbc2c9058a 0x17bc5fa8e109ef3 0x3df606c800c9ef7) (w 0x385a7bfc59d0735 0xdea3adc5890eb6 0x19b44314f8185de 0xbbc3e34f838cd6)) (q (w 0x3e1e33488669f0b 0x21a258bcb170539 0x154a7c4c8950a26 0x88460c48dd91ba) (w 0x3e2e33687969833 0xdca7c6c6690f41 0x3e3e19d83410482 0x1600286bb024d)))))) (q (q (q (q (q (w 0x5f4093c8ff04b1 0x23fe121833c8d77 0x99a7c8c6711111 0x88c3c54f9380fa) (w 0x3e5e133878a9f2b 0x1e3258bc093162d 0x144c3cb4f9981a6 0x3e76131878a9f37)) (q (w 0x3e7e0698b3d16bd 0x2c1a1a6c6cf0699 0x1dc54546cf89e2 0x3e1e3368f869f43) (w 0x1e2a7d1c3a3149d 0x10dc5934fa59b92 0x9a21cfc39f097a 0x4743c3443780fa))) (q (q (w 0x3e9e5af878c897b 0x153c7d4c4bf0f45 0x1e1c28e87a49f57 0x1e927d5cfab1f5b) (w 0x10ec3cf4f8b9f16 0x266c3c54faf8f26 0x21ac33988929f63 0x19ac3ce4f879f0e)) (q (w 0x3ed615187a09f67 0x20427dbc6f105ad 0x26cc3c54fb98cd6 0xbb40638a809367) (w 0x1e3417687849f77 0x397672e87e09f7b 0x55e52281570f55 0x2af65228abd0f5d)))) (q (q (q (w 0x1ea27dfc0c70f09 0x3f0624f87b3018e 0x5f26bfc21f1afd 0x3f160628fc380e2) (w 0x3cca7e3c63b0f41 0x19dc4424f338b8e 0x31942d94fc98ce6 0x306e60d8fc898cb)) (q (w 0x3f2e3cf85c10f39 0x3f363cb86730f41 0x34127e7c2b3162d 0x3f46156800b045a) (w 0x3f4e42286711091 0x23fa755ceab0671 0x19cc43248ff86ba 0x19c44314fd59116))) (q (q (w 0x2112431cfc910ce 0x1e727e4c83f0cee 0x3aca7ebc7970cee 0xbbc3c64eb386ba) (w 0xdec7edc7a31fb3 0x16c2d7822c9fbb 0x1a6437e88ff0a12 0xd7c09c86970676)) (q (w 0x1b1247fce1b0a62 0x16bc3934bad975a 0x9d45ae472780b6 0x1fd433887f096bb) (w 0x1fac33b87f09fbf 0x2d7439e8e149fc3 0x385439e8b4096bb 0x26424d80bc9fc7))))) (q (q (q (q (w 0x3e6e7cd87a49fcb 0xd2c4474fe78aa2 0x19a442c4fe98fb2 0x219433b88829fd7) (w 0x146c28c87109fdb 0x3fc626386ea9fdf 0x21a27f9c50d0aa1 0x21da7fac8950cda)) (q (w 0x1e927fbc8730cd2 0x3fee3c78ff98cde 0x107a7fec8ad0af1 0x2c12718c1d71c62) (w 0x19bc4354b05812a 0xd143c34fff8cf6 0x400e337884ca003 0x401642780d31005))) (q (q (w 0x1b3a803c9731e19 0x401c1bf46cf89e6 0x1a044b85009833a 0x1ca427b46818d0e) (w 0x13de3a087370d92 0x13de27b86cf0a9d 0x1a1e00380090295 0x1b3e427867310b1)) (q (w 0x3fa61bd88fd1fd1 0x402e0e68c511ded 0x53a7c6cf8d0f49 0x20820a7c0070012) (w 0x1fea806c88f0cde 0x400c40a500f824a 0x404e337878ea023 0x400a4a6cfff1299)))) (q (q (q (w 0x5c46ae4fff80e2 0x341528f26a007 0x40561588b169e4f 0x1e2a50eca1d05b5) (w 0x68c3c350179aba 0x1e0c3948090a033 0x39de0eb8e76a037 0x220e447866b1105)) (q (w 0x3e0c43586771111 0xbbc25f865c9f07 0x407e151833aa03b 0x3d9c2e083d31c21) (w 0x3e143ee50219bb2 0x1ffc177884a9f0b 0x2ff625f8bfca047 0x1282812c5310d31))) (q (q (w 0x1d74394901b08f6 0x10ec2c488990bc2 0x27e244cc3a3097e 0x331a813c5ed049a) (w 0x10c42f74cc78b0e 0xe6c2e38c64a053 0xce414982da98cb 0x116e22d870aa057)) (q (w 0x1f2a816c1970f95 0x82450d502f8a2a 0x1f9c20f87eea063 0x40d663e8788a067) (w 0x40de1aa8a9f193d 0x215642c867110a9 0x40e6437867110e5 0x3e4281dc3671d69))))))) (q (q (q (q (q (q (w 0x19ac4494f918cd2 0x1e72442cf91110a 0xf5c3ce4f918ce2 0x205433c884487af) (w 0x20847618824a07b 0x19e4443503f903a 0x19e43f15041904a 0x65c3c350438fe2)) (q (w 0x72c1b18df6a08b 0x221c33b8868a08f 0x21e433b8860a093 0x5ec81987e8a097) (w 0x1d0439b86c90f06 0x19ac337881ea067 0x19e43ce481f8f4a 0x19e43358826a09b))) (q (q (w 0x39a673487f8a09f 0x41463fd86791011 0x2d2a829d0450f11 0x19ac3fc50559256) (w 0xd8c67c47f18fe2 0x205403887e299f3 0x416633a87f4a0af 0x224a4cfc309133d)) (q (w 0x208a449c6750cde 0x224e44988270cd2 0x3e2a82dc11b0f0d 0x16f447d505d86aa) (w 0xda47fd48fb841e 0x2416482881aa0bf 0xe22830c66d10ed 0x19ec4115063850a)))) (q (q (q (w 0x66c3d748238ce6 0x19ec3d65065833a 0x19d443350678f6a 0x1ea2433c8231032) (w 0x1efa834c19d034a 0x1fea835c7b50ce6 0x13da836c8030cf6 0x1e1227bc0c50982)) (q (w 0x19dc3dd506f8336 0x170458f50718f6a 0x41ce33c87ac963f 0x154a83ac3a310f5) (w 0x40ce038843b2066 0x41de3d884cb1095 0x209283ccfaf0aa5 0x3a4c3c3507b8996))) (q (q (w 0x32a665487869d27 0x1e1283ec5891061 0x4963c781251616 0x1fe283dd07b0f59) (w 0x1f7283fc7c31f8a 0x147442650818a3a 0x41bc3c4451d8f9a 0x1f0c260885ca0df)) (q (w 0x42068408894a107 0x41fe42e907f1099 0x154483b843b116d 0x1d8a45bc5490a9e) (w 0x4b419e47638602 0x1b240628bbea10b 0x154c39b87290e82 0x274c3258e7e977f))))) (q (q (q (q (w 0x421e0cd884d00e2 0x10c482787531111 0x34a25dfc19b177e 0x5f41f4811500c6) (w 0x413c36488891616 0x2efc286854f0e82 0x1fe40cd80c5210e 0x2c2e7cd8889a026)) (q (w 0x23766ae8faf11b9 0x1d0436481250f2d 0x92481281bc824b 0x153a5dfc38b0712) (w 0x66c07f81251616 0x40ea092c4c11112 0x170474c48898396 0x192c444856d1617))) (q (q (w 0x94478188dd1d33 0x190406284c10336 0x3a72092c1250c8e 0x3c0c1f48b4914b6) (w 0x127c128864b14ea 0x496323812510ce 0x21f446ec0711ad1 0x421c32586691092)) (q (w 0x3b727cdc4c10336 0x73417d834f181e 0xfa42d985c518a2 0x3fc2a48a75110a) (w 0x409632381251f36 0x40ee4428a7518b9 0x191c24f8f9b204a 0x3b72812c6471f0e)))) (q (q (q (w 0xcec0e6813905f6 0xd54109888918a2 0x7341458e729dbb 0x413e1aa86411b42) (w 0xd546288ead193d 0x173c7318338a10f 0x72c5df8ed505be 0x3b748278641210e)) (q (w 0xd5407f854904a2 0x173e09290250c8e 0xbec7568e2917c1 0x2224628833b039a) (w 0x218a5dfc3550426 0x191c2e78bbf209e 0x15241288125204a 0x18545e745cf81fe))) (q (q (w 0x21e25dfc5070a16 0x6f2714c81d0cf2 0xa1c1c7838906a6 0x3fc2a4903b0602) (w 0x191c7cd8f87093e 0x32ea76ec1250b9e 0x14c4715833b1796 0x13dc3cb8cbb8272)) (q (w 0xd54323838b037a 0x173c18081251dba 0x66c07f8549093e 0x49633d883e81ff) (w 0x173e1b283851e8d 0x217276ec6690f49 0x19bc44a4f479fd6 0x19a44454f9b904a)))))) (q (q (q (q (q (w 0x1c467b5025911e 0x40ee6ae817a99ef 0x3142756c29f1d59 0x413e1c4833b050e) (w 0x16ea843c66910b9 0xd9c8315089844e 0x33066608df6a0c7 0x2052633c36718cd)) (q (w 0x18cc6334125824a 0x2242845c3670b92 0x3fc535508d8cea 0x165c4fc40ff8f12) (w 0x42460e38287211f 0xa2a849c0ff0f09 0x2f5c1c350958492 0x12fc3ca50978366))) (q (q (w 0x426e1818784a133 0x3fec1b48be30f09 0x3a745a44be381fe 0x427632583e90c9a) (w 0x2cc659888b90fa1 0x1c484fc43b083d 0x4286445887d1092 0x207440a9057213d)) (q (w 0x427e85086751042 0x1904846d08d1049 0x12fc81950a18c8e 0x1f6c42c88490236) (w 0x427a445c6751116 0x205c21d84bf1b76 0x222e4458821102a 0x42741f48a5b1691)))) (q (q (q (w 0x3a6432688671116 0x19445f18ffb04a2 0x191c325856d2142 0x2f8c82286471e06) (w 0x351c765488b8f12 0x2f8e7c388851802 0x142a48bc91704a9 0xccc51fc507147e)) (q (w 0x3e326ddc3e90b76 0x2f3c60e4e998c8e 0xe1a819c39907ca 0x16ca822c3530366) (w 0x2f840a585c109fa 0x7340f680571d5a 0x34c46288cb90676 0x190476a509d86aa))) (q (q (w 0x15b484e8cc5212a 0x387412886470c96 0x3a648498b4b06aa 0xfa481d509f9116) (w 0x30242dd81150df6 0x12fc42b503b86aa 0x1cdc850c5530bbe 0x1b1435f8faf13ce)) (q (w 0x16ec81d86fb07d2 0xe2c0c88e1d04d6 0x1d74850503b86aa 0x95437388cd1272) (w 0x154a850cfaf1aba 0x177c3b289392132 0x1d942188d0c8ecb 0x16bc11390a10f3e))))) (q (q (q (q (w 0x16f43d1903b041e 0x19343208ed51dc6 0xa1c323864b0ada 0x424c5a5909f0392) (w 0x64470e826b04a2 0x222c74c83550716 0x3fe3c480ff2136 0x192c143856d2139)) (q (w 0xd9445547659c3a 0x22ae03a818e9117 0x3f92686c4071ccd 0x9443b54e67859e) (w 0x3f061698fc08ed7 0x422a444c2131111 0x2847544fe58396 0x3bbe1878eee9d53))) (q (q (w 0x2b5a5f1c00b17c5 0x72c75a4ad78a66 0x2c662448b189d6b 0x208a0f6c0a503d9) (w 0xd7c65d4c1b9836 0x3b6e76d833c9977 0x224a573c1b115cd 0x189c56b4be397c6)) (q (w 0x3b0617d8ec095af 0x32819c7092065 0x3bc3238be397c6 0x413a81dc0ff01d2) (w 0x186c32b504f9a62 0x73410685870f46 0x36ec042801f0052 0x296c8278383069e)))) (q (q (q (w 0x192c2b690331a62 0x3eb42a787391186 0x6a40a1903b031e 0x191c3208e3f0322) (w 0x6b42a482511ff6 0x3eb42a7465781fe 0x3eb602a8d3e9b77 0x11d41cc85d314b1)) (q (w 0x3eb4006807b140a 0xcf41a08383054a 0x50c0c786571766 0x3fc12885490c8e) (w 0x3e1c7fd8d312076 0xe5c22a45d38c8e 0x1e8c30d865a88ab 0x6446dd87391186))) (q (q (w 0x191c3208e3f0352 0xb9407f81ad0a92 0x36b40e645d38ba6 0x174e32685d28c37) (w 0xe2c1c7834f153d 0x2f6c6ea865797b6 0x22122e9cffb0ba6 0x9ac12a4dad8c8e)) (q (w 0x1d045c886b30712 0x6440148dbb05c6 0x6b43208e3f0352 0x28e40c78063041e) (w 0x192c2b68d35044e 0x174c12885490c8e 0x3e1a6ddc0ff1ff6 0x63c6dd808518ba)))))))) (q (q (q (q (q (q (q (w 0x15b469a82271472 0x192c1288ffb0c8e 0x174e6d680ff0ba6 0x191c2e981431f0d) (w 0x36b22e9c0ff1ff6 0x174c17d83010c36 0x3eb400645d39ff6 0x62c0c48cab004e)) (q (w 0x3fec2e98f870286 0x174e326864701fe 0x1ec7d789ad0aa5 0xb840c78063001a) (w 0x40dc6288227050e 0x83c11f829f054a 0x174c1aa8c090676 0x6b471f826b0322))) (q (q (w 0x40da4d6c54901fe 0xd547568ed50492 0x218470b88649b5b 0x1cec33989e70f46) (w 0x16f43d08e930a9e 0x38fc1358cc51daa 0x18bc2a148658a92 0x7342d98695080e)) (q (w 0x219414385c11d62 0x36b4767864b0ada 0x152412889ad0286 0x6b40d4819106aa) (w 0x19042e98e1d01fe 0x31446d0886290cb 0x3b5468f83391bc6 0x219418082fb060a)))) (q (q (q (w 0x3fe2e9835501fe 0xc0417d8ecf0399 0xe2c1c68c811b5a 0x174c128835501fe) (w 0xe5420685a281ff 0x1a6434a84970a86 0x1e3c33a87a0860b 0x398207fc0ff0ba7)) (q (w 0x21964c786971936 0x26b61b18cc51ce5 0x3c02640c23f0459 0x1d8c0e64dbb85f6) (w 0x191c07f4763939a 0x2c7d640ff8c9a 0x39861808e1c9bab 0x1e62748c0ff1d21))) (q (q (w 0x13143c24ecf81fe 0x3bb677687ee9e03 0x2052780cf010f45 0x1e927d6c81d0746) (w 0xbec30d503b9f66 0x398230dc7650602 0x302468f8243206e 0x32e23b2c3551daa)) (q (w 0x2c4c7518e6305be 0x36b45b0855b1c3a 0x5145808a7d152e 0x3b540dc81b70a4a) (w 0x218c756876506aa 0x3a4474c8ecf04a2 0xe7452b4b619e06 0x156c6348b749b5b))))) (q (q (q (q (w 0x14945808a7d0c6a 0x3ab633987969cc3 0x186c4d68e611f99 0x2d84748825106aa) (w 0x186e76781b71d32 0x1eb24d6c6750f1d 0x3a463df8b618cea 0x1eea30dc61b0ba5)) (q (w 0xe8c4254e99a0e6 0x1904323861aa06f 0x318c6a28bba8c37 0xbec6fa4c638a4a) (w 0xb7e16f83389a8b 0x2b9657284511d1d 0xb8a6face39102d 0x113271cc2bf1d02))) (q (q (w 0x19cc42f4e818a42 0x3b42839c873209f 0x23c460e4ed1854a 0xd4c66c508b8abe) (w 0x424e595856099b3 0x42663c281930f0d 0x157484dc4db183d 0x2b946308714a13b)) (q (w 0x1574576908b17da 0x3b3c43385250abe 0x186c1c58355071e 0x261c2af508b9f1a) (w 0x3bbc27084db12ba 0x3e346dd8ecf2116 0x3e341c589410c36 0x314465c49878c36)))) (q (q (q (w 0x3b5477185c91a3e 0x3bbe33a881a9d9f 0x29f434b487390e6 0x14944334a7d8aba) (w 0x3b3c07f887314fa 0x36ec4c38301071a 0xc044a08f8d0c36 0x36ec3b18f8d130e)) (q (w 0x3fe320861b1f1a 0x186e43786791035 0x157a07fc64701fd 0x9fc3c547638a4a) (w 0x385c3af88d6930f 0x29f607f89868ebf 0x77c13182231125 0x77c4dc4dbb8f16))) (q (q (w 0x221407f8dba9d9f 0x3643bf4a7d94fa 0x19d4412477f85c6 0x3afe1118ebe9b77) (w 0x205e40b84bf1035 0xe2413d8ebf1125 0xe1476288929f1b 0x1e2c4428a7d1f1a)) (q (w 0x27c1714a7d81fe 0xcec12d82210296 0x13143dc425b8672 0x88c2ea4f8d90a6) (w 0x15b4442889306a2 0x29f407f878b0c96 0xb740c1833694fb 0x734121826304ca)))))) (q (q (q (q (q (w 0x270414182fb13be 0x3fc0de878b1532 0x27043c5508b94fa 0x2be419b43038606) (w 0x98c84582dd1da2 0xbec4ef81cd0486 0x2a643c589c10506 0x224c07f8a7d0606)) (q (w 0x61474f42dd8c96 0x330c0ef89e104c6 0x1e2c0de83830702 0xbee16e835301fe) (w 0xcbc1718e0b1ef9 0x330c0ef82631c8a 0xbec1c183810f16 0xb7644982dd01fe))) (q (q (w 0x39cc0e6821905bd 0xbee1418a991382 0x20c56d8ea30e85 0xcbc1718e0b1572) (w 0x27e41318e450b3a 0x192c76781df13c2 0xbec1c083511986 0xa0c0d881b9036e)) (q (w 0xb7407f878b1126 0x2c341c542dd94fa 0x1e2c75d827f1986 0x1e6216ec0ff05ba) (w 0xb7444942fba0a6 0x3fe07f878a85bb 0xc0e2b08e470225 0x217219bc4bf0f31)))) (q (q (q (w 0xb721c0c877097e 0xd9437442dd8c8e 0x2176334888e8dd3 0x22444f0c6691129) (w 0xb7632682dc9123 0x27e62db825d0855 0xdc253ec46d0a01 0x193407f4371848a)) (q (w 0x347c0c18ebc81ff 0x39cc1808ed50eca 0xb8a3b2c3551c3a 0x314477b8ec10302) (w 0xe1413d827f1dc6 0x1e8a3b2c3550eca 0x16f43cd8fd50ebe 0x6f465d815b0d32))) (q (q (w 0x330430c826b1c7e 0x8843b280e306aa 0x3b04171809f13ca 0x31447718ef7070a) (w 0xd5407f827f04f6 0x315434c40e385ba 0x96c63185251856 0x27c54b80e3036e)) (q (w 0x3bdc760862f05c6 0x9fc7718cc118a2 0x1d941aa838504f6 0xb7a071c2dd01fe) (w 0x39cc1808ed51a3e 0xb741aa80e31c3a 0x3afc13f8ece81c7 0x3514771425b9fca))))) (q (q (q (q (w 0xd5432680e3071a 0x38e16e80ff04b6 0x2a641418dc31ce9 0x96c32380e284b7) (w 0x174c16e835501fe 0x42643c440e38c8e 0x96e82c87e281ff 0x205a16ec6751041)) (q (w 0x21cc84684bf1eae 0x1d7e21d8b268603 0x206c40a87658746 0x21143b2886e90e7) (w 0x20923b2c8730cf2 0x9fc1c74817902e 0x279646182b890e7 0x157c1c687150d31))) (q (q (w 0x38a54cc53b06d2 0x77c72240e38c96 0x1ed433687c29573 0x2c3617c8bb495b7) (w 0x30ae83290690fc9 0x212443e889910b1 0x169462e90250cd2 0xd0419d8241045a)) (q (w 0x1dac3368f87028a 0x1e2c005856d0f4a 0x21665f182a501c6 0x224a44cc13b1955) (w 0x29c46ff485990b2 0x30ac44c8c2b0322 0x88c44248998322 0x5147c34c5d8682)))) (q (q (q (w 0x21645f182a518ba 0x1efa42cc6471126 0x193442c4be38cd2 0x64406f8e8c90b3) (w 0x318e0c889a518bb 0x33a265dc3e919d1 0x402a6a2c3e9179e 0x1e426ffc33d06ba)) (q (w 0x14546514e4781c6 0xd7c60c8f269947 0x65e0cb87889ce7 0x226273ac35f0381) (w 0x19c44194e8d98c6 0x20b469f83ef1d3f 0x328e41588371946 0x37fe6ff821d2015))) (q (q (w 0x1e6c5da82f90f09 0x21f2751ce470f16 0x3a8a75dc8610ce6 0x4b446c48bd917a) (w 0x1e9c75ec35f1d47 0x6440d181a51856 0x391c42c80e3117a 0x3b061a18a369d7f)) (q (w 0xd0419d8ecf841e 0x3b8e3238fcc9da3 0x3f4c21d83a31675 0xf741f783eb10aa) (w 0x89c4314f279a7e 0x23d470c4f57867a 0x230c4f388f591ae 0x26bc38087030a1a))))))) (q (q (q (q (q (q (w 0x3d5c70cc34306fa 0x3f563c58ebb04ea 0x3f54326800b1e4d 0x3c9e42c8e470c8e) (w 0x16c805c64d1a7d 0x300443c50258016 0xd0c4d786710a1a 0x3c9c43e9025067a)) (q (w 0x9d442c86471faa 0x281a793c78b1c8e 0x3aec3c582751c32 0xfa44214fd58c8e) (w 0x154c006843b0f02 0x24e4282850711ea 0x1c1428688c313ce 0xdf44d787010e06))) (q (q (w 0x3c9c7ea8a070686 0x1e2c723827510b2 0x2124339883e91eb 0x51c2dd88629e4f) (w 0x191c02b856d00b2 0x3da2812c8f51fab 0x73c76a82530b7a 0x7b43bf820f0392)) (q (w 0x9d40a582a51dbe 0x4c460d895083db 0x1e2c5da82e503da 0x3aec70c86470642) (w 0x1e2c13a8647136e 0x216447a9025188a 0x3c9a0f6cebf1c8e 0x1784218843b18e2)))) (q (q (q (w 0x218c381858913ce 0x3d5c1a1837d1d76 0x391c13a86470ada 0xfbc42a477f8f16) (w 0x193447ac00b1a7e 0x7b425f877f0c8e 0xb8c4668d4c8eff 0x7341be83070dfe)) (q (w 0x3bdc1a1835d041e 0x341528a070682 0x9d442c877f1efa 0x1dfe75f878b1c8e) (w 0x51c323864d0d9d 0x19340a286ce92a3 0x1dfc4a88647001a 0x3f7a0f6c1ed097e))) (q (q (w 0xcec5038227054e 0x3a5c3e2835f067a 0x68c0c88ebf10b2 0x1b3e72381ed033a) (w 0x1dfe09f81350f89 0x1dfc4da8ea70f89 0x7b40d1819d0d9e 0xdf20f6c79f1c8e)) (q (w 0x2f9c3c346cf8dc2 0xfac283850d0a62 0x2d92370c78f0f26 0x142c28384590a1a) (w 0x12fc2a487648eff 0x1dfc1f783eb1c52 0x39c3ca84bf1202 0x39e0f680bf117a))))) (q (q (q (q (w 0xdf245ec64710cd 0x279c450883113aa 0x15443a0873b0e0e 0x22f469e85070a1a) (w 0x1d402a88971f5e 0x1782450c0e3031e 0x7b44804951992a 0x254421d86e0936b)) (q (w 0x29aa370c58904ea 0x1e2c3708b65897e 0x14c44ea89ae8dc3 0x33dc4214c1b8a1a) (w 0x141c1ee83eb18e3 0x1fbc5b282751836 0x22844da87910dc2 0x1e2c42c80e301ce))) (q (q (w 0x3a5c3c240e783da 0x15243c881a50816 0x39e07180e70322 0x174a370ccab0815) (w 0xfa45a448a18c8e 0x191c2b68f03136b 0x10ec48087931693 0x1e2c2c4827512a2)) (q (w 0x39c0f6879b16ca 0x1b840064c959c8e 0x39c64a81910a92 0x6843d740e781c6) (w 0x4ac0c687cb01be 0x1f920d0c0510322 0x38d43ce46e1a05a 0x10ec3c787930cf2)))) (q (q (q (w 0x9d42c489510862 0x7b43c880511202 0x325607380e30f16 0x3a740bd80711085) (w 0x21f437f846d0d7e 0x306c33a837d0a02 0x207471487ef13aa 0x16413a8115192a)) (q (w 0x14448081370282 0x21643c581ed0f22 0x32565b280e701c6 0xdf428c89e50e01) (w 0x1f3433a834517ce 0x2fec2c48b49102a 0x254421d843d087e 0x279613a867f0b12))) (q (q (w 0x238c3f783dd18e1 0x306c053813d19d2 0x9d44f2800d1c52 0x32544808b650f16) (w 0x21640f680e70f22 0x37c3d349e581c6 0x4dc3e24b498256 0x1445a4818c97cf)) (q (w 0x2fec5f388e097f7 0x22f64e388bc97cf 0x238400681330f89 0x6740d28be7117a) (w 0x1e444f281910346 0x1e7c0f680e301ce 0x39cc65187ca81cf 0x1dfa0f6c00b0c8e)))))) (q (q (q (q (q (w 0x19e4416883307de 0x20ac0f688130cf6 0x1cc0c780bf1222 0x238673a8e5283db) (w 0x3a7417c8f550249 0x271e48488eb20ce 0xfbc1f587651c51 0x23843ca89c70efe)) (q (w 0x2fc06f8e3f03da 0x1cc0c789110316 0x39c42c854901c6 0x77c7708e9e83db) (w 0xa9c2b681cd106e 0x37fa470c2210682 0x3912488cee103be 0xcf41a1837d04d6))) (q (q (w 0x174452949c78442 0x141c28283e708ca 0x385425f850d11ea 0x271c38289390aa6) (w 0x77c7d08fd30876 0x238448888631bfe 0xd641ae82a70ada 0x38c110833d0682)) (q (w 0x19d4323883687cf 0xfac3b248e19026 0x23d62a4877f07de 0x385a12dc64704b5) (w 0x76c13b85770b4e 0xbd435186d70e8e 0x1a7435086a905ee 0x279c46188d70cba)))) (q (q (q (w 0x1cdc39d87391146 0xfac81e41db8b12 0x10ec286850707de 0x76a13bc5530a9e) (w 0xfc47a80d10196 0x9441698a6b04ee 0x169e323887c84ef 0x9dc34ec81d0cea)) (q (w 0x9de470890104b6 0x9da350c2251e49 0x38c0f683e716ca 0x210a0f6c0e710b2) (w 0x9de218843b166a 0x41e21f3cfd511c1 0x1d9406880cb03b6 0x9442a482d32086))) (q (q (w 0x15943a485dc83b7 0x76c2db85bb0b7a 0x9a434f826b039e 0x12fc2c4879515f2) (w 0x24040a0864d0f2a 0xfc00580e307ce 0x3f5402b805100b2 0x27ea01fc0e703da)) (q (w 0x2be42de89d504d6 0x23ac13b85b7026e 0x3f5401f88311c52 0x2c0f6805900ae) (w 0xd0201fc0e701c6 0x7b611181db854a 0x9de4198671106d 0xf9e3dd86710f7d))))) (q (q (q (q (w 0x28c542850d0ad2 0xb945be46a381b2 0x12fc15286a305c6 0x21540e681df04ee) (w 0xd0c1ae864710c6 0xa940f68a071dee 0x204c33d882c8d47 0x162435188a08daf)) (q (w 0x21e433885a68e8f 0x19343a3869d03da 0x39c42c80e3001a 0x40bc41645a7807e) (w 0x77c6da82e28d3b 0x34141ac835d039a 0x51432388630446 0x1dd23a3c09f014a))) (q (q (w 0x1d1c45047498aca 0x216401f85a7001a 0x6743e2403f81ce 0x39cc2d3c6e10346) (w 0x1412370c89918c6 0xd7c50347478a62 0x68c0d287a68ecb 0x2c62e81a10256)) (q (w 0x43451781088eeb 0x23d675385a69133 0x22f2488ccab126d 0x64474689110eea) (w 0x23840ce825a8eeb 0x38c01f87750dc2 0x1e8c3cf80e710b2 0x39e29887dc807f)))) (q (q (q (w 0x31ba12dc3a31091 0x286471c46e180b6 0x21260f6800c8eeb 0xe6a12dc25b10f9) (w 0x170479c4859973e 0x22f61408ab890fb 0x2c2c53082411d69 0xa040ef82629223)) (q (w 0x271e2e28d14926f 0xc1c6ec820305c5 0x26bc835826b01b2 0x73428a82038ad2) (w 0xa941a183590fb6 0x3425f8a070eca 0x36845308a35044e 0x208c7c38863106e))) (q (q (w 0x191c33982d30ada 0x3e1a183c03f01c6 0x219c15288630406 0xbe406c906a8407) (w 0x342c24d89710156 0x14345338a530c32 0x213c0e684bf0406 0x1934152834306b2)) (q (w 0x1704113800d140e 0x3e1c4318a611b42 0x80e416856d10ce 0x145653082411615) (w 0x38c18386470405 0x2c69f4203807e 0x3334503430780b6 0x21241f78d3e8ecb)))))))))) (q (q (q (q (q (q (q (w 0xc1c19e41ed83da 0x313c6034307940e 0xfa404289b08fb7 0x29842d982271472) (w 0x1a447a448238b82 0x14344d7826b106f 0xb0c672484f8686 0x299c5f08d0a93cb)) (q (w 0xf2c1e7810e945f 0x29ae6d78828946b 0x2fd4536820505c5 0x9042d781cd0736) (w 0x28c23583410eea 0x3004503800d054a 0x1c2444985050a0e 0x1efa536c56d110a))) (q (q (w 0x41fc53586690ad2 0x2fc51c80d9094a 0x1dd40b183728f7f 0xa941a082410156) (w 0x1efc7f5907e82c7 0x1d0439b86c90e52 0x38fc06c8a390a9e 0xfa41a1816301b2)) (q (w 0x142c503864d001a 0x1e2c44988851d96 0xfc1018a6d0a1a 0x96a0b1c0e30a92) (w 0xe746898e7f0cd2 0x3d1c25f872b0942 0x122c2a38c6b0c9a 0x14340b1845909f2)))) (q (q (q (w 0x2214384854914da 0x58e2b68203007e 0x22140b186a11091 0x58e2b682031126) (w 0x378212dcf910f41 0x1cdc4148d8d14d6 0x1cae286854f109e 0x1c441b826b1da1)) (q (w 0x12fc6d38e49107a 0xfa41838b910e56 0x298432688231d96 0x141428583dd04b6) (w 0x58c2b6820301c6 0x1e82183c78b007e 0x1a4c2eb8fcb0ce2 0x1f6c02d83410dfa))) (q (q (w 0xfc1018507060e 0x58c01f8a2f02c6 0x1e048054671860e 0x19c427c81630fb6) (w 0x13e44938203060e 0x80c01f83070ce2 0x3c0a183c1630ada 0x15b401f83071222)) (q (w 0x22f46ff430782c6 0x1cae14085f08ce3 0x11ac0e68a4b0b0e 0x19c400683f30d46) (w 0x213c28285071936 0x21543b284bf06b2 0x370c0718f0304ee 0xfc18381630c9a))))) (q (q (q (q (w 0x28bc28246718406 0x2ac06c8e908d47 0x230c32d82cf05f2 0x1ce430c8a8f0c66) (w 0x13e4427854f0d2a 0x2384351850d0a52 0x1a842d98301001a 0x193433885c103da)) (q (w 0x38c2b68163060e 0x366101803f0a92 0x3eb20b1ca4b0851 0x3620f6ce7f0cde) (w 0x31147c340d98c8e 0x22142b680d914aa 0x295400642039126 0x29841998304859f))) (q (q (w 0xb3c098856d0b82 0xfc2a488630ada 0x36463f820301b2 0x1a7a180c867059f) (w 0x3c0a182c05900a2 0x4cc1b74307859e 0x13f40068be10d32 0x244452a85b31a2a)) (q (w 0xb3c18083070b82 0xfc071856d0406 0xfc206cc64701b2 0x3ffc82b41338846) (w 0x6943c242039c6e 0x6243c880df059f 0x1524071840b0322 0x6945a440df81b2)))) (q (q (q (w 0x1440d0818d0346 0x4d447a41a18322 0x40643c843018b4e 0x6840068129060f) (w 0x152407180df0816 0x37e3d180d981b2 0x13620d0c46108b5 0x315c57e445b87c2)) (q (w 0xb14171446187d2 0x18ce0db8a988a53 0x2e320acc1591601 0x22aa338c3950b8e) (w 0x1a241bc46a38282 0x228c383875d0ede 0x51c69f46898ea2 0x4f464c47658016))) (q (q (w 0xe642048c1c8f7f 0x23f413a89668fb7 0x213e2378a849047 0x2fb2442c2750bb9) (w 0x22f62698acd081e 0x1d92470c46512d5 0xbbc3c848f587d6 0x28be1f18acc92cf)) (q (w 0x25642d185c31599 0x256655a84d1145e 0x25aa51ccfc11ed5 0x1124536c44115ae) (w 0x1bee37d85ba9533 0x2daa46cc14311b1 0x13346368acd08da 0x2b5e561855a9573)))))) (q (q (q (q (q (w 0x1e1a5a4c4c50f61 0x349c0064b65833e 0x2e7e6a0818e9723 0x2ffa5f3c3af0965) (w 0x81c01d4bfb8282 0x1e5201dc5f107b6 0x241c0064bff818e 0x31760d7855c9837)) (q (w 0x1572631c1b10ab9 0x2b344ab4c6f99a2 0x3256110890298e3 0x1e8264cc63b13e5) (w 0xc745084ca38c8a 0x63a508c38f071a 0x33960788ccd80f6 0x2f21dbc3b714ad))) (q (q (w 0x33de0858111058e 0x1e1268ac40f0b65 0x2af43fe4b6596ca 0x20c478287fc957b) (w 0x1e1a69fc7e51b1a 0x20043f64d4d832a 0x20ca400d06f0f6e 0x1f926d3c86f033a)) (q (w 0x64e3e587af0326 0x1e2a6d7c1990f4d 0xe5c2a04de184fa 0xb3c3cc4541872a) (w 0x1dce2068772859f 0x37fe20684130b45 0x1dca70ccb510bd9 0x20023b9c4071eea)))) (q (q (q (w 0x6dc7ae4e378626 0x36be0ca8dae9c73 0x734439c30f10e5 0x6cc1b086e91c8b) (w 0x1f4c0ca87ec8dd3 0x5e20cac5a7105e 0x36c08545a792f2 0x17045fa4e478162)) (q (w 0x31ee1ca8c7a9c93 0x39ce3f3843b0fe5 0x39d641681a30fa1 0xde2746c2cf0f21) (w 0x19dc42f4e9184ea 0x15d43f74e9f90de 0x1c967a687248aeb 0xdfa75dc4d112b9))) (q (q (w 0x67c3e24ebf82ae 0x64e0c98daf0f52 0x1e423e2cb650f21 0x83c48b4edf9d7e) (w 0x3c161518d949dc3 0x329a792c1c7211d 0x3c1419d4ca79832 0x243c50f4f05867a)) (q (w 0x27fe09689fe9e4f 0x3ce61a981a91d45 0x306660c8ea7194d 0x1ec40d28b6d172d) (w 0x210441488470ffe 0x329e0618fc296db 0x1e34753c0c30f09 0x3d260d9831a9e8f))))) (q (q (q (q (w 0x366a7a6c30f2089 0x3d561bd826b0686 0x3d5e20984071379 0x3d7643d81d71015) (w 0x20ca4bcc9791f85 0x1c027b4c82d0cee 0x68c4194f6b8d6a 0x200a0d1c6770fae)) (q (w 0x30c4bc4ccb9996 0x3d567aa837e9efb 0x316a7bec1d71ef9 0x316e1aa8df71982) (w 0x25e256fcadf15c1 0x38442d14cc185e6 0x166c2f54fa18b82 0x3f064538f129f5b))) (q (q (w 0x12926a6cd4d0f11 0x28e43f04fd38e5e 0x116c62f47b38f66 0x1e2a22dc4d30892) (w 0x75c50e4a398506 0x17147ba85ee9fab 0x3fae4bf84a69fbf 0xf6a7ffc3a3094d)) (q (w 0x1eaa805c02b003e 0x1cc2812c7a91b06 0x35746c14cb5996a 0x40be01481eea05b) (w 0x3d2e1318f4b04c9 0x22e60bc88b91a71 0x38741aa830b13e5 0x86459f8e1c9a73)))) (q (q (q (w 0x88c37d4b3f9a72 0x10cc28885509a73 0x3b3609c8ecca07b 0x1c2a7b8cf7102f9) (w 0x402242c485010e 0x3482385c8fd1ed6 0x234023801b03ea 0x5f40bd825704aa)) (q (w 0x6e15a86c90d66 0x1542023c5cd1a0d 0x6c1be41f59392 0x5e200dc70706fe) (w 0x21e0608101010e 0x3e1a060c20b0399 0x42a683c8931c56 0x1002690c55d02be))) (q (q (w 0x2c7444401827e 0x299637f8a649d13 0xa724e5c43b1395 0x3c4a14ec6230dde) (w 0x6b40c4434b8696 0x4ce20281328c47 0x1bbe36189451e19 0xf2e1e883cb15f9)) (q (w 0x33d44dd82e10801 0x79c3ac42e194ea 0x28a621b8a289ed7 0x3e1e152809f0681) (w 0x12924fac9f5085d 0x73282bc76f0e52 0x37261108dc91516 0x10b238dc71b0839))))))) (q (q (q (q (w 0x171469a50598ab2 0x26fc50245c58b6a 0x347668e82649a6b 0x1292834cfeb02fd) (w 0x2162835c2d712ee 0xe64225889b0b2e 0x3dfc6265079872a 0x3dfe218841a989b)) (q (w 0x1e2a83fc2c50d2d 0x101c1f8508b8502 0x199c1028f78a11b 0x17a42f38a4b0c56) (w 0x1c7424f79847e 0x2e8a742c22d1766 0x164c5b343ab8756 0x164e67e8a4b0736))) (q (q (w 0x38425d1c41713e5 0x17c2847c6670bc6 0x2f1284cc59b040a 0x2c8c2f885cb0b32) (w 0x199a591cf670bde 0x2a6a5e2c59b2132 0x2be43c55099a016 0x4286134878aa13f)) (q (w 0x1d96116805b0ec9 0x33be30b8a7519dd 0x326a0abc1571579 0x4545834abd8a6e) (w 0x102462a850708b2 0x42963ac878aa147 0x1572853c0bd0215 0x3dba854c53b0356)))) (q (q (q (w 0x2a343c54f6f927a 0x383e707878a951b 0x156c3458aa512b9 0x25742ac8c2ea157) (w 0x14ec0dd4c2f8a4a 0x2e865d0841ca15b 0x17c2700ce010399 0x1d9411550af8b32)) (q (w 0x18b483f86668457 0x199a3b2c5e3039a 0x29847814e279c4e 0x27cc78150b18ada) (w 0x1d563aa878ea167 0x219a85ac98f0d2d 0x1a5402381cd1c3e 0x18ec2cd865f0bca))) (w 0x129a32fc63f1646 0x24844314b2388be 0x32fc63b0cbe 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,27202970889757340920266758),(13,130868618266211813188427790),(29,596757224603021240072737587334),(31,9150666050926625734753),(35,1139543210836074669),(39,13624508557),(46,58337054090517623562469515),(48,130303671771274),(67,708186330525489717430808944659),(72,56831271426894235342291427456484769871),(75,534854176828936409132123234440),(91,65289853400927223210492040),(93,1103480874954039442),(96,128105521250476),(108,9150620989088540336225),(111,1117019163707097185),(113,16644579511),(115,9335169515515353694236),(123,963870386419859607),(125,8929066404873044705419),(127,86871888822305),(146,119860593377358),(147,1292558934397468686),(153,981899631356141706),(167,981886983952621703),(170,386576056749472643801173466243810168381466),(171,1116998272919207993),(172,76473561115163589048770715),(175,121508115734677),(177,1085484072322023622),(187,240188175866838093827227697166),(201,864778000343957537),(202,1008911880251736097),(203,86867928424477),(208,34759827421229969580310534),(209,8633941003392942563361),(226,36573289955642605348159528),(233,31131758528153741401669642),(236,76473561110659443088392348),(237,842273747041992851),(246,9298194954326089850951),(250,1508759207657734176),(257,9298086856938037305359),(265,139104932995265),(266,32340684347767820887670790),(277,73148646149317538956542123),(279,8633913992245169733770),(284,1058448728716075162),(285,61147003124512628533347499552801423432),(293,66498447071048940483936394),(301,1982698),(315,133056612008000),(326,131954281685166),(327,31435871654542306642878486),(330,17833685210871661313736710),(334,307044495029234019142147137554),(347,1094503917571096746),(348,7626493056676983223126425174900808),(358,616567288136508743590943850657),(359,123155503390753),(366,131953878524016),(367,846779546699489450),(368,71032435610619941236367519),(381,123155906789409),(384,58035339135439730027274273),(385,557138306461838825513752363142),(386,8486466158036507517062),(387,105563586043937),(396,1116998273120780440),(398,1116994424628682904),(411,123153423212631),(421,96718677764131256539545629),(422,37478951172067865624117276),(432,106115020071065),(440,76171181924159614625366172),(448,9298167937122211668057),(457,162183602864200),(463,3579060206902842753046),(469,5132029055486026288220689879654604),(473,1040449725315760270),(475,8671010166567827783815),(476,4665484109443757495728421985124487),(485,1058466323519627465),(491,1917114),(499,133056611680280),(509,13245271208861257801798),(512,1058448728715944075),(513,37480722275694266527842348),(517,123158188507169),(523,102816753819818),(527,12322888959833724805134),(539,932341341542989959),(550,132506252378321),(553,131956429430990),(554,123159598211278),(557,75264524637605818181296335),(560,8670956116774760267930),(577,102266796220470),(578,28110329535413350150782982),(585,9150688561780017922200),(600,896316391606640786),(606,85768014127131),(615,119311441690777),(620,136904298930380),(622,136903761952921),(623,9298244509318241820880),(626,14832836817),(628,1117015867454570648),(630,869291496448450713),(635,3579078225696647274521),(650,76473450479738993235148974),(651,1135030266030686301),(654,9298086840441269624910),(655,37480131907821365445066780),(660,6973693518111768363158),(661,121510733349021),(671,139103053611165),(672,1135030266232520905),(692,4464548965583463874585),(698,886434587192676242981432901662),(710,33853797224871843798024232),(711,36271648864101102483046444),(712,36271907132035531643879464),(713,75264524664632913168072911),(719,1121524413810245804),(721,9150670557827942711496),(723,16926990787607296603275286),(735,1058466322915647623),(738,76170997623352613229904026),(743,58337496888945382551404692),(745,1982650),(746,9298240006267967209642),(762,931039112868091513011654033446),(765,93696068076206599713513494),(781,128657894359136),(785,869282149592932502),(793,1139539363686260893),(795,9187577554573475643545),(796,1135043461982617789),(809,1020120928945452853645913292880),(811,1085473625619234976),(815,9335174030110030954703),(818,15704998003),(824,1139544861915750605),(830,15053101673180065120314),(832,37783396393906147640672288),(835,981871590655615111),(836,888878731603387024313852297264),(846,8043645193034236928064),(847,8486466158039661658246),(848,1058470171944280203),(849,986402128519151755),(850,34456525915544702910005266),(851,222652312666118),(852,224851335921670),(853,1842034374364004401),(854,1508763056686546982),(855,34155991687204313848217632),(856,3514655),(857,3547439),(858,3449113),(859,3514649),(860,3547417),(861,14206428078128464511811598),(862,3416349),(863,3383583),(867,9150593972441799458873),(868,3547423),(869,8670960626971927077021),(870,218256548134952),(871,19647258394225192691089440),(872,195166803951656),(873,3187015),(874,990912325216264334),(875,119859653853248),(877,1013428677173059743),(878,164380478373928),(880,114363102224523),(882,3481903),(884,106114617417881),(885,213310893555784),(886,1819518576525467666),(887,10588822942266880737311),(888,2892087),(889,2548015),(892,3547447),(893,581900130816564151434016440476),(894,136355885244595),(899,3547457),(900,1085496717980950733),(901,2292130182306663800595177550299156),(902,3318087),(903,307044495029346623428428890164),(904,224306009833544),(905,3318099),(906,130307833077937),(907,3187019),(909,1661872248267030542),(910,279805884750272098667825020966),(911,3481935),(912,3514703),(914,1072180897788982561040507330582),(915,130305953980587),(916,3383639),(917,1085495067505189033),(919,3514711),(921,827043686533867342118183862342),(922,111228887008355488753393767),(926,3023201),(927,109412615340170),(929,623996742093032377856596467912),(930,2908499),(931,1139531116342124698),(932,68611004897670781668360230),(933,3449191),(934,1400676665629884454),(937,1058466873409667279),(938,981886983817388059),(939,1085481323139948679),(940,1058448728514674830),(941,7627097171416228316220263823319101),(943,279803768576640410460558196758),(944,299615645646426766220542205984),(945,1139534415481405600),(946,5132066196709962116018579747209384),(948,1441257437901750304),(949,131954280636463),(950,11806208973589243494429),(952,36574286124867380446691360),(953,1085496717645291693),(954,467997858884264306003884032134),(957,7896026202252887867535),(958,1053937981860438171),(959,542278793642921171429886263318),(960,1053958323832209555),(961,3383631),(985,963870386419859479),(991,990912328840241299),(994,105563586494497),(999,871575682010008341325995057232),(1005,8929291605748087439565),(1016,138554169868318),(1024,123155906756641),(1035,9150593984536695742522),(1039,16913350842),(1041,34154552733070276633559054),(1051,9335137990317962666160),(1060,71031291808897980798419078),(1063,990912328974688403),(1066,133056612188246),(1068,76473708761179823500034248),(1070,138554572169328),(1073,16242262234),(1074,626472622208528145703354466485),(1075,16242131130),(1081,869290946692645017),(1086,76473708761182573487063239),(1089,138554573144176),(1090,13577312604388730609711),(1092,1139543762806513837),(1093,1085473624679514269),(1096,138555110080632),(1097,16913416378),(1099,105564794134577),(1100,55616786528941771532173446),(1101,8892389116998885998797),(1102,113813011112078),(1103,968358042658816138),(1104,1523895),(1105,3383655),(1106,2941249),(1107,2629919),(1108,1445673074652561430),(1109,932332544376094859),(1110,1616818657659502606),(1111,9150621011627119288416),(1112,9150621011629736509529),(1113,69518842983037269615321177),(1114,3088695),(1115,871584749913088801011032358944),(1116,86445058993852977741291542),(1117,783720354011013254),(1118,76473487328187847724949713),(1119,2941215),(1120,19647110820264355939139598),(1121,3449209),(1122,1445722007819452472),(1123,1445722008624889912),(1124,36574286156377732283760672),(1125,1094495120135372934),(1126,3383599),(1127,3088671),(1128,26599578134303431016497166),(1129,299615645461932312132019552281),(1130,12986944725439260139551),(1131,13872496542763753201752),(1132,986391685037818015),(1133,2892063),(1134,255042247670909137507758366745),(1135,136354073100408),(1136,8302021239699354034383),(1137,1058466873409683663),(1138,1400672816600907808),(1139,36573843430029008950460454),(1140,131956026589296),(1141,126458468450406),(1142,36574286084320138245832736),(1143,3481959),(1144,119311240405195),(1145,977397681265098894),(1146,8929210537655454359691),(1147,37480722275684918531293224),(1148,11142297321521979711530),(1149,71635164107590728847581198),(1150,11806425149669892284448),(1151,9335169514413695025309),(1152,1786042),(1153,8486322025257252274310),(1154,123159933567072),(1155,932333094467477639),(1156,15705260218),(1157,109413622153383),(1158,1020099166546597742856454406176),(1159,1094477525801844870),(1160,626472622208528154501192302766),(1161,11437526296992653131814),(1162,1062978716488294539),(1163,14508844018487257410519054),(1164,7121280982050149761170),(1165,139104596893867),(1166,1013416029701980302),(1167,8154325639884241059904),(1168,1139543212648366288),(1169,76472675527300427052957836),(1170,1013430877135569050),(1171,1139543212648317130),(1172,19647258394216945615552526),(1173,106115288629401),(1174,1013424278857834649),(1175,1085491219751624864),(1176,1139513522008596634),(1177,968361891486441614),(1178,932341340871843994),(1179,1085468127255675049),(1180,3514721),(1181,2892097),(1182,1085491219751575712),(1183,24181431311148993462222862),(1184,139101174472872),(1185,1139543209829441713),(1186,3449143),(1187,1292586425543950368),(1188,120407060603014),(1189,102814874558598),(1190,16913219770),(1191,8264992611671437213754),(1192,34155991763778153507848224),(1193,36574286156395326617550880),(1194,1013431426891784399),(1195,1139534415280070816),(1196,614091105937163543278098448591),(1197,1139534414675706009),(1198,139103322218696),(1199,9298240007366338158752),(1200,1139531664957218976),(1201,1139531116141191322),(1202,1139534415481012378),(1203,105561236906039),(1204,113810124980367),(1205,123709286916303),(1206,3383607),(1207,36574286156372784414244886),(1208,36574286084320138514333728),(1209,2629943),(1210,19647073926779507122053142),(1211,2810167),(1212,195611453197918226425913270294),(1213,76472860111866094232944800),(1214,3449175),(1215,2810143),(1216,26599578080260235488083990),(1217,3088727),(1218,2547999),(1219,106114751733806),(1220,1292563332980850710),(1221,7896026205551691227270),(1222,1139516820342284448),(1223,139103053766856),(1224,9150593984536427307062),(1225,2892119),(1226,869293696008708268),(1227,7121294495597676847276),(1228,932347937941610635),(1229,106114953126063),(1230,932341891634380959),(1231,869298644347756697),(1232,788217906391629963),(1233,720663362091032723),(1234,842261101920067731),(1235,1058466321573306507),(1236,869297544769192109),(1237,1139516821147631770),(1238,1523827),(1239,29319845722916825407553568),(1240,986391133402873998),(1241,842267148361449518),(1242,71032730817082911062605962),(1243,102815008776326),(1244,1058448728581857446),(1245,842269348257251467),(1246,1062978718233223343),(1247,932341340804694166),(1248,1085473625686343855),(1249,986402131471908998),(1250,19647258394225192422604814),(1251,9150670557278186627245),(1252,2892111),(1253,34155733468823776454246414),(1254,1139543209829310624),(1255,2744607),(1256,66801121396443998319747208),(1257,26599578080260235488075790),(1258,8486340029205837258813),(1259,9298212941231439749181),(1260,13208413754460270542886),(1261,116560246309013),(1262,14508844000472858901004302),(1263,9150670557827942449320),(1264,138555109081203),(1265,8486340030308973068315),(1266,139102986346675),(1267,3481969),(1268,129206173802669),(1269,70730204160225930347012234),(1270,131956429463761),(1271,109411541598346),(1272,1040445877024710791),(1273,8929070911221921120426),(1274,8634058125027579117706),(1275,8707908161061572706400),(1276,71335294263840300300902575),(1277,34156139261156903793066016),(1278,716158662750707862),(1279,968376734893449369),(1280,8080646800016091431062),(1281,1116998273120780461),(1282,8634062630277010899082),(1283,6936818045460759527558),(1284,864792845160399020),(1285,932332543839166602),(1286,8486484158686758821927),(1287,968387732895285383),(1288,5111781296717240300404234865836184),(1289,968361341193633926),(1290,118208171532426),(1291,113808983597127),(1292,102816753819802),(1293,98967926169768),(1294,16624574905800796888285198),(1295,8633918497494601515146),(1296,136355885326525),(1297,1918659564040838266886),(1298,13872496542762679066649),(1299,102816283836477),(1300,7637740269920173834383),(1301,113811198722191),(1302,55616823422433217888854151),(1303,8670983143871089336523),(1304,16710942806),(1305,9150639008432972570679),(1306,7416487435122425118868),(1307,19647258394225192691040270),(1308,132504104607790),(1309,936862532081139847),(1310,4464580488031405129753),(1311,76170591763467142023053466),(1312,96720965453179301778620448),(1313,103916399558813),(1314,1116976274834137143),(1315,990912328639144095),(1316,1089975025887764626),(1317,132505379938511),(1318,13872496542762075086873),(1319,13208332681418425950255),(1320,932333094467453063),(1321,9335169527061367455956),(1322,129207784136843),(1323,1058466322848465038),(1324,8892393616199191724208),(1325,129207784038539),(1326,11806461178466844147744),(1327,13872496541113814548536),(1328,1139543212648317098),(1329,1139514622124327080),(1330,1020139065046356348182167224352),(1331,1139544862318485724),(1332,7084261359569871495198),(1333,8486466157489234174016),(1334,76473524289237686672826575),(1335,9335110971469111836861),(1336,96217938935951),(1337,2040035),(1338,1859767),(1339,1139531116342493384),(1340,986406529451647123),(1341,8634062628074900676755),(1342,1094495670428688586),(1343,1445686270402904086),(1344,19647258430258388293386262),(1345,7933045819780329840787),(1346,990912328639144083),(1347,139104060407989),(1348,103915594293390),(1349,96218677321870),(1350,8486322022507198136366),(1351,136355885252787),(1352,788221204657979531),(1353,139096073543773),(1354,139104060145781),(1355,1103514963975757970),(1356,9335147004664445804751),(1357,1085481323139809415),(1358,1103514961828012178),(1359,1085473625149415596),(1360,716156463526002822),(1361,87421443301514),(1362,1085497268072218825),(1363,986391134678106271),(1364,1135026963334570077),(1365,113810124955694),(1366,1693488158186602552),(1367,1013416029702013078),(1368,1139516821281865896),(1369,1013430327178813600),(1370,1085491220020134095),(1371,1139544860908855483),(1372,626472621950201671078523887816),(1373,131945757810735),(1374,9335169527061703041229),(1375,8080624275417260540046),(1376,1094495120404332698),(1377,123709890977992),(1378,121510599164104),(1379,936862535503962271),(1380,968388282987135177),(1381,1080969475833340072),(1382,123709622509772),(1383,7084401006900703273116),(1384,16624574910307145563291670),(1385,13872496542762007986201),(1386,1058442130840731787),(1387,1013430327178821832),(1388,9335151511563212128460),(1389,138553096077336),(1390,106115020226720),(1391,614090802156015483349516943512),(1392,74960522106096258303393944),(1393,123709555318944),(1394,614090803336724210853124243608),(1395,1013416029701955726),(1396,1094477526070542490),(1397,869297544030929050),(1398,123709823721632),(1399,139104060383445),(1400,8486186851289478258712),(1401,986376289995956366),(1402,58337644507935618977054880),(1403,1139539913039519898),(1404,792729753094414482),(1405,1013412731167121555),(1406,1058466322915647686),(1407,12986944727638752886809),(1408,1139544861244612796),(1409,1400655221998616608),(1410,4316911943906366947368),(1411,26599578134303431016529942),(1412,6973675491067398676618),(1413,76473450479738993033724076),(1414,299615645461891771488432029721),(1415,1859799),(1416,139104597278893),(1417,8634067138824709456076),(1418,16926990841650492131688462),(1419,34456525915544701768908806),(1420,1080987619922960590),(1421,134702725243050),(1422,986391685037965471),(1423,9335137998015349399721),(1424,34155733486843123370377230),(1425,12618090910408099020822),(1426,1544788004408262688),(1427,29319698144468883111936022),(1428,869298094524833945),(1429,123709622419609),(1430,29319698112917294823981078),(1431,29319698112917294823981070),(1432,86446239585456102966550550),(1433,64987548258139110620332170),(1434,114363102093451),(1435,1139539913509396685),(1436,1139539913509298381),(1437,29319698112943136233275424),(1438,1292563883072307222),(1439,626472924439766858985140256943),(1440,13577312604388730871887),(1441,26599578080272879938953242),(1442,12987052816778052313120),(1443,1139516820946149533),(1444,7600743172038122463310),(1445,869297544769020057),(1446,76171182131347190535807180),(1447,114363102478471),(1448,1049444827861950624),(1449,1085491219147604103),(1450,1013416031648391321),(1451,7969714103204348854407),(1452,34156139369260888311283782),(1453,8486466158589753508040),(1454,279807093454708262015361998880),(1455,10551929453568162258970),(1456,102264782872600),(1457,37481017459623294560436276),(1458,85772108046369),(1459,8671005660219488985293),(1460,71032878418060948539039944),(1461,1058469622188753101),(1462,39881383643388025501506792008601681967),(1463,1139544862318100653),(1464,986403780672577675),(1465,11437373169657520209951),(1466,131955691233486),(1467,1139544312226996437),(1468,8707921672962785788108),(1469,1697892797673570336),(1470,36573843362462369485094944),(1471,846779546229530781),(1472,1139544312227045589),(1473,123709354016928),(1474,8670983144970466771151),(1475,869297544366366874),(1476,132506990280809),(1477,806232304901111955),(1478,1139544861982859464),(1479,100949475365906288218857546),(1480,7932942212797027139718),(1481,98416425255046),(1482,87971601760395),(1483,96718234826095207838384153),(1484,4464634531228745654297),(1485,132504104632497),(1486,8486488679886492393677),(1487,64684246680382504472526987),(1488,24181431311140196295327758),(1489,8929070911222122463402),(1490,9298244509316563935374),(1491,842260551895761030),(1492,896304297448423559),(1493,8117288055794293702795),(1494,1292595222710714416),(1495,544757696257681158551681302668),(1496,4206335084793312657414),(1497,1053937981860438159),(1498,299615645461891771489036132384),(1499,596758433233301074223644999712),(1500,981886983818403975),(1501,1139540462862344379),(1502,120960977158227),(1503,623995230898868868974619549850),(1504,299608391316660265001536274438),(1505,1950094376806318112),(1506,9187577559522083471529),(1507,869298093719552153),(1508,129207783759947),(1509,1139531116543705242),(1510,1139544860908806301),(1511,9298240006267967611082),(1512,76473450479738995181469900),(1513,849303339624973870246088081440),(1514,534850550051423518200377278598),(1515,106115557032093),(1516,8855306451275415355552),(1517,1085473625619144864),(1518,9335174027361318961352),(1519,120960976576587),(1520,1139543212648267957),(1521,133051108532248),(1522,1062978719844114637),(1523,7969961829224621981831),(1524,827042477460455760500823244872),(1525,1008927826593300680),(1526,9335169527061367455961),(1527,11806353092076122865689),(1528,1085497266998477000),(1529,132506990485703),(1530,132506990485680),(1531,123624987840968476690931730),(1532,116008611299462),(1533,1058466873409265803),(1534,299610809352780439751368310816),(1535,117651435364375),(1536,1058466873409495179),(1537,62266099893248066636038278),(1538,8154447280511064170674),(1539,76473192009122789901680778),(1540,1139516821147566234),(1541,76473524199153047258488986),(1542,1103515515208163498),(1543,986391685037965469),(1544,73146911988722182323912850),(1545,8929066404872709161106),(1546,29319845686869884500394006),(1547,1139543212648243401),(1548,8965964399368870273158),(1549,7637672709877576908938),(1550,8929215044004330766538),(1551,1085491220020101280),(1552,12618036865563303231567),(1553,1540347076943732806),(1554,1058452027854921882),(1555,1085491220020125856),(1556,9335137998014946812064),(1557,864778000075071521),(1558,1139544861244612669),(1559,626470808782878217314353397921),(1560,139100906021032),(1561,37481017459623292949594152),(1562,67708000345698095848497304),(1563,6774587278111916776881606179225670),(1564,1085496717980852429),(1565,1121498024121827481),(1566,1139540462862344349),(1567,1139539913106481325),(1568,1139544860908806325),(1569,1139547609687875765),(1570,986391133134340230),(1571,3579060207452397232153),(1572,181970382438406),(1573,864788446912536744),(1574,76473450479738445022986409),(1575,842273747645841542),(1576,842273747646120104),(1577,10551785325185745502233),(1578,130306826453197),(1579,986403230916870298),(1580,32039854976035745423245318),(1581,5132063721736688653471193010454680),(1582,1013430876934234265),(1583,8486479672687237652682),(1584,1058466323519676623),(1585,1013430876934512799),(1586,9335110971468507898056),(1587,1139544861915488429),(1588,1103511116020621519),(1589,986399382491603098),(1590,76473708765686172778922184),(1591,1013428676837245085),(1592,9335065929424584671392),(1593,76473708761182573084483798),(1594,1040445877025063113),(1595,76473708738656327737770163),(1596,8080642289267893158022),(1597,1008927827197239452),(1598,10551929453568162258958),(1599,120409073868934),(1600,1053939631262097546),(1601,1094495119531794579),(1602,1139543212648243404),(1603,1117015867454570701),(1604,932353985255563403),(1605,869298093987979421),(1606,1094477525197996179),(1607,1540340479873966102),(1608,8117553796212002873523),(1609,9335147000265996673211),(1610,69520134529876093897367686),(1611,34156139369260888915304480),(1612,9187325328253854843050),(1613,9335169527061703000269),(1614,130306356682952),(1615,626472622208523650349258932396),(1616,936862535436583047),(1617,1761394),(1618,13577348635934461657136),(1619,86441110935733452277014553),(1620,85772108308513),(1621,824246703410593939),(1622,9335137988668561154249),(1623,16926990841650492131713038),(1624,1139544311153000629),(1625,1139544312226742453),(1626,1544765462204956694),(1627,8892375600151817486536),(1628,1139516821147631786),(1629,1058466873409659027),(1630,1121520016837714127),(1631,9335137992516986142927),(1632,2454367173192523396179511424000022),(1633,106115557187752),(1634,131953543487662),(1635,1612416774937829414),(1636,74055672631994578025996458),(1637,128657491673142),(1638,932332544376094855),(1639,1445681871819456526),(1640,123709890822301),(1641,986403780672577695),(1642,851283146058317978),(1643,102816485294234),(1644,986394433816969373),(1645,1085473624813813926),(1646,68010084159090768928293020),(1647,1058449279075868826),(1648,932356186829086859),(1649,981904030141407378),(1650,968387730009702535),(1651,896312544523829383),(1652,120960977551507),(1653,120411087610010),(1654,936862535235526815),(1655,74962403921718345767469234),(1656,614086269680446730454357508248),(1657,1094478076094881962),(1658,71032730812578761746538634),(1659,534854175943384603354314457224),(1660,1139516820744831129),(1661,1094478076094660755),(1662,1121528814205788361),(1663,139102986313901),(1664,1049465169229701254),(1665,1040428282691272873),(1666,103366643761299),(1667,1135040161769996445),(1668,76473081472792229632860314),(1669,136355885244596),(1670,128657693171867),(1671,1139531116342476954),(1672,932341339932188810),(1673,1085481323207401670),(1674,1058470171273437386),(1675,1950085030084952078),(1676,1008921229322182856),(1677,9298023808193931870364),(1678,623979815212848661163731550350),(1679,130304208887976),(1680,557138306314228841378277933192),(1681,106113677860894),(1682,73147133372170714242826386),(1683,968376734960574611),(1684,986402131404865678),(1685,986376289995833483),(1686,1058470171944542378),(1687,279794095952418218034696757270),(1688,1085473625619234989),(1689,1445686270402904102),(1690,579422134822602597914417217674),(1691,34154552751084675411476494),(1692,581900130816564151434351984796),(1693,986404327542382734),(1694,1139531115805270173),(1695,38219483530618670629929661365341126678),(1696,963870386017198219),(1697,824246153319137418),(1698,76171182131347190535807123),(1699,1089992620221554834),(1700,8486511180284925698087),(1701,9335146996416699236506),(1702,86871888109601),(1703,1013428677307007133),(1704,1139531665762648237),(1705,1049465171377447046),(1706,1035947225669755014),(1707,1121528814205796553),(1708,129207784546474),(1709,86866720579599),(1710,113260301246479),(1711,138553096405056),(1712,119860592877646),(1713,138553096519758),(1714,138554573013104),(1715,138553499271264),(1716,255042247670909129261354000398),(1717,12617969311018801094687),(1718,138553901924454),(1719,1058469622188712090),(1720,138550679658550),(1721,138553096323126),(1722,7600896314770914394139),(1723,8855274911783164182555),(1724,138553499009120),(1725,12987070831177165439005),(1726,160949132097932079029763121166),(1727,1085496717980688557),(1728,123158187483167),(1729,26296202859679909463449614),(1730,138553096126494),(1731,12322934001327489499150),(1732,827016490278240978391219650574),(1733,7600923311624432263215),(1734,7600923336362504347663),(1735,788217906391597191),(1736,788217906391621767),(1737,986376289995923603),(1738,842272098110234792),(1739,6936818041062713081990),(1740,846779545692659851),(1741,846779546095444138),(1742,130304678682797),(1743,133055739748507),(1744,9335169527061300076717),(1745,842260551761551502),(1746,69520872336584250657857686),(1747,8634085138372831223839),(1748,986399381686542483),(1749,109412682375302),(1750,1058466322848006215),(1751,702645109115854879),(1752,1094480267869478976),(1753,833262149740863630),(1754,101716571013289),(1755,842274846889312426),(1756,1860043827621675046),(1757,136351925076083),(1758,76473487157030168680571050),(1759,995415378779332754),(1760,65289410570967669760229511),(1761,9335169526511208620205),(1762,1139539913509134509),(1763,1139539913509036205),(1764,6899893027717902352523),(1765,6899893027718841974926),(1766,8264857502583775559738),(1767,1013397337601654926),(1768,9150670557278186635437),(1769,102815948431406),(1770,73148092724462484783751307),(1771,1085495068646342832),(1772,1139543212648366256),(1773,968361891486474387),(1774,788217356300238983),(1775,968370137823658119),(1776,132503030833198),(1777,986391685037899935),(1778,842274846687953050),(1779,968383331963191431),(1780,73146948904731627220058258),(1781,62266284428245547189616774),(1782,846779545021571211),(1783,101716906614955),(1784,1139547611231781052),(1785,7600878270131204579382),(1786,9150548933144977547322),(1787,9335151511563211866284),(1788,626471413208682846405227020459),(1789,76473413397078220452782240),(1790,55617118610871343442477204),(1791,9150670554528803823816),(1792,6826106051974229491854),(1793,1058470170803527855),(1794,1135028616763613340),(1795,9298172442926029996188),(1796,9003105606939358675099),(1797,96768768532615),(1798,1085466478122492072),(1799,132503232192558),(1800,1139540462124204220),(1801,1085497268139139241),(1802,12987016787981905813536),(1803,13577348635934797389872),(1804,8892393599154747941024),(1805,1139531114798727325),(1806,1139516821147680944),(1807,1139547610761617589),(1808,9335174003719671251113),(1809,1085491220020134100),(1810,1139544862318485692),(1811,626472924513770026206316077240),(1812,128658297012326),(1813,990912328639144093),(1814,1139544860908757149),(1815,1058466322579603590),(1816,255041945181199821217651351566),(1817,1040427732398391434),(1818,1058466322915647630),(1819,9187487461139176210465),(1820,1121520016233603229),(1821,9150548930945954291766),(1822,1117015863091470423),(1823,1117015867252736089),(1824,5829855740962542395422),(1825,1914087023150120998),(1826,7121253956603625078937),(1827,65289927079803932852248712),(1828,1139543212648112304),(1829,1085491218744606873),(1830,8892344068353730928655),(1831,1049437680969285774),(1832,4746653365566915461945481910894726),(1833,6936818041062713122950),(1834,1103511113872875695),(1835,1013430323420307610),(1836,8302025744398761451680),(1837,1013428127618662560),(1838,7600878300365559554063),(1839,12987016787981637378080),(1840,5132063721132225748185072384049332),(1841,1080994218401956011),(1842,15235178663),(1843,134700644655253),(1844,9298167906338033598497),(1845,837756402579759239),(1846,120406858768467),(1847,1058466322848104590),(1848,74960522106096258035064984),(1849,8855364983771751915550),(1850,8043645193034236903457),(1851,108202698242195238399959087),(1852,96768768458791),(1853,981899631557959818),(1854,117654657032263),(1855,9298194954321929101383),(1856,1085491220087267537),(1857,38884584370724171464149310769110007942),(1858,70730646913613844503167147),(1859,96768432914478),(1860,96768768565387),(1861,9298276032309361516649),(1862,123158188458017),(1863,74961702814824861019668632),(1864,11806425149670160793647),(1865,119857237205085),(1866,1058466873409658961),(1867,824246703410593945),(1868,128655343943704),(1869,6789226075725204021383),(1870,8671005660219421343883),(1871,128657894621280),(1872,8043492070650799120522),(1873,846779545021571229),(1874,927828395059961990),(1875,83566574952471),(1876,103366643605651),(1877,8633923006042299809964),(1878,1785971),(1879,9335115474518849102011),(1880,9335137998014611202235),(1881,1139543211641364653),(1882,9335169527061702738093),(1883,1139540463198101692),(1884,1013431426757615773),(1885,1139534415615697111),(1886,1139513520800653469),(1887,96723215973969593341706272),(1888,57124143269719434202447886),(1889,13872496542763753201720),(1890,1058449279075877039),(1891,1841989291971141638),(1892,990912328102273181),(1893,1058466323049701515),(1894,8080516178031825715357),(1895,57128054056024804384047118),(1896,463043377573595008880301309966),(1897,279803768429039432424491483185),(1898,9335169527061367193780),(1899,9150580475388960710808),(1900,5132063722038993922395282962063532),(1901,66800641758581733673123996),(1902,2064499),(1903,96723216019022088128299040),(1904,51683349887643250088689678),(1905,1786039),(1906,9298240006267967250602),(1907,13208413754460270772262),(1908,1040437628540108969),(1909,8080516174183870578843),(1910,8486430102296889712670),(1911,123157785501792),(1912,8671010152272834715817),(1913,1013416031379914905),(1914,1013416030842986649),(1915,1139513522210095258),(1916,8486430115490425069607),(1917,1139544861982597307),(1918,126447528566823),(1919,126456051392551),(1920,136349643120727),(1921,16242262202),(1922,8965964399368870363290),(1923,9150620988537844391975),(1924,12322780866295170981919),(1925,100949106358957323512569887),(1926,11437373169657520111647),(1927,6125438744705404038538038238920710),(1928,720663361889624199),(1929,11806425149670160719904),(1930,11437247068317056942099),(1931,8265069139324829949967),(1932,23878056036510077672480790),(1933,1013431426757140633),(1934,279794095952431733781381193750),(1935,792729753027199111),(1936,1013416029702013070),(1937,747805852612901954708832616486),(1938,9298244509318174343337),(1939,73450877460084016599351430),(1940,1058466322915647503),(1941,1094495670428459155),(1942,986402681496125579),(1943,604188190085763263703031169171),(1944,8892389113150192607367),(1945,1139539912234213546),(1946,1085496716705767594),(1947,1085496717511073962),(1948,106115422740637),(1949,1013430325634900122),(1950,8486515704233438339277),(1951,11437733493362508881970),(1952,1751930493697449994),(1953,1013429227197423769),(1954,9335137998015349260457),(1955,100065758928919),(1956,614076596982460083579682824349),(1957,8597218666330316988586),(1958,7121285482350571135129),(1959,76473708765680674817704089),(1960,1013430876934668495),(1961,1139547611231649980),(1962,96720965439677298989531168),(1963,1058467422225785007),(1964,1121502422705283232),(1965,9187491980133442781341),(1966,8855473083357954695207),(1967,927837190884548746),(1968,9335174032310597722319),(1969,1823983689688825871),(1970,1139544311153205436),(1971,1139543212648169648),(1972,128657491755072),(1973,8670811988390866698375),(1974,1085495068646301872),(1975,1139543211977146528),(1976,14508844018487257410486286),(1977,8670987648569691422859),(1978,129206173704365),(1979,139104060121269),(1980,626472924402976965725456310443),(1981,1139543212715114672),(1982,255039526444008785631066185753),(1983,1504317179809054790),(1984,11806461178467179749408),(1985,16913350874),(1986,9150404801458388541468),(1987,842273747041968275),(1988,9298276025712023183453),(1989,2064602),(1990,8486466127797655748697),(1991,76169411027718040785748122),(1992,1917043),(1993,932341891634348167),(1994,129205167022126),(1995,96768164479022),(1996,100061396852759),(1997,138555109621880),(1998,96768433111086),(1999,26296202859679909463449626),(2000,76473708761182573486997692),(2001,108202661326189092844003375),(2002,842268248410013742),(2003,10552357313124948500506),(2004,136345952133207),(2005,106394770402078992993280032),(2006,1121528814205796521),(2007,131955220553809),(2008,106114953125934),(2009,1917053),(2010,102816485367922),(2011,1589801458478759958),(2012,138550679789622),(2013,26296534923593984359268377),(2014,100065759207481),(2015,83568722632727),(2016,10588940040805330313248),(2017,10551893420373096783894),(2018,86441406191725022686732313),(2019,2039922),(2020,128657491869774),(2021,139104126632042),(2022,1982682),(2023,35365286342613526883942406),(2024,4908922536848503224489126426689708),(2025,1932092624492609558),(2026,31131869222130632009891854),(2027,1917146),(2028,100063678832697),(2029,136351656190009),(2030,11807033199941621612576),(2031,1085496716772851885),(2032,128657491476510),(2033,34156139369260889183739936),(2034,9335169527061300125869),(2035,12987642854850899345440),(2036,792357796324418850233786949664),(2037,1292580927314640918),(2038,131957100593264),(2039,1837521980522823709),(2040,14315218390085811142728),(2041,1585388571379499040),(2042,138555109884024),(2043,138554707279968),(2044,2064443),(2045,2064570),(2046,31435871654537908059422734),(2047,12618036865013211848726),(2048,85766269542459),(2049,113252852031503),(2050,8043744286519219970071),(2051,11843201539279130247199),(2052,240186664156269352916145717279),(2053,8560262142083443318919),(2054,138554572750960),(2055,6863008500583537827867),(2056,138552291049550),(2057,1523837),(2058,34456636623030741790441478),(2059,113261375897615),(2060,85768417058849),(2061,8376917447770257617167462351634511),(2062,113643491624268673533354039),(2063,1094478076094881946),(2064,1139543212648005808),(2065,9150512902143969075257),(2066,3691789782859409328379071029248014),(2067,9298244509318241558704),(2068,132506990280785),(2069,93698687838172068329078806),(2070,4178567593700861147179912358264863),(2071,1035927981128999055),(2072,128105185681579),(2073,76171255918323485374070989),(2074,10552249226735435120654),(2075,9150512868060786516039),(2076,133056612270176),(2077,2064618),(2078,12986944727088460570656),(2079,931005871798895159290219675704),(2080,136355146842232),(2081,128655343992862),(2082,7121285486749087408281),(2083,9335151511563211907253),(2084,136355147104376),(2085,128658297274470),(2086,1916987),(2087,123159932985440),(2088,128655344189494),(2089,86871888371745),(2090,869297543963713689),(2091,1697905443869343766),(2092,8302030242499689455758),(2093,85765866643483),(2094,119859720986811),(2095,106115557179549),(2096,138553498271835),(2097,1139543209829400749),(2098,864774697848676383),(2099,119859250921496),(2100,26297162157915291007500302),(2101,26599578080273431238426646),(2102,119859251167286),(2103,86871619936289),(2104,128657491427352),(2105,133055941132384),(2106,8855473044873370263623),(2107,9150512885652569923662),(2108,76473708761182573151494313),(2109,9150422813660022513722),(2110,8486367031562886520896),(2111,1139544860908789941),(2112,9298275991627162722397),(2113,9298122867041077305433),(2114,846779545692659869),(2115,138552827338838),(2116,1058470170803527819),(2117,132503030800430),(2118,995415378242396298),(2119,5132066197616804036663893900624056),(2120,9298244509318174482601),(2121,1013424279059169433),(2122,1080994214576505000),(2123,7121271971551621914777),(2124,72846340893923491622494343),(2125,8892344074405005230233),(2126,1085491220019675289),(2127,792727003308638254),(2128,93469629595694),(2129,4807475835878983643132220512919574),(2130,1058448727910498350),(2131,4381525415372983356216728001593480),(2132,1139534415279677597),(2133,76473598080715931871019216),(2134,76472860120859546169360536),(2135,1121528812326690992),(2136,9335142504913444487338),(2137,8929278077354535977130),(2138,1139544860841803964)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573984,get4 s2573984 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573984 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x73436a868b1789 0xe6c3158bc48dab 0x1b540068a9b039a 0x18fc5ce842b07d6) (w 0x2f1434690b28dab 0x1b5403f8e85039a 0x18f431f86410c76 0x1efa36ac5c10cbe)) (q (w 0x3c0a3dfc39b131e 0x1efc2cc86671432 0x2e7431d800d027a 0x170431e863f0cbe) (w 0x3cb285bc6d50c5a 0x2afc24e4f2d80ea 0x42d421682cb005e 0x2d3c03d839b131e))) (q (q (w 0x1b5431690b70eae 0x197c796863f173a 0x33f45ee449d8c7a 0x7346218f028dab) (w 0x17343158bc50b82 0x1b5431d839b131e 0x73255fc63f173a 0x2f162e6868d178a)) (q (w 0x7341408e852165 0x170431f863b178a 0x2f162f885cd0c82 0x2ae27c8d0d0155) (w 0x2ae0558da91e05 0x11d459a83eb0a15 0x1a5c07b80ab001a 0xaf416382c5061a)))) (q (q (q (w 0x42645e2862d0cce 0x127455f83970b32 0x2e7436a85cd0b82 0x18ec320863f0cbe) (w 0x15443cc40ab8c7a 0x17343488764893b 0x1b565ee88668cbf 0x110c22381cd06ba)) (q (w 0x197e055863b0cbe 0x73422385cd1c21 0x14fc31586968ecb 0x1d9255fc4471496) (w 0x218a32fc0ab0cbe 0x376431d8447216a 0x18ac2cd8667040a 0x154481c47659496))) (q (q (w 0x9dc1bd87051272 0x8146ec87650686 0x18ec315866705ca 0x10c432f859b1496) (w 0x197e05584490816 0x1b523b2c8b91031 0xd6431d86670bc6 0x18b42218447058a)) (q (w 0x286459887648bc7 0x1d043648c15022a 0x1eca36ac4310aa2 0x1b5483947658c7e) (w 0x423c18682ff0eca 0x178c31d8abf216a 0x111c32f862d0f12 0xbfe05584490816))))) (q (q (q (q (w 0x23542608c3b07cd 0x21541bd87051272 0x18fc81c82e504ee 0x10c458887890c76) (w 0xd0c53384490816 0x3d8434b8e27058a 0x9de05582ff0a1a 0xbfe2cd8e130ccd)) (q (w 0x18ec223898f10cd 0x1a3c17f81cd06b2 0x18ec85842ff8d22 0xbfe17f835d0482) (w 0x22ac0c581051a81 0x218a082c007060a 0x15b45308447131e 0x170470843e78c76))) (q (q (w 0x7fc48589f48bc7 0x3de48478267020a 0x1fc31f8f61131e 0x41622385e30c82) (w 0x3d845b7863f1d09 0xbfc1f385e3020a 0x3d8434b4105888e 0x29245538f0285ff)) (q (w 0xbfc22188630f7e 0x94431f8e850c76 0x19047b086930b9a 0x38021f3c105088e) (w 0x198c34985cd0bce 0x1fc7b08e27058a 0xf9c7b08a668cbf 0x41417f865f0f16)))) (q (q (q (w 0x32a4167882e820b 0x2ac082827685ff 0x10145bc40ab8c7a 0x2ac3c941058b66) (w 0x30c0cc89748157 0x197e02c908c87cf 0x128a331d0231051 0x366a062c4c5018a)) (q (w 0x1b56111828315ea 0x42723b2c3e90a15 0x153a3dfce4b19a2 0xc3c5a545138a26) (w 0x21562cb85f09033 0x429a431c4990179 0xcf21e8c39707a2 0x2ecc5cf486786a6))) (q (q (w 0x9ec6cd48b9845a 0xeea46ac21906a2 0x1c4667490b8056 0x98a55fc27511fa) (w 0x256a57ac265205e 0x50c4b24b31835e 0x2cd605482ac92cb 0x2d2e5d182431da9)) (q (w 0x8fc1248df11745 0x2e7e1118f5496f3 0x2f162e383e51379 0x156c34b862b12d5) (w 0x333e0f484369877 0x1d6e30c85bd0eb5 0x1612565c1c91595 0x109613385f1084a)))))) (q (q (q (q (q (w 0x1a52514ca2904d1 0x298267ec3591636 0x16546eb4e018446 0x1632299c95d0a66) (w 0xf2448541f983f2 0x78c42a82670b0a 0x6d43df458d8b2e 0x9ac2c388c88b2b)) (q (w 0x1b2a3dfc5ef0bd6 0x18bc77d46cb8a56 0x28642e0877c90ab 0x3b1a3becf77082e) (w 0x23260bd817d019e 0x122c27d80a708e5 0x1bfc2b28db89217 0x2be409d80829b73))) (q (q (w 0x1e2a57cc2651d12 0x297c4034437886e 0x10d43884e13901e 0x37bc1c544358872) (w 0x28845234439871a 0x190c31d8cef1d06 0x15bc2c24def80fe 0x155c1ed4e278c86)) (q (w 0x32321edc55912ba 0x19cc404880d0446 0x2fdc38c46738cee 0x12841c8845d0e66) (w 0x19e43c187292036 0xe8c2a987370cf6 0x11762e089bc8723 0xcea38cc4d11571)))) (q (q (q (w 0xd5455b85050dfa 0x332463346fd8a4a 0xb7c1714ab98b92 0x2fde454837a85bf) (w 0x332641282ef1025 0x3042741d065105d 0x1412608c401044e 0x181c302833b1442)) (q (w 0x17344ef4a218c76 0x2bd43c54e89838e 0x94e13a82529e07 0x1e221d8c3b10b09) (w 0x1e8a796c6c902fa 0x340a7b0c78505e6 0x16b465c4d038502 0x180c308856b1df6))) (q (q (w 0x32140554f778c86 0x164e2e185928157 0x1acc1be832511f1 0x8942dd4f798e0e) (w 0x31a4533502f87da 0x111e2238a4b131e 0x40e648b8327146d 0x3f027b9c3e91ee5)) (q (w 0x9d481c817b064a 0x1c6e38d85de864b 0x2c0a287811409 0x40e601b810e8f03) (w 0x41967b382091241 0x11d4051809d021d 0xe426e83150c7e 0x227218ac397072a))))) (q (q (q (q (w 0x6ac576507387d2 0x2d1c50c8438a11f 0x4b41af833d0352 0x385400d8740a14f) (w 0x35f2858c07104ea 0x6d42af4d7d85da 0x131458650b38a76 0x9940fe8758a16f)) (q (w 0x279419c50b98446 0x244a85dc1cd06b2 0x4212581c2ef1606 0x29cc2da508586be) (w 0xe2c15e8438a17b 0xbb40cc8caea17f 0x4341ec8ac4a183 0x454770410d8212))) (q (q (w 0x4ca1ecced10672 0x3f040bd413380aa 0x3b441ec81150686 0x138463643d984ea) (w 0xd7c5bf44db89b6 0x2b161138d9889c3 0x2dfe2fc85ff1731 0x7625ccc589051d)) (q (w 0x171c31b4d998922 0xc361868e1f0c5a 0x75c03888ad1f45 0x1d443bc85f48c6f) (w 0x34c7f58c7c8beb 0x3b467d78798915b 0xa7c49b8e0d04c5 0x3b866698fcc9c1b)))) (q (q (q (w 0x1edc3f681991d05 0x2f8c3e14c2b9856 0x14dc1ae8d5097c7 0x362e6c588469aa3) (w 0x3c227d7c5251f99 0x1fba7e0cfc3139e 0x19a441d50c380e2 0x431e11185b4a18b)) (q (w 0x21be437866b10ed 0x432640e866f1101 0x3792865c3c10b1d 0x31c25250cd83fe) (w 0x33ea868c4c1219f 0x37be00580091bde 0x1fc49a809f0319 0x25ac6508b68a1a7))) (q (q (w 0xc16003830496d3 0x3b6a071c64101c5 0x32e460489e502b6 0x101421650d586aa) (w 0x3c043ca50d7885e 0x157c656895ca1b3 0x32b622489570ec6 0x2116426866b1089)) (q (w 0x20ca86dc459160d 0x23f286ec83b0cd6 0xccc77548c7918e 0x36f60e58dbca1bf) (w 0xf6246bc4bf11ad 0x34cc47e50e180e2 0xe5c31590b49a67 0x438e25f854ea16b))))))) (q (q (q (q (q (q (w 0x343a872c4bf0aa5 0x17c2873c39708ca 0x8ec70a50e98b36 0x1e4077818ea1d7) (w 0x79c3c550ed8286 0x43c6754818ea1df 0x96a879c66b0f49 0x14942ae50f58c8e)) (q (w 0x1d1c0ca50f7835e 0x43ee15d81f8a1f3 0x19e63e486790fad 0x1e62607c35f181d) (w 0x29ea87ec1910ec6 0x9c5d9800d126a 0xd040c4818b00a6 0xd541ae81950286))) (q (q (w 0x50c17d50ff8322 0x303c87f91018676 0x15261eb90fd0a92 0x259487ecd4d0f21) (w 0x303c0c8835521fe 0x1a643138c9ca1ff 0x44042928aed1602 0x64412d8c0f21fe)) (q (w 0x39d22a4c3d70a92 0x15247eb41a38346 0x67443b4549a076 0x369e6d3866b1076) (w 0x326a44dc3991135 0x69c4d14c9b8a5a 0x1f6e20987da9ceb 0x431a6bec1991af9)))) (q (q (q (w 0x190464c4d9d9b3a 0x40ce59b90329933 0x37fa4acc44912b1 0x72c3be4dff872a) (w 0xf461ea83d08efb 0x2de2055c2130155 0x138c26d4b79848a 0x13de0cd84f689b7)) (q (w 0x16326e4c13f1b91 0x2c608458d8502 0x2d2e1ae8b4a9823 0x428a858c19d2161) (w 0x88c13250a38826 0x36632880d8a1ff 0x1c626eac1471ba9 0x1cc6e4471989a6))) (q (q (w 0x15562aa88bc9b93 0x2d2a2e2c2230b89 0x2c1432d48bd8396 0x3ee44044b058946) (w 0x196c00b8fce9697 0x5e0208f0d16e6 0x3c7a7dcca210c2d 0x3746ee4f1f80fa)) (q (w 0x221c33588949bbb 0x162432188309f9f 0x20e4140865d106a 0x1c1c3b7837b1b2a) (w 0x365625187310e52 0x149434987150ab5 0x99c6ca84b51c7e 0x3bdc24f854904b6))))) (q (q (q (q (w 0x43d40ab83430682 0x116481d833b06aa 0x127c12d8a2119de 0x18ec0c7802d017e) (w 0x25c47b4510184b6 0x365422c8cef0c32 0x41c482484c504ce 0x152407c802d2202)) (q (w 0x55c1a18ef7093e 0x43d412d83410c76 0x2fc81d833b06aa 0x36c482b4d95831e) (w 0x4124262865b12e2 0x37bc2828fc920e2 0x28c67786190d1e 0x15240c780bf1b2a))) (q (q (w 0x18ec0ab8343093e 0xcec1aa90f504b6 0x19cc401468fa076 0x33bc22c84a3018e) (w 0x131424f90f504b6 0x1864394800d2092 0x3da41bd89710dfe 0x15248389049098a)) (q (w 0x55c1a082210686 0x40ec19d835521ea 0x19cc4658a048ce7 0x18ec347807f00f2) (w 0x19ce1a0822104b6 0xacc24380890539 0xbcc526810105ae 0x1be435c84c5018e)))) (q (q (q (w 0xa76394876f0e62 0x121e12d864310f1 0x121c33b864310c1 0xe744f58fc90746) (w 0x4124262829d094a 0x19fc2a485f30c76 0x96c09f83212076 0x43d40a18ccb018e)) (q (w 0x121e339814320e2 0x2c741a0835d1171 0x43d42438fd70286 0x1e62243c49f2076) (w 0x1bfc39484a31f52 0x12fc3bf467386f6 0x1a3e2778839123e 0x18ec3478fdb0ce5))) (q (q (w 0x141c05f81af08b2 0x16c0c7818b19a6 0x43d412d8c071766 0xd0c243867f0a92) (w 0x40ec58e835506ba 0x34d2339c1430682 0x377400680d708e2 0x50c1a086730442)) (q (w 0x121e7eb848704b6 0x27f2339c67710f1 0x121c1eb48b9825e 0x232e2c48a3c890f) (w 0xa0c82349fd83ae 0x8fc21c8eab0c52 0xf5c1aa8cb9071a 0x38225d9d03b04b6)))))) (q (q (q (q (q (w 0xd5419d8ab71eee 0x34d625f8770980f 0x12943648b5f1dd9 0x1314569829d0ef2) (w 0x1404665904920e2 0x1ecc12d85f30e4e 0xe542754ad3893e 0x375c4b585d10ab6)) (q (w 0x2b4c78f8c19037a 0x3874172892b0416 0x90c68f8eab04fe 0x19fc2a490f51776) (w 0x32e41908bb3090e 0x18641aa833b022a 0x190c31386250c52 0x40ec24f8c070c0a))) (q (q (w 0xa746474ad384b6 0x41248388429098a 0x6f429285591996 0x1ecc33f825b0be6) (w 0x14943434c8f893e 0x323c0ad8083037a 0x387449581ff04ce 0x43d475581cd04fe)) (q (w 0x15c19084870a92 0x301c31286291972 0x34345d9815b04b6 0x40ec1aa833b15a6) (w 0x3c1c06985a6991f 0x1e6469a87f7101e 0xc6c172878b0372 0x323c0e389a90432)))) (q (q (q (w 0x18943218ad30a1a 0x45460386190c52 0x96c1aa8cb90676 0x40ec243854921ea) (w 0x96a4d4c3d71766 0x2ece3d18ad38c76 0x2c1c38381151481 0x29066b580d30e62)) (q (w 0x3f046c48f131b61 0x323e321841900e2 0x1e2c86f826b0ed1 0x1afc38f86ff191e) (w 0xf7408a81790d8a 0x14b462a86990686 0x190c53b840510b2 0x1da6328839b1f32))) (q (q (w 0x9ac2c3858913ed 0x21b4363837f0cb2 0x1bfc39b90e3105e 0x2d7c36186bf1186) (w 0x143434585250f1a 0x43d43b483951626 0x186420c89a90a92 0x454321903b0c4e)) (q (w 0x194424f8cef1442 0x1e241eb825b1766 0x43d43c64769890e 0x29a653487e093ef) (w 0xdec1e282b103f1 0x230c37f86590cb6 0x1b0c35f826d04ea 0x1c47e188c11b06))))) (q (q (q (q (w 0x9b40fc4c8f81a6 0x1ff4069868e9a3f 0x362649d90e28d1f 0x2ff63f28bfd0fd9) (w 0x21b46cac0d31ffd 0x1ca449c90e3100a 0x1a3a6f7c6ff0e0a 0x19445fe8def06f6)) (q (w 0x96c3218a270a1a 0x121c33f854921ea 0x11645d983d71352 0x40ec292849f1216) (w 0x201a347c76909f2 0x1ca425083a30c86 0x438c3bf873701a6 0x1a3c3638a69097e))) (q (q (w 0x121c2a490f504b6 0x11645d986511352 0x149424f890b0a1a 0x1a3e3b484f92076) (w 0xdec11b82bb0389 0x74403888c1191e 0x3f0c35f86ff12f2 0x5c63e41c581a6)) (q (w 0x1b2437c876f002f 0x128c58387310e52 0x1b641d181dc846f 0x1a9c0e18f0d094e) (w 0x24c58b896d0e52 0xd0c1bd8a810dfe 0x10403681150676 0xc847e18c7d16be)))) (q (q (q (w 0xe4c0ee409381a6 0x7cc1cd83f7038a 0x129c1bf801d0746 0x25144be86ff1e1a) (w 0x34c04986c30d7e 0x1e4452084c30972 0xf5c4d485490be6 0x1da423484591766)) (q (w 0x7687a878d04b6 0x40ec12d860515b1 0x741ca868f0ed2 0xe8c321886c803b) (w 0x1cc436480928387 0x388c41781c3094e 0x26a42a485f3003a 0x1da4234845907ae))) (q (q (w 0x27dc069868f04b6 0x8dc5d984bf096a 0x96c2f989f701a6 0x2ecc1eb83210a92) (w 0x121c3c4876908b2 0x1e4487a8bb31fb2 0x29b42ad401d9352 0x26a43c84093956a)) (q (w 0x24c19b8bb28387 0x71612d903b096a 0x1e4a0eec5730749 0x2d7a00ec01d038a) (w 0x186408a865b119e 0x290422c8cef0a0a 0xf5c24f854904b6 0x740e18bb30ca2)))))))) (q (q (q (q (q (q (q (w 0x43d47ec90f50f1a 0x5a00ec1c31766 0x2c1c39886c90df2 0x186467784591ad6) (w 0x152412d85f30cb6 0x19441eb8321093e 0x70c4fb82ef01a6 0x6480a40179766)) (q (w 0x2d7c5b984a50082 0x1be4394837b18fa 0x1de43b787070d92 0x152412d85f3002e) (w 0xbbc06983d70642 0xcdc5d981c313ee 0x7481d85251766 0x664b98912802f))) (q (q (w 0x3f5c24380170f11 0x1f5c33b87d0802f 0xd840d98438803b 0x71617987708387) (w 0x7ce44e8c9d0855 0x5c11bc6450f29 0x6dc2ae433784b6 0x50c0d889248727)) (q (w 0x12246428b12874b 0xfde3b18c1f0896 0x1e2a225c3631961 0x1ab420f41df83be) (w 0xe8c7e044878746 0x15ce52d90b88a93 0x33d233bc9e50399 0x3b9413245738ae6)))) (q (q (q (w 0x17bc81885ea84cb 0x4166ac85c3020a 0x385210dc21b15e9 0x20a2f5cd871392) (w 0x2c5a347c0090016 0xb6c16c82af855e 0x1ab653487f68d4f 0x223236cccc90ff5)) (q (w 0x1da6405883505de 0x245a3ebc10517a1 0x133c72348cf8ed6 0x26a678b87ec9217) (w 0x1ec442590771619 0x1c8a4e4c843108e 0x1c442349f78036 0x35c45064a278fe6))) (q (q (w 0x38b2520cd6d03ae 0x3cbc1a04a6d8c52 0x2832586c1450552 0x2a02339c1d70ce6) (w 0x3a8c7f04bb385de 0x24240c881a3033a 0x24240d1835f1ed2 0x19cc66541a39f06)) (q (w 0x24247e68337054e 0xbbc4b68a648ce7 0x351c2854a659226 0xd8417d4c8f8a0e) (w 0x3f4a658c801193b 0x129a664c6f7073a 0x1cfa6a3c2db12ee 0x211a39fc7590276))))) (q (q (q (q (w 0x34c3f74d71a0ea 0x19d44064def900e 0x120c408480d8ff6 0x12442728cb68907) (w 0x201c06387b8996f 0x1e62704cc210946 0x19bc3d64307860e 0x10ec4144e2d8f86)) (q (w 0xa048744ea3906a 0x1f2433787de9dcb 0x3c5e31d85d28f93 0x12846b58df31bdd) (w 0x37ce2508eed0946 0x10ec4218e171095 0x264c6104f2f8bbe 0x3c5c46f49939cbe))) (q (q (w 0x3ea60d38af291bf 0x8da0aac3bf02a9 0x4e472b4237897e 0x2b5e22d8ad6877f) (w 0xbcc3d481b90cad 0x1fdc3f082e50d5a 0x34e669c878a8caf 0x3f061d180d3051d)) (q (w 0x1e343cd8e310f25 0x384e71d8e129fa7 0x221a7ecc00713e9 0x20ce419880914ba) (w 0x20d44188ca51071 0x32966f887a094bb 0x1a527ffcdf11f99 0x1efa31ac6450c6a)))) (q (q (q (w 0xb1c085501585de 0x15484650318222 0x415e1498336a08f 0x1e3283ac3d50225) (w 0xda4570507781c6 0x2e0462650e981c6 0x403c4014c4d8b82 0x4406762878aa01f)) (q (w 0x1fac3fa8eed1645 0x243438c128fd7 0x12f625e81788feb 0x15d2591d0b90f15) (w 0x15d63f987f71dda 0x191c7d78c3f04b5 0x1fdc26287a89f5f 0x226e44d8acca207))) (q (q (w 0x41fa882c1990f09 0x5542a7507f8592 0x1cdc1be837b0aa2 0x1b0435f86bd0dfe) (w 0xa8c21c4155868a 0x3c5235ec33b067a 0x17ec25146c1819a 0x43da78ac72912da)) (q (w 0xa8c19b50f79656 0xe642c9510784b6 0xe6c52590ae8b27 0x3d9629e8f64a15f) (w 0x1fb2082c7090209 0x3f62884c8051f3e 0x1fc13489030062 0x321664d8c849fb3)))))) (q (q (q (q (q (w 0xf2e63083cb0735 0x1212630c9211069 0x2c3c2dd43c38786 0x442e12e878a890b) (w 0x44367b390650511 0x8e2887c07d0f15 0xfe462c5111921e 0x162463040498092)) (q (w 0x2f945e84c598b0e 0x11243b54bd18b82 0xc1c579840a98c3 0xd3c80f51138322) (w 0x33ce1a78cf2a03f 0x23ee2d988fb0b75 0x1e440cc85950f09 0x4bc7888af28333))) (q (q (w 0x445607187909e23 0x11a4735852b11c5 0x333288bc3971cde 0x1f47b5511981de) (w 0x44627b5c64704b6 0x32c0e951198286 0x1acc364825302f2 0x1d9c03283470692)) (q (w 0x225c2ef83d913f6 0x1e6c33487a51f96 0x1e2c3ca87a10f0e 0x16ec10783350b7a) (w 0x4542d2856d0b66 0x4e46a68b4f0862 0x192c3c483e9191e 0x44540718f6b21ea)))) (q (q (q (w 0x3b8c00491190c8e 0x3d6c65e855c83a7 0x21fc872886c868f 0x13dc3cc43d990a6) (w 0x225e3cb87890f0a 0x286c62882fd05c5 0x27ee0138a3a85fb 0x23f24a8c27512a1)) (q (w 0x231617c84c5118a 0x28ee08781c90179 0x2c4634b8b1106dd 0x74e450864d03a5) (w 0x3247ac64d11e9 0x2fe42854cbd9f0e 0x74c47a8cbd0666 0x191c12d8fcd07d2))) (q (q (w 0x3aa40e9800c997b 0x96c65e89a7197a 0x76a4d3c6471f9a 0x3fda0edc00d028a) (w 0x2244325852701b2 0x29d42d9869106e6 0x141c50387750c82 0x76c111821f01c6)) (q (w 0x3f341f489a711ea 0x31fc323825b03a6 0x174c0e986471f9a 0x1b842db40d98c8e) (w 0x27c3b241db87da 0x1dc64a45d38146 0x9f413146e1800e 0x27623bac1e70432))))) (q (q (q (q (w 0x346c66f48918746 0x382c3c548f58472 0xe7403188ac934f 0x23f449d8e5e940f) (w 0x32f66ce85d4992b 0x35362af8f430ab9 0x394c6e4822119a9 0x3676070862299ab)) (q (w 0x3f7c2f789f90451 0x110c79a83e30b86 0x63c0d48bb88453 0x15b24fcc0f1031a) (w 0xa0c4cd826519e6 0x302132c22321fe 0x3061c78add17b6 0x20143db8a3d10e9))) (q (q (w 0x1bb438984629337 0x396a04ac0950e27 0x32ba5edcc271d02 0x234a729c2f30526) (w 0x88c65e48d385e6 0x96c3b28fcc997b 0x3d0e25f8d7a9d03 0x30c62982f31679)) (q (w 0x314e21885be967b 0x2527accf590871 0x4e45c340958c42 0x392c561909c8c43) (w 0x26d67b989b4970f 0x12927adc5311d91 0x10727b5c3a3097e 0x14141ee850d03ea)))) (q (q (q (w 0x3fcc28041f58a16 0x2e8435f83dd0e6e 0x2e860fa811502f6 0x3d9c88682450d31) (w 0x11c75a4f878b82 0x19542c84fcba21a 0x37ea0fdc1fb078a 0x88c70189f321aa)) (q (w 0xffc47b459181c6 0x23de393869887ff 0x1092095c12b1341 0x10962cb81e30502) (w 0x3f7e01680270eb1 0x433a7f9c2f305b1 0x2cac0874ff7898a 0x433e41b8a66a13b))) (q (q (w 0x178a886c1b91a99 0x3ebc6de45e39c92 0x337c44951198432 0x6cc439511b84b6) (w 0x2fa400083dea23b 0x30dc3698717074e 0x131c28d823b0dd6 0x24e42a98551168a)) (q (w 0x1c0c382878313ce 0x1d92000c43b0dfe 0x3f3412d80d9166a 0xe9e1a190208477) (w 0x1cdc2528a170aa5 0xf7e36186bf12fa 0x424a369caed15c9 0xd542c847178372))))))) (q (q (q (q (q (q (w 0x17947a54a178362 0x30de292850697d3 0x2ad485584970c61 0x14ec2ae46318892) (w 0x42ae7ef878aa127 0x170460b8aef09d5 0x448632187a0a23f 0x1bae28785110dd5)) (q (w 0x1632491c5311245 0xc6c64f84250c92 0x37da212c56f117a 0x243c4d5458d9db2) (w 0xcda45ec18300f2 0xd547628d9b066a 0x4094657878c9db3 0x64432287950526))) (q (q (w 0xd541c482e5071a 0x3b644d5878901c6 0x18a46034caf80c6 0x43340ff8335039a) (w 0x99c45e8cae9db3 0x23546cd82211db2 0x24ac1aa838d0712 0x22f61aa838911aa)) (q (w 0x73467986291bf1 0x22f4141827f04f6 0x1cfc21648bd86aa 0x42340c181d913da) (w 0x285c701859109fa 0xd5466f815b14aa 0x39945144591956e 0x399456a4a178446)))) (q (q (q (w 0x88c19c8cdf00a2 0x12d45974ad586aa 0x21c45d68b5e965f 0x43c3c48b2f100a) (w 0x1fd429281bd1da2 0x1d640318183003e 0x2b540068fdf03d2 0xb042c8856d142e)) (q (w 0x4540ad83391a0a 0x37dc2de8cdf0446 0x38c3ca8efb156e 0x64413588bd06aa) (w 0x9fc0e68dfb070a 0x395419b43858506 0x9fc0e683850586 0x16462998ab6870b))) (q (q (w 0x60c09d8e3304cd 0x2adc0ad8591037a 0xe342128a190592 0x88c2c6892b0442) (w 0xe240718b3f1746 0x193c1aa88bd070a 0x22f40718385167e 0x99c10c8dbc84cf)) (q (w 0x96a133c0e3117a 0xe160718dbd043e 0x246c11f86251ce1 0x72212c35501c6) (w 0x332c7f09049167a 0x316a2c6c62520e2 0x454071858d0c76 0xd5431983390526))))) (q (q (q (q (w 0x16361c2842515d6 0xe2c1c68b7915c1 0x16460e5835501c6 0x2eec7a990951ce1) (w 0x18960e3835501c6 0x56c2c68edb1571 0xce42c886250a4a 0x99c1aa842515d6)) (q (w 0xf54690458d870a 0x3f438b895d1656 0x14ec2928d050d0e 0x6e435e89610872) (w 0xe140e5835501c6 0xc7469847f59aa2 0x38c3fa858d0426 0x257406e83d08b1b))) (q (q (w 0xce438b813b121e 0x37b435e84390b22 0x16340d890a712c2 0xe140e583551aa2) (w 0x139c5ab890e8b1b 0xce434a8c7b0c4e 0xc4c124815f0286 0xe346f686bd0872)) (q (w 0x6b485389610716 0x16341c281cb06aa 0x196c45a8b7289cf 0x1e243cc84bf0f1a) (w 0x1a5414986190f46 0xb9418982490672 0x1e541c5838d0872 0x38c2c681cb06aa)))) (q (q (q (w 0x3e7c3c647f589ce 0x34d43cc48bd8f12 0x285e1218bbb0a1a 0x1e5445e82930672) (w 0x644273858d06aa 0x2ae607182e50fea 0x2ae408a8a171811 0x1fd40c8858d0f2a)) (q (w 0x45445e4a1785ca 0x301c48d829315d6 0xe143ca8a170c32 0x1fd40c884e701c6) (w 0x22f618987a305ca 0x1cdc3d190e30f31 0x1e240718fa70d7e 0x2eec6f881150a1a))) (q (q (w 0x387411f824915d6 0x139c3fa8191117a 0x16341c283550f2a 0x41c41798cca89cf) (w 0x16e48248e9f1a6a 0x6f46f18543080e 0x56c30c86270c16 0x189434a8df10a1a)) (q (w 0x1e5470e90630492 0x6442c6826701c6 0x109419c8aeb0b22 0x10961aa838509ce) (w 0x71c0e5863b0635 0x38c1c284e7084a 0x6f42988fcc870b 0x139e2928eac884b)))))) (q (q (q (q (q (w 0x27cc21c87a1084a 0x18b41aa863b01c6 0x16bc6d48fcc884b 0x38c31d89f3055a) (w 0xe142128df71df6 0x38722c6c21306aa 0x16460e482bd212a 0x109477d82670b1a)) (q (w 0x26405c458d8426 0xc2c16840b98932 0x199c2ab81bc85a3 0x73471082050412) (w 0x3d640ad80b905a2 0x10942c6833b0672 0x199a185c38506aa 0x388410282090922))) (q (q (w 0xb440d881cd03b2 0xce458e80b91eb2 0x2e61aa90a70676 0x6c43338cd31b31) (w 0x388410282090b5e 0x7344f98b350872 0x37dc77d90a701c6 0x2e42c8821306aa)) (q (w 0x37aa05cc2131df6 0x2f942a141d98eca 0x24005822d03b2 0x125c54e8b35066a) (w 0x31941dc800c83b3 0x60c0c08c7b0c7a 0x3aac58e84010276 0x81c0d881d90676)))) (q (q (q (w 0x27cc21c8e2103fa 0x18b43458497039a 0x29cc18590a70172 0xe14133835501c6) (w 0x2c747e640b98c76 0xb461aa863b03b3 0x1e5c3c284f70f11 0x3cb439887ea8617)) (q (w 0x198461d8d5d122e 0x83c55b830b0f32 0x27cc08a84390322 0x38c3c583551886) (w 0xb443d9863d183a 0x1e5419d8eab0b5e 0x2adc3158bbb04ce 0xd5431d80e313e6))) (q (q (w 0x310c0e68e2104d6 0x1e32168c3850172 0x3f32185c785018e 0x2c11685af0a12) (w 0xb4454e8b35066a 0x2adc5dd8c4313e6 0xd54071863b0172 0x387205cc38504ce)) (q (w 0x38c4f98ba3198a 0x38c56f42d186aa 0x3bfc465879a8773 0x38c3cf87850f46) (w 0x99c3ca878b0f1a 0x40aa212c0e30172 0x1aec361820f128a 0xb6221cc1d702fa))))) (q (q (q (q (w 0x35747b0842d1992 0x10e403190d91c9a 0x1e5483b879b03ae 0x64421280b906aa) (w 0x6c43d982670f16 0x10e60d8878901c6 0x10e41c5877d15c1 0x99c1aa80e3084a)) (q (w 0x301c32744398172 0xe2c57082c9057a 0x126605c835501c6 0xa8e31482a3180d) (w 0x21b443885891335 0x193a284c8751a92 0x2a43b245578c0e 0x1a8c666822d001a))) (q (q (w 0x16360a18b1d1bc6 0x16463de80c71015 0xc2e071830b0f29 0x193a312c4390f31) (w 0x387414381cd0546 0x18ae1c280e305ca 0x10c455b850d0a99 0x82c75585f10c0e)) (q (w 0x73414383892042 0xd54071864f0546 0x1bdc49c838504ce 0x6440eb862b05b2) (w 0x2e471f84250f16 0x189418582670872 0x38c3c6879b0932 0x327c1618df68417)))) (q (q (q (w 0x36a4647430b9d56 0xe7471344258286 0xb5c37b872f094a 0x10e67a28eab0526) (w 0x150a24cc5af21a9 0x215420382c3180a 0xd5424c8bbb0d2a 0x1e1427b87968933)) (q (w 0x23fc44b454d8f32 0x2e41338795037a 0x18ae1518fcc8c4b 0xb0c11585af1df5) (w 0x18ac58e8de3084a 0x99c1aa82a30c4a 0x7fc21c4625870a 0xa1c2cb838905ca))) (q (q (w 0xd543ca8625039a 0x82c83b838504ce 0x96a0ffc0b91c7e 0x10e61438f450c86) (w 0x441c71282c303b1 0x1ecc21c81cd0546 0x38c1c2835503fe 0x18c461741d98416)) (q (w 0xd5488f8eb11c4a 0x82c0ec86430172 0xeae29283aa83ff 0x1be463e865705ad) (w 0x131443444398d92 0x1294253845f0f6a 0xf6c011803a88bf 0xe74713855912ba))))))))) (q (q (q (q (q (q (q (q (w 0x357421c873108be 0x156477d85e50756 0x19dc1618ed70a4a 0x1e540e4877d1c3a) (w 0x1ecc3c590770322 0x2af43d080e30362 0x2e40ec820b0c86 0xe140ff8eab0526)) (q (w 0x3aac7e8835504ce 0xd54071864303fe 0xee105838504ce 0xb4419a86fd1f99) (w 0xec10580b90c86 0x16bc60e41d984ce 0x2c047578e610c5e 0x190c7e683550a4a))) (q (q (w 0xd540ec8eab0672 0x82c05c838504ce 0x3a4c2a741d98076 0x16bc547869483ff) (w 0x50c58e84251796 0xb447e688ff037a 0xe1413383550616 0x190c0ec803b0172)) (q (w 0x1df41dc403b8416 0x2e40718ae104ce 0xee1aa803b0716 0x2e62e084990b65) (w 0xa2c151858104b6 0x41540fe81cd03d6 0x6b40dc8e1d01c6 0xd541c2892b0716)))) (q (q (q (w 0x21920dec03b04ce 0x2f520ecc6870762 0x7644c58a35196e 0xb0467e85e50b0a) (w 0x2e4755833513ca 0xa1c0e682a30c9e 0x387482a80e30426 0xe2c0de81ad0372)) (q (w 0x99c1aa83851256 0x115c21540b98076 0x171c2d788bb0776 0x193c18589f30b0a) (w 0x245c47d87f283b3 0x1bea0f5c20f0b5e 0x7ac68285bb1c5e 0x115c2168ed11aba))) (q (q (w 0x1e2c52a85c70102 0x155c6fb41fd822a 0x190c1de81fd1d56 0x35740f541d983b2) (w 0x28d421781eb9da2 0x3468280990b5e 0xe542e88a550102 0x262c08a878b03b2)) (q (w 0x16bc34f81ea83b3 0x326402b88bb1902 0x9ac3c581d90c7a 0xa2c1048cc5022a) (w 0x1404345866683b3 0x320423a84dd0b5e 0x18ec64c90b50fb6 0xd541458209198a))))) (q (q (q (q (w 0xec4958e1d04ce 0x2a5c55b41eb870a 0x193c1d8898f14ee 0x14020fec00901c6) (w 0x7f46038d0b0d16 0x82466283350b5e 0x2434381eb0516 0x6b40de81d9000e)) (q (w 0x415470e81910372 0x24ac1c580b901c6 0xec1338355070a 0x181c76d8ab683fb) (w 0x7f419c89f30b76 0x33140d6905501c6 0xe2c70e82670172 0xec1aa83851256))) (q (q (w 0x37dc303830a83fb 0x1a1c0f581fd1d56 0x38c0ec80070012 0x6e40c88e1d20aa) (w 0x24ac1c581bd035a 0xec1338355070a 0x181c54e40b98172 0x31ec1cd41bd814a)) (q (w 0x3aac2d984fd080e 0x2eec34a8497037a 0x6e482a80e30172 0xd541c2892b0716) (w 0x127205cc03b04ce 0x357468b84310e82 0x12640b1820f1242 0x143424b8b1b198a)))) (q (q (q (w 0x41545dd86951daa 0x64470e826b0f16 0x24ac1c581ad0372 0xec1338355070a) (w 0x17042d682d083b3 0x15b42be857f03b2 0x2e47bb856f14e6 0x3bfc56840b984ce)) (q (w 0xc2c3b28eac83b3 0x190c31e87a1166a 0x34c7b88d5d03b2 0x1e2c1aa80e30f1a) (w 0x26ac1498c09041e 0x7661358cc50f12 0x31ec07e849117a9 0x320411580070a86))) (q (q (w 0xb0477d8e250b96 0x19dc15182c30542 0x26ac0ec82871736 0x6e40d680b91812) (w 0x24ac70e838b0322 0x99c1c2803b20aa 0xee071879506aa 0xaac05280a90a09)) (q (w 0x242419b852513ca 0x3c340fb82568173 0x1b94361894503a2 0x3aec61341d18d8a) (w 0xfdc7b741d99ede 0x3d7a0f5c525195a 0x38c5578f211a82 0x18c2168d5c83ef)))))) (q (q (q (q (q (w 0x47608e85a683fb 0x10aa105c5250a09 0x3d244e6422b8892 0x38c0e581c720c6) (w 0x18047e342678426 0x2b9c0a68f208517 0x9be1378294829b 0x1a4a14ac6030f41)) (q (w 0x191463642a1981a 0xb464ca878a8547 0x3061c680c1204d 0x88c66b90b91b95) (w 0xcdc487825a8617 0x1e8212dc00b0012 0x8e43c54385991a 0x1eec33587c28757))) (q (q (w 0xf6e33588788777 0xfde42283a31cfe 0x1eba203cee50f15 0x44143c44439859e) (w 0x126631f803a88bf 0x1fda2abc6191c49 0x11b43d045599c82 0x160632387a088db)) (q (w 0x1e822cbc6290f41 0x243c3d045ad8c2e 0x15be2f9856e8b97 0x1e822e8c60b0f41) (w 0x183c3d045e58c2a 0x180e30887a08c03 0xab2304c6090f41 0x17cc23b42ad8be6)))) (q (q (q (w 0x182e31387a088ef 0x1e82233c4670f41 0x17cc23a446988d2 0x11e62f9847888eb) (w 0x1e82238c4710f41 0x18343d0460f8c26 0x18462f9864e8c1b 0x1e82302c6050f41)) (q (w 0xa9c3d046078c0e 0xaa615487a0854f 0x2a5a309cac10f41 0x17cc2b646158be6) (w 0x185e5c087a08adb 0x1e82312c5f314a5 0x17cc60e462796ee 0x18ae64187a08c53))) (q (q (w 0x31b2316cc0b0f41 0x17cc5f6462f8be6 0x18ee64987a08c63 0x3492321cd4b0f41) (w 0x17cc07d46458be6 0x191e2f98d9e81f7 0x37a2327ccfb0f41 0x17cc6d046578be6)) (q (w 0x19de6d887a08cc3 0x3b52345c5f31d69 0x17cc16646a38be6 0x1bee2f98f4e859b) (w 0x1e8215bc2b70f41 0x17cc73046fd9e56 0x1ed62f98fe48efb 0x1e823ddc5f31125))))) (q (q (q (q (w 0x17cc44447db977e 0x1fd62f990328fd7 0x244242ac5f31ba9 0x17cc64d48658be6) (w 0x15562f9855490f3 0x1e82444cc190f41 0x3c143d0489394fa 0x22ee2f98a48912f)) (q (w 0x341a45ecf270f41 0x2ba43d048ff8be6 0x24462f98ba2921f 0x1e8248dc5f313e5) (w 0x17cc617498b99de 0x266e2f98a9c932b 0x30424f9ca210f41 0x17cc18a4a178be6))) (q (q (w 0x28862f98ee0862b 0x304a049c0930f41 0x17cc26d4a358be6 0x29262f98be289b7) (w 0x36f2529cfb90f41 0x17cc6474a7d8be6 0x2a5e62687a0951f 0x1e82225c44b0f41)) (q (w 0x1af43d04a6d94da 0x20362f9880c8d7b 0x1e8211bc2370f41 0x3d943d04a9d961a) (w 0x2af680f87a09573 0x3f2a560ccf30f41 0x44443d04ad18be6 0x2b7e2f98b3495ab)))) (q (q (q (w 0x3a0254cca990f41 0x445c3d04ae78be6 0x2c362f98c8495d3 0x446a58dc5f32231) (w 0x17cc11d4b2f8be6 0x10962f984248477 0x1e822f9ccb30f41 0x3f6c3c842a18542)) (q (w 0x41b417788de8f43 0x8d611a88f8966b 0x27e259ec129060d 0x6a409549f980f2) (w 0x2cfe58c84768257 0x50c5abcead1945 0x15b456a4b779bbe 0x23540e68dc91de2))) (q (q (w 0x2de611189b719ae 0x17c442784550a8d 0x6c40068d0119ea 0x336c6e4899d0c92) (w 0x356465e82830daa 0x26dc6048cd716f2 0x38c5bb82231e72 0x30614180c0933b)) (q (w 0x365a5c0c07f089d 0x3e44651464f8c9e 0x2ddc5d3499d933a 0x93447a4ba38276) (w 0x5842b690c70d22 0x337c756884f0c92 0x2ddc693825b15aa 0x2ddc0068ba3133a))))))) (q (q (q (q (q (q (w 0x26ec5bb8cd4974f 0x240a5bbcba3174e 0x8960038073044a 0x21a22abc3430aad) (w 0x5fa5d1c85f097e 0x432c2ee4ba79312 0x10fc76945dd8bbe 0x2eee21d8b3a975b)) (q (w 0x2efe25986471945 0xe641ca84d30c5d 0xf9429686288c5f 0x1224314452d8732) (w 0x1e43c546298a02 0xe6c2088bae97c7 0x12546a0824a8823 0x6242088399099a))) (q (q (w 0x4bc293908f0abe 0xb1418b424b8356 0x10460978e56862f 0x12560db8e590725) (w 0x334429c84451cb5 0x104224ac1b7092a 0xd1c71c44118356 0x171c5954347836e)) (q (w 0xe4c3198ae10d32 0x14e629d81b706d2 0xd7c859840f0d31 0x2ebe1f28ec88c67) (w 0x41225f2c3530d79 0x34d25f6cf69202a 0x1e8c3cc830712ce 0x1a5430c8ca30f2a)))) (q (q (q (w 0x17345fa8285048a 0x263c29285310a1a 0x9148908e8892cf 0x17344b3869917eb) (w 0x35fc78b49679f8e 0x18f44b3856d1f22 0x370c4328f90980b 0x3014345835d0ada)) (q (w 0x3e444b3486592ce 0x301c2be85b4980f 0x91412088650bda 0x17344b38c050d16) (w 0x24022becead0483 0x71c0e58a1b210a 0x68c3cc45ed8482 0x9042f690211916))) (q (q (w 0x6444e683070816 0x17b629b839a8347 0x747b4819f20e1 0x14ec2f68c291c96) (w 0x1a5430589cd0346 0x64412085cd0d32 0x11342f7401d8afa 0xc1c2e68617033f)) (q (w 0x741b68367048a 0x17347ff401d8afa 0x12720d1c36d0482 0x9047eb449d8862) (w 0x16419f89048bdb 0x292c73d89390aa2 0xdfc3df87050862 0x17443d1879105de))))) (q (q (q (q (w 0x3dd41358a1b14c2 0x71c0e585ed2042 0x2ae40d1801d0482 0x186434c853b0a1a) (w 0x17341b6857d0d2a 0x38442f741a384ce 0x418c18d81b918f6 0x17340e381cb0d32)) (q (w 0xd9c4e682850426 0x99e0d1824105a6 0x2bd218dc2d30f41 0x196210cc1c70432) (w 0x161c1b6c2ef16f6 0x237c48486d71bb2 0xc84133801d0482 0x150c3b989088bdb))) (q (q (w 0x91434c8695092e 0x9042e683210bda 0x2e241b645ed8346 0x3acc34c8825048a) (w 0x2fb21b6c01d0b9a 0x1a5424b8543081a 0x9042e6890906ba 0xdb413381a3003a)) (q (w 0x2fd4712440d8bda 0x10343b985430c16 0x15f40d1824106da 0x1dcc7b4436d8bda) (w 0x1a6434a84970a86 0x17341b6881306ba 0x17b413381a30482 0x32941ae8f1686db)))) (q (q (q (w 0xdb62be85cd06da 0xdb430c8bf516dd 0x2dbc1ae8f170afa 0x24221b6c36d0c32) (w 0x3f1c12085331ba2 0x1036190857d06da 0x237c36b8b350f7d 0x99c00e824105a6)) (q (w 0x91434a86190642 0x185c22685cd081a 0x10362be836d0b9a 0x103434c8245033d) (w 0x15f41b685cd0c2e 0x388c25a8970833f 0x209436c88130c32 0x173430b8eb30d26))) (q (q (w 0x2a543df440d9f8e 0x209436c8813008e 0x31643a440478b9a 0x40543c845339b8a) (w 0x11c1ae86950c32 0x3f1c0cf8617089a 0x74133836d0afa 0x24822f6c5cd05a6)) (q (w 0x41244518dc5198e 0x3c1c18d837b0dfe 0x11c2f6883910fe 0x11345528dc30f16) (w 0x173430b824112ba 0xdb40cf840d1f8e 0xb4c00e82670afa 0x3da40eb8532808f)))))) (q (q (q (q (q (w 0x90441c86d71062 0x2a946e1878b0c32 0x1a5424b844d12ba 0x11c1a18ca50d32) (w 0x67e133857d0b9a 0x3c1c1bf8db914c1 0x9ac50d858710fe 0x72c6e889210f7e)) (q (w 0x67c7eb85cd038e 0x1e2c30c801d0482 0x11344ae8aa51b86 0x329434c8695092e) (w 0x15f42e680470686 0x99c16987a105a6 0x11c1a1857d194a 0x1dcc7eb419f8b9a))) (q (q (w 0x1a5424b819f0a86 0x68c02383430d32 0x4082023c5cd0482 0x267401d419f8506) (w 0x37644a18e248347 0x99e658840a8483 0x2f1a18dc92b0219 0x7417d83690322)) (q (w 0x102c40080e30f1a 0xdb62988eac803b 0x139c206cca90f31 0xd544d6436d86da) (w 0x14ce18381910716 0xc240e687b51f21 0xc1c299830f0626 0x2a12184c4e706da)))) (q (q (q (w 0x17ac48f43138d22 0x82c87c44e78a1a 0x20c446587ae8a67 0x150e41a88390ffa) (w 0x10ec80d847d1841 0xf2c756457d8e52 0x1bc487145cd9f22 0x17b609f80fa8bd7)) (q (w 0x9a201ac0350211 0x34345c07903d2 0x341412f90f08de3 0x3453187498276) (w 0x335c0e647738bda 0x1efe006813b0f6b 0x192c0f181e90ee5 0x15cc18990c68ee7))) (q (q (w 0x411c1cc862490cb 0x107442048cb87e2 0x1e0c49c854f123f 0x20d2490c6ff0e0a) (w 0x24841be882909ce 0x704768810f096a 0x13bc542820b0a1a 0x28841ee85ab1196)) (q (w 0x814140820710ca 0x2a40c481911862 0x8e41a18b930136 0x17b433f813b1a0a) (w 0x18c111908504d6 0x1d64345800d00fe 0x18f42f689b90446 0x1e2c7c887730c96))))) (q (q (q (q (w 0x1a2c3df409b8076 0x3e4411190b90bda 0x2682140c64b00fe 0x26ec09f8d41035a) (w 0x1d643a486f089cf 0x139c4cb8f910446 0x43fc7c845ed81c6 0x3c946f245ed8bda)) (q (w 0x27041c6818319be 0x3bc484846f18506 0x3e42378c6f11986 0x1d261a781cd1de2) (w 0xcf448881830715 0x2de42b7477381c6 0x2a45028eac8adf 0xe340c1833b0cae))) (q (q (w 0x32f43b9825d0712 0x1e437887490ade 0xa0407184e70bda 0x88c7c842818136) (w 0xcf22b7c26309cf 0x15bc12e8079136e 0x6240b088fe8adf 0x28d41b98adf0142)) (q (w 0x192c4db8cd70682 0x15bc03c82810136 0x26dc3da44e789ce 0x1e427381e304be) (w 0x3ab40a188f480f3 0x139e1ab825f9f22 0x139c0e690b91f21 0x139c0968b2e89cf)))) (q (q (q (w 0x26c140807904be 0x3e0204dc78b00f3 0x10c42ed425f9b12 0x139e2938e2a8503) (w 0x3fa2b7c3530719 0x19722f6d0fd0e2e 0x1d2625186f19306 0xe6a3b9c45f0f21)) (q (w 0x149c6a647b588d2 0x21967c884688f7f 0xcda465c3811129 0x9c0178a570c1e) (w 0x3e4406c80a301fa 0x3f4013802f14ae 0x40ea47fc0d90146 0x244619b860d15b2))) (q (q (w 0x15740c881b50979 0x1d9c3cb86c9017e 0x2e347c544bd8bbe 0x12f63cf84bd0b7a) (w 0x9ac3b58f930f15 0x10c4886802d097a 0x123407e878913f6 0x338c6df8473072e)) (q (w 0x36407b88ff0146 0x12f422b89fa897b 0xe641cb80d901fa 0x12f605188ff08e6) (w 0x3e2a490cfe70f31 0x11cc246894394ce 0x28c47f8dbf097a 0x1c1fa842e897b)))))))) (q (q (q (q (q (q (q (w 0x3f425e8027005e 0x23fc239839901b2 0x27b225ec4af0146 0x6cc0b348ff9286) (w 0x259e52589fa9287 0x2b2c34982ad1f1d 0xb47c9822f0e2a 0x60407c8d411cde)) (q (w 0x157462e81b10356 0x122c244848d0892 0x11e425e807f12d6 0x2532117c0a3095e) (w 0x27d456582231622 0xb40178f9304d2 0x6c40d580f91a82 0x119c234855d18ba))) (q (q (w 0x1124051807f045e 0x122c25e8489091a 0x255c4a6422f92d6 0x9a64b584690912) (w 0x23a447590b70dad 0x6bc890906711be 0x318c22482690322 0x1e2c25e84890916)) (q (w 0x119c3ca8469045e 0x31040e6426992d6 0x150a38ac093187e 0x29041a1820f0d9e) (w 0x1e2c307833b0682 0xc642d0820d0e2a 0x448401680211f8e 0x6440d7818101f2)))) (q (q (q (w 0x318424684450146 0x122c631828d0f16 0x112411784bd0912 0x25ac233879508d2) (w 0x255c7c5402184d2 0x25ac24484690042 0x1224245855c8043 0x12bc23c420d92d6)) (q (w 0x6140c08f911cde 0x8425e80a3041a 0x6062568c888043 0x15842af8ac319c5) (w 0x28c07c81af125a 0x15840c2842c841b 0x27ec10684a9095a 0x8606c84bd0042))) (q (q (w 0x2c920c2c4f91b7d 0x38fc4fd84a30862 0x116405f879501f2 0x83606c80210146) (w 0x11ca117c9030f15 0x1d22134c39907c2 0x21c443a88af05e6 0x83471f88050f6e)) (q (w 0x8422c80bf1f8e 0x359a146c0d90f2a 0xa345338fc7041a 0x11e42399121091a) (w 0x28c0c2802107d2 0x11d44b38910841b 0x9a410683f510ca 0x28c07c8d41030a))))) (q (q (q (q (w 0x28c4e1420d81b2 0x3f5c25e80f1051b 0xfb450a4319841a 0x83625e820d0632) (w 0x12f410683ed1545 0x41241a18bb28633 0x3da41498fc7067a 0x6b419b8ccb1212)) (q (w 0x11e406c80bf0316 0xfd402d805900ea 0x12f410680e104d2 0x37414683190146) (w 0x34a4106c4bd041a 0x9a625e80a312d2 0xcdc40f89e50555 0x61c06c80a314ae))) (q (q (w 0x9a425e814309f6 0x28c134814113de 0x44841de4187897a 0x11e4239839704d3) (w 0x61c05184ad005e 0x61c03a842e830f 0x10ba146c4bd041a 0x12f41468bf900f6)) (q (w 0x23fa0c3c187041a 0x8423983f5091a 0x28c25e80f1030a 0x8427f818a8043) (w 0xbc4fd842f21ae 0x64425e8bf900f6 0x6046a04021830e 0x840c3819101b2)))) (q (q (q (w 0x6446444181897a 0x11e4239839704d2 0x38401080070146 0x6060c384bd0302) (w 0x1d40c381911a55 0x860108181097a 0x6061a981c30679 0xa0c88e892b212d)) (q (w 0x25320c3c1b31116 0x12ac07e41c386d2 0x70a106c0e3000e 0x9843c5426986a6) (w 0x6cc103838e84c3 0x38c00380f5020e 0xc6623b8ca2851b 0x41c1468bd71651))) (q (q (w 0x41e071800701ea 0x41c089805d1255 0x38c00380f50366 0x18844d6405d841a) (w 0x38c0598ca3055a 0x3d402e80fd16ae 0x2d5a02ec0e3000e 0x1c07e805d026e)) (q (w 0x2ce44f805d81c6 0x3d67c887091d59 0x307a082cc390209 0x41e1cc839519a2) (w 0x302089c0c71fe5 0x306141838d06aa 0x40a106c6c716e5 0xa361fe81010786)))))) (q (q (q (q (q (w 0xea1ccc3611c89 0x9ac1d343c38c92 0xe9e177837f1f02 0xf86292860f0a09) (w 0x3e4475683e91c05 0x149460b8e2287db 0x311442443f5872e 0x26b4222c1e70d42)) (q (w 0x119e75685710ada 0x11ce4c985f712a5 0x11ca23bcb1908e9 0x1082239c43b0b12) (w 0x1e0c3c980631cfa 0x19043d18e170eba 0x431c2de87590c9a 0x15c42b68e0307ba))) (q (q (w 0x26b4111826304d6 0xec417446788ce 0x1654228447990ee 0x2bb44ad86330abe) (w 0x6d405d44a98a76 0x1e3205dc16b02da 0x5ea0b5c789115a 0xce2033c0670246)) (q (w 0x7e2091c1cd0a52 0x5b632e865b0c3e 0x16fa0fcc5270ac5 0x12b65a683e91a2a) (w 0x12be7c882231469 0x1dc42a785f91f6d 0x12f617980c30336 0x3ab403189b11359)))) (q (q (q (w 0x141c674814889f3 0x1c9c27f8a348293 0xe5c1d786250966 0x213c7c883e91dba) (w 0x1d6480b43af9d5a 0xebc59984b30062 0x18fc32683e500c6 0xfa44d6884f001a)) (q (w 0xebe27c8f911d5a 0x1c9c80b90b92175 0x13e403183af0c62 0x371431f8ead07d2) (w 0x3e444d686490ada 0x12bc80b43af9dba 0x42e40f744af8012 0x35740f7c78b0eb2))) (q (q (w 0xfa427c8063095e 0x19241d784fd0c9a 0xebe7c88ead135a 0x15b2257d0c31df1) (w 0x1d640068e0303d2 0x13e45078d5c89f7 0x3ab453c84fb0f16 0x3e4403189ad075e)) (q (w 0x26b41d78a79001a 0x8e480b43af9d5a 0x31e41f4800d028a 0xebc7c88ead1726) (w 0x12f211cc3af1426 0x2d842868eef0996 0x1414105880d0fc6 0x27c07680eb01b6))))) (q (q (q (q (w 0x3c5c6dd800d08de 0x8e476e86751d5a 0x2794156409f875e 0x3c47ef901681db) (w 0xebc04f802f14ae 0x1e3c0318ead1f22 0x1a4419e409f8cea 0x89c0a38c010b6e)) (q (w 0x3ab404f83ef135a 0x1a6204fcedd1f22 0x71c10d423989fa 0x3c3402082ae8437) (w 0x1be45af8c7d05b6 0x13d45dd42af8d92 0x143c5b143af9326 0x2460144bd8a22))) (q (q (w 0x3a607481290016 0x1dfa094cbd117c1 0x2ddc3c544f5817e 0x13ee393862489f3) (w 0x1baa287c4c10aa5 0x4a43eb45119e82 0x18c08a830a8253 0x5e2294cc7d16be)) (q (w 0x21c22a1c2d7130a 0x158e286852521c6 0x43ea2d0c4d50815 0x87c48d45f784da) (w 0x9ac51b463386b6 0x1c56444878a8dd7 0x196a20dced10835 0x281c57e47d7916a)))) (q (q (q (w 0x12dc0fd47e39cde 0x20360eb8112896f 0x213e7c088a718f9 0x6d46a78f1b1a99) (w 0x2226294878a90cb 0x14de72d85370abd 0x144c15983c10979 0x1cdc32d865d0a9e)) (q (w 0x150c36186bf1186 0x2aba1e0c179165a 0xa4c16b44bd81e2 0x176005805c8a27) (w 0x36fa180c9b70601 0x2ddc4fc43198632 0x227e0718ae09117 0x2462322c0e30c89))) (q (q (w 0x72c31948b581c6 0x17166e385c48c67 0xc2a31ac63f0c69 0x2ddc03c473f8e7e) (w 0x23fe0718a1080f3 0x666205819921f9 0xecc00380571205 0x34a406c807707d6)) (q (w 0x34a2488c07707d6 0x1a7c67085831522 0xfac00380771222 0x34c7f58b5e80ef) (w 0x1ab45fe87f68b07 0x24461f58d288d3f 0x248c02988671ff5 0x12c03a82fb0816))))))) (q (q (q (q (w 0x33c2433c1911222 0x59c1c98347091e 0x1efc29387730a06 0x244403a804b07d6) (w 0x1c5a025c8670322 0x59e88689550a46 0x12c87e834781fe 0x12e488807510ce)) (q (w 0x149c4aa85230bd9 0x140c470855e8bdb 0x64402588670bda 0x12e488807507d6) (w 0x40ea281c3eb0a0d 0x140c292895515fa 0x11640b587948bdb 0x1d402585ed073a))) (q (q (w 0x142c06c891100c6 0x2b0c4aa8ac907d6 0x3e420b5c3eb0a06 0x184c324856d1ee6) (w 0x23443f6450387d6 0x33dc3d98e3d0efe 0x34246aa83cf1f8e 0x1e540b5804b00c6)) (q (w 0x1d406c800701fa 0x140c0058a8f1222 0x263c285848b08b2 0x3f61f585070a62) (w 0x18c0698eff13b9 0x44843c4878d0ed6 0xec0df80fd02c6 0x1d403b878b0a62)))) (w 0x1e540b5804b1222 0x140c0058a8f01b2 0xfac28585070916 0x7787ae)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,436943164614871021813846915700792884461597),(2,27202970889757340920266758),(11,15704932439),(12,11843354666614263267366),(13,130868618266211813188427790),(14,1139543211909562401),(16,14161666199),(26,55616823422429918951276679),(29,139102583791803),(31,9150666050926625734753),(35,139104395567159),(36,32039854998553744164143110),(37,986402128183517217),(39,13624508557),(46,869281600038428811),(48,130303671771274),(51,10551947481160811274251),(59,9335106464020253851787),(60,69822365953252905672663086),(67,708186330525489717430808944659),(72,56831271426894235342291427456484769871),(73,76473192180282668304949362),(74,37783396502006834026668083),(75,534854176828936409132123234440),(77,69823362131476081516896302),(79,14429347855),(85,9335174030111171772494),(89,64986883959153833083592850),(91,65289853400927223210492040),(92,1139539363686203574),(93,4969747492410194540301355496652940),(96,8892384591956231446688),(98,12618117929806504124441),(108,1695927),(111,1117019163707097185),(113,1581239),(115,9335169515515353694236),(116,7600882812768327278739),(118,9335043393282626437235),(122,132506319429747),(123,963870386419859607),(125,6899902034917157068915),(127,86871888822305),(130,1085496717980836020),(131,1085491219013042333),(134,66800678634040638034854036),(137,11437526309087280939033),(142,225322014140726817328243908630),(145,463044889616795194943287378070),(146,119860593377358),(147,1292558934397468686),(148,9335137998015014060238),(149,869290946021531787),(153,119860794843279),(164,66499000662538279307149450),(166,557138911256871090398849777802),(167,981886983952621703),(170,710606902395427608525661249562),(171,1116998272919207993),(172,76473561115163589048770715),(175,121508115734677),(179,1013430326574719129),(181,1013430326574399627),(182,62476170258213150600719049684406378540),(187,240188175866838093827227697166),(192,869297542957056153),(194,995413179554685074),(195,1085473624813707417),(201,864778000343957537),(202,1008911880251736097),(203,86867928424477),(204,1085473073916026911),(207,9335137998012799221935),(208,34759827421229969580310534),(209,1139516821147607199),(222,134702389682331),(225,981890834323947677),(226,299616551934913580619228512281),(232,86743637538542289527496718),(233,13893034119),(236,1139543211977138336),(237,1062978718636040331),(238,98531328466168114862940166),(239,100616656707630),(245,1139543211977171104),(246,9298194954326089850951),(247,71032878246906565814698030),(249,1067469673812541582),(250,542281211494560396289652293646),(251,557137702810698355130053640344),(252,8302021240248908120221),(253,4132543599405718667321),(254,936857584747798543),(255,12987489698378708353056),(257,9298086856938037305359),(261,1139534415481421978),(262,51512615428902368443526764086327394335),(265,139104932995265),(266,32340684347767820887670790),(268,8486344547104082747565),(269,8671005642625155195053),(274,8671005642625087955083),(276,8892389103253648261258),(277,1085491219147604110),(279,8486322022506594091054),(282,91277921235013572783104045),(283,66528104685657),(284,9335115471219240435867),(285,932344090925940851),(288,9335151512113035149505),(293,68010158004608361229951128),(297,11142342363015744405542),(301,15705006227),(303,299610809352780439751368302624),(304,792727004046802990),(306,76170997641370311213834382),(307,123157450309665),(308,119859720986781),(311,2292058378761886241077369967296518),(315,76473745654660274002067614),(320,1657439569421631592),(325,136895842115635),(326,381131705011954687059855483829009095147526),(327,31435871654542306642878486),(330,16443531378),(334,6957173539756478022558477596229657),(336,9335115480016474161266),(337,76473708734155477158101192),(339,102816619585650),(340,102816350888050),(342,819754100241612915),(343,71946777681972486200700469567958466566),(347,1058472919582457970),(348,7626493056676983223126425174900808),(358,616564265563687257995042103411),(359,123155503390753),(360,869293696008683566),(366,131953878524016),(367,56826413428427738337034390),(368,71032435610619941236367519),(381,123155906789409),(382,3793263735438554786575352534868118),(383,1008911880117485601),(384,7084391982655930638369),(385,557138306461838825513752363142),(386,1035945575932190859),(387,123158188490785),(388,1139532212229529633),(389,1058448728514576526),(390,76473745627647470988599449),(393,76473302833720013427794067),(394,9187428918740993122419),(395,9150449855604658192552),(396,995415378645115026),(397,547231159702156347152316678292),(398,1116994424628682904),(402,279794096099992167325771186190),(411,1917106),(419,68010157959578412203081761),(421,96718677764131256539545629),(422,37478951172067865624117276),(432,106115020071065),(438,1139532211961094177),(440,76171181924159614625366172),(448,9298167937122211668057),(450,842266599142613106),(456,18943588268311194510422012578471608343),(457,1013430876934512797),(460,7121231436955415453849),(463,3579060206902842753046),(466,8302025745496796520607),(467,792358098593123057195991621664),(469,1058448728715903022),(471,2292167330180540375683442506514464),(472,8560329705973458714759),(473,1040449725315760270),(475,8671010166567827783815),(476,74962256122560483270328472),(477,138554169819160),(479,1013430325232271517),(480,164715609056293214607258474154170909933590),(481,139103724642491),(485,1058466323519627468),(488,517519691585273118271856623762),(491,1917114),(492,871584749544235018415329902624),(493,128658296512614),(495,710640149700285549333606301718),(496,9335065931621728469106),(499,2398324453952576544793),(502,1017927327789998195),(506,9335137998014946959561),(507,9298212981920081043527),(509,13245271208861257801798),(511,37480722275687667310362664),(512,1058448728715944075),(513,37480722275694266527842348),(515,1121528812326428718),(517,123158188507169),(518,123155772538913),(520,123709756268701),(523,102816753819818),(525,100954161383896488203599942),(527,12322888959833724805134),(530,66196584740194986375766131),(538,1837530776011939919),(539,932338592495231022),(540,1008911879848075288),(546,71032730817071915745009831),(547,9335137998014544224463),(549,1139531664957284466),(550,132506252378321),(553,131956429430990),(554,123159598211278),(557,75264524637605818181296335),(558,9335137998013403193519),(559,86871619674145),(560,8670956116774760267930),(563,71031992785172779143929959),(564,120410819158130),(566,120410953375858),(568,120410684416114),(569,2454456322406842629050850762940448),(570,963886882650996851),(571,72543851175597252340236403),(572,8265105218154795892800),(577,138550948839478),(578,129207046324394),(579,31435871731116696058249230),(585,9150688561780017922200),(586,1013428127551463581),(588,139104932602043),(590,1585390228163231776),(596,9335065914028267380889),(598,76171182131347190535807111),(599,569514684466311547505743290383),(600,896316391606640786),(603,33853797202363193859080249),(606,8302003213202726535303),(615,119311441690777),(620,136904298930380),(621,9335110970919087186035),(622,136903761952921),(623,9298244509318241820880),(624,1139513522008613021),(626,14832836817),(627,1013430326775996573),(628,1117015867454570648),(630,869291496448450713),(634,542278793643164370757634154528),(635,436899197472727065),(636,118210050646062),(637,626472621396740794924316057715),(641,986406529786921099),(644,5030631862445970836595770831593519),(647,12986944724889504055321),(648,240188478504301524285701414922),(649,1396214294534086678),(650,76473450479738993235148974),(651,1135030266030686301),(654,9298086840441269624910),(655,37480131907821365445066780),(660,708172733763010338040922243103),(661,121510733349021),(662,9335110967620351402099),(665,76472638710391065552306209),(667,1139534415212970144),(668,76473708689101886483497117),(671,139103053611165),(672,1135030266232520905),(673,16926990841650492131721238),(676,255041945144283810672975011862),(678,1008926173499678751),(682,9335065930524633210995),(683,1139543212647424061),(684,9150296712870456139806),(689,7140034650688970015761707878244384),(692,4464548965583463874585),(694,15436898419),(695,869297544232173725),(697,71032730812578761746538665),(698,7261716728910819167369514036420638),(702,68623768606604394096035635098511138895),(704,1499250),(705,26297162157928485549760538),(710,542280306054979657979772788886),(711,36271648864101102483046444),(712,8855256894083166822423),(713,9187564045424532250829),(714,132506251927705),(715,139104664068210),(719,1121524413810245804),(720,8006855307473550778401),(721,9150670557827942711496),(723,16926990787607296603275286),(726,1099002567986659442),(735,1058466322915647623),(738,8670987630975357657242),(741,842271545871089778),(742,119310904819827),(743,58337496888945382551404692),(744,134705409581170),(745,1058466322848080019),(746,9298240006267967209642),(750,7464223873909382567510261274902572),(753,9335137998013872963760),(754,124808731189362),(757,11474419802734741610528),(761,1139540460714762354),(762,130568453148416927244681254),(763,2373319253934111589753369781477423),(765,93696068076206599713513494),(768,15235440754),(769,15235178610),(770,16443400306),(771,16443138162),(772,134705409843314),(773,139104664330354),(774,134704335839346),(775,14161436786),(776,1117019165787865203),(777,986406529451376754),(778,1103499570611110003),(779,1139540463198052466),(781,128657894359136),(784,986394433817034909),(785,869282149592932502),(786,9335169523761758765171),(787,1139540462795399282),(788,8117553800061971415155),(789,986399381619105906),(790,76472675608380615521681522),(791,76473229073769166389485683),(792,9335169523761758806131),(793,8670811987840976789619),(794,9335115469020821160116),(795,255045269985458178479815516191),(796,1135043461982617789),(797,9335070435223637811314),(801,9335038901779036323954),(802,7121285479051029528691),(803,121510196109427),(807,6936818041062712983666),(809,1020120928945452853645913292880),(811,56826413437437135541125235),(815,995415378242396315),(816,9335169523209788039283),(817,9150512907648506642489),(818,15704998003),(824,1139544861915750605),(825,1053968771272007719),(827,864753805920100416),(828,128655343976476),(830,15053101673180065120314),(832,37783396393906147640672288),(835,981871590655615111),(836,888878731603387024313852297264),(837,1040427732599824519),(839,113260302065807),(846,8043645193034236928064),(847,41210611604507597074156980532410581022),(848,1058470171944280203),(849,9335169523759611019379),(850,34456525915544702910005266),(851,6287829244992428595538186706436102),(852,224851335921670),(853,1842034374364004401),(854,9150449851754554531870),(855,34155991687204313848217632),(856,3514655),(857,3547439),(858,3449113),(859,3514649),(860,3547417),(861,14206428078128464511811598),(862,7121289991996908454002),(863,3383583),(864,11437373171306787553299),(867,9150593972441799458873),(868,3547423),(869,8670956116774760177821),(870,218256548134952),(871,19647258394225192691089440),(872,195166803951656),(873,614090803336751236849337630872),(874,8892389095555858817184),(875,119859653853248),(876,9150449853955188408377),(877,1013428677173059743),(878,164380478373928),(880,8486434621845811880075),(882,3481903),(884,106114617417881),(885,53497365864918742206775310),(886,1819518576525467666),(887,10588822942266880737311),(888,1544801199621603384),(889,2548015),(892,3547447),(893,76473708689116178658041971),(894,990912327095312498),(899,3547457),(900,1085496717980950733),(901,2292130182306663800595177550299156),(902,3318087),(903,307044495029346623428428890164),(904,224306009833544),(905,35365286486746860660088850),(906,6936818031165765992494),(907,1013424279059439769),(908,9335110970919221928151),(909,34156139261164601313984526),(910,279805884750272098667825020966),(911,3481935),(912,3514703),(914,1072180897788982561040507330582),(915,130305953980587),(916,3383639),(917,1085495067505189033),(919,3514711),(921,827043686533867342118183862342),(922,111228887008355488753393767),(926,3023201),(927,71031734548770148672716938),(929,623996742093032377856596467912),(930,2908499),(931,1139531116342124698),(932,36573843362474465589395478),(933,3449191),(934,1400676665629884454),(937,1058466873409667279),(938,981886983817388059),(939,1085481323139948679),(940,1058448728514674830),(941,7627097208897392872371151748735037),(943,279803768576640410460558196758),(944,299615645646426766220542205984),(945,1139534415481405600),(946,1058466323049865370),(948,9150666030035837517881),(949,131954280636463),(950,11806208973589243494429),(952,36574286124867380446691360),(953,105563720712225),(954,8892172917275381571719),(957,7896026202252887867535),(958,5132063720527578325897723812151411),(959,542278793642921171429886263318),(960,8634062628076712738963),(961,3383631),(976,136352328237113),(985,963870386419859479),(986,986404330562715762),(989,16912957555),(994,105563586494497),(996,138550948626460),(999,871575682010008341325995057232),(1003,1400686012351053880),(1005,623994324019964650324212531314),(1009,39050514738930727418244461215384600607),(1013,1139543209829310579),(1016,138554169868318),(1018,8670987648570161209459),(1024,123155906756641),(1030,93696215596118192817561625),(1035,9150593984536695742522),(1036,869297543762387097),(1039,16913350842),(1041,34154552733070276633559054),(1049,792356587177400500631468638240),(1051,9335137990317962666160),(1058,138554170261582),(1060,71031291808897980798419078),(1063,299607786041985620508739362830),(1066,8080637777418975797363),(1068,76473708761179823500034248),(1070,138554572169328),(1073,995394484165582994),(1074,123708950945945),(1079,138554170409056),(1081,869290946692645017),(1084,9335169526510470668403),(1086,76473708761182573487063239),(1089,138554573144176),(1090,13577312604388730609711),(1092,708172733762614003680923615263),(1093,8043748796171866595463),(1096,108203325476538537428508710),(1097,990912328974811250),(1099,6936818041063652671602),(1100,55616786528941771532173446),(1101,8892389116998886039767),(1102,113813011112078),(1103,9150454358654194024600),(1104,1523895),(1105,3383655),(1106,2941249),(1107,2629919),(1108,1445673074652561430),(1109,932332544376094859),(1110,26297162157928485549760526),(1111,9150621011627119288416),(1112,9150621011629736509529),(1113,69518842983037269615321177),(1114,869296994677686418),(1115,871584749913088801011032358944),(1116,986375740105891990),(1117,851280397144834163),(1118,70729060313450380912541810),(1119,2941215),(1120,19647110820264355939139598),(1121,3449209),(1122,299615645498780756036223762457),(1123,299616552525263421529146122272),(1124,123623216840921568749264910),(1125,9298276029016866521177),(1126,3383599),(1127,594269249030507145859279568910),(1129,299615645461932312131952443417),(1130,106115422871725),(1131,113643491678320666228826199),(1132,986391685037818015),(1133,2892063),(1134,255042247670909137507758366745),(1135,14631256184),(1137,1058466873409683663),(1138,1400672816600907808),(1139,36573843430029008950460454),(1140,131956026589296),(1141,126458468450406),(1142,36574286084320138245832736),(1143,3481959),(1144,119311240405195),(1145,977397681265098894),(1146,623992811276126011666770133146),(1147,9335043406478376927403),(1148,11142297321521979711530),(1149,581900130225930512271197724686),(1150,11806425149669892284448),(1151,623996740321928744308330168472),(1152,1786042),(1153,8486322025257252274310),(1154,123159933567072),(1155,932333094467477639),(1156,15705260218),(1157,64987289796530653948436616),(1158,1020099166546597742856454406176),(1159,842273747041992818),(1160,986402128183541899),(1161,11437526296992653131814),(1162,1062978716488294539),(1163,14508844018487257410519054),(1165,6936818044912748806259),(1166,1013416029701980302),(1167,100953571006960863132860430),(1168,12987642858157554401312),(1170,1013430877135569050),(1171,1139543212648317130),(1172,19647258394216945615552526),(1173,106115288629401),(1174,1013424278857834649),(1175,1085491219751624864),(1176,1139513522008596634),(1177,968361891486441614),(1178,932341340871843994),(1179,1085468127255675049),(1180,3514721),(1181,2892097),(1182,1085491219751575712),(1183,24181431311148993462222862),(1184,139101174472872),(1185,66498041229166870657138828),(1186,3449143),(1187,1292586425543950368),(1188,120407060603014),(1189,102814874558598),(1190,16913219770),(1191,8264992611671437213754),(1192,279805884528870633537433624608),(1193,36574286156395326617550880),(1194,1013431426891784399),(1195,1139534415280070816),(1196,74962293205220159091564751),(1197,1139534414675706009),(1198,139103322218696),(1199,9298240007366338158752),(1200,1139531664957218976),(1201,1139531116141191322),(1202,9335065931622265389215),(1203,1085484072321605767),(1205,123709286916303),(1206,3383607),(1207,36574286156372784414244886),(1209,2629943),(1210,19647073926779507122053142),(1211,2810167),(1212,195611453197918226425913270294),(1213,76472860111866094232944800),(1214,3449175),(1215,2810143),(1216,26599578080260235488083990),(1219,106114751733806),(1220,1292563332980850710),(1221,74962403881174953736159346),(1222,1139516820342284448),(1223,139103053766856),(1224,9150593984536427307062),(1225,279805582297415733729571758112),(1226,626470506330017346576241139827),(1228,932347937941610635),(1229,1103481976277581939),(1231,869298644347756697),(1232,788217906391629963),(1233,720663362091032723),(1234,842261101920067731),(1235,96767157788718),(1236,8265069173412978876431),(1237,1139516821147631770),(1238,1523827),(1239,29319845722916825407553568),(1240,986391133402873998),(1241,842267148361449518),(1242,8670987648569691291822),(1243,102815008776326),(1246,1062978718233223343),(1247,932341340804694166),(1250,19647258394225192422604814),(1251,9150670557278186627245),(1252,41210936217151951820151936521968410656),(1253,34155733468823776454246414),(1254,1139543209829310624),(1255,2744607),(1256,66801121396443998319747208),(1257,26599578080260235488075790),(1258,8486340029205837258813),(1259,9298212941231439749181),(1260,13208413754460270542886),(1261,116560246309013),(1262,14508844000472858901004302),(1263,9150670557827942449320),(1264,138555109081203),(1265,8486340030308973068315),(1266,139102986346675),(1267,3481969),(1268,129206173802669),(1269,70730204160225930347012234),(1272,1040445877024710791),(1273,1103502317779632242),(1274,8634058125027579117706),(1275,101249935685653398408126478),(1278,36574175471421784959868953),(1279,968376734893449369),(1280,8080646800016091431062),(1281,1116998273120780461),(1282,8634062630277010899082),(1284,864792845160399020),(1285,932332543839166602),(1286,8486484158686758821927),(1287,968387732895285383),(1290,118208171532426),(1291,71031291804385585078034547),(1292,102816753819802),(1294,16624574905800796888285198),(1295,8633918497494601515146),(1297,1918659564040838266886),(1298,13872496542762679066649),(1299,8855364983772758269967),(1300,932341341542989970),(1301,113811198722191),(1302,55616823422433217888854151),(1303,8670983143871089336523),(1304,16710942806),(1305,9150639008432972570679),(1306,6899902032168378056819),(1307,19647258394225192691040270),(1308,132504104607790),(1309,4381525416582241217224683948228744),(1310,4464580488031405129753),(1311,76170591763467142023053466),(1312,9298194960922890854439),(1313,103916399558813),(1314,1116976274834137143),(1315,990912328639144095),(1316,138548666589208),(1317,132505379938511),(1318,13872496542762075086873),(1319,13208332681418425950255),(1320,932333094467453063),(1321,68312389427989571186147442),(1322,129207784136843),(1323,1058466322848465038),(1324,8892393616199191724208),(1325,129207784038539),(1326,911198831170329078187952701488),(1327,13872496541113814548536),(1328,1139543212648317098),(1330,5131994359914411147643331310567456),(1331,1139544862318485724),(1332,7084369466306188484638),(1333,8486466157489234174016),(1334,1139531664151781490),(1335,9335110971469111836861),(1336,96217938935951),(1337,2040035),(1338,1859767),(1339,1139531116342493384),(1340,986406529451647123),(1341,8634062628074900676755),(1342,9334894774494520754291),(1343,1445686270402904086),(1344,19647258430258388293386262),(1345,7933045819780329840787),(1347,139104060407989),(1348,103915594293390),(1349,96218677321870),(1350,8486322022507198136366),(1351,8080637785666051260531),(1353,139096073543773),(1355,76473450479738444485828722),(1356,9335106467318923386994),(1357,1085481323139809415),(1358,9003069574291767058546),(1359,1085473625149415596),(1360,716156463526002822),(1361,87421443301514),(1363,986391134678106271),(1364,1135026963334570077),(1365,113810124955694),(1366,1693488158186602552),(1367,1013416029702013078),(1368,1139516821281865896),(1369,1013430327178813600),(1370,1085491220020134095),(1371,1139544860908855483),(1372,1139527816330846322),(1373,131945757810735),(1374,869297544567668850),(1375,279798327561762288056119066655),(1376,869297544567799922),(1377,123709890977992),(1378,1058449279075737739),(1379,936862535503962271),(1381,131954281717937),(1382,123709622509772),(1383,7084401006900703273116),(1384,626472622171607629910320201843),(1385,2040042),(1386,71031291772857637833588850),(1387,616566985831266862540575596744),(1388,9335151511563212128460),(1389,138553096077336),(1390,106115020226720),(1391,950359589014364275),(1393,123709555318944),(1394,614090803336724210853124243608),(1395,115462613713011),(1396,4766908538978287230469930816168050),(1397,869297544030929050),(1398,123709823721632),(1399,139104060383445),(1400,8486186851289478258712),(1401,986376289995956366),(1403,1139539913039519898),(1404,62266579585166722964086918),(1405,1013412731167121555),(1406,1058466322915647686),(1407,12986944727638752886809),(1408,1139544861244612796),(1409,36572404367797585294180384),(1410,511841506800300719987525046715560516452374),(1411,26599578134303431016529942),(1412,6973675491067398676618),(1413,76473450479738993033724076),(1414,76473708761182572748939379),(1415,1859799),(1416,76473561092630749182853276),(1417,8634067138824709456076),(1418,16926990841650492131688462),(1419,34456525915544701768908806),(1421,9335065914029274144883),(1422,986391685037965471),(1423,9335137998015349399721),(1424,34155733486843123370377230),(1425,1058448728111824942),(1427,29319698144468883111936022),(1429,123709622419609),(1431,1135010471935688819),(1432,1139534414675697817),(1434,981886985562497081),(1435,1139539913509396685),(1436,1139539913509298381),(1437,29319698112943136233275424),(1438,8265006123571911745569),(1439,72543851193611650849718387),(1440,13577312604388730871887),(1441,26599578080272879938953242),(1442,12987052816778052313120),(1443,1139516820946149533),(1444,7600743172038122463310),(1445,138554170064950),(1447,114363102478471),(1448,1049444827861950624),(1449,1085491219147604103),(1450,1013416031648391321),(1452,34156139369260888311283782),(1453,8486466158589753508040),(1454,279807093454708262015361998880),(1455,10551929453568162258970),(1457,37481017459623294560436276),(1458,85772108046369),(1459,8671005660219488985293),(1460,581901340000755290431814746247),(1461,1058469622188753101),(1462,39881383643388025501506792008601681967),(1464,986403780672577675),(1465,11437373169657520209951),(1466,131955691233486),(1467,118210050777247),(1470,36573843362462369485094944),(1471,4464630027627306311705),(1472,67707557556286331267833999),(1473,123709354016928),(1474,8670983144970466771151),(1475,1085491219952566425),(1477,806232304901111955),(1478,1139544861982859464),(1479,100949475365906288218857546),(1480,7932942212797027139718),(1481,98416425255046),(1482,87971601760395),(1483,96718234826095207838384153),(1484,299615645461810701747874029590),(1485,132504104632497),(1486,8486488679886492393677),(1487,96722736381154319414001696),(1488,542281209391555010140188172302),(1489,9150593986729276547159),(1490,9298244509316563935374),(1491,16624574865262352122691598),(1492,896304297448423559),(1493,8117288055794293702795),(1494,34155733450810477121011761),(1495,8670960626971792859293),(1496,4206335084793312657414),(1497,36572404390318332344270870),(1498,299615645461891771489036132384),(1499,596758433233301074223644999712),(1500,981886983818403975),(1501,34155733468823776722993184),(1502,120960977158227),(1503,8154433776309922652310),(1504,299608391316660265001536274438),(1505,1950094376806318112),(1506,9335110967619747274927),(1508,129207783759947),(1509,1139531116543705242),(1510,1139544860908806301),(1511,9298240006267967611082),(1513,849303339624973870246088081440),(1514,534850550051423518200377278598),(1516,8855306451275415355552),(1517,8892344073855115559072),(1518,9335174027361318961352),(1519,120960976576587),(1520,1139543212648267957),(1521,87420772081710),(1522,7121285473553672781938),(1523,7969961829224621981831),(1524,72846525437937515333279914),(1525,1008927826593300680),(1527,11806353092076122865689),(1528,1085497266998477000),(1529,132506990485703),(1531,19647258430245742634549270),(1533,1058466873409265803),(1535,117651435364375),(1536,1058466873409495179),(1540,1139516821147566234),(1543,1139531114798792861),(1546,29319845686869884500394006),(1549,7637672709877576908938),(1552,12618036865563303231567),(1553,1540347076943732806),(1554,1058452027854921882),(1555,1085491220020125856),(1556,9335137998014946812064),(1557,1008911880251703329),(1558,1139544861244612669),(1560,139100906021032),(1561,37481017459623292949594152),(1562,67708000345698095848497304),(1563,1139534415481356442),(1566,1139540462862344349),(1567,1139539913106481325),(1569,1139547609687875765),(1571,3579060207452397232153),(1572,181970382438406),(1573,864788446912536744),(1575,842273747645841542),(1576,842273747646120104),(1577,1058466322847948881),(1578,130306826453197),(1579,986403230916870298),(1583,8486479672687237652682),(1585,1013430876934512799),(1587,1139544861915488429),(1588,1103511116020621519),(1589,986399382491603098),(1591,1013428676837245085),(1592,9335065929424584671392),(1593,76473708761182573084483798),(1594,1040445877025063113),(1595,76473708738656327737770163),(1597,1008927827197239452),(1598,10551929453568162258958),(1599,120409073868934),(1603,1117015867454570701),(1608,8117553796212002873523),(1610,279803768576604373966018437152),(1611,34156139369260888915304480),(1612,1121499673859096746),(1614,8265010639266368397345),(1616,936862535436583047),(1617,1761394),(1619,86441110935733452277014553),(1620,85772108308513),(1621,824246703410593939),(1622,1139543211977072800),(1626,1544765462204956694),(1628,1139516821147631786),(1629,1058466873409659027),(1630,9298240006267967332527),(1631,9335137992516986142927),(1632,2454367173192523396179511424000022),(1634,131953543487662),(1638,932332544376094855),(1639,1040445325121503367),(1640,123709890822301),(1641,986403780672577695),(1643,102816485294234),(1644,986394433816969373),(1646,68010084159090768928293020),(1647,1058449279075868826),(1650,968387730009702535),(1651,896312544523829383),(1653,120411087610010),(1654,936862535235526815),(1658,71032730812578761746538634),(1660,1139516820744831129),(1662,1139540460647653546),(1663,139102986313901),(1665,1085494515534741673),(1666,103366643761299),(1669,136355885244596),(1670,128657693171867),(1671,1139531116342476954),(1672,932341339932188810),(1673,1085481323207401670),(1676,1008921229322182856),(1677,9298023808193931870364),(1678,623979815212848661163731550350),(1679,277330306866150151540777033775),(1680,557138306314228841378277933192),(1681,106113677860894),(1683,968376734960574611),(1686,1058470171944542378),(1687,279794095952418218034696757270),(1689,279794095989347741577211330592),(1690,36574286124867380379582496),(1691,34154552751084675411476494),(1692,581900130816564151433211117614),(1693,986404327542382734),(1694,1139531115805270173),(1695,38219483530618670629929661365341126678),(1696,963870386017198219),(1697,824246153319137418),(1698,76171182131347190535807123),(1699,26297162157928486757777430),(1700,8486511180284925698087),(1705,1049465171377447046),(1706,1035947225669755014),(1707,1121528814205796553),(1708,129207784546474),(1709,86866720579599),(1710,113260301246479),(1711,138553096405056),(1712,119860592877646),(1713,138553096519758),(1714,138554573013104),(1715,138553499271264),(1716,255042247670909129261354000398),(1717,12617969311018801094687),(1718,138553901924454),(1719,1058469622188712090),(1720,8855473096552094556231),(1721,138553096323126),(1722,7600896314770914394139),(1723,8855274911783164182555),(1724,138553499009120),(1725,12987070831177165439005),(1726,2398324453952106733582),(1727,1085496717980688557),(1728,123158187483167),(1729,26296202859679909463449614),(1730,138553096126494),(1731,12322934001327489499150),(1733,8855365002462174257199),(1734,7600923336362504347663),(1735,788217906391597191),(1736,788217906391621767),(1737,986376289995923603),(1738,103366957998188231465033759),(1742,968380033428308121),(1745,842260551761551502),(1746,69520872336584250657857686),(1747,9298212978620606193695),(1748,986399381686542483),(1749,109412682375302),(1750,1058466322848006215),(1751,702645109115854879),(1753,833262149740863630),(1754,101716571013289),(1755,842274846889312426),(1760,65289410570967669760229511),(1762,1139539913509134509),(1764,842272098110136459),(1766,8264857502583775559738),(1767,1013397337601654926),(1768,9150670557278186635437),(1769,102815948431406),(1771,1085495068646342832),(1772,1139543212648366256),(1773,968361891486474387),(1774,788217356300263559),(1776,132503030833198),(1777,986391685037899935),(1779,968383331963191431),(1783,8486322015906839584791),(1785,846820507706706249576388157522),(1786,9150548933144977547322),(1787,9335151511563211866284),(1789,76473413397078220452782240),(1790,55617118610871343442477204),(1791,1117025214175879373),(1792,9335137998015013806255),(1793,1058470170803527855),(1794,1135028616763613340),(1795,9298172442926029996188),(1796,846820506821127387566534443087),(1797,96768768532615),(1798,72844680538322124993282214),(1799,132503232192558),(1801,7626800098753644282063944331755574),(1802,12987016787981905813536),(1803,13577348635934797389872),(1804,8892393599154747941024),(1805,1139531114798727325),(1806,1139516821147680944),(1807,1139547610761617589),(1809,1085491220020134100),(1810,1139544862318485692),(1812,128658297012326),(1814,138550948593688),(1815,1058466322579603590),(1816,255041945181199821217651351566),(1818,1058466322915647630),(1819,9187487461139176210465),(1821,9150548930945954291766),(1822,1117015863091470423),(1823,1117015867252736089),(1825,1914087023150120998),(1826,7121253956603625078937),(1827,65289927079803932852248712),(1828,1139543212648112304),(1829,1085491218744606873),(1830,8892344068353730928655),(1831,1049437680969285774),(1832,4746653365566915461945481910894726),(1833,54103894787536067051593742),(1835,1013430323420307610),(1837,1013428127618662560),(1838,7600878300365559554063),(1839,12987016787981637378080),(1841,1080994218401956011),(1842,15235178663),(1843,134700644655253),(1844,9298167906338033598497),(1845,837756402579759239),(1846,120406858768467),(1847,1058466322848104590),(1849,8855364983771751915550),(1850,87421711753363),(1851,108202698242195238399959087),(1852,96768768458791),(1855,9298194954321929101383),(1857,8265006119717513207839),(1858,70730646913613844503167147),(1859,96768432914478),(1860,9335169526511208628397),(1861,9298276032309361516649),(1862,123158188458017),(1863,74961702814824861019668632),(1864,11806425149670160793647),(1866,1058466873409658961),(1867,824246703410593945),(1868,128655343943704),(1869,6789226075725204021383),(1870,8671005660219421343883),(1871,128657894621280),(1872,8043492070650799120522),(1873,8855365002463449587776),(1874,927828395059961990),(1875,83566574952471),(1876,103366643605651),(1878,1785971),(1881,1139543211641364653),(1883,1139540463198101692),(1884,1013431426757615773),(1885,1139534415615697111),(1886,1139513520800653469),(1887,96723215973969593341706272),(1888,57124143269719434202447886),(1889,13872496542763753201720),(1890,1058449279075877039),(1891,1841989291971141638),(1892,990912328102273181),(1893,1058466323049701515),(1894,8080516178031825715357),(1895,57128054056024804384047118),(1896,131956429406289),(1901,66800641758581733673123996),(1902,2064499),(1903,96723216019022088128299040),(1905,1786039),(1907,13208413754460270772262),(1908,1040437628540108969),(1909,8080516174183870578843),(1910,8486430102296889712670),(1913,1013416031379914905),(1914,1013416030842986649),(1915,1139513522210095258),(1916,8486430115490425069607),(1917,1139544861982597307),(1918,126447528566823),(1919,126456051392551),(1920,136349643120727),(1921,8486322025807008301102),(1923,9150620988537844391975),(1924,12322780866295170981919),(1925,100949106358957323512569887),(1926,11437373169657520111647),(1927,6125438744705404038538038238920710),(1928,986376289995956359),(1929,11806425149670160719904),(1930,1022573837773095336522956595222),(1931,2039994),(1932,23878056036510077672480790),(1934,279794095952431733781381193750),(1935,932341891634372743),(1936,1013416029702013070),(1937,747805852612901954708832616486),(1940,1058466322915647503),(1943,911198830801286066893874798640),(1944,8892389113150192607367),(1945,1139539912234213546),(1946,1085496716705767594),(1947,1085496717511073962),(1948,106115422740637),(1949,1013430325634900122),(1950,8486515704233438339277),(1951,11437733493362508881970),(1952,1751930493697449994),(1953,106390084357094681826557981),(1954,9335137998015349260457),(1955,100065758928919),(1957,8597218666330316988586),(1958,7121285482350571135129),(1960,1013430876934668495),(1962,96720965439677298989531168),(1963,1058467422225785007),(1965,1139531115805499549),(1966,8855473083357954695207),(1968,136349642858551),(1969,1823983689688825871),(1971,1139543212648169648),(1973,103367622153040725921095702),(1974,1085495068646301872),(1975,1139543211977146528),(1976,14508844018487257410486286),(1978,129206173704365),(1980,1072087206259336866963938205728),(1981,1139543212715114672),(1982,255039526444008785631066185753),(1983,1504317179809054790),(1984,11806461178467179749408),(1985,16913350874),(1986,9150404801458388541468),(1987,76473450479735695975383214),(1988,9298276025712023183453),(1989,2064602),(1990,8486466127797655748697),(1991,76169411027718040785748122),(1992,1917043),(1994,129205167022126),(1995,96768164479022),(1996,100061396852759),(1997,138555109621880),(1998,96768433111086),(1999,26296202859679909463449626),(2000,76473708761182573486997692),(2001,108202661326189092844003375),(2002,842268248410013742),(2003,10552357313124948500506),(2004,986375740105891982),(2005,106394770402078992993280032),(2006,1121528814205796521),(2007,1139534413333717165),(2008,106114953125934),(2009,1917053),(2010,102816485367922),(2013,26296534923593984359268377),(2014,100065759207481),(2015,83568722632727),(2016,257522661221303457866307723295),(2017,10551893420373096783894),(2018,86441406191725022686732313),(2019,2039922),(2020,128657491869774),(2023,138555110015096),(2025,569514684465991779837639254030),(2026,31131869222130632009891854),(2027,1917146),(2028,579425459663898571157869510815),(2029,136351656190009),(2030,11807033199941621612576),(2033,34156139369260889183739936),(2036,792357796324418850233786949664),(2038,131957100593264),(2039,1837521980522823709),(2040,14315218390085811142728),(2042,138555109884024),(2043,12618117929805699014681),(2044,2064443),(2045,2064570),(2046,31435871654537908059422734),(2048,85766269542459),(2049,113252852031503),(2050,8043744286519219970071),(2051,11843201539279130247199),(2052,240186664156269352916145717279),(2053,8560262142083443318919),(2054,138554572750960),(2055,8043618185727237677083),(2056,138552291049550),(2057,1523837),(2060,85768417058849),(2062,113643491624268673533354039),(2064,1139543212648005808),(2065,9150512902143969075257),(2068,132506990280785),(2070,4178567593700861147179912358264863),(2071,1058470171138973835),(2072,7969808679346279465096),(2074,10552249226735435120654),(2075,9150512868060786516039),(2076,65289410679054060817121415),(2077,2064618),(2078,12986944727088460570656),(2079,931005871798895159290219675704),(2080,136355146842232),(2081,128655343992862),(2082,7121285486749087408281),(2084,136355147104376),(2085,128658297274470),(2086,1916987),(2087,123159932985440),(2088,128655344189494),(2089,86871888371745),(2091,1916979),(2092,8302030242499689455758),(2093,85765866643483),(2094,119859720986811),(2095,106115557179549),(2096,138553498271835),(2098,1139543212648169641),(2099,119859250921496),(2100,26297162157915291007500302),(2101,26599578080273431238426646),(2102,119859251167286),(2103,86871619936289),(2104,128657491427352),(2105,1058466322848489614),(2106,65289705903537476936605844),(2107,1581110),(2108,76473708761182573151494313),(2109,9150422813660022513722),(2110,8486367031562886520896),(2111,139102986379445),(2112,9298275991627162722397),(2113,9298122867041077305433),(2115,138552827338838),(2116,1058470170803527819),(2117,132503030800430),(2118,995415378242396298),(2119,1013430875927601309),(2121,1139534415279685789),(2122,1080994214576505000),(2124,72846340893923491622494343),(2125,8892344074405005230233),(2126,68009604453651418717520008),(2127,792727003308638254),(2128,93469629595694),(2129,586849774873455586068528357398),(2130,1058448727910498350),(2132,1139534415279677597),(2133,1058448726903808046),(2134,76472860120859546169360536),(2135,9187564032779678744752),(2136,34155733486838174628306975),(2142,136905037275306),(2143,869298094189404320),(2144,2398324455051618361358),(2146,138551350943808),(2147,1062978719843836079),(2148,138553901662310),(2151,76473561187229983072297136),(2152,12618009843414642122777),(2153,932341340871843987),(2154,626459019985033346628990541982),(2155,113813212414094),(2157,63774084003459423694700566),(2158,138554170146880),(2159,8080525187430506422427),(2160,463043376061025054576750100511),(2161,12987052816778924843040),(2162,12987052816778589241376),(2163,1139531116678127770),(2164,76473708544979550105477272),(2165,33618462758565869366754145803688131229328651911200),(2166,8080516178032161185927),(2167,100616522227758),(2169,2064491),(2170,1917111),(2171,9335065931623406231705),(2174,105563720744993),(2175,1058448728581857422),(2176,1058449279075876910),(2177,9150296712869919252510),(2179,15705006261),(2180,4543710409148386094868209466605594),(2181,97318255845422),(2183,113809051148334),(2185,1008926725940297761),(2186,1499200),(2191,76473708761182572614697112),(2192,1892466)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573984 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x40ea07ec8ad1695 0x10c44a3407780ee 0x1e340b1c7e318fa 0x143403b87890f2a) (w 0x140c28584590a0e 0x244403180750096 0x5ac3cc83eb01b2 0xfac2428e9c8097)) (q (w 0x1de025805100ae 0x51c3328ca30609 0xb6a03bc0770096 0x4dc17d416b8536) (w 0x43f41a3804b0282 0x4de0258141026e 0xa6e02581410f11 0x2a645a184bf0c35))) (q (q (w 0x207c8288f172082 0x51c02b8115056e 0x3641d987950856 0xfac03b842f073a) (w 0xa6c09b804b00a2 0xade02581470cca 0x2e142868c151af1 0x160c22c8a7711c6)) (q (w 0x22740a3811501a6 0x10ac218842f073a 0xecc3ca829b026e 0xadc02b85b703e6) (w 0x1dc025805107d6 0x32025c0d90f1a 0x141202bc04b1976 0xbcc146407788da)))) (q (q (q (w 0x170c0ed8228826f 0x17ec32d41db8886 0x344c5ad41f385de 0xa360d78b868453) (w 0x1dd449b8e0d0245 0x192c2b6412383ce 0x36d40e68faf197a 0x9c0918acb0b02)) (q (w 0x2284111826301c6 0x32443be429b83ce 0x193465e84770a4a 0x192c17186410ada) (w 0x98c0918acb0536 0x3b8c45082230b02 0x24071802700fa 0x14945f0412383ce))) (q (q (w 0x48c3ac89ac8447 0x153a091c58103ce 0x1ca449c84a31cda 0x120f3c6ff0e0a) (w 0x10408180870022 0x212c17987b0800b 0x98e03f87928023 0x3fda14dc43b1741)) (q (w 0x112a15bc7bd1ae2 0xf142c743058a4a 0xdf41bf8e5f056a 0x144215ac6ff0e6e) (w 0x1ac449c8067168a 0x41ec0e287ac868f 0x1d9c2f041c5904a 0x99c0e643b38036))))) (q (q (q (q (w 0x5bc030869a84cf 0xc7416382c91756 0xdb45a3836921d2 0x41bc76e80e30322) (w 0x18631f8ca91946 0xb1e5a3907f21d1 0x2402030c0610f31 0x184c480431d8282)) (q (w 0x64418e818b00aa 0x14dc7fd431d935a 0x11046388ffa87d7 0xfae030819107d6) (w 0x10ae65183091db9 0xdc447f444198c6 0x224c48043718772 0x110c317904c8887))) (q (q (w 0xdc475d853711e2 0x110426684d3159a 0x18412881910bae 0x104c5f843718f1e) (w 0x104e2688acd09ca 0x5340428bb90979 0x309c20986db17b6 0x6441f583710f3e)) (q (w 0x53618e825100c2 0x92c08381c30771 0x94407184d3159a 0xf2450a84b2820f) (w 0x14d466885270632 0x376c08383930ac2 0x1840c8831d029a 0x64482e83b8820f)))) (q (q (q (w 0x53608382510ca2 0x70e0a184bd0019 0x70c02986451945 0x70e69381430316) (w 0x76418ecedd1945 0x18408381c3029a 0x18fc3d141078322 0x222c0064107820e)) (q (w 0x376c071824b029b 0x149c0a641c38256 0x376c09581c318c6 0x328c1b68edc8257) (w 0x328a0a6c06118c6 0x14dc18e41c38cd2 0x6320ecc19100c2 0x92e0a681910956))) (q (q (w 0x134c26884cd0545 0xa8e5bb80e30172 0x97433585b70f39 0x92c15187a511fe) (w 0x2b340ec88f1081e 0x4ac0a684cd09a6 0x1e2c5bb80610322 0xd4c82f4061820e)) (q (w 0x4ae1a98ec4820f 0x53647c86f305b1 0x3fc651853b1db9 0x112a0ecc0611002) (w 0x134c07185390aaa 0x19b444987968497 0x101412587a51dba 0x7642ae855f159a)))))) (q (q (q (q (q (w 0x64403080ff1002 0x17602e800c80c3 0x391c59f80b30965 0x334465183c907aa) (w 0x149c2b084950b2a 0x157421584d50aba 0x2ce0c8806109aa 0x327202ec0db00b9)) (q (w 0x73206dc0610166 0xd6072892b006a 0x2cc17d805d00c1 0x7664cf82fa80bb) (w 0xd40a782470add 0x42410383868497 0x36ac541425d861e 0x9740e6805f1216))) (q (q (w 0x92c02e800d014e 0x6440b4816f009a 0x36c05982fb00c2 0x13605982fb04d2) (w 0x31aa053c94905f5 0xe40538943009e 0x1740ec88990212 0x1840c88365006a)) (q (w 0x13406d80b305f6 0x94500839a8073 0x17c267810b006e 0x5bc05380e5006a) (w 0x644026803902d2 0x36c05982fb00c2 0x135c0728dc0804b 0xe342e7892a806f)))) (q (q (q (w 0x174053810d03b2 0x644295852f006e 0x9405982fb00c2 0x18d4127831a8073) (w 0xf3c1b48bbf02ca 0xe541cb84d70a82 0x81c822894c809b 0x13401e853f061e)) (q (w 0x2cc17d80610322 0x17401c802501b6 0xe44a5894c809b 0x10540b284d70a7e) (w 0xbec012810b099e 0x174026810903b2 0x1360c880610166 0xbec65186331f65))) (q (q (w 0x38c1238165029e 0x36c01a83650072 0x64401b853f0f4a 0x13405982fb004a) (w 0xd41b2838d00c2 0xbec0308191009a 0x2582012c0db0166 0x20640e6818102be)) (q (w 0xde33a8ca2806b 0x36c01a80398f1e 0x2cc0e187a505f6 0x9603080250322) (w 0x734276830f1bf9 0x14460d40358132 0x28b2026cd9d1266 0x21449581cd168e))))) (q (q (q (q (w 0x1440708035009a 0x2584026cd9d1266 0xe3484a863480bb 0x71c1b389cd0a7a) (w 0x33e402e804d0612 0x328c0c88061004a 0x364401a800c809b 0x144070804d131a)) (q (w 0x9467c8d9d1266 0x1e2a012c19100c2 0x1354690403594e2 0x96012831c809b) (w 0x27fc07888b91201 0x134028c025060e 0x6440788189003e 0x40c426a8050809b))) (q (q (w 0x7c0788191009a 0x1360c880f1031a 0xdb4028c7190ab9 0x3a340c88edd1d5a) (w 0x328c0268f91004a 0x176012840a809b 0x940c885610815 0x943b9405f809a)) (q (w 0x942d04061809a 0x943b9805f009a 0x1354637405f809a 0x6443b9840b21fa) (w 0x17c1ea804d004a 0x334418c8be680bf 0x2405a855d0a4e 0x18426a80e50216)))) (q (q (q (w 0x1572053c05f0322 0x40c408580a710c6 0x64403080e509aa 0x134205805f0012) (w 0x943c8404d804a 0x117c25490fc80bf 0x17401c80250322 0x2e44012c31d00be)) (q (w 0x13602681910072 0x14c0798a351945 0x13409f818b0312 0x64401c80251a4e) (w 0x22d409e8b8a804b 0x17628690e2809b 0x143a02fc2e51559 0x18637b84311272))) (q (q (w 0x186437c85131315 0x29e2a78d350e82 0x2b41e383fd16c5 0x35ec526865d015e) (w 0x40408185530a9e 0x25b435b89390ede 0x3e4414982d70dee 0x2b626582f3066e)) (q (w 0x1e2a057c39d1fed 0xa2c16d40b391aa 0x1e2a05ac1d71f46 0x10c45db40db9f86) (w 0x3961c88b2681c3 0x15a4079c6831a69 0x1dba085c2f90d02 0x4da086c7790e4a))))))) (q (q (q (q (q (q (w 0x40c16c854f0026 0x48435c86f90e6e 0x2d0c62387310e52 0x3d543c54013a1a2) (w 0x2e7c45385288207 0xc2c3c541378f16 0x140a8854e829f 0x1b2435c87370202)) (q (w 0x274c00987310e52 0x1617990d11686 0x3fda009c52901b5 0x7cc25140db92fe) (w 0x546461894512fa 0x57e1dd803b1d31 0x1e2a0b2c4670f15 0x9ec10d416f973e))) (q (q (w 0x380c3c5418181c6 0x76613e82188387 0x204406982ef0781 0x8663058a4a83e7) (w 0x91e2cb836b1c49 0x92e069898916bd 0x212a127c7a106f5 0x31f212ece1521c6)) (q (w 0x5c40cc42698dde 0xa2e1a186ea84fb 0x1ffa151c3a70f19 0xbe6414884b074e) (w 0x21da185c2ef1f3d 0x7ce44a88cb03e6 0xad621d82b50bc1 0xe6c867848d1a1d)))) (q (q (q (w 0xc6643c90211c92 0x1c14000893921c9 0x1d7415a40018876 0xc6e4d69120856b) (w 0x1d4a18ec4311e51 0x5621a9c447131e 0x3d44283814918d2 0x12c1f4852512ae)) (q (w 0x2b0c4aa8c748293 0x438c12e888c82b3 0x33e067817c86cb 0x1d8a1b3cca30f29) (w 0x21943b9436b9532 0x46c073850686db 0x41cc22b40e7822a 0x178411e83fe86e3))) (q (q (w 0xbd417b83771c2e 0x16f4140423d8b12 0x5261e581488503 0x3e845678e8906dd) (w 0x156a111c3f50446 0x186425a86930502 0x230c4f38ec30cba 0x16241bd87010e06)) (q (w 0xbd629380568503 0x1a5a17bd079152d 0x2c9a1b7c6990eb6 0x12fc21d89cb02ea) (w 0x1a4c2048ad882eb 0x392432143778c1a 0x182428a438795ee 0xe462e08a670d32))))) (q (q (q (q (w 0x35d43ec83a302e9 0xd9a1c9c17113c6 0xf0654083b981a6 0xf021e3cf850f8e) (w 0xf0644a848305de 0x1e8c7cc8bb30f19 0xf0429880770f2a 0xcac19388a1078e)) (q (w 0x454480878f0236 0xd0c1b74077935a 0x279c49c90ea864f 0x1c0c38284c70992) (w 0x10ec2c48f8116fa 0x436086865c86df 0xf065fb83230a85 0xf1e64b85a91775))) (q (q (w 0x113468c83910a01 0x189c7248f67131e 0x5543ee43918b82 0x1afc37f82a282ab) (w 0x186c0698f6a8547 0xa8c05c8e2920a2 0x1b0c4be8ca30f2a 0xd9a151c9ad0636)) (q (w 0x5e44d683cf9f32 0x228403b87a30546 0x111c43e8afc8547 0xfd6820884b07d7) (w 0xc2a17cc3eb05f1 0xbe419b90510526 0x26b41fa8ca30f2a 0xf3c0bc42f98636)))) (q (q (q (w 0xa8c17c86ff0d7e 0x22844808077135a 0x203c7ed83c08547 0xbe603b88a1104a) (w 0x12fc7b58e5f10f5 0x201436383c08617 0xc9c12743eb9036 0x1aaa193c8071016)) (q (w 0xdfc410867d0562 0xbbc7c083c11f3e 0xc2c1f58525064e 0x279c37f873705f2) (w 0x1b1435f88c312fa 0x1e547cc81790d86 0x13bc03b831b1946 0xa8c4d689011142))) (q (q (w 0x14c40aa42b18b4a 0x36b483441558a1a 0x15c192878b00fa 0x36b203ec8e308b2) (w 0x1f425382f980c6 0x21d203ec8e308b2 0x25f403e852502aa 0x1e540698b5f0d86)) (q (w 0x2234407884b1946 0x3e641e04155904a 0xc963ff88150cc6 0x3e041bf82bb0d55) (w 0x1b64410867d207e 0x1bfc36188c30ff6 0x438c40243278d7e 0x202c03e850d0a4a)))))) (q (q (q (q (q (w 0x1afc39b86c312fa 0xbbc1e0407d82f2 0xc6c0bc832700fa 0x1f62d284ef135a) (w 0x438c872850d1d29 0x52679e8148864f 0x1e541928f9900f9 0x1dc15881551946)) (q (w 0xa8c4d689011142 0xbbc7cf879480fb 0xcdc8288ca30526 0x1c1c3b64155a082) (w 0xbbc1dc83c08547 0x1f441388951022 0x26b403b88a102aa 0x2e943a1822a80ef))) (q (q (w 0x124210407d8892 0x1da024c0d1083e 0x1a0c12f4077a026 0x3442068c6810ee2) (w 0x12c3b28e6f08e2 0x97e30b8e2282ab 0x8a20f9c1f30f29 0x17041a9844717e6)) (q (w 0x1dfa114c3e91946 0x1e42158c179022a 0xc966c0807780ee 0x5c44ad836d1b5d) (w 0x12d40fc436d8322 0x19c43048b368783 0x2dd41cd897b07d7 0x3fec3b18aed2126)))) (q (q (q (w 0x43f4293819107ae 0x2404192827d135a 0x3fea13ec07702e2 0x1dc192827d06da) (w 0x9f61f58b6a80ef 0xdfa03bc0770f21 0x33a13cc2eb04f2 0x8fc81040cf80da)) (q (w 0x8fe28a8a611616 0xc962e08b3714b1 0x1e1205cc0b9103d 0x236c158436d8dd2) (w 0xfd60dc8ab287d7 0xffe3d981870f8d 0xfa419384bf07d5 0x10160dc8b8687d7))) (q (q (w 0x99a204cb491095 0x6441c7827f04f6 0x9ee298830884cf 0x9fe2af8aed08a1) (w 0x5cc195832d1439 0x5ce012879501a6 0x2e9c0bf8329024d 0x5fe2988c3c824f)) (q (w 0x240a137c27304dd 0x1a5a139c42f19ce 0x14c43a383611a16 0xc263ee87c106d2) (w 0xf7473f8bbb1099 0x232c7cd877f07d6 0x264a1b0c7951e2e 0x212c3a384c108b2))))) (q (q (q (q (w 0x55443f87dd0612 0xda430286968613 0xe4c207c5310e8e 0xc6c1b0830907d6) (w 0xc263ca81151e2e 0xc246bb840f111d 0x5c4651879501a6 0x19d48268797022a)) (q (w 0xc2608d866f0cf6 0x403c241840f0f8d 0x45408d87990612 0x4042184c67501c6) (w 0x43247cd8f6b07d6 0x162415c43619e2e 0x10f421f884308f6 0x439418590e3160e))) (q (q (w 0x3c5c3d184bf07d6 0x1cdc3cf831b0f2a 0x1b0c35f88c312fa 0x328c3ca80d316be) (w 0xc243c687991202 0x413407186750cde 0x9be13788f88573 0x210c4be87370615)) (q (w 0x3f5436186bf10fe 0x16243a6430998fa 0x3be44258bb105b6 0x1c40358a271086) (w 0x3e6a184c1710612 0xc241f483eb01ce 0xcac78b8ca30f2a 0x48408f832d0772)))) (q (q (q (w 0x390a073c5a50cea 0xb6c03586f51762 0x237c5068fd50b12 0x26a2184c8eb11d2) (w 0x21b47ea80631cde 0xcb41dc830901ce 0x454090811f0656 0x19ec33a85a502e2)) (q (w 0x47e33a83b881cf 0x289c194826f1085 0xb6c038806b00ca 0xc2c77c4121824e) (w 0x25140b881211e0e 0x1b1437286c312fa 0x4860bc86bf0e6e 0x3c1c2bd82f9024d))) (q (q (w 0x26d41f5856510fe 0x1e2c01b87950242 0x5e4361874b1e2e 0x19414c8bb08243) (w 0x49c16d857700d6 0x21c46a488af04df 0x9ba14cc67510da 0x23a446f8a0d0b12)) (q (w 0x1d2c14c812111d6 0x47c0bc86c3128a 0x41342d280e301ce 0x19d418d82b90f16) (w 0x38c3c6867b1e2e 0x5c41b682fa81cf 0x486073811f8336 0x1e2c0b9ceff02e5)))))))) (q (q (q (q (q (q (q (w 0x38c3c6831b0242 0x1e62090c79901ce 0x41cc1cd426f823e 0x2ae42e380631aba) (w 0x3bfc1b4817f024e 0x5c417d87971ff6 0x943ca80d30636 0x1e2c09080e30f1a)) (q (w 0x413433a867b04de 0x2ba41de40e781ce 0x4868398a570736 0x3572137c369033d) (w 0xa6603181711cde 0x58e22c850d02c5 0x5c407180d307fd 0x61c00287848573))) (q (q (w 0x3e6c0f687c90702 0x19ec78b831b070e 0x454141904d0cde 0x328c3ca811b0572) (w 0x1d52002c0e70cea 0x120a0c3c94d04de 0x61c0aa8005070e 0xa0c82680e3022a)) (q (w 0x3e62002c67501ce 0x556651879501c6 0x43241ec85c12051 0x39ac04141879e2e) (w 0xd8c48a8e4f070e 0x17040cf826f1bb2 0x271c141817106c2 0x328c3ca8f170636)))) (q (q (q (w 0x237c7b5812484df 0x9be651879504de 0x439215cc22906c1 0x237c2e085ef0862) (w 0x61c13782b9129a 0x1b0c35f897d0e6e 0x1e54002815502f2 0x19d418d82831946)) (q (w 0x3f52002c0e7209a 0x23ac836812500e2 0x120c1018fd4830f 0x18dc6ba426fa192) (w 0x159413589e30f8e 0x170411f839102fe 0x61c651879504de 0x1e2c18d817101c6))) (q (q (w 0xfac1148f9a830f 0x2a7c7bd426f9e2e 0x11c2e08369048e 0x9bc836894d0eaa) (w 0x5540c38ca30f2a 0x38c08d832b065a 0x5520c3c6750636 0x75c09342478cea)) (q (w 0x5c486482030573 0x283403881268407 0xbe633d906d024a 0xc264a085f30399) (w 0x17041c88287050a 0xdc3ca8361050b 0x19d418d80e305f2 0x91c0bc86c312fa))))) (q (q (q (q (w 0x413400281870f16 0x18c1ef403781ce 0x41b45068ba3024e 0xdc651879504de) (w 0x1e2c0c3824702f2 0x19d418d80e3000a 0x39c826867b1e2e 0x433c14a8324800b)) (q (w 0x49a01bc283033e 0x1e2c6a489a9079e 0x5fc3e9811b006e 0x24146bc85c10452) (w 0xc6c0b880e3100a 0x46e073904d0cea 0x47e08d811f0009 0x143c6831b02e5))) (q (q (w 0x47c3c580e30236 0x5c400e820282e7 0x943ca80d30636 0x38c08d80050f1a) (w 0x5cc073811f0f16 0x18c15c90c8803b 0x19d40b881210452 0x5cc00e81db1202)) (q (w 0x1e34069811f0f16 0x46c00280250f2a 0xc6c07180e7209a 0x1ac35340058f1e) (w 0x5f400ec04103ae 0x10636486f902f2 0x432073ce79055d 0x38b4262848305e6)))) (q (q (q (w 0x3e6c74583cb07ea 0x1e540a48f3d201a 0x3c5c18d80e31946 0x1e3c33a81550cde) (w 0x14e2086c171000a 0x12d45a181ed060a 0x149c79d855d022a 0x3c5c18d80e3036e)) (q (w 0x46e33a905b000a 0x9fc25a90db16d5 0x14943d2411f8aba 0x1433781b9023e) (w 0x43401c87950236 0x47e3c7867502aa 0x297a090c5ab0b59 0x210c42580110812))) (q (q (w 0x3c044c04149908e 0x230c0a4879b0746 0x46c08f81790d86 0x3c5c18d80390f2a) (w 0x4343c7867502aa 0x14e201cc0e30f1a 0x436071853b14da 0x3db201cc0391201)) (q (w 0x2b0c1e680810506 0x3cc471a8afd0ea6 0x197208fc4490096 0xe0c2f9417385e6) (w 0xbdc6568f67039a 0x41b44a685c1008e 0x5c40718449023e 0x26b478b8039000a)))))) (q (q (q (q (q (w 0x1b414180e682ff 0x274c3c5873100c6 0x37d41d188dd094a 0xc6c40e88150f5a) (w 0x97a036c7951e2e 0x39e29285c1223e 0x1b408d80db02f1 0x7b471684830f2a)) (q (w 0x328c3ca80e71f36 0xc6c0718155080a 0x26b478b8039000a 0xbdc184406d82fe) (w 0x41b44a685c1008e 0xe400280e300da 0xf2a01cc9ad1e2e 0x2742036cab31e7a))) (q (q (w 0x149c1ea80ff1256 0x15842ae8ae308a2 0x1b4a06dc19102e2 0x16ca073c5270732) (w 0x157c13e860112be 0x2cac2918b6b07ca 0x26b406d80e701fe 0x1b478b81710302)) (q (w 0x1401c8191004a 0x80c3c740db8636 0x34c79d810d022a 0x3c5c071878d0f2a) (w 0xe40c8802500da 0x39e00289ad0636 0xcac1968fd513c5 0x43477f8126821b)))) (q (q (q (w 0x1e2c6ae80e70f1e 0x140b8806d01b6 0x1e54069831b0322 0x38c01c878d004a) (w 0x7ac7fc40db9202 0xe40c880050f1e 0x11342d140e781b6 0x25342e08c290c2e)) (q (w 0xc6c06d80e71d5a 0x3c5c01c8191000a 0xe405c80048073 0xe63c4800581c6) (w 0x36e09e85d30311 0x294403d84b114ad 0x38c06d800d120e 0x89400640db8096))) (q (q (w 0x13419b40e7a1a6 0x240401c804d81b6 0x17045f98afc821b 0x391208dc44706a6) (w 0x382c0c6412799f2 0x38c03f80e70506 0x5c6218850e82ab 0x2c0a083ef151d)) (q (w 0x12fc2be88d682ff 0xb5c0458712830f 0xbcc045c47d0202 0x1ee470480c7149a) (w 0x230c0c381270203 0x1ce435c86f90e52 0x38c72f87410e6e 0x13bc0c0879f097e))))) (q (q (q (q (w 0x2e540a084f4836f 0x2d1c516800d1c5e 0x2f620edcd93061e 0x76c0e68c6700be) (w 0x61c08084bf19f2 0x1ae437c87291186 0x397c3a087370e72 0x6dc25f84ef01c6)) (q (w 0x35c476880e480bf 0x12fc02f882110f6 0xe43c98ca30f2a 0x15f202fc10d135a) (w 0xe8c3298953075e 0x16246518795097e 0x17c47488eb0876 0x1e8c08689ad0f26))) (q (q (w 0x254c2be873680bf 0x328c3ca84bf21ca 0x4324277843b0b12 0x17c4a68f9b201a) (w 0x1e644d6810d0f26 0x17e4d691211e2e 0x386201bc0370509 0xa547128941050e)) (q (w 0xde2e080370252 0x40640689771fed 0x26b402f80371ff5 0x14821405f821a) (w 0x29ec45a8336830f 0x242402f810d030e 0x17e071878d00be 0xfa403f8371158d)))) (q (q (q (w 0x31c78a8a2480ff 0x348a086c7b10022 0x295a002c05f000a 0x43443bf839d0306) (w 0x1ca43c283e9018e 0x419a0c1c5530e6e 0x19ec43488eb11a6 0x17c3cf878f0306)) (q (w 0x328c71f87952242 0x60e00289ad0072 0x31c1ce828f0f15 0x1e1457e807f0b12) (w 0x10c448087a31ec2 0x61e2df800c80ff 0x1e6c5b3807f0f3d 0x328c3ca81830862))) (q (q (w 0x26b400280392242 0x392002c9ad1f8e 0x22c512407f8746 0x1ee443f82f3018e) (w 0x230c0a4807f1c12 0x1ce435c86f90e52 0x38fc2a987410e6e 0x19ec651808b8f2a)) (q (w 0x3b440d680e30f1e 0x26b4002805f0072 0x1e644d691211e2e 0x4145c0400587ae) (w 0x3d9c7248dd91c9e 0x8fc0cf828306c6 0x237c0b9906681cb 0x433c39c85871186))))))) (q (q (q (q (q (q (w 0x14341c1854f1bb2 0x2c3c5338e251c7e 0x84c072856d052a 0xe40d68005008e) (w 0x712072cffb00be 0x389428686190cea 0x2c7c0e6894117c2 0x17c0d680470426)) (q (w 0xe400280e52242 0x39607291210f76 0x2ffa082c0c70159 0x19e474c80ad1946) (w 0x141098f912082 0xe40d481ad01ca 0x1e64072881f00be 0x3ab42928050800b))) (q (q (w 0x38c30880390362 0x140202fcca300a3 0x124c57784890242 0x9f41558b2b0736) (w 0x15745768925027a 0x6c40718525060a 0xe4028805f1202 0x17e031818a80a3)) (q (w 0x309c75c893d19a1 0x156c2cc84de81cb 0x526224845b15ae 0x1e2a0b9c1e90f15) (w 0x944042418383c2 0x2061288080810b 0xa220cfc2510459 0x8843c541a984a2)))) (q (q (q (w 0x1ce039878a836f 0x28220e2c1e30f15 0x2a243c541db84a2 0x78e545878a83c3) (w 0x1e2a0f4c2510e69 0x27ac3c541eb937a 0x3ee07d878a83db 0x1e2a101cd910f15)) (q (w 0x36d43c542219bf6 0x91e67a878a845b 0x1e2a12fcdb30f15 0x26fc3c5426f9456) (w 0xa1674d878a8507 0x1e2a144cced0f15 0x3bac3c542ab9b6e 0xae61288cc4855f))) (q (q (w 0x1e2a17cc9370f15 0x94411f43059342 0xc26350878a847f 0x1e2a187c8490f15) (w 0x3d5c3c54325912e 0xcb61288a1e8657 0x312a1a9c2511179 0x3d2c3c5436184a2)) (q (w 0xb86170878a86c7 0x1e2a1b4c2511d09 0x34743c5436d99be 0xe062e2878a86e3) (w 0x1e2a1c1cdc90f15 0x1b543c5439390e6 0xebe49a878a8733 0x1e2a1dccaf90f15))))) (q (q (q (q (w 0x38043c543bda18e 0xf3e817878a879b 0x1e021eac45d0f15 0x340c3c543f584a2) (w 0x1026667878a87ff 0x1e2a207cbc50f15 0x437c3c54413a1da 0x108687f878a882b)) (q (w 0x1e2a215ce0d0f15 0x3c7c3c5442f9bba 0x11062b9878a887b 0x1e2a221ca290f15) (w 0x9447c344478e7e 0x116e1288ad08897 0x1e2a22ecfd90f15 0x1b843c5445f95aa))) (q (q (w 0x120e65e878a88cf 0x1e2a132c2650f15 0x2c6c3c5448591ea 0x12365f4878a8917) (w 0x7da24acb2f0f15 0x9442c641f784a2 0x7660ec878a8957 0x1e2a258c64f0f15)) (q (w 0x1a2c3c54225844a 0x1e603c878a897b 0x1e2a0d1c1a30f15 0xfb43c540c18182) (w 0x1116222878a87db 0x3a210dc21b0f15 0x1cac3c540e984a2 0x132e774878a898f)))) (q (q (q (w 0x1e2a266cd8f0f15 0x6043c541238246 0x98e131878a8303 0x1e2a095c12b0f15) (w 0x9441c84127824e 0x39e073878a84a3 0x1e2a139c2730f15 0x5543c5426784ce)) (q (w 0xe46012879482ab 0x2ac2133ce3704cd 0x64467c838d09da 0x1d603a8e9c89a3) (w 0x140c880db1201 0x14c416340db8072 0x49c163c191081a 0x1448081810322))) (q (q (w 0x9ac71841278072 0x3740c684d100c6 0x364c1c88793001a 0x9ac7e944d38322) (w 0x5040c584d100c6 0xe440c880e309a6 0xe40028ed1058e 0x24043cd812701b6)) (q (w 0xa1c5a840db9ff6 0xa5471282411282 0x184401b8155047e 0x14012819101c6) (w 0x3201bc0db0072 0xdc7fd40db9cea 0x49e5518188806f 0x5a01bcf17006d)))))) (q (q (q (q (q (w 0x320a0ca7b116a 0x64465481558406 0x140c8804c8483 0xe440c881410072) (w 0x242401b8039000a 0x62a002c31b006e 0x940c881890ef6 0x38c002878c806f)) (q (w 0xe67fd8051000b 0xe2026ca391f39 0x38c05c8f170636 0x12f40064005800a) (w 0x1403b87888073 0x24423d8c2080a3 0x24e472f854b0722 0x1dbc3bb87830e52))) (q (q (w 0x1e4203bc5890cba 0x9ac7cb4091800a 0x46c75640b9839e 0x2ed465188168283) (w 0x1416986d91026 0x34f41834287904a 0x1ca461142c787d2 0x295c39b8a77073a)) (q (w 0x12fc1f4832720e6 0x26b465187951202 0x13463cc80511556 0x6440738203059d) (w 0x24402882d309a2 0x12fc5da88ea89a3 0x24e46518795064e 0x1e7c17788fd0e0a)))) (q (q (q (w 0xc9e2688091135a 0x208c357831d1209 0x21c46a488af04ea 0x24417782d3064e) (w 0xb1c480431d89a2 0x1e8c028831d000a 0x244c05c837e858f 0x1de419187070df2)) (q (w 0x1e5425f901d16fa 0x7d205cc2ef1946 0x3b440fac13d08e2 0x2e4031803504c6) (w 0xa8c3ea40b98b12 0x22c1ec8fa90e82 0x14416989ad1946 0xb1c421843b0cf6))) (q (q (w 0x2f8c0fa800c8117 0x210c21d808b00c6 0x244177878f0172 0xb1c1698225135a) (w 0x1e7c3cc890100a2 0x346c989008117 0x2e60c882cf0406 0x7d606b8b3d0311)) (q (w 0x89404580b90121 0x22e3d1805105a6 0x328c41584bf00fd 0x20c44178ea31052) (w 0x34ca03fc0051026 0x75c14388f90652 0x23f437f88cd04ea 0x10ec65183d88173))))) (q (q (q (q (w 0x1c1449c80b91086 0x22c16389ad11fa 0x26b403f82ef0f3e 0x2e44384263858e) (w 0x1fc177826310da 0x1fe04582c7135a 0x1c8439986c11891 0x1d443a783fb0df2)) (q (w 0x276433d804500de 0x16240eb871d090e 0x20d4751882914d6 0x144098831105e) (w 0x1be1918912808b 0x1c1c37c88151d22 0x407447387790746 0x12fc177858903ae))) (q (q (w 0xe44022879b0f3e 0xb1c045807f004a 0x12e45e040b98b4a 0x33406a806907f6) (w 0xa3c7fe8e7711ce 0x210445782750746 0x2e443688711a92 0x941c8804505de)) (q (w 0xb1c2d282d300fe 0x4392022c7a30116 0x1e64034c4bf01c2 0xbbc1d387051272) (w 0x328c3ca85c10122 0x3203fc9ad008a 0xb3c10190191346 0x364c01a408b8322)))) (q (q (q (w 0x22c48282cf2226 0x1403f81910122 0x1e8c1698051044a 0x2e67d188408117) (w 0x3e8a06ac22911bd 0x9ac3ca8f790ea2 0x212c46f82511946 0x1fc412887f01aa)) (q (w 0x8fc2b289ad0122 0x240203fc0450116 0x35602289ad0452 0x1dbc1bc85570cb5) (w 0x3e8c3a888a30e0e 0xbbc1c8826b0f26 0x4941d188e681c3 0x3846ec82510b0e))) (q (q (w 0xbbc25f879b03ae 0x38611f85650722 0x1c1c37c806f06f1 0x3e8c128875104d6) (w 0x21b46a48841120a 0xbbc06a80e11036 0x8fc2b289ad05a6 0x1fc1c880450116)) (q (w 0x1167fd87a30122 0x33423e874508c5 0x1294250865b0ace 0x23bc397876f1f46) (w 0x1be37a86f712da 0x1fe0c8909321f9 0x6ac0728595223d 0xf2c2a2408ba152))))))))) (q (q (q (q (q (q (q (q (w 0x24bc2af8b831bfe 0x104448040cd8892 0x3fdc26286f081ab 0x41cc3da88e281c3) (w 0x2df2072c5251e7a 0x419c2c48125898a 0x19d480080e511d2 0x295c5e980ae81cb)) (q (w 0x23ac3dc8f8d0a4a 0x19d4651879501ca 0x3545988aab0f1e 0x244177804500a2) (w 0x1a5c1a18280815f 0x2f4c0aa8493056e 0x24942ae813d096a 0xbbc112852515da))) (q (q (w 0x328c48082d30f2a 0x244057878f0cea 0x1402072c051008a 0x11645468b8d0b5e) (w 0x38245f184cd0926 0x12d4394800d02aa 0x24942ae86ff027a 0x27542928f8115da)) (q (w 0x1e5407288eb1086 0x8943c786751946 0x11402880d505a6 0xa02072c0af0122) (w 0x2f4a09ec5252002 0x4f43de82b7098a 0x49209ec2ef0a4a 0x1f448338589068a)))) (q (q (q (w 0x1e3c33d813d11d2 0x328c3ca879b05de 0x3940d7878f0cea 0x14406a8091015e) (w 0x2ec477340af808a 0x54021808f1042 0x2c0c12b82d90652 0x25b446681d711f2)) (q (w 0xbbc1bf86ff1146 0x23f438385f4802b 0x52021c2dd0b12 0x16940eb80431576) (w 0x2bc3cd809105de 0x419c2628366802b 0x113442c8bb7125a 0x3ab436b8b350c2e))) (q (q (w 0x542e0808b0446 0x14402282d3000a 0x10e1d180e0802b 0x48200ac0151ff5) (w 0x1a5c5888501057e 0xe6c24984890c2e 0x1574576827d21ee 0x240400285250822)) (q (w 0x544d680250322 0x1e8c7fd804500a2 0x56887800c800b 0x11603f84e30ee5) (w 0x15a002cf170009 0x1461f484ad179e 0x1d94283806302c5 0x160a03fc3e91cde))))) (q (q (q (q (w 0x45403f408b88b2 0x2ac3d2408f96be 0xf747bf8d568123 0x1c242e0892717ba) (w 0x24ec03440af8252 0x31c0a840d5874e 0x3961f48a8e81c3 0x1e52002c31b0009)) (q (w 0x7d4746412186ca 0x11d2092c191006a 0x1d1c0b4848f0162 0x141eb40b18a62) (w 0x2b9429d908e800b 0x4f6012819116ca 0x556108826d11f1 0x1e320b1c1990f11))) (q (q (w 0x39444fa4005800a 0x263c040907282d3 0x2aa02bc04b00ae 0x2722040c4190b26) (w 0x1540424199992a 0x4bc5798f110a0e 0x350a097c1ab0a4e 0x2e3c3f641ab810a)) (q (w 0x161c44241f59e16 0x88e08587a48423 0x164d685810009 0x13f4076423f8642) (w 0x302465c80a501db 0x27c46440a5800a 0x1d9c5358fef0d92 0x2d045ac8fe30992)))) (q (q (q (w 0x1f2c83e8829192e 0x20e441787fd032a 0xfa405288350fca 0x16ec2de8e1b07ba) (w 0x3e542b683bd0906 0x328c01d4251800a 0xa063c88263800a 0x117c1d583ef0fb5)) (q (w 0x261c7ce82af0306 0x3e540598ac1039a 0xa043c88287800a 0x2eb2128d11504a2) (w 0x3cbc2ed861f0c3a 0x1c0c46189e71d86 0x21040b785890e02 0x16f481188471096))) (q (q (w 0xa06002856d077a 0x1e0c3ca809f1b0d 0x2d045ac875d0746 0x187421a428f8b12) (w 0x230c464841d1d86 0x1c0404f86bf0f06 0x4dc0b787950dfe 0x20143f687d30d8e)) (q (w 0x141ba8195051e 0xfa43cf82810f46 0xef42de85bb07ba 0x15b42418e1b032a) (w 0x1412883751f2a 0x6000816e8503 0x210c43687d505de 0x1e7c140880710fe)))))) (q (q (q (q (q (w 0x19fc70d83e9032a 0x13bc2b684830b76 0x9441ba8f950b4a 0x18ac00a4281800a) (w 0x3e5423383e904e6 0x328c41e4015800a 0x198c3ff87e7026e 0xa3e002801506ea)) (q (w 0x1e3417780010f0d 0x1e8c00285a509de 0x1e7c7ca8e1b0cfe 0x6541478799000a) (w 0x9441ba8f951c36 0x2042000c0050502 0x3cbc12e88890d0a 0x228c4f389390aea))) (q (q (w 0x1bfc38187050d7e 0x6541be879f0f32 0xd0c20a813904d6 0x180c3ca83390682) (w 0x424185651946 0xdd47ca8281002a 0x1e7a000c00504a2 0x10ec38d416582ca)) (q (w 0x9ac0b2886d1086 0x3e741ee83e900c6 0x11142dd85bd214a 0x1e7c7ca856d077a) (w 0x42c080050002 0x15b42c080148003 0x5600283e90386 0x20c444489cf171d)))) (q (q (q (w 0x1ff441a87e5105e 0x1f9a0b2c0051052 0x70e00287ff1112 0x3b600280ed1469) (w 0x3b468280a90625 0x37bc0bc40ed800a 0x70c20d83a31dda 0xdf437f86bf0f06)) (q (w 0xd0c20a811504d6 0x59407683390682 0x2940ca863f0f2a 0x120c2dd8e1b07ba) (w 0x47ca856d077a 0x20b2c005002a 0x432081651f8e 0x1d1c3938c768003))) (q (q (w 0xd7c7ad8c0f0a62 0x120b2c0050272 0x126400241c399b2 0x3ec56f8a0484a3) (w 0xa060028cd70682 0x12147c29f0009 0xd3c002429f9f6a 0xade1ac80048547)) (q (w 0x1215fc3570009 0x89c002421f843e 0xb1e7ca8004844f 0x12167c5cb0009) (w 0x5140024147828e 0x4e609c8004828b 0x120a1c1430009 0xcd4002413f827e))))) (q (q (q (q (w 0xb76198800485a7 0x1209ac1350009 0x4ec002412d825a 0x4c609880048277) (w 0x12189c3390009 0xcfc002431b867a 0xc8619d8004863b 0x12191c35f0009)) (q (w 0x8fc10b43278682 0xa9e1538004842f 0x12194cdd30009 0xd5400241b7836e) (w 0xcd61a880048663 0x12154c2a90009 0xcbc00242a5854a 0x87610e8004865f))) (q (q (w 0x1219cc35d0009 0xccc002433b86b6 0xcf64d280048667 0x1219fc23f129d) (w 0x2bec0024341936e 0xd3e5758004868b 0x121a8cc010009 0x309400243558c56)) (q (w 0xd6661f800486af 0x121adcc430009 0x7ac002435d8c5a 0xd7e31d800483d7) (w 0x121bcc3850009 0x2dc400243859a0a 0x3ee07d800487af 0x121fdcc090009)))) (q (q (q (w 0x3874002441b9bc6 0x8861108004886b 0x12226c23f1b99 0x195c00244639b46) (w 0x91e123800488eb 0x12243c6610009 0x3e940024489a14a 0x124e70f8004891f)) (q (w 0x1224cce1b0009 0x286400244a19a4e 0x105e20b8004895b 0x12264cc510009) (w 0x3aa400244d19d96 0x13566d4800489a7 0x1226bc23f1e45 0x3bdc00244df9df6))) (q (q (w 0xaae155800489c7 0x12272ccb90009 0x1bf400242af855e 0xd3611f834c89db) (w 0x1227acc7f0009 0x8fc58b45039862 0x14464a580048a1f 0x12289ca430009)) (q (w 0x215400245159db6 0xc3e18780048a53 0x12295c7150009 0xc9400241038206) (w 0x14d67c78004864b 0x12195c32b0009 0x3ce400245379e9a 0xcb619680048a73))))))) (q (q (q (q (q (q (w 0x121a9c3530009 0x3b2400242e185c2 0x14fe84480048a7b 0x122a0c90f0009) (w 0x34e400245439236 0xdb61b680048a8b 0x12200c4010009 0x2adc00243ab8756)) (q (w 0x155652380048a97 0x121c0c3810009 0x3b3400243838706 0x157646c80048aaf) (w 0x122b0ccfd0009 0x259400245698d96 0xe661cc80048adf 0x121dcc3b90009))) (q (q (w 0x27cc00242df85be 0xef61de80048ae7 0x121e6c3cd0009 0xf54002457ba202) (w 0x15f6591800487ab 0x121fac3f50009 0x2cc002416f82de 0x163650b80048167)) (q (w 0x122c7cc990009 0x8fc582440f881e 0x166656280048b2f 0x122d0ccd30009) (w 0x371400245a9981e 0x104e20980048b5b 0x1220ac4150009 0x10ac00244218842)))) (q (q (q (w 0x16ce51a80048857 0x122e1c23f0d49 0x35fc00244e189c2 0xc3618680048b8b) (w 0x122e3cb1d0009 0x8fc14e43a5874a 0x172e8708004853b 0x122e7ca530009)) (q (w 0x29f400245dba1aa 0x110622080048bdb 0x122f9d1070009 0xefc00245f58d7a) (w 0x17ee54e8004877f 0x12223c4470009 0x2af40024605979a 0x182e56080048c13))) (q (q (w 0x12309c9ab0009 0x119c002445f88be 0x120e241800488cf 0x12132c2650009) (w 0xbf400246178c42 0x1216242800485fb 0x1230cceb30009 0xec002461ba156)) (q (w 0x122e24580048077 0x1212dc25b0009 0x1094002461d99ae 0x187e75e8004884b) (w 0x12310caa70009 0x12ac00243018602 0x18ae4d980048957 0x12316cbe50009))))) (q (q (q (q (w 0x12c400241d983b2 0x139e27380048963 0x1227cc4f90009 0x2664002407980f2) (w 0x26e04d80048c5f 0x12319cbaf0009 0x30400241a38346 0xf0e1e180048183)) (q (w 0x121f6c3ed0009 0x313c0024445888a 0x11e623c80048c6b 0x12254c4a90009) (w 0x26c4002463794f2 0x7be0f780048c77 0x12322cf5b0009 0x2224002414f829e))) (q (q (w 0x194649880048c9f 0x12009c0130009 0x4dc002412b8256 0x7611f801c800b) (w 0x23da020c23f0081 0x4de19186450a62 0x123c11fc1e30399 0x18c32bc61d0ca7)) (q (w 0x19865af8c7d022a 0x1a6a332c0011f21 0x258c3a38e630c1a 0x4e419185a90a62) (w 0x23cc04b80f68a63 0x6fc1cb83ad0066 0x328c10282070c86 0x443c21e818312c6)))) (q (q (q (w 0xcdc00681cd05a6 0x98c298825b0be6 0x6dc19486650002 0xc947d8843c8067) (w 0x4e4083852b0c12 0xb3c23885ce812f 0x261c21e80f78c56 0x6dc1948609039a)) (q (w 0x20447a187c6840b 0xbbc41d4397901e 0x20cc05384718cd6 0x12fc28281e70a1a) (w 0x328c3ca860f01a6 0xb4c21e820504d6 0xcdc7e7800d039a 0x17cc5a5886f0fe2))) (q (q (w 0x42b5803304b6 0x3f1c0db83290cca 0x18346fb40338cca 0xcdc169832f140a) (w 0x19940db80330652 0x5d45a1452b8002 0x1fc47e783f7097e 0x2d2c441886f108a)) (q (w 0xcc65187950a56 0x19947e380010cca 0x92428a86988067 0x9cc11f8e870672) (w 0x17cc19b82cf221e 0xcc33280010932 0x13041ef41758096 0xf4433080d30776)))))) (q (q (q (q (q (w 0x4e465181bf0f2a 0x10b424780b308ae 0xc4016823f21ae 0x1fc40068443221e) (w 0x96c2f98b4b10de 0x1994000804b02ea 0x1994651402d8066 0x2e3c5ef858282eb)) (q (w 0xc2c286887f0746 0x25f438f873704ba 0x1b1435f87690cc6 0x34c5af8f9f0d86) (w 0x16241d183c684bb 0x201c3ff88091322 0xc2e3ca880b101e 0x39cc35684bf00ed))) (q (q (w 0x1fcc3f387ef0fee 0x3a8c5358b3a80ef 0x1dfc5d983dd1052 0x1e8c18d84bf0686) (w 0x1dc12e80d3022a 0xcdc14984ef0616 0x45418d425d8f2a 0x34c5d991090686)) (q (w 0x1fb443a882f0d8e 0xcdc149825d100a 0x5d401d8fc70f2a 0xb401986650002) (w 0x1262016c0012076 0x9401d90fd0a62 0x369c04b90528067 0xb4019886f0fe2)))) (q (q (q (w 0x43f2019c0010cca 0x25e012803b02ca 0xcc04b80012075 0x19ac7344033805a) (w 0x1e74012803b0386 0xb400080330816 0xcc133840a8067 0x600090f5005a)) (q (w 0x212a016d08b0879 0x12fc3fb887f1b2a 0xce3ca8df31322 0x292c54d8b9d0735) (w 0xb1c19b4097a21e 0x9761638f9082eb 0xc94016860f1409 0xb4c197825d059e))) (q (q (w 0x416381b702ea 0x5d61e68edc805b 0x1a3c2d942678ada 0x99c000430b829e) (w 0x1ff45af87e484cf 0xc9638386c906fa 0x1fb43638005105d 0xc943a08fab100a)) (q (w 0x422c2818ca30f2a 0x4e420a826b1472 0xc4c1938343022a 0x1344300853e878f) (w 0x427c0c1845f1c5e 0xaa470781cd1f3a 0x76413383c7053e 0x131a133c02d0002))))) (q (q (q (q (w 0x8fc28583630846 0xc9c0548e0f039a 0x7642d982810c3a 0xf4615b81cc878f) (w 0xf5a1efc2671f21 0x60c00680550c1e 0x383c0e68f9d1d0e 0xf7c19b829f0552)) (q (w 0x40ec802d04ce 0x99e1cc840a805b 0x102a1ebc1910002 0xb40c883d70182) (w 0xb1c185402d8002 0x3f1c539817487af 0x10b20bac02d0002 0x25c525910b1aaa))) (q (q (w 0x258c13b8ceb215e 0x3e4204bc63f0426 0xb60168fc702ea 0x1504215856d0889) (w 0xb8a0bac2c70756 0x105c006861b21de 0x1324189850306e6 0x51c0a282af1bc2)) (q (w 0xb1c17c855702ea 0x40bad0f501c6 0xc44fa4001805a 0x84e0008eac805b) (w 0x102a13bc2c71fad 0x413b43df84c6 0xce40c181cc84ef 0x187418d800d0886)))) (q (q (q (w 0x84c233827706f2 0x10560008fd68307 0x108e7eb86030881 0x40e683270306) (w 0x9dc18d83390c3a 0x41c82941838426 0x41638f8284ef 0x443c329442b8306)) (q (w 0x10f61bc861d001a 0x7344c385370f0d 0x115e3018482888b 0xc9c0c180011f06) (w 0xcda0c1c2130856 0x60c16382d385a6 0x150c2ed82208857 0x443c01642218662))) (q (q (w 0xc4c1c282cf0886 0x3ab41318f8a805b 0x73430185ac891f 0x1a1c1918313053e) (w 0x5ec03181ef0afa 0x8dc0ff44c1822a 0x29720ffc3130646 0x9ac2168431121a)) (q (w 0x110c84f910f0062 0x1cdc0ff82a9059e 0x119c36286bf13ce 0x13043c440318f46) (w 0xbbc6b940318062 0x12fc1a18d5f16fa 0x162430187950626 0xc42418d6d1946)))))))) (q (q (q (q (q (q (q (w 0x3ab421587a30f3e 0xc60008183091e 0xb40ffc2dd066d 0x60c0008ead0062) (w 0xbea018c42b08ce 0x102a11bd10f0a22 0xb6000802d04ee 0x67413bc2651abd)) (q (w 0xb41ef8d85046e 0x119c21580311d5a 0x91a016c1830002 0x3e2470a403194aa) (w 0x8de3278366833b 0x3e0434e8e151051 0xfc2154c3430646 0x7ac34d80590656))) (q (q (w 0x9ac2e88f2f0b7a 0x1cdc154857b0626 0x1b1435f89e70dfe 0x98c01882c7046e) (w 0x9ac2bd40598f1a 0x16241b786af0686 0x1fbc73986ad0fca 0x169402c87e10fce)) (q (w 0x1e8c131879f0cfe 0x2aa439b812080b3 0x5ec09586bf1946 0x9940e68063130e) (w 0xb1c08a860b0302 0xbbc39b819c8243 0x2d7c00286bf0cc6 0x4846af8ca30f2a)))) (q (q (q (w 0x1646b28d851ae6 0xb40c181150002 0xb60008fd70426 0x66c305844515b5) (w 0x3f5c6c282c70302 0x65c205803b1d5a 0xb6000802d004a 0x1e6202ccb0f0905)) (q (w 0x3ab47e3402d805a 0xc407d82468243 0x65e00081208307 0x186c288402d805a) (w 0x18c0a7419b9d42 0x5e60bc817d022a 0x3f1c128856d0905 0x8fc099906482fb))) (q (q (w 0x17041ea8561039a 0x10c40bb419d858e 0x17c40318aa9200a 0x9941b1812b1946) (w 0xd9a0f5c2c71472 0x1641682ef000a 0x7640ce880303d6 0xb1c233843d022a)) (q (w 0x10c4069817683d7 0x17c40318aa90f2a 0x9941b1812b1946 0x7ca095c2c71472) (w 0x2044095883b1946 0x10f40f581150cda 0x7640ce84671d5a 0xb1c3d18001005a))))) (q (q (q (q (w 0x359c00081210f12 0x401681d9033a 0x4ac0c882668257 0x197c1d5412b805a) (w 0xf542b686030542 0x5de1638a610b82 0xeaa0c1c56d0305 0xa422086030772)) (q (w 0x28e402682651e06 0x1360c18177058e 0xd1c7a08ff10a9d 0x5e40338b45207a) (w 0x1bfc38286bf1272 0x225441d82ef02de 0x19e408886b109a 0x19b4401800510d1))) (q (q (w 0x60c0bb8d8500ce 0x4016812b009a 0x60c7e381771ace 0x102c01680010256) (w 0xb4000812b009a 0x110c4b68f3e800b 0xc4c1c286ff0526 0x1052016c2ef0206)) (q (w 0x74c06f4005800a 0x91c00380de80cf 0x482740df80ce 0x14000856d01be) (w 0x1487a80050b02 0x13e43084001832e 0x5a206fc001000b 0x2aac23381ed1752)))) (q (q (q (w 0x2f8c0a7412b89f2 0x21ba0cbc22508be 0x70475f874703ce 0x269c217826b1c7e) (w 0x843c885cf059e 0xebc1418205017e 0x13e43ca804b087a 0x37c0a181970ad6)) (q (w 0xe0c50241d38002 0x50c19b85f30c1e 0x37c0a1819703d7 0xd20e9c1d30002) (w 0x6441d7818b14f6 0x40a1819703a6 0xbbc0b7403581be 0x29740ec819c82df))) (q (q (w 0x111c14484310346 0x5bc13b82251556 0x1d0439d870713ce 0x1e3401a84f90f9e) (w 0x65c09d909f04d6 0x10dc6d287a301be 0xb1c117861b03c6 0x2aac22382890862)) (q (w 0x11e20b7c001044a 0x418433f8503005a 0x1e8c0f1816f10be 0x1e3401a84f91556) (w 0x1a6a016c2c70002 0x7342e48f75211a 0x140c189829f0ba2 0xbbc383810282df)))))) (q (q (q (q (q (w 0x3fd48718d5f0e82 0x145c1328d67058e 0x345f1857d02de 0x4ec84f802d0062) (w 0xb1c1128197025a 0x427c87950f1a 0x3fda016c03501be 0xd47eb4103853a)) (q (w 0xc04226402d805a 0xbfc0c5820303a7 0x6440d1861f024a 0x37c0cb8f82824b) (w 0x40168125006a 0x4ac30d80e681bf 0x4fc09d824081cf 0x401680df025a))) (q (q (w 0x2aac073818c81bf 0x49406f8d6681cf 0xb60008035005a 0x104c0ba803f0f31) (w 0x413a01ac02d0002 0x18d2033c58100ce 0x53c1d58be300e6 0x19c17090f480e7)) (q (w 0xb60168001006a 0x542b583ed1f8d 0x11542034035805a 0x1a440b085470baa) (w 0x28428281cd0312 0x16cc56f8381077a 0xdb430e856d0fea 0x13e416381970756)))) (q (q (q (w 0x60008143005a 0xd40008ad30059 0xd609b84988003 0x53c0f6802f02d1) (w 0x13e455584670506 0xbc0c18196805f 0x4090802c80cf 0x28606389748003)) (q (w 0x601686410001 0x2812016c56d07d9 0x37e163862b08de 0x37c1408083029d) (w 0x20e016861101f6 0x37e29284fb0a0d 0x20c004825d0b65 0x25ac650839a8107))) (q (q (w 0x1484234850481f7 0x3cf488780fa8243 0x10f42b58ca301ee 0x4090804b002a) (w 0x1344300830881f7 0x120c2f284e6824b 0x3ec41228e0f090a 0x49422f80291f3a)) (q (w 0xeac1b6861d07c2 0x49600082c7029e 0x2d2a07bc1b701ed 0x73c3d983f71a8e) (w 0x3ec40e682611dea 0x328c3ca80fb069e 0xf8422c82930c3a 0x4942b580f7064e))))) (q (q (q (q (w 0x1e42095c0010106 0xefc0da87b31766 0x328c09583710f1a 0xf8414987a30686) (w 0x4942b580f7064e 0x4ae00080830962 0x18c3f883f701f9 0x328c3ca84590256)) (q (w 0x3dc19383e101f6 0x404181250ad6 0x142c02a865681fb 0x3dc1bc800d01fa) (w 0x3de04181250ad6 0x14941ae832f066d 0x3dc003903b140a 0x404180fb024a))) (q (q (w 0x3f4307832681fb 0x49407b8007140a 0x1842041c08301f6 0x3de348855b145e) (w 0x383c07ec3631ed9 0x187409980f70906 0x53c1b685bb077a 0x4ae2b682c70306)) (q (w 0x3ec40b4c2a316a9 0xab415e838882eb 0x18740e6418d9176 0x6d60418eac8347) (w 0x6de16380831fad 0x10f20f6c29f09c5 0x734301844114b6 0xc6c193861d0672)))) (q (q (q (w 0xc9c0418457029e 0x10f20f9c1b5036e 0x7cc7eb420388ce 0x108c78141f38106) (w 0xc9c10181f31c1e 0x20c0da81b70c3a 0x443c1da842c8107 0x38bc01384b2836b)) (q (w 0x114414883c90afa 0x29430887190ab6 0x16ec00a8001079a 0x15b41de82491ab2) (w 0x184444d855a814b 0x294241848d0bce 0xef415784fd09fe 0x5142b680010b76))) (q (q (w 0x6de137823e814b 0x3e420f9c2a30399 0x29612e8083014a 0x80e0f182910841) (w 0x3dc2ad853b0a89 0x184451782030266 0x16ec24182210916 0x12ca07bc56d077a)) (q (w 0x191c0ad84271d42 0x6d444d8959045e 0x112424686111cb6 0x16ec6ac83bd01ee) (w 0x3de233856d0002 0x3e72052c0a51d59 0x1972099c2070402 0x42743d78157098a))))))) (q (w 0x93c41885890266 0x52c750822d0132 0xadc1918339039a 0x5423380830686) (w 0xb1c79982630f46 0x2940008ca30f2a 0x1afc37f86c31186 0x2b7)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15436873774),(2,9150620988540462194734),(8,9150512885651294593079),(9,708172730073229160141054795798),(10,1058472370967797806),(11,15704932439),(12,11843354666614263267366),(13,130868618266211813188427790),(14,6287829258592844106737360927113231),(16,14161666199),(18,1761313),(22,126457729671214),(23,69521278340602504005500974),(24,8670987648019868114990),(25,56829527426906984994210541569772888146),(26,139102919442589),(27,6715330999843625779233),(28,8523161461411439263790),(29,16980295873),(31,9150666050926625734753),(32,1072090532207275337998464704534),(33,299612925378793142670347132953),(34,9335174021312192692257),(35,139104395567159),(36,3724368744993824620565539639617852106329964558),(37,14698537099),(38,596758131813939823853203537966),(39,13624508557),(40,9298240006267967594703),(43,76473229046742067241336879),(44,1135039063265042478),(46,12987503189936136970272),(47,87971601793039),(48,11474816119501614219289),(51,71032878386518155404197934),(52,7140004938915411448747889822990368),(54,71032878418063697452327072),(55,28409287425890310251487321304264585782441577734191),(57,1058446528417579054),(58,8671005660219421483147),(59,2765619113909524901094024535586399611855233054),(60,1040426082593824814),(62,623996742093032377857737351310),(63,4766908537162942745316768503562271),(64,9335174030111171854543),(65,74961887138122919160692768),(66,927820147581829167),(67,708186330525489717430808944659),(69,63774047033422727061168154),(71,5801351044659167882822575827714079),(72,9187564045423860482126),(73,76473192180282668304949362),(74,37783396502006834026668083),(75,42041886283445893997305838252357533742),(77,8523359626942741372974),(79,14429347855),(80,26296534901072137126412313),(82,74961887138122916543447072),(83,185597008749640286934885949793137348518734030342193174),(85,9335174030111171772494),(86,579392511970517377058615795734),(87,6774951280544060984141846086803526),(88,5131991912145547659635698408038515),(89,12953428014),(90,59489240974877389944358554225391034390),(91,65289853400927223210492040),(92,7261657297508378042974403312410671),(93,4969747492410194540301355496652940),(96,1085496166010060846),(98,12618117929806504124441),(102,5111781311226158132898731801182364),(103,10551893424771143294983),(104,2535600811265664009480567834206240),(106,344405803104593280469449782231131922817056),(108,1695927),(109,716158662683476102),(111,5132063715993516147978562578890867),(112,1042382087327481035551121268761),(113,1581239),(114,71032472540147878844317811),(115,69521278340602504072650798),(116,7600882804521855770671),(118,626469296813802820954270023795),(121,309521583406471140555536924704),(122,132506319429747),(123,337599158723441150925073328811132157059118),(125,8486488676034577055790),(126,596756620472148312038458081326),(127,86871888822305),(128,36573806464473370882072601),(129,307045703955067151167474892825),(130,579392511970661504891276730393),(131,12953559197),(133,309521583406453126157295681561),(134,4605615709386669192257265234823796636101754935),(137,11437526309087280939033),(141,1139543212648259791),(142,225322014140726817328243908630),(143,72846451614926377840025758),(144,1013430326977052786),(145,1058469619772219438),(146,8671005662964643414062),(147,720663361889706122),(148,9335137998015014060238),(149,5030619483045615038427252411752494),(150,10671595675),(151,8302021234748061622319),(152,10537361555),(153,93469830881326),(154,10537361547),(155,1139531116073803933),(156,14698127515),(157,10671579283),(158,5132063720527209305414868935385121),(159,10671579275),(160,1139543212648161395),(161,14698143899),(162,14698111123),(163,14698111115),(164,623997044324487281515031126223),(166,255032575083620988169172074518),(167,129202952192046),(168,1042382087327481035551121268758),(170,91277847448042775972798509),(171,1116998272919207993),(172,8523409193480704614602),(173,3200501342955303215639637665924392675063480352),(175,1053959973502124056),(177,132504037343265),(178,9335169514414970069149),(179,1013430326574719129),(180,123708011618457),(181,11437499269896189689875),(182,62476170258213150600719049684406378540),(183,42041602295045494516719956951785619570),(184,12987449133545797451801),(185,127004801294382),(186,1013416030909964334),(187,76473450479741194204725294),(188,10552595981365210767382),(190,9187559541825978507310),(191,8670956120620299018355),(192,1058472369222688814),(193,71032878386531351086915630),(194,995413179554685074),(195,8670956117324985417866),(198,7121262966002171396211),(201,864778000343957537),(202,1008911880251736097),(203,71032878224375924099268654),(204,2765619113909524802037965171747737089316610080),(205,71032435394429564788752430),(206,9335137998014476812334),(207,1053936882281431087),(208,34759827421229969580310534),(209,94569409872026),(212,864788446778294319),(213,62266431934641392602628143),(219,7637762789018090749998),(222,134702389682331),(225,120409476645021),(226,127004935774254),(232,86743637538542289527496718),(233,8265006123571911639073),(236,1085493966248714286),(237,864792845160382511),(238,98531328466168114862940166),(239,100616656707630),(240,103915459821614),(241,93469830922286),(243,794823699591872109683300106262),(244,111228887008326351158304815),(245,8634062628074833199150),(246,139100368879730),(247,8671005642622873157678),(249,106115557064872),(250,6774879452513997074818643173916719),(251,557137702810698346883380871215),(252,8302021240248908120221),(253,4132543599405718667321),(254,936857584747798543),(255,15705022619),(261,1139534415481421978),(262,51512615428902368443526764086327394335),(264,13577853039093062574127),(266,32340684347767820887670790),(267,1342130966025822218),(268,9335156015710917484658),(269,8671005642625155178542),(270,11611234443),(271,15772000427),(273,623958353384939715981673234457),(274,8671005642624014049326),(275,15771984011),(276,76473450479741194271842418),(277,1085491219147604110),(278,101716235460654),(282,91277921235013572783104045),(284,9335115471219240435867),(285,932344090925940851),(286,7464233779847732975262144062267449),(291,8670987648019867975726),(293,26296165943667166837727258),(296,16980582593),(297,11142342363015744405542),(301,1917075),(302,11476557870),(303,833259400894464046),(305,16980123762),(306,9298217485518836449326),(308,26296202859673312393682958),(313,69520872489714884996612142),(316,11806425149669825126432),(317,1139532216457388065),(318,9335110970919221829746),(319,8855450586256848289952),(322,6789226075724130082862),(323,76171182131343340499517486),(324,936862535235395630),(325,57128275416953138807308302),(326,1085491219952558233),(327,12282405043),(330,16443531378),(332,8670956087627433107471),(333,542281209981927381692559122446),(334,849264348114804446112893894681),(335,12148170866),(336,9335115480016474161266),(337,12953559221),(338,12282388627),(339,12282388594),(341,101716369686574),(342,819754100241612915),(343,986385086827159598),(344,5801311425435917693062990772035606),(346,68457675951880885720917222853313921056),(347,16980091061),(348,131953543487535),(351,12685058205),(355,15771983918),(358,616564265563687257995042103411),(359,98415552807026),(360,869293696008683566),(361,15704875163),(366,12685041819),(367,6936800028314544947350),(378,8670983144970063683718),(379,76473708761182573151199346),(380,1085468126920122414),(381,123155906789409),(382,453139555692417297216544383126),(383,1008911880117485601),(385,557138306461838825513752363142),(386,720663361889591342),(387,123158188490785),(389,581894084859219424243769827374),(390,9335174026812435374233),(391,8670793958046955520046),(393,12617924778),(394,9187428918740993122419),(395,9150449855604658192552),(396,626472622171607635956560248947),(397,12617859226),(398,103366039781530),(400,12617924762),(401,16980091037),(402,8782758782368213235033796889542682),(403,11946770586),(404,11611234350),(406,1053940179675463727),(407,12685041835),(408,16980123837),(409,12684976283),(410,12953559213),(411,1917106),(412,16980091053),(413,12684992669),(414,87971601784979),(415,1008910230916923488),(416,10671579270),(418,123705729687699),(421,96718677764131256539545629),(422,4575067278447493840924),(424,129207382007947),(425,8633769856713981050927),(426,120410080436338),(427,129205569691802),(428,139103993299117),(429,139104932823221),(431,1139534965237260402),(432,864788446711185455),(434,871584749913088770774127009824),(435,933974),(436,70730646913613844368941103),(437,76473192180282117944770674),(438,129205233991726),(443,626470204061646431275632189554),(444,93468824330354),(448,1058470168857100334),(449,98966717947950),(450,12617859219),(451,76473450479735144071774322),(456,704545),(457,869287647553724462),(459,7140032177225303954452694742515744),(460,1085496715765874734),(463,3579060206902842753046),(466,1013430877135839391),(467,792358098593123057195991621664),(469,129204562903086),(472,8560329705973458714759),(473,2292169800921724802224006933766158),(475,8671010166567827783815),(477,138554169819160),(478,129758144512046),(479,123709756276893),(480,8302021235847640359001),(481,16980435137),(483,4888640139939753251634003684778030),(485,1058466323519627468),(487,1058470171138678830),(488,139100905898152),(491,71031992780659836284985390),(492,871584749544235018415329902624),(493,128658296512614),(499,2398324453952576544793),(501,4766908537161725260207902129643542),(506,1053962723153567791),(507,9298212981920081043527),(509,139101174317210),(511,1085494515199189038),(512,129204562944139),(513,37480722275694266527842348),(514,1085491219952836761),(516,1040445324785672238),(517,123158188507169),(518,123155772538913),(519,1139539913039519790),(520,123709756268701),(523,12416622762),(525,120409141100703),(527,12322888959833724805134),(528,129204428587054),(530,8080637785668333068403),(538,139101174431920),(539,932338592495231022),(540,1008911879848075288),(545,932338592495321134),(547,8670866018390040985646),(549,76473450479735695975383087),(553,131956429430990),(554,123159598211278),(557,626472622171607629910319718447),(558,579425459663898571157533876270),(560,8670956116774760267930),(561,87421443268750),(563,1035941725963640878),(564,120410819158130),(566,120410953375858),(568,9298023770805703745591),(569,2454456322406842629050850762940448),(570,6936809037711749038195),(571,72543851175597252340236403),(572,1008923972597448768),(577,1135039063265132590),(579,1139547060938580083),(580,129203757498414),(585,139104932954293),(586,1135010470526083118),(588,139102919147677),(590,1585390228163231776),(592,118208238706835),(596,1139534411521564825),(597,66196326422718761686712367),(598,12416622746),(599,569514684466311547505743290383),(603,33853797202363193859080249),(606,1040424983082360878),(608,26127163131461148419295197795624398143139176775711),(612,100617327837352),(613,1040437628204556334),(614,720663361621123118),(615,119311441690777),(616,129207314825355),(617,12617703571),(618,120410080772243),(619,91284894117780385517895718),(620,136904298930380),(621,9335110970919087186035),(622,136903761952921),(623,139104597409985),(624,139100167594141),(625,139100369076378),(626,139101174382762),(627,123709756686493),(628,1117015867454570648),(630,120960977100914),(634,14698111110),(635,436899197472727065),(636,14429708334),(641,16980091048),(644,5030631862445970836595770831593519),(647,4206091864025759563782),(648,10537361542),(649,12684951709),(651,1135030266030686301),(654,9298086840441269624910),(655,37480131907821365445066780),(660,986405975736017011),(662,9335110967620351402099),(665,76472638710391065552306209),(666,9298023803246062305434),(668,12953313437),(670,120960977551517),(672,100616723710066),(673,846776797584769139),(676,255041945144283810672975011862),(677,139104597278913),(678,1008926173499678751),(682,120960977617055),(684,9150296712870456139806),(686,120409141018783),(688,139104060088490),(689,7140034650688970015761707878244384),(692,1058466322848481437),(694,15436898419),(695,1139534415481012383),(697,134704872505458),(698,7261716728910819167369514036420638),(701,129205234171950),(702,129203958825006),(704,1499250),(710,8670789457197181001843),(711,136901815599274),(712,8855256894083166822423),(713,9187564045424532250829),(714,132506251927705),(715,62480652685583583982843168605641965590),(716,129205234032779),(719,1121524413810245804),(720,120410617757855),(721,9150670557827942711496),(723,16926990787607296603275286),(729,819748601005752435),(735,1058466322915647623),(737,4206091864026900660242),(738,132506923581613),(739,120409141166239),(741,53801368292831764477640735),(742,119310904819827),(745,1058466322848080019),(750,7464223873909382567510261274902572),(753,9335137998013872963760),(754,124808731189362),(757,11474419802734741610528),(758,1139510772894089331),(761,1917109),(762,869298092914196594),(763,2373319253934111589753369781477423),(765,1099007516392710258),(768,15235440754),(769,15235178610),(770,139104597278877),(771,16443138162),(772,106115020046450),(773,106115020177522),(774,134704335839346),(775,14161436786),(776,1117019165787865203),(777,139101174382746),(778,1103499570611110003),(779,120409476710557),(780,139104395952301),(781,129202750808110),(782,12148097178),(783,139098959634589),(784,120408470012063),(785,869282149592932502),(786,9335169523761758765171),(787,1139540462795399282),(788,8117553800061971415155),(789,94018043166766),(790,869282699550081138),(791,113810192195723),(792,9335169523761758806131),(793,1058466873409642653),(794,100617327558790),(795,120410953302163),(796,1135043461982617789),(797,120407194779790),(801,9335038901779036323954),(802,139102919409821),(808,139100167577754),(817,9150512907648506642489),(825,1053968771272007719),(827,864753805920100416),(832,37783396393906147640672288),(835,981871590655615111),(836,888878731603387024313852297264),(839,113260302065807),(847,41210611604507597074156980532410581022),(849,9335169523759611019379),(852,224851335921670),(854,9150449851754554531870),(855,34155991687204313848217632),(856,3514655),(857,3547439),(858,3449113),(861,14206428078128464511811598),(863,3383583),(867,9150593972441799458873),(868,3547423),(870,218256548134952),(871,19647258394225192691089440),(872,195166803951656),(878,164380478373928),(882,3481903),(886,1819518576525467666),(892,3547447),(893,76473708689116178658041971),(899,3547457),(900,1085496717980950733),(901,2292130182306663800595177550299156),(902,3318087),(903,307044495029346623428428890164),(904,224306009833544),(907,1013424279059439769),(909,34156139261164601313984526),(911,3481935),(912,3514703),(915,130305953980587),(916,3383639),(919,3514711),(926,3023201),(932,36573843362474465589395478),(933,3449191),(939,1085481323139948679),(943,279803768576640410460558196758),(944,299615645646426766220542205984),(946,1058466323049865370),(948,9150666030035837517881),(949,131954280636463),(953,105563720712225),(959,542278793642921171429886263318),(961,3383631),(976,136352328237113),(985,963870386419859479),(994,105563586494497),(1003,1400686012351053880),(1013,1139543209829310579),(1016,138554169868318),(1018,8670987648570161209459),(1030,93696215596118192817561625),(1041,34154552733070276633559054),(1051,9335137990317962666160),(1058,138554170261582),(1063,299607786041985620508739362830),(1068,76473708761179823500034248),(1070,138554572169328),(1073,995394484165582994),(1074,123708950945945),(1079,138554170409056),(1089,138554573144176),(1090,13577312604388730609711),(1096,108203325476538537428508710),(1103,9150454358654194024600),(1105,3383655),(1106,2941249),(1108,1445673074652561430),(1109,932332544376094859),(1110,26297162157928485549760526),(1111,9150621011627119288416),(1112,9150621011629736509529),(1113,69518842983037269615321177),(1115,871584749913088801011032358944),(1116,986375740105891990),(1117,851280397144834163),(1119,2941215),(1120,19647110820264355939139598),(1121,3449209),(1122,299615645498780756036223762457),(1123,299616552525263421529146122272),(1125,9298276029016866521177),(1126,3383599),(1127,594269249030507145859279568910),(1131,113643491678320666228826199),(1134,255042247670909137507758366745),(1138,1400672816600907808),(1142,36574286084320138245832736),(1148,11142297321521979711530),(1149,581900130225930512271197724686),(1150,11806425149669892284448),(1155,932333094467477639),(1163,14508844018487257410519054),(1166,1013416029701980302),(1167,100953571006960863132860430),(1168,12987642858157554401312),(1171,1139543212648317130),(1172,19647258394216945615552526),(1173,106115288629401),(1180,3514721),(1183,24181431311148993462222862),(1186,3449143),(1192,279805884528870633537433624608),(1194,1013431426891784399),(1198,139103322218696),(1201,1139531116141191322),(1203,1085484072321605767),(1205,123709286916303),(1206,3383607),(1207,36574286156372784414244886),(1209,2629943),(1210,19647073926779507122053142),(1212,195611453197918226425913270294),(1214,3449175),(1215,2810143),(1216,26599578080260235488083990),(1219,106114751733806),(1220,1292563332980850710),(1223,139103053766856),(1224,9150593984536427307062),(1226,626470506330017346576241139827),(1229,1103481976277581939),(1236,8265069173412978876431),(1239,29319845722916825407553568),(1250,19647258394225192422604814),(1252,41210936217151951820151936521968410656),(1259,9298212941231439749181),(1261,116560246309013),(1262,14508844000472858901004302),(1263,9150670557827942449320),(1264,138555109081203),(1266,139102986346675),(1267,3481969),(1268,129206173802669),(1272,1040445877024710791),(1275,101249935685653398408126478),(1278,36574175471421784959868953),(1281,1116998273120780461),(1282,8634062630277010899082),(1285,932332543839166602),(1287,968387732895285383),(1297,1918659564040838266886),(1299,8855364983772758269967),(1304,16710942806),(1305,9150639008432972570679),(1307,19647258394225192691040270),(1308,132504104607790),(1309,4381525416582241217224683948228744),(1310,4464580488031405129753),(1311,76170591763467142023053466),(1312,9298194960922890854439),(1314,1116976274834137143),(1316,138548666589208),(1317,132505379938511),(1318,13872496542762075086873),(1319,13208332681418425950255),(1322,129207784136843),(1323,1058466322848465038),(1324,8892393616199191724208),(1325,129207784038539),(1328,1139543212648317098),(1330,5131994359914411147643331310567456),(1331,1139544862318485724),(1332,7084369466306188484638),(1333,8486466157489234174016),(1334,1139531664151781490),(1335,9335110971469111836861),(1337,2040035),(1338,1859767),(1339,1139531116342493384),(1343,1445686270402904086),(1347,139104060407989),(1351,8080637785666051260531),(1353,139096073543773),(1356,9335106467318923386994),(1360,716156463526002822),(1365,113810124955694),(1367,1013416029702013078),(1370,1085491220020134095),(1373,131945757810735),(1375,279798327561762288056119066655),(1377,123709890977992),(1381,131954281717937),(1382,123709622509772),(1385,2040042),(1389,138553096077336),(1390,106115020226720),(1391,950359589014364275),(1395,115462613713011),(1400,8486186851289478258712),(1403,1139539913039519898),(1406,1058466322915647686),(1407,12986944727638752886809),(1408,1139544861244612796),(1409,36572404367797585294180384),(1411,26599578134303431016529942),(1412,6973675491067398676618),(1414,76473708761182572748939379),(1417,8634067138824709456076),(1418,16926990841650492131688462),(1424,34155733486843123370377230),(1429,123709622419609),(1432,1139534414675697817),(1436,1139539913509298381),(1445,138554170064950),(1447,114363102478471),(1449,1085491219147604103),(1454,279807093454708262015361998880),(1455,10551929453568162258970),(1458,85772108046369),(1460,581901340000755290431814746247),(1462,39881383643388025501506792008601681967),(1465,11437373169657520209951),(1470,36573843362462369485094944),(1471,4464630027627306311705),(1474,8670983144970466771151),(1481,98416425255046),(1483,96718234826095207838384153),(1484,299615645461810701747874029590),(1485,132504104632497),(1488,542281209391555010140188172302),(1491,16624574865262352122691598),(1497,36572404390318332344270870),(1498,299615645461891771489036132384),(1499,596758433233301074223644999712),(1502,120960977158227),(1503,8154433776309922652310),(1505,1950094376806318112),(1508,129207783759947),(1509,1139531116543705242),(1514,534850550051423518200377278598),(1518,9335174027361318961352),(1521,87420772081710),(1525,1008927826593300680),(1527,11806353092076122865689),(1531,19647258430245742634549270),(1533,1058466873409265803),(1549,7637672709877576908938),(1557,1008911880251703329),(1558,1139544861244612669),(1561,37481017459623292949594152),(1562,67708000345698095848497304),(1563,1139534415481356442),(1577,1058466322847948881),(1578,130306826453197),(1579,986403230916870298),(1583,8486479672687237652682),(1593,76473708761182573084483798),(1597,1008927827197239452),(1598,10551929453568162258958),(1603,1117015867454570701),(1610,279803768576604373966018437152),(1617,1761394),(1619,86441110935733452277014553),(1621,824246703410593939),(1622,1139543211977072800),(1626,1544765462204956694),(1629,1058466873409659027),(1631,9335137992516986142927),(1632,2454367173192523396179511424000022),(1638,932332544376094855),(1646,68010084159090768928293020),(1650,968387730009702535),(1663,139102986313901),(1669,136355885244596),(1670,128657693171867),(1677,9298023808193931870364),(1679,277330306866150151540777033775),(1686,1058470171944542378),(1687,279794095952418218034696757270),(1689,279794095989347741577211330592),(1690,36574286124867380379582496),(1691,34154552751084675411476494),(1693,986404327542382734),(1695,38219483530618670629929661365341126678),(1696,963870386017198219),(1697,824246153319137418),(1698,76171182131347190535807123),(1699,26297162157928486757777430),(1700,8486511180284925698087),(1705,1049465171377447046),(1708,129207784546474),(1709,86866720579599),(1710,113260301246479),(1711,138553096405056),(1712,119860592877646),(1713,138553096519758),(1714,138554573013104),(1715,138553499271264),(1716,255042247670909129261354000398),(1717,12617969311018801094687),(1718,138553901924454),(1719,1058469622188712090),(1720,8855473096552094556231),(1726,2398324453952106733582),(1729,26296202859679909463449614),(1730,138553096126494),(1733,8855365002462174257199),(1734,7600923336362504347663),(1767,1013397337601654926),(1768,9150670557278186635437),(1771,1085495068646342832),(1776,132503030833198),(1779,968383331963191431),(1794,1135028616763613340),(1795,9298172442926029996188),(1799,132503232192558),(1801,7626800098753644282063944331755574),(1803,13577348635934797389872),(1809,1085491220020134100),(1810,1139544862318485692),(1816,255041945181199821217651351566),(1821,9150548930945954291766),(1822,1117015863091470423),(1823,1117015867252736089),(1828,1139543212648112304),(1829,1085491218744606873),(1830,8892344068353730928655),(1833,54103894787536067051593742),(1835,1013430323420307610),(1838,7600878300365559554063),(1842,15235178663),(1843,134700644655253),(1847,1058466322848104590),(1851,108202698242195238399959087),(1855,9298194954321929101383),(1857,8265006119717513207839),(1862,123158188458017),(1863,74961702814824861019668632),(1867,824246703410593945),(1871,128657894621280),(1872,8043492070650799120522),(1874,927828395059961990),(1875,83566574952471),(1878,1785971),(1883,1139540463198101692),(1887,96723215973969593341706272),(1888,57124143269719434202447886),(1891,1841989291971141638),(1895,57128054056024804384047118),(1896,131956429406289),(1902,2064499),(1903,96723216019022088128299040),(1910,8486430102296889712670),(1913,1013416031379914905),(1916,8486430115490425069607),(1918,126447528566823),(1919,126456051392551),(1921,8486322025807008301102),(1923,9150620988537844391975),(1924,12322780866295170981919),(1925,100949106358957323512569887),(1926,11437373169657520111647),(1927,6125438744705404038538038238920710),(1929,11806425149670160719904),(1932,23878056036510077672480790),(1934,279794095952431733781381193750),(1936,1013416029702013070),(1943,911198830801286066893874798640),(1945,1139539912234213546),(1946,1085496716705767594),(1947,1085496717511073962),(1950,8486515704233438339277),(1954,9335137998015349260457),(1955,100065758928919),(1966,8855473083357954695207),(1969,1823983689688825871),(1971,1139543212648169648),(1973,103367622153040725921095702),(1975,1139543211977146528),(1976,14508844018487257410486286),(1982,255039526444008785631066185753),(1984,11806461178467179749408),(1985,16913350874),(1986,9150404801458388541468),(1989,2064602),(1990,8486466127797655748697),(1992,1917043),(1995,96768164479022),(1998,96768433111086),(1999,26296202859679909463449626),(2000,76473708761182573486997692),(2001,108202661326189092844003375),(2003,10552357313124948500506),(2005,106394770402078992993280032),(2006,1121528814205796521),(2008,106114953125934),(2013,26296534923593984359268377),(2014,100065759207481),(2015,83568722632727),(2016,257522661221303457866307723295),(2017,10551893420373096783894),(2018,86441406191725022686732313),(2019,2039922),(2020,128657491869774),(2023,138555110015096),(2027,1917146),(2030,11807033199941621612576),(2036,792357796324418850233786949664),(2038,131957100593264),(2042,138555109884024),(2043,12618117929805699014681),(2046,31435871654537908059422734),(2049,113252852031503),(2051,11843201539279130247199),(2052,240186664156269352916145717279),(2053,8560262142083443318919),(2062,113643491624268673533354039),(2064,1139543212648005808),(2065,9150512902143969075257),(2070,4178567593700861147179912358264863),(2074,10552249226735435120654),(2075,9150512868060786516039),(2076,65289410679054060817121415),(2077,2064618),(2084,136355147104376),(2085,128658297274470),(2091,1916979),(2092,8302030242499689455758),(2098,1139543212648169641),(2101,26599578080273431238426646),(2104,128657491427352),(2105,1058466322848489614),(2106,65289705903537476936605844),(2107,1581110),(2112,9298275991627162722397),(2113,9298122867041077305433),(2115,138552827338838),(2117,132503030800430),(2124,72846340893923491622494343),(2125,8892344074405005230233),(2126,68009604453651418717520008),(2127,792727003308638254),(2128,93469629595694),(2129,586849774873455586068528357398),(2134,76472860120859546169360536),(2136,34155733486838174628306975),(2142,136905037275306),(2143,869298094189404320),(2144,2398324455051618361358),(2146,138551350943808),(2152,12618009843414642122777),(2158,138554170146880),(2161,12987052816778924843040),(2162,12987052816778589241376),(2163,1139531116678127770),(2167,100616522227758),(2169,2064491),(2170,1917111),(2174,105563720744993),(2177,9150296712869919252510),(2186,1499200),(2191,76473708761182572614697112),(2192,1892466)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2573984 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x52c0de853b0c09 0x2df20dac3850626 0x1f9484e85892206 0x4cc04c87ef14d2) (w 0x6dc75084c1045a 0xc8c19c815b039a 0x1e540da8343056e 0x98c6518f330f3e)) (q (w 0x119c05280830002 0x4ce16387a3002a 0xc5c1f18b2b016d 0x1ecc0118b69039a) (w 0x9cc244826503c2 0x18c02c81ef03c6 0x454000817902f6 0x20c099819b058e))) (q (q (w 0xb4202cc01508ce 0x2b2c1b940b78c16 0x91428880b702b7 0x15dc0e78f9d086e) (w 0x1d2c6b68d650b12 0x29404180590d86 0x159416387a3002a 0xc4a02cc1330906)) (q (w 0xb1c05280590c06 0x4cc6c281330906 0x381401e4059802a 0x6ec595909d156a) (w 0xb2c34380cd1d42 0xa7c20b8313057e 0x3f451c8e0f2116 0x1640ec819d1e6a)))) (q (q (q (w 0x20c00082c7002a 0x20a01ec467014a 0x24a02cc03d05a6 0x98c292836b19ba) (w 0x4ce3058fb0816f 0x73c3c4824b1695 0x7fc18982930886 0x328c79e8795016e)) (q (w 0x4540008139028a 0xf402c80a50106 0x20a201ec03d1fae 0x55c5fb89810cee) (w 0x156c25a8b2b0f66 0xc943b385df0862 0x6f458040598f2a 0x385c3fb40b78626))) (q (q (w 0xc9402c87670fde 0xa842de80b70686 0x149413e879f0f2a 0x45400082631946) (w 0xabc135803d014a 0x56a02cc083058e 0x1e847cf415b848a 0xc4c149878d033b)) (q (w 0x328c3ca82c702b6 0x1fe42c4868882b7 0x1fdc2ba8a690fca 0x1e7c3ca815b0fde) (w 0x120c14385651946 0x4e4157826b00b2 0xb1c0528083022a 0x3a942be4059807a))))) (q (q (q (q (w 0xc4c19185030d0e 0xc416380a50c06 0x56e01e808300b2 0x5e435f86ff1dbd) (w 0x7241b941799d4e 0x15ec84f8f030262 0x3e2a0dac2c70436 0x157a02cc05902b6)) (q (w 0x13f42f3855b19ba 0x3cdc09c85bb077a 0x56e16382af1472 0x8e00f80230911) (w 0x55c0bc8bf70ff9 0x3bb47fb87a882f3 0x1ecc0bc87e10fee 0x8c192909d0e62))) (q (q (w 0xc4c30d82cb0686 0xaac301800d039a 0x9ac51c908b02b6 0x51c0a282af1e6e) (w 0xb1c01e8083022a 0x164651879503b2 0x7ba0bcc0a50002 0x73415f86871d4a)) (q (w 0x180c0da83132116 0x5e40188177009a 0x20c163805903b2 0xb4c026c03d014a) (w 0x20c15780598106 0x164052860b1f62 0x183462a8b1282ef 0x4e45848b010d32)))) (q (q (q (w 0x5e619b8525028e 0x6763ca819d1695 0x6720dac4711465 0x4540ff83130526) (w 0x328c02c817702f2 0x20c052803d009a 0x1340bc87f10002 0x404180a5007a)) (q (w 0x43f201ec04d1fae 0x49409c82af0266 0xb1c01e80250c22 0x60c07b812a809b) (w 0x16602682c70002 0xaac0e68987071d 0x20e16381810c16 0x2960c884a90ee5))) (q (q (w 0x4243b940f7a1fa 0x6440ae833b0556 0x20c07b8f8a8213 0x644000804d00b2) (w 0x1667c8804d807a 0x18b40e6839301fd 0x4e487e40838c12 0x17d419a808281ef)) (q (w 0x395c00040838322 0x16404190fd0322 0x2947c1412b807a 0x20c87e812b014b) (w 0x164026803d0002 0xe340ba80fe8107 0x4ae09c81910666 0xcdc16e8fb10719)))))) (q (q (q (q (q (w 0xf40c8812b0c16 0x40418059009a 0x29202cc04d1fae 0x20c02c90fd0272) (w 0xf6000803d009a 0x5f451c80fd0615 0x3e4401e8001058e 0x5f2026c03d1f8e)) (q (w 0x3e4401e800102b6 0x3f1c756804d0ada 0x3b4241404d807a 0xb1c1d585bb077a) (w 0xf1a02cc56d1f22 0xf400a8149012e 0x1647c883d70002 0xa44116866680b3))) (q (q (w 0x156c346845107a6 0x13f426c8249016e 0x35641de8483213e 0x3e440a282c70b76) (w 0x13401e8001005a 0x3e42016c0590ada 0x402c802d02b6 0xf47e38ead0ada)) (q (w 0x7aa002c005005b 0x50c002812501f6 0x3994189403d805a 0xa441ac81e10906) (w 0x108414490590892 0xb1c22384890afa 0x1172026c1b11556 0x39c017804d05a6)))) (q (q (q (w 0xf4016800108ce 0x31c4ba8d5e805f 0x373c0e7816f15b6 0x9ac244857d123a) (w 0x3484f8be30c36 0x1e340cb82470276 0x1e5400082c7044a 0xf4002802d09f2)) (q (w 0x384c4054005805e 0x1401e8fd6805f 0xf61d58336800b 0x6240c58be31726) (w 0x140c8802d060a 0x3430d84cc80b3 0x50c09f813b1fae 0xb4002819100b2))) (q (q (w 0x2e4c5578d1a800b 0xdb42088be301da 0x19c1c0814f0756 0x16ec85e8fc7044a) (w 0x14016800114e6 0x1340734059858e 0x29cc02c81430062 0x4002802d044a)) (q (w 0xb45698004805b 0x77c11682e2800b 0xc8c15b8ea1039a 0x2f52016c2c70626) (w 0x156c04c84171c0a 0x2cac750814b039a 0x332026c44910ca 0xbe402685130376))))) (q (q (q (q (w 0xc4c126802d0906 0x35641e78635061e 0x16042b68641077a 0x409180e3002a) (w 0x296a00ac2c7000a 0xeac2a086350ada 0x140008123029e 0x48c27a402d858e)) (q (w 0x13601680050002 0x134018856d0b01 0x560168015000a 0x5600a90f50009) (w 0xc6a016d0ef0019 0x1cc87a40318686 0x43d2026c015000a 0xc7a02cc005058e))) (q (q (w 0xb7c6e7825f058a 0x38c0778be3050a 0x1ce0a18eac80cf 0x1cc15380670019) (w 0x4fc09d802d00b2 0x540028001009a 0x43f2000c0050c82 0x33c51140058ca2)) (q (w 0x20d47c0888c802b 0x974890402d9016 0x834402404d8002 0x187405981cc80b3) (w 0x1a3a033c0010996 0x16cc30e814f0476 0xf67c8803d009a 0x2041c5ed0345)))) (q (q (q (w 0xdea01ec03d2242 0xbbc1344097a00e 0x29612d862a8133 0xf200cc0191f01) (w 0x3ab205bc2c705a6 0xf4000840909ea 0x13d401e40cd816e 0x1fb4427882e819f)) (q (w 0x39e76890e5100a 0x1a4c312849b2139 0x140413f85ab0376 0x1d04073852508ee) (w 0x19241a18795064a 0x8b410485430b0a 0x17b420782911596 0x51409c81150786))) (q (q (w 0x186c01e82af04d6 0xac3d180630046 0x405b81732142 0xae76e80cd019e) (w 0x3ab2066c0b303e5 0x732015cf910056 0x4312067c5c10ac2 0x1afc37f834306fa)) (q (w 0x42740ab8f9e81cf 0xa4c16080590f1a 0x1cdc7d580e70626 0x3e9c36186bf128a) (w 0x19243ca8789082e 0x3430d8023039a 0x9ac51c8de1019e 0x5140a38f37055e))))))) (q (q (q (q (q (q (w 0xffc01e81150272 0x3ab400080b70056 0x3341c5402b9f22 0x426580b30556) (w 0x4242a140598322 0x427c0cd80231596 0x4e409881350a22 0xf402c90fd00b2)) (q (w 0x8e7c8802b016e 0x8c0b183990181 0x4890802b0322 0x431e80010c96) (w 0x3e5c5f180a48047 0xca40e681c5130e 0x19c0118001058e 0x72c03c86088057))) (q (q (w 0xae01180010056 0x125201ec0792241 0x1662f681c70a26 0x3e740e780192189) (w 0x1e341a182450526 0x17b43d185430756 0xac02684f90136 0x667c880010046)) (q (w 0xeac1a28b6521b9 0xc141838b93001a 0x16400c81910312 0xac27c809b0bda) (w 0x8c000804d097a 0xde41c1800c8033 0x402684bd0032 0x72c01e40198046)))) (q (q (q (w 0x6601180010032 0x4fc00083290071 0x6401e80230276 0x431e80230002) (w 0x3ab2000c0010c96 0x90c0cf85af09aa 0x2c19880010d46 0x184c01d82ad0c7e)) (q (w 0xfec76e40199dba 0x27c69b40198032 0x1400086110f22 0x8e1078343065e) (w 0x23343ca809f04b1 0x20d43b486ff012e 0x1fcc4058f5d005a 0xd0c19780050046))) (q (q (w 0x1a8a002c20f0002 0x2b7c26a87650e4e 0x640028321055a 0x1f9445687fc800b) (w 0x8e3ca8d8d14d6 0x1675680051f21 0x94c12a88f9095d 0x1476e402b84ea)) (q (w 0xb600c8790800b 0x41778efd1045 0x27141a185428073 0x413a80391e0e) (w 0x147568d2d1aba 0x1e34000802d0ada 0xc9a016cf910f3e 0xb4756853315be))))) (q (q (q (q (w 0x1676e80050032 0xb611986dd09ad 0x263c06183150f5d 0xfa403185070d76) (w 0x3ab40008ae71cde 0x18fc3ca403d9f22 0x1aec02cc0d3009b 0x87c0e6803d1b1a)) (q (w 0x1f947c88005041e 0x643fe883103ae 0x1643fe403d8002 0x17fc31f802280b3) (w 0x3f0c361894505b6 0xf4696882900b2 0x1f9441887fd03ae 0x1400c856d0002))) (q (q (w 0x31f201ecf911d5a 0x1ac431f87950532 0x413a88f90dce 0x263c18a87b880b3) (w 0xfa403185071afa 0x3e447568ae71cde 0x45c08c801480cf 0x28dc48b82e70692)) (q (w 0x1c455f87d50d62 0xac42181370dce 0x7340f8805900ce 0x3ab4002820f043e) (w 0x401e82751f22 0xae01889c4802b 0x413a90030002 0x24a41a1858e8063)))) (q (q (q (w 0x75c0388a3101a6 0x5469680311df2 0x3e4475680050ada 0x1e34000803d04ea) (w 0x1f9c1ee81f4802b 0x1e543b2820b0a16 0xe6c3d4863f062a 0x1c8437f8bcb172e)) (q (w 0x73437388cd0686 0x83c10f88f90d9e 0x3e447568af7000a 0x1fbc0eb803d04ea) (w 0xc600080150fc2 0xae00082750055 0x1bfc2fe88a3149d 0x1660eb88fd1a66))) (q (q (w 0xc46968d5d0055 0x543f787e103ae 0x15b47568f91007a 0xb5200ac79f0002) (w 0x3b72015c29705ce 0xc8c0584015802a 0x1140ca8c2b0063 0x1e9401ec0250322)) (q (w 0x1400a8ead0cd2 0x2c0cf40058032 0x1fac5cd82ad2042 0x561fd86130662) (w 0x10b42188e4d1241 0x19a400a87a48033 0x1a8c1458790802b 0x29842e08319041e)))))) (q (q (q (q (q (w 0x3b74033c56d0002 0x184203ccf911d5a 0x24fa03cc079013e 0xf74724843104d6) (w 0x2f7410781cd1f5a 0x29842e080ab124e 0x3b7404dc5c50002 0x2967c880f51d5a)) (q (w 0x1e405280710121 0x19a407a8001002a 0x143c4856d1f22 0x3b7401e861080f3) (w 0x3ab403c8025002a 0xc32002c001000a 0x5644287b90b0e 0x138a03cc0c902d5))) (q (q (w 0x24615b8e250586 0x6c6be87670029 0x94424988310b7a 0xe2200ac87b0002) (w 0xadc00084ad0572 0x29401c8830814b 0x2ae43d801510fe 0x18c0388e6f1085)) (q (w 0x24405540b18002 0x10d2055c7ef0162 0x9d441880b1895a 0x2ac135902110f6) (w 0x2ae0008881056e 0x2467c880911db9 0xea447d84310851 0x54c85840b387d2)))) (q (q (q (w 0x37c09b86c71f0a 0x20a05bd0231d5a 0x223405980b70392 0xdfc1be82ef0c7e) (w 0x5ec873839b0f22 0x34c35886ff0f2a 0x277405286e7119a 0x75c76e8af704ae)) (q (w 0xa647c88ead0002 0x47c88ead0ada 0x385c2de84de8107 0x94430987f70586) (w 0x16f410840a58fe6 0x1ab43d48493061a 0x2943f28823172e 0x95c46686ff0eba))) (q (q (w 0x2963f9800103ae 0x14342928b5d0fd9 0x1ab4249835b0b7a 0x1f9c77687e500b2) (w 0x27c73787950076 0x1fcc3fc80a500c6 0x2ac00080910106 0x147568f910cd2)) (q (w 0x3b7415b902080b3 0x2c43b540839f22 0x20c76e800104d6 0x1e3402c826b000a) (w 0x2a1c2d7831c80b3 0x9ec28382b713ca 0x1640028edd1d5a 0x2d425340059f22))))) (q (q (q (q (w 0xfa4507800c80b3 0x342a041ca55028a 0x9ac2a584350592 0x245c0138bbf0966) (w 0x18fc04f8083076a 0x3410781150076 0x3ab40a381451a5a 0x249c08a88ce8107)) (q (w 0x4696820f07d2 0xe740458a768123 0x27c52b90730f2a 0xf2c041809100c6) (w 0x15b40008b3907d2 0x1392041cead022a 0x964135820f031a 0x1b143728efd04ae))) (q (q (w 0x401d809f02f6 0x22e7568145022a 0x170449383330471 0x1e4787409194c2) (w 0x3c4c13a82790056 0x1ac5138d8d1df2 0x1dac12b402b80e2 0x5443f406b83ae)) (q (w 0x172c13a8039055a 0x443d88431062 0x2440458083028a 0x15b40028edd1d5a) (w 0x362c2fe8fa2802b 0x540eb8257174e 0x24404580830002 0x34c2b68edd1d5a)))) (q (q (q (w 0x1b1437286c30e96 0xac002811516be 0x1afc4a286e50dfe 0x45af86c30d8a) (w 0x2440458083022a 0x15b40028edd1d5a 0x1b9403580148057 0x1e5404f817b0d8a)) (q (w 0x3ab404580910056 0x1408a856d0002 0x24409440159dba 0x5600a87888057) (w 0x9e4129802d1e25 0x543c6402d84ea 0xedc02b40159f22 0x3d9c1e885e28073))) (q (q (w 0x15842a1406b9e8a 0x954494820f0686 0x1b14372806b04d6 0x19243ca80d318fa) (w 0x1ae2e080470002 0x1e61f782270b6d 0x1ac041c3c30f21 0x35747c88789002a)) (q (w 0x192400a406b8002 0x19642618d1e8117 0x17e414b888d0cb6 0x34c6c188c111fa) (w 0x1afc37f86c31186 0x16f475b409198fa 0x8cc15a85dd10ea 0x9d47898f710686)))))))) (q (q (q (q (q (q (q (w 0x408c3b482ef05ce 0x1afc4f386ff0122 0x1e540698c7d0d8a 0xf0c2b88ead0116) (w 0x40358789002a 0x357400a83c30f22 0x18f400a406b8002 0x52035c06b014b)) (q (w 0x399c61640838106 0x43c78980e5037e 0x9c00f85cd0222 0x1da452286450012) (w 0x15c01c852d05ca 0x15c4756809107d2 0x1bfc04180a500d6 0x1e543c48c7d0d7e))) (q (q (w 0x547c883c30116 0xe475640578002 0x3e44000805700c6 0x1ac0a0806b002a) (w 0x5676e878d1f22 0x44c26282f30fad 0x3462985508073 0x15e02583eb2102)) (q (w 0x126200cc39d0031 0x32c583406b82ca 0x1c440d08ec70d52 0x439428d8519087e) (w 0x52041c4bf06ca 0x445400a408b8c96 0x29632680148123 0x51c03c86910635)))) (q (q (q (w 0x5203cc22706a2 0x12fc23940ab8c82 0x20a441c882f1056 0x1c6a058c831106a) (w 0xf740c286930b7a 0x10ec14d88fb1a16 0x2f2444240b380e2 0xe8c39187671e12)) (q (w 0x22bc43688510036 0x172c14782a50166 0x9d4756856d00e2 0x2a4c46b40b38002) (w 0x1d9c3bc854f1e5e 0x20a05ac4bf0e82 0x3c4c032823d0e7a 0x2ed405a87070036))) (q (q (w 0x1f3401f84bf001e 0x210c420884b107a 0x169400082750166 0x2c4756806b0cfe) (w 0x22c00a879f01c6 0x21da01fc0ab014a 0x220442688cb08e6 0x19a442e89e1210e)) (q (w 0x22c05280ab007e 0x10c4314855a807f 0x20e785841f07ba 0x1ebc26d81e90ab5) (w 0x1e0c364875d1f8a 0x20e441580830e46 0x441888291b1a 0x2c6292801501c6))))) (q (q (q (q (w 0x16f421886310ab5 0x6c3b388850bc2 0x9d442d88530b12 0x1e6c4fb80828167) (w 0x3ab429280710166 0xeca059c00104ea 0x136c2ad8d5d0862 0x20f42c488c50f62)) (q (w 0x9d405988431096 0x29404580010162 0xfc75685250156 0x1c8c55d801a8163) (w 0x20d442b887b0106 0x14940588a27108e 0x400a80e31d5a 0x3b7401f80a50116))) (q (q (w 0xc8200dcf910f12 0x10c41a190650992 0x83c135893f146e 0x2984015831907ba) (w 0xfe2e28001124e 0x20e7e1897f1ed5 0x1c43d2803f0251 0x138a01fc0010ada)) (q (w 0x3b02052c1cd0992 0x2940e486a31aba 0x4a418c820f04d6 0x2134530802b0b82) (w 0x6c00a85c5007e 0x4045856d0156 0x12200dcf910122 0x6a015c08d0746)))) (q (q (q (w 0x5406c87890cd2 0xf409c8194802b 0x4e4018401b808a 0xec0ca8e830063) (w 0x543d280250322 0xefc0c9403d8cd2 0x940c8803b0df6 0xf43d2803f802a)) (q (w 0xf6756863d0cd2 0xfc0ca80311855 0xc600a80250322 0xf41ba863d1dba) (w 0x6c018403d9d5a 0x41c85f401b802a 0x3b72018c6170386 0xfe00a80250076))) (q (q (w 0x1400a80f71d59 0x3b72002c03f007a 0x3ab400280e30036 0x9c04240058f12) (w 0x63a00ac18b0312 0x6e00080851726 0xf63108ecf0641 0x3427084630381)) (q (w 0x1400a801b010a 0x167c805401b8002 0x13742498bdd031e 0x2a3c0e0872701ba) (w 0x87c756803515ee 0x5400d80090b66 0x3e4400280010b1a 0x1cc229804d093e)))))) (q (q (q (q (q (w 0x67a01fc641000a 0xcb42d982ad0396 0x34075818e808b 0x142c68001010a) (w 0xfe01f8edc8093 0x204484180c70ebd 0x292442688771cfe 0x13642e87950cd2)) (q (w 0x22e05480630079 0x1f0c3de834b0f4d 0xda2046cfe905da 0x342d9858d043a) (w 0xfc00280010c7e 0x35147c840918c7a 0x29bc25540a59d5a 0x174c10f83e91976))) (q (q (w 0x2ae7568f911a5a 0x140008091014a 0x24631e856d007e 0x296666802115cd) (w 0x1cc01f80050122 0x36401f4091800a 0x1634006403f8122 0x64430f83068123)) (q (w 0x2a8474640b1800a 0x4b418340b38c5e 0x342c68f90816b 0x1241fa40b7800a) (w 0x6c41d40c18002 0x432064c00b0cd2 0x1c0442587ff1186 0x55c75f8c950dfe)))) (q (q (q (w 0x118a065c2751c7a 0x1eda066c00b010a 0x1c0443a880501c2 0x9d471e8ebf0196) (w 0x3343cf803f0192 0x3ab2064c001000a 0x2dc06487950182 0x276c23a810e8183)) (q (w 0x7c0e084cf1176 0x1ac57b90e7007a 0x3b7404f818f0312 0x24002800101e2) (w 0x24fc3c940c99f22 0x374768818f00c6 0x1e643c882750196 0x3243ca8a8f07ba))) (q (q (w 0xfc3c8800104ea 0x30400485b3041e 0x306756879f000a 0x3e44573808b1cdd) (w 0x1e7c13a80050002 0x3ab4000804b001a 0x30405280c10f22 0x22e0028073000a)) (q (w 0x18d401e40a5a22a 0x476e809f00f2 0x350a03ccf91000a 0x5fc31a803d00c6) (w 0x3e44002800100f2 0x22c05280011576 0x12fc41e403d9d5a 0x1d0420e85531096))))) (q (q (q (q (w 0x83c20d40798e46 0x1acc78982550686 0x1e448f409f8e0e 0x2a3c1ee809f0e46) (w 0x33340048ead0c9a 0x1dac077818f00c6 0x3bc3c88ccd1da2 0x14000803d0f3e)) (q (w 0x14039808b007e 0x2c84334833e807b 0x15541ee850d16da 0x28c17f8e3f0b42) (w 0x1574294800d019a 0x18c012803f0002 0x2d40c4818b004e 0x3ab4002803d0322))) (q (q (w 0xfe01e80b110ba 0x1e60c88e971d19 0x9c03c80b3007d 0x1405a81890316) (w 0x2a3a01ec03d0322 0x16cc006805b0c7e 0x2140c7403f9d5a 0x22e00580eb00f3)) (q (w 0x20ec396871f015d 0x29ac3d7866921a2 0x1e5441787fd1052 0x19a400d87a4813f) (w 0x1e400040a58016 0x29401f40798016 0x2460488004807f 0x5b2005c00b0035)))) (q (q (q (w 0x3afc4b6826d0ede 0x2dfc1cf81e705ae 0x20ec408884d018e 0x55c33489e11492) (w 0x38fc3ca85d70016 0x33401f803d0116 0x15c40008005016e 0xfc04586111d5a)) (q (w 0x2e0008005016e 0x3e440a88701074d 0x1edc33480c710ee 0x2c43a882f100a) (w 0x33404587951c7e 0x14000803f016e 0x70400a400b807a 0x32d200dc001006a))) (q (q (w 0x31c17684a503ae 0x20448418e7f1102 0x6c3ca86691492 0x18f40038001013e) (w 0x2c01e863f14e6 0xab429a401b800a 0x6a403181c90136 0x37445c8a59031e)) (q (w 0x2a3c38485af0036 0x242d9821f0002 0xf4539863f0016 0x6a200dcead000a) (w 0x192418c80670392 0x140c780630002 0x16cc10f80f11dba 0xec201fc0050012))))))) (q (q (q (q (q (q (w 0x6a42f4844f03ca 0x418c861108b6 0x16c41f2821f007a 0x3b7400485b3151e) (w 0x6c01e800b007e 0x2e3cc8f911d5a 0x3340e0401b8c9a 0x40068cab01d2)) (q (w 0x76c22a8a3a807f 0x70453a85b505fa 0x2c34243831908b6 0x190400080350b82) (w 0x3b740028189007a 0x3bc0c7801f0052 0x6c0bf803f0012 0x3e44756800b000a))) (q (q (w 0x7242568bd48017 0xdcc1ca8593190e 0x5840e0811b0a8e 0x11ac04e818913d2) (w 0xfa465d84d508de 0x24475687650ba6 0x6e005803d000a 0x6c03d8e6f1d59)) (q (w 0x6e7c8800b000a 0x2e00d80d90015 0x2a00dc3a300b1 0x52005c00500e6) (w 0x644012800102fe 0x7e75680050016 0x3e42014c0530b65 0x2c00280b5003e)))) (q (q (q (w 0xc1c06d8e8c803f 0x18bc0c4818b004e 0x7c05a80358322 0x122005c0050016) (w 0xf0c76e401f81c6 0xec026403d8016 0x199a01fc00b01c6 0x124424b859b0622)) (q (w 0xa8c2aa81cd0a8e 0x1c2403c84d30146 0x1844756853906ae 0xf401d856d007e) (w 0x404880cd003e 0x3e4400580e3000a 0xe2415c82ac803f 0x38c198861308ea))) (q (q (w 0x7c00080091dba 0x266c26f403d8016 0x3b7407185c10c26 0x38c0008045007a) (w 0x7c00480070016 0x2aa00fc00500e6 0x18da01ec3c30ada 0xf476e403f87d2)) (q (w 0x2c07180010122 0x3e44002801f19ca 0x15b201ec00500e6 0xe543fa84610afe) (w 0x13601d83e9147e 0x3ab202cc0d70c45 0x14e400f803d009a 0x3ab200fc0050016))))) (q (q (q (q (w 0x6b46a0403d81ca 0x13607188ab0c5e 0x241a00fc01f1f21 0x1cc00f4067835a) (w 0x163400a401f800a 0x2c00280e30002 0x11203cc01f0322 0x1e47c840298052)) (q (w 0x14e402c840c80f3 0x62c01380e30122 0x1400f81910312 0x18bc5c9832d0016) (w 0x6240c5802700f2 0x7c0c880050002 0x122005c00500e6 0x21469d401f8c9a))) (q (q (w 0x1241058edc8093 0x5fc00580010122 0x5fc0d58005003e 0x3ab40028001003e) (w 0xfe01f8eac803f 0x2c75685251975 0x12b46a982cc8093 0x62429a861115fa)) (q (w 0x2a4212815912aa 0x1d941f48cbb0ba6 0x3ab4048800b000a 0x7c048803f0092) (w 0xfc17a8eac807f 0x7c06c800b003e 0xfe77f82d8803f 0x3b7200fc01f1f21)))) (q (q (q (w 0x2b34259846501be 0x379c6728ead1ade 0x16cc0008007008a 0x14078863f0012) (w 0x3ab2022c01f0016 0x16623b80498416 0x265434986150091 0x2402280590b82)) (q (w 0x2c00f8007002a 0xf476e8001000a 0x3e44022801f0012 0x18545338476800f) (w 0x3b74756820b0a4a 0x3bc66680090c9a 0x14005801f000e 0x2b9c0fb40079f22))) (q (q (w 0x404884a10146 0x3c8401381b101c6 0x3e440058005155e 0x24407180288013) (w 0x3c840138009068a 0x1400080e3155e 0x1403980070016 0x1ec4f8807c800b)) (q (w 0x147e340078892 0x2e00285808013 0x448200fc0051945 0x3df44184029800a) (w 0x1ebc3f287fd1052 0x170c0018216807b 0x251436682db0dbe 0x34fc36186bb0462)))))) (q (q (q (q (q (w 0x3a9c1748ca703ae 0x3634418803d05e2 0x1f943fe88290f5e 0x25e2001c001000a) (w 0x47a3878d1dfe 0x3ef43c480290f26 0x1dcc2d280290006 0x3c72001c0050b02)) (q (w 0x415c860403da0ae 0x1e443c6879300e2 0x1e243c280010006 0x11400190f4808b) (w 0x50c236820a8007 0x1260d28438808b 0x22cc2018235101d 0x1abc4588481078a))) (q (q (w 0x22dc21d8c951e5e 0x279c37f88cd04ea 0x23f438289390e06 0x35c4081888c80b3) (w 0x16440587bd00e7 0x428480051392 0x1ef4085888c80b3 0x142402480590332)) (q (w 0x7c3ca8e3f2242 0x142d2800902ae 0xf202cc0010f22 0x1edc4028079818e) (w 0x1ec403c87fe810b 0x1f6203cc085192a 0x3fb4446806b015a 0x21c43de85911106)))) (q (q (q (w 0x3a3471f80791016 0x240ab801f0f2a 0x1663c8800100b2 0x201443a8d490225) (w 0x1bfc4d7896d0f6e 0x299c75f83430a1a 0x15cc17f826b1c4a 0x14000806b070e)) (q (w 0xa471f87950f22 0x50c02c8009003e 0x18416b406b8006 0x171c2d782930bde) (w 0x2fbc13583430836 0x31c0f3877f1d7e 0x3443e040618286 0x1ba030c0610f86))) (q (q (w 0x21d4436880d0746 0x1400087b71082 0x1e4024806080f3 0x38fc3ca81570f22) (w 0x2400f80290b4a 0x1ac277800300b2 0x2e41ec40498f1a 0x10c445189390a9e)) (q (w 0xdec83286ff0e0a 0xbfc1a185030a1a 0xa542708e2514ce 0x409485650c06) (w 0x38fc3c88003000a 0x39fc1d18d6080c3 0xb6437b872f094a 0x29046b68adb018e))))) (q (q (q (q (w 0x1e540ab800100c2 0x2400f80291c7e 0x1263c6804900b2 0x21bc7e782230775) (w 0x16c0cf40619c7e 0x3eec3bf83430836 0xa4c0a18001018e 0x1434472406b802e)) (q (w 0x1ee40eb8a6505aa 0xa4c000806b0f82 0xe8c081406b802e 0x210443a886d010b) (w 0x19fc002806b0f6e 0xa471f8795008e 0x55c00f80491d1a 0xc3c880590012))) (q (q (w 0x243ca879100c2 0x1e3400f80491d1a 0x3f24042907080b3 0x19fc890904b2092) (w 0x1643c68f83000a 0x7c3ca80491d1a 0xfc00040498012 0x2b6c13a80a0807f)) (q (w 0xfa02ccd651482 0x3efc01fcebf12e6 0x40ab87910ed6 0x1ae31c85fa80c3) (w 0x1465180610f29 0x28f2030c0090052 0x375c3d18eff0b0e 0x31c01f800104d6)))) (q (q (q (w 0x1e1400281430242 0x328c3ca802900c2 0x1243c88003000a 0x25d201fc00902ae) (w 0x31c03982751dfe 0x18633f8001000a 0x162447e88a51ced 0x1ec43e087bd0f72)) (q (w 0x166000805900c2 0x11c067836113bd 0x1400085c105ee 0x164039cf8b00c3) (w 0xfc890801f0f2a 0x55c0248791000a 0x1ac01b403f8012 0x50c2b7855d0242))) (q (q (w 0xa02cc191000a 0x10a035c791027a 0x19b441f88690b12 0xe443d28d651ada) (w 0x55c024806b15b6 0xfc02c912100e6 0x240248003000a 0x43cc4eb403f8f1a)) (q (w 0x5a021c3bb1f76 0x30dc105879506ee 0x12400280450a4a 0x1660018143007e) (w 0x1640218293002d 0x4bc3ca80370f22 0xc01f83f50286 0x2d2a035c0490002))))))))) (q (q (q (q (q (q (q (q (w 0x328c01f806b00b2 0x15431d4059800a 0x13ac1ca83f31a82 0x1142928c371c46) (w 0x11600281430242 0x5c5a582930085 0x10440228ca30f2a 0xfd401b800900b2)) (q (w 0x1e4400180050286 0xe000803f0092 0x10e0c8861f0f89 0x2c001803f1fad) (w 0x20c44fe88388007 0xfe3d787fd106a 0x23040438f630dd9 0x1fbc3dc84a308fa))) (q (q (w 0x3c1c0eb8f8d11da 0x1ad401782d705b2 0x1afc4b687291186 0x9d447e86ff0e02) (w 0x1e540ab803f0f66 0x7c004879f005f 0xa400285810002 0x20bc27b882c808b)) (q (w 0x1fda024c7e50f5e 0x17043f087ed01aa 0x1e54024854d00b3 0x42b455a406b82ae) (w 0x20488f806b195a 0xa40228229003e 0x11600280030b02 0x35ac23e82bb1865)))) (q (q (q (w 0xa7401c826d04e2 0x3d741f38097098a 0x1fcc40587bd111a 0x240ab803f005e) (w 0x1e5433f80010052 0xbe0028581003e 0x734167859d2131 0x1402380170be6)) (q (w 0x12c00285810f1a 0x1e541af8a4b10b2 0xa4022856b005e 0x7c27480050006) (w 0x1d0402e40398012 0xa4c020803f94ca 0x412c33990491d3e 0x1760008005002e))) (q (q (w 0x1eac40184f71009 0xe4024878900ba 0x1143d987951c7e 0x1604004801f0052) (w 0x2ec3024039800a 0x13c191813914da 0x317c30c84ed0376 0x32b400f8cbf0a4a)) (q (w 0x1402280391532 0x3f5c01780290006 0x220a017c773008a 0xe61dd8001007a) (w 0x315c04681151151 0x342df80010ad2 0x12c00283e906aa 0x27746be8af0807b))))) (q (q (q (q (w 0xf483980630ed6 0x165a01ec0030002 0x9b4461897d098a 0x230436181d11e0e) (w 0x11663e8d8304d2 0x4541ce8e3f1301 0x1e547378a570456 0x114578404987d2)) (q (w 0xf4024806304d2 0x16043ca81570002 0x16043c680050006 0xa40178f8b000a) (w 0x1604004801f0f66 0x10b201ec791000a 0xe74437893902e2 0x2dcc835807d0dee))) (q (q (w 0x114262829300c6 0xe47e783bb002e 0x2d2c00285810002 0x7c3ca87b3007a) (w 0xa43c88157005e 0x1400185810012 0x282a00bc7730f12 0xbe1f48e6f06aa)) (q (w 0x50c0258ccd0019 0xeec78e88828073 0x50c017403d9696 0x34bc446402f800a) (w 0x1c340ee40459e0e 0x22423f86ed03aa 0x3c744ba88ed0b16 0x31c13a88c50e16)))) (q (q (q (w 0x1dac4ba404f898a 0xa74251804f1eba 0x31c02284c50206 0xa400481570002) (w 0x1400184190b02 0xacc38740458f22 0x130c25c86af118e 0x1d845da85891606)) (q (w 0x1ef43dc827503ae 0x7c3ca80450f82 0x240ab80290002 0x19fc3c880050b02) (w 0x24e440683d8808b 0x1bfc382843112da 0x17043d183a7176e 0x3543db404f8f2a))) (q (q (w 0x1e5471f804f0f82 0x465180610b82 0x1604014800902ae 0x1e340228791000a) (w 0x1e62027c0050b02 0xd0426280a716a6 0xc6c824850d1a1a 0x31c1a1841b0d2e)) (q (w 0x11c1b487951f76 0x183c1498ca30002 0x17600283370c0e 0xe41af896706a5) (w 0x17483881430096 0x55c00b800104b6 0x1400185810012 0xa4027856b0f22)))))) (q (q (q (q (q (w 0x142c0878d008a 0x1d40178f8a8073 0xa400b8045803e 0x17601c804f8006) (w 0x15543ab80071869 0x31c0c58021007a 0xb3c3ca807b199a 0x50c0258ca30526)) (q (w 0x47c183bb066e 0xc2c08009002e 0x17401c8791000a 0xe00285810f1a) (w 0x1e12d8143006d 0x8600b80430005 0x1c7c14037809e 0x5c0028581006e))) (q (q (w 0x98a001c0210006 0x5e0018007800a 0x29046b18cc11fe9 0x2010c0010186) (w 0x1d2c3cd801b8036 0x3f14361894512fa 0x1d2c00d40378002 0x1b0c3dc894512fa)) (q (w 0x1e543c98013006e 0xa4071801f0f66 0x38c3c687890006 0x25416b401b8006) (w 0x13141798a4d018a 0x2514461888110fe 0xfe40fd403792fa 0x3c644bc84bb0bb2)))) (q (q (q (w 0x152446e8e77083e 0x1d2c38f803703ae 0x1c400986c30d8a 0x9a2009c0050002) (w 0x4c77c80111aba 0x400b802109de 0x7c3d9801b0f2a 0x46014800301c6)) (q (w 0x1d4425286551ced 0xe8c02082690e62 0x1f043dc807103ae 0x1400080110f62) (w 0x38c00f87b30f2a 0x4600d80290006 0x3bb43f781010fed 0xa400080110f52))) (q (q (w 0x4600d801f0f2a 0x1eac4038e3b1ad1 0x443f08e5d0ffe 0xa400f87950036) (w 0x4600180e30002 0xeea009c3db1101 0x1c47e783371ca6 0x4400b878d0002)) (q (w 0x211400180e30012 0x463c48011002e 0x352200dc0172075 0x15a010cf0707d6) (w 0xde09c86bf0e6e 0xfa41aa807f0562 0x18c1344039800a 0x142443a82f30092))))) (q (q (q (q (w 0x401080390f6e 0x1e5401480170022 0x38fc00180e30f66 0x646b240398012) (w 0x9a42c484a500c6 0x6651e87310e82 0x2b6c520804105e6 0x401c8d6d1fea)) (q (w 0xa400b8011000a 0xc07187b30f2a 0x40ec004801f1c7e 0x25ac2df4039802e) (w 0xd54300800d170a 0x12c08f83e900a2 0x131400c403d800a 0x2b6c520804105e6))) (q (q (w 0x401e8d6d1fea 0x7c3ca8ea7000a 0xa400b80090072 0x6600180e30022) (w 0x18c2c4807d1105 0xbcc0eb8269147a 0x647e783bb0026 0x401c801f0f2a)) (q (w 0x2400b80290022 0x203400f87e88033 0x10c42a987410df2 0x1fb400685590b7e) (w 0x12c1f4803d06aa 0x1fbc3fb87f11b0a 0x1400080190f52 0x5c01480110006)))) (q (q (q (w 0xc071878d0012 0xbcc037880c8023 0x428e90810746 0x40dc2524017800a) (w 0x1cdc37c8729101a 0x1e6c00b8aff0e82 0x169429c8001018e 0xc3ca803b0052)) (q (w 0x13bc004801f1c7e 0x1e200bc7850022 0x5c3db887505e6 0x38fc3ca80290b4a) (w 0x5e2778009003e 0x50c00b804d005d 0x5e00f80110006 0x145c6b385eb1019))) (q (q (w 0x5c6b68ff515b6 0xa400f803b0f2a 0xc00885390002 0x4143ef40178012) (w 0x1e540af84791f9e 0x1e7433583750076 0x14e400480171946 0x5e00180050022)) (q (w 0x40a1806d03ed 0xc00291210362 0x11241d18d628033 0x16243978d65094a) (w 0x28f474784c50dee 0x381c7fa80c70226 0x646b68adb1482 0x2400f803b0f2a))))))) (q (q (q (q (q (q (w 0x14e407180012242 0x6600181b1000a 0x3c840138ca301f1 0x3f5c12d8143155e) (w 0x4407180170032 0xc83b8003000a 0x83c172814c8023 0x2b74305838b04d6)) (q (w 0x1ecc0c880050546 0x443c681d7004a 0x5e000800301c6 0x1e6a012c0ff0021) (w 0x94083889f002e 0x440c880052242 0x103200bc0090006 0xc00880170a72))) (q (q (w 0xc071878d0032 0x2772001c01b002e 0x35244d4887104ea 0x3be2008c7ed105e) (w 0x5e80488c100e2 0x21ec63e88bf149d 0x663f98a271ae2 0x20a401184590535)) (q (w 0x1b4200dc0011b1a 0x25e42b3823105ce 0x31f40e886bb1e32 0x211c7ae801901a6) (w 0x143f98835144e 0x14bc31940198002 0xbbc7838f188047 0x6c13a80170cc6)))) (q (q (q (w 0x1e5400080d30022 0x4403b87ec8023 0x1400f87950032 0x2401484ef0b4a) (w 0xb9c01640118f1a 0x1afc2d386e50dfe 0x20e444681150d8a 0x41f5807f011e)) (q (w 0x143a00dc0d30b4a 0x25bc00782bb00ca 0x25c1348d330b4e 0x21d443888af001a) (w 0x8400d882f0d8e 0xd54025800101a6 0x7c3ca800507d2 0x8625f8bb48037))) (q (q (w 0x1fb43f787f30fee 0x2d3a012c7e50d5a 0x342c489510862 0x203c4c8880b100e) (w 0x9400d87fd100a 0x12c1aa801f0f2a 0x14000801107d2 0x20c2008c0090052)) (q (w 0x6e41488390106 0x407400b85f70cb5 0x21fc17784bf109e 0x1b0c4618071073e) (w 0x1292013c0d31f86 0xe8c73b8979096e 0x2e84219802703ae 0x25f43a5803308b2))))) (q (q (q (q (w 0x40388fc30d86 0x39fa013c79501a6 0x196c25290210d06 0x9ac1a187310ef2) (w 0x5c04b8041097e 0x198c77c88431096 0x14000801b004e 0x7c3ca80d30bae)) (q (w 0x5e01480090022 0x1b1c6a489791081 0x1e5400080d3002e 0x5e0148009003e) (w 0x1fe434080f30d3d 0x1fb43fb8059097e 0x1e5400b87e50d5a 0x5e0048011003e))) (q (q (w 0x34d43a086831785 0x5ea013c6810a9e 0x1cdc36487830056 0x5c3c6402b8e82) (w 0x1fc01b808e802f 0x34c00283e906aa 0x1e5408d8799005f 0x4400b8789003e)) (q (w 0x142c0878d0012 0x5e00e8b5e8023 0x1400086bf12da 0x12fc013401d81a6) (w 0x25143588016804f 0x1400086e30dce 0x1bfc016801781a6 0x40244ee82e7003a)))) (q (q (q (w 0x35ac27890e2805b 0x212a019c7310e82 0xb6201bcf071e32 0x1bfc038896d1df2) (w 0xdc17788fd1182 0xb443a403784ea 0x413a887f1e0e 0x13cc871402d81a6)) (q (w 0x24e45af886d10c2 0x1bfc38286bf003a 0xb417788fd1182 0x169400f879501a6) (w 0x9d400480290022 0x763c680010f22 0x1400e802506cd 0x1e7c00080290012))) (q (q (w 0xca00ec0050b02 0x1e5406984bf0082 0x20e4418882d003e 0x1400087fd105e) (w 0x9600480110052 0x24e478680691a91 0xe9c37f870512da 0x1e8c3c685c105de)) (q (w 0x4012801f0f2a 0x9600e80090052 0x1ab402c801f0f29 0x7400480250fca) (w 0x4600580111f16 0x170417b81a913bd 0x7601480050002 0x34c00080370031)))))) (q (q (q (q (q (w 0x962348b848033 0x1e6c0eb80990f45 0xb63c680011aba 0xd54012896b030d) (w 0x1e5401683e90096 0x140148791003e 0x72012c0090022 0x7c3ca8019008e)) (q (w 0x4400291210b4a 0x26200cc7910012 0x29047fa8d6300e2 0x400c801f0f2a) (w 0x2400280252242 0x3c1a00cc78d0f22 0x23044ee802d85de 0x1e8408e87868067))) (q (q (w 0x1e5406987971dfe 0xc0008865003e 0x9400c80052242 0x1e243c680110012) (w 0x102c008c0050b02 0x1dac718879a8033 0x10c489087931ab6 0x14f459583e903f2)) (q (w 0x64400085270046 0x642ca878d0722 0x4487e80030016 0x12a47c5400b800a) (w 0x64400c800b0006 0xdfa005c01121fa 0x2c7eb401194fe 0x8e331902c8033)))) (q (q (q (w 0x3f0a012c1b51f9d 0xb458a40379312 0x2d7a016c071006e 0x147c38886b11d8e) (w 0x11ec1d083fd0dee 0x438c87282db001e 0xa4c0068d6b094a 0x96c02587310e82)) (q (w 0x12fc0eb8041066e 0x20bc41c88310036 0x34c27780050002 0x10425f803e8037) (w 0x210c77c884b1082 0x419b8293005a 0x85201bc0d3000a 0x2d7c789834d022e))) (q (q (w 0x1ac437f815504a6 0xb9c37b896d002e 0x34cc16d803305d6 0x221c4468f0704ea) (w 0xa4c069800110fe 0x158c5de4017866e 0x9d439789391ad6 0x3e7c00886f7022a)) (q (w 0x5c17784bf16e6 0xa4c069867f0002 0x9ac0194011866e 0x16741d685f103fa) (w 0xd7c0e68a4b10b2 0xb3c0078011008e 0x15ac00283370be6 0x1e6402580d30002))))) (q (q (q (q (w 0x7c3ca801b006e 0x19fc00480290016 0x9c3d2400f8f1a 0x43747e7886f004a) (w 0x4665187951696 0x240058005001e 0x43d2007c7890032 0x102c00780178016)) (q (w 0x428c16e8eb6801f 0x24c25a8b2b12c6 0x4069802d0046 0x1e4400183370526) (w 0x14005801f0f2a 0x3c29280090052 0x660058fd70f1a 0xb4031807d1089))) (q (q (w 0x1e5444180d30132 0x3f3c0128ca31a66 0xa400981d70012 0x400c8b4b21ba) (w 0xcdc149800f000a 0xf0200cc7890016 0x16241fb874912d6 0x3f3c22c84691a8e)) (q (w 0x3f1c27381d7004a 0x220c7c180130526 0x16540058001066e 0x64400290fd0952) (w 0x1e340698003001e 0x1fc401480190722 0x640c890fd0952 0x5c007800b0006)))) (q (q (q (w 0xd4c06e8ccc8017 0x18bc60d400f8096 0x40a1800e8027 0x74a007c003000a) (w 0x5e0c88035120e 0x89c2f286910b71 0x166426883ef17f6 0x69c30f40198802)) (q (w 0x1e84010401b8006 0x1e543cc879b0f46 0x40048791003e 0x17a010c79f0052) (w 0x1e4c7688e31025a 0x5c3cd876b060e 0x840c883910f1a 0xa400580030002))) (q (q (w 0x3406e90388043 0x17ec05e824503b6 0xe1c0f686430d2a 0x2bdc00c85730c4e) (w 0xc00280010286 0x662e0800b0036 0x299c63d8beb0b45 0x31cc00c8129052a)) (q (w 0x3f1c00d801f0b82 0x9a00cc00b000a 0x1e443cc87a30f42 0x7c3d287951f8e) (w 0x1401080290032 0x25b478382da8033 0x26bc37f8991097e 0x21d2011c7951fba)))))))) (q (q (q (w 0x9ac01188051766 0x63c1a18837017e 0x16c02a850d0836 0x183c50285a10aaa) (w 0x8400580050286 0xa4004801f0f22 0x6419b82930002 0x2400880191fae)) (q (w 0x112a008c0050032 0x140008a670432 0x1c1449c849c8033 0xd0c28687911fba) (w 0x6463d85a31f42 0x2c7e3811b0036 0x842e08011000a 0x3c7eb40198052))) (w 0x66008800b0032 0x2c0088029008a 0x37 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,46),(1,152),(2,115),(3,2072769),(4,249),(5,1573022),(7,128657558986911),(8,1008919579115044896),(9,932333094467477650),(10,7600779221730224848943),(11,8265073695708532645921),(12,1139533863913439264),(13,1058469070620770336),(14,76473708761182573151387820),(15,215),(20,231),(21,58654335504470252102764361519447859214),(23,41875712486704570400876634979109699615),(24,120409476563101),(29,16980295873),(51,932351236409335943),(65,2454426607009606124568040807063574),(113,1581239),(144,1013430326977052786),(147,720663361889706122),(150,10671595675),(151,8302021234748061622319),(161,14698143899),(179,1013430326574719129),(180,123708011618457),(326,1085491219952558233),(381,123155906789409),(385,557138306461838825513752363142),(387,123158188490785),(403,11946770586),(410,12953559213),(414,87971601784979),(418,123705729687699),(456,704545),(459,7140032177225303954452694742515744),(466,1013430877135839391),(512,129204562944139),(514,1085491219952836761),(668,12953313437),(686,120409141018783),(695,1139534415481012383),(704,1499250),(720,120410617757855),(754,124808731189362),(783,139098959634589),(784,120408470012063),(791,113810192195723),(857,3547439),(868,3547423),(907,1013424279059439769),(949,131954280636463),(976,136352328237113),(1073,995394484165582994),(1096,108203325476538537428508710),(1106,2941249),(1150,11806425149669892284448),(1173,106115288629401),(1198,139103322218696),(1261,116560246309013),(1281,1116998273120780461),(1325,129207784038539),(1377,123709890977992),(1429,123709622419609),(1432,1139534414675697817),(1484,299615645461810701747874029590),(1617,1761394),(1663,139102986313901),(1677,9298023808193931870364),(1699,26297162157928486757777430),(1710,113260301246479),(1719,1058469622188712090),(1767,1013397337601654926),(1768,9150670557278186635437),(1829,1085491218744606873),(1913,1013416031379914905),(1919,126456051392551),(1975,1139543211977146528),(1985,16913350874),(1989,2064602),(2005,106394770402078992993280032),(2016,257522661221303457866307723295),(2019,2039922),(2027,1917146),(2046,31435871654537908059422734),(2074,10552249226735435120654),(2077,2064618),(2106,65289705903537476936605844),(2125,8892344074405005230233),(2192,1892466)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2573984 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (w 0x6400d800f1f05 0x3e2a007c00b0022 0xa4c6a384590b42 0x2fc02a8053064e) (w 0x62400a818b0746 0x4b430f81d70f26 0x6441c8878d002e 0xa4007879b060e)) (q (w 0x3e00580030002 0x23f41d188a50af1 0x3bfc3c9879b0b12 0x43d1879f0f42) (w 0x1489087910012 0xc598801f0f2a 0x3742008c00b001e 0x392c00e895d19fe))) (q (q (w 0x6bc00291210022 0x2c00780030012 0x3dbc4ae909a8023 0x447eb40179c96) (w 0x2c00781af0ade 0x280c18140118006 0x100468d89db038e 0x62400a8b2b01ba)) (q (w 0x35bc2ae812f0242 0x6bc00280010286 0x3e2c005800f0006 0x40ea00ac0110012) (w 0xd1400980150022 0xc005800f035e 0x1e4c448879a8023 0x373a00ac79f1dfe)))) (q (q (q (w 0x2e6412b80bf00c6 0x541d187510d66 0x1e7c77f87930f36 0xbbc00183910ed6) (w 0x1e3400080290f22 0x2c00780090f46 0x6bc00b80118022 0x3e2c001800b001e)) (q (w 0x3c0088003051a 0xd140d780130016 0x16040058003001e 0x1e003800b800a) (w 0x1b2481a400fa076 0x6cc01840118e82 0x3eaa009c00b0006 0x357400387990022))) (q (q (w 0x2400f87950002 0xac04140118026 0x20144078807072e 0x1c00887e10ffe) (w 0x16940008d5d09de 0x24014801f0f2a 0xbec005801301c6 0x1c7c5800f0026)) (q (w 0x4e0038f8a8023 0x2c0d68143024d 0x296c81d40158006 0x15431085a10bca) (w 0x50c0c5801500a6 0x2c0d68005000e 0x4600980110006 0x1c3c4802f0f19))))) (q (q (q (w 0x7c3ca87990012 0x3c00580e30022 0xc400540098026 0x3e2c00482fb0322) (w 0x19c0064007800e 0xc0d6862f067a 0x1e00380110016 0x3ff4172826b1de5)) (q (w 0x1e4c2c483a31f82 0x328c3ca8fc70f46 0x2c0018005000e 0x46ae800103ae) (w 0x10143cf80e30f1a 0x1c00180290f36 0x59c00340018016 0x1e22004c00b0006))) (q (q (w 0xec7c580090002 0x6002800b1946 0x24ac38b8b2b20e9 0x148c5618863066a) (w 0x5a40dc83a50aba 0x41a2800b0a72 0xec7c58003000e 0x580051946)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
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
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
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
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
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
  intro h8 h59 h61 h72 h95 h123 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3898 u8 8) u72 72)
  have u81 := (R (R Z3899 u8 8) u72 72)
  have u33 := (R (R Z3904 u8 8) u72 72)
  have u97 := (R (R Z3905 u8 8) u72 72)
  have u50 := (R (R Z3910 u8 8) u72 72)
  have u114 := (R (R Z3911 u8 8) u72 72)
  have good : Claims4 f s2573984 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4039,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z999 82),(R u34 Z1918 34),Z2932⟩,⟨⟨(R Z347 u72 72),Z4157,(R Z347 u72 72),(R Z347 u72 72)⟩,Z1215,(R u34 Z2128 34),(R u61 Z3183 61)⟩,⟨Z588,Z1425,(R (R Z2323 u111 111) u125 125),Z3616⟩,⟨Z751,Z1644,(R u123 Z2635 123),Z3875⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4061,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1063,(R (R Z1984 u47 47) u55 55),Z2977⟩,⟨(R u65 Z446 65),Z1267,(R (R Z2191 u47 47) u59 59),Z3319⟩,⟨Z632,Z1447,Z2356,Z3686⟩,⟨Z790,Z1754,(R Z2694 u114 114),(R (R Z3915 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4105,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1107 82),Z2039,(R u127 (R u123 Z3051 123) 127)⟩,⟨Z513,(R u82 Z1322 82),Z2230,Z3462⟩,⟨Z659,(R (R Z1499 u95 95) u125 125),Z2376,Z3764⟩,⟨(R Z829 u72 72),(R u34 Z1811 34),Z2781,Z3938⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u72 72),Z4127,(R (R Z296 u66 66) u72 72),(R (R Z296 u66 66) u72 72)⟩,(R Z1176 u95 95),Z2080,(R u123 Z3100 123)⟩,⟨Z545,(R u123 Z1383 123),Z2267,Z3536⟩,⟨Z713,Z1538,(R (R Z2486 u111 111) u128 128),Z3829⟩,⟨Z949,Z1880,(R (R Z2884 u55 55) u64 64),Z3964⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4045,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1009 82),(R u98 Z1937 98),Z2946⟩,⟨⟨(R u1 Z414 1),Z4161,(R u1 Z414 1),(R u1 Z414 1)⟩,(R Z1229 u72 72),(R u98 Z2145 98),Z3195⟩,⟨Z612,Z1432,(R Z2327 u125 125),Z3620⟩,⟨(R (R Z773 u95 95) u111 111),(R (R Z1654 u95 95) u128 128),Z2652,(R (R Z3897 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4067,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1070 u81 81),(R (R Z2005 u111 111) u119 119),Z2998⟩,⟨(R u65 Z452 65),Z1280,Z2200,Z3327⟩,⟨Z645,(R u61 Z1465 61),Z2361,Z3716⟩,⟨Z806,Z1777,(R u61 Z2708 61),Z3919⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4111,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1115 82),Z2045,(R u127 (R u123 Z3061 123) 127)⟩,⟨Z524,(R u82 Z1329 82),Z2240,Z3467⟩,⟨Z665,Z1514,Z2435,Z3784⟩,⟨(R u82 Z907 82),(R u98 Z1826 98),Z2788,Z3945⟩⟩,⟨⟨⟨Z316,Z4131,Z316,Z316⟩,(R (R Z1181 u95 95) u119 119),Z2096,(R u63 (R u61 Z3125 61) 63)⟩,⟨Z550,Z1397,Z2272,Z3543⟩,⟨Z720,Z1542,Z2525,Z3848⟩,⟨Z962,Z1892,Z2904,Z3970⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4049,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1027,(R u98 Z1944 98),(R u123 Z2953 123)⟩,⟨⟨(R u1 Z421 1),Z4165,(R u1 Z421 1),(R u1 Z421 1)⟩,(R Z1234 u72 72),(R u98 Z2154 98),Z3223⟩,⟨Z616,Z1438,Z2331,Z3641⟩,⟨Z777,(R u34 Z1723 34),(R Z2673 u50 50),(R (R Z3903 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4073,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1077 18),Z2011,(R Z3012 u114 114)⟩,⟨Z486,(R u18 Z1293 18),(R u123 Z2216 123),Z3337⟩,⟨Z650,Z1479,Z2365,Z3724⟩,⟨Z813,Z1782,Z2745,Z3928⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4115,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1129,(R Z2060 u72 72),Z3071⟩,⟨Z530,Z1337,Z2254,Z3493⟩,⟨Z678,Z1528,(R (R Z2459 u47 47) u64 64),Z3792⟩,⟨Z922,(R u98 Z1836 98),(R Z2802 u114 114),Z3951⟩⟩,⟨⟨⟨Z320,Z4137,Z320,Z320⟩,Z1187,Z2109,(R u63 (R u61 Z3135 61) 63)⟩,⟨Z556,Z1402,(R u61 Z2282 61),Z3572⟩,⟨Z724,Z1551,Z2594,Z3860⟩,⟨Z970,(R Z1900 u97 97),(R (R Z2910 u119 119) u128 128),Z3976⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4055,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1051,Z1958,Z2965⟩,⟨(R u65 Z437 65),Z1247,(R u98 Z2161 98),(R (R Z3227 u125 125) u128 128)⟩,⟨Z620,Z1443,Z2342,Z3670⟩,⟨Z783,(R u98 Z1739 98),Z2690,(R (R Z3909 u8 8) u72 72)⟩⟩,⟨⟨⟨Z187,Z4077,Z187,Z187⟩,(R u18 Z1088 18),Z2017,(R Z3017 u114 114)⟩,⟨(R Z507 u66 66),(R u18 Z1303 18),Z2226,Z3439⟩,⟨Z654,(R (R Z1495 u95 95) u125 125),Z2370,Z3760⟩,⟨Z822,(R Z1793 u97 97),(R Z2751 u125 125),Z3934⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4121,(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R Z1155 u31 31) u55 55),Z2064,(R (R Z3093 u59 59) u64 64)⟩,⟨Z541,(R (R Z1366 u31 31) u59 59),Z2261,Z3505⟩,⟨Z700,Z1533,Z2476,Z3813⟩,⟨Z936,(R u98 Z1840 98),Z2878,Z3957⟩⟩,⟨⟨⟨Z343,Z4153,Z343,Z343⟩,Z1200,(R Z2116 u97 97),(R u63 (R u61 Z3139 61) 63)⟩,⟨Z562,Z1413,Z2307,Z3579⟩,⟨(R (R Z747 u31 31) u47 47),(R (R Z1628 u31 31) u64 64),(R (R Z2619 u55 55) u59 59),Z3864⟩,⟨(R u18 Z983 18),(R u34 Z1906 34),(R u61 Z2919 61),Z3980⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4040,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u82 Z1000 82),(R u34 Z1922 34),(R u123 Z2940 123)⟩,⟨⟨(R Z348 u72 72),Z4158,(R Z348 u72 72),(R Z348 u72 72)⟩,Z1217,(R u34 Z2132 34),(R u61 Z3184 61)⟩,⟨Z590,Z1426,(R Z2324 u111 111),Z3617⟩,⟨Z752,Z1646,(R u123 Z2640 123),Z3881⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4062,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1064,Z1988,(R Z2990 u50 50)⟩,⟨(R u65 Z447 65),Z1268,(R (R Z2193 u47 47) u59 59),Z3321⟩,⟨Z633,(R u61 Z1454 61),Z2357,Z3688⟩,⟨Z793,Z1763,(R Z2697 u114 114),(R (R Z3916 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4108,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1109 82),Z2040,(R u127 (R u123 Z3055 123) 127)⟩,⟨Z518,(R u82 Z1323 82),Z2231,Z3463⟩,⟨Z660,Z1500,Z2377,Z3765⟩,⟨(R u18 Z891 18),(R u34 Z1812 34),Z2782,Z3939⟩⟩,⟨⟨⟨Z300,Z4128,Z300,Z300⟩,(R (R Z1177 u95 95) u119 119),(R Z2089 u33 33),(R u123 Z3101 123)⟩,⟨Z546,(R Z1388 u95 95),Z2268,Z3539⟩,⟨Z716,Z1539,(R Z2487 u128 128),Z3830⟩,⟨Z950,Z1881,Z2897,Z3965⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4046,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1011 82),(R u98 Z1938 98),Z2947⟩,⟨⟨(R u1 Z415 1),Z4162,(R u1 Z415 1),(R u1 Z415 1)⟩,(R Z1231 u72 72),(R u98 Z2148 98),Z3220⟩,⟨Z613,Z1433,(R (R Z2328 u111 111) u125 125),Z3632⟩,⟨(R (R Z774 u95 95) u111 111),(R (R Z1655 u95 95) u128 128),Z2664,(R (R Z3900 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4068,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1071 u81 81),(R (R Z2008 u111 111) u119 119),Z3003⟩,⟨Z455,(R Z1282 u81 81),(R u123 Z2206 123),Z3328⟩,⟨Z646,(R u61 Z1466 61),Z2362,Z3719⟩,⟨Z807,Z1778,Z2732,Z3923⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4112,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z1119 82),Z2051,(R u127 (R u123 Z3062 123) 127)⟩,⟨Z525,(R u82 Z1331 82),Z2242,Z3488⟩,⟨Z666,Z1516,(R (R Z2456 u47 47) u64 64),Z3787⟩,⟨(R u82 Z910 82),(R u98 Z1827 98),Z2793,Z3946⟩⟩,⟨⟨⟨Z317,Z4132,Z317,Z317⟩,Z1182,Z2097,(R u63 (R u61 Z3126 61) 63)⟩,⟨Z551,Z1399,Z2273,Z3559⟩,⟨Z721,Z1545,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3849⟩,⟨(R Z965 u81 81),Z1893,(R (R Z2906 u119 119) u128 128),Z3971⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4050,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1038,(R u98 Z1948 98),(R u123 Z2954 123)⟩,⟨⟨(R u1 Z423 1),Z4166,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1235,(R u98 Z2157 98),(R (R Z3224 u125 125) u128 128)⟩,⟨Z617,Z1439,Z2332,Z3642⟩,⟨Z778,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2678,(R (R Z3906 u8 8) u72 72)⟩⟩,⟨⟨⟨Z139,Z4074,Z139,Z139⟩,(R u18 Z1081 18),Z2013,(R Z3013 u114 114)⟩,⟨Z497,(R u18 Z1297 18),(R Z2218 u111 111),Z3339⟩,⟨Z651,Z1481,Z2367,Z3745⟩,⟨Z815,Z1789,(R (R Z2747 u119 119) u125 125),Z3929⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4118,(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R Z1151 u31 31) u55 55),(R Z2061 u72 72),Z3086⟩,⟨Z531,Z1341,Z2255,Z3495⟩,⟨Z681,Z1529,(R (R Z2460 u47 47) u64 64),Z3794⟩,⟨Z924,(R u98 Z1837 98),(R Z2804 u114 114),Z3952⟩⟩,⟨⟨⟨Z340,Z4138,Z340,Z340⟩,Z1189,(R Z2112 u97 97),(R u63 (R u61 Z3136 61) 63)⟩,⟨Z557,Z1404,(R u61 Z2286 61),Z3575⟩,⟨Z726,Z1552,Z2604,Z3861⟩,⟨(R u18 Z971 18),(R Z1901 u97 97),Z2912,Z3977⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4056,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1053,(R (R Z1979 u47 47) u55 55),Z2966⟩,⟨(R u65 Z440 65),Z1251,(R u98 Z2163 98),(R Z3228 u125 125)⟩,⟨Z621,Z1444,Z2344,Z3680⟩,⟨Z784,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2691,(R (R Z3912 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u72 72),Z4078,(R (R Z188 u66 66) u72 72),(R (R Z188 u66 66) u72 72)⟩,(R u18 Z1089 18),Z2019,(R u127 (R u123 Z3045 123) 127)⟩,⟨(R Z509 u66 66),(R u18 Z1306 18),Z2227,Z3445⟩,⟨Z656,(R (R Z1496 u95 95) u125 125),Z2371,Z3761⟩,⟨(R Z824 u72 72),(R Z1794 u97 97),(R (R Z2752 u119 119) u125 125),Z3935⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4122,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1156,Z2067,(R (R Z3094 u59 59) u64 64)⟩,⟨Z542,(R (R Z1367 u31 31) u59 59),Z2262,Z3506⟩,⟨Z701,Z1534,(R (R Z2482 u111 111) u128 128),Z3823⟩,⟨(R Z938 u17 17),Z1850,(R (R Z2880 u55 55) u64 64),Z3958⟩⟩,⟨⟨⟨Z344,Z4154,Z344,Z344⟩,Z1210,(R u34 Z2122 34),(R u63 (R u61 Z3140 61) 63)⟩,⟨Z563,Z1421,Z2309,Z3602⟩,⟨(R (R Z748 u31 31) u47 47),(R (R Z1629 u31 31) u64 64),(R (R Z2620 u55 55) u59 59),Z3866⟩,⟨(R u18 Z985 18),(R u34 Z1911 34),Z2922,Z4034⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4041,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R u82 Z1007 82),(R u98 Z1932 98),(R u123 Z2941 123)⟩,⟨⟨(R Z349 u72 72),Z4159,(R Z349 u72 72),(R Z349 u72 72)⟩,Z1223,(R u34 Z2135 34),(R u61 Z3185 61)⟩,⟨Z597,Z1427,(R (R Z2325 u111 111) u125 125),Z3618⟩,⟨Z755,Z1649,(R Z2643 u119 119),(R (R Z3895 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4063,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1065,Z1991,Z2992⟩,⟨(R u65 Z449 65),Z1273,(R (R Z2195 u47 47) u59 59),Z3324⟩,⟨Z634,(R u61 Z1456 61),Z2358,Z3704⟩,⟨Z796,(R Z1769 u33 33),Z2700,(R (R Z3917 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4109,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1113 82),Z2042,(R u127 (R u123 Z3056 123) 127)⟩,⟨Z519,(R u82 Z1325 82),Z2233,Z3464⟩,⟨Z663,Z1503,Z2380,Z3773⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u34 Z1813 34),Z2783,Z3940⟩⟩,⟨⟨⟨Z314,Z4129,Z314,Z314⟩,(R (R Z1179 u95 95) u119 119),Z2091,Z3112⟩,⟨Z547,Z1394,Z2269,Z3540⟩,⟨Z718,Z1540,Z2488,Z3831⟩,⟨Z953,Z1886,Z2898,Z3966⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4047,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z1021,(R u98 Z1942 98),Z2948⟩,⟨⟨(R u1 Z417 1),Z4163,(R u1 Z417 1),(R u1 Z417 1)⟩,(R Z1232 u72 72),(R u98 Z2151 98),Z3221⟩,⟨Z614,Z1436,Z2329,Z3635⟩,⟨(R (R Z775 u95 95) u111 111),(R (R Z1656 u95 95) u128 128),(R Z2670 u50 50),(R (R Z3901 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4069,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1072 u81 81),(R (R Z2009 u111 111) u119 119),Z3004⟩,⟨Z471,(R Z1285 u81 81),Z2211,Z3333⟩,⟨Z647,(R u61 Z1467 61),Z2363,Z3721⟩,⟨Z809,Z1779,Z2733,Z3924⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4113,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1120 82),Z2054,(R u127 (R u123 Z3063 123) 127)⟩,⟨Z528,(R u82 Z1332 82),Z2250,Z3489⟩,⟨Z669,Z1525,(R Z2457 u47 47),Z3789⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1828 98),Z2794,Z3949⟩⟩,⟨⟨⟨Z318,Z4135,Z318,Z318⟩,Z1184,Z2102,(R u63 (R u61 Z3127 61) 63)⟩,⟨Z554,Z1400,Z2274,Z3560⟩,⟨Z722,Z1546,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3854⟩,⟨(R Z966 u81 81),Z1894,(R (R Z2907 u119 119) u128 128),Z3972⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4053,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1039,(R u98 Z1949 98),Z2958⟩,⟨⟨(R u1 Z426 1),Z4167,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1236,(R u98 Z2158 98),(R (R Z3225 u125 125) u128 128)⟩,⟨Z618,Z1440,Z2333,Z3649⟩,⟨Z780,(R u98 Z1735 98),Z2679,(R (R Z3907 u8 8) u72 72)⟩⟩,⟨⟨⟨Z175,Z4075,Z175,Z175⟩,(R u18 Z1083 18),Z2014,(R Z3015 u114 114)⟩,⟨Z498,(R u18 Z1299 18),Z2223,Z3434⟩,⟨Z652,Z1490,Z2368,Z3756⟩,⟨Z816,Z1790,(R (R Z2748 u119 119) u125 125),Z3930⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4119,(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R Z1153 u31 31) u55 55),(R Z2062 u72 72),Z3091⟩,⟨Z532,(R (R Z1363 u31 31) u59 59),Z2256,Z3496⟩,⟨Z694,Z1530,Z2472,Z3799⟩,⟨Z934,(R u98 Z1838 98),(R Z2805 u114 114),Z3955⟩⟩,⟨⟨⟨Z341,Z4139,Z341,Z341⟩,Z1191,(R Z2114 u97 97),(R u63 (R u61 Z3137 61) 63)⟩,⟨Z559,Z1407,(R u61 Z2293 61),Z3577⟩,⟨Z735,Z1606,(R (R Z2615 u55 55) u59 59),Z3862⟩,⟨(R u18 Z972 18),(R Z1903 u97 97),(R u61 Z2917 61),Z3978⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4059,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1057,(R (R Z1982 u47 47) u55 55),Z2968⟩,⟨(R u65 Z441 65),(R Z1260 u17 17),Z2166,Z3317⟩,⟨Z622,Z1445,Z2345,Z3683⟩,⟨Z787,Z1746,Z2692,(R (R Z3913 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u72 72),Z4103,(R (R Z190 u66 66) u72 72),(R (R Z190 u66 66) u72 72)⟩,(R u18 Z1094 18),Z2025,(R u127 (R u123 Z3049 123) 127)⟩,⟨(R Z510 u66 66),(R u82 Z1316 82),Z2228,Z3452⟩,⟨Z657,(R (R Z1497 u95 95) u125 125),Z2374,Z3762⟩,⟨(R Z825 u72 72),(R Z1796 u97 97),Z2753,Z3936⟩⟩,⟨⟨⟨Z281,Z4123,Z281,Z281⟩,Z1158,Z2068,(R (R Z3096 u59 59) u64 64)⟩,⟨Z543,Z1369,Z2265,Z3517⟩,⟨Z703,Z1535,(R (R Z2484 u111 111) u128 128),Z3826⟩,⟨(R Z940 u17 17),Z1852,(R (R Z2881 u55 55) u64 64),Z3959⟩⟩,⟨⟨⟨Z345,Z4155,Z345,Z345⟩,Z1212,(R u34 Z2125 34),(R u61 Z3149 61)⟩,⟨Z564,Z1423,Z2311,Z3613⟩,⟨(R (R Z749 u31 31) u47 47),(R (R Z1630 u31 31) u64 64),(R u123 Z2622 123),Z3868⟩,⟨(R u82 Z997 82),(R u34 Z1916 34),(R u61 Z2930 61),Z4035⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4044,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1008 82),(R u98 Z1936 98),(R u123 Z2942 123)⟩,⟨⟨(R u1 Z411 1),Z4160,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1226,(R u34 Z2137 34),(R u61 Z3187 61)⟩,⟨Z599,Z1428,(R (R Z2326 u111 111) u125 125),Z3619⟩,⟨Z761,(R Z1653 u95 95),Z2647,(R (R Z3896 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4064,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1069,Z1997,Z2997⟩,⟨(R u65 Z450 65),Z1274,(R (R Z2196 u47 47) u59 59),Z3325⟩,⟨Z643,(R u61 Z1457 61),Z2359,Z3706⟩,⟨Z804,(R Z1770 u33 33),(R u61 Z2705 61),Z3918⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4110,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1114 82),Z2043,(R u127 (R u123 Z3057 123) 127)⟩,⟨Z522,(R u82 Z1328 82),Z2235,Z3465⟩,⟨Z664,Z1512,Z2381,Z3774⟩,⟨(R u82 Z906 82),(R u34 Z1815 34),Z2787,Z3944⟩⟩,⟨⟨⟨Z315,Z4130,Z315,Z315⟩,(R (R Z1180 u95 95) u119 119),Z2093,(R Z3123 u128 128)⟩,⟨Z548,Z1395,Z2270,Z3542⟩,⟨Z719,Z1541,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3832⟩,⟨Z960,Z1887,Z2901,Z3969⟩⟩⟩,⟨⟨⟨⟨Z88,Z4048,Z88,Z88⟩,Z1023,(R u98 Z1943 98),(R u123 Z2952 123)⟩,⟨⟨(R u1 Z420 1),Z4164,(R u1 Z420 1),(R u1 Z420 1)⟩,(R Z1233 u72 72),(R u98 Z2152 98),Z3222⟩,⟨Z615,Z1437,Z2330,Z3639⟩,⟨(R (R Z776 u95 95) u111 111),(R (R Z1657 u95 95) u128 128),(R Z2671 u50 50),(R (R Z3902 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4070,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1074 u81 81),(R (R Z2010 u111 111) u119 119),Z3010⟩,⟨Z472,(R u18 Z1290 18),(R u123 Z2212 123),Z3335⟩,⟨Z648,Z1478,Z2364,Z3722⟩,⟨Z810,Z1781,Z2736,Z3925⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4114,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1121 82),(R Z2059 u72 72),(R u123 Z3068 123)⟩,⟨Z529,(R u82 Z1334 82),Z2253,Z3491⟩,⟨Z670,Z1527,(R (R Z2458 u47 47) u64 64),Z3791⟩,⟨Z917,(R u98 Z1829 98),Z2799,Z3950⟩⟩,⟨⟨⟨Z319,Z4136,Z319,Z319⟩,Z1186,Z2103,(R u63 (R u61 Z3128 61) 63)⟩,⟨Z555,Z1401,Z2276,Z3561⟩,⟨Z723,Z1547,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3858⟩,⟨(R Z967 u81 81),Z1898,(R (R Z2909 u119 119) u128 128),Z3975⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4054,(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z1048 u17 17),(R u98 Z1950 98),(R Z2963 u125 125)⟩,⟨(R u65 Z434 65),Z1239,(R u98 Z2160 98),(R (R Z3226 u125 125) u128 128)⟩,⟨Z619,Z1442,Z2339,Z3661⟩,⟨Z781,(R u98 Z1736 98),Z2680,(R (R Z3908 u8 8) u72 72)⟩⟩,⟨⟨⟨Z176,Z4076,Z176,Z176⟩,(R u18 Z1087 18),Z2016,(R Z3016 u114 114)⟩,⟨Z501,(R u18 Z1302 18),Z2224,Z3437⟩,⟨Z653,(R Z1494 u95 95),Z2369,Z3758⟩,⟨Z819,Z1791,(R (R Z2750 u119 119) u125 125),Z3931⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4120,(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R Z1154 u31 31) u55 55),(R Z2063 u72 72),(R (R Z3092 u59 59) u64 64)⟩,⟨Z539,(R (R Z1364 u31 31) u59 59),Z2258,Z3500⟩,⟨Z695,Z1532,Z2474,Z3800⟩,⟨Z935,(R u98 Z1839 98),Z2859,Z3956⟩⟩,⟨⟨⟨Z342,Z4140,Z342,Z342⟩,Z1197,(R Z2115 u97 97),(R u63 (R u61 Z3138 61) 63)⟩,⟨Z561,Z1412,(R u61 Z2295 61),Z3578⟩,⟨(R Z746 u47 47),Z1617,(R (R Z2616 u55 55) u59 59),Z3863⟩,⟨(R u18 Z981 18),Z1905,(R u61 Z2918 61),Z3979⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4060,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1058,(R (R Z1983 u47 47) u55 55),Z2969⟩,⟨(R u65 Z443 65),Z1262,Z2170,Z3318⟩,⟨Z630,Z1446,Z2354,Z3684⟩,⟨Z789,Z1751,Z2693,(R (R Z3914 u8 8) u72 72)⟩⟩,⟨⟨⟨Z194,Z4104,Z194,Z194⟩,(R u82 Z1103 82),Z2028,(R u127 (R u123 Z3050 123) 127)⟩,⟨Z512,(R u82 Z1319 82),Z2229,Z3460⟩,⟨Z658,(R Z1498 u125 125),Z2375,Z3763⟩,⟨(R Z827 u72 72),(R u34 Z1810 34),(R Z2778 u50 50),Z3937⟩⟩,⟨⟨⟨Z293,Z4124,Z293,Z293⟩,Z1167,Z2076,(R u123 Z3099 123)⟩,⟨Z544,(R u123 Z1371 123),Z2266,Z3521⟩,⟨Z704,Z1536,(R (R Z2485 u111 111) u128 128),Z3828⟩,⟨Z948,(R Z1877 u33 33),(R (R Z2883 u55 55) u64 64),Z3960⟩⟩,⟨⟨⟨Z346,Z4156,Z346,Z346⟩,Z1213,(R u34 Z2126 34),Z3177⟩,⟨Z565,Z1424,Z2320,Z3614⟩,⟨(R (R Z750 u31 31) u47 47),(R (R Z1631 u31 31) u64 64),(R u123 Z2634 123),Z3872⟩,⟨(R u82 Z998 82),(R u34 Z1917 34),(R u61 Z2931 61),Z4038⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
