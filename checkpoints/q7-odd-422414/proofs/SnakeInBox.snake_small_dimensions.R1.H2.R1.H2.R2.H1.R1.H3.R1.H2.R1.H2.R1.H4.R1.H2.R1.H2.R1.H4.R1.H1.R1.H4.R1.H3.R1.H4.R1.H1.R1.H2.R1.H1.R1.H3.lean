import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s2574519 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 100067235512366) (lf 155655) (lf 155655)) (lf 129204227498123) (lf 14027432139) (lf 132506990543024)) (node (node (lf 1543675923) (lf 138553498501216) (lf 1543675923) (lf 1543675923)) (lf 63225878470707) (lf 6241820755) (lf 139104127525053)) (node (lf 828750302635278484) (lf 136902151184553) (lf 105181121517887267174711324) (lf 3178821)) (node (lf 53328528793629) (lf 106115288670369) (lf 136904835915977) (lf 3187075))) (node (node (node (lf 11208302727) (lf 131953610063926) (lf 11208302727) (lf 11208302727)) (lf 7315234829) (lf 5302181903) (lf 133605831098546)) (node (lf 14161240211) (lf 3825639445) (lf 1540279456911474758) (lf 3383707)) (node (lf 87421711769747) (lf 12550824091) (lf 139103053652125) (lf 3408215)) (node (lf 1008911880453079196) (lf 127008023109831) (lf 130307900334251) (lf 1753174))) (node (node (node (lf 2885902347) (lf 123158187999296) (lf 2885902347) (lf 2885902347)) (lf 3288719375) (lf 123709085573321) (lf 139104664576181)) (node (lf 47830836371475) (lf 1396146674501828630) (lf 66526426882121) (lf 3195173)) (node (lf 8043618172539877081226) (lf 139100906021037) (lf 15101296800) (lf 3539297)) (node (lf 127005875314855) (lf 14027399367) (lf 139104127639725) (lf 119856968712216))) (node (node (node (lf 112161729912970) (lf 123159664394326) (lf 112161729912970) (lf 112161729912970)) (lf 35737416622121) (lf 120410953392339) (lf 1693419987324829752)) (node (lf 118208171532423) (lf 35737953558553) (lf 120960977617050) (lf 3408183)) (node (lf 1288047087694594070) (lf 1532079) (lf 128108608643239) (lf 3309935)) (node (lf 12416524455) (lf 129207314800843) (lf 843823) (lf 131951865233436)))) (node (node (node (node (lf 1204363) (lf 126455514972206) (lf 1204363) (lf 1204363)) (lf 837765199746654346) (lf 14832771277) (lf 64329148424243)) (node (node (lf 3422740499) (lf 138553901154406) (lf 3422740499) (lf 3422740499)) (lf 133602945179827) (lf 5973385237) (lf 139104060407996)) (node (lf 1269787) (lf 9150449853405433594024) (lf 123709890977949) (lf 3293509)) (node (lf 35736342732825) (lf 1679561) (lf 132506789159081) (lf 3416479))) (node (node (node (lf 13355835527) (lf 113262180548666) (lf 13355835527) (lf 13355835527)) (lf 15906218155) (lf 114912858267791) (lf 66528306159669)) (node (lf 86321931657363) (lf 12685058227) (lf 1540278906820018198) (lf 3375385)) (node (lf 120407060603027) (lf 35738222026797) (lf 9298167940976811278492) (lf 3359067)) (node (lf 1417385) (lf 1035945575865450695) (lf 129758144512170) (lf 1917034))) (node (node (node (lf 10403029131) (lf 136352327729216) (lf 10403029131) (lf 10403029131)) (lf 97318524510375) (lf 132506252353737) (lf 136905641074869)) (node (lf 47832447049751) (lf 101717107957927) (lf 53332287234073) (lf 3326245)) (node (lf 85837127663781805736280076) (lf 106115557073053) (lf 194620672491619) (lf 3309923)) (node (lf 127005875298439) (lf 14027399305) (lf 132507057627309) (lf 131951596797976))) (node (node (node (lf 43433863667727) (lf 136353804124246) (lf 43433863667727) (lf 43433863667727)) (lf 11216124826914795126824) (lf 120410819158163) (lf 16712106168)) (node (lf 7896026205551489900690) (lf 66524816023605) (lf 53332555817045) (lf 3359035)) (node (lf 10805829787) (lf 1433759) (lf 127558852821158) (lf 3506547)) (node (lf 15637815465) (lf 1053962173398221003) (lf 7584194665) (lf 100066161770526)))) (node (node (node (node (lf 1543626759) (lf 102266795671606) (lf 1543626759) (lf 1543626759)) (lf 1417261) (lf 14832738445) (lf 1666395090623021106)) (node (node (lf 5570453523) (lf 133057014022256) (lf 5570453523) (lf 5570453523)) (lf 133603213598867) (lf 16443416787) (lf 3260675)) (node (lf 32437673615379) (lf 1414163272303001642) (lf 121510733389981) (lf 3342663)) (node (lf 88521357631641) (lf 1630279) (lf 1925227) (lf 1245208))) (node (node (node (lf 110512261243017) (lf 126456320278586) (lf 110512261243017) (lf 110512261243017)) (lf 12684992653) (lf 114363102445710) (lf 68727597867061)) (node (lf 954862087250813074) (lf 12416622741) (lf 14430126230) (lf 3391773)) (node (lf 120407194820755) (lf 33539064438813) (lf 53332555800657) (lf 3539291)) (node (lf 1368103) (lf 1646665) (lf 1941613) (lf 2064508))) (node (node (node (lf 11476787339) (lf 123159127523406) (lf 11476787339) (lf 11476787339)) (lf 97318524477583) (lf 1728595) (lf 1117027414004367540)) (node (lf 118207768879251) (lf 12282388631) (lf 1558296054712647706) (lf 3326247)) (node (lf 6936696433977169445004) (lf 139100905906333) (lf 16242262243) (lf 3342697)) (node (lf 1384489) (lf 58829979639883) (lf 925803) (lf 100066027552796))) (node (node (node (lf 113810124955783) (lf 128657491050586) (lf 113810124955783) (lf 113810124955783)) (lf 132504104607917) (lf 133605092909203) (lf 68727329235005)) (node (lf 1253401) (lf 136901614297269) (lf 68725718605909) (lf 3522875)) (node (lf 87421577519247) (lf 1441187618913452080) (lf 1908841) (lf 3342709)) (node (lf 8560118009301034123400) (lf 1679437) (lf 7584161841) (lf 117658348077086)))) (node (node (node (node (lf 4764917767) (lf 119858981978166) (lf 4764917767) (lf 4764917767)) (lf 4094042157) (lf 5436465227) (lf 134156727894226)) (node (lf 10403111059) (lf 1089973376620322962) (lf 16443416725) (lf 3350935)) (node (lf 50031738740763) (lf 12685107379) (lf 139103322218701) (lf 3162451)) (node (lf 123705863938201) (lf 118211393167559) (lf 7181459531) (lf 1490998))) (node (node (node (lf 1006739467) (lf 138550948364346) (lf 1006739467) (lf 1006739467)) (lf 1433647) (lf 53331750412361) (lf 139104933028083)) (node (lf 30238650343447) (lf 9002857885867424759956) (lf 53332287348821) (lf 3440927)) (node (lf 6862900449933387776138) (lf 35738221912093) (lf 1585320401054597152) (lf 3408225)) (node (lf 56628540203047) (lf 7047094345) (lf 139104396091627) (lf 102264782405656))) (node (node (node (lf 13624500363) (lf 133054732320846) (lf 13624500363) (lf 13624500363)) (lf 11745419407) (lf 63228026216531) (lf 66528305946681)) (node (lf 118207768879239) (lf 1515577) (lf 121510733439131) (lf 3162419)) (node (lf 8117414155484147122316) (lf 1581239) (lf 57731273252903) (lf 3342701)) (node (lf 3825606697) (lf 113813212455051) (lf 876647) (lf 119857237147676))) (node (node (node (lf 927828394254614662) (lf 126458870415456) (lf 927828394254614662) (lf 927828394254614662)) (lf 1080969475564863656) (lf 1089990970819895442) (lf 1711436585126035516)) (node (lf 101715631349911) (lf 106115288703129) (lf 53332555767837) (lf 3440961)) (node (lf 720663361889681550) (lf 12953559225) (lf 13282160193960348811304) (lf 3424633)) (node (lf 58827831861259) (lf 6241787981) (lf 132507057660081) (lf 128653464518686))))) (node (node (node (node (node (lf 141838208024582) (lf 102266258800686) (lf 141838208024582) (lf 141838208024582)) (lf 129205167055019) (lf 14832738507) (lf 132506722107568)) (node (node (lf 1812111379) (lf 128658296356966) (lf 1812111379) (lf 1812111379)) (lf 63225610002451) (lf 7852433491) (lf 139104597410012)) (node (lf 828746454143238280) (lf 136902151184537) (lf 123709890978005) (lf 3195205)) (node (lf 35736342749209) (lf 869298094524989600) (lf 136904835915945) (lf 3219847))) (node (node (node (lf 13355786375) (lf 136351656640566) (lf 13355786375) (lf 13355786375)) (lf 11879686315) (lf 12322785372643846045710) (lf 2007157)) (node (lf 14161436819) (lf 7852204085) (lf 12617969311018801217558) (lf 3244303)) (node (lf 87421711769739) (lf 846779546229620890) (lf 9298167940976811344076) (lf 3424599)) (node (lf 1008911880453079192) (lf 118211393151111) (lf 130307900137643) (lf 1785946))) (node (node (node (lf 5033385995) (lf 126456722931776) (lf 5033385995) (lf 5033385995)) (lf 3154468903) (lf 132505178595529) (lf 134706483601589)) (node (lf 47832446984211) (lf 1396146674501730326) (lf 66526426882073) (lf 3227941)) (node (lf 1286173) (lf 139100906021021) (lf 123709823778976) (lf 3162467)) (node (lf 127004935774343) (lf 15638012103) (lf 130307900154029) (lf 123155503644696))) (node (node (node (lf 1171471) (lf 126458199326806) (lf 1171471) (lf 1171471)) (lf 62126769446959) (lf 133605092925651) (lf 136905641238713)) (node (lf 118209782145159) (lf 66524816023607) (lf 120960977551514) (lf 3424567)) (node (lf 1288047087694594062) (lf 1532063) (lf 128108608413863) (lf 3359091)) (node (lf 15637749927) (lf 120410416439435) (lf 647215) (lf 136349911810076)))) (node (node (node (node (lf 9799024774) (lf 128654538260526) (lf 9799024774) (lf 9799024774)) (lf 1053944579064430763) (lf 15906513101) (lf 1666395641519816786)) (node (node (lf 5570224147) (lf 131957099724906) (lf 5570224147) (lf 5570224147)) (lf 133603213615283) (lf 6241820693) (lf 3162371)) (node (lf 32437673631771) (lf 1531963) (lf 139103053766869) (lf 3342661)) (node (lf 53328528777241) (lf 1745097) (lf 1080992019110232232) (lf 3441021))) (node (node (node (lf 11208417415) (lf 117660227125306) (lf 11208417415) (lf 11208417415)) (lf 12685025453) (lf 113813078204559) (lf 68727329415253)) (node (lf 99516339626131) (lf 12148170901) (lf 118211661586583) (lf 3490073)) (node (lf 102814874558603) (lf 35738222026781) (lf 9298154428528259072156) (lf 3391835)) (node (lf 1482921) (lf 963883583378350214) (lf 1062978719843958954) (lf 1966192))) (node (node (node (lf 11476770955) (lf 138551351017536) (lf 11476770955) (lf 11476770955)) (lf 11879702699) (lf 1008921229322191048) (lf 139104664330421)) (node (lf 47832446984199) (lf 101717107957911) (lf 66526963769369) (lf 3162407)) (node (lf 103914654638235) (lf 139101174472877) (lf 133606435250403) (lf 3342691)) (node (lf 819750800968704134) (lf 15638012041) (lf 1080994218401956012) (lf 136349643374616))) (node (node (node (lf 9961593105863866925062) (lf 138552827412566) (lf 9961593105863866925062) (lf 9961593105863866925062)) (lf 132503030849709) (lf 133604958691475) (lf 16712007864)) (node (lf 7896026202252887867526) (lf 66524816023593) (lf 53332555817037) (lf 3391803)) (node (lf 88521357582479) (lf 864793395251757214) (lf 1044962122311188646) (lf 3539315)) (node (lf 12416524425) (lf 981897982156300426) (lf 7584194641) (lf 102265185058846)))) (node (node (node (node (lf 2617368583) (lf 105565330604086) (lf 2617368583) (lf 2617368583)) (lf 3288703019) (lf 15906480269) (lf 134706483716307)) (node (node (lf 10134659219) (lf 136355548954736) (lf 10134659219) (lf 10134659219)) (lf 837769598330101906) (lf 14295916693) (lf 3285391)) (node (lf 50029859659795) (lf 1414163272303001626) (lf 139103053766813) (lf 3162443)) (node (lf 123705863954589) (lf 47834058006599) (lf 7315742795) (lf 1277980))) (node (node (node (lf 92369178402950) (lf 128655343566906) (lf 92369178402950) (lf 92369178402950)) (lf 15906349229) (lf 113813011087502) (lf 13724918087124272185396)) (node (lf 954862087519248530) (lf 16443187381) (lf 118211594469526) (lf 3490077)) (node (lf 120407194820747) (lf 68723570860077) (lf 1585320401323098192) (lf 3244381)) (node (lf 30239724216359) (lf 5436416071) (lf 68727060930667) (lf 85772107743256))) (node (node (node (lf 13624270987) (lf 126457662455886) (lf 13624270987) (lf 13624270987)) (lf 11879702671) (lf 50033618231379) (lf 1135041812513849524)) (node (lf 87421443301511) (lf 100617327796375) (lf 1558296054712582170) (lf 3244331)) (node (lf 8117288054694580748428) (lf 7084401006900703232156) (lf 1892455) (lf 3178861)) (node (lf 3288670247) (lf 12175328513094859710474) (lf 925799) (lf 102265050841116))) (node (node (node (lf 113811198697607) (lf 131956025983066) (lf 113811198697607) (lf 113811198697607)) (lf 132504104607913) (lf 133605361344659) (lf 1711436585663037532)) (node (lf 84628054252200188107210772) (lf 136902151184567) (lf 68725718605901) (lf 3350935)) (node (lf 10671579287) (lf 1441187618913452064) (lf 66528037642343) (lf 3252619)) (node (lf 1400875) (lf 5436448843) (lf 7583965233) (lf 119857371365406)))) (node (node (node (node (lf 4765048839) (lf 123157516910646) (lf 4765048839) (lf 4765048839)) (lf 3288702989) (lf 5436465223) (lf 134156727894194)) (node (lf 12013723795) (lf 1482805) (lf 1098999269653364884) (lf 3449251)) (node (lf 50031738707987) (lf 12685107371) (lf 123709890863261) (lf 3277139)) (node (lf 123708011454621) (lf 127007486189767) (lf 7181459499) (lf 1523770))) (node (node (node (lf 1812062219) (lf 113262583201856) (lf 1812062219) (lf 1812062219)) (lf 26941189349415) (lf 62128917192783) (lf 136905641320661)) (node (lf 47830836387863) (lf 1499191) (lf 53332287348809) (lf 3490079)) (node (lf 8043492070650799079562) (lf 68723839311917) (lf 123709890896033) (lf 3440993)) (node (lf 56628540137479) (lf 5436416009) (lf 132507057873101) (lf 105563317338136))) (node (node (node (lf 7453250302387237781643) (lf 136353267253326) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 792729753094504590) (lf 63227757748243) (lf 1693419988130267224)) (node (lf 118209782161559) (lf 35737953558581) (lf 120410684874907) (lf 3277107)) (node (lf 8117414157133615890572) (lf 1581231) (lf 6913024071) (lf 3211631)) (node (lf 3288670217) (lf 129207314784459) (lf 876623) (lf 123155772080156))) (node (node (node (lf 927837191354310794) (lf 128657893703776) (lf 927837191354310794) (lf 927837191354310794)) (lf 1466419) (lf 1089990970954113170) (lf 139104664527069)) (node (lf 101715631349897) (lf 136902151184565) (lf 68725987057741) (lf 3506497)) (node (lf 1318945) (lf 12953559201) (lf 136905372803303) (lf 3449251)) (node (lf 10994736874783114616842) (lf 7315529805) (lf 132506789224625) (lf 131951999451166))))) (node (node (node (node (node (lf 1138823) (lf 105564793733166) (lf 1138823) (lf 1138823)) (lf 129204361715851) (lf 15906480331) (lf 1085497268139327664)) (node (node (lf 3422724115) (lf 131956831289446) (lf 3422724115) (lf 3422724115)) (lf 11289920813158069854226) (lf 6241853525) (lf 139104597409980)) (node (lf 828750302635278472) (lf 136901614182553) (lf 123709890977997) (lf 3227973)) (node (lf 53328528793625) (lf 630857) (lf 136905372803273) (lf 3375485))) (node (node (node (lf 10134610055) (lf 138550679928886) (lf 10134610055) (lf 10134610055)) (lf 12684992683) (lf 114912858300615) (lf 68727597867123)) (node (lf 7748434236364146507923) (lf 4094074901) (lf 1540279456911474710) (lf 3178773)) (node (lf 120407194837147) (lf 1548349) (lf 8265136760400524181660) (lf 3490135)) (node (lf 434221) (lf 127007486173319) (lf 129207851638955) (lf 1835104))) (node (node (node (lf 5033517067) (lf 128655746220096) (lf 5033517067) (lf 5033517067)) (lf 3154468879) (lf 132506252353743) (lf 139104933028053)) (node (lf 30238650327047) (lf 1396146124410372118) (lf 66526963769429) (lf 3260709)) (node (lf 51129237069845) (lf 106115557138589) (lf 15101198496) (lf 3195235)) (node (lf 127005875364007) (lf 13490512009) (lf 139104396091597) (lf 126454038577176))) (node (node (node (lf 43432789794827) (lf 128657222615126) (lf 43432789794827) (lf 43432789794827)) (lf 62126769446957) (lf 118211795902611) (lf 16712106216)) (node (lf 6715326495144419672198) (lf 66524279136297) (lf 120410617757850) (lf 3506487)) (node (lf 1288047087694561294) (lf 1499311) (lf 127008828350631) (lf 3391859)) (node (lf 12416589993) (lf 129206509461643) (lf 13503521123394619293742) (lf 138548935098396)))) (node (node (node (node (lf 1006706695) (lf 131953073193006) (lf 1006706695) (lf 1006706695)) (lf 1053937981860438154) (lf 14027432077) (lf 1666395641519816754)) (node (node (lf 3422773267) (lf 136355146301546) (lf 3422773267) (lf 3422773267)) (lf 133602810945683) (lf 7852433429) (lf 3187075)) (node (lf 50029859676187) (lf 33539064487979) (lf 121510733455517) (lf 3211591)) (node (lf 53330676293661) (lf 1745101) (lf 1117020816129196200) (lf 3539325))) (node (node (node (lf 13355901063) (lf 119859250413626) (lf 13355901063) (lf 13355901063)) (lf 11879686285) (lf 114363102478534) (lf 68727329415221)) (node (lf 99516339658901) (lf 16443154611) (lf 14430126278) (lf 3522841)) (node (lf 120407060603019) (lf 68723839311931) (lf 9298167940976408625308) (lf 3440987)) (node (lf 1482925) (lf 1035941177416278150) (lf 129758144315562) (lf 1982578))) (node (node (node (lf 13624254603) (lf 117661569302606) (lf 13624254603) (lf 13624254603)) (lf 97318524510351) (lf 1080978823360118984) (lf 1135043461982863572)) (node (lf 87421443301523) (lf 12416639143) (lf 1794139) (lf 3211559)) (node (lf 103914386186389) (lf 139101174472861) (lf 15705358563) (lf 3211625)) (node (lf 1035927981128999046) (lf 1044949476249747592) (lf 1135037413930401964) (lf 138548666662936))) (node (node (node (lf 113810124955787) (lf 123159932829786) (lf 113810124955787) (lf 113810124955787)) (lf 132503030849705) (lf 133605361377491) (lf 136905574121656)) (node (lf 7896026205551489900678) (lf 66524816023577) (lf 68725987057755) (lf 3440955)) (node (lf 10805829783) (lf 1581121) (lf 127558852591782) (lf 3277173)) (node (lf 15637881001) (lf 1053955576194228362) (lf 7584194609) (lf 105563719991326)))) (node (node (node (node (lf 4764852231) (lf 113261912113206) (lf 4764852231) (lf 4764852231)) (lf 4094009387) (lf 8707854109071898132620) (lf 134706483585203)) (node (node (lf 10403094675) (lf 138554572243056) (lf 10403094675) (lf 10403094675)) (lf 1089973376620331187) (lf 16443482325) (lf 3293443)) (node (lf 32437673615371) (lf 1414163272302936090) (lf 139103322218709) (lf 3342667)) (node (lf 123705863954585) (lf 43435608825863) (lf 7315742763) (lf 1294366))) (node (node (node (lf 109962438189190) (lf 131953878499386) (lf 109962438189190) (lf 109962438189190)) (lf 15906218125) (lf 1712209) (lf 13724936101522781667380)) (node (lf 1237015) (lf 12685058197) (lf 14430027926) (lf 3359007)) (node (lf 120409073868947) (lf 68723570860061) (lf 1585320401323098144) (lf 3318163)) (node (lf 56628540153895) (lf 5973286983) (lf 68726792233005) (lf 86871619387416))) (node (node (node (lf 11476885643) (lf 128656685744206) (lf 11476885643) (lf 11476885643)) (lf 11745452199) (lf 63227757764691) (lf 1135043461982617780)) (node (lf 118208171548823) (lf 12282290327) (lf 1558295504352788506) (lf 3326251)) (node (lf 8117414157133615939732) (lf 9298023808194401697964) (lf 7047274567) (lf 3244397)) (node (lf 3825541159) (lf 120410416455883) (lf 925775) (lf 105563585773596))) (node (node (node (lf 113811198828687) (lf 136354072559706) (lf 113811198828687) (lf 113811198828687)) (lf 864788446912544936) (lf 981902380739747986) (lf 1711436585663037500)) (node (lf 84628054252200188107210760) (lf 136901614297257) (lf 68725718605853) (lf 3375425)) (node (lf 10671579279) (lf 1441187618913386528) (lf 66527500755017) (lf 3375481)) (node (lf 32438747504683) (lf 6241755211) (lf 132507057856721) (lf 123155906297886)))) (node (node (node (node (lf 9597689991) (lf 126456051843126) (lf 9597689991) (lf 9597689991)) (lf 7315267629) (lf 5436465167) (lf 134156727763122)) (node (lf 14161207443) (lf 4094074931) (lf 1761367) (lf 3514795)) (node (lf 50031738707979) (lf 103916399648923) (lf 139103322218653) (lf 3342675)) (node (lf 123708011454617) (lf 127008023060679) (lf 7181262891) (lf 1572928))) (node (node (node (lf 2885804043) (lf 117660629778496) (lf 2885804043) (lf 2885804043)) (lf 3288719403) (lf 123709085573325) (lf 136905641320629)) (node (lf 47832447000599) (lf 31339772796951) (lf 66526963769431) (lf 3522847)) (node (lf 8043618172539944263826) (lf 68723839311901) (lf 15101296848) (lf 3490145)) (node (lf 10847144907794660253702) (lf 7047159881) (lf 132507057873069) (lf 113259898847256))) (node (node (node (lf 95118293049483) (lf 138552290541646) (lf 95118293049483) (lf 95118293049483)) (lf 1450033) (lf 12470404365078758055954) (lf 1693419988130267192)) (node (lf 118208171532435) (lf 66524279136309) (lf 120960977617098) (lf 3309875)) (node (lf 1302559) (lf 1581215) (lf 6912794663) (lf 3244399)) (node (lf 7046832169) (lf 120410282221707) (lf 876591) (lf 126454307012636))) (node (node (node (lf 927837191354310790) (lf 131956428636256) (lf 927837191354310790) (lf 927837191354310790)) (lf 63225878454323) (lf 1744981) (lf 139104664527037)) (node (lf 6789122479188201341064) (lf 136901614280857) (lf 68725987057693) (lf 3522881)) (node (lf 18144022470681) (lf 12953526449) (lf 132506789404873) (lf 3506553)) (node (lf 129204361732267) (lf 5436448781) (lf 132506990739664) (lf 136350046027806))))) (node (node (node (node (node (lf 1204359) (lf 123156980039726) (lf 1204359) (lf 1204359)) (lf 129205167022219) (lf 13758980237) (lf 1990771)) (node (node (lf 1812127763) (lf 136354877866086) (lf 1812127763) (lf 1812127763)) (lf 11289920815357093109778) (lf 7852466261) (lf 139104597278908)) (node (lf 828750302635262088) (lf 7084382990303170461848) (lf 139103322218715) (lf 3260741)) (node (lf 53330676293663) (lf 178126521466952) (lf 136905372803241) (lf 3391869))) (node (node (node (lf 11208351879) (lf 105565599039546) (lf 11208351879) (lf 11208351879)) (lf 11611234445) (lf 114912858300559) (lf 66528306159701)) (node (lf 10182981059645553156114) (lf 12416622771) (lf 1540279456911376406) (lf 3277077)) (node (lf 102814874558611) (lf 35738222026805) (lf 9298167940976811344028) (lf 3539287)) (node (lf 160532187676712) (lf 127008023044231) (lf 129758144512202) (lf 1884262))) (node (node (node (lf 9597722763) (lf 131954281152576) (lf 9597722763) (lf 9597722763)) (lf 3154436111) (lf 132506252353741) (lf 139104933028021)) (node (lf 47830836371463) (lf 12416639155) (lf 66526963769417) (lf 3309861)) (node (lf 85837127663781805736280084) (lf 139101174472885) (lf 1859683) (lf 3228003)) (node (lf 127005338427527) (lf 15638077641) (lf 139104396091565) (lf 128653061865496))) (node (node (node (lf 43432789794823) (lf 131955757547606) (lf 43432789794823) (lf 43432789794823)) (lf 62126769446953) (lf 133605361361107) (lf 136905574121656)) (node (lf 7895918115861830975622) (lf 66524279136281) (lf 1810525) (lf 3522871)) (node (lf 1288046537603203086) (lf 1499295) (lf 127558852821190) (lf 3424627)) (node (lf 11879653513) (lf 129207314768011) (lf 1974385) (lf 95668115193886)))) (node (node (node (node (lf 2617319431) (lf 136351119769646) (lf 2617319431) (lf 2617319431)) (lf 1053944578930204810) (lf 15906611405) (lf 1666395641519685682)) (node (node (lf 5570256915) (lf 138554169589866) (lf 5570256915) (lf 5570256915)) (lf 133602945163411) (lf 14832804051) (lf 3227907)) (node (lf 50031738724379) (lf 33539064487963) (lf 139103053766861) (lf 3293511)) (node (lf 53330676293657) (lf 14228750536) (lf 1117024664621220008) (lf 3383707))) (node (node (node (lf 13356032135) (lf 123157785346106) (lf 13356032135) (lf 13356032135)) (lf 15906250925) (lf 114363102478478) (lf 68727597867093)) (node (lf 117108525703317) (lf 12685090997) (lf 118211594469526) (lf 3244315)) (node (lf 120409073885339) (lf 68723570860085) (lf 1843297) (lf 3490139)) (node (lf 12081004712) (lf 1035945575462789254) (lf 129207784521898) (lf 2031736))) (node (node (node (lf 10403045515) (lf 119860592590926) (lf 10403045515) (lf 10403045515)) (lf 11879702695) (lf 1080987069898653896) (lf 1135043461982863540)) (node (lf 100615582834835) (lf 12282388647) (lf 1558296054712647754) (lf 3309863)) (node (lf 121508719730837) (lf 139100905971869) (lf 16242229475) (lf 3309929)) (node (lf 1035927981531652230) (lf 1663051) (lf 1135039063399170220) (lf 86871887822876))) (node (node (node (lf 113811198697611) (lf 126458467762266) (lf 113811198697611) (lf 113811198697611)) (lf 132504104607919) (lf 120410953375891) (lf 2072701)) (node (lf 7896026205551422750854) (lf 66524279021593) (lf 53332555816989) (lf 3506491)) (node (lf 10805829775) (lf 35738222010417) (lf 127008761233574) (lf 3309941)) (node (lf 15637749897) (lf 1053962173263995018) (lf 7584161873) (lf 113260301500446)))) (node (node (node (node (lf 2617434119) (lf 117659958689846) (lf 2617434119) (lf 2617434119)) (lf 7315234859) (lf 1695823) (lf 133605898215603)) (node (node (lf 14161191059) (lf 138555109113976) (lf 14161191059) (lf 14161191059)) (lf 1089973376486105234) (lf 14832803989) (lf 3326211)) (node (lf 50029859659787) (lf 1414162721943142426) (lf 123709890928797) (lf 3359055)) (node (lf 106113677893785) (lf 12027736546106405347334) (lf 59930564976683) (lf 1425454))) (node (node (node (lf 1138699) (lf 136351925076026) (lf 1138699) (lf 1138699)) (lf 8707709976289488486540) (lf 53331750412365) (lf 13724936103172250435636)) (node (lf 17044108140563) (lf 16443220149) (lf 118211594469526) (lf 3408159)) (node (lf 120409073868939) (lf 68723839311925) (lf 1585320401323032608) (lf 3375457)) (node (lf 30239724199943) (lf 5973352521) (lf 13429734148749316948012) (lf 100065759117336))) (node (node (node (lf 13624369291) (lf 131955220676686) (lf 13624369291) (lf 13624369291)) (lf 11745452175) (lf 63228026200147) (lf 2039929)) (node (lf 100615582834823) (lf 828762948696850582) (lf 121510733439179) (lf 3211569)) (node (lf 8117414157133615939724) (lf 1581243) (lf 7047274535) (lf 3309933)) (node (lf 7046766631) (lf 129206509478091) (lf 925743) (lf 113260167282716))) (node (node (node (lf 783713206178758790) (lf 138553095848026) (lf 783713206178758790) (lf 783713206178758790)) (lf 1080961229026328744) (lf 1089988771796639890) (lf 1711436585662906428)) (node (lf 101715094462613) (lf 136901614297241) (lf 68725987057749) (lf 3408193)) (node (lf 10671546511) (lf 1441187618644951072) (lf 66527500754985) (lf 3408249)) (node (lf 58827831894059) (lf 7315497035) (lf 132507057856689) (lf 126454441230366)))) (node (node (node (node (lf 10134560903) (lf 128655075131446) (lf 10134560903) (lf 10134560903)) (lf 7315365933) (lf 5302214671) (lf 1099011914909499570)) (node (lf 12013756563) (lf 7852171315) (lf 48934106587159) (lf 3547567)) (node (lf 85232590957988797898440714) (lf 12550824107) (lf 139103053717661) (lf 3359063)) (node (lf 864779649745649816) (lf 127007083520135) (lf 130307900334283) (lf 1687630))) (node (node (node (lf 5033287691) (lf 119859653066816) (lf 5033287691) (lf 5033287691)) (lf 3288719399) (lf 132505178595533) (lf 139104664576213)) (node (lf 30238650327059) (lf 1396146674501828646) (lf 53332287348761) (lf 3178789)) (node (lf 8043618172539944263818) (lf 139100906021045) (lf 123709823778976) (lf 3514795)) (node (lf 127005338443943) (lf 7047028745) (lf 139104127639757) (lf 117657945423896))) (node (node (node (lf 112711552966797) (lf 119861129461846) (lf 112711552966797) (lf 112711552966797)) (lf 35737416622125) (lf 12470512453668838203410) (lf 1693419988130136120)) (node (lf 118209782145171) (lf 35737953558569) (lf 990912328639266970) (lf 3359031)) (node (lf 17044242358287) (lf 1532087) (lf 128108608643271) (lf 3285391)) (node (lf 11879653543) (lf 129206375243915) (lf 843855) (lf 128653330300956))) (node (node (node (lf 1204243) (lf 136354475212896) (lf 1204243) (lf 1204243)) (lf 32439284424723) (lf 5973385299) (lf 139104664395965)) (node (lf 720660063086346376) (lf 106115288604825) (lf 105180088500219139439820828) (lf 3547567)) (node (lf 35736342749213) (lf 12953460897) (lf 132506789404841) (lf 3539321)) (node (lf 129205167038635) (lf 7315628109) (lf 132506990739632) (lf 138549069316126))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x22663cb82630f39 0x226e2e985d510a5 0x10ba44ec5d30f4d 0xf04217489f886a) (w 0x36400548a18866 0x22142eb88089147 0x174c2f0880c9013 0x1e3c35a48099012)) (q (w 0x584452c6f50d6b 0x22a626587c4914f 0x61c455c11902c1 0x22b643a87fd106e) (w 0x1bf2457c05100ed 0x22a443c46fd8d3e 0x1a7437d48a9910e 0x1de2458c6bb06ee))) (q (q (w 0x22d637c88b38ef6 0x20ba45bc3770cba 0x152c2b348b98232 0x22f63bd873a9177) (w 0x197c29c87798ef2 0x23060c38538917f 0x230e43781191061 0x1cda462c0250015)) (q (w 0x1e3c3ba48c78d6a 0x1ba63c786e89193 0x1372464c8c90dbd 0xf1c2c748cb87c2) (w 0x233e0f1858e919b 0x2a468c0250861 0xf641c748d380a6 0x1af634f86bc91ab)))) (q (q (q (w 0x22aa46bc6130b4d 0x236e0c388d98192 0x12d246ec32b0fc1 0x176444248df81b2) (w 0x4640b148e18ba2 0x1e92472c18711c7 0xe843d348e7830e 0xa4400548e98f42)) (q (w 0x1b663c086d891d7 0x23b60d382850d7e 0xdc2477c2e3057d 0xacc32a48f1865a) (w 0x23d61e084b491e7 0x23de0c280b902c9 0x1a1247cc2a70525 0x1bd247dc2250452))) (q (q (w 0xdcc18888fd8dd2 0x210247fc187065a 0x212a480c1970332 0x240e41f88410a0e) (w 0x1f7a482c5b90bf9 0x241e3ec87d707c2 0x1c12484c34d02ad 0x13fc1c387330ee6)) (q (w 0x242e0e2856889ff 0x592486c5b90b4d 0x6ba487c375114a 0x1e2439c491185f2) (w 0x11142a249138f0e 0x245e2c28664922b 0x1f9e1ae835b0fcd 0x1cf248cc6a10f09))))) (q (q (q (q (w 0x246e37d873d8e7e 0x11242a2491d8a6e 0x24861a381ae923f 0xb0c34dc69b0dc5) (w 0x248e46385368dc7 0x24963c387890ded 0x249e094812d0015 0x49e093812b0015)) (q (w 0x1cdc095c78f0e51 0x24ae34e86ee9253 0x1adc375c7890dd5 0x24ae495872e925b) (w 0x49e09389271059 0x2202497c12b0f09 0x1a6438549318a26 0x24d636483871267))) (q (q (w 0x145449bc441071d 0x24e62a085450a32 0x24da49dc3a10859 0x14541c749378a0a) (w 0xbfc488493d8a32 0x143c1ea84e2927f 0x250e23684ac9283 0x4f24a2c06d0015)) (q (w 0xe3a09ec13f0012 0x1e3c36f413f887a 0x251e46482c28dbf 0x1bd24a4c8b50cbd) (w 0x2536161894b8dbe 0x1b924a7c27b0625 0x1aec16189518d3a 0x25563bd872292a7)))) (q (q (q (w 0x256625389578d72 0x1dd438fc78f0e3d 0x257634d86b892b7 0xe3a4afc09901dd) (w 0x12f441149618a1e 0x1cda4b1c81b102e 0x1e243c349658e3e 0x1a7634e86ba8f0f)) (q (w 0x21fa35dc1e3035d 0x259e40d884105c6 0x1b1414386930db5 0x25a638083868d27) (w 0x25ae3fd85d50fdd 0x25b62eb85e10af1 0x25be42385d51075 0x1a660d386990d91))) (q (q (w 0xa861c382a10e16 0x1382364c3e309c5 0x18e43344971813a 0x25d648d837492e7) (w 0x1b82101c2030b59 0xf8c00549778dd6 0x25ee31c861a92f3 0x2a4bec54b0b51)) (q (w 0x1e3c38b41318262 0x25fe3c4872a8e2f 0xe8421849818e42 0x261631c86649307) (w 0x261e433857b10c5 0x26260df857f0ad9 0x10c4216805300ed 0x26364ac81649317)))))) (q (q (q (q (q (w 0x1fe24c7c3e309b9 0x1fba4c8c7fb0ba2 0x1fe24c9c7f70bbe 0x1f924cac7ef0bb6) (w 0x1f724cbc32d0656 0x20ea4ccc8310656 0x2016402899b8bc6 0x218a4cec8b102c9)) (q (w 0x21b24cfc84d0bbe 0x16aa4d0c7db021a 0x268e1eb81fd0b86 0x180a4d2c4650961) (w 0x16324d3c1df03c6 0x26a630085ff078e 0x26ae2ec85d31115 0x20c43fb810b0fb9))) (q (q (w 0x222c2ee880c935b 0x175c2e8880a901b 0x16b42a8480b901a 0x177443d480d80ae) (w 0x21b2403c8071117 0x26be3ed888109ea 0x26c611282330b59 0x113a4d9c40b0b9d)) (q (w 0x2a4dac38b071a 0xe9421849b7805a 0xcd40fb83149373 0x1d9e3bd87669377) (w 0x10041f7477b8dda 0x1e3e3c78762937b 0x270630689bf8dea 0x180c2ff840b0b99)))) (q (q (q (w 0x27162c686029387 0x271e0d481ad0611 0xdca4e4c1e504e9 0x11841c749cb924a) (w 0x1d943c486e0939b 0x1d8e48c8762939f 0x2a48cc0711289 0x10c24a2c0e101ba)) (q (w 0x1e1c3bb49d1886a 0x275611181ae93a7 0xc4a4ebc6f506e5 0x7940d749d991fa) (w 0x27763c0868a93b7 0x277e0d380030d7e 0x197a4f0c6270cbd 0x18943fe49e38996))) (q (q (w 0x1d963c4876493cb 0x2a4f3c78f0ee9 0x1da4f4c07300de 0x21124f5c131009e) (w 0x1ffa4f6c88d05c6 0x1a2c00149e593ca 0xf041d7468b8d1a 0x27be01684308d1b)) (q (w 0x19824f8c6250c1d 0x10ba464c2c31192 0x6ba346c4330d1a 0x123c29649f384da) (w 0xb8417187ca93eb 0x27e647e831493ef 0x203e41b81f7101d 0x2a4fdc443071d))))) (q (q (q (q (w 0x1a7c37849fd8132 0x1bc617389e28d3f 0x16ba4f1c6e90f09 0x10ca4ffc05500ae) (w 0xf1c2254a0187c2 0x16ba501c5ff0c02 0x16a2502c05100a6 0x188c3064a078b72)) (q (w 0x188c19286869413 0x28364bb82be9417 0x1fb2507c5b90d05 0x1541044a1185c6) (w 0x258628589609427 0x11bc2724a1589ba 0x3442574a17826a 0x286e31186869433))) (q (q (w 0xadc3414a1d89ce 0xadc3284a1f8d12 0xc4a510c6890d06 0xaa41494a238502) (w 0x289e2488476944b 0x2a514c5f90b95 0x17f2515c0d3019a 0x9743014a2d8afa)) (q (w 0x28c624a8688945f 0x1c4a38cc7810e31 0x189442e47138f02 0x4c609888749467) (w 0x14f249bc503126d 0xf842724a35888a 0x28e62b8856a946f 0x1eaa51dc6450d0d)))) (q (q (q (w 0x16cc33c426384c6 0x28fe32a861a947b 0x1a0c34482b7035d 0x290e17388489483) (w 0x1392522c3990969 0xe842194a4788da 0x292e1cc838e9493 0x1f52526c505071d)) (q (w 0x251c32e4a4f866a 0x29461cc842c928f 0x163213cc1ad04f1 0x294e2fe860103d2) (w 0x12da52ac22b06a5 0xf041c74a578746 0x296e247838e94b3 0x199433582b30ca5))) (q (q (w 0x29362818a4c94bb 0x150252fc4c30cbd 0xa9c1834a6182da 0x19a40f6858a94c7) (w 0x8cc2e5458b8cca 0x4fa2e5c6830d0e 0x1114216413f8882 0x1a843c2867894cb)) (q (w 0xc4ee87008d43 0xadc32a49dd870e 0x11241c74a678cfe 0x1514204854094d3) (w 0x24d649a81a694d7 0x14d2536c3250d11 0xe34294497592ea 0x11b425845278a4e))))))) (q (q (q (q (q (q (w 0x29be24a86188a53 0x2a538c46709c2 0xf842164a73804e 0x29de283868694eb) (w 0x29e633281ed0cd1 0x2a349c693034d 0x14d253dc0df01c6 0x2ec0b04a7d918e)) (q (w 0x2a062b2854e94ff 0x15b2541c7890d6d 0xc52542c3c70782 0x15c1f64a87925a) (w 0x592544c4e109ba 0xdca545c2c112ba 0x25241b94a8d867a 0x2a3e226853c9293))) (q (q (w 0x1732548c38d0716 0x1a843944a93881e 0x12ac24d46a1899e 0x2a5613985fe8e53) (w 0x14e254bc57b0c05 0x2a6e2538a9992ca 0x1caa4edc63d13b5 0x134c455872b9506)) (q (w 0x15c43014a838232 0xbb41bb866104ba 0x29a62238a68953b 0x180c2fe822f1525) (w 0x2a7e46385389527 0x2562550c10b02c1 0x2a8e53f80bb097e 0x2a961c7846107d5)))) (q (q (q (w 0x134a553c3a1096d 0x13c2174aa989da 0x24a429a4aab80ae 0xd2557c4d1155b) (w 0x1bcc38a4ab183d6 0x2ace00183d30d2e 0xf5c55ac5bf0b4d 0x25464a88724956f)) (q (w 0x25741604ab98582 0x2af618081ae9577 0x1c8e39188bd0a69 0x58245eca9f02c1) (w 0x2afe064895992b2 0x704560c57f0ad1 0x2b1621c85389587 0xe1a563c2290411))) (q (q (w 0x70c560470b8e16 0x19e2560c1af0b9e 0x63c1b98ac9924a 0x67449c4acb865a) (w 0x2b3e2fa8664959b 0x2b462e782290b5d 0x822392c73f0e49 0x2b561498ad38012)) (q (w 0x1b9a56bc3e50015 0xb425846e78dfe 0xa42164ad9895a 0x942194adb885e) (w 0x295e52b83a315bb 0x2b6a56fc3350625 0x1b9c1624ae1888a 0x2b641d684ac95c7))))) (q (q (q (q (w 0x10b456d83ae95cb 0x14dc463816295cf 0x2bae064816095d3 0x2bb6207840b0a79) (w 0xe1c3a187810e01 0x1c2439a876e8e03 0x1292577c3870c6a 0x19aa578c73b12aa)) (q (w 0x2bce2c1856903c2 0x15a257ac2c70c35 0x186a57bc5830382 0xeaa57cc63d0512) (w 0xe1a57dc3eb000a 0xbc1d547058e0a 0x2bfe2b38afd8ad2 0x15ba580c3a50add))) (q (q (w 0x1992467c567119e 0xf3c5734b038af6 0x2c1e31c8682960b 0x1372584c3d715cd) (w 0x19da585c3db0a0a 0x4642694b0d8c46 0x1c263848386961f 0x186431082ad0ca9)) (q (w 0xe1c49986d08cab 0x24ce3bc865a8da3 0x6ba319c76f0c65 0x1cfc3974b118b0e) (w 0x2c4e09b84e48e5f 0x126a58ac0c90581 0x142c3414b17815e 0x169c02c83ea9633)))) (q (q (q (w 0x14543414b1b8b52 0x3244004b1d8c7e 0x2c8613881ae963f 0x17fa591c5031195) (w 0x26c0054b258ae2 0x2ca61d084ac964f 0x19da595cb270961 0x15ec2fe4b2d93c6)) (q (w 0x2a3e2478a8e965f 0x299a179c2f30cd1 0x3444d24a67892a 0x2a4628b8a90934b) (w 0xa34ac6950005 0x1a3c00146978d2e 0xe34880028d1f 0x69a348c6bf034d))) (q (q (w 0x1b0c0d346bf8d82 0x1b0e36281a68d83 0xe1a0d3c6c7034d 0x1c1c1c346c58e06) (w 0x1b1e3ae85e4870f 0x1792381c75b0bc9 0x1e2435845e58ec2 0x1aae39f86aa8d63)) (q (w 0x1ab2359c73f0d65 0x1e043a146ad8dfe 0x1b2e3c086ca8dff 0x1afa383c7830e89) (w 0x1e0c36246bf8f06 0x1cfe3b987468d8b 0x1b02347c7730d1d 0x1dcc38246c18ee6)))))) (q (q (q (q (q (w 0xe3af80028e0b 0xe1a361c75f0d85 0x1cd438743878ebe 0x1a5639a86948e1f) (w 0x1b52384c7350e11 0x1bcc34b46d58de6 0x1bce2058a288d2f 0x2a8a39ac0551019)) (q (w 0x18f40d74743830a 0x1d1e13882088e8b 0x27123adc225035d 0x1d762e6822f0352) (w 0x23e23afc10f15bd 0xcac1b947618596 0x1e0620786008ee7 0x15d62ba85771269))) (q (q (w 0x1b723c1c273035d 0x256c25246dd8d2a 0x9c43c147898cbe 0x203637382c08f07) (w 0x294a49ac10d15d5 0x123c53749c58b8a 0x186c24886209453 0x2a8e2e381ae94df)) (q (w 0x10c4216805307dd 0x180c11785cc95bf 0x30434b45cd8bfa 0x1a62598c165018e) (w 0x24bc2694b338676 0xcd427a810f0cf2 0x2cde31d8b02966b 0x11d259ccac906e9)))) (q (q (q (w 0x1a5c3a54b3b8146 0xddc45a8660967b 0x17f412e8571167f 0x114430e4b418c02) (w 0x2a4a5a2c27b1687 0x97459c4b478af6 0x15ec2fe86030b62 0x1f9c1ac8b1e9673)) (q (w 0x12de1d384b68fcf 0x1e2258fc6fd06e5 0xbec55e4789817a 0x141d78430957b) (w 0x2d2657383ef00a6 0x173a5a5c8a506e5 0x2b442d34b4d8452 0x2d4605e84a4969f))) (q (q (w 0x182a3c4c2e70f11 0x2c6a5a9c5470c46 0x282c32f4b558b72 0x1c7c37e877506e6) (w 0x1c243ab4a0b8e4e 0x2d5e10f87578b6e 0x2d6635f874d0af1 0x182a59ecb3d0a91)) (q (w 0xf842714b5b8ab6 0x2d7e06b800a96bb 0x136c5558adb0015 0x22cc37a8a9c96c3) (w 0x9a25b1c6b90d6a 0x6ba134c6bf0dae 0xabc0d746d7868a 0x2d9e32285ca96cb))))) (q (q (q (q (w 0x1a0a5b4c10909c5 0xf845a74b6b8c8a 0x2db60848aea969f 0x12c25b7c57b15fd) (w 0x188c3344b7188a2 0x43427a84d096e7 0x2dde15b868896eb 0x2c25bcc7670e59)) (q (w 0x2c60ad8157012a 0x15a25bdc4030b4d 0xa044004b7d8362 0xe3a401c3671006) (w 0x2c5a5bfc51f0a42 0xdca58bc63f08c6 0x27423c4b81831e 0x16da5c1c4b5095a))) (q (q (w 0x15f42b347558eaa 0x18325c3c39d170b 0xe742b34b898a92 0x2e362a58b869717) (w 0x2e3e1e183c10bf9 0x2e4630083c70bfd 0x169a5c9c54b0ca9 0xa8c31a4b958a96)) (q (w 0x118c30c4b978cc2 0x2e5c32d4b998c7e 0x2e6e1ce856c972f 0x2a5cec6410c35) (w 0xd3c0d74b9f813a 0x1c1439985009743 0x182c048845c8a03 0xf6c2d3445d8c1a)))) (q (q (q (w 0x16e45c747058b76 0x2e8e01581ca8e67 0x14d25d2c39d0959 0x291a5d3c6771226) (w 0xf9c2714ba9825a 0x2eb615681ae9757 0x15a25d7c6cf0379 0x14d25d8c56f0786)) (q (w 0x100c58d4af195e2 0x12d25d9c54b172a 0x2e3c2564bb5874e 0x2ee64918160976f) (w 0x2eda5ddc27b0581 0x184c3424bb78b72 0x364068800a977b 0x2ef65de8b1a977f))) (q (q (w 0x2f0627180a108ed 0xe3428283db1616 0xe2c1e08b829617 0xe2c1ce8b829787) (w 0xe242be85cc978b 0x2841f684e2978f 0xfb654484770012 0x241458d857d0a9d)) (q (w 0x24c0594bc98b72 0x6ba5e5c105020e 0x2e7a5e6c33f0682 0x14341c74bcf804a) (w 0x103c5a64bd18a22 0x199a5a6c5a70b5e 0xdcc33b82d90c46 0x1d0439c86fd0f0e)))))))) (q (q (q (q (q (q (q (w 0x2ce659c84350a6e 0x2f4e36086d303f5 0x3845da4bd58426 0x2ce62bd8b3897af) (w 0x14dc489c9130cf1 0x2f6e27e833517b3 0x200a5eec02f0395 0x2f742b3480386c6)) (q (w 0xe7425a4bdd8ad2 0x19ac1668bdc97bf 0xe3a5f0c56915e6 0x16ec2d34be387b6) (w 0x16bc2e18a1297cb 0x16042b34be78b4e 0x2e2e2c08b8a97d3 0x29725f5c0e31769))) (q (q (w 0x15ec5818bed892a 0xe2c2c28a5c97df 0x2fce52d8ae497e3 0x13725fac5bb0bf9) (w 0x26c43444bc19782 0xc140d74bf78b82 0x2fee181866a97f3 0x13825fec32d06e5)) (q (w 0xcb41ba4bff8252 0x300e2bd8be09803 0x1a2255ac3db1569 0x1a1a602c5c10682) (w 0x2a6a603c647067e 0x2972604c1850176 0x19a2605c38b078e 0xd443444c0d85e2)))) (q (q (q (w 0x19aa608c5c1181f 0x16e42c385ff03ca 0x305632381ae9827 0x14f260bc22304e9) (w 0x241260cc4010806 0xcb44ba4c1b94d2 0x307e1948690983b 0x30325faca6917e9)) (q (w 0x29e40d74c0d8c7a 0x272e4e586769843 0x2c1a611caf317b9 0xcb459c4c2592c2) (w 0x30a61198686984f 0x27c16383210525 0x2e40b04c2b854e 0x103c20284dc985b))) (q (q (w 0x1b5e1a486d6985f 0x19a2618c409071d 0x139c5b44c3385ee 0x30d62e3868496d3) (w 0x2cee30c8b3b0c35 0x2f8261bc54b1715 0xe842b34be18a96 0x30ee1ea8bc09873)) (q (w 0xe5a61ec3d7071d 0x1a5c5598711070a 0x134400c8043010e 0x10e25284a1099e) (w 0x12d2043c6490cd1 0xe3a1c2c3a311a2 0x1c4c1e948d18922 0xa7c31b471392d2))))) (q (q (q (q (w 0xe3a559c60b0c22 0x17043424c3f8c8a 0x125424888ca9883 0x2d4625f8b509887) (w 0x30ea5b3cb67071d 0x310c5674c3b871a 0x25845b5838e988b 0x234e469843096d7)) (q (w 0xe5a623cbd109c5 0x6625284a10032 0x189432d85e90ce5 0x10e22c80429893) (w 0x312e1c583991705 0x16bc626c051085d 0xe6c2164c4f87ca 0x1e1c4598c4898a3))) (q (q (w 0x312629987390e76 0x314e33085f106ed 0x2d825f2c3d717c9 0xf8446584e30142) (w 0x3156312867696c3 0x1c323bcc7790a69 0xd2c4904c578d8a 0x31661c585249243)) (q (w 0x316e13282670d31 0x17bc33989d30cb5 0x274e3128c490bd6 0x10ba624c0c902c9) (w 0x9c0e54c5d879e 0x18ce384863298bf 0x1862630c3e5085d 0x31962318c638c76)))) (q (q (q (w 0x319e239813509c9 0x10b2634c4050bf9 0x10fc4fd4c6b87ae 0x110c2c285cc93f7) (w 0x110c5284c6d871e 0x31c623884b098df 0x2c225f0c57b17c1 0x7943014b098712)) (q (w 0xe241cc8ade98e7 0x1d76202875c98eb 0x294a634cc690b99 0x15fc54a475d8eba) (w 0x31e62018a5a98ef 0x1a1c30f831d09c1 0x10a18ec63f08ce 0x14d439b871f0256))) (q (q (w 0xfcc08b87128087 0x1a3c351806a8c3f 0x1a8e61f866880d7 0x30e23b7c7090edd) (w 0xe444e84c7b8af6 0x31f61d2843293a3 0x2ffa63fc1c91601 0xe942b64bff88e6)) (q (w 0x2ca2641c1c91903 0x32161d084b5013a 0x321e0508099154d 0x6ba499c9330a71) (w 0x1c943b44c898566 0xe342e28a209917 0x160c182866a991b 0x2fa61cd8be8991f)))))) (q (q (q (q (q (w 0xe3a648c1df0395 0xbd43334c938816 0x8c40304c958b06 0x129264bc15302aa) (w 0x11642504c9988b2 0x327631289489937 0x327e26789810951 0x12b2650c92b0629)) (q (w 0x32962368ca38732 0xe3a653c6470cd1 0x2e45454ca9892a 0x32b62e38abc9957) (w 0x28d2180c3010cd5 0x6b413b4caf8a0e 0x43c26842778356 0x32ce2a588ce9963))) (q (q (w 0x12d265ac02b173d 0x176c40a4cb78746 0x13b460e4cb9903e 0x32ee10285ac983b) (w 0x86c1fe84890541 0x86e0a4814703b2 0xa8619e84fd12e9 0x3002244c2ed1045)) (q (w 0x16ba65ec4ed123a 0xcd433c4cbf8a96 0x2b265648c009983 0x330e08881150d2d) (w 0x3316174833706e5 0x331e12f82610d21 0x332619689f91801 0x1a52665ca4b0969)))) (q (q (q (w 0xe3a666c113022e 0x14f4667c51b0a2e 0x334e28f8a3a99a3 0x97e12f8261034d) (w 0x94601382511921 0x112a648c4ef155d 0x1bc2194cd5882e 0x3366154868699af)) (q (w 0x2a0266dc9651181 0x165433a4a818c0e 0x138c05084dc99bb 0x263605d898c99bf) (w 0x10c2670c1bf0ad1 0x24a42674ce380ea 0x1282673c53519cb 0x2e5a4c0c4d51302))) (q (q (w 0x2540ad476f8ede 0x8bc344409582ae 0x78c0e64b978456 0x2e542a58ad099d3) (w 0xa2c31e861a95a3 0x33b6115860099d7 0xe3a677c10d02c5 0x33ce4a08cf18736)) (q (w 0x199267ac96109c1 0xa043064bed97da 0x33e6039800a99ef 0xb0a67dc4430859) (w 0x188c16c860b139e 0x96a67ec6650cd6 0xd4c0d4822b039a 0x27f64fe84b099ff))))) (q (q (q (q (w 0x34062568cb50969 0x15bc2b881b11191 0x9ac4d448c98ace 0x10042254d038352) (w 0x341e4fc83749a0b 0x30c2684c94d06ed 0x30c627284e3091e 0x1864685c2ad0525)) (q (w 0x26f42184d0d8c42 0x343e11481ae937b 0x1882688c46d0c41 0x344e2368619055a) (w 0x11b468982930c41 0x34261708d089a27 0x159c2b781e30395 0x345e24981009a2b))) (q (q (w 0xc4a68cc39d1a29 0x2b1c2d34a0d941a 0xe842b74ac78b5e 0x10bc1e08c309a37) (w 0xe741c74d1d8866 0x34861d08d149a3f 0x1a1c342840f0a49 0x34963bd860e9a47)) (q (w 0x113a693c2810c1d 0xa0415f4d298812 0x34b61d084b49a57 0x40a697c3c30969) (w 0xa42b74d3183ce 0x25041c74d33804e 0x34de4cb879a9a6b 0x2c4c23b848f09c5)))) (q (q (q (w 0x1400480ea9a73 0x317621a8c5c9a77 0x21e269ec48f08ed 0xf0c2184d3f8372) (w 0x15a26a0c4430b9a 0x145c09f4d438af6 0x351e2a08d458a8a 0x24f26a4c0711371)) (q (w 0xf0c1d74d4b8736 0x353e2c285fc9a9b 0x6bc2e083410d09 0x19a453c88f9054e) (w 0x18e430d86190146 0x16a420285ae9aa3 0x1eac2ea879e9aa7 0x1e7c03487949aab))) (q (q (w 0x34fe69f881a9aaf 0x138a6acc0c90949 0x1f5a6adc3db0a0a 0x357641487ef0216) (w 0x20d43fd810b0fc1 0x358627e85349abf 0x16a26b1c0b91339 0x2bac3fd4d658b7a)) (q (w 0xafa4c3c821130e 0x175c410898712ba 0x2c1d2856f0362 0x261e2a9827b07ca) (w 0xfac00283ab1a29 0x1fec08687e09acf 0x5ec4c385d710e6 0x15bc65a802101fe))))))) (q (q (q (q (q (q (w 0x359c1f2800b074a 0xc843cb830702b2 0x124c1b1836106ae 0xe3c6328a2908ce) (w 0x354c6b282d90b16 0x16a411a82330b5e 0xa9c0d788f903fe 0x28c3328a790cd2)) (q (w 0x1e724c3c61b0c32 0x3245454c6591ce 0x16041b088089acf 0x23e40ff8d65130e) (w 0x29e433482a7035e 0x186c30c80a30cca 0x13642478478930f 0x186c53788f29ad3))) (q (q (w 0x1de63bc865e91e7 0x15ba6b5c3c50069 0x152c2b44d6d8a96 0x35c624784749adf) (w 0x1a0a518ca310ca1 0x171c6814c299852 0x35d62e085a89ae7 0x28c43274d7783fa)) (q (w 0x13b427787e48c9f 0x1f8c26587b29463 0x21d426587c09af3 0x35f653486029af7) (w 0x35fe41784ef0fa5 0x21da6c0c5b90bfd 0x28c651887d909fa 0x1eb242cca3310b1)))) (q (q (q (w 0x14aa519c7b10c4a 0x1a126c1c54114d6 0x1c8c64c4d858c72 0x2d0e3118b428e47) (w 0x361e1c4838b0a55 0x3924d7ca31135d 0x6ba518c4b115b2 0x14926c4c26d04d6)) (q (w 0x2dfc204893d12c2 0x7f46b24d8b892a 0xf9c09684e29b1b 0x36461c6844a9b1f) (w 0x14da6c9c1e50bfd 0x28a429e4d958876 0x159c1e089a69b2f 0x2f1a6ccc5890ad2))) (q (q (w 0xe0a6cdc38b14d2 0xe3a6cec1e103be 0x2ddc5074d9f94de 0x362c3444b778b72) (w 0x15ec2ff4d8b8d0a 0x368e02b81389b43 0x3696323833f0d09 0x19aa6d3ca690a79)) (q (w 0x16e434242f585ea 0x36ae1e884d29b53 0xeb26d6c12f09c1 0xeb623c8b83000e) (w 0x261a6d7c34f0d0d 0x1fca57ac54b15ea 0x160c2b44db189da 0x1e2626187889b67))))) (q (q (q (q (w 0x36d62dd857d071d 0x36de0e2835f0411 0xe3a6dcc9fb1371 0xb5425a4dbb8b02) (w 0x36fe1f0842e9b7b 0x1ee26e0c459193d 0x1f0a6e1c8370986 0x21fa6e2c4bd0986)) (q (w 0x37166e287cb097e 0x21a443084cb0f7d 0x12fc42648619b8a 0x1d8c33a48698f7a) (w 0x12b41e18ae48ec7 0x37261e480349b8f 0x342a6e5c4451aad 0x12c430c809b05a2))) (q (q (w 0x3502685ca6f08c6 0xfbc4504d418712 0x161c4e14dcd8712 0x30b60be8c2c9b9f) (w 0x1e5238ac6d50e29 0x16fc34448e791ce 0x374e324838e9ba3 0xd26eac5090a81)) (q (w 0x41a6ebc101003e 0x1240304dd9815a 0xe3a024c15502b6 0x102c343864b8c96) (w 0x1bca6edc1ad1366 0x2846b446f3845e 0x37761ac87989ad3 0x200a3f3c35b0fcd)))) (q (q (q (w 0x239c3ce480386d2 0x2c6631f8b1891cf 0x30226efc4431a9d 0x6341504c09897e) (w 0x373e0d48dce8543 0xb5a18ec50b0639 0x1403e450b9b6e 0x1c076407b80f6)) (q (w 0x147c58b407d81d2 0x3b61c48bc881d3 0x4e251fca6f147d 0x138258bc005000e) (w 0x152c57e4bc989ce 0xf8468e4afd9176 0xbc2b18ce89b6f 0x164114820e8ac7))) (q (q (w 0x10041f54ce98b46 0x378e02c868c9bc3 0x10bc1c883cf1301 0x15a45d8858e9303) (w 0x379e27787a29bcb 0x2a3e1c5838d151d 0x8226f4c43516c1 0x37ae2d485a700b2)) (q (w 0x315215bc2b70ccd 0x354c2e74ded866a 0xd4c3434def8b52 0x141f2868c9be3) (w 0x17f420985cc9be7 0x37d624884b08827 0x39209dc0990275 0x24bc33b4df78132)))))) (q (q (q (q (q (w 0x193c61a492f96ea 0x12443294df98b8e 0x1f8c27a88748ca7 0x37f631288229bf7) (w 0x186263ec07318f9 0x11b456c4dff88da 0x380e09784e29c03 0x2c4a702c3e50b5d)) (q (w 0x2c343344b1387ce 0x382632786849c0f 0x28e2705c4c31931 0xf1c3354a398722) (w 0x37bc11785a89c1b 0x2f262288bc89c1f 0x2d0e2688b430ced 0xb02708c3e115cd))) (q (q (w 0x1d8c3064e138502 0x308e2bd8c228ec7 0x385602a8059148d 0xc5a642cc850015) (w 0x137408484511a4a 0x19f42ff4d2589c6 0x161c335467d8cce 0x17146c586009c2f)) (q (w 0x16143348645071e 0x17dc3334e198cd6 0x6e43d34e1b8d0a 0x17744414e1d8f32) (w 0x42c3ec4e1f8bc2 0x388e0b188e31c43 0x2f7270dce1b1c31 0x305470d4e258af6)))) (q (q (q (w 0x385e70c82711c2e 0x1d9c35c4e199242 0x7dc08587de9c37 0x1adc37583110626) (w 0xf444364e279c46 0x4647104e2990a2 0x9cc2c3867c9c43 0x32b433ece171c32)) (q (w 0x385e49e8540995b 0x2b6255ecabd0cf9 0x198c61a4e1994b6 0xd2c138867d0bfe) (w 0x1efa33eccad157a 0x1e423dfc0c90172 0x4643e7418b8316 0x4343e94abd821e))) (q (q (w 0x1fac05d882a995b 0x2ec40b4e2b8f72 0x1e9240bc7bf0f6e 0x17743d44e2d830a) (w 0x38c61e189429c5f 0xb0a719c3c11285 0x42c6164e358192 0x38de1458b9c985b)) (q (w 0x2baa6bac1ff1ae9 0x60c1b94e39914a 0xbc40724e3b85c2 0x38f6004800505fa) (w 0x38fe43d85d110f9 0x1c062a483b50e01 0x211a693c4591a4d 0x2152131c2631132))))) (q (q (q (q (w 0x24ba44cc5e30bba 0x12c2497c33d09ea 0x6542a24e418136 0x328665084d29c87) (w 0x1c22722ccc30e39 0xcdc5994e4789ee 0x15de2bb82689667 0x392627d84f70e15)) (q (w 0x2b12725c3e70b5d 0x13ec7234ac5898e 0x2c060e38b009c8f 0x1a6200bc0170379) (w 0x2d7216ec2e505ba 0x6ac14942e5825e 0xde01b800a96bb 0x32d2726c6971c91))) (q (q (w 0xf8456d4e4f87c6 0x394e08a868a9ca3 0x199a72ac3e115c1 0x6fc6d946678af6) (w 0x1d5272bc54b1b67 0xf5c2d646c18d82 0x16b272cc5bb0eab 0x390a72dc5bb07b6)) (q (w 0x29bc23a4e5d888a 0x165c2694e5f8c42 0x2cdc53445978cf2 0x1e1c4bf8b429cc3) (w 0x398e0cd85409687 0x24b40b34e658a12 0x19a2734c3151ccf 0x1c2a735c63d05f6)))) (q (q (q (w 0x131c7264e6d9986 0x3143454e4d818a 0x39c61e580349cdf 0x2772739c25d06e9) (w 0x12340408011076e 0x14dc33b83fd0072 0x51c0b181610a6a 0x1a7439e87850292)) (q (w 0xc4c37786e90d66 0xe619a810b09fa 0x20608c84ed1771 0x2dfa0a3c57f1b01) (w 0xff62e386891722 0x14f2359cb9112c1 0x13bc6584e75827e 0x166e2cd860c9cef))) (q (q (w 0x1a4231bc4830c6d 0x17644314e798d96 0x39f63a585489cf7 0x283a73fc5851af9) (w 0x18e43434e818c46 0x3a163748a229d07 0x19ec3324e878dea 0x2284694842e9d13)) (q (w 0x1d0434f8a229a53 0x3a363118b029d17 0x10ba611c54b1845 0x188c67b4e8f87ae) (w 0x394e0888e5299ef 0x2fc7374e918d22 0x14ce26385329cdf 0x27ea749c6ff0a91))))))))) (q (q (q (q (q (q (q (q (w 0x18dc3084e958c8a 0x1bfc3b885490c1a 0x354231bc6910d32 0x2a145164d518a96) (w 0x183274ccb7f1d2f 0x1d240d385490c52 0x3a6e31f86868c53 0x1fc274ec5b90c01)) (q (w 0x111430147f1902e 0x3a8618186689d3f 0x3a8e27681191685 0x16bc50280551a39) (w 0x4644a78ea29d4b 0x88c11785ac9d47 0x3aa6723874e9d4f 0x3aae15982af0d09))) (q (q (w 0x3ab63008b911b15 0x2e72067c0cf0015 0x18d2757c54b0512 0x18d632e8661090e) (w 0xffc758c21d0d81 0x16262c4838e9d67 0x220a75ac3c901fd 0x1f42470c8e11356)) (q (w 0x1b7414349ab85c6 0x225c27688748dbb 0xdcc338865e9d6f 0x11643074eb98eea) (w 0x1a3c357811e9d77 0x1c241fd8678823f 0x1b72357c2db04be 0xfec3ab408d811a)))) (q (q (q (w 0x3af606487988dbb 0x1e5a75fc4ed0f45 0x7bc0814ec18bba 0x32455d8aea9d87) (w 0x3b1627686769577 0x1f5a2e1c5c30b59 0x1c7c6ac4ec7867a 0x185430b89869d93)) (q (w 0x8cc1158da08c2b 0x12ec21c8a9a8c2f 0x178c42843938726 0x3b362e888729d97) (w 0x215a767c4bd0f5d 0x3b463d485db0ba2 0x10ee3cf843b0f55 0x214a769c45916e9))) (q (q (w 0x15b276ac5e30bc2 0xa2c3d64ed78b06 0x27dc24487b68517 0x27dc52187ba8913) (w 0x205c05e87b48f6f 0x12fc3c84a43893a 0x3b6e03481649db3 0x3b7632382fd0cd1)) (q (w 0x29f23aac5bf0ea9 0x308276fc93509de 0x30f42d34c218c72 0x3b8e17187ae9dc3) (w 0x21f2772c3911935 0x255c6244ee78b72 0x178c2eb88569dd3 0x3bb617187989dd7))))) (q (q (q (q (w 0x3bc61b98eef8f5e 0x16b2536c4e714d9 0x3afc3d84ef387ce 0x36c66d887fe9d7f) (w 0x3bd63f0810d10e5 0x1d4e2db868b0ea5 0x1eaa77bc6bd19dd 0x8f41ba4ef98bae)) (q (w 0x1ad437586f5062a 0x178c3cf4efb8d6e 0x3bfe77d81629dfb 0x3c06427810f0fad) (w 0x3322781c1e904e9 0x3bec4718241048a 0x1e5a664c32d0232 0x77c2ff4f059dfa))) (q (q (w 0x3c262bd866a9e0f 0x3c2e42f80c91031 0x19cc33b83fb16ad 0xddc4a58e3496af) (w 0x1b8a787c1871e1b 0x202a371c6b9047e 0x8da788c8090a96 0x16f470f4f13864a)) (q (w 0x3c5e08c879a9e2b 0x19a278cc1191021 0x16143354f1b8c8a 0x12540aa4f1d871e) (w 0x143405781529e3f 0x203e407888c8a1b 0x180a790ccc31c91 0x16e46d24f238afe)))) (q (q (q (w 0x3c9e21a8f229e4b 0x33a794c18d0f25 0x10e429940cf81ae 0x14ce31e866881af) (w 0x12f43304f2b85fa 0x125c07f4f2d85c6 0x26ae4d587e29e5f 0x3cc640a82e310b5)) (q (w 0x56a799c0af0201 0x11643084f35815e 0x16e43fd4f378502 0x17fc11989c29e73) (w 0x223c27688709e77 0xd5411881529e7b 0x186c05188f89e7f 0x47434a4f418c32))) (q (q (w 0x3d0e6828b2e823b 0x6ba08dc11b0239 0x16fc770411d8386 0x6043ea4f45871e) (w 0x3d2627787d49e8f 0x27527a5c2f71e11 0x3243d04f4d83d2 0x3d461a58df89e9f)) (q (w 0x33ba77bcef70e61 0x1e4a7a9c4ef1246 0x1faa7aac7950302 0x2a827abc82900d2) (w 0x1e1451e4f598302 0x3b7e0c08ede947b 0x1eea7adc5e10f4d 0x1ed27aec187030a)))))) (q (q (q (q (q (w 0x1e427afc187031e 0x16e463b4f61830a 0x1ef4265885a9ec7 0x21d408c88369ecb) (w 0x379e6f387929ecf 0x1f8a0c5c18b0f25 0x13f442e4f6989fa 0x3d843ca4f6b8fae)) (q (w 0x1f3425f886a9ec3 0x3da67b488969edb 0x3d427b7c4bf0f89 0x16e46f54f51835a) (w 0x32644ab88aa9ee3 0x3dd627680429ee7 0x3dde41c811910ed 0x1e8a7bcc4090a45))) (q (q (w 0x1f8a78bc1611e2e 0x3dee41b88970072 0x3df641c81f7111d 0x2ca45e28e4f1275) (w 0xe8461c88cf119a 0x12445c148cf9bca 0x16ba727c3a11652 0x4644274f7f840e)) (q (w 0x5940b080691eae 0x31061a58c409eaf 0x19426bfcd7f1059 0x1b5c1c146519bea) (w 0x4344164f81832e 0x1f627c2c7d31f07 0x15a27c3caa11156 0x2f027c4c1c103d2)))) (q (q (q (w 0x3e2e1c683db169a 0x219a7c6c9fb085d 0x20aa7c7c7c9097e 0x37227c8c7b9097e) (w 0x8e41314f93803a 0x290e15d8a4284c7 0x37e27a8c67d1ea1 0xe2c73f4df9835a)) (q (w 0xe60c080389cff 0x3d4a7cac54b0c31 0xd441fe4f538302 0x3e2e3828f8a87fb) (w 0x32426c8c38b1b21 0x32343254c91821e 0xc427cbc9610d0e 0x43c3f24f99842e))) (q (q (w 0x3e762818a689f37 0x3e7e3c8817d0f25 0x3e863ee810f10dd 0x20ae41584bd105d) (w 0x226c44285df10ad 0x218c26187c49137 0x3e961b287969f47 0x22227d3c35b0f2d)) (q (w 0x21927d4c88f0bb2 0x177c42848659cf6 0x177c42e4e7b90f2 0x3eb62ef87a69f57) (w 0x41a7d7cf550f49 0x21aa6e4c5451b92 0x1ea2435c881097a 0x17644184fb18ba2))))) (q (q (q (q (w 0x17643ef4fb39066 0x17644384fb58fba 0x13b44374fb790de 0x3dee7bd887e9f73) (w 0x3eee2d6824d085d 0x4ac1898b451961 0x118c5724fbd8dd2 0x34b40f188ce9f7f)) (q (w 0x1372467cc391a36 0x42c1894fc188da 0xe3a7e2c3351f87 0x2e941c74fc797be) (w 0x12d45358d1e974b 0x3f2e2288ae49f93 0x18c6e589831aad 0x37b627a8dec9307))) (q (q (w 0x140c2828d9b071d 0x3f362ed88528a0b 0x1a227d5cfab1111 0x3e7c3ca4fcf927a) (w 0x20d42e988309fa3 0x21f42e988789fa7 0x114427388ca9fab 0x3f6644e87aa9faf)) (q (w 0x224c43384bd10f9 0x3f7641588369fb7 0x36aa7efc4ef10e9 0x43c2778d951252) (w 0x2af471087f29253 0x3f862e988869b57 0x3d7c3f64fe39126 0x63c3ce4f5f9eba)))) (q (q (q (w 0x3f9e1b288089fcb 0x337a7f4c3e119bd 0x311a7f5c3e1169a 0xd643ce4fed825a) (w 0x34d61cc8d349fdf 0x138c22884e715e1 0xf845634af189ca 0x3d1e7a387ec9fe3)) (q (w 0x134c26884830e25 0x2384702889a8907 0x38161028e4a8e27 0x314a725c4630c39) (w 0x1d0439d86fd1166 0x17cc2f78b3e98a7 0x20fa59fcc530a72 0x61c3e74c539e92))) (q (q (w 0x1fba7a3cf47031a 0x13827a4c83b030e 0x61c3fb4ff38a26 0xaac0ac4ff59086) (w 0xa3c23986208557 0x210c2ec88449fef 0x313602c8c4c9ff3 0xe3a7fdce1f0f2d)) (q (w 0x27ec63a89c5938a 0x3ff61b28ffa98eb 0x11961c784650015 0x3dc450382251bf1) (w 0xe3421f89c49fff 0x400e1768a5ea003 0x1e5a802c5bd1a05 0x8947b850078bc2))))))) (q (q (q (q (q (q (w 0x18945d35009940e 0x1ace34086b2974f 0x20a2805c5e11085 0x1e7a806c8310bbe) (w 0xab466c500f8bbe 0x40461e2810299b3 0x220a809cf5b0f2d 0xd948094fcd9f9a)) (q (w 0x405e4fd842ca02b 0x3e9280cc21311d9 0xcd45d3501b8bc2 0x407e4ff800aa03b) (w 0x3f342ec85df10a9 0x1fdc2ec87f89f9b 0x15c027868ca043 0x40961578352a047))) (q (q (w 0x409e04f80a10c41 0x148a0c7c18f0f21 0x3ca43ce50299452 0x37c66148df09e53) (w 0x40ae1f08c3114e9 0x280456383a50a9d 0x29da816c00507c2 0x3a9c104502f8296)) (q (w 0x392a818c6010b5a 0x14c2184e4b8c7e 0x40d649e853ca067 0x4fc81bc4630961) (w 0xa3c2388620a073 0x2409b8d38a077 0xf761ee84dc9a73 0x2f0281ec49301fd)))) (q (q (q (w 0x318281fc38d080a 0xf745444c6180da 0x2a241f384dc87bb 0x410e230813ea083) (w 0x182a822c4631651 0x1dec51149bf937e 0x27f64fe84e0a08f 0x1e7269cc3e31a71)) (q (w 0x1dec308504985c6 0x384c3cd477b9446 0x12de05a84b6a097 0x1fc2826c3a50015) (w 0x840e547f19486 0x15b41e689a7049e 0x1e5a521c57d0c06 0x31e45a6504f86c2))) (q (q (w 0x361a828ca290caa 0x414e0cc80f912e6 0x2a2282aca4d0a79 0x1e4a82bc38d08ce) (w 0x37463850598312 0x41760b68d2ea0b7 0xcf482fc6251395 0x2eae0998baaa0c3)) (q (w 0x250a831c16f1b7d 0x298c30d4d1f9a3e 0x373a531c66914f2 0x38942bd856903be) (w 0x41960ca85409b9f 0x19aa833cb371f7d 0x2bcc2bd8649060e 0x333c2a050699606))))) (q (q (q (q (w 0x1254594858aa0d7 0xda4690506d891e 0x41c61f78432a0df 0x1e5a839c3c10959) (w 0x293482b507586d2 0x2b942a58d0ca0ef 0x41415880b2a0f3 0x102c2d340b381fe)) (q (w 0x416682c8790a0f7 0x27664cb89d906e1 0x41f641485db1065 0x21da3dbc7b71025) (w 0x100c1f44f9b9f36 0x21142ed883a87d3 0x42060bf8792a0ff 0x1cac841c11909a1))) (q (q (w 0x15f47e650859156 0x4212843ca93199e 0x421a844c0b508a2 0x1ea2843c51714d2) (w 0x36447bc508b8bb6 0x1f0c71687f49ef3 0x3d244284e2d9ec2 0x21ec0c388449e93)) (q (w 0x1fcc0c3883e9ec3 0xf4455e8ca0a11b 0x1fcc0bf87d8a11f 0x1eec0be87eca123) (w 0x60c3d9417d8faa 0x43c19a8ca08f67 0x42561358796a127 0x247a84bc2e71191)))) (q (q (q (w 0x14aa84ccccf0326 0x2ecc2a5840f1452 0x7dc8498792a137 0x139c3d187a907a2) (w 0x424e1b487970f3e 0x3df41e889971941 0x223c43b884b1f36 0x1e5c3cf84e72126)) (q (w 0xd7484c830b06d2 0x18042c38c169efb 0x100c5fa8a530b5a 0x360c295853b15da) (w 0x361c84d8ae5091e 0x3df484c835d06d2 0x1bd43118fbc9efb 0x424e19a8bfd1396))) (q (q (w 0x3cc484cccc91f49 0x3f2c497509d82fe 0x19a433586230af6 0x5fc84982d9213a) (w 0x2d44c18e689f97 0x32c422884b115ca 0x26ec0fb86ef0e5e 0x3f2c41d835b0f2e)) (q (w 0x1f5c7808855066a 0x260e42e884f0fde 0x260a4ddc1f7211d 0x3df42738d872116) (w 0x39a644c87969307 0xbc41b54f0186b6 0xdfc1258669035e 0x18042c386130446)))))) (q (q (q (q (q (w 0x2fd452985a70b5a 0x14ac29d8aed0806 0x426c572848f1b06 0x3df41858d871306) (w 0x38ec05c88a69307 0x333c5c68fac914f 0x3f2e2ef886e9efb 0x1e7a847c94f1685)) (q (w 0x260e4c190871efa 0x3df61c4838b0a45 0x2c0a843c3691cd1 0x63c3d250938c7a) (w 0x17f41118f02831f 0x148c20785ad0c02 0x3c0e7be848f18f2 0x3c0a83cd05b20f1))) (q (q (w 0x41e424785230812 0x3df4185836906ce 0x3c0e1ae90871306 0x41e643885db109d) (w 0x40a2843d08d10d9 0x40a65d9854b081e 0x125434f894f0c39 0x19e4291878d091e)) (q (w 0x253e27385b1081e 0x1bd437b86e9211d 0x253c300825d1802 0x139c7bc87950232) (w 0x239c4c18f03065a 0x1e8c3ce89831e06 0x381e16c8e06929f 0x210a3c0c4090f01)))) (q (q (q (w 0x213a781c83b0bbe 0x176c7b04f799f96 0x10242078a52a11b 0x100c7538780a11f) (w 0xe0429981aea13b 0xe063c0827304e2 0x40a4299ced51f4d 0x253e4c1894f1e02)) (q (w 0x1ec217ac58705e9 0x260e768894f929e 0x2d3422883cf0d41 0x152c2d88a290caa) (w 0x1a86273889b1766 0x211a84fc83b065a 0x427c35085d5065a 0x226a350c94f1306))) (q (q (w 0x426c44d509fa052 0x2e8a850c983129e 0x2ec41ad8fc90352 0x2ecc2a585cf20a2) (w 0x145e0cd851b0a2e 0x226a28dc4710525 0xd644c190a10a2e 0x260c84f894f0d42)) (q (w 0x40a228bc7a3129e 0x260c61b909b199e 0x145e4a7889b0a2e 0x16a350c09b0ec1) (w 0x1bac751405b80f6 0x18624a7c6b700f7 0x146a4c1c6650abe 0x19a430c861b05f6))))) (q (q (q (q (w 0x260c25642f385e6 0x145e28b87b08a37 0x1eca5d1c5e30f2d 0x294c44d47b382fe) (w 0x3f262ea87aa9d47 0x3a8a828c5d51125 0x1e5a751c40f0812 0x1754439509f8496)) (q (w 0x61c5568b0ea143 0x213c84287ee955b 0x34bc8448dc6a147 0x43c1958ca0a113) (w 0x1f6c71481f7214b 0x422c3cf41f790f6 0x275e19589d69c53 0x21043ed817f0fe9))) (q (q (w 0x26c3104f479e8e 0x21ea845c4b11a1a 0x582853c8510bb6 0x34407f50a992a6) (w 0xd9c68c50ab8152 0x103c5cc8369071e 0x2f5e5d9854b17ae 0x346648f905d1835)) (q (w 0xda482eced50f2d 0x145c7148bd7215b 0x12d405a9084a15f 0x1e545d2839d08a2) (w 0x306c8448794974b 0xe3c5d2889b071e 0x145c27385190a2a 0x17547738bb2a113)))) (q (q (q (w 0x145c84488511cf6 0xe3a773d0af1c52 0x152c2078b99174a 0x2e9628b84e71766) (w 0x1492844c5b91721 0x2ecc2a5840f1732 0x2f5c68c889aa163 0x346628b8515127a)) (q (w 0x2d440c82e32151 0x2ec425a81b11b7a 0x3f2c43a854b073a 0x147468c87f31c42) (w 0x213c41f886d127a 0x346671485171dce 0x149262cc38918b1 0x3164572848f1d46))) (q (q (w 0x14bc71485172162 0x2b8c40c4ea39a32 0x6c46de8741016a 0x2ec46ca827b096a) (w 0x2dfc439861b073a 0x2e942dc867b109e 0x145c2738bb30a96 0x9b45d08bbc95c7)) (q (w 0x16e45db9089200a 0x2dfc76a889b0f2e 0x42bc57185170a42 0x2b8e7148d191d46) (w 0x2b94847848f0a49 0x247c62c4ba1927a 0x2e962dc8bb31742 0x24f41e383c11175)))))))) (q (q (q (q (q (q (q (w 0x2e9444d90b10a8a 0x2b8c0bd8e290a2e 0x2e9428e87a4974b 0x6343ec4d198a2e) (w 0x63c3ce4d95907e 0x7940f381071d47 0xd3c0a78351035e 0xe3c5db9089177a)) (q (w 0x1484297817b0b72 0x2f5c47341e78a3e 0x2e940f3889b0a5e 0x145c7148ae31a32) (w 0xda47a3837283cf 0xcac3cb8fbd0dea 0x21043ed81f7021e 0x298a0fbc63910da))) (q (q (w 0x1514829861b0596 0x16041e38d2f0a9a 0x18e43328973127a 0xabc06a83068597) (w 0x392c2af8d23096a 0x25cc1b388f912f6 0x416c31c8a790cca 0xd9c47c861a94c7)) (q (w 0x18e482d8a630a9a 0x16c0054a6392e6 0x10441838beb06ca 0x1fe449487fa80b7) (w 0x2ee2494d0850f9e 0x10ec49487f31c42 0x157c25a80b52146 0x16c17b88f912f6)))) (q (q (q (w 0x348c157835311f6 0x1144238848f0a4a 0xfa453c857b0a36 0x19944b982d903ee) (w 0x298c09e84e70c72 0xc2c28b81e70596 0x1fbc4dd87f880b7 0x1e5c6ab8e270fe6)) (q (w 0x9ec47c832506ca 0x2e6430d84711a46 0x139c02d854d15ca 0x3164531863912e6) (w 0xc2c28b81e70596 0xb2c1858a631e8e 0x1d8202dc51703ce 0x15346e3861b08e2))) (q (q (w 0x16c5bf85811a5e 0x18e433289730616 0x2bd202dc51703ce 0xcac58f413d8c72) (w 0x13443e787ed0e62 0x2a820fbcabd210a 0x1fcc165c32b1696 0x5b40fb883f0fb2)) (q (w 0x34bc2a280b502f6 0x1994273893d078e 0x7de4b982d90c72 0x31e415789b106a5) (w 0xc2c0fb8c591a46 0x123c22889730c72 0x2dfc2c2889a83ef 0x16c09e8dc703ee))))) (q (q (q (q (w 0x79c31c866512e6 0x4f6780805b8a2e 0x2e8448f837f2111 0x2e820f3c5b91766) (w 0x16e45d981e718b2 0x12d40158d1483cf 0x7de2a5839d1762 0xd6c3cb81e71dd5)) (q (w 0x79e28b805b027a 0x16e45de8bb7071d 0x10ee775879685ef 0x148428f834d05ee) (w 0x145c02d835b03ce 0x23e46ec413d827a 0x362c52941e78526 0x146e55e831285ef))) (q (q (w 0x157c1c7848f0959 0x36142a6840f0b02 0xbec0d789211882 0x25cc3328a7905e6) (w 0xc2c02d813d0c72 0x2374423405b8a2e 0xbce2448376827b 0x1f8228bc5d510f9)) (q (w 0x2d1426847618baa 0x1d0434f8abd0a36 0x3ef246ec7370256 0x92c13a4929821e) (w 0x41f41b08e688497 0x6243e7497b80b6 0x5f60be87b30f6a 0x1e720c4cec710b9)))) (q (q (q (w 0x423c5f947b3a0b2 0x298e02d879a9377 0x226a571c48f15c9 0x361c4bd909b1376) (w 0x29a45a38fcc9377 0x361c29389bb20ce 0x2e861ab879a968b 0x92a5a2cb451da1)) (q (w 0x16b43c085871d4e 0x2b9463c8bf50702 0x2b8c6c1852b081e 0x26ec6c38b452136) (w 0x235c2c5424b8a4e 0x31e4295840f0496 0x2d1484d8ae515c6 0x1e6a125cd871376))) (q (q (w 0x3904518438186c2 0x16e02d83808a4f 0x26521c0c0d91769 0x3b5a46bcf49211a) (w 0x71c2b74995837e 0x174441a49bb874e 0x8341914b459066 0xc8e05c8790841b)) (q (w 0x80e20784030405 0x333c5d2c1f720b9 0x16c5318e2906be 0x80c82e405b8496) (w 0x40a4571852314c6 0x16e714805b1efa 0x1a5a101c9531db5 0x92e0328067017e)))))) (q (q (q (q (q (w 0x14641b081f7071d 0x16c2a590b11732 0xd8482e41f794c6 0x7de4bd81f714c6) (w 0x2dfc4bd83611749 0x16e02d81f714c6 0x1fba0fbc5b905ed 0x16a17bc83b133a)) (q (w 0x1e5202dca6306be 0x2b8c1d64523a102 0x216a1d6c05b15ca 0x176c446485990b2) (w 0x176c447495390b6 0x278c3af497b90ba 0x2f1466749e39bda 0x107c20c8ae894c7))) (q (q (w 0x58c20e85368833 0x1cc409586bd0e6e 0x96a20cc41909a6 0xb0c12e80630362) (w 0x1af4373837702ca 0x3dec3fe4ae98dfa 0xeb652683ac974b 0x21a180c5870601)) (q (w 0x12c2d6408785f6 0x1fa217dc3df082a 0x9d220ac8170fe2 0xb1c47c47f186fe) (w 0x2ae655c84a4858f 0x6ba3a2c7451675 0x276c3354bbda126 0x353c2c2822f0cca)))) (q (q (q (w 0x3a9c30049db9cfe 0x255c2544bd78b7a 0x29a44ed893c97d7 0x359c3f749db8a2a) (w 0x20c2426c84d102a 0x15325f9c7dd066a 0x293451a4c418b7a 0x28c60048a309a33)) (q (w 0x360e22385f51635 0x1342658c92b1961 0xfba6f6c6b712fe 0x10c421783af1462) (w 0x5844558cac9463 0x389e1e784ce995b 0x1e5a720c3d51275 0xacc3294ec784b6))) (q (q (w 0x298a76bcb031e12 0xacc1834a638a12 0x238c4528bfc9dcf 0x1104836813e9ef7) (w 0x38e0718cb69efb 0x19ac334858511a1 0x10dc275853691a3 0x3f2e04b81589f7b)) (q (w 0x58a11ac23502b1 0x2407350298216 0x23c4ee5053800a 0x20c4ee408f8902) (w 0x11bc553448b8916 0x33b62e38ceca0b3 0x2a5a82dc6451605 0x3682117cb2f045e))))) (q (q (q (q (w 0x20c0b0505d8b7a 0x16b2041c0b701e6 0x1af40b240b78816 0x29fa836c72720cf) (w 0x14d25b1c4c316c6 0x1a6c71a50818996 0x74c599508d8d72 0x424e64c883ea11f)) (q (w 0x297a84dc9bd0865 0x428e705862512b6 0x8ba857c965094d 0x189452f50b1888a) (w 0x16e48448fcea167 0x42d60858aba9f9f 0xa0455d50b78502 0x42ee4a884a6a173))) (q (q (w 0x111c5fa857f1389 0x306a4e2c389071a 0x116426a45898b12 0x19a41578686a17b) (w 0x322c25450bf8c8e 0x411e8238d269917 0x1352860c26d0f2d 0x93460b50c38e56)) (q (w 0x305e1f08dbf0b5e 0x1d6a862c40307d5 0x1d6e33482af14f2 0x83c002806f1bc5) (w 0x2d94334420b8416 0x352e6a58ade9bc7 0x27ec1c78b2f1611 0x161c6394b099bbe)))) (q (q (q (w 0x17142c28b4898e7 0x3a743008a970c06 0x17dc33186849693 0x161474446639692) (w 0x24b45754e899bbe 0x4348618934a18f 0x3a267448960926b 0x1382864cc730cd5)) (q (w 0x12927e5c1291f96 0x2f440950cb92ae 0x85c18a50cd8f76 0x12243db421f843e) (w 0x433e27384ce8f6f 0x283255cc2811571 0x64c2a04a0d8502 0x247c70b50d18a3a))) (q (q (w 0x434e00483ea9c2f 0x141c49e853b01d9 0x12b42488a0e81db 0x435656786828a77) (w 0x303a86bc5850c05 0x304c2a84c0f8b8e 0x304e2c3898515e6 0x436608c90c311c5)) (q (w 0x1e7c4fd822f035d 0x2c0c82d8c130c8e 0x171c6398c14a0b7 0x30562fe866b0cca) (w 0x2a8e60a85871545 0x3fea639cb111829 0x36142a78a0704d6 0x31cc67686010446))))))) (q (q (q (q (q (q (w 0x4ec1064aa39546 0x2d2425883631c7a 0x17dc691848f06c2 0x3a245bf893d0b72) (w 0x30542c28c071b4a 0x19a415782a7035a 0x3fe209dcaa30c8e 0x1ad47d98fb513ae)) (q (w 0x5f4518806302ca 0xda47fd417d8f2a 0x12c405a817d041b 0x3a245bf848f1692) (w 0xbc415782d90d0e 0xe3c2fb86470cd2 0x4ec2dc85850b8a 0x4ee60a8aa31dba))) (q (q (w 0x1a1a0bece210f35 0x4ec75549d792c2 0xabc4eb8663070a 0x161455186470cd2) (w 0x1e9209dd05b182a 0x1bec39e86638a6e 0xc94473879d06e6 0x28c609d8445086a)) (q (w 0x28c416c8f1b13f5 0x1dcc3ed4a318276 0x362a551c841105e 0x2d260d784430b8e) (w 0x110c4fd8b7f1475 0x4ec5188b489477 0x2d263228a789463 0x28c609d8a3113f6)))) (q (q (q (w 0x19a2603ccad1059 0x301a60ac647055e 0x2b3c6d24c079f0e 0x1d0435e8647180e) (w 0x1052639c4350a6e 0x20ba691c0b50962 0x1764195887b1e4a 0x206c3e189a1114e)) (q (w 0x31cc42088790fb6 0x123c17e82f11a46 0x28ec4eb86870cd2 0x191c3ca89fb182a) (w 0x111447384431462 0x1a0a4d0c13b20b6 0x29e427381af0b8e 0x3a543438669055e))) (q (q (w 0x4ec4d08a3189ce 0x161c6c9866c9343 0x19b6340867f1bc6 0x402a51dc5d910f5) (w 0x14dc3a086fd06e6 0x16b4213817902f6 0x1534149809f0d42 0x1e5c2478a290c3a)) (q (w 0x25cc16c836913f6 0x8943d281ad0d02 0xc9433f866d0682 0x109e2228367086a) (w 0x109c2a78a070419 0x362a106c66d044a 0x8342218e95159e 0x109e2dc8d8a841b))))) (q (q (q (q (w 0x28c41068e9521a9 0x62c0c78840841b 0x19b600290708317 0x416c09d820d1341) (w 0x169c2008b1a8277 0x4ee09d879e841b 0x19fe05c81831a11 0x159a340c183114d)) (q (w 0x20ea453caff0782 0x2ec2524a319e62 0x1c540fd4aff8986 0x85402283f507a6) (w 0xc5c189908309aa 0x1dac3b4869f0e5e 0x226a10ac1190c22 0x2d0a1e9ced10a96))) (q (q (w 0x60c53f43f589ea 0x305648f906a8e2b 0xada639c4ed0a69 0x157c33242b7855e) (w 0x1994773866a9a47 0x364e0ca89389b17 0x35f213cc1ab04f1 0x369649e85150afa)) (q (w 0x30525acc1dd16b1 0x15c445b4de38332 0x22de30085fd04ba 0x6ac2dc8c131c11) (w 0x6ba71ec5510a9e 0x2f441724e8998ee 0x15ac128843085cb 0x19e42c984d28ad7)))) (q (q (q (w 0x152c1e08d9e8b27 0x19646934d9f9176 0x1b9c0648d591c26 0x1cb43b389550e62) (w 0x16e43444ee788b2 0x3c965c7893c9e37 0x29ca7c3c4030859 0x30c42728a8508e6)) (q (w 0x10b421989eb14e7 0x1254190861c93d7 0x2a145e8838f162e 0x13644f58071004e) (w 0x10b4204843314e6 0x30c42218f10804f 0x9c002804f1a2a 0x1c2a013c433085a))) (q (q (w 0x2a724f5c4b90976 0x2092539c6f50eea 0xa944ef4a9d96ee 0x3cc0ed800d0432) (w 0x59407a83770106 0x21cc77a84d283b7 0x1adc4bf84e70a0e 0x13746d184e08433)) (q (w 0x368e1d6853c854b 0x78400e80fb0065 0x19ac1e6856d0862 0x762c0839b0a8a) (w 0xdca019c17f0ee5 0x424441f40fb83b6 0x20dc171882683b7 0x21cc08c8834879b)))))) (q (q (q (q (q (w 0x3d767ae8840a0b7 0x1bac3c38cdd0621 0x6a42e389a899bb 0x1af40b28794a0d7) (w 0x43564968fc4a123 0x384a616c281185a 0x437625390db92a2 0x2ff286fc4c3017a)) (q (w 0x117a870ce131296 0x117e25384a908fe 0x2c2223fc421094d 0x8942d44b098b76) (w 0x8142d750e38d12 0x11847e350e587ca 0xafc1868372a1cf 0x283a186c1d303b2))) (q (q (w 0x110c4fd89611886 0x3a961f08ea4a1d3 0x24124b8c09912e1 0x40a875ce9d03d2) (w 0xf8445050ed812e 0x3f2e0308fcaa1df 0x358a878c3f90a01 0x9740a34d6385c2)) (q (w 0x43d60578102a1e7 0x312287bd0eb035d 0x139287cc0c917d6 0x3d724fac4e313ea) (w 0x3d7c3e187f50306 0xdd44928ec49ebb 0x20f6849883c924b 0x21f205bc401016d)))) (q (q (q (w 0x124423c4f5f9f1e 0x424e6d887f49f1f 0x419a730ce61045d 0x18f4333506780c6) (w 0x2f425342f185e2 0x134287dc4bf0ccf 0x1481150fd8e5e 0x10cc2008430a047)) (q (w 0x435686a8aa0a1ff 0x3b12880cd3300ed 0xc4c881d0830c12 0x1adc375897f0f0e) (w 0x441627688e30232 0x1eea883c4510941 0x1bd41b9884914be 0x297e35c86b51166))) (q (q (w 0x3cb261dc50f1875 0x19144eb51099166 0x12f429a49d78716 0x443625e8538a217) (w 0x443e1c5846119e9 0x1502888c5870c05 0x2582889c1950a0e 0x114476451158b02)) (q (w 0x445e291879c9d93 0x4ea5fac38d17e9 0x110400e413b8cfa 0x44660ff8d64803b) (w 0x40fa646c50f1919 0x263c1ee503f881e 0x263e4c7904087bb 0x3d5a6b1c1831ac5))))) (q (q (q (q (w 0x2ad47c54f5782ba 0x2b8e1c58ae29f17 0x262a820c2e721bd 0x171434450df800a) (w 0x1abe1b786aea237 0x1e826c1c4451b05 0x100429e511d95d6 0x44861c884a8a23f)) (q (w 0xde38580370d2d 0x1de234bca0b0949 0x28443f44a0b897a 0x448e48d910a9423) (w 0x44963f687f506e6 0x413a368c6d10379 0x15641cb51279db6 0x156404884a88ab3))) (q (q (w 0x1b6431a82870002 0x1a64348870f0ee2 0x74c14e8339034e 0x38d458a837306ee) (w 0x1ae435a869b0dea 0x2a000c2e30192 0x324c217409187ba 0x43c3ed429d9142)) (q (w 0x15662e486008673 0x27c22e4c4592109 0x1fcc3fe870f88b2 0x3e0e7108f829927) (w 0x1f4a2d9c5b317b5 0x139c27e84e3024e 0x14c6185129899a 0x1a8430e512b809e)))) (q (q (q (w 0xe341c58cd48d43 0x3db427687c099ab 0x127429c8537097e 0x260e31d8982a25b) (w 0x42063fa90810ff9 0x3382897ccd9035d 0x3d82898c1af0afe 0xd844194f6186b6)) (q (w 0x176c83c84190232 0x1f7a899c5e30f2e 0x44cc79e84ef07fa 0x178c3cb826b1ec2) (w 0x429c2ed90791da2 0x134439581629ec3 0xcb44a788e48e57 0x253e5bb90f691cb))) (q (q (w 0x1ef287bc5cf1635 0x3d342fe51338206 0x354c2dd820d0c02 0x3cfe79f81549e9b) (w 0x44d63dc82ed106d 0x15a62bf8f070ad1 0x1fbc42781191051 0x388c7c281629e0f)) (q (w 0x11c414886209c47 0x3e1602781408523 0x204289bca110ff9 0xb8c44943cd879a) (w 0x2d5289cc821108e 0xf04225513b9e9a 0x44f62ff86030b8a 0x8ce7418233160d)))))))))) (q (q (q (q (q (q (q (w 0x58a89fc2e317f9 0x6840824a9f953e 0x450e276885ca283 0x5628a2c6411b5d) (w 0x213a7c2c0471f0a 0x177c4435143a286 0xc64343514790b6 0x12b41e0838f0c7e)) (q (w 0x34f427251498a7a 0xcb45644d3d89c6 0x11d465a90ec9593 0x16ba876c3e107ca) (w 0x3fb2687c5a71a1e 0x17744224fed87c6 0x13544958316a297 0x12a2495c4590502))) (q (q (w 0x14f24a8c2c512a2 0x2fd4581801d1952 0x212a654c57b088a 0x453627384ed141e) (w 0x453e42385d31085 0x1fda8a8c5d30f55 0x2f2a8a9c81d0192 0x3ca43d251558062)) (q (w 0x2ea61f38ba89e53 0x26c62e089b11b09 0x455e2a58af31a1d 0x44428acc35b11cd) (w 0x2be44c3511184da 0xf9c4fe463d8c7a 0x27f67e0846d15b2 0x392257cc63d1a1d)))) (q (q (q (w 0x456e29a85390872 0xc4c188804117a9 0x1f3c195851aa2bb 0x86e1db821a8a37) (w 0xe644fd903318dd 0x2dfc88d838ea067 0x13fe1ff84fea237 0x1e228afc28113c5)) (q (w 0x174c79c516188b2 0xea279cc7f72042 0x1f1a1d4c3e90e66 0x1f242ec893d0e66) (w 0xd847d947338f8a 0x9bc1b4819ea2c7 0x3a7c4828e1f0f2e 0x111449c893d0786))) (q (q (w 0x1274283851d0752 0x458a8b2c7ab01e2 0x1cc437e83750656 0x3fe4086879709a6) (w 0x97470f8fb71f6a 0x2e3c74f89051e72 0x6740ca893d0786 0xea4222893902f6)) (q (w 0x12748b287330f56 0xf3c283851d09ce 0xf0c48288648753 0x2196222893d0732) (w 0x267c5aa805b0a9d 0x179c1d4886507d2 0x22743d585070a32 0x44e43b980008753))))) (q (q (q (q (w 0x130c3998acd229e 0xd944498821157e 0x255437a8891130a 0x1ae435a84591166) (w 0x1fec77a8cef0e56 0x19bc3f0887310ce 0xe44283851d09ce 0xf0c1cc83b1082e)) (q (w 0xea4450807500c6 0x226c49c817b1012 0x1e5a000c89d127a 0x241470f807584a6) (w 0x10bc24e8d4d1d3e 0xea42228ae110ca 0x16e479243a98002 0x600083a91f9a))) (q (q (w 0x301c7d680b52265 0x2d8c1ba86f50d6a 0x40344c985231c42 0xfa62ef87bc8753) (w 0x1edc5a084c31f46 0x390c48f836502f6 0xc9419f82b50752 0x3c0c75586410d0a)) (q (w 0x267c12e826f035e 0x3a741e59147200a 0x306c2c489db00b6 0x2d542a78a69127a) (w 0x3b547e687970b72 0x141c28c85150a3a 0x43477b84d2856b 0xcfe43787dd0fee)))) (q (q (q (w 0x5bc19f85e100e9 0xf3c031893902f6 0x2b7c53284311d3a 0x147427382b5088a) (w 0xad600085070a32 0x21cc3fd821919dd 0x139c19f85d30fc2 0x202467185070a3a)) (q (w 0x10c4031842d079e 0x226c000893d0882 0x5ec49c4001856a 0x615a889b0002) (w 0x6ac17f91551279 0x1e9a10cc5150a3a 0x30fc46642b5a01e 0x36ea19fc1a9078e))) (q (q (w 0x1eb21d4c5190a2a 0x175c7d2449d9b0a 0x1cce17188b68a47 0x1f4a432c5db0fbd) (w 0x3884416810d157a 0x22764ab8afe9123 0x28b24abcded02c1 0x18e453c499f8b8e)) (q (w 0x219643287d6959b 0x2b863eb832b1075 0x3c8a539c4c314e5 0x2c742c44b6384e6) (w 0x3c6440c45898b72 0x30fe13681469837 0x20fc43a90030f81 0x67448f485f90be)))))) (q (q (q (q (q (w 0x10c40298c8499c7 0x30f2029c3851276 0x60c3c8493b8732 0x129c20d88c0990b) (w 0x1ad439b86b912aa 0x14dc10d85349183 0x1bd439b837506e6 0xcac35b86b50d62)) (q (w 0x36163038bf08437 0x2a5a6f6c5c121c5 0x2c22710cda10816 0x27ec86b4b09871a) (w 0x30ac3344ef5871e 0x30c431d84670c3a 0x30ae1f0844313f6 0x3a0c4b98acd16c9))) (q (q (w 0x3a0e2a5902696cb 0x27e619589f90065 0x152c1ce8d011761 0x118c5958a6e9def) (w 0x3a6e28f8e9a9657 0x19a278cc7051e99 0x2aec3fa4f259e82 0xeec2454f399036)) (q (w 0x2cb659683149e83 0x3d3674e90eb04e9 0x2d525b2c23316c9 0x98a5aac5b916f6) (w 0x7bc7384b7b888a 0x60c6f187909ce3 0x3b9c8414fa38f3a 0xf9466b4ee788b2)))) (q (q (q (w 0x403e3128d26a007 0x1372813c4271209 0x11b42258d050812 0xf4465050839c66) (w 0x2c5c5e888ca87a3 0x32861c58db708ce 0x435e444833d0fb9 0x1e8c3d7870f0f61)) (q (w 0x221c88688788e1f 0xd9440550e390c6 0x45561eb8ac6a267 0x1f228b2c5d710f9) (w 0x1c563fd905b0e2a 0x1e5a8b3c57b1905 0x45ae1b291699df2 0x175c3cb5167a2ce))) (q (q (w 0x2ff445288aaa2db 0x27be01289eea2df 0x21ba8b8c5e11111 0x45c48b9c7f71992) (w 0x45de2f09172a2eb 0x20228b3d1672029 0x97478951798472 0x32ea789c37706e6)) (q (w 0x31342d64cbb87ca 0x26451b517b87ca 0xf6480b517d813a 0x45fe25688d10922) (w 0x1816204840f0c09 0x445a769ced30fa9 0x25dc188518186b2 0x460e1af8d3692ef))))) (q (q (q (q (w 0x43e28c2c5bd0b59 0x163a8c3c39100c6 0x3ae20f7c3cb03de 0xf2e393871f0dfa) (w 0x17b62f685f317b1 0xf4255cc4591571 0xf4641b888d101e 0x34325eccd330015)) (q (w 0x2ff275ccd150956 0x93c6b751899236 0xc5a8c5c57b17c2 0xac65b518d83e6) (w 0x14a8c7cd1b1a42 0x464602d80538742 0x16c8c8904513f5 0x12c43508668a08b))) (q (q (w 0xe3c350c4630c76 0x18047dd8208a323 0x39641eb85bb17ae 0x161c8645193887e) (w 0x29a42248fbe8b0f 0x41ce8398ae49f7f 0xaaa864c0b91155 0x1f7a155c293144a)) (q (w 0x348c25651959cee 0xe3c4c184ac9a47 0x12b42af908aa32f 0x46642af8290a333) (w 0x3dbc43c5199895a 0x139c5bb8eb69edf 0x467625e8d60a337 0x15028cfc4351ca1)))) (q (q (q (w 0x3fc28d0c91f149a 0x303c0d74ff19d4a 0xd042e38688a347 0x3d346768df8a34b) (w 0x42be1c890ae9e9b 0x7ec2db86d50eb1 0x199e26186668b6f 0x283a36ac2fd0571)) (q (w 0x6742a047598d66 0x46a68448426a34f 0x229a787c2e31e1d 0x1aa8d5c22f0af6) (w 0x46a474e51ad802a 0xe8c0398432a353 0xc948d451af87c2 0x46ce1cd8cfaa363))) (q (q (w 0x1cdc25389d10a71 0x274635c86b512aa 0x7a60f481df0ad9 0x85c02283f70b6d) (w 0x1bd40958ac909a6 0x3a7c45340459802 0x15122dbc57b152e 0x116410a51b5833a)) (q (w 0xd5630b8354a36f 0x1f228dcc10f0fa9 0x39ca8ddc7bd0baa 0x16c439886010dfa) (w 0x13d459a810f09a6 0x118c8394b35865a 0x46f651a853d1b4e 0x18728dfc38b2065))))))) (q (q (q (q (q (q (w 0x41128e0c495091e 0xb4414951c38a0e 0x336425891490136 0x369c2238e4b08c6) (w 0x29328a4d1c30a7a 0x381c5fe51c39c66 0x12442e54e07865a 0x470e8e1805aa38b)) (q (w 0xe446b6cd6d0f59 0x13a42758968a38f 0x34ac11d8310a393 0x144c484423b8502) (w 0x344668887ac9213 0x1eb21f4c3e90f89 0x1cdc840407b80f6 0x129c55f871f0f6a))) (q (q (w 0x352e2838d4aa103 0xd28e5ca690a89 0x12bc08190110046 0x40461ae8794895f) (w 0x1eb28e6c445085d 0x41dc3d646218c42 0x473e5ba87e2a0ef 0x37aa5d9cbb30f59)) (q (w 0x37aa8e8c3570a96 0x386c0b351d386ae 0x475606481191e6e 0x39ac0438bf1071d) (w 0x116449a40878cfa 0x31c663887ac97e3 0x39ae42285d1108d 0x2ef26a5c5191a95)))) (q (q (q (w 0x11fc6244bbd845e 0x1d0439b86bd0e3e 0x1e1c2c9447f8192 0x3324414459392fe) (w 0x475e2f1885d109e 0x1eea888d1110f2d 0x1c5442351d9831e 0x55c10081408e2b)) (q (w 0x1f5a8edc095046e 0x1ef440a8829185a 0x122616c7ef10ba 0xac4157815b081a) (w 0x2b41e48dd682b7 0x1e526ebc1ab1bb2 0x360c57e4c85990a 0x2bc02451dd8a96))) (q (q (w 0x4641968312a3bf 0x2e4c3218f94a3c3 0xa0416d915c8c87 0x107454d51e383b2) (w 0x479646081650842 0x16ca8f3c0bb097e 0x43947f841818302 0x25f64be87ac8b67)) (q (w 0x1eb28f4c54b0c79 0x181c14b446d88da 0xa2614487ac852f 0x1eb2146c28d0f59) (w 0x186c3d646418c82 0x186630c87ac8c37 0x1eb230ec61d0f59 0x181c326454b8a96))))) (q (q (q (q (w 0x23ae47587ac8c9b 0x1eb22a8c6070aa1 0x181c23c46138c26 0x18e631c87ac88f3) (w 0x1eb231fc63f0f59 0x119c3d6446388c6 0x11ae23587ac88cf 0x11ea23bc60708ed)) (q (w 0x11cc3d6447b8c0e 0x11c623887ac88e7 0xa5214cc6070531 0x18ec3d642958c0e) (w 0xa3e14787ac8c77 0x1eb239ac6070e69 0x181c5134a47948e 0x153e303854e944f))) (q (q (w 0x1eb252ec60714b9 0x19543d64a7194e2 0x2c1e58387ac8cab 0x1eb258ecb1d0f59) (w 0x181c5104b939726 0x2e0e3038b829443 0x1eb259bcb370f59 0x2e343d64b999732)) (q (w 0x22ee45d87ac971b 0x1eb2074c0e90f59 0x29bc3d64a299452 0x2c6658c87ac94df) (w 0x1eb25f7c60717dd 0x2f843d64c37986e 0x2e565ca87ac97c3 0x1eb25e2c6071789)))) (q (q (q (w 0x181c1f649439286 0x2f063038bc087db 0x2f0a605c6071815 0x2cec3d64bc38c0e) (w 0x303660687ac9677 0x312a633cc670f59 0x181c5854c4b8c0e 0x32ce65987ac9617)) (q (w 0x1eb2652cca50f59 0x2ffc3d6431d863a 0x344e68987ac97ff 0x1eb24c3c9870f59) (w 0x33ac3d64ad195a2 0x2fb63038bec99d7 0x35a2327c6070c9d 0x2bd43d64d698c0e))) (q (q (w 0x365e6cb87ac95eb 0x28ca479c8f30f59 0x28fc3d64a338c0e 0x2bf657e87ac947f) (w 0x37e26ffcdff0f59 0x342c3d64df98c0e 0x2e765ce87ac9a17 0x1eb2704c6071c11)) (q (w 0x38543d64d0d9a1a 0x309661287ac9c2b 0x1eb2719ce330f59 0x38dc3d645298a52) (w 0x38c671887ac9c6f 0x1eb24b9c9730f59 0x397c3d64eaf9d5e 0x2d0e5a187ac9cbf)))))) (q (q (q (q (q (w 0x1eb26a8cd510f59 0x32fc3d64c239846 0x395e72b87ac997f 0x233a788cf110f59) (w 0x181c32848cf8c0e 0x3e567ca87ac8ca3 0x393a7cbc6071f2d 0x181c7a84e4f8c0e)) (q (w 0x3e2e3038f8a9ea3 0x1eb281dd03b0f59 0x392c3d64ff79fee 0x3ffe3038ffe9c97) (w 0x323281fc607207d 0x40e43d64c8d8c0e 0x40b6303902ca073 0x1eb269cc6071a71))) (q (q (w 0x422c3d6405b80b6 0x415e82b87aca117 0x1eb27e0cfc10f59 0x24a43d648dd91ba) (w 0x347e68f87ac9253 0x216230ac6150f59 0x181c76b48598c0e 0x1d163a287ac9daf)) (q (w 0x1eb24c2c9850f59 0x181c07649db93b6 0x194e303865281db 0x1eb26cfcd9f0f59) (w 0x9c3d64d6f9ade 0x38f63038e3c804f 0x1eb2178c2f10f59 0xfd43d64e619cc2)))) (q (q (q (w 0x30ee3038c3a87eb 0x3e3a700ce010f59 0x260c3d64f8f8c0e 0x318e63187ac9307) (w 0x1eb269ec6071a79 0x26c43d642338466 0x308661087ac9363 0x1eb24fec9fd0f59)) (q (w 0x455c3d645898b12 0x45168a287aca2af 0x1eb231ec63d0f59 0x2ea43d64acd959a) (w 0x30ae61587ac9753 0x1eb2148c2910f59 0x2be43d648e591ca 0x411682287ac95f3))) (q (q (w 0x1eb274dce9b0f59 0x3a0c3d64ef79dee 0x462e8c587ac9d07 0x3d328cbd1970f59) (w 0x3ae43d64f4d8c0e 0x3efe7df87ac9d73 0x1eb25b2cb650f59 0x2cac3d646a18d42)) (q (w 0x40de81b87ac9657 0x1eb2841d0830f59 0x32843d64f259e4a 0x46668cc87ac9943) (w 0x1eb2303c60714c5 0x47043d64a63a37a 0x45268a487aca37b 0x1eb28e0d1c30f59))))) (q (q (q (w 0x47443d65191a322 0x2ef65de87aca387 0x1eb2795cf2b0f59 0x47743d643d387a6) (w 0x190e32187aca3a3 0x1e723d6d1e90f59 0x2a3c23c4eef9dde 0x3f7e7ef887e951f)) (q (w 0xc52830c2e320c1 0x43c27a83350b2e 0x32c6658875e8b2f 0x41f437a86df1c25) (w 0x1a1c2e2864aa3bb 0x12f443a464b8d12 0x2ac0ac51e990da 0x47ae47788748157))) (q (q (w 0x55a766cecd10e1 0x1f8a8f6c0950282 0x20828f7c87f1cee 0xc8a8f8c81f0ba2) (w 0x175441451f3833a 0x116444e51f5906a 0x143c5e0489d94fe 0x19d28fbc38d07b6)) (w 0x13fe3128c5509fe 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,139103657795805),(1,220453289410566),(11,10847144907794660253719),(12,846849518089030855946956030024),(14,1121523315909451977),(19,4685783854137226491796772124737650),(25,11806208973589243486237),(27,44130736521689874009571334),(28,4612122900030191558685),(33,19109802627395240610011181250073182240),(34,1393949039022681677936019624959045249339228186),(36,66498447197157976790245524),(41,127008023118031),(45,995415378846400626),(53,2877899250978160459782),(58,11879440430),(61,1032479775902164654429017956383),(62,963870386419859607),(64,309514329630138465305336471574),(65,708186330525489717430808944659),(67,1121528812058190005),(70,34456525915544701768908806),(71,28110587807869520008265734),(72,8634067138824708964486),(74,8117414157133615882380),(85,66497856869814173953056908),(88,544757697290793403921059741836),(89,64078972100324597892792456),(91,129206643695786),(103,100615582834826),(107,12987052816778924777545),(113,118211393020039),(116,9335020892325443477618),(118,626470506330017346576241139827),(125,435608955238943130092068502454892681674762),(141,1824007880823758854),(142,1040430481513177223),(143,27202970889757340920266758),(147,707150362641645626),(149,3383643),(152,74959267578856266007511130),(157,139104932995150),(158,8855301932278463569979),(159,123709286916303),(163,9335137998015349260457),(173,66498631651092863611306141),(190,981886983817388059),(192,309519165923789306921090277405),(196,9298086840439994327101),(197,1008911880117485601),(199,123155503390753),(211,222104838832168),(237,8043645194137707954209),(243,460568707343608968540253733000),(244,127006882013353),(247,136355549880457),(251,76473708761182573486997692),(257,195611453197918226425913270294),(261,70730646913613845308473515),(262,8707921672962785812686),(266,19109802617489906538005272892369387551),(268,76472860120860096462061721),(269,710606902395427608525661249562),(271,1414190210337841178),(279,1121528813870252205),(281,1139547609687761010),(282,71636972226331059042861204),(285,6369444173129812637842476311650351),(293,15089792466903625818127),(296,100067437764751),(303,1819489987075645487),(305,131954280636463),(308,4132304886632685076520),(315,131953543487662),(316,131954281717937),(324,100617462112370),(325,102816485367922),(326,99517816004722),(327,100617327632498),(328,1017931725836279922),(330,837769598330101875),(331,837768498751094899),(332,837769598262722675),(334,1067469673812541582),(336,4612122915974116933661),(338,66499000698567076326113426),(341,544749839051600474697813344396),(346,1884366),(347,136904768463029),(355,102266997989522),(357,19647221536757595215470614),(366,1842038771873669164),(370,8670956116774760177821),(376,9187564043223428407410),(377,96723215973969593341706272),(378,136905372393641),(379,4178651795082777512440015679045646),(381,8707921669663579807883),(384,136905372475561),(390,6491138615640113003696900110884896),(398,9335070435223637811314),(401,83566574952471),(412,8264843959346414444571),(415,76473598076213430681436333),(426,623997044324473749823011897524),(448,127008022667399),(450,118211460325511),(451,220457719136328),(457,3579060206902842753046),(468,9335174025712856998109),(470,8486515705333017067720),(485,849264650346164774728439889952),(486,9150449853955188408377),(488,41210814413745933865844880046157168666),(489,131956630732914),(494,1053963273782313099),(500,126457662865432),(502,579422437386274564424498511987),(506,1032495794575179479080858001434),(510,1139543208688459933),(521,9298244509318241714317),(522,963870386419859479),(524,29319845736435318991872026),(531,9335137998013873062076),(541,16107815086),(558,916177787583101432530488442964),(559,846853145309220564801958363154),(561,118211795902578),(562,7933050323380091306118),(563,120410819158130),(565,117112149532786),(566,120410953375858),(568,118211661160562),(569,120410684416114),(571,963886882650996851),(572,981901281160478835),(573,981902380672106611),(575,106690950599804599530684447),(577,57491484122092335728539755907505143818),(580,1116992773347090489),(581,28110329535413350150782982),(590,1139547610761625714),(599,64987511265551976833925268),(603,1040449725516537879),(639,63140865400600210088290008187105935388),(640,37480131907821365445066780),(642,76171219020334487509377243),(645,571983915489858026226276548746),(646,66196547657538609962229900),(651,131956428505167),(653,777474102996887604790609461278),(657,1499249),(659,7933045807684426907800),(660,120410952876146),(665,15436726465),(669,76473450479735696445317318),(677,129208120270962),(679,15436898419),(680,15705333875),(684,1085481873164337325),(689,128106460790951),(692,1085497268072366249),(693,574474002033364376239985836209),(698,36573880323514957748928556),(699,299615343304291390973695868972),(707,136905372598441),(708,76473450479738444485828722),(709,1121530463741853896),(713,126035128862779262621941786),(715,940939013525403961419945697309),(717,13651113095330942828587),(729,8670987648569691291787),(731,75264524642109967967109296),(737,1058458625931321514),(740,284754017687187866718277197846),(741,9335151511563212128460),(742,9298244509318241714380),(754,14905473672996545216558),(758,37783101264017565484982304),(770,1085495068377850032),(771,8523409193480435769459),(777,134705409843314),(778,9187537010630480781426),(779,1121528813870096557),(780,134155586912370),(781,134155586650226),(782,134154512908402),(783,2150160748464657939917601346150427),(784,124258908258418),(788,8195009592078595304595239553302568),(793,36272091640008665385730100),(794,931043344219167655751412285492),(795,61479310120983581885907971940762877992),(796,139104933027954),(797,136905641074802),(798,1121525514999603314),(799,139104664330354),(800,139104664068210),(801,76171477279255118063509618),(805,9335137989766931775669),(806,1135043461982617715),(807,9150688572223633391731),(808,9150688560678224183411),(809,1135041810433212531),(810,9298276030116244635762),(817,1585390220311396384),(819,12618117929805699014681),(822,70730204160229230425260167),(830,139104932995265),(831,2398324453952576544793),(832,2398346975798534291481),(837,213856219643910),(838,8486466158039661658246),(839,218254266155014),(840,213308745809960),(841,34456525915544702910005266),(842,222652312666118),(843,42041297796418856933272514776873041942),(844,224853617901608),(845,3449143),(846,3514655),(847,3547451),(848,1121514519010951282),(849,1139547608614240440),(853,3514649),(854,3547417),(855,517249968773450285720801619279105248075823),(856,3416349),(857,9335137990317962666160),(858,3383583),(861,128105185640615),(862,3547423),(863,216057524879400),(864,33853944816841031007174696),(865,220455571390504),(866,216059672625224),(867,14610325767817192390702),(868,990912328437547147),(869,3186983),(872,252565158260658866960564805638),(874,75264635128894884081246356),(875,106115557032093),(876,3186995),(878,33853944816845431000072236),(879,3383607),(881,10588683330128273858582),(883,3547447),(884,3383611),(885,3416379),(888,13872496542762679066649),(889,130307833077937),(894,3547457),(895,3187043),(896,32040297801484006893125703),(897,14462751815227515977774),(898,1085496717980950733),(899,3219811),(900,222656742391880),(901,224306009833544),(903,111834936590378910347878450),(905,1080990369574109323),(906,5801363423756776280258862247706711),(907,3383631),(908,3187027),(911,3383639),(913,284755528881373903497283764246),(914,3514711),(916,73752592532275843088703636),(917,27808651527870649867649038),(919,3514715),(921,596758433233301089616807780384),(922,1062974317032202355),(926,3514721),(927,3252579),(929,3579060201952221806617),(930,616562451916671906465533198450),(931,72844901912760708811284618),(937,277331515939561721610983522310),(938,1139539912234213546),(939,33853944816845430664527916),(940,76473561187229983072297136),(941,136905573769387),(942,623996742093032377856596467912),(943,11585118278274758623261),(944,131951864963100),(945,37783212025555599678210098),(946,3416435),(947,3449203),(951,7626493056676983223126425174900808),(953,11806208973589243494429),(956,36574286124867380446691360),(957,284755830743754298146871984154),(960,132505983885488),(961,132504104632497),(963,3416445),(964,4464634531228745654297),(967,3383667),(982,1121525515335147634),(985,105563586494497),(987,1116998272919207993),(991,963853886832238615),(1011,106108710928407),(1016,797232803100295329),(1025,87418892345390),(1026,113262583988288),(1027,128657894260832),(1028,16108011694),(1029,16108044462),(1030,1950089428668399638),(1031,9150639005139001606187),(1035,963870386016215063),(1045,8265105217604838694970),(1054,846816881224440323224990384150),(1062,4340945741489597362302450498011150),(1068,9298276019114752237646),(1071,931005870987166365753912754266),(1072,1117015867252736089),(1074,128656686153756),(1076,7896134288640320413774),(1077,9298167937122211668057),(1093,128657893621807),(1096,8043618172539943247899),(1100,15705161775),(1101,16108011726),(1102,299616249482075199291347124249),(1103,113813010628689),(1104,113813011112078),(1105,968358042658816138),(1106,2629919),(1107,8560329705974331482318),(1108,9150621011629736509529),(1109,10551947470165694996502),(1110,5801383230797183359292692140400662),(1111,783720354011013254),(1112,1292568830941724704),(1113,3449209),(1114,3088705),(1115,596758433233301089616807788576),(1116,8264979067335235330075),(1117,1058473471284658290),(1118,29319698112917294823981078),(1119,36574286124865180886564896),(1120,710606902247952746125117874198),(1121,8486484160886587252763),(1122,83022926962826),(1123,2892063),(1124,571996609764109550677930729494),(1125,1058466873409683663),(1126,1117024664621293736),(1127,74962256293718162583183475),(1128,1121528812528042168),(1129,7674777891399758135430),(1130,954876934080757899),(1131,8634085146075185004577),(1132,86441553801713007995387935),(1133,708131022280062442320593084447),(1134,7160294752586536697617321420095547),(1135,118210788794503),(1136,16108044518),(1137,10551947470165694996494),(1138,309519467786282299260091490318),(1139,123158188507169),(1140,113812808974422),(1141,842271545871089778),(1142,34456378341592113233592338),(1143,11437526296992653131814),(1144,11806479192865622130736),(1145,9298276030114432434290),(1146,118211527385238),(1147,10551974489564368805902),(1148,837771247731761298),(1149,139104596893867),(1150,2629947),(1151,309514328670813196232205615135),(1152,725165861937872960),(1153,8154325639884241059904),(1154,1139543212648366288),(1155,7490080713748104462364),(1156,76472638633812279633854604),(1157,1044962122311065775),(1158,1139543212648317130),(1159,19647258394216945615552526),(1160,869296444452176025),(1161,1589839395187032124),(1162,132506252337312),(1163,136905574195401),(1164,113810124980367),(1165,2892097),(1166,1445708812874547232),(1167,132506252288160),(1168,139101174472872),(1169,1292586425543950368),(1170,309520072249192106574746091552),(1171,120407060603014),(1172,1022612221130992629449635618845),(1173,284753715308100463677694885914),(1174,2580767),(1175,37783211917454912755327005),(1176,8265136760946588352608),(1177,36574286156395326617550880),(1178,225331384312115152915699851293),(1179,1013431426891784399),(1180,139103322103968),(1181,8670938105125499658439),(1182,139103322218696),(1183,106115288629401),(1184,1139531116141191322),(1185,120410953269362),(1186,118208171532426),(1187,36574286156372784414244886),(1188,36574286084320138514333728),(1189,2629943),(1190,1445686270402805782),(1191,9335137998014611325100),(1192,26297162157928486757777430),(1193,136355147006072),(1194,3449175),(1195,27808651527870649867649046),(1196,26599578080260235488083990),(1197,3088727),(1198,2547999),(1199,7896026205551691227270),(1200,139103053766856),(1201,9150593984536427307062),(1202,2892119),(1203,9150593972441799458873),(1204,213310893555784),(1205,131955221053470),(1206,1621353595046060072),(1207,131955221332032),(1208,120960977133715),(1209,139104932528242),(1210,29319845722916825407553568),(1211,1400652473420890154),(1212,986402131471908998),(1213,138554170261628),(1214,1062978720179241074),(1215,3416411),(1216,4219253764885110406635521900691482),(1217,9187518997333362139250),(1218,139104932921458),(1219,9187577556224219463794),(1220,1085494517078286505),(1221,7674777888649368551558),(1222,26599578080260235488075790),(1223,990912328639283339),(1224,131957100101662),(1225,126457662914590),(1226,1121523314097250473),(1227,1134992872366907451),(1228,8486340029205837258813),(1229,113262583087151),(1230,19647110820264355939139598),(1231,9335137995814782705837),(1232,76473745654655325192831054),(1233,8670987641972487217325),(1234,118211795427475),(1235,132505111175335),(1236,9150670557827942449320),(1237,9150404801458388541468),(1238,8486340030308973068315),(1239,1135030266030686301),(1240,9335174026810422042738),(1241,1135039063399211180),(1242,131956429463761),(1243,109411541598346),(1244,1040445877024571527),(1245,1040455773166362759),(1246,70730204160228680669446282),(1247,1445719259778662482),(1248,1445719259778662450),(1249,9298244509318241452204),(1250,76473708761182573151494313),(1251,1116998273120780461),(1252,864792845160399020),(1253,37783211921949166198521888),(1254,986406530055766216),(1255,3039543),(1256,710640149700285549333606301718),(1257,37783396492999085485949016),(1258,98967926169768),(1259,1139547609620979900),(1260,623968930305139101836910133274),(1261,9335174030110500823154),(1262,3099395317538511470598),(1263,1918659564040838266886),(1264,13872496542212319518776),(1265,37783396492986988307562525),(1266,9298275992726473170974),(1267,3088755),(1268,113811198722191),(1269,1837521980254511180),(1270,9150639008432972570679),(1271,114363102060679),(1272,13651153631026661179442),(1273,1085466478122492076),(1274,76170591763467142023053466),(1275,1116976274834137143),(1276,19647221536763092773609498),(1277,132505379938511),(1278,1058466873409724530),(1279,129207784136843),(1280,1058466322848465038),(1281,8892393616199191724208),(1282,129207784038539),(1283,1139543212648317098),(1284,1666466560019808306),(1285,36574286124867380379582496),(1286,34758831188952601950732314),(1287,1139544862318485724),(1288,7084369466306188484638),(1289,837765199746654363),(1290,1139531116342493384),(1291,986406529451647123),(1292,968389381894381715),(1293,139102986403957),(1294,139100838338653),(1295,139104060407989),(1296,9335169523761758765171),(1297,11585073225236054728730),(1298,851282596369686674),(1299,1103499570611110003),(1300,124259646742642),(1301,87421443301514),(1302,1085497268072218825),(1303,132506722107441),(1304,9150512907648506642489),(1305,138546586230899),(1306,132506252443855),(1307,1058466323049865370),(1308,1040455769877454919),(1309,128657893679200),(1310,15200680128819680215100),(1311,9298276030114096889970),(1312,1139540462862172328),(1313,8892371089404626256054),(1314,118211393167510),(1315,986406529451376754),(1316,1040449725315760270),(1317,968390482010407111),(1318,123709890977992),(1319,7084252354570109820987),(1320,968388282987135177),(1321,9150670557827942711496),(1322,7084401006900703273116),(1323,968389382498762887),(1324,116562259968199),(1325,121510196510920),(1326,1135044010866016371),(1327,5821665632541562634455208732065824),(1328,123709823377559),(1329,8892366595152122929266),(1330,1085491219147604166),(1331,136355885326525),(1332,132506252378321),(1333,15101173920),(1334,139104059367485),(1335,124259109585010),(1336,1017933926604423282),(1337,1020135437826175645975857856537),(1338,1058466322915647686),(1339,1139544861244612796),(1340,16712106153),(1341,118209782145162),(1342,1292586425544015904),(1343,10551929440923711389721),(1344,124807925784691),(1345,27808651491856696322809878),(1346,127007620407462),(1347,1292566082363932698),(1348,8634067138824709456076),(1349,16926990841650492131688462),(1350,11806479192865420607517),(1351,72543851193611650849718387),(1352,1080987619922919581),(1353,9298244509318241820880),(1354,1085497268139204777),(1355,1121528813870252208),(1356,1544788004408262688),(1357,29319698144468883111936022),(1358,72846451592388036992663606),(1359,29319698112917294823981070),(1360,10551803340134145040406),(1361,792349332072929274772731658272),(1362,64987548258139110620332170),(1363,1040449725517127830),(1364,12765709902292852490266),(1365,114363102093451),(1366,240188176272918688670088126495),(1367,29319845736440270149648410),(1368,109963579039878),(1369,921139219441970303187357958226),(1370,1139539913509396685),(1371,1139539913509298381),(1372,284753715345052498620337020950),(1373,26296202859679909463449626),(1374,711654509138894875),(1375,26599578080272879938953242),(1376,623993417178057513059625566343),(1377,1085494518957400233),(1378,12987052816778052313120),(1379,8670987639222433071242),(1380,37782916774043986778521632),(1381,309517654397557380915957006361),(1382,139104932405362),(1383,1121530463809020113),(1384,76171182131349938308202610),(1385,837765199746654355),(1386,56221766037669437796352171),(1387,1058459725509836934),(1388,14430126215),(1389,114363102478471),(1390,932356186828890247),(1391,8634058125577939419334),(1392,7600923335263932358715),(1393,1035949424760234190),(1394,1035946125889749192),(1395,8486466158589753508040),(1396,8782716688776668839248514517295126),(1397,10551929453568162258970),(1398,15906644173),(1399,37481017459623294560436276),(1400,542278793642921171429886263318),(1401,136904701657257),(1402,9187577556224555032690),(1403,1121523315976364201),(1404,9187537018878160076914),(1405,65894353303314524758671559),(1406,71032952232058840738758770),(1407,12618117929806504124441),(1408,1040455772629491847),(1409,136905574195431),(1410,8486466158589753491531),(1411,1139547610761887858),(1412,9187564045424532250829),(1413,8670983144970533838963),(1414,1711502556964552764),(1415,12765561280205473407007),(1416,1121528814004240556),(1417,1058466323049701515),(1418,11437373169657520209951),(1419,837756402579759239),(1420,1139540462795399282),(1421,8707921672962785788108),(1422,1139540463198052466),(1423,1950094376806318112),(1424,1085473625149415592),(1425,8670983144970466771151),(1426,132506990280809),(1427,98416425255046),(1428,127008023134415),(1429,8338896712343852466290),(1430,37783211921946417352228890),(1431,1121528814205984976),(1432,123623216985036756824997898),(1433,1842040971433844776),(1434,4888575735318684794046332956573725),(1435,1121528813870293106),(1436,5050916748228279694518374927663136),(1437,9003029041347177382002),(1438,3911169165215450349574),(1439,36574175444400737622622240),(1440,596758433233301074223644999712),(1441,1032495794575179479632694444058),(1442,131957100331066),(1443,76171514199766513923891408),(1444,139104932765865),(1445,1292568831210225696),(1446,9298240006267967611082),(1447,76171182131347190535807180),(1448,12618009843415447429145),(1449,1666466567536140370),(1450,76473450479738995382894798),(1451,7707625169460437423097580949741640),(1452,33853797224871843798065196),(1453,13651113095330674655303),(1454,837769598262911122),(1455,824242854582960266),(1456,1058466873409667279),(1457,1085494517749522601),(1458,139104932823154),(1459,76473745650166570851860680),(1460,120410079993883),(1461,9335174027361318961352),(1462,10552235715936553009183),(1463,75264524642109967228846280),(1464,14429634643),(1465,16711614581),(1466,12765709898993713274909),(1467,1139543212648267957),(1468,3039579),(1469,8301976199303757439023),(1470,127558852821031),(1471,139103053611165),(1472,11806353092076122865689),(1473,981902930495455347),(1474,1085494518957547718),(1475,1085494518957662409),(1476,111838699131638170830815282),(1477,1121523315976626377),(1478,8892389116448459006066),(1479,132506990485703),(1480,132506990485680),(1481,76171477279255118197964914),(1482,1062978720179503218),(1483,139102986313901),(1484,1139534964968824946),(1485,1044962121573015718),(1486,1139534962686836850),(1487,116008611299462),(1488,1581114),(1489,1425487),(1490,5111781306086415294320222111416352),(1491,309521584070576447957808676896),(1492,8670956121169920614514),(1493,1058466873409265803),(1494,134702188298408),(1495,14905428604010761609222),(1496,127008761258150),(1497,71335294367430789385797746),(1498,127008022642823),(1499,9335137998014275797193),(1500,29319845686869884500394006),(1501,1396214294534086678),(1502,9187564043225106022514),(1503,118207768879242),(1504,8117553798412569755763),(1505,981902930294153331),(1506,1040451375120064627),(1507,9298244509318174605513),(1508,120406858768467),(1509,64079857652130375701569672),(1510,139100906021032),(1511,116008611340426),(1512,121510733349021),(1513,32038452888361113923944458),(1514,32038452901873012317683722),(1515,1085496716772851885),(1516,1040455768535589002),(1517,37782916796570231252451357),(1518,8560329705972183711912),(1519,127008023060630),(1520,9187564045425672831090),(1521,1058466323184050376),(1522,1085496717980852429),(1523,71032730754029767500349595),(1524,1121523315976560841),(1525,1292580927314640918),(1526,1135044010866090099),(1527,9298280541963484373107),(1528,284753715308100461477128036381),(1529,8486340029207381065789),(1530,1085496718383653069),(1531,1139539913106604205),(1532,1121498024121827481),(1533,136904768495769),(1534,11806479192865622130720),(1535,990912325082046578),(1536,11806479192865622065184),(1537,1121528813870399662),(1538,1139539913106481325),(1539,86446239720617418101612566),(1540,3579060207452397232153),(1541,1135044009322422387),(1542,136901480063090),(1543,1139543211641249949),(1544,1139539913106366621),(1545,1139547611097522345),(1546,132506251952285),(1547,581900130853547722570575782056),(1548,15101173963),(1549,8043618185727237677083),(1550,309514329630174497402702397472),(1551,14314966168713455632424),(1552,1139547607003398258),(1553,75264524660127112369651826),(1554,9335174027361318928498),(1555,5050916748228279694518374927654944),(1556,139104597278893),(1557,75264524660120517112094834),(1558,5111677307638172462085565896876110),(1559,130306826453197),(1560,986403230916870298),(1561,136905573720217),(1562,1139544862318100653),(1563,9187537021627811831922),(1564,1044962122311327951),(1565,9335038907277064642675),(1566,1058462474557808840),(1567,9335137998015349252265),(1568,1085497817761079469),(1569,1103511116020621519),(1570,616566986089566315569118585039),(1571,986399382491603098),(1572,10551929453568162258958),(1573,981902930159935603),(1574,114363102224523),(1575,1058470171206344843),(1576,1040445877025063113),(1577,8043645193034236928064),(1578,14020088512500852293692),(1579,179775788908616),(1580,1008927827197239452),(1581,1842034374364004401),(1582,113808983597131),(1583,819750800968704143),(1584,1058460275534192779),(1585,1121520566325100658),(1586,123158187483167),(1587,986399381619105906),(1588,9298244509318241714379),(1589,1058460275534569670),(1590,76171514199766512648708300),(1591,1085485721589465289),(1592,118207567519858),(1593,12987070831177367224352),(1594,5132063720829772909830683879964879),(1595,1085497268072095913),(1596,121510196502728),(1597,9187564043226314367183),(1598,1040445326933483655),(1599,1040455772629557383),(1600,1044962121035858055),(1601,1044962121035997319),(1602,86871619674145),(1603,1040449725315375251),(1604,134702590951592),(1605,1670883296013762582),(1606,9335169526510470668403),(1607,136904701190297),(1608,29319808829438023770046493),(1609,7505105637502890508614596360028190),(1610,1121530463137489065),(1611,66498447071048940483936394),(1612,12618090910408166268950),(1613,12618090910408166268998),(1614,309521584070535900715876286496),(1615,27808651550416138681237526),(1616,4766908538978287230469930816168050),(1617,118211594543305),(1618,986406529787306098),(1619,139104932528309),(1620,9187564045425673248975),(1621,16926990841650492131713038),(1622,86445058993852977741291542),(1623,1139543211977171151),(1624,37782326473739374294351901),(1625,74962256311735308865028210),(1626,116009685147786),(1627,118211392749703),(1628,128656686366774),(1629,1062978718568669323),(1630,309514329630138468605683433504),(1631,1058472919582457970),(1632,14020088505352482938909),(1633,1842004685268148230),(1634,11806479223652350337056),(1635,1747432393037717551),(1636,37782289463144991374442527),(1637,968390482010407062),(1638,1824007878944710662),(1639,123709890822301),(1640,123709018407069),(1641,1139547609218121885),(1642,123159598211151),(1643,932356186829086859),(1644,139102986346675),(1645,12654903332112488210463),(1646,126035128903319903525101618),(1647,120960977551507),(1648,1044962122311000233),(1649,1085491218744877209),(1650,1589821252104241226),(1651,29319845736440270149992480),(1652,130305752514731),(1653,1121520564580032626),(1654,1139543210836074669),(1655,10551947455322220896270),(1656,1040448076048335047),(1657,76473081472792229632860314),(1658,1139531116342476954),(1659,13651694059682269716535),(1660,932341339932188810),(1661,1085481323207401670),(1662,616564261504849560192244039702),(1663,313091682872998208164800610350533086134406),(1664,118210788909194),(1665,9150670557827942441133),(1666,1008921229322182856),(1667,19647258443765338347929626),(1668,19647073926779507122053142),(1669,1017931727581429874),(1670,8338874179505261527154),(1671,1058470170803470504),(1672,1017933926738837618),(1673,68312389450507019835555954),(1674,8523413684433464967302),(1675,7859263336087452590230),(1676,1085491219952951496),(1677,1040455773166624934),(1678,986402131404865678),(1679,8523382168583935721586),(1680,69823804979453883109982342),(1681,9187577554025263587538),(1682,544759813427198308464242081834),(1683,111829918476942290041921591),(1684,8855446083207043825806),(1685,11437499272096421175334),(1686,127008023109782),(1687,128107534688406),(1688,6789199049178161004692),(1689,127008760782983),(1690,76472638732920062094139546),(1691,1135009371148263485),(1692,8080637788417044865139),(1693,963870386017198219),(1694,8080637785666051260531),(1695,8486511180284925698087),(1696,9298244509316563935374),(1697,1121528813870399654),(1698,1013431426086076573),(1699,123708950970525),(1700,1040445877024710791),(1701,76473192207307015183794383),(1702,1049465171377447046),(1703,1121528814205796553),(1704,9335174026812368273522),(1705,129207784546474),(1706,1966286),(1707,113260301246479),(1708,12617969311018801094687),(1709,1058469622188712090),(1710,7600896314770914394139),(1711,8855274911783164182555),(1712,12987070831177165439005),(1713,2398324453952106733582),(1714,1085496717980573866),(1715,26296202859679909463449614),(1716,121510196109427),(1717,109412682375302),(1718,1058472919313989746),(1719,1058473471284396146),(1720,995415378779332754),(1721,9335169526511208620205),(1722,1139539913509134509),(1723,1139539913509036205),(1724,9150287705671201398812),(1725,9150566928848098377817),(1726,1085495068646342832),(1727,8265123232005697019962),(1728,1139543212648366256),(1729,72846451650959024357851345),(1730,1135044011469906035),(1731,1135028616763613340),(1732,132503232192687),(1733,9187523489386238115992),(1734,1085496717980590253),(1735,1058466873409249419),(1736,123159598211278),(1737,1139534414675697817),(1738,8043645193034236903457),(1739,1017937225139748978),(1740,1085494518957547689),(1741,9298244509318174744777),(1742,869298093518282912),(1743,71032952232056091825291378),(1744,1121528814205984944),(1745,8486515702034012422344),(1746,9335137995815923720368),(1747,132506252443860),(1748,1139544862318485692),(1749,981871590654828571),(1750,990912328639144093),(1751,1139544860908757149),(1752,9298140884736309698590),(1753,1121523315976298665),(1754,8892398125847945208020),(1755,1058466322848104590),(1756,8892371091604051705991),(1757,1121524415823773900),(1758,118210789040295),(1759,1058466322915647630),(1760,34760011924705551143452694),(1761,9150422813659485626426),(1762,1117015863091470423),(1763,1049465171444646094),(1764,68008866511834724789551238),(1765,8892344068353730928655),(1766,8634058125027780444298),(1767,623997044324487282064853745838),(1768,1139539913106628796),(1769,1121531011081502901),(1770,123709756276893),(1771,7711567784658569765017),(1772,6789217058629136621704),(1773,72544293924475519219761333),(1774,1581110),(1775,1121528814205788361),(1776,981899631557959818),(1777,132506251927705),(1778,9150666051479267508390),(1779,119857237205085),(1780,1058466873409658961),(1781,8707921672960638042284),(1782,1139539913509404845),(1783,9298240006267967209642),(1784,76473561092630749182853276),(1785,8671005660219421343883),(1786,134704604553366),(1787,6715326496793754263686),(1788,9335169526508390031475),(1789,9150566931049000927325),(1790,9150404784419448447030),(1791,1099002568590942322),(1792,120410952753266),(1793,990912328102273181),(1794,1058470171944280203),(1795,940931153109499728499986358304),(1796,9335169523759611019379),(1797,103367622207080622914215958),(1798,136903225057464),(1799,9298240006267967250602),(1800,71032878391039350506381512),(1801,11437499272096421175318),(1802,986406527370879090),(1803,139104395993248),(1804,995413728840712327),(1805,3039519),(1806,126456051392551),(1807,15705358383),(1808,1121528813870227632),(1809,86446239720617418101612558),(1810,75264524642109965081100456),(1811,1558357077675171922),(1812,1917134),(1813,7896044219949998620695),(1814,123155906756641),(1815,1916975),(1816,1049459124130619506),(1817,986406529921523826),(1818,11437373169657520111647),(1819,1139534963089514610),(1820,11843201538727830872090),(1821,11806208974138932191257),(1822,9335137993614417010803),(1823,131957100642400),(1824,8523382168583667310797),(1825,123709018071193),(1826,1526752711352213510),(1827,1824026575072108616),(1828,1837537373954220104),(1829,1139528917520367730),(1830,20771641845889830796681256536807456778),(1831,9039945047492800405619),(1832,1058466322915647623),(1833,1751932692720738310),(1834,8892389113150192607367),(1835,9187537021625127215218),(1836,1085496716705767594),(1837,1085496717511073962),(1838,1085491219147251865),(1839,8338910223695174844530),(1840,9187564043226246914162),(1841,123709823656093),(1842,123709756547229),(1843,1418650926796947470),(1844,15705161902),(1845,131957100380224),(1846,25390246441298027364966406),(1847,1751930493697449994),(1848,15637487750),(1849,1441249191900184608),(1850,123709823811791),(1851,12765583798204147130397),(1852,162181455118376),(1853,126458871267424),(1854,224307486441571),(1855,1121528813467541680),(1856,1139543212648267893),(1857,1058472916428152946),(1858,15237528551830545948698),(1859,11843327642267988451354),(1860,8892393620046609809580),(1861,13023919262985399754778),(1862,136905372786805),(1863,1058460275534569614),(1864,17833574498879822037737478),(1865,213862125977699),(1866,9335174032310597722319),(1867,1085497268072161446),(1868,76473450484245343788908701),(1869,1139527816330846322),(1870,1139543212648169648),(1871,1085495068646301872),(1872,136905573802137),(1873,123158188458017),(1874,1058470171944542347),(1875,129206173704365),(1876,1625868191467806792),(1877,139104060121269),(1878,1139543212715114672),(1879,9335110974215340597362),(1880,33853944816841031007215656),(1881,33853944816850376856051752),(1882,7711644334306893152404),(1883,9298276025712023183453),(1884,38386042735230309766337391595998986354),(1885,13651113095329869389874),(1886,100061396852759),(1887,138553095626845),(1888,1425515),(1889,8597011493599088656532),(1890,14020088509750865256508),(1891,792727004046802990),(1892,15237960912789815353375),(1893,123159127523375),(1894,131957100593242),(1895,136345952133207),(1896,16108044494),(1897,7018189138991282721664266175774751),(1898,15436726319),(1899,9298280541963484291187),(1900,83569393999959),(1901,10551893420373096783894),(1902,139104932503705),(1903,29319808829440772280672285),(1904,8707921672962383143112),(1905,136343804387383),(1906,12618469225971206258775),(1907,299616249518986732075724759071),(1908,12654858277971051143182),(1909,16107814959),(1910,100063678832697),(1911,136352328237113),(1912,11807033199941621612576),(1913,1062978719373934731),(1914,9187564032779678744752),(1915,8671010164368401842290),(1916,1966127),(1917,86742825904327641916506138),(1918,1687599),(1919,160950341171321142648986877966),(1920,15705161921),(1921,126457663193152),(1922,1687726),(1923,8043708259925788049435),(1924,136905372786872),(1925,8043744286519219970071),(1926,215421213946507966182341214239),(1927,299610809168213914324107051039),(1928,131956630470770),(1929,792352958149339777467081490464),(1930,1085497817760636975),(1931,10552519497137359413270),(1932,8892389113699075989684),(1933,1139543212648267964),(1934,1121528812595151032),(1935,74054565611136138632970388),(1936,309514329703889412803088572422),(1937,1085494517749383337),(1938,9187577551273732784242),(1939,1085494515601842257),(1940,123158188490785),(1941,136901345615986),(1942,113643491624268673533354039),(1943,8154420235271450837128),(1944,9150512902143969075257),(1945,7859141725703172726934),(1946,66498779238544706291048588),(1947,111829881506892948957519927),(1948,4543710409148386094868209466605594),(1949,9298244509318241558704),(1950,9298212975316300472413),(1951,5111711971772808855189187672096916),(1952,230281330858954635311359008774),(1953,616566986052654815771499258056),(1954,9335110971468507898056),(1955,1008911880251736097),(1956,8265069192108837552161),(1957,1121528813870047385),(1958,626472622171607629910320201843),(1959,117651435413527),(1960,1139543209829310579),(1961,3579078221848289452046),(1962,86871888371745),(1963,708167596529302768272017711126),(1964,10551974491763392094230),(1965,1884207),(1966,1008911880251703329),(1967,8855446079355061403737),(1968,70730425570698808674344991),(1969,9335137998015349399721),(1970,9150512885652569923662),(1971,9150566947541339070491),(1972,9298275991627162722397),(1973,9298086840441269624910),(1974,9298122867041077305433),(1975,8486511163792654278743),(1976,76473450479738993033724076),(1977,284753715345052498618726211606),(1978,20771520173717849972199756823442079776),(1979,9298140900131283918875),(1980,126458468614234),(1981,309512515282083774287235506190),(1982,75264487721597473333584079),(1983,1058470170803527819),(1984,7121271971551621914777),(1985,8043618171432042995739),(1986,36558191914900458220800452084559372427),(1987,995409880751382726),(1988,1040455771018895529),(1989,8670987648570161209459),(1990,1085484072322023566),(1991,1103501769634365555),(1992,7896044216647773003834),(1993,114910240563337),(1994,1099007517198532722),(1995,626472622171535567917967384691),(1996,11585046203638290464813),(1997,9298140883638609731611),(1998,1085491220087267537),(1999,85772107784223),(2000,8486484144393913065499),(2001,8892344059007814869023),(2002,1499182),(2003,1581102),(2004,138554170458236),(2005,138553901826172),(2006,1884239),(2007,123155906789409),(2008,1917041),(2009,128658297012282),(2010,128658296766492),(2011,128658297274458),(2012,8486484127351483146333),(2013,71335294263840300300902575),(2014,12986944727088460570656),(2015,72846267147483441855578226),(2016,990912328974811250),(2017,11584825526706189361181),(2018,11585118260681968443421),(2019,1040449725651320982),(2020,1966159),(2021,544759813501309575274909819018),(2022,15705358542),(2023,9335137998014946705584),(2024,86871888822305),(2025,131956831895610),(2026,131956832206944),(2027,1058466322847604819),(2028,1966310),(2029,9150666047630171045977),(2030,9150593984536695742522),(2031,9150593986731289845789),(2032,136354877866097),(2033,136355549855864),(2034,105559626096665),(2035,16108011703),(2036,1058466873409659027),(2037,76171182131347190535807123),(2038,986402131270672523),(2039,1499200),(2040,8670987648569691291822),(2041,1139531116342124698),(2042,8486367051903113371681),(2043,1017933924591100018),(2044,128658297061440),(2045,15705358510),(2046,15705358519),(2047,626472622171607639805522198643),(2048,76473708761179823164465352),(2049,1058459725174530187),(2050,9150670557278186627245),(2051,1425511),(2052,76473450479738993235148974),(2053,126456722620463),(2054,126457663143994),(2055,916113412467674390415538610231),(2056,1581086),(2057,1884334),(2058,1884343),(2059,1085484072322023622),(2060,282266651374322594358569009170),(2061,1499239),(2062,2535600816706162261670368614023197),(2063,1058470167649075334),(2064,128658296782878),(2065,1035945575932190859),(2066,7084401006901038776476),(2067,9335137998015416565948),(2068,10551803340134145040398),(2069,8670956116774760267930),(2070,581898014790542441863391010931),(2071,76473561115163589048770715),(2072,596758434229817130051825942666),(2073,8892299034010014261387),(2074,139103322112200),(2075,118211795402866),(2076,8302003222002040750194),(2077,1017931725567844466),(2078,7859263322892843270280),(2079,1067473522573025395),(2080,36574249186331140179812377),(2081,8302021239699354034383),(2082,8892371096552592826482),(2083,287236849089221411937397956634),(2084,105561236906039),(2085,11437819058456290058262),(2086,1040445326731919498),(2087,1531950),(2088,136355548954703),(2089,963857191877664907),(2090,123709756670152),(2091,8634067138824910782578),(2092,8523382168583599734931),(2093,8855419042361449373723),(2094,9187564045425672847533),(2095,309521584070553915114385768480),(2096,309521584070553915114050027549),(2097,8670956117324985540767),(2098,123709823377561),(2099,1950137255880548374),(2100,616566985868164850988013240472),(2101,9335169526511208628397),(2102,1544752266454679566),(2103,69823804979453883109859462),(2104,70730204160229230425260170),(2105,1035946125889773774),(2106,1302574),(2107,70730462468694406227099762),(2108,128657491869786),(2109,1058470171273437386),(2110,128656686399546),(2111,128656686448704),(2112,2765597323873894501233102599801528575169085462),(2113,8265127751551800688754),(2114,27808651527885493341773846),(2115,8265123235304366096417),(2116,1139543212648112304),(2117,8338896710697806643314),(2118,10588822942266880737311),(2119,15089999637986056478759),(2120,1950145502217682958),(2121,9298167939323516395550),(2122,132503030833198),(2123,571996609764109550677863374870),(2124,55312968343251016309014559),(2125,8634058125027579117706),(2126,1085496717645291693),(2127,11879669806),(2128,131956025802831),(2129,309521584070549423609117614102),(2130,27808651491859996669722653),(2131,128657894522976),(2132,16926990787607296603275286),(2133,7932820613957418115208),(2134,15436726431),(2135,1589880075775041558),(2136,9187564043226247192749),(2137,113643639274792352479641625),(2138,215419400557778545337688121373),(2139,284752505349182113926925770781),(2140,284752505349182113926925770778),(2141,1400667868462891030),(2142,12765664862997775466522),(2143,139104932823221),(2144,132503030800430),(2145,1292583126337929242),(2146,995415378242396298),(2147,11621840609843316252698),(2148,86441553675610017862246425),(2149,1292581477406097430),(2150,7084369463005371957271),(2151,1558366973212639306),(2152,139103321710749),(2153,981897982156300435),(2154,37781108803955435071840278),(2155,9298194926832661831741),(2156,27506087995559712257204238),(2157,12654984380961251581974),(2158,284752808613717738307371589654),(2159,7674777888649368551563),(2160,309519768837001462063827255318),(2161,871584749544235018415329902624),(2162,1058470171138973835),(2163,8523382168583868612758),(2164,9335137998014544224463),(2165,1139543212648169641),(2166,39050413336787440355872343760093520008),(2167,1058466322848489614),(2168,37480131907821365780611100),(2169,9335137998015349202993),(2170,7859141724053636825224),(2171,623994324019996184319509495980),(2172,26297162157928485549760526),(2173,12618009843414642122777),(2174,1932094823784398874),(2175,113813212414094),(2176,8523413671237714567306),(2177,517286689366230118061172669833153459150879),(2178,2535585955985303143781221217329166),(2179,1540347076943732806),(2180,127243907094933251748798519),(2181,12987052816778924843040),(2182,12987052816778589241376),(2183,1139531116678127770),(2184,1121528812326428718),(2185,1139534415481004185),(2186,9335174025712856965339),(2187,105563720744993),(2188,1085496717980688557),(2189,9335137985368885264541),(2190,10552501410720838311962),(2191,123709823754443),(2192,1540340479806816278),(2193,11843354684208932642848),(2194,37222278495847171376844260680000602142),(2195,10552379826725038841878),(2196,542278794823679445675146977338),(2197,986403230782185611),(2198,871585958027008451779867836448),(2199,1139531664017686696),(2200,8892371099298821431468),(2201,16108044471),(2202,9150422813657874776121),(2203,9150449851754554531870),(2204,9150666030035837517881),(2205,76473450479738995181469876),(2206,76473450466227095982366896),(2207,96718677800160054364004384),(2208,554655172828305338993608933512),(2209,9298140911124588765262),(2210,1139531664151781490),(2211,136354878570616),(2212,9335137995815923671154),(2213,128655745876015),(2214,604187585622731814663048880192),(2215,131956831944768),(2216,1966183),(2217,8486322015906839584791),(2218,71032730763038616022532234),(2219,9187537021626939244658),(2220,123157047656481),(2221,123323420671523352985853984),(2222,6368939076971017257972522568499240),(2223,37783396492986988307603485),(2224,36574286205931623916429337),(2225,128658296922170),(2226,131956428505135),(2227,136903090692231),(2228,1966254),(2229,1966263),(2230,1425521),(2231,309512515282083774287235506198),(2232,138553901154351),(2233,4665493998454194643506903682244640),(2234,5111736738430579021288643240517664),(2235,569518310358178036727345963040),(2236,16108011567),(2237,1062978718636040331),(2238,1058466322848080019),(2239,616568195162869804197345689739),(2240,100615918420001),(2241,1135007721880821821),(2242,1085496716369961130),(2243,60149335686491133622616095),(2244,13023964301730452537376),(2245,9187564045425672855666),(2246,1414224295198343194),(2247,8523413693780991590574),(2248,9187446934790850691186),(2249,8892389103253648261258),(2250,856725235101792191927217176635),(2251,75264155635162102235725938),(2252,70428452356703584060072050),(2253,614091105937131996633853861981),(2254,106390084357094681826557981),(2255,1058466322847948881),(2256,132506252435616),(2257,9335137989765589434525),(2258,1139543211641364653),(2259,123709823656089),(2260,1139543212648005808),(2261,75264524642109967228846253),(2262,2878011856362208878602),(2263,8670956121173276352647),(2264,1139543212647907389),(2265,1085494517682487497),(2266,123709018349721),(2267,19109802617489906722472713629464903711),(2268,7084252335878412132379),(2269,131955221004312),(2270,121510330515570),(2271,1085485721589457035),(2272,8302030246898474532978),(2273,71335294367415393269940338),(2274,76473413581743949264609484),(2275,1058472917166080071),(2276,1747449987975569480),(2277,132506252378272),(2278,1085491219147604110),(2279,856729466342246424166632407071),(2280,40047760311273757084720126559883165810),(2281,8707921672961107804332),(2282,284755831075917288663582760974),(2283,623987673857896919475488555039),(2284,1008911879848075288),(2285,2631807835409711127757329213258795449840803980),(2286,794828234982557883416661385238),(2287,544758000112580153331349168281),(2288,94905288935630121780789279),(2289,52174531574125303540517569615538561070),(2290,240186967199484584104573526038),(2291,29319661214943689786515481),(2292,9150593986729276547159),(2293,767597785800937653287935950886),(2294,4462669911486872350414054800588938),(2295,856729468851143229779579912251),(2296,131957100298294),(2297,8301904116411758010391),(2298,131955221282874),(2299,9335110967620351402099)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574519,get4 s2574519 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574519 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x87633a821d0d31 0x398a04fc09f0c39 0xdca6a2c19b1a8a 0x16c456451f9864a) (w 0x1e1c33a51fb84ba 0x16a8ffc6f723fb 0xd845ee52018a12 0x48161ed8e02a407)) (q (w 0x20842eb83611001 0x41e427788649003 0x3ab41358e6890cb 0x481e5aa863914ce) (w 0x27ec5038d4b0f49 0x18fc756920713aa 0x18e453385690c82 0x22343998844a40f))) (q (q (w 0x281c5bf8f290bba 0x9ac4ea8a2d0f2e 0x188c75689fb04e2 0x299c2b486410c7e) (w 0x15a6903852f0c72 0x8cc24e822b0d65 0x17f2903c5c714cf 0x282a718ce311c66)) (q (w 0x38ce41b882f079a 0x22da904ceef1415 0x22de904884112ce 0x1e9479490491415) (w 0x188c71887a10f5e 0x2e44138822b0d0a 0x141c28984e70b8e 0x8ac8354e3192c2)))) (q (q (q (w 0x171c71886892093 0x254c25e8932a413 0x3ca47e087a1214e 0x27ec5348d050ae2) (w 0x2e4467685ff086a 0x894311920912fa 0x303c614834b0456 0x171c58c8e310d12)) (q (w 0x353a533c5c714ce 0x178c09d4e318b8e 0x25845c8826b0f2e 0x105c09d52098b8e) (w 0x281c906cfcd2417 0x1a2430b82250a9e 0x48269048a670b8e 0x299c90490491bf1))) (q (q (w 0xb8c11d8370a41f 0x1b9c37e8797101e 0x203e140869f0622 0x5ec908ce171e51) (w 0x288c86387a0a427 0xa945448109190e 0x484c1b4879519ea 0x30a45108491190f)) (q (w 0xc946468f5112c2 0x171c5c883510682 0x48246fc920f0456 0x188c32e521594ce) (w 0x1acc1718c29242f 0x203c760877f111a 0x15c41a08325242a 0x37e411585c70bfe))))) (q (q (q (q (w 0x1e5a407ca672412 0x17746148491190e 0x203c42286b3071e 0xd041928c8d1ea2) (w 0x171c9078b9106a2 0x299c9048df90456 0x188c7ee8948901f 0x124490984451652)) (q (w 0x1acc1c7907d1852 0x203c41b8827079a 0xc946468f510576 0x171c5c883510682) (w 0x37e49078ced0456 0x297a359ca672412 0x1e8462481030f6e 0x18c7c98b1712be))) (q (q (w 0x96c67a84ad0f2a 0x6b4184921306d2 0xc947a881a90576 0x157c67683510682) (w 0x17fc11285a90ac2 0xe3c24884990c46 0x171c3ac8b91191a 0x37e411586b3241e)) (q (w 0xdaa2b0ca672412 0x15849048df90682 0x203e5338f510576 0x252437a8e85106d) (w 0x40443088051e26 0x4240b481731c2e 0x6b4184880f19ea 0xc947a881a90576)))) (q (q (q (w 0x33b487482310682 0x124424c8623044a 0x1d645c88c8d071e 0x37e411586b30b8e) (w 0x8c62b08a672412 0xaec3cb85e31461 0xc2490982308613 0xe3c2488561095a)) (q (w 0x16a4874855f0eb2 0x2e4467685ff0d66 0xd441158225241e 0x3d449048c8d1bf2) (w 0x37e2118c5c714ce 0xd04704430986a2 0xd449084561835a 0x16a60bd8f511bf2))) (q (q (w 0x2e8a359c3511e51 0x178443c475984d6 0x27ec5168f5a901f 0x18fc3ac879f071e) (w 0x1e5c2d485c70d0a 0x171c344852104d6 0x3ab252fc5c71d5a 0x321e2e38b9184e2)) (q (w 0x297e6438a5f1e51 0x297a704c519071d 0x171c342863f2396 0x180252fc5a902f6) (w 0x171c58e8e8594d2 0xd441a5822b1e52 0x1aca2d4c5a914be 0x1ace0bd8e170696)))))) (q (q (q (q (q (w 0x209c3e9818d105d 0x36848d4920c831b 0x1acc2e3813b0eb2 0x9ac71245a98b52) (w 0x2dfa359c1a91b42 0x3f323accc0f1c62 0x171c24e854f16aa 0x297e09d841706a2)) (q (w 0x3a9c0e580051bc1 0x2dfc13585511d2e 0x1d6452f8da10d66 0x6a415d813b082e) (w 0xd442e3849d0462 0x2e3c5c24759981e 0xc263ac830894bf 0x37863ac8d731ff5))) (q (q (w 0x425451689fb1131 0x3a6c6f0911b07fa 0xff62e383510612 0x27ec2f087331085) (w 0x1e5c3d7897d1daa 0xff48d4826b13aa 0x1d642d481a9035a 0xc2434286231d36)) (q (w 0xd445c885c706a2 0xd2c64343098b8e 0x20ac76f87ea8697 0x1e843e9882d105e) (w 0x40e738810287fb 0x1cce71a8d2b0fd5 0x3a1a3acc2bb1ddd 0x20cc08787730656)))) (q (q (q (w 0x20ae43887df108a 0x3b025c8c5710cc1 0x387c8274de184d6 0x3e4e4188d751c63) (w 0x17843cb8d8d22c5 0x340a7c9c54f1f26 0x177c2f087970276 0x176c09d511b8b8e)) (q (w 0xb7c1718637110e 0x1d9c37a877305b6 0xcac51186ed0dd2 0x446c7d087dd1086) (w 0xc242d482110cde 0x3e4c14082310696 0x446e4b38aa29f27 0x31628b1d1b9107d))) (q (q (w 0x154481386890892 0x1acc2bd8b2f0c2e 0x14dc41750278b8e 0x188c34184e71b4a) (w 0x1bec459873d0cba 0xf3441383730df2 0x46e62ff8571106e 0x14dc19cc33910d9)) (q (w 0x1bec374873d1446 0x43c74551cb8dea 0x2a8c41f87d50a6e 0x21d2745d1cb06e6) (w 0x26ac17191cb821e 0x1d0434f8a2322c6 0xaec74589670a6e 0x10d48dc84e71b4a))))) (q (q (q (q (w 0x37e4192822b19da 0x8c418490270ac2 0x171c2d4834b1f26 0x22d41b94da58576) (w 0x216c41d88b58cba 0x3bbc32e4e8b9462 0x288c37688b30f5e 0x178c3cb83691b56)) (q (w 0x17fc2b884451d16 0x8ac67684352372 0x409c2b08df9064a 0xd2c7c982310612) (w 0x188c15d85c70b52 0x33b2904cda51852 0x171c5108df919aa 0x8c41848f93204e))) (q (q (w 0x33569048da50576 0x21d441f910910d9 0x1bb651190470dda 0xc4475d824323d5) (w 0x1bd436f86e90f1e 0x458c1b487971de2 0x393c3d086ed1b56 0x188c9048cd51d16)) (q (w 0x46e41408da51852 0x33b42ff84350ae2 0x37e42b083250456 0x171c15d8f93204e) (w 0xd2c18485a90462 0x1bb617188b48ac3 0x22d637691cb0fc5 0x237266ac5df0275)))) (q (q (q (w 0x27ec29b83690c7e 0x254c7ef88dd9d82 0x10d43f18875111a 0x211462988dc9b4b) (w 0x3694376883f20fe 0xd2c18485a90462 0x180421a85ff0ae2 0x41ac756822512fa)) (q (w 0x210246ec5610b8e 0x15c446e887f0dda 0xd2c2d485c70bfe 0x171c676849c91bb) (w 0x26c486982929c9f 0x149420b854d237a 0x393c204813b1e4a 0x23746d082330c72))) (q (q (w 0x8c42e381ad0576 0x8ce18585610612 0x3a2c3d188b707a1 0xc2e2fe85710616) (w 0xc2c2b4855f202d 0x139c1a5826b0b52 0x1e842fe8403213a 0x12742048a53208a)) (q (w 0x1254292856118b2 0x8ac34482310d0a 0xaec18485c70466 0xc2c45a91628617) (w 0xd2c2d485fd0ae2 0x14942048561093a 0xc241188685092a 0x171c119822b0d12))))))) (q (q (q (q (q (q (w 0x8ac59286ec8467 0x171c8d28689106e 0x3784592430b8b52 0xf4641b88330dda) (w 0x15c476086ed1119 0x149420483610bfa 0xf441a08685092a 0xc242d482310b8e)) (q (w 0x41221e8c2330616 0x18fc2478da91f2a 0xc2c1e8909d0a4a 0x8cc2b083090462) (w 0xf4676088448617 0x1a1424a8525213a 0x209c1a0868906c2 0xc2411885c70616))) (q (q (w 0x20c2185c2330696 0x15a630b834119aa 0x171c119830b093a 0x1cf429b42338ac2) (w 0xdcc21a891c8617 0x20bc2b483cd0c02 0x8ac1a085c7104e 0xc4c79691628ad3)) (q (w 0x1cec6d2869f1166 0x139c2b485370e82 0x9ec21a85a90696 0x17fc2b8848f0c3a) (w 0x41143d088fb12fa 0x1804204852520d6 0x1a0c61a822b0612 0x8cc31182310b8e)))) (q (q (q (w 0x3b0245ac2bb0ac2 0xce479c887b06d2 0x41143d088b512ce 0x187413d906b12fa) (w 0x18042048525091e 0x8c42b4822b11f6 0x171c34184e70612 0x15841198623186a)) (q (w 0xce615d85a90696 0x1bd455182d912e5 0x15a443687db1252 0xd042e3868309ce) (w 0x1cdc29b4341986a 0x21bc6768929086a 0x185c1a08cd50fba 0x30d427385690672))) (q (q (w 0xaec11986230d06 0xc242d482310b8e 0x4119c5610696 0xce44cf893c8673) (w 0x171c58e8a690466 0x3a1219cc5610466 0x2c7419c86890456 0x8ae2b082330b8e)) (q (w 0x29a449e8a2d0001 0xc943448685092a 0x1d62119c5c70456 0x8ac192849d0696) (w 0x223219cc5610b8e 0x1e844038ec11416 0xce470f84e7208a 0x1024300826b0f2e))))) (q (q (q (q (w 0x12541198525213a 0x1a24342849d0c46 0xc242b0822b064a 0x8ae2e382310b52) (w 0x125c0808ab11e5d 0xb0400b82be8467 0x176c09d88e0802f 0x176440e43099106)) (q (w 0xd646ce81ca8673 0x57428e8e2c8683 0x3b043d4434b9f3e 0x47647f288408a4b) (w 0xd2c80845618a3a 0x15a40c785608ad3 0x1e541ae87b30a3a 0xd747d7418f8696))) (q (q (w 0xda421d434b9e52 0x382448f89390ac3 0x15a61a5851502f6 0x3d441ad89390875) (w 0x15a488b834b02f6 0xe0c1ad82768877 0xf244888bcb068e 0x5ec10c851519c6)) (q (w 0x10ec2b49117031e 0x445c49e91b50696 0x8660c7834b0ad2 0x10ca13bd0cb02c9) (w 0xd1e039825b19d2 0x344c688809b0a51 0x2c6452f838e8697 0x10ee2a587050b72)))) (q (q (q (w 0x16e46128639122d 0xb6458f87408a2b 0x180421a86690a6e 0x175441a456989ce) (w 0x171e2ea88688b53 0x20e23acc6250f11 0x20943e688972082 0x1ece2f187bc8f13)) (q (w 0x213c42d885922c1 0x1ece3d987990bc6 0x220e69589cf1e6d 0x254a185c30b0ed1) (w 0x214245ad0a7097a 0x3b643d2486990d2 0x3c246448b02916f 0x23ee136826b11bb))) (q (q (w 0x21fa488c45916a1 0x27cc76849179d6e 0x24a61718372923f 0x212a4b9cd8516dd) (w 0x381a4cfcd37149e 0x448c49449b18f0a 0x297e36f8d2a949f 0x29a617184bd167d)) (q (w 0x1982551c06d1189 0x1fda4adc4a512b6 0x14da58fc7fb0ba6 0x235480b4b6f99ca) (w 0x1bc53d48d5a37e 0x29ec80b916894f7 0x2f2e507918294f7 0x21c43ef8f53100d)))))) (q (q (q (q (q (w 0x2f2c4874c359d82 0x283c4d785371082 0x68c2278153186a 0x59435a873706b2) (w 0x19a44494bcb886a 0x211c4ce82d905da 0x10b45e5879114ca 0x36c1ac80b50bae)) (q (w 0x123c02780470f2e 0xe3423084930922 0x1e5466b8a7b0716 0x54c88b4bcb80c6) (w 0x379c29b4c3582f6 0x68c21a81530f4a 0x98c39b8a65085a 0x30d40b28bcb0d6a))) (q (q (w 0x335c02780470f2e 0x1e5406d8359016a 0x123c249846100c6 0x38c04e800b14f6) (w 0x46486141a38866 0x1e8c3cd8f1704c7 0x2c1f1835f14f7 0x2b5c70f4bcb879e)) (q (w 0x2f2e2288bca98b3 0x2f2c644cc850f39 0x38c06d81a306b2 0x36e05a809d0f2a) (w 0x21e2071c2631155 0x28047fe41a39476 0x36c04e80e7004a 0x283c8b840cf819e)))) (q (q (q (w 0x387c404883122e6 0xd7c1b287970bc2 0x11d42488d711fde 0x33e06d80cf013a) (w 0x11ec1c68d6d20e1 0x119c1c740e788ea 0x27bc87f8551150a 0x98e012856f1402)) (q (w 0x33c005802501ce 0x33e65a80db013a 0x3fbc0678b5f1909 0x375447340cf813a) (w 0x39e0bd83592302 0x30d251dc35911cd 0x54a5afc04f008e 0x28ea5e5c04d00ae))) (q (q (w 0x39c6b8817b0a82 0x21b4071882e81cf 0x30d60cc8bca9477 0x114405a83cf14f5) (w 0x36c1af879501ce 0x335c2924a7b813a 0x22bc65f8f5a990b 0x1e5c0028c850866)) (q (w 0x36c23d8a7b19ae 0x10ca457c0cf013a 0x4fc3314a7b809e 0x198e66b90df086a) (w 0x32163a090670865 0x29ec27184e70cc6 0x39c05a846707c6 0x22bc06d809d0f2a))))) (q (q (q (q (w 0x12f413b4663819e 0x223451a8063100e 0x30cc760880b0866 0x198c23b8a27091e) (w 0x414c0738451016a 0x1e841f18cd70f2a 0x36c04e80cf115e 0x110c69e8f1081cf)) (q (w 0x29d42d9912b009e 0xd7c66b80e71402 0x36c06788af07c6 0x18c83640cf813a) (w 0xe442288d1d0952 0x36e26c87a107c6 0x36c8c0850911cd 0x2fac0b040db86b2))) (q (q (w 0x138c084812d222e 0xe441ac845101b6 0x1e5405a87a107c6 0x3ec206dc0cf0956) (w 0x1eac5e5893915a2 0x39e1ac817b222e 0x39c26ccbeb1e2d 0x114451a835f0f42)) (q (w 0x124c1c6847b1ae2 0x13643d040e788ea 0xd64473839108a2 0xe2c1d780e706be) (w 0x1e5405a80db08ea 0x12ac04e802d0722 0x33c016800b019e 0x11144f740cf813a)))) (q (q (q (w 0x940168a0111c2 0x98c067809d01de 0x274077802d0056 0x42c4fc40db819e) (w 0x3e48708f3f0fa2 0x23e47d986d505b2 0x1d6c33488e71ff2 0x96c1ad836103e6)) (q (w 0x3ea43cb86650bf6 0x113c09d90211c3e 0x280401580b5082e 0x135c26d89ef01b6) (w 0x9487f807d0866 0x289c06780ef005a 0x27423b84930716 0x119c4fd88e081cf))) (q (q (w 0x27bc50080e709b3 0x2740778025005a 0x21ac44b40e7819e 0xec088806a8b67) (w 0x280426c89ee80d7 0x2740778025005a 0xd841a344d9819e 0x198e34186f31d82)) (q (w 0x3ecc600891b21c5 0x9747d48ff90bb2 0x82e681820b04b6 0x209a1a3c6f3068d) (w 0x82a36ac99f1a6e 0xb40158361068e 0x3b044f78435004a 0x11dc51389b50cc6)))))))) (q (q (q (q (q (q (q (w 0x27bc500802b09b2 0x94016843309ae 0x39c067809d01de 0x1292105c0db11ce) (w 0x136625e83479532 0x82c331c88d10f6 0x1e8422880b511ce 0x36c012802d1402)) (q (w 0x27407789ef086a 0x1e92105c0e7019e 0x1c7c2528ecf01b6 0x11443d080e70e6e) (w 0x1764871475b816a 0x114405a86630eb6 0x10d406d8a010f42 0x3bc012802d13de))) (q (q (w 0x1d6e07380cf013a 0xd340308b970705 0x79c51f48af9212 0x3dc23b88af06ae) (w 0x3ebc64b80ad015e 0x1f4105875b02f6 0x43fc06d801f000a 0x153421984d709b6)) (q (w 0x3bc012802d1402 0x7e07380cf013a 0x1f60bd8c971f5d 0xb40158263003d) (w 0x7e067809d01de 0x36e1c6848f192d 0x39e43985d310dd 0x15040bd81e781c6)))) (q (q (q (w 0x1e5440483611fa6 0xfbc6b683cf08a2 0x9405a8d710866 0xac0028475071a) (w 0x3bc016801f08f6 0x27ba105c0cf013a 0x33c077820b089e 0x7c23a838d0716)) (q (w 0x12f475b420b813a 0x255439b84a50a6e 0x212223bc6b90d6a 0x11de23b84d9115a) (w 0x3c942fd85a504b5 0xf3c51d84770cca 0x27bc21988e7086a 0xac05a836106b6))) (q (q (w 0x283c8098025005a 0x11d42488d71146a 0xac6b684510f42 0xb400f820b08f6) (w 0x11de04e80cf01de 0x14da26cc4bd19cd 0x1cdc26dc7a51d7e 0x94016866c8eb7)) (q (w 0x10d41e78b6e8cdb 0x9401689ef0866 0xd840a0807d115b 0x1fd46d887f3200e) (w 0x35b450784770fee 0x11441058a350cda 0x3bc016802b000a 0xe3423d8d71019e))))) (q (q (q (q (w 0x7c23a84910926 0x336c252401f813a 0x23540378f1080fb 0x82e231800b140a) (w 0x82a23bc09d13d1 0x7c25580d9013a 0x82c56b84328417 0x7c255809d01b2)) (q (w 0x19b627688ac8417 0x1fde3d287a30f62 0x27ec0158d6d1011 0x3941c284630956) (w 0x7c04e80cf0416 0x1e540f38fd2915b 0x27ec1e788ad06c2 0x941c28d6d0866))) (q (q (w 0x82c0728e2d0056 0x27422880b508c6 0x79e00f84ab019e 0xe144da8a0f0fed) (w 0x33c22880e51c5a 0x2e0c247809d1f1e 0x82e00f84ab03ce 0x3afc1f28c850a6d)) (q (w 0x262c21a800b0f4a 0x65c0a9438586c2 0x1ad421a875a82a7 0x1d6e11c8f171316) (w 0x1d6c3cb90030015 0x54a1c2c795070a 0xf94219804f008e 0x54e4738faf0016)))) (q (q (q (w 0x26d421889e91315 0x3640a98385141e 0x2747c780b50416 0x79c5c1848f0926) (w 0x1d020a9c01f0956 0x3ebc3d285372122 0x72c0d489b30a26 0x138c2d68a8509ce)) (q (w 0x13c028912b0a9e 0x18c1f08ea52006 0x2c53a84351402 0x28041f08025202e) (w 0x2d40a9846d08c2 0x7c25580cf013a 0x32d468d88e082a7 0x54c236855103cf))) (q (q (w 0x7c2558461202e 0x82c66b880a8417 0x7c23084ab202e 0xf8c0f3420b82a6) (w 0x11b40a985510416 0x27bc00541e7803e 0x118404e81e713f6 0x79e00f820b07c6)) (q (w 0x21d441f82e321c1 0x18944a3420b81c6 0x82e1058837079a 0xe1643b80e31071) (w 0x82c40c80e31021 0xd6c34188e7070a 0x17d466b8361079e 0x159c6908c7b0ae2)))))) (q (q (q (q (q (w 0x38c7db420b8aa2 0xf3c8ac83859f66 0x82c0e7836119ae 0xe3456f8d010362) (w 0xac56f89b51706 0x1e540678451016a 0xe340a9809d1f1e 0x7c2558b83091e)) (q (w 0x2f2c7a3420b83ce 0xd6c1e7838502f6 0x114405a8ffb19ae 0x2e0c24784930f2a) (w 0x82c68d81e70956 0x1d6e0a98551003e 0x1d6c1f78add0015 0x12ac5c1838d013a))) (q (q (w 0x38c40a9801f03ce 0x7c2a8820b1a36 0xd84405420b82a6 0x12ac23188d502a6) (w 0x2d123adc20b003e 0x335c1e78ecd01c6 0x202c23188d508a2 0x54c0f380b50eb6)) (q (w 0x82c23188d50f2a 0x1492105c01f0956 0x54c473875b86b6 0xd6c8b4420b8416) (w 0x2c012909a8fef 0x82c0f381530956 0x10c20a9c09d003e 0x11dc84d81e7a086)))) (q (q (q (w 0x82e0a9801f0956 0x231421884451015 0x7c255809d0416 0x252c71d420b82a6) (w 0x3f4c8a78e13163e 0x383c3438799064a 0x1e441ad825b0f6e 0x11de2c5854f06c2)) (q (w 0x3f4c14089771c25 0x1edc3cc8159064a 0x1842a0835b033e 0x162c23b81f303fa) (w 0x124c2208c79088a 0xd8409f84630922 0xc1c33488cc80c3 0xd6c12d827903d2))) (q (q (w 0x1842b68d1b0b4a 0x10cc50083610282 0x4fc248844521fe 0x111477c40618862) (w 0x36403081418f2e 0x82c5e78431173e 0x33c04e80b5196a 0x1860a9801f0956)) (q (w 0x184255814121bd 0x10ca0a0c01f02a6 0x7a65af9117186a 0x233c3ca83610709) (w 0x7a42a080f90cd2 0x124c24891a70aa2 0x4fc2228c7908c6 0x79c21883cf0882))))) (q (q (q (q (w 0x504801806f19ae 0x54c030800501ca 0x2d4067801f0956 0x298200fc09d08a2) (w 0x18600f813f091e 0x33e04e8e4301d5 0x12ac2a2816b0861 0x33a0a0c061003e)) (q (w 0x18400f814113de 0x3472030c01f06ce 0xd9c00f40cf87c6 0x14e44b284a28283) (w 0x3a8c45b834682a7 0x35c20b5c451086a 0x1843d241e789ae 0x7c070906e83d3))) (q (q (w 0x10d454c420b8282 0x3ac43089ef094a 0x27422880b50f42 0x35e2183c14100c2) (w 0xc946bd84ef02b2 0x1cdc1b985390a6e 0x316440143478dea 0x1341a386df0582)) (q (w 0x123c23083ef00ae 0x10d44fd843f0926 0x2d42a8820b11a6 0xc1c25580e1013a) (w 0x2354005420b803e 0x384255820b08c6 0x82e00f809d060e 0x2c0c1b48c590f2d)))) (q (q (q (w 0x12ac46989fb0922 0x82c00f809d01c2 0x5ac4f7420b83d2 0x82c0b5c7a101d6) (w 0x504030809d016a 0x5043cc420b83d2 0x43fc468420b8416 0x2740758071005a)) (q (w 0x2a1a3c141003e 0x384255866922fe 0x82c16c87b7068e 0x1e740a0801f013a) (w 0x27405a816a8417 0x25140f4814100c2 0x5ae00f820b07ca 0x38600f80e1173d))) (q (q (w 0x82e61c83c7089d 0x82c2a883691e21 0x7c03088e100a6 0x5ac07083e507b2) (w 0xac13189bc80a7 0x34ec016801f00e2 0x14c04e814101d6 0x11d2070c16b11c2)) (q (w 0x1f020b5c38d07aa 0x12945a88f6d0cda 0x44b43cc87370e3e 0x11ec21a830716ca) (w 0xb407083e10862 0x1e8407581e700e2 0x114405a81e900a6 0xd740a0801f013a))))))) (q (q (q (q (q (q (w 0x2744bc4053803e 0x20bc08784d481c3 0x28aa075c86d0fb6 0x43e00f805307ca) (w 0x1f7c44684ef09b1 0x7a64038ec110e2 0x3c942a68b031015 0xda40b68bcb03d2)) (q (w 0xfbc249849106c6 0x184228847b08ea 0x79c0a087a1079e 0x7c02980d502d6) (w 0x34c070810f013a 0x3472029c01f00a6 0x38600f817302ee 0x27448c80531a39))) (q (q (w 0x12a43d0410f803e 0x114405a83910956 0x5b6551843282d7 0x7c0b880530865) (w 0x43c09989b7021e 0x227a087c01f013a 0x2cdc005866300da 0x2d41b4880b1d82)) (q (w 0x14c030801f08a2 0xe2c1d7847b0f42 0x12ac04e810f08ea 0x17d46ed4171805a) (w 0xa4c51281ab17ba 0x8145378c4f1efe 0x32fc2a58b950016 0xebc0b881738716)))) (q (q (q (w 0x35c423d84750716 0x50404e84ab005a 0x5b2087c10f00a6 0x7c029810f013a) (w 0x43e1ae8ea280a7 0x14c069816d80c2 0x14a0b8cb9f003e 0x3ca20b6c01f02da)) (q (w 0x5ec2198bcb06ba 0xda4292417780da 0x5dc1d7842502e6 0x11d46b8838b0926) (w 0x14030809d08f6 0x7c0b680d502e2 0x3820a0c14100a6 0x46546ca40e187c6))) (q (q (w 0x6344bf80eb1d82 0x5ac1ae83630e42 0x10c41e78bcb06d2 0x5042498c61085e) (w 0x35407084751ae2 0x11440b8806d02da 0x5ec030801f013a 0x14e651801f80a6)) (q (w 0x404a030c01f0959 0x3bc00f835b1652 0x3e9a04ec359000a 0x38604e80d59dd6) (w 0xa64289864d0571 0x11e402d40eb9286 0x118c018838e8283 0x367c0e7907303e2))))) (q (q (q (q (w 0xc6018844a82d7 0x73c1c78d8f1789 0x41c0f880af029e 0x180c2dd816b0062) (w 0x141ac8a951e76 0xe0c1a6835b1bc6 0xc60cb82ff04e6 0xa4c018857f1da9)) (q (w 0x1e5c1ac81ab06ae 0x39c46ec403186b6 0xd46ec414f800a 0x3ac0a0416b800a) (w 0x12408383c5095a 0x19ac0b583890716 0x9c40d780ad029e 0x65c1ac8f8106ae))) (q (q (w 0x461444c40498dae 0x1740a8805700aa 0x1b5c02480f7127e 0x3841ad87970062) (w 0x3bc0728197013a 0x228c018c359000a 0x1761ad8f048093 0x16ca04ecc411351)) (q (w 0x38632e86610c4a 0x3843bf86e72095 0x14946b687990f5e 0x27604e856d0ae2) (w 0x2742b78f151351 0x228c077802b005a 0x24fc1a48c8706ae 0x24543c1835b0f2e)))) (q (q (q (w 0x65c18182f900ba 0xb6401880b506b2 0x2765f28f18805b 0x1e5a070c2710ab1) (w 0xf6c5e040e58f66 0xd6c80940eb871a 0x41e2dd8e8881ef 0xb45ca8bb501d5)) (q (w 0x10048ed82010016 0xd7411b80950162 0x17c07087810706 0xe3408382710692) (w 0x16ec07b8c7706ae 0x18040ad8382805b 0x17e1a281ad0f02 0x2f742d687350411))) (q (q (w 0x103420485fb02ae 0x16ec63b83590802 0x2561378345035a 0x396c2d6840723d9) (w 0xd7417d85bb0412 0x2c61a281ad0b76 0x31ac5c180e50f41 0x470c04a80b081c3)) (q (w 0xb402f81ad04de 0x2c62dd835701ee 0x16aa070c38d01c1 0x544070855f1426) (w 0x6b41ac82f90562 0x2b408040e5868a 0x82407080090062 0xd748e985ad0abe)))))) (q (q (q (q (q (w 0x1444208840301ca 0x2542fe80b10a42 0x6b402f826f2386 0x3dc1ab8359005a) (w 0x29748c5402d8b76 0xb433e8e210af6 0x2a4a016c38d01ee 0x2294550405f8812)) (q (w 0x5fc06482ca812b 0x3cc7a080f48163 0x7c69640e187f2 0xc3c58a40e59652) (w 0xb84120837681ef 0x50612e91b0820f 0x53e17183771252 0xc945bf8e810dd9))) (q (q (w 0x17fc8d490890ae2 0x12544fe41518b72 0x2e343828dff071e 0x10944d341578a96) (w 0x15fc6cc83ab1ade 0x2b540d78d15197e 0x16e42a58a3f1582 0x2f420adc5bd0b76)) (q (w 0x11b41f088cb18de 0x12c405a8bb882d7 0x4e404c84b082db 0x11b40b58a371556) (w 0x16bc084918c82e3 0x5fe2b8921682ef 0x3fc20c6c1c31ad9 0x329450a41cf8a96)))) (q (q (q (w 0x369a0f4c46d07c2 0x5b20f8c38b0a0e 0x6ba0b6c4e7086a 0x82e5eb82f5181a) (w 0x3a7211bcd4b0a79 0x2b0c7578a0713aa 0x23cc28542638a96 0x3f0a144c1ad0512)) (q (w 0x2a9427042998656 0x18ec46642b187b6 0x16f41f589b9027e 0x6bc687897d1aa6) (w 0x188468682ad063e 0x1445d81e30c32 0x7242a58d33000e 0x360c65942ad9ada))) (q (q (w 0xe2c5378d970c2a 0x1fc2165c8bb0a96 0x15046da86010446 0xe3c6598d53088e) (w 0x11d4072805b1dee 0x22ec0f182ad0596 0x71c00280070a96 0xe3a156cd6d0392)) (q (w 0x160457c863b1832 0x78c2a582ad130e 0xab66b681c91176 0xe3c02d83c70a79) (w 0x9546858d5301ca 0x345445d8d6d06c2 0x318a17dc2ad0a96 0x360c466830788d6))))) (q (q (q (q (w 0x2c1f58431027e 0xb2c23a430f83c6 0x354c18780091a1a 0xd8412a8259197e) (w 0x152c68a88bb1ada 0x1882165c2fb055a 0xbee6b6854b059e 0x35b42a582cf14dd)) (q (w 0x36f423a43478596 0xb2c6b682fb068e 0x22cc42f42fb8012 0x388c44886b90e56) (w 0x139c28e879521da 0x1a241b382cd02f6 0x18c51f84511272 0x168c0d682250c42))) (q (q (w 0x188c14783eb061e 0x2cec0058ac70412 0x7bc680838906be 0x22ec0f1854b0b1e) (w 0xb2c0e28359055a 0x447a0f7c2fb1ada 0xb3c310838f18f2 0x78c2a5858115f2)) (q (w 0x98c1448a3e83c7 0x7bc6c182d5059e 0x22ec6b6854b03c6 0x2a0f1c2fb0596) (w 0x262a0f7ca6f051e 0x354c1f5813f06ce 0xbec0f781e3197e 0x35b415682cb038a)))) (q (q (q (w 0x17045c941c58a96 0x7041648bad0cd6 0x354c1c78bb112fa 0x19ec29e41c18a96) (w 0x2e4c579920283c7 0x11d40e08d0d03c6 0xfac59d80091cbe 0xe6c1e083c3073a)) (q (w 0x354c65f897d071e 0x19a20e0c1c50a96 0x7be0e0863b15ea 0xbc00583e515f9) (w 0x173c0d48de50b1e 0x28d457d42258a96 0x25f42358463044a 0xe2c0e28d53197e))) (q (q (w 0x7bc2a581c11452 0x28c454588148513 0x5ec3ca8dcb0bc6 0xd5c1b1853d016a) (w 0x34343cb84b10a82 0x2b0c2bf8ce10756 0x359451a8bad1582 0xe2c0e28d5312fa)) (q (w 0x704537827b1452 0xa24321854b0c32 0x480c68642ad83de 0x12c46f2858f05a6) (w 0xab42e782250352 0x7146a98cbf12fa 0x152c0e08a6f0716 0x365a0f7c28903de))))))))) (q (q (q (q (q (q (q (q (w 0x7bc00483eb084a 0x7040e28d53197e 0x2a441a941ef8a96 0x15041bd8319084a) (w 0x18fc3438cd90a7a 0x28a40f78a070b82 0x25f465f81c114de 0x11320e0c1c50a96)) (q (w 0x2cea0f7c53d0782 0x7bc514867b00b6 0xc441ba882683df 0x1adc35a86eb0dea) (w 0x8942eb8714844b 0xd9c0cc879716f6 0x2c0b98353040a 0x1a1c235832506f6))) (q (q (w 0x18fc6cb8cd91f2a 0xe3c49e87a102f6 0xe941cd83a11272 0x152c13d831f03de) (w 0x70411485a303e6 0x5ce0e285bf0b72 0x186c5378a5903c5 0x7142a585bf02e6)) (q (w 0x7be09f820c82e7 0x30f2112cbb30a79 0x7be0f782250736 0x152c0b98b1d172a) (w 0x11c40054173838a 0x7142a581ee844b 0x109429e41ef972a 0x7bc1c68a291636)))) (q (q (q (w 0x7be0e2854b172a 0x342a144c54b1b2d 0x28d414491d1063e 0xe345378a2915a2) (w 0x168c0b9854b0716 0xe3a144c1c103de 0xab614481ef15da 0x2f7472f835f15a5)) (q (w 0x2cec0ef8249175a 0xf0c1ce8ad11afa 0x7142a583891762 0x7bc11485a302e6) (w 0x1e620b9c2890382 0x7163ca81c1a1f2 0x362a0b9c1730559 0x28f442541df8b02))) (q (q (w 0x27643748847108a 0x45c0b141ef8626 0x16c5b2406580ca 0x9265a581608453) (w 0x14fa144c8b102c5 0x41ec72842ad8a12 0x4e2164cb4f07c2 0x291a165c4e319be)) (q (w 0x2a1c0b042cd87c2 0xb4e72b8796859f 0xb5676a91111135 0x2bba17dc119059d) (w 0x4162187c4eb09d2 0x152c51f40df81be 0x223c6118888868f 0xd2611c8ec10bc2))))) (q (q (q (q (w 0x8920bfc17f0c35 0x2e541ef84b1176a 0x152c5cc8fc70b7e 0x11c45958b92844b) (w 0x20d21bdc54b0012 0x211c4108893227e 0x40dc7e34385912a 0x1e5c2dd8eea87b3)) (q (w 0x8145ca840b189e 0x2ed41bd800b00b2 0x1662a583d91aa6 0xf641ef863d22ad) (w 0x16611280590a96 0x9540e581a915a9 0x46643108d6f051a 0x2c23882912076))) (q (q (w 0xf646a98bb500b2 0x2d469640598a96 0x38d416182258f42 0x9041bb86f50dbe) (w 0x34b43d043d9848e 0x100641080b50192 0x10360b286e31339 0x44e441083d90802)) (q (w 0x3122200d17906da 0x3241ec899d0dc6 0x1046605844a87b3 0x2dda223c451095d) (w 0x19047ca444b96aa 0x188c30d444f8c86 0x3dbc431447784f6 0x11ee6c88a5c88f3)))) (q (q (q (w 0x13f480e44a3952e 0x255420d90fa895f 0x11fc4b544d78d72 0x39bc8e444d98a72) (w 0x112e225913a89d3 0x142e160895d02c1 0x35b2290cd2f1735 0x14fe5da802b074e)) (q (w 0xfdc01f82210ea5 0x52433c808b0022 0x1e1c0b08b7509a6 0x1bdc35a812b0d62) (w 0x14a2045c4f50dea 0x2c3430e41498132 0x435435b827b0f0e 0x88619a80c91542))) (q (q (w 0x15e219ac8c72215 0xfe436845598ea2 0x219c8f387c88b17 0x28622c7c87d030e) (w 0x461c53a45a38732 0x60c87045a59b6e 0x23da2d5c2e10172 0x208426c84d7083a)) (q (w 0x3d7c0c2884706b2 0x1fec42b87c90b1e 0xa6226bc87d10ce 0x129a26ccf59125a) (w 0x106e20d841d1dd2 0x20222c7c3691a29 0x16230ac80b02e6 0xf5c47040dd81ba)))))) (q (q (q (q (q (w 0x2ff230cc42f1a5a 0x312231ec4ed123a 0x3b42321c929114a 0x351a336c89b02e6) (w 0xa0428541998332 0x1ada33dc83520b6 0x32412446b18b26 0x18ec09f844c8da3)) (q (w 0x3a842a28a6b1c1a 0x1b42371c19d0606 0x1b4642388212272 0x14d4639829f061d) (w 0xecc45987370cbe 0x22f455d86b90d6a 0x1c560648aeb157e 0x20844239139030e))) (q (q (w 0xee418747219126 0x198429a8c73053e 0x1ad445987370cbe 0x58445e850b0d72) (w 0x1d4606884b0861f 0x1d4e4058f110b4d 0x3e0a3c0c6b502c5 0x2401847838286)) (q (w 0x1ece2228f7c8063 0x3efa3f8c0091f09 0x105c7b04803888a 0x218616c837690bf) (w 0x6ac0f6829705ad 0x3e348b541ed919a 0xa5e23383e3009e 0x27ec6268cbf0a49)))) (q (q (q (w 0x347403784e508ce 0x3bec814486387c6 0x1e4c3cd810b0656 0x1e5c88b900b0f2a) (w 0x218e431901490cf 0x1bc4058ad11011 0x138c4318513019e 0x202a448c38907c6)) (q (w 0x1440378867197e 0x33c1af835900c6 0xd9c1f188631122 0xd94207875280a3) (w 0x119c4318051071e 0x1461f184e309ca 0x2282431c39b21bd 0x219e028804f07c6))) (q (q (w 0x2415284091555 0x4b41af829706ce 0xb44258489180a2 0x28a48de854d1be6) (w 0x219c0278891071e 0xa5c004812d054a 0xa5e1b3835f00a2 0x32fc168c3650a49)) (q (w 0xf8c0288055052e 0x239c7d1911680a3 0x1e6c5ed8792852f 0x10d42d887a50f62) (w 0x2aac39a9117239a 0x34e469e812d009e 0x3a941b3854f01ca 0xd641f1800905a2))))) (q (q (q (q (w 0x1cd67d28ef900a2 0x219e3d08a490f4d 0x3f9a448c8f50859 0x443c1c780e52066) (w 0x14469c81371282 0x34d4448489f8e6a 0x138c887801f12c2 0xf8c0048d3d09ca)) (q (w 0x2582448c73500a2 0x3be2451cd691946 0x13742308aab13f6 0x1cd402883e31146) (w 0x1492451c8910f2e 0xabc16b85651fe2 0xd643438df10552 0x10cc5e08491025a))) (q (q (w 0x1cd426e801f2046 0xf8c028889f1146 0x2582028c891009e 0x224402780511142) (w 0x1461b2873507c6 0xa7450f8cff0d11 0x228450a896108c2 0x1541ad812d06c2)) (q (w 0x141f18a4900a2 0x5b41ee42a980de 0x27ec8e684610346 0x153c75287132042) (w 0xd6c88b8109085e 0x1bc1f18a4900aa 0x96a16bc12d0266 0x6b40e685cf0bf2)))) (q (q (q (w 0x16b48de82930356 0x2934204854d0a5a 0xaa416b8fc10696 0x240028055025a) (w 0x29241b0842f1142 0x3474028806f07c6 0x25620e6c06f07c6 0x450440b82a99b8a)) (q (w 0x3244f6824885af 0x39ac36891f10ba2 0x2d1485c91f086c3 0xd842b2c66905b2) (w 0x289c2e586d50f2a 0x4fc21e84dd08ce 0x228400491cd149a 0x73402887a1085e))) (q (q (w 0x4dc08483e300de 0x4b4099835b222e 0x1e84513856486c3 0x47c414081ee887b) (w 0xb6412d825d168a 0x12545f686690ac6 0x2421e83dd09ce 0x4b436a80550212)) (q (w 0x119c4c141ef826e 0x10f40f78990887b 0x2fac57541ef8266 0x1e543cc85638192) (w 0xe3c20484dd08a2 0x335c1c888a103de 0x1a3402887a1085e 0xf8c002806f039a))))))) (q (q (q (q (q (q (w 0x4b409991170212 0x3b5c26e41ef86b6 0x27ec21e840997de 0x1a342178cd703de) (w 0xf8c002806f039a 0x10f620b89a083df 0x2d9c2058c3b1849 0x22840f78961087a)) (q (w 0x7341f1806f085e 0xaa20f7c35b0266 0xd416b42a9882a 0x1e541a981a9138e) (w 0x228414e8a1f0d12 0x471201ac7a101de 0x1fd201ac035071a 0x37140a982d792b2))) (q (q (w 0x37c41578101082a 0x68424884930d0e 0x2584228803513f6 0x335c1c888a1142a) (w 0xf8c037842f086a 0x2407781370212 0x4cc1ad9117000a 0x1e840f78361025a)) (q (w 0x272a01ac051039a 0x1f3c4f287f509fa 0x54e89b87ed0ffe 0x124c81e8ab10201) (w 0x119c0a982a9055f 0x206a0a9c1a10f42 0x10546e28a9b2102 0x54c1ee84e70466)))) (q (q (q (w 0xe4445089fb0342 0x1bc217843519ae 0x24077810907c6 0xd840999117000a) (w 0x1440e687a103de 0x4dc09680350daa 0x2a6c16b415386b6 0x211412487f88553)) (q (w 0x258c7ed85d113da 0x1ff2154c7a10552 0x207a16bd137224a 0xb5c36880c90ba2) (w 0x206a154c7a10552 0x20443e888250302 0x17443314181903e 0x1b5436881810192))) (q (q (w 0x139c26e84511322 0xd436a81530552 0x335c1c8836103de 0xf8c037842f086a) (w 0x42402881cd0f42 0x4cc1ad9117026e 0x9e46f84035825a 0x17e475385cf12c2)) (q (w 0x102c14e825b1886 0x3a942d68cbf1502 0x335c450835b006a 0xf8c037868d085e) (w 0x1409b812d00aa 0x17443ef4035839a 0x1bc01a8d1c82a7 0x44fc446403587c6))))) (q (q (q (q (w 0x223c40f88451066 0xdcc16088128303 0x12a439386fd0dce 0x20241388602839b) (w 0x239c7168105127e 0x144077817b006a 0x241e284291a9a 0x33c0368005075e)) (q (w 0x5ec0598fd083df 0x2cc15681ee8167 0x10a41d7838b078a 0x1400480ef02f6) (w 0x2ce067806d00a2 0x3ebc28690171011 0x33c023806d1c5a 0xd405983e302f6))) (q (q (w 0x2ce1e490de808f 0x7be023817b1ba9 0x3f448d389372369 0x11c0f7911704f3) (w 0x218a023c0cf00da 0x138c01a8a4d126e 0x7be067806d07c6 0x41417f8c5f1509)) (q (w 0x3fb41cd842d0166 0x7bc4738e2d1f5e 0x2400280ef008e 0x1b401a805107c6) (w 0x38ba002c17b019e 0xd5c072854f1fe2 0x1b401a879711ce 0xf8c0028a47019e)))) (q (q (q (w 0x445c8da8fd0808f 0x150a059c509126e 0x11c05984df2086 0x1b41f1817b000a) (w 0x29d44054005819e 0x24dc01a83e314ca 0x7143d040478d92 0x14023839108a2)) (q (w 0x144067806300da 0x24dc52883e309ca 0x11e1f186c9149a 0x3942a78ea51c3d) (w 0xd43cb83e3148e 0x41622890f881df 0x7020e2c0351ff5 0xd40e280270722))) (q (q (w 0x1e8400280cf00c6 0x3bc0048d3d00a2 0xf8c27284e308a2 0x9e067806d0f2a) (w 0x169462484351245 0x1e543d087990383 0x114427184e7004e 0x1b400280ef09ca)) (q (w 0xf8c02880cf00c6 0x1e92002c0470f4a 0x2c8c7d7879502da 0x153c14e8fc108da) (w 0x3a942d68dbf1be6 0x4b402a810907c6 0x9e0028133009e 0x11e3d485d90f4d)))))) (q (q (q (q (q (w 0x4b47d74027804e 0x445c13c80050266 0x33e0028133025a 0x3be00281330f29) (w 0xd414e89fb0ea5 0x1402783e3085e 0x223c11087de838b 0x20ca0f7c5dd103e)) (q (w 0xf7427381ef0bba 0x1e5c0e28467142a 0x228409b812d006a 0x1440278a490f42) (w 0xf8c65f80ef019e 0x716013800500aa 0x435201ac0350a49 0x1f6c41788810502))) (q (q (w 0x232c59184e71772 0x3242b18451142a 0x228409b812d0212 0x10bc21a84330722) (w 0x1e840e280ef019e 0x1542d6829d1492 0x1402783e3006a 0x160288799004e)) (q (w 0x9e3cb8ff11c3d 0xd60028fe90015 0x382027c46d09c1 0xa0c4ee405185ce) (w 0xd2a067c2c113c2 0x27fc0bc40ef8522 0x16ec8bd9192825b 0x18241604137887e)))) (q (q (q (w 0x22520e2c2e30cbe 0x33ec57341ef8baa 0x6560ca91a08443 0x9e62bd88fb0945) (w 0xa0e3e691e10f81 0x3572154c5e310b9 0x3eaa16bc9ad0bbe 0x341a1b0d00d1592)) (q (w 0xf16781900d05ae 0xc4a1b0c3611e05 0xdd2020c3110082 0x167418b43dd9d0e) (w 0x38e35b80e30dd6 0x1cf42528bc90a69 0xf8e37a86fb0e3e 0x3d4041800d023d))) (q (q (w 0x13ac24540838076 0x14d429c83bb001a 0x1aac39e80f501e6 0xb04285803b0dca) (w 0xee05c81851956 0x14e4006811701c1 0x3d40b088f70a6a 0x614355869d0e7a)) (q (w 0x1824557400d8172 0xe1c143811709d6 0x1a9435386d90d16 0x3c042848d014e) (w 0x61407a80f3077e 0x33c0464085853e 0x45c00984eb0772 0x58447b85350a72))))) (q (q (q (q (w 0x1aa435686b50e82 0x1984161829f010a 0x343be86e50de2 0x132c0c280b90076) (w 0x61408787948077 0x1932042c52f01e2 0x113c15c80991e3e 0xc400f8b270016)) (q (w 0xd1405682f90202 0x23a2046ce2d02f6 0x1e3c7f885670e1e 0x19d43b187850a8e) (w 0x3b043d482810c4a 0x178c3cf85e10f4e 0x29e3d8879b0f2e 0xc9405380e502b5))) (q (q (w 0x19ac2d883830f5e 0x15fc0a38c7705fe 0x1e640bd81ab04e6 0xd74716835706b2) (w 0x17843d38ec10f52 0xd6c3cb85e30f3e 0x262c4f78100814f 0x17ec2fb8deb0abe)) (q (w 0x2fec56d808c819f 0x375c48285fd0b3e 0x6bc05680cf17ba 0xd640bd838304e2) (w 0x1972046c6d71c5a 0xa04519860d13ce 0x28a2067c5470a96 0x3afc3d091ed1dce)))) (q (q (q (w 0x463c10082270f46 0x15c40678d651fe2 0x16f430085ff13f6 0xdf449f87af2352) (w 0x1b5c04682d90606 0x1e9c3cf879b014e 0x17843d590110f52 0x3b0471685e30bae)) (q (w 0xd6c1ae83570f2e 0xd643cc852f02f6 0x2341ae8f54811b 0x1eac2eb9074811b) (w 0x14bc04688e7014f 0x3861b488e6819f 0x3fc2c781eb1ad5 0x3c61b3854b0202))) (q (q (w 0xd9c2c7842b158d 0x2724301410f86c6 0x10a4215855f17ae 0x15b473880fe823f) (w 0x3fe0e58101023e 0xe3c08fc39b1485 0x29472c80db13f6 0x6ac0d482950412)) (q (w 0x5e4078810f01fe 0x2c06681210152 0x322a052c36306ce 0x151c2a58f3708b2) (w 0x17d45be89508153 0x34342d3828108b2 0x7c3d083910152 0x5e45248433016a)))))))) (q (q (q (q (q (w 0x48c63083e50f46 0x5ec004800500da 0x1e9c76087a91e52 0x1e6c1b387990bc2) (w 0x1e5c2f1879f06c6 0x23447380cf01c2 0x271c6f540cd8a5e 0x842bd85f501fa)) (q (w 0x42f2010c56f0ace 0x151c2a58f3716f2 0x1e8c3d081090042 0x237c0bc80af079e) (w 0x34c4fd84331402 0x2940388d49074a 0xd8c3cc879b019a 0x1ea43cf87a706ce))) (q (q (w 0x1e5c76085e30bc2 0x2148ec817b01c2 0x14bc0468f2911ce 0x1b40964021819e) (w 0x2162a58d0c80db 0x324054842123a9 0x1faa052c54b0a8e 0x1c8a066c827030e)) (q (w 0x399c18b40cf89da 0x3861028ef281b7 0x3c627386892125 0xcb408c84191075) (w 0x3fe850884e81fb 0x2172090c0b90a15 0x3ee2091c8950baa 0x4b68a18fab0bbe)))) (q (q (q (w 0x56e78482b31605 0x3fc27681ef2285 0x7ae3b087d6830b 0x7be14082e70241) (w 0x80651188fd1251 0x1cf40328ac509d1 0x131c4ee42278d3a 0x14dc1f9803f08ae)) (q (w 0x58c5878e770a6a 0x13bc34e872f0e7a 0x1074737816484e3 0x1cf47de853712d2) (w 0x2d6432e42738d3a 0x9cc37d877d06ee 0x13b45bb8838850f 0x2dfc325429589ce))) (q (q (w 0x97c7d2429f869e 0x20fc08c88268573 0x11bc0948a3685f3 0xacc153861c85ff) (w 0xd162558d6c854f 0x15121bec54b17b9 0x480466785091786 0x38b47e88d4502f6)) (q (w 0xd74716854106ba 0xc4005438382f6 0x2a3c02484b28063 0x48041e083c92156) (w 0x15146a28de3199e 0x2e82024c5410a12 0x1ebc3d187b122be 0x361c22687b30f26))))) (q (q (q (q (w 0x150410c854514d6 0xd643cc83830092 0x2cc6aa404982f6 0x1260bd85410092) (w 0x5ec024891500b9 0xa4c0d58dc88093 0x46f41ac8357058e 0x4fc06880d9092e)) (q (w 0x15142a091c12072 0x1260bd83830092 0xa9202ec2170d81 0x14a41ce80d112c2) (w 0x1e92059c46d1286 0x34401840498092 0x12604680488063 0x27c204fc471013d))) (q (q (w 0x122163c4d116f2 0xda4782404986ba 0xe0e02488e686bb 0x20ba1ddcff510f1) (w 0x4a426f40cd819a 0x3943d343bf88de 0xd741b487970bc2 0xabe157838e86d3)) (q (w 0x150402d8bc3199d 0x378c7e443c99a8e 0xda43cf8c89222e 0x1241b488e70092) (w 0xe0e1b483828857 0x1136231863b0c39 0x115e6448199222d 0xe0c21583690092)))) (q (q (w 0x14e0298a448093 0x1512068c0d118e1 0x17543de43698792 0x10c41c890dc8707) (w 0x14e21e4c4350a62 0x39244f584a70766 0x4c162442b89f6 0x32435a86df1892)) (w 0x8e3 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,139103657795805),(1,220453289410566),(2,14698537099),(6,1062181873515685699593299025945),(11,767611684168065468537604784168),(12,846849518089030855946956030024),(14,1121523315909451977),(15,14161666199),(16,794657),(19,8486520207832595775662),(22,8892389102153331114141),(24,64986883959153833083592838),(25,11806208973589243486237),(26,1058466873409659014),(27,44130736521689874009571334),(28,4612122900030191558685),(29,2454411749914675955848129651376153),(32,1414163272303001611),(33,19109802627395240610011181250073182240),(34,1393949039022681677936019624959045249339228186),(35,1917158),(36,1761313),(39,990912328974418034),(40,3122269039913937477638995475949369358056243206),(41,14430101705),(44,1058472920454709362),(45,995415378846400626),(46,33853944816841031007166504),(47,9298244509318241820877),(48,118211393142935),(50,10551947481160811274251),(53,23576230405468593735196678),(54,71032730763013875198771339),(58,11879440430),(61,1032479775902164654429017956383),(62,240186967199498103152007438358),(64,309514329630138465305336471574),(65,26127463994133958726140578275525758645027588980751),(66,71032915243979706371031154),(67,1121528812058190005),(69,436943330585811472800078855681969345478671),(70,12952805409),(71,28110587807869520008265734),(72,8634067138824708964486),(74,11843075425293813653526),(78,1085496717980836020),(79,1098996516981465202),(82,4766938253766190357722830500978719),(83,1966239),(84,4766938253766190357717882698653718),(85,66497856869814173953056908),(88,26296534919090934823247901),(89,5132021624218644024554702972854386),(91,129206643695786),(102,8265006138415519318049),(103,309519770017737215563647942678),(104,118207768846450),(106,16107815105),(107,12987052816778924777545),(109,17833500702891379806879758),(110,8671010164365583343730),(111,8523382168583600005267),(112,1062978719373975691),(113,47688224791941319975341748846529298454),(114,15503909071),(115,131956832157786),(116,9335020892325443477618),(117,8670960626972396986483),(118,626470506330017346576241139827),(119,8338914727844826472562),(120,71334888480496226650529822),(123,767549120744280908782603853851),(125,435608955238943130092068502454892681674762),(126,34231515423619814515075923824446013471),(127,131956026753114),(129,8597011484802794291334),(130,63774047033422727061168142),(131,96716463893623736394522639),(135,4766938253468238939301427507445894),(141,1824007880823758854),(142,1040430481513177223),(143,8892371089405028933814),(144,16926990841650492131721241),(145,138554572914812),(147,707150362641645626),(149,3383643),(150,9298194960924501876829),(152,74959267578856266007511130),(155,1085496716705767610),(157,139104932995150),(158,8855301932278463569979),(159,123709286916303),(160,1139543212646965297),(163,9335137998015349260457),(164,986406526297202802),(167,792358098593123057195991621664),(168,5132046387853694033956232042569760),(169,128653330358300),(171,8892389116448727556210),(173,136905372786869),(181,72846451587902581052252274),(182,547234484875516184432147161114),(184,4888642612495138361615667000754290),(185,1058472921126355058),(187,94909347827387610566189106),(190,981886983817388059),(191,113647624244424871515144248),(192,6490995069910369124448569723273248),(194,9298239996920775581789),(196,9298086840439994327101),(197,1008911880117485601),(198,8671010155020405497970),(199,139103053217825),(202,1085491219952558233),(204,123708950945945),(209,128658297323616),(211,222104838832168),(224,2620635682577669083426277507141292302430101518),(226,7626953570371634206016490975977494),(230,31905163512812197951481212663652155414),(231,71032915284523648158122098),(237,8043645194137707954209),(239,75264155572101810371231896),(241,1139545411805782224),(243,995413179554685074),(244,9335110967620418527346),(245,131955221037084),(246,41210936224580500004994884107664244851),(247,299616248301339463385859964953),(248,1139543211977171145),(251,76473708761182573486997692),(256,299616248522722925113529073690),(257,195611453197918226425913270294),(261,75264524660114469328183410),(262,8707921672962785812686),(266,19109802617489906538005272892369387551),(268,1139532212229529633),(269,710606902395427608525661249562),(270,1012749804700512923612082479144),(271,1414190210337841178),(272,72846267097939997529555142),(274,127007485247511),(275,71282305685716634040921000708099268631),(276,9335174017465445892210),(277,139104395567159),(279,1121528813870252205),(280,1139543211574140983),(281,66801010747491558844711046),(282,71636972226331059042861204),(283,9335106470618532020431),(285,6369444173129812637842476311650351),(292,19647258430245742634549270),(293,15089792466903625818127),(296,100067437764751),(303,1819489987075645487),(305,76473450479741743289262194),(308,4132304886632685076520),(312,4783674560860028456538367714326193956242735110),(313,583940660391986309421570524986969575120906),(315,26599578134303431016497166),(316,623997044324473767416338702451),(321,6369300603218489616740098515394584),(323,407816918597724227549122309963413363347768543753393391266080886087690),(324,19647110820264355939172366),(325,102816485367922),(326,99517816004722),(327,100617327632498),(328,1017931725836279922),(330,596758130190459652250454941754),(331,1085473073916026911),(332,11584848044704326213661),(334,1067469673812541582),(335,1139543210299138205),(336,4612122915974116933661),(338,66499000698567076326113426),(339,115461137539186),(340,138552290541615),(341,544749839051600474697813344396),(342,1013430326641557661),(343,63778364157061659136016518),(344,4766911016672049768654339180806282),(346,1884366),(347,136904768463029),(348,1819554859134124081),(355,309521584070553929409513275418),(356,76171182131347190535807111),(357,66499000662538279307149450),(358,8670956121173276180594),(359,18136064199188913963876374),(360,1917111),(361,9187537021624724111406),(362,1121522765012779177),(363,8486430117694817927195),(366,1842038771873669164),(370,8670956116774760177821),(376,9187564043223428407410),(377,96723215973969593341706272),(378,136905372393641),(379,4178651795082777512440015679045646),(380,8043645209524696244251),(381,27505276271257128777539606),(383,8670956121173276205203),(384,136905372475561),(387,1121520566324584562),(388,1139547610627752038),(389,1670888794243072032),(390,6491138615640113003696900110884896),(391,164715609056293214607258474154170909933590),(398,9335070435223637811314),(401,83566574952471),(410,10588976087196683132960),(412,126456051884086),(415,76473598076213430681436333),(416,7121289984850552684678),(418,71032915266511447329529970),(419,76171477279255116050219122),(420,76171514199737919440044079),(421,8338914727845095194738),(426,623997044324473749823011897524),(430,1687711),(432,5111736734805056319367778379628576),(436,1013429777355505821),(445,623996741871657929922768322674),(446,71032952232041246404968562),(448,127008022667399),(449,113259899133976),(450,6490995069910590485377454237941792),(451,220457719136328),(457,3579060206902842753046),(468,9335174025712856998109),(470,8486515705333017067720),(477,8486511185786645037089),(479,8117553798961654112403),(482,38219483530619879556163613757370875936),(484,281777395940179522902717084389051325669398),(485,849264650346164774728439889952),(486,9150449853955188408377),(488,128655746777152),(489,131956630732914),(492,4685749151916334920945208932958239),(494,284745856294081232413839851546),(497,794823699591872109683300106262),(500,126457662865432),(502,579422437386274564424498511987),(506,1032495794575179479080858001434),(510,4543799557759496850596632258363447),(512,5030631855493097532009655514169375),(516,76171514199764863850987635),(518,160949132097927575430135726094),(520,76171514123191574685384819),(521,9298244509318241714317),(522,963870386419859479),(524,29319845736435318991872026),(525,217903744039531901117022855190),(531,9335137998013873062076),(533,8276094731445308140653526317793302),(541,9335137998015349612658),(542,9335174030109292626078),(547,64986551962794303360761939),(549,9335137998015014060238),(550,1121514519010885746),(551,9150643533480057020530),(555,1013423728498032673),(558,916177787583101432530488442964),(559,846853145309220564801958363154),(561,118211795902578),(562,7933050323380091306118),(563,120410819158130),(565,117112149532786),(566,120410953375858),(568,124824800856404757194203143),(569,120410684416114),(571,124252666609715),(572,8486511197880870289497),(573,76171514159228618242900083),(575,106690950599804599530684447),(577,57491484122092335728539755907505143818),(580,1116992773347090489),(590,1139547610761625714),(599,309521584070576445756839034909),(603,1040449725516537879),(619,72543814282106352920887408),(620,29318849468124207614500886),(621,12987642858157554401312),(639,63140865400600210088290008187105935388),(640,37480131907821365445066780),(642,76171219020334487509377243),(645,16926990841650492131721238),(650,9335174030111171895410),(651,131956428505167),(653,777474102996887604790609461278),(656,1040449724912812182),(657,1499249),(658,1917102),(659,7933045807684426907800),(660,120410952876146),(665,15436726465),(669,76473450479735696445317318),(671,1058472920454586482),(677,129208120270962),(679,15436898419),(680,15705333875),(684,15053047625036465766440),(688,16107815071),(689,26297162157928485549760538),(692,41377170873507231264878560947940589600),(693,574474002033364376239985836209),(698,36573880323514957748928556),(699,299615343304291390973695868972),(707,136905372598441),(708,76473450479738444485828722),(709,2069036061810208372705369107259398),(713,126035128862779262621941786),(715,940939013525403961419945697309),(717,13651113095330942828587),(721,7933045821429798609043),(724,131953878229050),(725,37783174906860529969782809),(729,9298276029016866521177),(731,75264524642109967967109296),(737,1058458625931321514),(739,7896134288641394221145),(740,284754017687187866718277197846),(742,9298244509318241714380),(754,14905473672996545216558),(758,37783101264017565484982304),(770,1085495068377850032),(771,8523409193480435769459),(777,134705409843314),(778,1080987620258201714),(779,1121528813870096557),(780,72543482213691981294649486),(781,134155586650226),(782,134154512908402),(783,2150160748464657939917601346150427),(784,124258908258418),(788,8195009592078595304595239553302568),(793,36272091640008665385730100),(794,931043344219167655751412285492),(795,61479310120983581885907971940762877992),(796,139104933027954),(797,136905641074802),(798,309514329630138468605683499040),(799,139104664330354),(800,139104664068210),(801,299607786041985620508739362830),(805,9335137989766931775669),(807,9150688572223633391731),(808,9150688560678224183411),(809,1135041810433212531),(810,9298276030116244635762),(819,12618117929805699014681),(822,1080987620258463858),(829,39881261899389527615064919489227513878),(830,139104932995265),(831,2398324453952576544793),(832,2398346975798534291481),(839,218254266155014),(840,213308745809960),(841,34456525915544702910005266),(842,222652312666118),(843,42041297796418856933272514776873041942),(844,224853617901608),(845,3449143),(846,3514655),(847,3547451),(848,1121514519010951282),(849,1139547608614240440),(853,3514649),(854,3547417),(855,517249968773450285720801619279105248075823),(856,86745039725303814443991066),(857,75264524664630714949877933),(858,3383583),(861,128105185640615),(862,3547423),(863,216057524879400),(864,33853944816841031007174696),(865,220455571390504),(866,216059672625224),(867,14610325767817192390702),(869,3186983),(872,41210936123061253803760776063729524762),(874,1135012671697158205),(878,33853944816845431000072236),(879,3383607),(881,9187559536325937012850),(883,3547447),(884,3383611),(885,3416379),(886,36574286156377732552253472),(889,130307833077937),(894,3547457),(895,3187043),(896,32040297801484006893125703),(897,14462751815227515977774),(898,1085496717980950733),(899,3219811),(900,222656742391880),(901,224306009833544),(903,111834936590378910347878450),(906,164715609056293214608402176802984980373530),(907,3383631),(908,3187027),(911,3383639),(912,2765619107595204950145381918234197714673066010),(913,284755528881373903497283764246),(914,3514711),(916,73752592532275843088703636),(917,27808651527870649867649038),(919,3514715),(921,767579045237236939775961128998),(926,3514721),(927,3252579),(929,3579060201952221806617),(930,616562451916671906465533198450),(931,72844901912760708811284618),(936,118211594100883),(938,1139539912234213546),(939,33853944816845430664527916),(940,37783396492984790827851801),(941,1917121),(942,623996742093032377856596467912),(943,11585118278274758623261),(946,3416435),(947,3449203),(951,7626493056676983223126425174900808),(953,11806208973589243494429),(956,36574286124867380446691360),(957,284755830743754298146871984154),(960,1860004240370647054),(961,981886975428763675),(963,3416445),(964,5111781294601472406989464989786182),(967,3383667),(982,1121525515335147634),(987,1116998272919207993),(991,963853886832238615),(1011,106108710928407),(1016,4462669911486872341406305186078859),(1019,1966273),(1024,131953946181686),(1025,8892366595151787335794),(1026,113262583988288),(1027,128657894260832),(1028,16108011694),(1029,16108044462),(1030,1950089428668399638),(1031,126458870366255),(1045,38884340917427581238689006064270499872),(1054,846816881224440323224990384150),(1062,4340945741489597362302450498011150),(1068,9298276019114752237646),(1071,8634085152670979055647),(1072,1441253589946597408),(1074,8634058124475004362845),(1075,932356183070392406),(1076,8265105228602035347534),(1077,9298167937122211668057),(1089,284755831075917288663650066470),(1093,128657893621807),(1100,15705161775),(1101,16108011726),(1102,299616249482075199291347124249),(1107,8560329705974331482318),(1108,9150621011629736509529),(1109,10551947470165694996502),(1113,3449209),(1114,9150639026031869763671),(1116,8264979067335235330075),(1117,1058473471284658290),(1118,29319698112917294823981078),(1119,36574286124865180886564896),(1120,710606902247952746125117874198),(1121,8486484160886587252763),(1123,2892063),(1124,571996609764109550677930729494),(1125,1058466873409683663),(1126,1117024664621293736),(1128,1121528812528042168),(1131,8634085146075185004577),(1132,86441553801713007995387935),(1133,708131022280062442320593084447),(1134,1121528813869957288),(1135,118210788794503),(1136,16108044518),(1137,10551947470165694996494),(1138,309519467786282299260091490318),(1139,123158188507169),(1141,842271545871089778),(1142,34456378341592113233592338),(1143,11437526296992653131814),(1144,11806479192865622130736),(1148,837771247731761298),(1149,1121528813869998255),(1151,309514328670813196232205615135),(1152,725165861937872960),(1153,8154325639884241059904),(1154,1139543212648366288),(1155,7490080713748104462364),(1157,1044962122311065775),(1158,1139543212648317130),(1159,19647258394216945615552526),(1160,103367400765086945107173401),(1161,1589839395187032124),(1162,132506252337312),(1163,9298276029017134923869),(1165,2892097),(1167,8634004066987234681004),(1168,139101174472872),(1170,309520072249192106574746091552),(1171,120407060603014),(1172,11806461178467179749408),(1173,284753715308100463677694885914),(1174,2580767),(1175,37783211917454912755327005),(1176,8265136760946588352608),(1177,36574286156395326617550880),(1178,225331384312115152915699851293),(1179,1013431426891784399),(1180,139103322103968),(1181,8670938105125499658439),(1182,139103322218696),(1188,36574286084320138514333728),(1189,2629943),(1190,1445686270402805782),(1191,9335137998014611325100),(1193,136355147006072),(1194,3449175),(1195,27808651527870649867649046),(1196,26599578080260235488083990),(1197,36573843362474465589395478),(1199,7896026205551691227270),(1200,139103053766856),(1201,9150593984536427307062),(1203,9150593972441799458873),(1205,131955221053470),(1206,1621353595046060072),(1207,131955221332032),(1208,120960977133715),(1209,623997044324473768516387455091),(1210,29319845722916825407553568),(1213,138554170261628),(1214,1062978720179241074),(1215,3416411),(1216,4219253764885110406635521900691482),(1218,139104932921458),(1219,9187577556224219463794),(1220,1085494517078286505),(1221,7674777888649368551558),(1222,26599578080260235488075790),(1223,990912328639283339),(1225,126457662914590),(1226,1121523314097250473),(1227,1134992872366907451),(1228,8486340029205837258813),(1229,113262583087151),(1230,19647110820264355939139598),(1232,76473745654655325192831054),(1233,8670987641972487217325),(1234,118211795427475),(1236,9150670557827942449320),(1237,9150404801458388541468),(1238,8486340030308973068315),(1239,1135030266030686301),(1240,1020159315623764066093530308640),(1241,1135039063399211180),(1245,1040455773166362759),(1247,1445719259778662482),(1248,1445719259778662450),(1249,9298244509318241452204),(1250,76473708761182573151494313),(1251,1116998273120780461),(1252,864792845160399020),(1253,37783211921949166198521888),(1254,986406530055766216),(1255,3039543),(1256,710640149700285549333606301718),(1257,37783396492999085485949016),(1258,98967926169768),(1259,1139547609620979900),(1261,9335174030110500823154),(1263,1918659564040838266886),(1265,37783396492986988307562525),(1269,1837521980254511180),(1270,9150639008432972570679),(1272,13651153631026661179442),(1273,1085466478122492076),(1274,76170591763467142023053466),(1275,1116976274834137143),(1276,19647221536763092773609498),(1277,132505379938511),(1278,1058466873409724530),(1279,129207784136843),(1280,1058466322848465038),(1281,8892393616199191724208),(1282,129207784038539),(1283,1139543212648317098),(1284,1666466560019808306),(1285,36574286124867380379582496),(1286,34758831188952601950732314),(1287,1139544862318485724),(1288,7084369466306188484638),(1290,1139531116342493384),(1291,986406529451647123),(1293,139102986403957),(1294,139100838338653),(1295,139104060407989),(1296,9335169523761758765171),(1297,11585073225236054728730),(1299,1103499570611110003),(1300,124259646742642),(1302,1085497268072218825),(1303,132506722107441),(1304,9150512907648506642489),(1306,132506252443855),(1307,1058466323049865370),(1308,1040455769877454919),(1312,1139540462862172328),(1313,8892371089404626256054),(1317,968390482010407111),(1318,123709890977992),(1319,299610809352780439751368302624),(1321,9150670557827942711496),(1322,7084401006900703273116),(1323,968389382498762887),(1325,121510196510920),(1326,1135044010866016371),(1327,15237528551280588808230),(1329,8892366595152122929266),(1330,1085491219147604166),(1331,9335137989215363416119),(1332,36574175444400187866800160),(1333,15101173920),(1334,139104059367485),(1335,124259109585010),(1336,1017933926604423282),(1337,1020135437826175645975857856537),(1338,1058466322915647686),(1339,1139544861244612796),(1340,16712106153),(1342,1292586425544015904),(1343,10551929440923711389721),(1345,27808651491856696322809878),(1346,127007620407462),(1348,8634067138824709456076),(1349,16926990841650492131688462),(1350,11806479192865420607517),(1355,1121528813870252208),(1358,72846451592388036992663606),(1359,29319698112917294823981070),(1360,10551803340134145040406),(1363,1040449725517127830),(1364,12765709902292852490266),(1366,240188176272918688670088126495),(1367,29319845736440270149648410),(1369,921139219441970303187357958226),(1370,1139539913509396685),(1371,1139539913509298381),(1372,284753715345052498620337020950),(1373,26296202859679909463449626),(1374,711654509138894875),(1375,26599578080272879938953242),(1377,1085494518957400233),(1378,12987052816778052313120),(1379,8670987639222433071242),(1380,37782916774043986778521632),(1381,309517654397557380915957006361),(1382,139104932405362),(1383,1121530463809020113),(1388,14430126215),(1391,8634058125577939419334),(1392,7600923335263932358715),(1393,1035949424760234190),(1394,1035946125889749192),(1396,8782716688776668839248514517295126),(1397,10551929453568162258970),(1400,542278793642921171429886263318),(1401,136904701657257),(1403,1121523315976364201),(1404,9187537018878160076914),(1406,71032952232058840738758770),(1407,12618117929806504124441),(1408,1040455772629491847),(1409,136905574195431),(1410,8486466158589753491531),(1411,1139547610761887858),(1412,9187564045424532250829),(1413,8670983144970533838963),(1414,1711502556964552764),(1415,12765561280205473407007),(1416,1121528814004240556),(1417,1058466323049701515),(1418,11437373169657520209951),(1419,837756402579759239),(1420,1139540462795399282),(1422,1139540463198052466),(1424,1085473625149415592),(1425,8670983144970466771151),(1426,132506990280809),(1427,98416425255046),(1430,37783211921946417352228890),(1431,1121528814205984976),(1432,123623216985036756824997898),(1433,1842040971433844776),(1434,4888575735318684794046332956573725),(1435,1121528813870293106),(1436,5050916748228279694518374927663136),(1437,9003029041347177382002),(1438,3911169165215450349574),(1439,36574175444400737622622240),(1440,596758433233301074223644999712),(1441,1032495794575179479632694444058),(1442,131957100331066),(1443,76171514199766513923891408),(1444,139104932765865),(1446,9298240006267967611082),(1448,12618009843415447429145),(1449,1666466567536140370),(1451,7707625169460437423097580949741640),(1452,33853797224871843798065196),(1453,13651113095330674655303),(1454,837769598262911122),(1456,1058466873409667279),(1457,1085494517749522601),(1458,139104932823154),(1460,120410079993883),(1461,9335174027361318961352),(1462,10552235715936553009183),(1464,14429634643),(1465,16711614581),(1467,1139543212648267957),(1471,139103053611165),(1472,11806353092076122865689),(1473,981902930495455347),(1474,1085494518957547718),(1475,1085494518957662409),(1476,111838699131638170830815282),(1477,1121523315976626377),(1479,132506990485703),(1480,1693481561116835896),(1481,76171477279255118197964914),(1484,1139534964968824946),(1486,1139534962686836850),(1489,1425487),(1490,5111781306086415294320222111416352),(1491,309521584070576447957808676896),(1492,8670956121169920614514),(1493,1058466873409265803),(1495,14905428604010761609222),(1496,127008761258150),(1498,127008022642823),(1499,9335137998014275797193),(1500,29319845686869884500394006),(1501,1396214294534086678),(1502,9187564043225106022514),(1503,118207768879242),(1506,1040451375120064627),(1507,9298244509318174605513),(1510,139100906021032),(1512,121510733349021),(1513,32038452888361113923944458),(1514,32038452901873012317683722),(1515,1085496716772851885),(1516,1040455768535589002),(1518,8560329705972183711912),(1519,127008023060630),(1520,9187564045425672831090),(1521,1058466323184050376),(1522,1085496717980852429),(1523,71032730754029767500349595),(1524,1121523315976560841),(1526,1135044010866090099),(1527,9298280541963484373107),(1528,284753715308100461477128036381),(1529,8486340029207381065789),(1530,1085496718383653069),(1531,1139539913106604205),(1532,1121498024121827481),(1533,136904768495769),(1534,11806479192865622130720),(1535,990912325082046578),(1536,11806479192865622065184),(1537,1121528813870399662),(1538,1139539913106481325),(1539,86446239720617418101612566),(1540,3579060207452397232153),(1541,1135044009322422387),(1542,136901480063090),(1543,1139543211641249949),(1544,1139539913106366621),(1545,1139547611097522345),(1546,132506251952285),(1547,581900130853547722570575782056),(1548,15101173963),(1549,8043618185727237677083),(1550,309514329630174497402702397472),(1551,14314966168713455632424),(1552,1139547607003398258),(1553,75264524660127112369651826),(1555,5050916748228279694518374927654944),(1556,139104597278893),(1557,75264524660120517112094834),(1558,5111677307638172462085565896876110),(1559,130306826453197),(1560,986403230916870298),(1563,9187537021627811831922),(1567,9335137998015349252265),(1569,1103511116020621519),(1570,616566986089566315569118585039),(1571,986399382491603098),(1572,10551929453568162258958),(1573,981902930159935603),(1576,1040445877025063113),(1577,8043645193034236928064),(1578,14020088512500852293692),(1579,179775788908616),(1581,1842034374364004401),(1582,113808983597131),(1584,1058460275534192779),(1585,1121520566325100658),(1586,123158187483167),(1587,986399381619105906),(1588,9298244509318241714379),(1590,76171514199766512648708300),(1591,1085485721589465289),(1593,12987070831177367224352),(1594,5132063720829772909830683879964879),(1598,1040445326933483655),(1599,1040455772629557383),(1600,1044962121035858055),(1601,1044962121035997319),(1604,105563720712225),(1606,9335169526510470668403),(1607,136904701190297),(1608,29319808829438023770046493),(1609,7505105637502890508614596360028190),(1610,1121530463137489065),(1612,12618090910408166268950),(1613,12618090910408166268998),(1614,309521584070535900715876286496),(1615,27808651550416138681237526),(1616,4766908538978287230469930816168050),(1619,139104932528309),(1620,9187564045425673248975),(1622,86445058993852977741291542),(1623,1139543211977171151),(1624,37782326473739374294351901),(1625,74962256311735308865028210),(1627,118211392749703),(1628,128656686366774),(1629,1062978718568669323),(1630,309514329630138468605683433504),(1632,14020088505352482938909),(1633,1842004685268148230),(1634,11806479223652350337056),(1635,1747432393037717551),(1636,37782289463144991374442527),(1637,968390482010407062),(1638,1824007878944710662),(1639,123709890822301),(1640,123709018407069),(1641,1139547609218121885),(1646,126035128903319903525101618),(1647,120960977551507),(1648,1044962122311000233),(1653,1121520564580032626),(1655,10551947455322220896270),(1656,1040448076048335047),(1657,76473081472792229632860314),(1658,1139531116342476954),(1659,13651694059682269716535),(1660,932341339932188810),(1662,616564261504849560192244039702),(1665,9150670557827942441133),(1666,1008921229322182856),(1667,19647258443765338347929626),(1668,19647073926779507122053142),(1669,1017931727581429874),(1672,1017933926738837618),(1674,8523413684433464967302),(1675,7859263336087452590230),(1676,1085491219952951496),(1679,8523382168583935721586),(1681,9187577554025263587538),(1682,544759813427198308464242081834),(1683,111829918476942290041921591),(1684,8855446083207043825806),(1685,11437499272096421175334),(1687,128107534688406),(1688,6789199049178161004692),(1689,127008760782983),(1690,76472638732920062094139546),(1695,8486511180284925698087),(1696,9298244509316563935374),(1697,1121528813870399654),(1698,123708951240861),(1699,123708950970525),(1700,1040445877024710791),(1701,76473192207307015183794383),(1702,1049465171377447046),(1703,1121528814205796553),(1704,9335174026812368273522),(1705,129207784546474),(1706,1966286),(1707,113260301246479),(1708,12617969311018801094687),(1709,1058469622188712090),(1710,7600896314770914394139),(1711,8855274911783164182555),(1712,12987070831177165439005),(1713,2398324453952106733582),(1715,26296202859679909463449614),(1718,1058472919313989746),(1719,1058473471284396146),(1721,9335169526511208620205),(1722,1139539913509134509),(1723,1139539913509036205),(1726,1085495068646342832),(1727,8265123232005697019962),(1728,1139543212648366256),(1730,1135044011469906035),(1731,1135028616763613340),(1732,132503232192687),(1733,9187523489386238115992),(1734,1085496717980590253),(1735,1058466873409249419),(1737,1139534414675697817),(1740,1085494518957547689),(1741,9298244509318174744777),(1744,1121528814205984944),(1745,8486515702034012422344),(1747,132506252443860),(1748,1139544862318485692),(1749,981871590654828571),(1750,990912328639144093),(1751,1139544860908757149),(1752,9298140884736309698590),(1753,1121523315976298665),(1755,1058466322848104590),(1756,8892371091604051705991),(1757,1121524415823773900),(1759,1058466322915647630),(1760,34760011924705551143452694),(1761,9150422813659485626426),(1762,1117015863091470423),(1763,1049465171444646094),(1765,8892344068353730928655),(1766,8634058125027780444298),(1767,623997044324487282064853745838),(1768,1139539913106628796),(1769,1121531011081502901),(1770,123709756276893),(1774,1581110),(1775,1121528814205788361),(1777,132506251927705),(1780,1058466873409658961),(1781,8707921672960638042284),(1782,1139539913509404845),(1783,9298240006267967209642),(1786,134704604553366),(1787,6715326496793754263686),(1788,9335169526508390031475),(1789,9150566931049000927325),(1790,9150404784419448447030),(1792,120410952753266),(1793,990912328102273181),(1794,1058470171944280203),(1797,103367622207080622914215958),(1798,136903225057464),(1800,71032878391039350506381512),(1801,11437499272096421175318),(1802,986406527370879090),(1803,139104395993248),(1804,995413728840712327),(1805,3039519),(1806,126456051392551),(1807,15705358383),(1808,1121528813870227632),(1810,75264524642109965081100456),(1811,1558357077675171922),(1812,1917134),(1813,7896044219949998620695),(1814,123155906756641),(1815,1916975),(1817,41210611604508806885528399841291878432),(1818,11437373169657520111647),(1819,1139534963089514610),(1820,11843201538727830872090),(1821,11806208974138932191257),(1822,9335137993614417010803),(1823,131957100642400),(1824,8523382168583667310797),(1826,1526752711352213510),(1827,1824026575072108616),(1828,1837537373954220104),(1829,1139528917520367730),(1830,20771641845889830796681256536807456778),(1832,1058466322915647623),(1833,1751932692720738310),(1834,8892389113150192607367),(1837,1085496717511073962),(1838,1085491219147251865),(1839,8338910223695174844530),(1840,9187564043226246914162),(1841,123709823656093),(1842,123709756547229),(1844,15705161902),(1846,25390246441298027364966406),(1849,1441249191900184608),(1850,123709823811791),(1852,162181455118376),(1853,126458871267424),(1854,224307486441571),(1855,1121528813467541680),(1857,1058472916428152946),(1861,5030547671036954320631944035401760),(1862,136905372786805),(1863,1058460275534569614),(1864,17833574498879822037737478),(1865,213862125977699),(1866,9335174032310597722319),(1867,1085497268072161446),(1868,76473450484245343788908701),(1869,1139527816330846322),(1871,1085495068646301872),(1873,123158188458017),(1875,129206173704365),(1876,1625868191467806792),(1877,139104060121269),(1880,33853944816841031007215656),(1881,33853944816850376856051752),(1882,7711644334306893152404),(1883,9298276025712023183453),(1884,38386042735230309766337391595998986354),(1885,13651113095329869389874),(1886,100061396852759),(1888,1425515),(1889,8597011493599088656532),(1890,14020088509750865256508),(1891,792727004046802990),(1892,15237960912789815353375),(1893,123159127523375),(1896,16108044494),(1897,7018189138991282721664266175774751),(1898,15436726319),(1899,9298280541963484291187),(1901,10551893420373096783894),(1902,139104932503705),(1903,29319808829440772280672285),(1904,8707921672962383143112),(1905,136343804387383),(1906,12618469225971206258775),(1907,299616249518986732075724759071),(1909,16107814959),(1910,100063678832697),(1911,136352328237113),(1914,9187564032779678744752),(1916,1966127),(1917,86742825904327641916506138),(1918,1687599),(1919,160950341171321142648986877966),(1920,15705161921),(1921,126457663193152),(1922,1687726),(1923,8043708259925788049435),(1924,136905372786872),(1925,8043744286519219970071),(1926,215421213946507966182341214239),(1927,299610809168213914324107051039),(1928,131956630470770),(1929,792352958149339777467081490464),(1931,10552519497137359413270),(1933,1139543212648267964),(1934,1121528812595151032),(1936,309514329703889412803088572422),(1937,1085494517749383337),(1939,1085494515601842257),(1940,123158188490785),(1941,136901345615986),(1942,113643491624268673533354039),(1944,9150512902143969075257),(1945,7859141725703172726934),(1946,66498779238544706291048588),(1947,111829881506892948957519927),(1948,4543710409148386094868209466605594),(1949,9298244509318241558704),(1950,9298212975316300472413),(1953,616566986052654815771499258056),(1954,9335110971468507898056),(1955,1008911880251736097),(1956,8265069192108837552161),(1957,1121528813870047385),(1958,626472622171607629910320201843),(1959,117651435413527),(1960,1139543209829310579),(1963,708167596529302768272017711126),(1965,1884207),(1966,1008911880251703329),(1967,8855446079355061403737),(1969,9335137998015349399721),(1970,9150512885652569923662),(1971,9150566947541339070491),(1972,9298275991627162722397),(1973,9298086840441269624910),(1976,76473450479738993033724076),(1977,284753715345052498618726211606),(1978,20771520173717849972199756823442079776),(1979,9298140900131283918875),(1980,126458468614234),(1981,309512515282083774287235506190),(1983,1058470170803527819),(1987,995409880751382726),(1988,1040455771018895529),(1989,8670987648570161209459),(1992,7896044216647773003834),(1994,1099007517198532722),(1995,626472622171535567917967384691),(1996,11585046203638290464813),(1997,9298140883638609731611),(1998,1085491220087267537),(2000,8486484144393913065499),(2002,1499182),(2003,1581102),(2004,138554170458236),(2005,138553901826172),(2006,1884239),(2008,1917041),(2009,128658297012282),(2010,128658296766492),(2011,128658297274458),(2013,71335294263840300300902575),(2016,990912328974811250),(2018,11585118260681968443421),(2020,1966159),(2021,544759813501309575274909819018),(2022,15705358542),(2023,9335137998014946705584),(2024,86871888822305),(2025,131956831895610),(2026,131956832206944),(2027,1058466322847604819),(2028,1966310),(2029,9150666047630171045977),(2030,9150593984536695742522),(2031,9150593986731289845789),(2032,136354877866097),(2033,136355549855864),(2036,1058466873409659027),(2037,76171182131347190535807123),(2039,1499200),(2040,8670987648569691291822),(2041,1139531116342124698),(2043,1017933924591100018),(2045,15705358510),(2046,15705358519),(2047,626472622171607639805522198643),(2048,76473708761179823164465352),(2050,9150670557278186627245),(2052,76473450479738993235148974),(2053,126456722620463),(2054,126457663143994),(2055,916113412467674390415538610231),(2056,1581086),(2057,1884334),(2058,1884343),(2059,1085484072322023622),(2060,282266651374322594358569009170),(2061,1499239),(2063,1058470167649075334),(2064,128658296782878),(2066,7084401006901038776476),(2068,10551803340134145040398),(2069,8670956116774760267930),(2070,581898014790542441863391010931),(2071,76473561115163589048770715),(2072,596758434229817130051825942666),(2074,139103322112200),(2075,118211795402866),(2076,8302003222002040750194),(2079,1067473522573025395),(2083,287236849089221411937397956634),(2086,1040445326731919498),(2087,1531950),(2088,136355548954703),(2090,123709756670152),(2091,8634067138824910782578),(2093,8855419042361449373723),(2094,9187564045425672847533),(2095,309521584070553915114385768480),(2096,309521584070553915114050027549),(2097,8670956117324985540767),(2098,123709823377561),(2100,616566985868164850988013240472),(2106,1302574),(2107,70730462468694406227099762),(2108,128657491869786),(2110,128656686399546),(2111,128656686448704),(2113,8265127751551800688754),(2114,27808651527885493341773846),(2115,8265123235304366096417),(2116,1139543212648112304),(2117,8338896710697806643314),(2118,10588822942266880737311),(2119,15089999637986056478759),(2121,9298167939323516395550),(2122,132503030833198),(2123,571996609764109550677863374870),(2124,55312968343251016309014559),(2127,11879669806),(2129,309521584070549423609117614102),(2130,27808651491859996669722653),(2131,128657894522976),(2132,16926990787607296603275286),(2134,15436726431),(2135,1589880075775041558),(2136,9187564043226247192749),(2137,113643639274792352479641625),(2138,215419400557778545337688121373),(2139,284752505349182113926925770781),(2140,284752505349182113926925770778),(2141,1400667868462891030),(2143,139104932823221),(2144,132503030800430),(2146,995415378242396298),(2147,11621840609843316252698),(2148,86441553675610017862246425),(2150,7084369463005371957271),(2151,1558366973212639306),(2152,139103321710749),(2154,37781108803955435071840278),(2155,9298194926832661831741),(2156,27506087995559712257204238),(2157,12654984380961251581974),(2158,284752808613717738307371589654),(2160,309519768837001462063827255318),(2162,1058470171138973835),(2163,8523382168583868612758),(2164,9335137998014544224463),(2165,1139543212648169641),(2167,1058466322848489614),(2168,37480131907821365780611100),(2169,9335137998015349202993),(2170,7859141724053636825224),(2171,623994324019996184319509495980),(2172,26297162157928485549760526),(2173,12618009843414642122777),(2174,1932094823784398874),(2176,8523413671237714567306),(2177,517286689366230118061172669833153459150879),(2178,2535585955985303143781221217329166),(2179,1540347076943732806),(2181,12987052816778924843040),(2182,12987052816778589241376),(2183,1139531116678127770),(2184,1121528812326428718),(2185,1139534415481004185),(2186,9335174025712856965339),(2187,105563720744993),(2188,1085496717980688557),(2189,6490985159134950370192605347315744),(2190,10552501410720838311962),(2192,1540340479806816278),(2195,10552379826725038841878),(2196,542278794823679445675146977338),(2199,1139531664017686696),(2200,8892371099298821431468),(2201,16108044471),(2202,9150422813657874776121),(2203,9150449851754554531870),(2204,9150666030035837517881),(2206,76473450466227095982366896),(2207,96718677800160054364004384),(2209,9298140911124588765262),(2210,1139531664151781490),(2211,136354878570616),(2212,9335137995815923671154),(2213,128655745876015),(2214,604187585622731814663048880192),(2216,1966183),(2217,8486322015906839584791),(2218,71032730763038616022532234),(2221,123323420671523352985853984),(2222,6368939076971017257972522568499240),(2223,37783396492986988307603485),(2224,36574286205931623916429337),(2226,131956428505135),(2227,136903090692231),(2228,1966254),(2229,1966263),(2230,1425521),(2231,309512515282083774287235506198),(2232,138553901154351),(2234,5111736738430579021288643240517664),(2235,569518310358178036727345963040),(2236,16108011567),(2238,1058466322848080019),(2244,13023964301730452537376),(2247,8523413693780991590574),(2248,9187446934790850691186),(2251,75264155635162102235725938),(2253,614091105937131996633853861981),(2254,106390084357094681826557981),(2255,1058466322847948881),(2256,132506252435616),(2257,9335137989765589434525),(2258,1139543211641364653),(2259,123709823656089),(2260,1139543212648005808),(2261,75264524642109967228846253),(2262,2878011856362208878602),(2263,8670956121173276352647),(2265,1085494517682487497),(2266,123709018349721),(2267,19109802617489906722472713629464903711),(2269,131955221004312),(2270,121510330515570),(2271,1085485721589457035),(2275,1058472917166080071),(2276,1747449987975569480),(2278,1085491219147604110),(2279,856729466342246424166632407071),(2283,623987673857896919475488555039),(2286,794828234982557883416661385238),(2287,544758000112580153331349168281),(2288,94905288935630121780789279),(2289,52174531574125303540517569615538561070),(2290,240186967199484584104573526038),(2292,9150593986729276547159),(2295,856729468851143229779579912251),(2297,8301904116411758010391),(2298,131955221282874),(2299,9335110967620351402099),(2300,1441255788969918496),(2301,71635385522569407101362208),(2302,1878069771875745852),(2303,1445724207648178236),(2306,8670960626971792859293),(2307,9335174030110097776754),(2309,139104932995279)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574519 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x188c3738bbb0c39 0x122e29a8a0b0e82 0x24a2246c3910ccd 0x1bf4249c687064a) (w 0x14e445f87410c46 0x132e21a85388947 0x11e2274c2810589 0x44544c2450d8bbe)) (q (w 0x386c807453196ca 0x26543cb454391b2 0x158c2ad82148acb 0x163e64c88748ab7) (w 0x32722d2c4351681 0xbe444e45cb865a 0x462463945f5907e 0x22cc5c888ba8bef))) (q (q (w 0x22ac4ac86b90722 0x112a2fcc0bb0232 0x50c01d45fb8a96 0x193640883fd0fd6) (w 0x198e273914510c9 0x1d3c2f785550af1 0x114c27587090ede 0xecc252853518e6)) (q (w 0x22f445989550e6e 0x46435c86b50e86 0x206440887e91156 0x1982177c2e705de) (w 0x1d0c40e88b30aaa 0x22ac08c85f90d72 0xbbc40c88110fd2 0x13ae08c830e88a7)))) (q (q (q (w 0x114c177864d0f2a 0x3c02842ef8f42 0x1cdc07a82c30a6a 0x1c7c08a86ad0dce) (w 0x43ec55f8c090e4e 0x1468a281ae801f 0x471a07ac7210f29 0x51429a44538362)) (q (w 0x1ab439b80f30106 0x3c393871f0d7a 0xb9c87d8abf131a 0x10c5ad8c9a801f) (w 0x1c7c27684590c4a 0x20e63987370f1e 0x11fc0b2841d0a71 0x71425240f39182))) (q (q (w 0x516459869b12aa 0x20e20e2c46718c5 0x4212067c82d019e 0x2012173c45909da) (w 0x3ea2aac79723ae 0x1ab41708a7f022e 0x204441386fd0d7a 0x2ec64c8f730e4e)) (q (w 0x1a7437a80fa8bdf 0x1b9436f81150d56 0xb841408e130a16 0x17bc41f8819105a) (w 0x114413b40fb8176 0x45408891ac8bdf 0x1fa47b988108bf3 0x1a2e067882e8c9b))))) (q (q (q (q (w 0x1a363d485d10f55 0x1a967608c230f51 0x182c14084591059 0x22e443646a78c1a) (w 0xdbe1b791e28d53 0x42454f46ab9c26 0x20a407988268d5b 0x142a364c0c91fba)) (q (w 0x28c442690dd0bf2 0xa043d080c901e6 0x1bd42388cc281e7 0xa0462d8c0107ba) (w 0x3f7434545f9865a 0x20c2738a9c8daf 0x12f42c888190086 0x25540a2858e8db3))) (q (q (w 0x1bc64aa883d0b1f 0x116408c91c912ad 0x258c8f484bb0192 0x1b6441147138f42) (w 0x44fc0a788768db3 0x1bc443a883f0df2 0x1c863d080c91ee6 0x1b9c34f86ab1801)) (q (w 0x32427446ab8dfa 0x20e25e808289d3 0x16cc3fe80c905cd 0x3f6a39ac963097a) (w 0x3dca3a1c4bd1fc2 0x176444647538192 0x176440f4761910e 0x1d8e81091530192)))) (q (q (q (w 0x21dc41288d91071 0x1ece10087988edf 0x174c40e47f9865a 0x12f427548059042) (w 0x205e06489ab0fc6 0x1f6443a82e30161 0xff441b483d9032 0x54c3f043fd9022)) (q (w 0x213637a8e7282a7 0x1cda431c26b0c01 0x2362245c48b1d92 0x21962768335866a) (w 0x2246196807b0d6d 0x227641282e30e29 0x14e41d9801b011d 0x1cf42538d590586))) (q (q (w 0xf2c27d81150dbe 0x293c12486f50df6 0x23e171832d227e 0x442c1d9848121e1) (w 0x1d042538d590a72 0x174444744818e4e 0xe241d5489f912a 0x22862ef881c8757)) (q (w 0x1906320834f1b51 0x2f4429b8435178d 0x32404748a389ce 0x41fc4a98cb920fa) (w 0x442a452c795116a 0x12f404748ad9226 0x22be2288620811f 0x3122458ce79002d)))))) (q (q (q (q (q (w 0x139c5a148b7a11a 0x23062c28cce9173 0x9d2462c3651745 0x46a46d4864f0356) (w 0x6ba327c5b91bf2 0xd3c1a8837521e6 0x29021a7c64f064a 0x44f44c448cf981e)) (q (w 0x57414b48d38afe 0x225c1968a2291ab 0xc8a474c8491046 0x45243d048f39bc6) (w 0x378c3e048f591b2 0x20fc0ae81db0306 0x21fc48b84188307 0x429c79e841883b7))) (q (q (w 0x194262827291ef 0x1ad439e853501ae 0x6bc37a86fb052a 0x1e5c1158c3f029e) (w 0x1962ed88330bc6 0x45c26384c5050d 0x10643bc83370676 0x20e431284ed1396)) (q (w 0x20dc40883cd00ca 0x179c2a9882f104e 0x35e8cd81ae80cb 0x208c20c8c3f0456) (w 0x1e5c20b887f12a6 0x8ac3e841178bc6 0x13bc5bb88cf035e 0x9ce2dc841909ce)))) (q (q (q (w 0x1e843ed8bc5053d 0x8ac052832b035e 0x30fc139881b0402 0x178c3cb84170896) (w 0x2962ed87a90232 0x30fc0d784e7143d 0x41fc11584190b72 0x45c05288131082)) (q (w 0x4642f18797082e 0x22c2052c8c500ca 0x1b941bb8d2b03a6 0xca419382270df6) (w 0xa0417182010a16 0x178c20c84ed104a 0xcb410041178232 0x45c440881b03a7))) (q (q (w 0x13b420c41178232 0x9ce420884b044f 0x46405281db022e 0xa5c2a988c500ca) (w 0x3b470b406582ba 0x30fc11581af16ee 0x3b64a98823014b 0x1f1a052c0a50f31)) (q (w 0x27b40f7882b1bc6 0x105c07680a51972 0x2962f187970bb6 0x238c6fd841f09a5) (w 0x1f2c34e872f1bc6 0x225c47485ab0dde 0x3b608c88491046 0x46417187f91049))))) (q (q (q (q (w 0x1f440458f7a822f 0x1b541008373104a 0x23cc28542878232 0x45c14387990502) (w 0x3b408c85db0bce 0x1eec6f187d4822f 0x212c0f7915f050f 0x29407681171026)) (q (w 0x194462879b0232 0x1e82032c15d052e 0x234a052c82f0d92 0x106433181af123e) (w 0x1e5c2fd885f214e 0x46420b85e300ca 0x89c41240ed8f36 0xd1484541179036))) (q (q (w 0x42a443581b100b2 0x89e440854b061e 0x2d406480590f41 0xc3c8b78226861f) (w 0x23da113c2e30232 0x9ca20fc5db082e 0x76c08b841f044e 0x3e943cd811901da)) (q (w 0x23d2076c5e300ca 0xce01986f50d6a 0x15fc1928e9b1af9 0x1f1c0d7891f0d02) (w 0x1f7c28e8de3228a 0x41f408c822b0066 0x22c6f187de8067 0xcb48b78f7b0646)))) (q (q (q (w 0x464019897b0302 0x41fc83e8cb913da 0x179c7d280ed02e6 0x178c3cb85db082e) (w 0xce0ae829700ca 0x6c43ec8521053d 0x34ac14c80b51e16 0x1bd436f86e91c26)) (q (w 0x8ac61f814f035e 0x19640c82e30502 0x1e0c6618e4909fd 0x8041de84850f0e) (w 0x25244e586f7018a 0x44fc870832d0dda 0xb8c03288770c4a 0x21d441683651032))) (q (q (w 0x5740c1908680cb 0x6c41a2808481db 0xb0c02c853f06f6 0x1bd404786df0f42) (w 0x206449482e3061e 0x21b443b8365065a 0x3b403281730bf6 0x20b441f907910ea)) (q (w 0x105c2f187970066 0x111451690348067 0x216c0a7881480cb 0x3943d040ed9076) (w 0x205489f885c822f 0x60641d882910b6 0x91468383250c9d 0xcc3cf41838482))))))) (q (q (q (q (q (q (w 0x1dac37e837483b7 0x51c305825d04e7 0x1a244678623064a 0x10c2738d7f141e) (w 0x154c413882f1fba 0x11642a385b90b22 0x29b477d43458f42 0x60c08c88e30e56)) (q (w 0x60e08c87970b72 0x233c0a381e51a61 0x314c05a8a210932 0x10c7b984e7229a) (w 0x21242fa87bb097a 0x11641a281831082 0xd947ff80e50f42 0xcc2a985910b72))) (q (q (w 0xd94760414783b6 0x10b220fc83306f7 0xf3c21a89551dca 0x238c86c8a9f0d72) (w 0xb422fac4590232 0xd947a64147828e 0x76c0a382d1088a 0x1a241278e98828f)) (q (w 0x198e2dc81510c9e 0xc5c0fc830d13bd 0x1ad4375869b0dea 0x238c14486b70d72) (w 0x7e628580c5017e 0x2dfc343829f0ca1 0x2d43318551170e 0x142c1928ae10f42)))) (q (q (q (w 0x28c414082011576 0x20a4783885b102a 0xa26019815d1076 0x3f746e18de31959) (w 0x1bd437c858f0d6a 0x20dc408814f0192 0x1f42186c7a1104e 0x32440d784e71822)) (q (w 0x206c4b186d90086 0x1cfc2a482150502 0x154c11c8c3f0d8e 0x163e22c85910bce) (w 0x210442484bd0e41 0x3942c781831026 0x1e84186806508b2 0xa2401985b901ca))) (q (q (w 0x28bc1bb4065828e 0x256c37c84350ae2 0x20bc7ee814500fa 0x1f63d080c9106e) (w 0x1f40c1c445046d 0xf3407287a108b2 0x51c14488271022 0x324071407d80ca)) (q (w 0x208c44688db0502 0x116408c887f1092 0xa041718f3881c7 0x10c22c7c963097a) (w 0x1d4c3cc46519302 0x163e08c815d0b1e 0x2104363c4bd0ea5 0x60c071858f1026))))) (q (q (q (q (w 0x19403e80e50f42 0x2052032c1470512 0x155419683650402 0x20a4783885b10ba) (w 0x3dd203ec15d1076 0x38e3d0882f1fba 0x1ee489a8e2b2145 0x24bc3e980e30332)) (q (w 0x164407287a108b2 0x20dc312855302ba 0x1f44138839083e 0x1ec2071c03300ca) (w 0x51e1b287971992 0x426444741839fde 0x60c0714289908a 0x378c36b40e380ca))) (q (q (w 0x32449787b90fa6 0x3943d0845922c2 0x20dc40888390c4a 0xcc032807d104e) (w 0x2364112418381c6 0x23a4377869d1156 0x2aea112c1191046 0x1fe4412828105c6)) (q (w 0x150c425441f8232 0x3943d0841f1026 0x1f40718183044a 0x142019c03300ca) (w 0xe745214051981e 0x1f6804842680cb 0x147c5bf89fb023d 0x152c221807c81c7)))) (q (q (q (w 0x2b7a03ec36504c6 0x1f4168411f9f0e 0x2e7203ec03303b6 0x2c040d7800b051a) (w 0x152c61f8d8d21ca 0x21ec25e8abe8307 0x205a112c88d103e 0x167488d83150656)) (q (w 0x1ad454186eb0dea 0x46446c80c90d6e 0xe44112879904c7 0x139c0718d4b023e) (w 0x3943d0879b0232 0x1f40ae836b0306 0x3b7a146c03303b6 0x207c43d87df097a))) (q (q (w 0x94c300441f911a 0x94e56f84310b8a 0x1bd488d84ef102d 0x1e6446c82630d6a) (w 0x9b479142638f42 0x4641318224884f 0x3943cd82370f42 0xdac0c182530722)) (q (w 0xcc0ed815d00fa 0x147c14f91a28a3f 0xa34129839b084e 0x1f40ae836b0306) (w 0x107a146c03303b6 0x441a131c7a104c6 0x32430e872512c6 0xbec00482ab0dde)))))) (q (q (q (q (q (w 0x83c02a804b062a 0xe44214825b03e6 0xc9437981bf1312 0x303c74d8683035e) (w 0x18fc13180e3053e 0xa34222844313f6 0x3943d0879b0232 0x1f40ae836b0306)) (q (w 0x2102025c03303b6 0xe4455f84bd046e 0x4434420405584a6 0x1cdc02a8435088a) (w 0x204c42488d90d6a 0x3943d081830096 0x1e6c08c807d06d6 0x12e019815d03b6))) (q (q (w 0x1564178fdd18e5 0x1e7203ec0bb0f75 0x2ee025879b028e 0x2322071c0e503b5) (w 0x152c7ee8055215e 0x51e41b87a102e6 0x2c5479681dd0d25 0x1b9c459833b06ee)) (q (w 0x293c08986310dfa 0x1c5450587410e76 0x20bc7ee805509da 0x28d2089c8370f42) (w 0x92208fc445023e 0x199a0c1c17d0daa 0x378c3dc8a730e3e 0x111408f83910306)))) (q (q (q (w 0xf3406481470226 0x209c41b88391022 0x1e840ed804b0066 0x89c41241138176) (w 0x964218411f912e 0x362479141479ada 0xe3c235844f035e 0x2f946c681470736)) (q (w 0x152c58090e50016 0x11ac2279130828f 0x2c04005814713f6 0x51e2a58d8d21ca) (w 0x6fe2d9889d1101 0x6fc7bd8aa912cd 0x1adc4bf8b0f122e 0x10b403183cf11c6))) (q (q (w 0x225a113c1190862 0x1ac446c41bf837e 0x8de08c8823122e 0x13b463985930e71) (w 0x94e08c89631036 0xb8c12dc0c922dd 0x6fc196823704a6 0x4641138391044a)) (q (w 0x21244328840844b 0x894113c8131096 0x8de6f187cc844b 0xb8c0648a730306) (w 0x225c3b788250d6a 0x164c0cc8dfa8307 0x45bc4f682e30912 0x1e6446c80c90d6e))))) (q (q (q (q (w 0x60e08c8183065a 0x1e1c2cb8cd10fa9 0x236435b86eb12fe 0x60c409884b108a) (w 0x1e8402582251b36 0x38c0a381130176 0x207a131c03303b6 0x2044b3425384a6)) (q (w 0xcb412980c922de 0x22f20dfc119037e 0x212442080c9097a 0x10d422281bf1026) (w 0x44c08c814704c6 0x12c01980e30f42 0x47a0a3c0bb03b6 0x47e0b982271992))) (q (q (w 0x89421a81bf2295 0x11140c183d0837f 0x1e84089811f037e 0xcc0a3879701c6) (w 0x1e8c05d81db0096 0x12e2738ee68067 0xce0ae82970065 0x1eaa05dceeb1f49)) (q (w 0x44e2ea80e38066 0x145c428411f8f3e 0x60e0728fdc828f 0x45aa0dfc4bd022d) (w 0x2cfc41741db8066 0x8960c18837079a 0x1d4c10a8e930e25 0xa0443f87a108b2)))) (q (q (q (w 0x42e43cc42279046 0x46477780e50f42 0x1e8c0ed811f0f36 0x3222131cc6504a7) (w 0x273c387428d8332 0x5ec77789391c26 0x1e6414080490f42 0x76c3cc80c90f36)) (q (w 0x47c12980490f42 0x6c46b6411f84c6 0x16484590a90956 0x1e8476883d3061e) (w 0x214440a8a3114d2 0x5740898f0710b6 0xcc08f80e30a46 0x44e08f80330cda))) (q (q (w 0x44c01982251069 0x89608f817303b6 0x2cfa129c1db1ddd 0x5fa131c81b12c6) (w 0x1ae413d8d6f1166 0x42a446c8abb0362 0x4642a58263061e 0x1ebc07282530f42)) (q (w 0x47c0b9822501c6 0x38a089c1db0226 0x1e743d181131f62 0x5cc28b8f4881c7) (w 0xcc714818702ba 0x38a019c0e3023e 0x57422b411398ca 0x1e7401980e30226)))))))) (q (q (q (q (q (q (q (w 0x10dc27d85368067 0x44e8878a2081c7 0x14dc0b08ac51e41 0x107403386b50e7a) (w 0x300448786f50df6 0xd94782411f865a 0x76e2a4845c82ff 0x1e4a112cea90af1)) (q (w 0xc9419586890a26 0xa7c0d742538b72 0x98e21a8793145a 0x443427381130f41) (w 0x40a408482630a6e 0x57c160411382c6 0x1e6414082e30402 0xaae062869484c7))) (q (q (w 0x1b7c39e82630225 0xdd437a86fb0d6a 0x1e943d785b904a6 0x1e6c0bf8c3f04d6) (w 0x32342dc8a0304ba 0x5fc0ae836b0066 0x2cc43a481da8227 0xe1c38587090e36)) (q (w 0x38c562811509ee 0x1e1c39e816318aa 0x1bdc37d86b50f1e 0xcb43128c010dea) (w 0x57c08f41db8f62 0x76c3cc87b103a6 0x444155411f8f5e 0xcb42f286e90082)))) (q (q (q (w 0x1bd414081d321c2 0x60440a8a3110ba 0x13342a9811f10b6 0x273c00b411f8066) (w 0x1e620afc6cf0c52 0x391c0af41db82fe 0x272c0ee83bd0426 0xb8c37688ff193a)) (q (w 0xcb431281db0502 0x47c3d785530f62 0x5fc3cd81130bce 0x44e3d28efd0b22) (w 0x1bb426381dd0449 0x47e3128c9d1396 0x108a0afce490a6d 0x391c0338439072a))) (q (q (w 0x18442a487490d2a 0x13842718451079e 0x1d5a0edc59109ce 0x14dc24382170872) (w 0x76c4ba86771592 0x1e1c39e831101c6 0x44437487170f1e 0x1bdc37d8109022a)) (q (w 0x164460083dd0dea 0x57a0edc32d0502 0x57e033841d1986 0x85e6c782b1188d) (w 0x272c08a81111c99 0x8960e990e1193a 0x3f22131c32d0c4a 0x249c10b426b8226))))) (q (q (q (q (w 0x1f5c5da85210a26 0x384c14c81b1016a 0xa0436f86e91a56 0x1d9450d845c842f) (w 0x1c642a480170dc2 0x1a4428986ff0d96 0x99c192832715c2 0x1bd41bb892904ca)) (q (w 0x2cfc3d084c5042e 0x2054518828114d2 0x216c775879706ca 0x13342a9826b10ae) (w 0x1e6c08980330b22 0x76c196811e802f 0x41444109139112a 0xcc2a980bb0baa))) (q (q (w 0x85e00b879b0226 0x3a2c37b85e923f9 0xcb43cb83650302 0x215c42c885d1dd6) (w 0x1e6c0898017042e 0x204200bc113028e 0xcc0ab88c5014a 0x2e4a052c5a9002e)) (q (w 0x394c53880c70bde 0x2baa089c54b0212 0x1bec35a873d02be 0xe4c600890f0dea) (w 0x18cc10e4217865a 0x38c0ec82db13d6 0x1e1c37a873706e6 0x76625c86b70d6a)))) (q (q (q (w 0x87638e871f08bd 0x4440af8cc30e6e 0x59457580670842 0xcb410b91e503b2) (w 0x7661c98823112e 0x76410bc4bd23c9 0x55c3d088c51d7a 0x5c01984cd0876)) (q (w 0x99605d81d9814a 0x4142135cbff0015 0xd2c3d08ebd042e 0x152c01981d904ca) (w 0x330c10e41d9802e 0x1bd403384210222 0x3af489f86430492 0x1e5c1b2881b12ce))) (q (q (w 0x22043d0832d0bc6 0xcc266843b02ae 0x76443f80a5002e 0x341a033c1d90a2e) (w 0xdd412283e30212 0x44c16740a5921e 0x294120823d198e 0x8c87a838e814b)) (q (w 0x2c0e48d6d1762 0x25d43eb84e71b1e 0x8e2a58ff70542 0x90466381131dfd) (w 0x1ef405280b50046 0xcb416c82ed05d2 0x8e42d885d097a 0xee41fc8c570031)))))) (q (q (q (q (q (w 0x1984886910b08a2 0x1c7c459873d1f2a 0x1be437d86230c5e 0x154c5fe89490dea) (w 0x3e92052c4bd065a 0x1e840528a310046 0x1c1421d815710ba 0x216c414854b0066)) (q (w 0x19c42880bb0047 0x29a43d040a5802e 0x215c05288150696 0x19c42d88510046) (w 0x5e01980170a96 0x16e41b290e92061 0x24ca011c00507c2 0xd421a8c830ae2))) (q (q (w 0x1b545d3406796c2 0x189403384e717a2 0x19c01187b080cf 0x39401187a1097a) (w 0x1ebc3d283e12366 0x1ab2011c0170066 0x19e8168063086a 0x23a2011c02322d5)) (q (w 0x2d8408490e9218e 0x13643f18bd1188e 0x39414087a10192 0x8c41b882310fe) (w 0x5c01983e12366 0x2bc435c8b6c814b 0x3943d080c9028a 0x2ee1f081831022)))) (q (q (q (w 0x44e874896116c1 0xa0417181091575 0xcb436a8825188e 0x2e9c527882482af) (w 0x25840abc157097a 0x1e8463e803509ce 0x7661f091b301ca 0x2d8401a806709c5)) (q (w 0x1e840ab84bd09ce 0x2ec0ec80e50226 0xcc1f091b30046 0x4382033c0a5002e) (w 0x2ee44080a58192 0x259c07281130f42 0x46cc033882f1036 0x8c019801707c2))) (q (q (w 0x18c22881c080cf 0x2f4409490ef09ca 0x1e8406484d90fc6 0x2c01a84e701ca) (w 0x224c140916d18fa 0xf8441b882310fe 0x3240a24157800a 0x258403190ee83b3)) (q (w 0x209428987d12052 0x764408882113a6 0x442c3a0873b0d7a 0x139c07287a1097a) (w 0x8762eb8400842f 0x85c01a8c7d0f2e 0x24c43ed421787c2 0x1e8406490b521c2))))) (q (q (q (q (w 0x1e5c63e803501ca 0x206c4b382810bae 0x55c10b882f10fa 0x5c1f0802300ce) (w 0x3a0c51b40238066 0x3fc4580800b08e6 0x5c00280230a96 0x16e451040178066)) (q (w 0x5e00b879c8047 0x2932033c5e31051 0x4e2032cf9d00ca 0x263c4b88df71bc6) (w 0x11842708ad90962 0x1960328da7071a 0x20943f2810b0401 0x1bdc3c38c551072))) (q (q (w 0x1b546be825d06ea 0x140c28485070afa 0x40a0abc4e7149a 0x2c5c2ff89c70132) (w 0x29540cf8353054a 0x124424c84e10296 0x8c5078b770d12 0x1f9204cce170b72)) (q (w 0x2963e889ab014a 0x1b54052810b0f65 0x21742108788814b 0x1efc14090e11ace) (w 0x2946f187990f6e 0x1ebc0ab879b0132 0xcc00b80650f42 0x1e7c7e4817f02ba)))) (q (q (q (w 0x2d340f38b9280cb 0x35f204cc54b0a06 0x140c2be8bb1049e 0x3a0c04240a5949a) (w 0x40e2a58a7108ce 0x152c6d380a506d5 0xf1c45340a58206 0x141c55a838f0a7a)) (q (w 0x357c36841578a96 0x79e0ae86d50baa 0x1bd46b6871f2241 0x17543cb8385038e) (w 0x79c6c7800b1dd6 0x2e4c22884730132 0x3af408180a502ae 0x5fc2a5834b0f42))) (q (q (w 0x5c0ae803300ca 0x38d422984a8814b 0x60437a86df0e3e 0x114405288151462) (w 0x3af408181571726 0x152c0bf834b0f42 0x196019801700ca 0x40ba052d1b31a31)) (q (w 0x39d427182cb1886 0x141f085071272 0x293449b8c5083cf 0x3fa405281ec842f) (w 0x320c465801f16c2 0xf8410b80350392 0x31f46598797043a 0xd422083a5088a))))))) (q (q (q (q (q (q (w 0x1941f0821716c2 0x5e3ce8033002e 0x23546aa406598ca 0x31f48b441c9802e) (w 0x23540e483e1006a 0x1940ae91170a12 0x39a200bc033002e 0x72600b806586ca)) (q (w 0x429c44c88b501e5 0x5743d081ed9972 0x25ec171905e849f 0x258436a8cb912a6) (w 0x154483e824f170e 0x72401984e7002e 0x20ba0e4c0171da2 0x39a2127c8372216))) (q (q (w 0x9962a8857d1216 0x9943d081ed20f9 0x5c2a8815d170e 0xcc0e48bd11da2) (w 0x5c0ae88d7002e 0x32344e68a888393 0x3ca0f6c551170e 0x3ce0ae87a1097a)) (q (w 0x3cc0f6826312f5 0x22640328cb905c6 0x3b444a990a720fa 0x239c0e480170066) (w 0x13148ad406582ba 0x38e0718ac50e16 0x19600b806520fd 0x31fc00280df0015)))) (q (q (q (w 0x3ce1bd888c81bf 0xa7c32d83b112d9 0x1f7c0d786230e9a 0xcac6fc86870d7e) (w 0x2e120e4c3250652 0x4a423e838f19e6 0x19bc26687df0a02 0x40a41228d0684c7)) (q (w 0x42c1ba86f50d6a 0x13e438482b904cb 0x1463f800b04c6 0x241c1208264853f) (w 0x4240948efb02c6 0xec41c7846919ea 0xfe466f81c9053e 0x1dfc885910d09ce))) (q (q (w 0x2b0c20b84cd0e82 0x154463f800b097a 0x394a0e4cc8d000a 0x9040b18165018e) (w 0x144c7e5429f998e 0xc941958df90fbe 0x1bf435e829f06ea 0x31fc0058c8d0392)) (q (w 0x25b20e4c0050aa2 0x196c1dc8e470e9e 0x12f43a0877f221a 0x1af414f8c008543) (w 0x18945d382a10dfa 0x3b040e4888f065a 0xbac17483650f2e 0x154406f87a1097a))))) (q (q (q (q (w 0x97419582648393 0x15c41dc860304c6 0x4434330843507f2 0x12f43a0877f2216) (w 0xddc193829e84c7 0x98c37e86bd06e6 0x3b04005888f191a 0x7242e583650f2e)) (q (w 0x12f43cd8c7f000a 0x3cc2a880df0f42 0x37c1b2880681bf 0x15ac30140dfa266) (w 0x27ec1c78cf30afa 0x3ce0948ff308d2 0x7260798b010015 0x11c434a8baf09d1))) (q (q (w 0xf7437a81150dbe 0x2872131c28106ea 0x24a4127865f064a 0x2ba437c873b0efe) (w 0x3943d080c903b2 0x60c0028231041e 0x38d4847842a8463 0xddc07287a10192)) (q (w 0xf2c37e86e70e7a 0x197c3bc877f0efa 0x8c441c8625193a 0x60c40883cd1d82) (w 0x19406f882f1066 0x8c63d78033002e 0x154419581c90fa1 0x3bb20e4cc8d000a)))) (q (q (q (w 0x5c03287af01be 0x182400c424f8066 0x140436282990e1a 0x442c88683b907f2) (w 0x1c7c459873d0cc2 0x1be437d86270dd2 0x7241b989490dea 0x19bc20b84cd0aa6)) (q (w 0x72607287a1097a 0x18c88583c92219 0x3240ec8d670e76 0x12f40e481d98502) (w 0x124a0e4c0e50f42 0x3cc7f986f5144e 0x1f6c08486df0a26 0xa0485b8f39162a))) (q (q (w 0x3ce072815d1036 0x1ea407981c91d81 0x3943d08c8d049e 0x1ebc01980df0462) (w 0x3ce00b855100ca 0x12f42e581d91049 0x72405d881a8393 0x3943d080f3049e)) (q (w 0x19406f87af0462 0x224a032c033002e 0x1a3205dc88d0ba2 0x574473801700ca) (w 0xe44031810480cb 0x144480b842f09be 0x37e1c683d5087e 0x142032c0650f39)))))) (q (q (q (q (q (w 0x146289836b1312 0x6bc00583a51311 0x144c5ff809081e7 0x2cc3e3409188da) (w 0x1f7c085832b0d02 0x142082c5db02ba 0x1ef2028c091074e 0x357457086810166)) (q (w 0x574028810502ba 0x3140b240918f32 0x58a059c15f1986 0x38c05982490496) (w 0x1ad419682e3158a 0x44fc37d873d0dea 0x33042ca89f88167 0x5743eb8d5d1ed6))) (q (q (w 0x416451804e81c7 0x42449384b70491 0x2cc42a80e3020a 0x1bdc37d87870e7a) (w 0x2444bd832d227e 0x2463cc846d05c6 0x128c48f8f27035d 0x47943eb8513228a)) (q (w 0xb8c0648a670162 0x2443d084bd1972 0x5c032817f0f36 0x25ea059c7af0066) (w 0x2443d080b3114a 0x5c019815d0f36 0xdac0bf87af00ca 0x5c853817f02ba)))) (q (q (q (w 0x24663280171da2 0x1872059c01705a1 0x139c3118989225e 0x14d432f839108a2) (w 0x1d043bf84a7094a 0x3241078ae90e4e 0x5c40883cd14ce 0x12f40ae803306d6)) (q (w 0xe6c2218a4281c7 0x83c5748480820b 0xb8c53380c90162 0x1e8425e80e30f32) (w 0x1334337836b01ca 0xcc002815d002e 0x12f4245910a81c7 0x1cc135417f8192))) (q (q (w 0x2bac12489d10daa 0x36e20ecc0c9000a 0x11cc233800b00e6 0x140ec810909c2) (w 0x76627384bd05c6 0x5fc0ec83d90f2d 0x1e6417180e50f42 0x1ebc059809101c6)) (q (w 0x252071c03300ca 0x2a9c88d87db016a 0xcc0ae846d00a2 0x2cc0488065002e) (w 0x3ca028c0e3105e 0x1f6c2898bff228a 0xdac02887a10162 0x14032815d14ce))))) (q (q (q (q (w 0x206c41780330122 0x14605980e312ce 0xe5c0eb84c10cc1 0x1c74367845f037a) (w 0x44466186950e22 0x2bac71a8013022a 0x3943d080c90c86 0x1ad436f871f1166)) (q (w 0xcb489f86f50df2 0x259c02885dd1102 0x38c43d882f1036 0x105c00b84cd0aa6) (w 0x1943d780b30122 0x2cc3cc40518066 0x19453487aa80cb 0x1ebc04880e50f42))) (q (q (w 0x5c0288e3f00a2 0x1463ce815d11ce 0x14401985070a09 0x10840e64091802e) (w 0x80432180c91aba 0x41f465c828105c6 0x124453b832512a6 0x2a241f687a108a2)) (q (w 0xcc0ae8c8d03da 0x24402880b3002e 0x42c66e87de812b 0x24a410086250dee) (w 0x41f465c897b0502 0x5c04a86d512a6 0x47741b940958166 0x2a2424883ec81c7)))) (q (q (q (w 0x3ce64681ed14ee 0x3cc83e90e112f5 0x1edc19180e3064a 0xcc04a87991bc6) (w 0x244059801700a2 0x369a048c0171da2 0x369a04ac50720ae 0x2546cd9077149a)) (q (w 0xcc0488051002e 0x2463ce80171da2 0x1a340288033195e 0x366c68c4095802e) (w 0x2d1408581528167 0xe5a071c6d50492 0x356425487110982 0x138400984511986))) (q (q (w 0x1b7c38f81091c6a 0xcb437a82490c86 0x2d1405d889f227e 0x32477180e30a12) (w 0x2cc03280e50f42 0x5c0198553012a 0x1e74048841700a2 0xcc46a8ed08067)) (q (w 0x57488b828d002e 0x3ffa019c0510066 0xcc028c54f06ca 0x20742ef881480cb) (w 0xcc7e6803300ca 0x2462dc8a0280cb 0x24412e82530789 0x7cc2258ab502ba))))))))) (q (q (q (q (q (q (q (q (w 0x1e6c019854f140e 0x9b40a891468123 0x2442898b77035e 0xcc2a78fff0896) (w 0xcc7e680650456 0x5f46bf84d280cb 0x111c2674091905a 0x2efc14a8eab015a)) (q (w 0xec13687b9035e 0x4ac048814302a2 0xf34186814f0dea 0x20dc41780511022) (w 0x3ffc65d8d8d105a 0x24341f085b9079e 0xee03280330a9e 0x14ea04ac4ef2149))) (q (q (w 0x294c1c78b7f084a 0x16e448683e11896 0x1e82056c54f17ca 0x2543e880ad0b1e) (w 0x7cc40d88231032 0x24341f083cf140e 0x1f8a056c0510a9e 0x53c88d8875012a)) (q (w 0x5f418b86e90dea 0xe2c2128a52812b 0x139c22880230966 0x58458784d5016a) (w 0x1e84377869d0e5e 0x7cc08c892b062e 0x24342dc83cf140e 0x307a059c2810a9e)))) (q (q (q (w 0xa6c0da81bb1ca6 0x6bc47783170622 0x1bd413686df0dd2 0x21d4437814f02a2) (w 0x2b414080950166 0xf3c1f0803b00a2 0x281c6c6890d03e6 0x194019854f1ffe)) (q (w 0x14601987608077 0x207a04ac0332029 0xcc04a80ad8672 0x2bc0ac40958076) (w 0xe3c02680570167 0x1368008b7f07de 0x13602691bf1b99 0x18c026806310cd))) (q (q (w 0x1ea42ec87c503f2 0xa0417181ef0d8e 0x3ed41948327064a 0x3edc08c82010656) (w 0x1447db86c70f42 0x25401d80650066 0xec01981a30f36 0x10c42378cf8809b)) (q (w 0x3ed44fd8d351fe6 0x14084810b221e 0xc5a02bc54f004e 0x25637587650b36) (w 0x197c32e84c716b1 0x25437b877706ee 0x266428986870c46 0x80419283270652))))) (q (q (q (q (w 0x2562ec82e30502 0x114406484bd0d2d 0x26b47f987a10a26 0x176404a810900ae) (w 0xd9405682e30f52 0xcc2a7815d004e 0x1e6c02680510bce 0xec0d180650076)) (q (w 0x1194258403b8066 0x439444d8cb71896 0x153c44d8ab71012 0x464171850b016a) (w 0x1b1c3d0828101ce 0x39c4048365100a 0xcc3cd8fe31faa 0x168c4b0404d8076))) (q (q (w 0x46bc005803508de 0x2cfc53488a90f42 0x201417187ab0ba6 0x147f18809202a) (w 0xcc0268fd51136 0xcc01d88e10076 0xd9445081808077 0x272c3c682e30dfa)) (q (w 0x189476a879718aa 0x40347d5832d228e 0x15e76a8fa4809b 0x20740ed82e3023d) (w 0x23ba032c32d0bbe 0x1bd414085570dbe 0x60442988151d16 0x134096805700ca)))) (q (q (q (w 0x451c73d8625065a 0xec019900d1f56 0x440c8f0404d8bce 0x1bdc374812b0f0e) (w 0x120a032c32d0dea 0x3b1401f83b707e6 0x1e145878c730a6e 0x1bbc374872f0e7a)) (q (w 0x464882836511d2 0xcb420b88751d6e 0x19e201fc837112e 0x1ba43c3831516d2) (w 0x447204ac6f50dee 0xd427191af0212 0x1a743c2867909ce 0x208c1b786ef0dd2))) (q (q (w 0x2545fe8c0106ca 0x169c2d785b103e6 0xcb43cb803f07c2 0x221c41b88970bc2) (w 0xfe2c880330a9e 0x1cec4598b250cb9 0x19cc5ab85b10a6e 0x1de426384c50bce)) (q (w 0x15dc32e40bb89da 0x97405d878b1166 0x14da05dc5e10bce 0x1bec3c3873d16ae) (w 0x131c05d83770dee 0x1de419b833b098a 0x13b41b283cd1396 0x17843cb86250bce)))))) (q (q (q (q (q (w 0x46bc00540bb9062 0x1292071c00505fe 0x32471983cb1fae 0xf3440887a11fba) (w 0x44a483087d281e7 0x204407991af01c6 0x2ec41683e106ca 0x20c431285e10f2e)) (q (w 0xfc2c880331072 0x1ec205dc03b009a 0xbac5e940e38076 0x272c01e8213198a) (w 0x44144928b2d00ca 0xcb4312811909da 0x1bd42ab8a5e80cb 0x2064171913f0dda))) (q (q (w 0x3ce196862510de 0x3cc032ccc900c9 0x164401980e3202a 0x2ec01d804d007e) (w 0x1b54084820081e7 0x2c23782ff146e 0xb8c0e487a1235e 0x31bc3d0410b800a)) (q (w 0x27d42738c47115a 0x1a7c18a810909c6 0x37f419686750f1a 0xd940f9810b104a) (w 0xf842d385af0b62 0x2ec0798705004e 0xec019854f007e 0xd9440d403f809a)))) (q (q (q (w 0x21fc35481d30177 0x1e5c417803b1102 0xcc01f88790bc2 0x2ff41b2896681e7) (w 0x16bc2d881f3012a 0x1e5c07983e10b4e 0x21e444085e1065a 0x153c026803f105e)) (q (w 0x225201fc03b0066 0x39a026c8890ba6 0x1960198fe300ca 0x3fac16480050015) (w 0x134032889b012b 0xec019854f1fa6 0x2ea026c03f0b22 0x15cc19687970dda))) (q (q (w 0x21f444091650c4a 0x134417887f10f2 0xee01d8033007e 0x89201fc0330ec2) (w 0x189480a80ad05c6 0x3ecc071832d007e 0xec0d180330076 0x378c3e2403b8066)) (q (w 0x10c4862403f8fba 0x9340f88449171e 0x16e47e781f70d12 0x52c7f9404d840a) (w 0x28d41a98491041a 0x283c5bb80230a7a 0x363470b804d0002 0x16e47ff8a07121a))))) (q (q (q (q (w 0x8e01d80330a9e 0x1ec2026c03d17a9 0x1fc403c40238046 0x3f340008a3480cb) (w 0x1ec4011803b0066 0x9a2011c0331fb2 0x142401a40798426 0x38e8ff83728177)) (q (w 0xbb43db901b0f89 0x87c08c84fe81e7 0xef40cf87570286 0x1ba43c388b30cba) (w 0x139c24283ff0a82 0x38c37a86f70df2 0x3cc2e58bfd1396 0x16442f3852f02ba))) (q (q (w 0xf12079c32d0c4a 0x139c29e844500ba 0x1e1c33a867707fe 0x18942f38c010dee) (w 0x17617582e9065a 0xb5c0b1804d0629 0x1632026c15d1daa 0x361c05a84971d86)) (q (w 0x16ba085cc070a56 0x36fc01383e104ae 0x1af434f804d0216 0x16c42dd86750f1a) (w 0x153c300853d0c06 0xcb431285910cde 0x97417582e905b2 0x1af434f804c8217)))) (q (q (q (w 0x19d47598676809b 0x42c222804d0f1a 0x16442f3815d00ba 0x1e6c079832d0c4a) (w 0xba4019803b0046 0x1e9a026c7af05d6 0x197410f827d0aea 0x1ba445982d70626)) (q (w 0x1be427383ff146a 0x272c07184850dea 0x378c02685cb17fa 0x18943cd832d01e6) (w 0xec019815d0f5e 0x146028804d8046 0x272c17183650159 0x11143cb853d09ce))) (q (q (w 0x3ecc1968fcd1c3e 0xcc02680510c4a 0xcc7ec80230076 0xedc5ab40238f3a) (w 0x1d5a01dc5370a6a 0x14c667404d876e 0x1764e2858880a3 0x18d2079c9f302a1)) (q (w 0x2e6463a410b8ee2 0x40dc1c7411f8a9a 0x50e25a81370732 0x2edc529414b823e) (w 0x141c4fe41538b72 0x6d6841815282b3 0x442c88684e71bd1 0x9ec45c8a348393))))))) (q (q (q (q (q (q (w 0x1bac03d91e110fe 0x46419688ab0d6e 0x35043ae91cc839b 0x139c33b41d3888a) (w 0x18742a6862313fa 0x1e1c189827b1a22 0x3ca0ebc46d0dd6 0x14451a40f38c82)) (q (w 0x766246843080a3 0x28dc6db847319f1 0x22c3c041ed800a 0x1b543e983730dea) (w 0x2dc426841f19072 0x7e627686b712fe 0x27e4e58623013d 0x52a102c6430f41))) (q (q (w 0x86c550821f816a 0x21fc43a81191fbe 0x6bc4fd90ea844b 0x8944d5864101d2) (w 0x8c631f8a0e81d3 0x43ac84489fb16fe 0x92e32081af04da 0x3f7c3d0821b11b5)) (q (w 0x1a043e5887f01d2 0x21d408c88230656 0x458e8da681d3 0x3a405887a08437) (w 0x405a074c823044a 0xf840898b19171e 0x92c3f1821b01d2 0x16e43cb8365200a)))) (q (q (q (w 0x3f8c3b091470bc2 0x1e62074c887112e 0x6bc1a9826d02a2 0x16e402d8b770d12) (w 0x5467e68ed50f2e 0x89617188a11461 0x188c37e91f91b51 0x10d488688bf0e82)) (q (w 0x1e8425e82251682 0x16e43cb8d0302a2 0x5467e68ed51cf6 0x92e01990151ddd) (w 0x3ce0be80f31835 0xdda10fc21f02c1 0x1ad437a83730282 0x47c12580f3043e))) (q (q (w 0x35cc011901502a2 0x3af445e411f8066 0x54625e8b41086a 0x54440d8e39029d) (w 0x40542dc80f31dda 0x1e840198d730046 0xb8c27540f3823e 0x3edc0568763097a)) (q (w 0x47c3d080f30346 0x8c3cd901502ba 0x40540ae836b0066 0x16e410d40f38066) (w 0x47c51a8fcc823f 0x8c01980f30002 0x4f42e9899881e7 0x392c3aa8a4a827b))))) (q (q (q (q (w 0xc5413d81f3096a 0x1bd405a86e90626 0x42a10dc3730492 0x42e4428c5b0be2) (w 0x87e217893b0861 0x1bd41bb91510215 0xb8c35c86b51166 0xe3c5bf8dd08217)) (q (w 0x58405a84b50732 0x238444d8e9b0216 0x86c1928327027a 0xb8c08c88e11136) (w 0x29a407a410b900a 0x3f5408587a10e86 0x201401180e902ba 0x3d63cd81190066))) (q (q (w 0x1a1c74d813f03c5 0x42e192813d0d12 0x4470889b0436 0x3240858248827b) (w 0x3d4000813d0f42 0x39c402811905c6 0x3a480a80f31136 0x1ec401980230f36)) (q (w 0x3d623681b481e7 0x544085c10907c5 0x3d43d08ebd097a 0x47c73d825306e6) (w 0x3f3402b82250b72 0x3cc019879b01d2 0x2e3c11040578046 0x7a42dc811321d2)))) (q (q (q (w 0x188c30e411f87c2 0x1a5c32f829308a2 0x3ed43bf8bff228a 0x5fc0588ae909ce) (w 0xb8c3d08763097a 0x5747fe80ad0696 0x32bc0d140b18a9a 0x9c6b9820f0162)) (q (w 0x15c002811f0a9a 0x3cc019879b01d2 0xd9440240578046 0x79c7ea87ab14d2) (w 0x202447081e90f42 0x3a40ae80571136 0x8c07980330f36 0x2c60a4813880af))) (q (q (w 0x140ae816b059a 0x24a407b8aea823f 0x1b9c1b2882505c6 0x7243a086fd0d7a) (w 0x1b54321882481ef 0x473405d836500c6 0x1e8407b88811caa 0xf8444a8797023e)) (q (w 0x3eac7d485d30bc2 0x3a407980571112 0x15e3cd80230066 0xd9403d86f70301) (w 0x10640118555065a 0x4b43cd8f790232 0x2ee02b866f0066 0xfc6f185df0fad)))))) (q (q (q (q (q (w 0x69414286810646 0xc36986db03f6 0x22401e808b0d1e 0x4437491e1062a) (w 0x2ff47bd916f0dea 0x2ec73d8365044a 0x15542c88f790232 0xcc7e691471daa)) (q (w 0x15c196866f0046 0xe3a008c5e70f36 0x40dc21a803d9d1e 0x18c25a85370732) (w 0x1ec47280b50e72 0x1e6c02b832d039a 0x22643a80230022 0x84c1f986c10cf1))) (q (q (w 0x1e1c16f82db008a 0x45bc17d8bb91506 0x208c46c80c90d6e 0x1e5c04487a106ca) (w 0x21fc48b85e10232 0x19bc019888710ea 0x179c3cd8057065a 0x1e459640458b22)) (q (w 0x1ce46008c730cb2 0x2064276807b0dee 0xbac17182e91836 0x1ec3d14079865a) (w 0x179c03c8bfd0dee 0x1e6196815d22ee 0x40dc1cc89fb0079 0x45bc03180b5096a)))) (q (q (q (w 0x1e443689671ef6 0x45dc3cb804506ca 0x574019879b00ae 0x1bda01ec0230022) (w 0x2b403cd13f00f6 0x1d847db81a31ffa 0xcb40118033007a 0x3ac201ec79b00ae)) (q (w 0x30744568aad07ee 0xb8c174881909da 0x22625e832d05d6 0x17dc40c8f0b011d) (w 0x96a044c4bd0112 0x224436881b12ce 0x1e5c2c8804506ca 0xcc3cd805722ee))) (q (q (w 0xf43d085e702ba 0x3ff452780ac808b 0x1d847db81a309da 0xcc01e87a1008a) (w 0xf63cd8057065a 0x167c005806f2399 0x342c0cf8a53134a 0x15140298e190a56)) (q (w 0x4dc2228051146a 0x361c5828b34808b 0xb8c6f18a350fa2 0x146222866f0f6e) (w 0x1460288ebd22dd 0x18c3e0871f03b1 0x44fc3218de30dea 0x1e840288819107a))))) (q (q (q (q (w 0x8c1b287af008a 0x45dc3cb832d0cde 0x574019879b00ae 0x116008803d088a) (w 0x478418a90191801 0xba403f86eb0dea 0x1adc35a82eb05c6 0x1cc4718f7b0016)) (q (w 0x74c08c806300de 0xf402287611f6e 0xcb433780230022 0x1e6c02b91770f2e) (w 0x2012008c15d0066 0xcb47ea836500f2 0x1e6c02b91770f2e 0x447f180e702ba))) (q (q (w 0xe3a01ec0230066 0x40e402990370c32 0x18c05a80c90f42 0x20141718f7b22de) (w 0x39c7f1803d06ca 0x45dc3cb80111136 0x1e6c011803302ba 0x5ac058401180ae)) (q (w 0x10aa01ec00502ba 0x16c410986790d32 0x1bd439b85ad1802 0xb6c0f9878712aa) (w 0x1adc35c86b505be 0x3245758249059e 0xd94411803d0f42 0xf843cb81ed0212)))) (q (q (q (w 0x1d848a3887f0bc2 0x14b201ec32d110e 0x2ea41528e5b15c6 0x11623680091c2a) (w 0x13c30e84e71619 0x924160810904f6 0x2d4294404f88da 0x1b7c1968799009e)) (q (w 0x2ff437b87870dea 0x1460858248809f 0x36da029c0330569 0x139c04f406f80c6) (w 0x1e647e0800b05c6 0xf8400282cd235e 0x5840848af080f3 0xc08a831480ff))) (q (q (w 0xa1447686db0426 0x457403f80c1018e 0x1bf435e869f1802 0x259c4b181c90e82) (w 0xcb417582e305d2 0x1ba001c3e10b22 0x2bac624806f8212 0x1ad439e81c91036)) (q (w 0xc5fe86f50df6 0x14c1b280790f42 0x4401e832d0472 0xcc011879b00ae) (w 0x142001c0332026 0xb8c3d084bd0ec6 0x3ff4056834b227e 0xf4001854d0346)))))))) (q (q (q (q (w 0x15c196803302ba 0xe01180110f36 0x3eb42288aff0f79 0xb5c6f1850909c2) (w 0x1c7c75e82490212 0x2ff402786f50f42 0x3b543cb8365044a 0x15c1968033228e)) (q (w 0x57401180110f36 0x47ec2fe403d8006 0x5c46a684e71d3e 0x111472a8a6516c2) (w 0x1e6c019803d07c2 0x574011801100ae 0x814056403d8006 0x1cc0058ff701de))) (q (q (w 0x74c013800500c6 0xf42a687611f9a 0x19bc01180330006 0x443cd8057065a) (w 0xb3408481d68007 0x190c0378aea807b 0x1bdc35a803d0f42 0xd94402913f0dea)) (q (w 0x226c40488e11fc6 0x15c19680110006 0x1e7401180330f36 0x20462e8a828007) (w 0x23543d5401189da 0xc01987a70ba6 0x3c2447d89c88007 0x15ec45391ab152e)))) (q (q (q (w 0xce2c38bbc8047 0xf616f826706ed 0x180c2dd85852321 0x16e4583404f8c02) (w 0x2fbc76b84e080a3 0x2c0c32984b080a7 0x481c64a81ae80af 0x138a037c2f10c72)) (q (w 0xe2c68f4073969a 0x36141c740798712 0x3dc411191a88113 0x2b92045d009140e) (w 0x47ec301408f88c2 0x139c5e885851a9e 0x19ac4688dc6813f 0x6c42288cfc815b))) (q (w 0x2f7c2b684ad016a 0x4092058c581073a 0x126c2e08669029a 0x19144eb910f08c2) (w 0x2ee4b0838f16d6 0x60cab51716 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,139103657795805),(1,136352328269855),(2,14698537099),(6,1062181873515685699593299025945),(7,164712784304817876493516202245294234214422),(8,4198810400709563766922617561538582),(11,9150643533478849101855),(12,846849518089030855946956030024),(14,1121523315909451977),(15,14161666199),(16,794657),(17,75264524642109967228846272),(19,8486520207832595775662),(22,8892389102153331114141),(24,64986883959153833083592838),(25,1121528813870252146),(26,1058466873409659014),(27,44130736521689874009571334),(28,4612122900030191558685),(29,63145469517484062153582065170546065440),(30,11806425149669825126432),(31,8892366595144202551320),(32,1414163272303001611),(33,19109802627395240610011181250073182240),(34,2810221966267308185566357067724157623494336626),(35,1917158),(36,1761313),(37,547206071613342436389951037471),(38,277331515939620290400600293420),(39,616566986015689261232606806130),(40,9335174030111171903602),(41,76171514199764863850594419),(42,7140022266452615480466820164960288),(43,623997044324473762466791342195),(44,1058472920454709362),(45,995415378846400626),(46,76473708761182573151199346),(47,9298244509318241820877),(48,118211393142935),(50,36558191959466905131006125970814001286),(51,113262180384815),(53,23576230405468593735196678),(54,71032730763013875198771339),(55,76473745654668521144508530),(57,76171182131347190535766170),(58,11879440430),(60,1040451924875878514),(61,1032479775902164654429017956383),(62,7084234319280879165463),(63,5801311425435917693062990772035606),(64,309514329630138465305336471574),(65,2535600816706494325583344669671456),(66,71032915243979706371031154),(67,1121528812058190005),(68,9298280541962209165427),(69,9335137998015013798062),(70,12952805409),(71,8486488680436583743688),(72,856722215074999740898906423327),(74,9298240006267967594703),(76,343045836792535510081774765780566616981618),(78,1085496717980836020),(79,41377109976755680324017817020023660576),(82,8892371098751683125450),(83,1966239),(84,4766938253766190357717882698653718),(85,66497856869814173953056908),(86,75264524637600319750635704),(88,75264155635157148459876407),(89,66498779238543056822280332),(91,129206643695786),(93,5132066194895909281285386630856890),(96,5132066194896352052690998905012410),(102,8265006138415519318049),(103,41875103893066900871162440650368221206),(104,118207768846450),(106,16107815105),(107,5030634339836985275918524013617245),(109,17833500702891379806879758),(110,8671010164365583343730),(111,40047435733292929892423957012279459871),(112,1062978719373975691),(113,37783211994006760236449824),(114,15503909071),(117,8670960626972396986483),(118,53174251895117464725847500555589107744),(120,71334888480496226650529822),(122,42041866001037801908814889798954762354),(125,36225357568351563639451569706118668313),(126,34231515423619814515075923824446013471),(127,131956026753114),(129,71032915284526946693070962),(130,1085494517682479286),(131,96716463893623736394522639),(133,794823697488902752330318045206),(135,4766938253468238939301427507445894),(137,9335137998014544208072),(139,15503843414),(141,1824007880823758854),(142,1040430481513177223),(144,16926990841650492131721241),(145,138554572914812),(147,707150362641645626),(149,3383643),(150,9298194960924501876829),(152,74959267578856266007511130),(155,1085496716705767610),(157,139104932995150),(159,123709286916303),(160,1139543212646965297),(161,72846451569883783086915698),(162,1042382087327481035551121268758),(163,131956429406304),(165,42041866001036290308777974747794423922),(167,792358098593123057195991621664),(169,626472622171607642006491906256),(171,5132031531366104849971841668333682),(172,9335110970919221911666),(173,136905372786869),(175,58488567355921001429468542901833392143),(182,547234484875516184432147161114),(184,4888642612495138361615667000754290),(185,1058472921126355058),(187,94909347827387610566189106),(190,981886983817388059),(192,6490995069909336106780441988153376),(193,74961924220789191112073274),(194,9298239996920775581789),(196,9298086840439994327101),(197,1008911880117485601),(198,8671010155020405497970),(199,139103053217825),(202,1085491219952558233),(204,123708950945945),(211,222104838832168),(223,1040445321497026649),(224,2620635682577669083426277507141292302430101518),(226,1121520566727778418),(228,871580820129416288927610495008),(231,71032915284523648158122098),(237,175867882701268329260168837000387517088950471882965023),(239,75264155572101810371231896),(245,131955221037084),(247,299616248301339463385859964953),(248,23020791912696783108517992623284286271530113163290),(251,76473708761182573486997692),(252,86748360332910008484978714),(256,299616248522722925113529073690),(257,195611453197918226425913270294),(261,75264524660114469328183410),(262,8707921672962785812686),(266,19109802617489906538005272892369387551),(267,8523409193480704614602),(268,1139532212229529633),(270,614090802672497231485666066463),(271,8670938105125566800014),(275,1520403213154090190200662103460105121498206622403526918175),(276,9335174017465445892210),(277,139104395567159),(279,1121528813870252205),(280,9335137998014611366002),(281,66801010747491558844711046),(282,71636972226331059042861204),(283,9298244504365405536280),(285,6369444173129812637842476311650351),(292,19647258430245742634549270),(296,100067437764751),(303,1819489987075645487),(305,10505680474750054669412210551738910717909617860626),(308,4132304886632685076520),(312,4783674560860028456538367714326193956242735110),(313,1670871199909281824),(315,26599578134303431016497166),(316,623997044324473767416338702451),(321,6369300603218489616740098515394584),(323,8892344059001573703704),(324,5111746634093797832068130436022303),(325,102816485367922),(327,100617327632498),(328,1017931725836279922),(331,1085473073916026911),(334,1067469673812541582),(339,115461137539186),(340,138552290541615),(342,1013430326641557661),(343,63778364157061659136016518),(346,1884366),(347,136904768463029),(355,309521584070553929409513275418),(357,66499000662538279307149450),(358,8670956121173276180594),(359,18136064199188913963876374),(361,9187537021624724111406),(362,1121522765012779177),(366,1842038771873669164),(370,8670956116774760177821),(371,2535585955985303265378411156332566),(375,1440713445029063975020848317931392342578298385163396259862),(377,96723215973969593341706272),(378,136905372393641),(379,4178651795082777512440015679045646),(380,8043645209524696244251),(381,27505276271257128777539606),(384,136905372475561),(387,1121520566324584562),(388,1139547610627752038),(389,1670888794243072032),(391,8671010108833265868823),(398,9335070435223637811314),(401,83566574952471),(410,2454411750218125035474440857845791),(415,76473598076213430681436333),(416,7121289984850552684678),(418,12706374328358259242629283834680607572222258261511692272222240),(419,76171477279255116050219122),(420,76171514199737919440044079),(421,8338914727845095194738),(423,3568463638731180204319252985861559943076257824),(426,623997044324473749823011897524),(430,1687711),(432,5111736734805056319367778379628576),(436,1013429777355505821),(446,71032952232041246404968562),(448,127008022667399),(449,113259899133976),(457,3579060206902842753046),(468,9335174025712856998109),(469,963883583713894534),(470,8486515705333017067720),(477,8486511185786645037089),(479,8117553798961654112403),(486,9150449853955188408377),(494,284745856294081232413839851546),(497,794823699591872109683300106262),(500,126457662865432),(506,1032495794575179479080858001434),(510,5030592244737567328732507689680954),(512,5030631855493097532009655514169375),(516,76171514199764863850987635),(518,160949132097927575430135726094),(520,76171514123191574685384819),(521,9298244509318241714317),(522,963870386419859479),(525,217903744039531901117022855190),(533,8276094731445308140653526317793302),(542,9335174030109292626078),(549,9335137998015014060238),(550,1121514519010885746),(551,9150643533480057020530),(555,1013423728498032673),(559,846853145309220564801958363154),(561,118211795902578),(563,120410819158130),(565,117112149532786),(566,120410953375858),(569,120410684416114),(571,124252666609715),(572,8486511197880870289497),(573,76171514159228618242900083),(575,106690950599804599530684447),(590,1139547610761625714),(599,309521584070576445756839034909),(613,1585381974309797920),(619,72543814282106352920887408),(620,29318849468124207614500886),(621,12987642858157554401312),(628,93695994163116321102151711),(645,16926990841650492131721238),(646,8486511197880870182991),(650,9335174030111171895410),(653,777474102996887604790609461278),(658,1917102),(659,7933045807684426907800),(660,120410952876146),(664,1139547610426335346),(665,15436726465),(671,1058472920454586482),(677,129208120270962),(679,15436898419),(680,15705333875),(684,15053047625036465766440),(685,86062900003003136018570180637081017500199809949360154),(688,16107815071),(689,26297162157928485549760538),(690,1121523314097201198),(692,41377170873507231264878560947940589600),(709,2069036061810208372705369107259398),(722,596758430023418982762189094944),(725,37783174906860529969782809),(729,9298276029016866521177),(731,75264524642109967967109296),(737,1058458625931321514),(739,7896134288641394221145),(740,284754017687187866718277197846),(741,309521584070535900715809177632),(742,9298244509318241714380),(758,37783101264017565484982304),(762,34396107108226992084263570341009547278),(763,309514329630174497402702463008),(764,556722723802846370701950493530135640408095),(765,76473450479741743960539250),(770,1085495068377850032),(771,8523409193480435769459),(777,134705409843314),(778,1080987620258201714),(779,1121528813870096557),(781,134155586650226),(782,134154512908402),(783,2150160748464657939917601346150427),(784,124258908258418),(793,36272091640008665385730100),(795,61479310120983581885907971940762877992),(796,139104933027954),(797,136905641074802),(798,309514329630138468605683499040),(805,9335137989766931775669),(806,30908242691770971038228546022875070486),(807,626472622171607621113958744179),(808,515045623493168444301780860954),(810,9298276030116244635762),(817,23112760260770772661238221772779503024629979996192),(822,1080987620258463858),(829,39881261899389527615064919489227513878),(830,139104932995265),(831,2398324453952576544793),(832,2398346975798534291481),(837,41875225666774144392830268248814780438),(838,1966314),(844,224853617901608),(845,3449143),(846,3514655),(847,3547451),(848,1121514519010951282),(849,1139547608614240440),(850,9187564043223361241202),(851,916141522391061676920597569591),(852,8265123232001669980187),(853,71947000857817276047921273643926290454),(855,517249968773450285720801619279105248075823),(857,75264524664630714949877933),(858,3383583),(861,128105185640615),(862,3547423),(863,216057524879400),(865,220455571390504),(867,2454456317570696583682623694700575),(874,1135012671697158205),(878,33853944816845431000072236),(879,3383607),(881,9187559536325937012850),(883,3547447),(884,3383611),(885,3416379),(888,69955653855569445169670854628402978838),(894,3547457),(895,3187043),(896,32040297801484006893125703),(897,14462751815227515977774),(898,1085496717980950733),(899,3219811),(900,222656742391880),(911,3383639),(913,284755528881373903497283764246),(914,3514711),(916,73752592532275843088703636),(917,27808651527870649867649038),(919,3514715),(921,767579045237236939775961128998),(922,23021416385294900060815467984345680526790976036896),(926,3514721),(930,616562451916671906465533198450),(931,72844901912760708811284618),(936,118211594100883),(937,284753715345052498620269723679),(938,1139539912234213546),(939,33853944816845430664527916),(940,37783396492984790827851801),(941,1917121),(943,11585118278274758623261),(946,3416435),(947,3449203),(953,11806208973589243494429),(956,36574286124867380446691360),(957,284755830743754298146871984154),(963,3416445),(967,3383667),(982,1121525515335147634),(987,1116998272919207993),(1011,106108710928407),(1019,1966273),(1024,131953946181686),(1025,8892366595151787335794),(1028,16108011694),(1029,16108044462),(1030,1950089428668399638),(1031,126458870366255),(1062,1855580357618270240),(1068,9298276019114752237646),(1072,1441253589946597408),(1073,1085497266528444589),(1076,8265105228602035347534),(1089,284755831075917288663650066470),(1093,128657893621807),(1096,710615365687965782955581202463),(1100,15705161775),(1108,9150621011629736509529),(1109,10551947470165694996502),(1111,124256760250451),(1113,3449209),(1115,26296202859673312393682958),(1117,1058473471284658290),(1119,36574286124865180886564896),(1120,9187564044325758935197),(1121,8486484160886587252763),(1123,2892063),(1125,1058466873409683663),(1126,1117024664621293736),(1132,86441553801713007995387935),(1133,708131022280062442320593084447),(1134,1121528813869957288),(1135,118210788794503),(1138,309519467786282299260091490318),(1139,123158188507169),(1141,842271545871089778),(1143,11437526296992653131814),(1144,11806479192865622130736),(1148,837771247731761298),(1149,1121528813869998255),(1151,309514328670813196232205615135),(1152,725165861937872960),(1153,8154325639884241059904),(1154,1139543212648366288),(1160,103367400765086945107173401),(1162,132506252337312),(1163,9298276029017134923869),(1165,2892097),(1168,139101174472872),(1170,309520072249192106574746091552),(1171,120407060603014),(1172,11806461178467179749408),(1174,2580767),(1178,225331384312115152915699851293),(1182,139103322218696),(1189,2629943),(1190,1445686270402805782),(1191,9335137998014611325100),(1194,3449175),(1195,27808651527870649867649046),(1199,7896026205551691227270),(1200,139103053766856),(1201,9150593984536427307062),(1203,9150593972441799458873),(1205,131955221053470),(1207,131955221332032),(1208,120960977133715),(1209,623997044324473768516387455091),(1210,29319845722916825407553568),(1213,138554170261628),(1214,1062978720179241074),(1215,3416411),(1218,139104932921458),(1219,9187577556224219463794),(1221,7674777888649368551558),(1223,990912328639283339),(1225,126457662914590),(1227,1134992872366907451),(1229,113262583087151),(1230,19647110820264355939139598),(1232,76473745654655325192831054),(1233,8670987641972487217325),(1234,118211795427475),(1236,9150670557827942449320),(1237,9150404801458388541468),(1239,1135030266030686301),(1240,1020159315623764066093530308640),(1241,1135039063399211180),(1245,1040455773166362759),(1247,1445719259778662482),(1248,1445719259778662450),(1249,9298244509318241452204),(1252,864792845160399020),(1253,37783211921949166198521888),(1256,710640149700285549333606301718),(1258,98967926169768),(1261,9335174030110500823154),(1265,37783396492986988307562525),(1272,13651153631026661179442),(1274,76170591763467142023053466),(1275,1116976274834137143),(1277,132505379938511),(1279,129207784136843),(1280,1058466322848465038),(1282,129207784038539),(1283,1139543212648317098),(1284,1666466560019808306),(1285,36574286124867380379582496),(1286,34758831188952601950732314),(1287,1139544862318485724),(1288,7084369466306188484638),(1290,1139531116342493384),(1291,986406529451647123),(1295,139104060407989),(1297,11585073225236054728730),(1300,124259646742642),(1304,9150512907648506642489),(1306,132506252443855),(1307,1058466323049865370),(1308,1040455769877454919),(1318,123709890977992),(1319,299610809352780439751368302624),(1321,9150670557827942711496),(1323,968389382498762887),(1325,121510196510920),(1326,1135044010866016371),(1329,8892366595152122929266),(1330,1085491219147604166),(1333,15101173920),(1335,124259109585010),(1336,1017933926604423282),(1338,1058466322915647686),(1340,16712106153),(1342,1292586425544015904),(1345,27808651491856696322809878),(1346,127007620407462),(1348,8634067138824709456076),(1349,16926990841650492131688462),(1350,11806479192865420607517),(1355,1121528813870252208),(1364,12765709902292852490266),(1367,29319845736440270149648410),(1369,921139219441970303187357958226),(1372,284753715345052498620337020950),(1373,26296202859679909463449626),(1374,711654509138894875),(1375,26599578080272879938953242),(1379,8670987639222433071242),(1380,37782916774043986778521632),(1381,309517654397557380915957006361),(1382,139104932405362),(1383,1121530463809020113),(1388,14430126215),(1394,1035946125889749192),(1396,8782716688776668839248514517295126),(1397,10551929453568162258970),(1400,542278793642921171429886263318),(1401,136904701657257),(1403,1121523315976364201),(1404,9187537018878160076914),(1406,71032952232058840738758770),(1408,1040455772629491847),(1409,136905574195431),(1410,8486466158589753491531),(1411,1139547610761887858),(1412,9187564045424532250829),(1413,8670983144970533838963),(1416,1121528814004240556),(1417,1058466323049701515),(1418,11437373169657520209951),(1424,1085473625149415592),(1425,8670983144970466771151),(1427,98416425255046),(1431,1121528814205984976),(1433,1842040971433844776),(1435,1121528813870293106),(1436,5050916748228279694518374927663136),(1437,9003029041347177382002),(1438,3911169165215450349574),(1443,76171514199766513923891408),(1444,139104932765865),(1446,9298240006267967611082),(1448,12618009843415447429145),(1449,1666466567536140370),(1454,837769598262911122),(1456,1058466873409667279),(1457,1085494517749522601),(1461,9335174027361318961352),(1464,14429634643),(1465,16711614581),(1467,1139543212648267957),(1471,139103053611165),(1472,11806353092076122865689),(1473,981902930495455347),(1476,111838699131638170830815282),(1479,132506990485703),(1481,76171477279255118197964914),(1486,1139534962686836850),(1490,5111781306086415294320222111416352),(1493,1058466873409265803),(1496,127008761258150),(1498,127008022642823),(1499,9335137998014275797193),(1500,29319845686869884500394006),(1503,118207768879242),(1506,1040451375120064627),(1510,139100906021032),(1512,121510733349021),(1515,1085496716772851885),(1516,1040455768535589002),(1518,8560329705972183711912),(1520,9187564045425672831090),(1521,1058466323184050376),(1522,1085496717980852429),(1523,71032730754029767500349595),(1524,1121523315976560841),(1526,1135044010866090099),(1527,9298280541963484373107),(1528,284753715308100461477128036381),(1529,8486340029207381065789),(1530,1085496718383653069),(1531,1139539913106604205),(1532,1121498024121827481),(1533,136904768495769),(1534,11806479192865622130720),(1536,11806479192865622065184),(1537,1121528813870399662),(1538,1139539913106481325),(1539,86446239720617418101612566),(1541,1135044009322422387),(1542,136901480063090),(1544,1139539913106366621),(1545,1139547611097522345),(1546,132506251952285),(1547,581900130853547722570575782056),(1548,15101173963),(1549,8043618185727237677083),(1552,1139547607003398258),(1555,5050916748228279694518374927654944),(1556,139104597278893),(1557,75264524660120517112094834),(1558,5111677307638172462085565896876110),(1559,130306826453197),(1560,986403230916870298),(1563,9187537021627811831922),(1567,9335137998015349252265),(1570,616566986089566315569118585039),(1571,986399382491603098),(1572,10551929453568162258958),(1584,1058460275534192779),(1587,986399381619105906),(1588,9298244509318241714379),(1590,76171514199766512648708300),(1593,12987070831177367224352),(1598,1040445326933483655),(1600,1044962121035858055),(1604,105563720712225),(1606,9335169526510470668403),(1607,136904701190297),(1608,29319808829438023770046493),(1609,7505105637502890508614596360028190),(1612,12618090910408166268950),(1615,27808651550416138681237526),(1616,4766908538978287230469930816168050),(1619,139104932528309),(1620,9187564045425673248975),(1624,37782326473739374294351901),(1630,309514329630138468605683433504),(1633,1842004685268148230),(1635,1747432393037717551),(1636,37782289463144991374442527),(1637,968390482010407062),(1638,1824007878944710662),(1640,123709018407069),(1641,1139547609218121885),(1647,120960977551507),(1648,1044962122311000233),(1653,1121520564580032626),(1655,10551947455322220896270),(1656,1040448076048335047),(1659,13651694059682269716535),(1662,616564261504849560192244039702),(1666,1008921229322182856),(1668,19647073926779507122053142),(1674,8523413684433464967302),(1675,7859263336087452590230),(1681,9187577554025263587538),(1682,544759813427198308464242081834),(1683,111829918476942290041921591),(1684,8855446083207043825806),(1687,128107534688406),(1689,127008760782983),(1695,8486511180284925698087),(1697,1121528813870399654),(1698,123708951240861),(1699,123708950970525),(1700,1040445877024710791),(1703,1121528814205796553),(1704,9335174026812368273522),(1705,129207784546474),(1706,1966286),(1707,113260301246479),(1709,1058469622188712090),(1710,7600896314770914394139),(1712,12987070831177165439005),(1713,2398324453952106733582),(1715,26296202859679909463449614),(1718,1058472919313989746),(1719,1058473471284396146),(1722,1139539913509134509),(1723,1139539913509036205),(1726,1085495068646342832),(1728,1139543212648366256),(1730,1135044011469906035),(1731,1135028616763613340),(1733,9187523489386238115992),(1734,1085496717980590253),(1735,1058466873409249419),(1737,1139534414675697817),(1740,1085494518957547689),(1744,1121528814205984944),(1745,8486515702034012422344),(1747,132506252443860),(1748,1139544862318485692),(1749,981871590654828571),(1750,990912328639144093),(1751,1139544860908757149),(1752,9298140884736309698590),(1753,1121523315976298665),(1755,1058466322848104590),(1757,1121524415823773900),(1759,1058466322915647630),(1760,34760011924705551143452694),(1762,1117015863091470423),(1765,8892344068353730928655),(1767,623997044324487282064853745838),(1768,1139539913106628796),(1769,1121531011081502901),(1770,123709756276893),(1774,1581110),(1775,1121528814205788361),(1777,132506251927705),(1781,8707921672960638042284),(1782,1139539913509404845),(1783,9298240006267967209642),(1786,134704604553366),(1792,120410952753266),(1793,990912328102273181),(1794,1058470171944280203),(1797,103367622207080622914215958),(1798,136903225057464),(1800,71032878391039350506381512),(1801,11437499272096421175318),(1803,139104395993248),(1805,3039519),(1806,126456051392551),(1807,15705358383),(1808,1121528813870227632),(1810,75264524642109965081100456),(1811,1558357077675171922),(1813,7896044219949998620695),(1814,123155906756641),(1815,1916975),(1818,11437373169657520111647),(1819,1139534963089514610),(1821,11806208974138932191257),(1822,9335137993614417010803),(1824,8523382168583667310797),(1826,1526752711352213510),(1829,1139528917520367730),(1832,1058466322915647623),(1834,8892389113150192607367),(1837,1085496717511073962),(1838,1085491219147251865),(1839,8338910223695174844530),(1840,9187564043226246914162),(1841,123709823656093),(1842,123709756547229),(1846,25390246441298027364966406),(1850,123709823811791),(1853,126458871267424),(1854,224307486441571),(1855,1121528813467541680),(1857,1058472916428152946),(1862,136905372786805),(1864,17833574498879822037737478),(1866,9335174032310597722319),(1867,1085497268072161446),(1871,1085495068646301872),(1873,123158188458017),(1875,129206173704365),(1882,7711644334306893152404),(1884,38386042735230309766337391595998986354),(1885,13651113095329869389874),(1888,1425515),(1891,792727004046802990),(1893,123159127523375),(1897,7018189138991282721664266175774751),(1898,15436726319),(1899,9298280541963484291187),(1901,10551893420373096783894),(1902,139104932503705),(1904,8707921672962383143112),(1909,16107814959),(1914,9187564032779678744752),(1916,1966127),(1918,1687599),(1920,15705161921),(1921,126457663193152),(1923,8043708259925788049435),(1924,136905372786872),(1925,8043744286519219970071),(1926,215421213946507966182341214239),(1927,299610809168213914324107051039),(1928,131956630470770),(1929,792352958149339777467081490464),(1931,10552519497137359413270),(1933,1139543212648267964),(1934,1121528812595151032),(1940,123158188490785),(1941,136901345615986),(1942,113643491624268673533354039),(1944,9150512902143969075257),(1945,7859141725703172726934),(1946,66498779238544706291048588),(1947,111829881506892948957519927),(1949,9298244509318241558704),(1953,616566986052654815771499258056),(1954,9335110971468507898056),(1955,1008911880251736097),(1956,8265069192108837552161),(1957,1121528813870047385),(1958,626472622171607629910320201843),(1959,117651435413527),(1960,1139543209829310579),(1963,708167596529302768272017711126),(1965,1884207),(1966,1008911880251703329),(1967,8855446079355061403737),(1969,9335137998015349399721),(1970,9150512885652569923662),(1971,9150566947541339070491),(1972,9298275991627162722397),(1977,284753715345052498618726211606),(1979,9298140900131283918875),(1980,126458468614234),(1983,1058470170803527819),(1988,1040455771018895529),(1989,8670987648570161209459),(1992,7896044216647773003834),(1994,1099007517198532722),(1995,626472622171535567917967384691),(1996,11585046203638290464813),(1997,9298140883638609731611),(2000,8486484144393913065499),(2002,1499182),(2003,1581102),(2005,138553901826172),(2006,1884239),(2008,1917041),(2013,71335294263840300300902575),(2016,990912328974811250),(2018,11585118260681968443421),(2024,86871888822305),(2027,1058466322847604819),(2028,1966310),(2029,9150666047630171045977),(2030,9150593984536695742522),(2031,9150593986731289845789),(2036,1058466873409659027),(2040,8670987648569691291822),(2045,15705358510),(2047,626472622171607639805522198643),(2053,126456722620463),(2054,126457663143994),(2055,916113412467674390415538610231),(2056,1581086),(2063,1058470167649075334),(2068,10551803340134145040398),(2069,8670956116774760267930),(2070,581898014790542441863391010931),(2079,1067473522573025395),(2083,287236849089221411937397956634),(2086,1040445326731919498),(2087,1531950),(2090,123709756670152),(2093,8855419042361449373723),(2094,9187564045425672847533),(2097,8670956117324985540767),(2098,123709823377561),(2100,616566985868164850988013240472),(2106,1302574),(2108,128657491869786),(2110,128656686399546),(2111,128656686448704),(2113,8265127751551800688754),(2114,27808651527885493341773846),(2116,1139543212648112304),(2121,9298167939323516395550),(2122,132503030833198),(2123,571996609764109550677863374870),(2124,55312968343251016309014559),(2127,11879669806),(2131,128657894522976),(2134,15436726431),(2136,9187564043226247192749),(2137,113643639274792352479641625),(2141,1400667868462891030),(2143,139104932823221),(2144,132503030800430),(2148,86441553675610017862246425),(2150,7084369463005371957271),(2151,1558366973212639306),(2152,139103321710749),(2154,37781108803955435071840278),(2155,9298194926832661831741),(2157,12654984380961251581974),(2158,284752808613717738307371589654),(2160,309519768837001462063827255318),(2162,1058470171138973835),(2163,8523382168583868612758),(2164,9335137998014544224463),(2165,1139543212648169641),(2167,1058466322848489614),(2171,623994324019996184319509495980),(2172,26297162157928485549760526),(2174,1932094823784398874),(2176,8523413671237714567306),(2181,12987052816778924843040),(2182,12987052816778589241376),(2184,1121528812326428718),(2185,1139534415481004185),(2186,9335174025712856965339),(2187,105563720744993),(2188,1085496717980688557),(2195,10552379826725038841878),(2203,9150449851754554531870),(2207,96718677800160054364004384),(2209,9298140911124588765262),(2218,71032730763038616022532234),(2223,37783396492986988307603485),(2224,36574286205931623916429337),(2226,131956428505135),(2227,136903090692231),(2231,309512515282083774287235506198),(2232,138553901154351),(2234,5111736738430579021288643240517664),(2235,569518310358178036727345963040),(2236,16108011567),(2238,1058466322848080019),(2247,8523413693780991590574),(2251,75264155635162102235725938),(2254,106390084357094681826557981),(2255,1058466322847948881),(2256,132506252435616),(2258,1139543211641364653),(2259,123709823656089),(2260,1139543212648005808),(2263,8670956121173276352647),(2265,1085494517682487497),(2266,123709018349721),(2267,19109802617489906722472713629464903711),(2269,131955221004312),(2270,121510330515570),(2276,1747449987975569480),(2278,1085491219147604110),(2279,856729466342246424166632407071),(2287,544758000112580153331349168281),(2288,94905288935630121780789279),(2290,240186967199484584104573526038),(2292,9150593986729276547159),(2295,856729468851143229779579912251),(2297,8301904116411758010391),(2298,131955221282874),(2299,9335110967620351402099),(2306,8670960626971792859293),(2309,139104932995279)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574519 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12544b8898f0015 0x118469184b115b2 0x39c6dd8a5c81cf 0x30bc7a18fc081cf) (w 0x11b42bd919700be 0xd2c2a580790a62 0x1e6700800a80bf 0x29ac1b4848f0a55)) (q (w 0x2d48f984b10a82 0x3be1998e9081d3 0x1fa079d0e70961 0x18ec33440f7918e) (w 0xc0c78486e2822b 0x4f61ad8ec0823f 0x620a4c359103e 0x28dc38883b108a2))) (q (q (w 0x42466187d1188e 0x5940b19029018e 0x1d0439b86bd0e3e 0x154c0a483e10392) (w 0x258c41187a1082e 0x209200cc52f06b2 0x2843e88a15095e 0x43bc1d289270272)) (q (w 0x5241f08a011b6e 0x208c4b1801900c6 0x14bc002815d06b2 0xecc00d858a8033) (w 0x129c29c853508aa 0x3f5c29a40a184ee 0x114451b40c784ee 0x151c18b86110212)))) (q (q (q (w 0x4e63cb8ff10486 0x1cdc3ad81c90f5d 0x643d08c490d6a 0xd42738bb88293) (w 0x36dc1d284350212 0x18c3ad8a011b7e 0x1e8400c80c90292 0x1f6c19886be8033)) (q (w 0x42409486cd1446 0x114400d84e5037a 0x1bac0648277094e 0x13a40ea89550d6e) (w 0x359c62486b90d36 0x5dc272401b8502 0x183c30684510a8e 0x196400d414987c2))) (q (q (w 0xa8c002887f0016 0x52410b82811ace 0x4e411c8c7d006a 0x1bac3b2869b09d2) (w 0x154c62486b70d72 0x3f1200dc3e10502 0x1adc44087db0dd6 0x2bac10b896117a2)) (q (w 0x43bc1d28109006a 0x6c0318a011b6e 0x3774140875b07c2 0x3fc200cc7a10032) (w 0x643ad854b06b6 0x6e09e88328033 0xf840e484bd01ed 0x85c73182ca81ef))))) (q (q (q (q (w 0x6c1f080f7105e 0x2044064800502ba 0x6441b87a106b2 0x39b418b401981ca) (w 0x90c0db83b307f2 0x13a425385392216 0x1bac34d89550e6e 0x1adc35c86b508aa)) (q (w 0xa040648c4904ee 0x205442d8d57097a 0x4e60ae83590bc6 0x1cdc27481d50141) (w 0x1ae435a869b12aa 0xa040648c491516 0x5485d82c48143 0x4e47d340138026))) (q (q (w 0x14e200ac7a10032 0x3f7423f80c90836 0x14bc00a88291022 0x563d0801906b2) (w 0x357209cc19d2341 0x4e43de81ef1cca 0x178c775885b10a2 0x1e6c6ee8fa702ba)) (q (w 0xdf200ac019002a 0xe3c09ec57d1b32 0x5262a581030e0a 0x3541ad87971132) (w 0x6406a414d86b2 0xccc7cc867482a3 0x1adc16e86eb0f0e 0x34920b5c1651516)))) (q (q (q (w 0x3c0472d83db03e6 0x217425787d70a22 0x2d40798c8d10b2 0xd6440a828110b6) (w 0x1d2c3b28b8882ef 0xa040b2816b0d6e 0x5ae42c885d1aae 0xd6440a885b0aa6)) (q (w 0x53400a815102ee 0x643cb8ec102ba 0x3a5c015834082ef 0x3cc8d48f9706fe) (w 0x16e47b181af1242 0x22640bb8c8d0456 0x5440a680150f2e 0xd6c00c8359102a))) (q (q (w 0xfc423780368057 0x3140798bb50962 0x5aa01bc0b5017e 0x205442d855302ba) (w 0x72c74b416b86b2 0x6bc49080d91f2e 0x8ac2dc8f6301e6 0x3b0444c816b191a)) (q (w 0x131401b81510f2e 0xac7b2885b098e 0x53400a8359102a 0x3e9a015c35b0032) (w 0xac41440378bc6 0x398a015c019006e 0x7bc6ae80d98c0e 0x216c42881390f22)))))) (q (q (q (q (q (w 0xac06a8359102a 0x640ae814d002a 0xdc4144015806e 0x5600c80150057) (w 0x20642eb87e71ee5 0x14bc1ac89631042 0x21cc36388928033 0x27440358aea829b)) (q (w 0x105c05080630026 0x89a009c2810192 0x175c00991e9097a 0x1e8400c814d0ba2) (w 0x4e20b852f06b2 0x183443b862510e9 0x1ae2eb8fa68033 0x542a980e50025))) (q (q (w 0x1ac41040138f36 0x2814880406b86b2 0x416c7ed8aeb13a2 0x1e5c4058f110bae) (w 0x1e84064852f02ba 0x7c59386208143 0x301c4d78a7c829b 0xe4484b41518a5e)) (q (w 0x3d9c08c87c1001e 0xd6c050400f8192 0x394009801500d6 0x3d441a691de8027) (w 0x20940cb89fb087e 0x139c27687d10ca2 0x10545578c9100c6 0x306c32684590bea)))) (q (q (q (w 0xd6440889631032 0x1ae3d0852f02ba 0x35a050c7530f45 0x1cd4842822b1ec6) (w 0x2848f484bd08b2 0xd641ad8ec10f52 0x1ac064852f02ba 0x2863d080150026)) (q (w 0x10c40d7839b0c95 0x1cdc29c843516c6 0x9dc38f84e700c6 0x3264391834d0456) (w 0x60c1fe80cf08b2 0x1ac06480a1105a 0x540ae83590f42 0x1ae07280130a5e))) (q (q (w 0xde447c8e8302a9 0x26c04240a186b2 0x284080409b803e 0x28a45378197015e) (w 0x34cc68a40a18a96 0x2bac55f89d10722 0x540a880a1001e 0x29bc04d808b0192)) (q (w 0x4c0828be5071e 0x1ac76087a90a96 0x2845d2400f86b2 0x26c00784bd1b8a) (w 0x4141c78a6f04f6 0x1ea42a5808b17ca 0x14bc0ae83591d82 0x37741ad806b0026))))) (q (q (q (q (w 0x26c537400f8f42 0x4143dc838f0142 0x20dc2a582ef17ca 0x14bc1fe8183105a) (w 0x2044064801b06b2 0x5741ac87a1001e 0x3940358013002a 0xc5c12182c4801f)) (q (w 0x1ae4375869b0027 0x3c1c4148f570d6e 0xaba00dc15d0bc6 0xb62588197005a) (w 0x1bbc035c245062d 0x1f5c27782710e56 0x2ed42588451005a 0x2d405f80c5178a))) (q (q (w 0x7bc3d087bd0036 0x213c78382810d8e 0x2264414881510b6 0xd643cb85e31dd6) (w 0xd6c007801502ba 0x9ec4578956805b 0xc3c2fd801b2286 0x20544278f070a96)) (q (w 0x5742f18eeb1132 0xd64007802d1f4e 0x12c8d3400f802a 0x7bc07287c90f42) (w 0x416c43988351126 0x541ac887d1042 0xb63cb85d7001e 0x288c69386711101)))) (q (q (q (w 0x139c3758765146a 0x116446c90850d6e 0x12e06487a30232 0x188c3068e1b1e2d) (w 0x3ffc2a389210d0a 0x32402585b91ec6 0xb46ee82810a4a 0x1e6c08b8015001e)) (q (w 0x175c30a887c805b 0x5cc40f404b8f2e 0x9ec00940a19036 0x1ae453786eb0d36) (w 0x22ac082838f0d6e 0x21b4354882f17ca 0x14942a58173061e 0x3b04016804b0142))) (q (q (w 0x3c00a83590f2e 0xb600787a48027 0x354009c35b0025 0x32400d8fa68143) (w 0x37741408013002a 0x3a48f98e16815f 0x2bc3d08fa70036 0x540168ddd0502)) (q (w 0x4c01580a10026 0xb633681468057 0xac3d281731e01 0x3e00a800f0026) (w 0x4e5f78ed71195 0xd642a8835b1b9d 0xb9c41240158cfa 0xc42015c81b1032))))))) (q (q (q (q (q (q (w 0x21dc316831701de 0x183412181b70366 0xac14084e91e6e 0x1ae437587650d36) (w 0x2fec20a8f170d6e 0x19f40ae83590f42 0x3e4420a80ce8057 0x1e840158bfb105e)) (q (w 0x1e5c5ee854701ca 0x541ad8ca90026 0x15ec33e815d06b2 0x5600787f70602) (w 0x167c5978c0b1a09 0x19c429a402b8cfa 0x1d9439b8a230c1a 0x42435b86b50dd6))) (q (q (w 0x21a40158af100fe 0x19f442e854710a2 0xd6440a80c90502 0x1fc0cd91a080ff) (w 0x32486a87d717f6 0xc042bd8bdd0f42 0x1fdc33e885d1132 0xd6440a8281001e)) (q (w 0x543cb85e31052 0x38843a38e5a80ff 0x1f5c2308d8f071e 0x2144015803909ba) (w 0xd6440a828110ba 0x19f46c28bef1052 0x4e406c8c2c8057 0x178c44c807f0056)))) (q (q (q (w 0x5741ac879717ba 0x1fdc180857b0cfa 0xae1ad8015001e 0x6c05c8bfb0f79) (w 0x178c41488150502 0x540158fa706b2 0x5600787f70af6 0x541ad83590d49)) (q (w 0x32c2007c00f0fee 0x225422c801589ea 0x86200dc8730fc2 0x25c75a402b8a26) (w 0xe6c51b8a751c5a 0x45f40bd8bd10252 0x1fe6a2817c8073 0x25e00780210f49))) (q (q (w 0x1a74375806b02cd 0x4682035c6e50dc2 0x5ec48a40a182f6 0x90c12380da815f) (w 0xa04064806b09d2 0x2840578f071f4e 0xd643cc815d006e 0x1fdc00780490f42)) (q (w 0x4f201bc79b012e 0x1c141c740a18a96 0x202a05fc54b0206 0x2642a040d586b6) (w 0x47c06bcb9308e6 0xd6c0e7810302ae 0x5ca06cc17306b2 0x35406c8fd11baa))))) (q (q (q (q (w 0x3c024817b02ba 0x5ca007c097006e 0x3c3ad835b0292 0x3e04b803706b2) (w 0x202201bc16d1195 0xeba04bc00f06b6 0x43bc500838f1942 0x17847f888c281ab)) (q (w 0x3662a787971daa 0xe3c1818df50cd1 0x3b542f08be50f8a 0x1e8405c80b51b0a) (w 0x1e5c2a7808b0192 0x25c1ad875b001e 0x13b45b882c681b7 0x3fc44378889110e))) (q (q (w 0x1e8406d8ed50bc2 0xa043cb80b50192 0x36404b854f0116 0x36e007875b06b6) (w 0xb143758243062d 0x36c0b0806b0d6e 0x1e5c3ad828101b2 0x3b52035c00f06b6)) (q (w 0x2d406487a10286 0x230a06cc797001e 0x3c76a85e1059a 0x139c0e040db8212) (w 0x28dc03184e308a2 0x230c074cdb707c2 0x36c3d08ed50bc2 0x1ac00787970212)))) (q (q (q (w 0x5c206dc75b06b6 0xde0ae846d006e 0x3bd404383011641 0xc45f940ef8d42) (w 0x4403d80251152 0x1adc0ae81f918e6 0x21bc0b086b50e6e 0x178409b80ef006e)) (q (w 0x1e5c06c80db1daa 0x25c3ad806b06b6 0x5b41184025801e 0x52c00f815313f6) (w 0xdc07780251112 0x36c76a81370bc2 0x1d6c007835b0f2e 0x6ba012c06b012e))) (q (q (w 0x21c1808c2b17ae 0xc607b83e1110e 0xfcc01d832f0c65 0x20403d84b90976) (w 0xd246398aa909da 0x179c1ac86570cfa 0x1cdc35b878712fe 0x3c6a01bc1610d6a)) (q (w 0x13b43ee8889069a 0x221c19a84e709de 0x1e84018886f006e 0x3b542f08137004a) (w 0x3c03580d901b6 0x1e5c3ad8591012e 0x1e941ac879906b6 0x963cd87a5011a)))))) (q (q (q (q (q (w 0xe3c1cc80611995 0xde03f80248063 0xf0c03b826f1d3d 0x36fc53a8b61149a) (w 0x18622280051caa 0x14ca035c3231bb9 0x25c0308077801e 0x3e9a030c15d004a)) (q (w 0x1fe00788310bc2 0x25c22291b500d5 0x90c7d3406b804a 0x1e641408317058a) (w 0x1adc35c86eb0d36 0xdc1ac806b02c2 0x46f201bc06100fe 0x429584630a4e))) (q (q (w 0x46d41ac8d45146a 0x66c48a406b888a 0x361c5828a828103 0x21bc51a84e70002) (w 0x2041ad87970bc2 0x1fc0ae832300d6 0x3c01b8137236a 0x25c0308025088a)) (q (w 0x603b83590f32 0x5ec0128915012d 0x3fea000c0770002 0x6000800f06b6) (w 0x3e0658b3d1e6d 0x9641680551071 0x44c2dc8b8f14e9 0x3cdc00c4037a1d2)))) (q (q (q (w 0x11bc3a840198502 0x11bc4b884b080ab 0x216c8a1910a80c3 0x6000901080d7) (w 0x21da03bce510015 0x21a203fc7cd1222 0x7f43cb40818a1a 0x2360e38796810f)) (q (w 0x9d204bc2390411 0x8e41b540d98472 0x3be12a879681b7 0x1e5a080c2570f2d) (w 0x8e44c5410584b2 0x45e11c880a8227 0x272208fc9a30f2d 0x8e45f041398472))) (q (q (w 0x50e11c8bdc827b 0x300a0a4c23917cd 0x8e4563414b8472 0x55611c8d1482a3) (w 0x38920aecd8d0f2d 0x8e46f541678472 0x5b67dd879682d7 0x40b20b8c2391fe1)) (q (w 0x8e404541778472 0x5fe70287968117 0x1e5a0cbcae90f2d 0x26ec3cb419b9b66) (w 0x68e6bb8796833b 0x1e5a0d2d0e50f2d 0x8e48c741b399c2 0x6f611c8f4c836b))))) (q (q (q (q (w 0x45520e0c2391d71 0x46bc3cb41c78472 0x73647d87968397 0x18520e7cb010f2d) (w 0x8e401341d38472 0x75613c8796804f 0x1e5a0ebc8630f2d 0x8e41be40e181c2)) (q (w 0x43e11c810e83b3 0xd3a0f1cc3f0f2d 0x8e402541e78472 0x7a611c864e8097) (w 0x1e5a050c2390141 0x1243d041ed98fa 0x7e62c086a283df 0x7ee2a38f370a95))) (q (q (w 0x5440aa83ab07d5 0x4001879483fb 0x46e08d81a68007 0xa0d3c0010f39) (w 0x16948864205a0ea 0x17844434209897a 0x84e7ad8204841f 0x1bec4d7873d0391)) (q (w 0x1f944cb8773149e 0x378c3de41c985c6 0x17b41ee42198fae 0x88600084568437) (w 0x21ca112c1931a8d 0x17da113c5d71992 0x4473423185c2 0x2bac08480e88473)))) (q (q (q (w 0xc63508030848b 0x269400583a311bd 0xf5c0b686008497 0x10ca0b6c5bb087e) (w 0x133c0318391079e 0x1c7c09581650952 0x4ae3a087370d7a 0x36141c78c451c21)) (q (w 0x153c90583e10b4e 0x75e2de81d6849b 0x45f4258424f835e 0x140e584610016) (w 0x48617081208397 0x1ffc1258f770f9a 0x26c2129c0011096 0x1ba427682558dea))) (q (q (w 0x16ac3e182830f82 0x1d5c3748f9884af 0xb645b9803a84b3 0x1ad428587870e6e) (w 0x13b486480b90d6e 0x210441f82f90f76 0xee14082570002 0x1bd426483fb04b1)) (q (w 0x2e0431e85f71596 0x1fcc3da832d05c2 0xec3f687f51b62 0x11f40e582530496) (w 0x16440008d85071e 0x1e6c140920b0bce 0x6941098fd902da 0x11642ad403b8a9e)))))))) (q (q (q (q (q (q (q (w 0x1ffc44488771eee 0xb9c41f41cb8502 0x24b48f0424b9082 0x324125425391b2) (w 0x192458842578fda 0xb6404486690cd6 0x952044c0c921c2 0x2243ca42558dd2)) (q (w 0x9340e5825702ba 0x40b6803b0f42 0x153c90584170b22 0xee3cd82131fb2) (w 0x178401391751085 0x482c000879b0076 0xee1098fd90a9e 0x1ee47c880bd0d15))) (q (q (w 0x20320e5c82f0f42 0x1f3439382e1017a 0x12fc391407f80fe 0xee83a803a849b) (w 0x2b241fd862b0099 0x7d465e892512ea 0x13b412a8311047a 0x22244378281065a)) (q (w 0x9c418884310f2 0x153c905803b0bc2 0x3f642f385910002 0xe2c77a40278426) (w 0x30ac06a8e1100ea 0x3c7201dd075026e 0x10d40eb404d822a 0xb64182863d035e)))) (q (q (q (w 0x4203acf2b009a 0x17da008c8e500c6 0x443da82e1097e 0x1e840d38075082a) (w 0xaec09b803120ea 0x132008c2131fb2 0x3248b7807585b2 0x1e8c00888410fea)) (q (w 0x41d401d87b10f36 0x1e8420b813b0002 0x3f6401381370062 0x5d44fa40118426) (w 0xf845b08dbf013e 0xee20b813b1856 0x8443c386dd0cf1 0x6bc37b84b9076e))) (q (q (w 0xc145fe863d0bee 0x179c795804d05b2 0x8c204fc4ed065a 0x21bc04f87c508f2) (w 0x20c442188790076 0x441a480db0bc2 0x4dc018813b0f42 0x164415d8001004e)) (q (w 0x4620b82131fb2 0x42013d07511cd 0x44013880f0042 0x305c73f40118002) (w 0xee222911120aa 0x1fb441f80c90b91 0x32434e8c06813f 0x36ac51187950dde))))) (q (q (q (q (w 0x209c0f8882c81ab 0x12c208ac17d0002 0x35428587a1016a 0x19a416c81150502) (w 0x1b540be8495091e 0x36143ca8cd1071e 0x28d409d85e70b22 0x105c0b6854502f6)) (q (w 0x442a7803b088a 0x41d400082131fb2 0x67c4608d8a8077 0x354795824e81ab) (w 0x151451a803b20ea 0x84c15d80012222 0xee7ec8011088a 0x45c42f091771085))) (q (q (w 0x482c00080d58f36 0x4560b882131fb2 0x28320b6c03b0a9e 0x1f141ee82e1047e) (w 0x39742f088431f42 0x5b411286d50f36 0x42a7920b02e2 0x3f6400880af0076)) (q (w 0x23e433440af8426 0xebc31d91bd000e 0x8946c384310a56 0x36c51a906302de) (w 0x4dc01885450276 0x44222803b015e 0x3f6415d8001082e 0x191c6d440118426)))) (q (q (q (w 0x43044ea803b864a 0x2dac0f990890622 0x2be38285b9140e 0x5b66c2808f071d) (w 0x1e8209dcfad0275 0x4ec0b68fab0112 0x48068f031326 0x1c140ae80110426)) (q (w 0x44738fd90a9e 0x5760008f028277 0x4b47d5825523c1 0x57473d89931ef2) (w 0x112c109900d0502 0x447ec854f0276 0xeec2ef8f488277 0x4ee00880010276))) (q (q (w 0xdd20aec3251b51 0x97486089d50076 0x2dac37490890dea 0x1c142dc8a07015e) (w 0xb8405e90e08077 0x4ee83a813a815f 0x145402280d100f1 0xdcc4a58b14808b)) (q (w 0x6ec722845e80f3 0x1b7c38f8e350aba 0x3241b982490dea 0x18040848c3081a3) (w 0xf6c0f9909f059e 0x5b61c48e5b0b76 0x312425d815f10a5 0x1ad439e83e301a2)))))) (q (q (q (q (q (w 0x1bd437d81090222 0x13416c83730492 0x1143d080c902da 0x133483a89931cf6) (w 0x3f6428a8fab065a 0x478182130276 0x2b2022c011201a 0x427c0d78e5b054e)) (q (w 0x420c16a804f212a 0x42c34040ad88da 0x10548f287bd1c76 0x11405687a10102) (w 0xaec28a8fab065a 0x40340008f031cf6 0x3f6409d90751326 0x15a2022c0110426))) (q (q (w 0x236c19286b5109a 0x18e43d08b07093a 0x582040c2290b72 0x1bdc35b8bfd057a) (w 0xcb412a807b0626 0x4640408fab025a 0x40344c980451ef2 0x440008e7b1e06)) (q (w 0x84c7ec813b20ea 0x3b54000907511ce 0xec22540458022 0x1244567820c8077) (w 0x368c5728da7011e 0xa0401d8d85075a 0x177c10c407b8a9e 0x32486a403f807e)))) (q (q (q (w 0xfc0ca89930103 0x5401f408f87d2 0x2bc0478f7908b2 0xec7d5807b0f42) (w 0x84c0d3900d0502 0x153c02280111fb2 0x14201dc0111daa 0x16c41b0405193b6)) (q (w 0x13c2738d4f04ba 0x44018a631b46 0xb8403c404f80a2 0x1e9a03dc32d011e) (w 0x1ec13f807501a2 0x3eac19684cd02da 0x41d43ca80c900a2 0x1a041fa803e80eb))) (q (q (w 0x236408c827b0d6e 0x1e8403a8f7904a6 0x1e547d5832d009e 0x4400090751e06) (w 0x3f64022803b00a2 0x4476a879b0426 0x305485691168077 0x44022803b02f6)) (q (w 0x1e52008c0011fb2 0x41d40008011002e 0xfe86d8e0a8077 0x82201cc0391fd1) (w 0x53c3d080459236 0x172c3ff85b901ca 0xaec3fe8a11037e 0x4400b87ed0fd6))))) (q (q (q (q (w 0x1140a7404f8002 0x14639e8208808b 0x8dc43b80bd007d 0x2ddc55c8902807f) (w 0x1eec86681af0986 0x1d6115866f0576 0x28e203dcef90075 0x12840fd8f2d0362)) (q (w 0x1c7c3c788b311de 0x23e37a86f90dbe 0x1bfc2a4823f1105 0x24a41bb8327198e) (w 0x154c2c88459011e 0x23c2047c2e30502 0x1bf4373869f0476 0x151c0b840ad865a))) (q (q (w 0x132c115894e81a3 0x10c3b484e70e7a 0x151c01b883f1e6e 0x209c2a985910116) (w 0x42e00881bf0002 0xf8409291b3188d 0x12bc41f87d50223 0x1e84085884b0106)) (q (w 0x178c4cd81bf01ca 0x1ec01d85911082 0x5c3f68849104e 0x1d2085c0010022) (w 0xaec6c990eb0f6e 0x1d6222852f1092 0xa1a052c3e10149 0x20fc4f1812da2c2)))) (q (q (q (w 0x1d44258625014a 0x42c4cd80e50f42 0x209c42487ed0502 0xec0008011002e) (w 0xd14416407580f6 0x404580e5006e 0x2d84416410b9052 0x22fc27384ed086a)) (q (w 0x42c41c86250ef2 0xf3441788290306 0xc42085c001106e 0x1834121862302ba) (w 0x1b7c374878f11de 0x4ee140814f0dea 0x1bf439781e723dd 0x116479b876b0ed2))) (q (q (w 0x39401b87a110ea 0x22c2a3813b10b6 0x1ec2f1810b00ea 0xaec00880010076) (w 0x1fd402787ee82bb 0x13e0008011002e 0x1ba4188824311dd 0x217437a832d0dbe)) (q (w 0x178c15d80010302 0x23c088887682bf 0x1e8444085b30392 0x127c3b589f0811f) (w 0x23c2e590e1015a 0xb8c0af80e50f42 0x178c02782810022 0x39442d408f8076))))))) (q (q (q (q (q (q (w 0x49462341118bc6 0x1c6038817682c3 0x396c3028ea7012d 0x4c481589f50abe) (w 0x46cc0b08071006a 0x133400283e102e2 0x1ba4020800e80e3 0x2b437a80c30ed6)) (q (w 0xcb41408bfd21c2 0x331c2da8ac8801f 0x1d2c37f87090d32 0x1abc29b40418e92) (w 0x1cf43c28c010187 0x1dac3b4878f0dfa 0xb6c02085490032 0x12e425d800f05be))) (q (q (w 0x1c443a89170086 0x216c44b81110f42 0x574027808f10fe 0x154c2c882bb0216) (w 0x178c03a807b0022 0x11140de40198076 0x1d6472e87b88083 0x20b422c80411072)) (q (w 0x20a407280a50f42 0x400880170fd6 0x1ec00c803b0bc6 0x22c2a3813a809f) (w 0x1b547cd820080e3 0xfe1718001007e 0x14f4047c4e71395 0x1e8401f8625065a)))) (q (q (q (w 0x57c0728445014a 0xb8c027828100e2 0x1d403d803b0022 0x378c3f1403f8032) (w 0x116405780150f96 0x1043d08875112e 0x216c14080e5014a 0x178c00c803f106e)) (q (w 0xec000801100ea 0x84417401980f6 0x32c0db82c4807f 0x13e01088408083) (w 0x8fc1b8832503d1 0x214401b886d1106 0x1dac37e89670bc6 0x214401b886d03f6))) (q (q (w 0x151c2f1804f0042 0xfc0f7803b0116 0x44000807b0032 0x34443640718576) (w 0x2b43b5900f0c1a 0x8442888810c4a 0x178c14081ef05c6 0xec01f8071009e)) (q (w 0x21fa01fc0010032 0xfe00c803f0042 0xec2f189151051 0x1ec01f801902f6) (w 0x2943b58c92809f 0x1fb43ff87ef015a 0x1c614082bb1422 0x189441f915f0259))))) (q (q (q (q (w 0x1d64cd884b014a 0x217485980ad0efd 0xb8c0ca80a50f7a 0x3aec48a884e8197) (w 0x1ec431280ad0ed6 0x1c403a82e30196 0x385c2f1828103de 0xfc02787af02f6)) (q (w 0x4400b807b0032 0x70200cc03b0002 0x152c29f805901ba 0x129c1c88154807f) (w 0x3be2027c0b501a6 0x6401d854b0116 0xa4c1a3403b8022 0x15f423981430356))) (q (q (w 0x152c08180bf1726 0x400b879520ea 0x50c0518b5c80e3 0x188c2b88f950c36) (w 0x12f42a58a0b0cc2 0x1f540c88f3280eb 0x22e537827b0ebe 0xe3c6a4839b02a9)) (q (w 0x13c04580a393f6 0x22cc03a82d90f6e 0x1cdc39d869f0e3e 0x2f942768c730e82) (w 0x266c425883f097a 0x1e842a588271082 0x5c3ca9075007e 0x1d2027c0710002)))) (q (q (q (w 0x94276873b1166 0x1e844178839105a 0x5c3ca9075007e 0xa4a012c0710002) (w 0x50c7ca81ab08d6 0x3cb432f85710c46 0xfc3d084bd05c6 0xaec00080170f2a)) (q (w 0x64008854b14de 0xddc11f82be80eb 0x1d43bf86fd0dce 0x41d42a58a6f04f6) (w 0x4400c80170f2a 0x28a03ac2e30002 0x282c8a1808b97ca 0x152c03a8b3b0c46))) (q (q (w 0x178c038803f0f42 0x1e5415d803b20ea 0x40088019002e 0x90c15f407585c6) (w 0x9ec36f86e90622 0xcb489f8a6f0dea 0x1d442888810116 0x178c02782e3004a)) (q (w 0x5c3ca90750a96 0x4400c807b0002 0x2a012c03b0576 0x35246308f9508d6) (w 0x18f44e584350c46 0x30c1ba404f865a 0x1d637a87370f0a 0xc4418981f50235)))))) (q (q (q (q (q (w 0x10636f86e90082 0x1cdc03a84bb18e5 0x13c16f82db0082 0x22c23e8a6f04f6) (w 0x225c19685e310b6 0x245c41b884910fe 0x1ec038802510ea 0x41d401f87a10a96)) (q (w 0x400b87950076 0x9615d80110032 0x70c45d88cd0a79 0xf6c1c78bb1073e) (w 0x2645d581510016 0x40c0388b9308e6 0x41d401f802502e6 0x400b87950076))) (q (q (w 0x6415d80110a96 0xafc23b865e804b 0x1d0439d86e71166 0x21447c8d16807f) (w 0x5e2027c54b14de 0x1b40038e83021e 0x3a8a036c54b02f6 0x29bc04d806d009e)) (q (w 0x842f188510116 0x1e5483a817b0a96 0x1ec0128001002e 0x5e15d80110032) (w 0x5cc081807101ad 0x5ec024803b002e 0x4415d8019004a 0x19142af8b82802f)))) (q (q (q (w 0x362a00cc6690cd6 0x3b74012d0bf222a 0x36c0d1819b035e 0xaec00080170022) (w 0xa0409091ba8077 0x3fc8fa8edd0232 0x4400b80e5035e 0x1b676e8016809f)) (q (w 0x47c880fb0f71 0xf431b40718f42 0x1b7c19487650dea 0xa0470980790dc2) (w 0x6bc14d806d00e2 0x13c3d080c90cf6 0x195c2a985910576 0x4400b819b0cde))) (q (q (w 0x12fc55c403d8346 0x3b743d087b5082a 0x6bc3f9896b01ca 0x69c01d803d0fd6) (w 0x4406d81a30336 0xee15d8001002e 0x5c01ecca7035d 0x5c0cd803c809f)) (q (w 0xec16c81a30022 0xee15d800101b6 0x5c00080b10175 0xe9c2b2403d8022) (w 0xefc5fb800b035e 0xf6c0708a1f0596 0x36c01e85bf0a1e 0xaec00080170022))))) (q (q (q (q (w 0x33dc8fa407b8a8e 0x16041f0876b0cca 0x21c5b585ad032e 0x5c76e81af0b82) (w 0x17045b5408b8022 0x946c581af0b02 0x3248fb85470116 0x69c01d807b0f42)) (q (w 0x400b801101b6 0x171c86e40258576 0xe3c1cd91f509ae 0x19ac1828a790c8a) (w 0x942c185650722 0x1ec3d080c923ee 0x5c00880db0076 0x19aa012c2bb0002))) (q (q (w 0x22e2e08b6b0b02 0x22c02785830cd5 0x5c008802505b2 0x1e5401d807b23ee) (w 0x42fc52d8d22804b 0xe0a027c647178a 0x5f407287ab0d02 0x287c3428b7f064a)) (q (w 0x3b7402783890b7e 0x13e00880170c8e 0x1914614848f1a45 0x2702045cbc5071e) (w 0x30a478982810c46 0x1d54201840723ea 0x170404385ad0116 0x2662a38011002e)))) (q (q (q (w 0x46ea04dcb49071d 0x4641408121191e 0x15941d080ff23ea 0x62051c0170022) (w 0x28c0d7809905b2 0x660088017009e 0x1a14669859f0539 0xc940be8f0700c6)) (q (w 0x5c03c8abb1ace 0x26676e8070809f 0x32433d85d5009d 0x13c16c8ca6809f) (w 0x1e8432380990502 0x69c01d80250032 0xaec000801701b6 0x11648678c108133))) (q (q (w 0x13a048c82d0122 0x1dac04882811412 0x3242a381970e62 0x17042d683cf0f42) (w 0x9401d8019010e 0xaec00080db034e 0x3264243860a809f 0x1db44aa87671566)) (q (w 0x24436184590e5a 0x246108866f105a 0x1f5a051c1f90cd5 0x28c3aa84031822) (w 0x1754048828109b2 0xb6416f82db0f56 0x21c2d683cf009e 0x3242a386570b82))))))))) (q (q (q (q (q (q (q (q (w 0xec01280190f42 0x5c00880db034e 0x1c2027c2bb0002 0xaec0088017191e) (w 0xc9c3b2863680e3 0x384c03c86e10652 0x154c2c880710502 0x1e84064866f0cae)) (q (w 0x4400b81d10032 0x1c616c866a8033 0x13c0d785830032 0x5c00880db0132) (w 0xec0d382bb0002 0x3944b54019804a 0x3c471385ac809f 0x6bc2e0808706a2))) (q (q (w 0x2d443da8edd191e 0x1a7c392872f0a36 0x7ec22c876b0ed2 0x1fcc140804f0f42) (w 0xec01280190fd6 0x5c00880db034e 0x15b200cc2bb0002 0x16041cd90ef020a)) (q (w 0xf840f6803512c2 0x4406d85d510a2 0x21f400082bb002e 0x1b40d740258032) (w 0x4400b819b0346 0x210435481210f86 0xee41782810002 0x13e00880e5028d)))) (q (q (q (w 0x1e8422c85d50429 0x21b401d8547009e 0x1fd443e8281004a 0x36c2c88019105e) (w 0x199200cc2bb0002 0x8ac0f181af0c8e 0x406d80190af6 0x6600880170576)) (q (w 0x4012c5d7108d 0x3042a3803c8077 0xf600880170002 0x26a027c0a70031) (w 0x4e4784406d978a 0x13c2bd822b1b02 0x5c000801920ea 0x13e01080198022))) (q (q (w 0xac0518c1117f1 0xae76e804923ee 0x36ba048c001004d 0x191c76e818b031e) (w 0x209c0fd883e8133 0x68a04dc0110002 0x26457981af0bae 0x400c8011002e)) (q (w 0x3d1a04cc04f10fa 0x5c0538f5d0056 0xae00080190022 0x175483a82150fe9) (w 0xac43684590bae 0x21f414080990a8e 0x7bc2c8804f105e 0x3a541ae402b8032))))) (q (q (q (q (w 0x15ec482866511ce 0x5c00080190056 0xea433240198022 0x2bcc0d78647217e) (w 0x37b41d481428057 0xae01581a90346 0x7843228a85071d 0x160c3358a790a7a)) (q (w 0x1ec0928352809f 0x13c5858d5b1ba2 0xaec0158001035e 0x4400c8507217e) (w 0xa048fa407b802e 0x1ccc37087650c1a 0x2a1488982d90362 0x14f46c5866b0f42))) (q (q (w 0xf841c7803d0b02 0x2fdc311864507b6 0x1ec0d4822b1852 0xac2a380010a0e) (w 0xaec00880170032 0x24f476e81de807b 0x2a203dc1af217e 0x3fc8fa91bb017a)) (q (w 0x78400e856d0722 0x304c64787a1127a 0xac036804f0cd6 0x160c01e82bb0032) (w 0xbea027c011002e 0x3fc8fa896b0646 0x434464785ad03e6 0x2fd401e80e51832)))) (q (q (q (w 0xd4c19285bf0b06 0x13c0d585191ba2 0x4400b801900f6 0x47d2036c0010576) (w 0x39d420a80ff0152 0x1e8400b8011191e 0x36c2b283910576 0x160c5fa838d0002)) (q (w 0xac01e804f0a32 0x5c15d80110032 0x26411285608133 0x37441a9858317ea) (w 0x1ec02785190356 0x415d8011002e 0x124036404f8032 0x2af4823404f809e))) (q (q (w 0x362c07f91f520ca 0x1914192833f027e 0x30a4344853d0c46 0x8ac0d480011822) (w 0x13c04587a10b82 0x5c00c802b007a 0x43f2036c2bb0022 0x1da483a8459157a)) (q (w 0x1a9c77580ff23ea 0x742c086650c46 0x1b4273851d127a 0xac2a3808b0f42) (w 0xaec00880170032 0x76027822b007a 0x7428c8c1917ed 0x1f5200cc019009e)))))) (q (q (q (q (q (w 0xb6486a8bd111fe 0x2c05a80930e52 0x5fc0ce80f30cd2 0x12fc8dd401d871e) (w 0x19a416c82fd21ba 0xa0400e87a10192 0x51c09191f512d6 0xe441c7864911ce)) (q (w 0x3bc0d7856f1762 0x7cc0b590750336 0x404a8def0b9e 0x760088019002e) (w 0x2fbc0298061203d 0x4c2b38973005e 0x5c00e857b1a86 0x2a00ec0110032))) (q (q (w 0x337c4ff8149033a 0xf6c7c58073169a 0x64008801d0e0a 0x1541c0800a803b) (w 0x1fac06682448057 0x16b2017c82f0002 0xf600283e1012e 0x14dc36a85f306e9)) (q (w 0x3a437a87370252 0xbc3f580cd0d6a 0xbe4178001104e 0x2fb201ec03d1dd5) (w 0x40401a8a010abe 0x13e1f085ad03da 0x19a40d785811ba5 0x46ec16c8c8f0cd6)))) (q (q (q (w 0xcb40c385ab00f2 0x47d44b7896b0502 0x41d402781470246 0x39c3d085cf0002) (w 0x4400b8019003a 0x13e00c85cf007a 0x2372029c411165d 0x167c2044061991e)) (q (w 0x74027801300a6 0x13e00880170032 0x7b401a81011a51 0x4402783db0b5a) (w 0x16ac01591ba80a7 0x48c8fa896f12d6 0x64008800120ea 0xa0404081ea8057))) (q (q (w 0x3d1c09191f512d6 0x1e84075851120ea 0x407080530056 0x1dea015c04f0032) (w 0x47d44b78281065a 0x114427181090246 0x26cc617840f1c82 0x44000802b207e)) (q (w 0xf6c00e85470032 0xae01e801d809e 0x40fc4d98e411dd5 0x64008801d0056) (w 0x13c1ed8409009e 0x7600c8011002e 0x21da015c2571095 0x98a01ec7ff236e))))) (q (q (q (q (w 0x1844215845b0bda 0x1c9c3a0876b0bf2 0x1e435582db05be 0x1e8443987f31e16) (w 0x13e19682810576 0x7ec3fd85ed04e5 0x1644027825309da 0x151c14087a10aa6)) (q (w 0x94c4364053865a 0xac01e80530fea 0x151c14087a10b22 0x1b603f888080a7) (w 0x3f43d581190435 0x48c4b7896b030a 0x47d400080ff028e 0x4203dd0750032))) (q (q (w 0x17e473e407f81ca 0x21cc43b886d009e 0x94c3d8404f8f42 0x66c0d7829b009e) (w 0x1fc3d080530056 0x154c2c880010f2a 0xa0420b80170022 0x41d400c801d0f36)) (q (w 0x25ba029c001004e 0x61c4b5408b8002 0x1ec83a808b028e 0x14e00e80530127) (w 0x22544398cc90ff5 0x1d204bc5d7108e 0x12ec16d82df0082 0xa0402184b9001e)))) (q (q (q (w 0x14a007c4ed065a 0x1840e540419df2 0x104072801d0032 0x309a021c011002e) (w 0xf404487f52126 0xac38187070a92 0x642a985910002 0x2c2420b85e7003a)) (q (w 0x10400b80e50f42 0x41d402182810022 0x752013c001004e 0x4400b80410032) (w 0x643d84027804e 0x14e2768c268057 0x932036c06d1095 0x20fc3dd90cd09da))) (q (q (w 0x3c3e140899082 0x1b404480af0f82 0x10c3d0828100c2 0xaec000841701ca) (w 0x7400c85530b22 0x9c00880170082 0x10e76b84b0801f 0x3c01380190551)) (q (w 0x21448a18c2680db 0x1b44cd80670bc6 0x5c0088001001e 0x9c020801d0032) (w 0x3c0308ea2801f 0x5c00880010082 0x7600c802e801f 0x32409484d90fc9))))))) (q (q (q (q (q (q (w 0x17b2013c7ff01d2 0x9e0138ac9065a 0x32433c86ab0f19 0x9c44087f5065a) (w 0x139c0d3801d0502 0x2c01a87a10f56 0x7b42d880e520ea 0x164400283e10b5a)) (q (w 0x3c04380190022 0x255c25d91c8803b 0x4643a980c90dfe 0xf43ff84590a92) (w 0x13a013c28110ee 0xa04129807905b6 0x1e54017c32d0f42 0x69c3d08553004e))) (q (q (w 0x1fc20b879b0b22 0x9e0088019003a 0x9c440802f0fe9 0x6400885530b22) (w 0x1fc3cd81a7003a 0x3c4a00ecef920ea 0x3c243a082d90dfa 0x20e441684ed0a6e)) (q (w 0x4c0008827105e 0x8bc21a85bd0032 0x7482e8223045a 0x9e0078011002e) (w 0x20fc04d84ed0615 0xbe00088411096 0x1dac78486fd10c1 0x26ba01ec87703f6)))) (q (q (q (w 0x309c02987c10166 0x10479b886c8083 0xf7437a81090f1e 0xf419680af1802) (w 0x2fbc2a38027005e 0x1acc12e822d0f42 0x185c072843513f6 0x4c11785bd20ba)) (q (w 0x4400b82bb003a 0x39a00ec00f0032 0x2c0bf83e70b86 0x16ac8dd80550702) (w 0x25bc043907512d6 0x743cd81231dd6 0x4400b8019001e 0x17ac33c40278002))) (q (q (w 0x1d043c6842b0a6e 0x32435585f90e4e 0xa04196807905b6 0x215c13481da805f) (w 0x1e416d82df005e 0xbe19682810b22 0xbc01ed07512d5 0x48c01387a10422)) (q (w 0x154c3cd896f028e 0x4400c800f003a 0x9e00e8eeb0002 0x740138ef900f5) (w 0x15ec23d822e804f 0x5c00e8027005f 0x7600780190022 0x41d47a380390015))))) (q (q (q (q (w 0x9e1f0800503da 0x9c8b280210039 0x5c00880010026 0x22c010c01d0032) (w 0x3bac0c3803c804f 0x8400e8027028e 0x302c6828ea6804f 0x84013822f20ba)) (q (w 0x3c00c8011002e 0x9e048801c8043 0x2fbc7518f351e51 0x417430b89fb045a) (w 0x40138ef9045e 0x3c00c8011002e 0x24a00ec01d02f6 0x74775801d0042))) (q (q (w 0x5c007801d005e 0x7b2007c0190022 0x150401a816901b6 0x41f0821709c6) (w 0x13cc3808562803b 0x1d4c17c821509e2 0x20fc3f6809f08b2 0x154c2c880011096)) (q (w 0x3943d084170032 0xaec008800f003a 0x6643ec40218502 0x9e12980810f82) (w 0x11640cc80150f9d 0x2bc01387f30f6a 0x3943d080210056 0xaec008800f003a)))) (q (q (q (w 0x5683a879b0502 0x7400c8001012d 0x5415d8011001e 0x175c00d40218f36) (w 0x1e6c1408021044a 0x3943d08019002a 0xaec008800f003a 0x540538220802b)) (q (w 0x5c0088ca9001e 0x6e6aa8015801e 0x1374763802900c9 0x15940cf85a10b3e) (w 0x6bc030819b03c2 0xd540e6905d1b42 0xacc52e84990002 0x3b5c2a08b031e12))) (q (q (w 0x15ec007801917da 0x4400b80150036 0x7600082bb01b6 0x16c407182a920e9) (w 0x362c36a81e51b42 0x69c00e90650326 0x188c784854105b2 0x6c2bd8b0317da)) (q (w 0x6400882bb0002 0x5600a8017001e 0x6c2bd8bed0a81 0x64007801502f6) (w 0xe3a007c011002e 0x1641838745023e 0x73c0d2800b029a 0x152c5f4809505a6)))))) (q (q (q (q (q (w 0x5c6a8803b002b 0x6615d8011001e 0x6411385d71129 0x354404a879b002a) (w 0x1e5415d80170a96 0x38a00cc011001e 0x16042d8866b05b2 0xf6c043838f12fa)) (q (w 0x261c57c81af0c46 0xcb4169854b0f5a 0x47d44b781030246 0x3c00b8d510032) (w 0x6e00082bb0022 0x3fc09188911155 0x44b7801b005a 0xc3c15d80171aa2))) (q (q (w 0x3c3ca801923ea 0x6600c8eeb0022 0x5c6a88ef90029 0x6e00782bb0022) (w 0x6c77590750031 0xc1c0e3838e8033 0x173c0b5401b8012 0x11d40d6838d003b)) (q (w 0x6c0428e5f0526 0x354404a8be9002a 0x8e400c40158a96 0x375488b401ba0ea) (w 0x400d817320ea 0x44007801902f6 0xf9c09980728037 0x7640d4801c8043)))) (q (q (q (w 0x5441ed838f0b02 0x152c6a881030042 0xe340d690f6803b 0x21472f84750526) (w 0x240fe40218a96 0x262a58021000e 0x6c004801d01b5 0x400c8049002a)) (q (w 0xaec00880171aa2 0xf040194009801e 0x22ec04e863b071e 0x242bd87ad130e) (w 0x4400b800f0a96 0x1eac7d880098576 0x8140048e2e801f 0x5660981668023))) (q (q (w 0x2418485d90f51 0x191c58140178022 0x154400a81b3035e 0x15ec11580090576) (w 0x15ec4c2800f0022 0x5e0078011002e 0x156200cc009008d 0x3e402b401b9666)) (q (w 0x3c246be815b20d2 0x137a00ec57b0b6e 0x2346404021884a 0x862348020804f) (w 0x2c06f8c6d0b9a 0x1e842668005024e 0x2fbc2bd856701ca 0x4400b80090aa2))))) (q (q (q (q (w 0x33f2014c019001e 0x13b422c8dc10b32 0x1fac0648029105a 0x5c4198839105e) (w 0x350c0d880e50f42 0x242a885670722 0x3c00c80110af6 0x270c79d82348053)) (q (w 0x73452e84991b42 0x1a7457581091606 0x350c0d884e90dca 0x27ea015c57b0aa2) (w 0x94421740218042 0xb62bd8a9718d2 0x1400581290041 0x1fd43ff80530fe6))) (q (q (w 0x3943d080290056 0x15ec2b381a7004e 0x15446a1802d17de 0x3c00b80190022) (w 0x2ce2013c2bb0012 0x20e441787d309fa 0x1b540088019001e 0x1362014c001002e)) (q (w 0x22043ff87e50192 0x1e416c8f088057 0x1f3c27e8c26805b 0xa04015802d0fea) (w 0x401386d50052 0x4407287a1002e 0x9e0d38019001e 0x9c0198b3713f5)))) (q (q (q (w 0x9e00c800f0022 0x3c00c81d50021 0x38845444029802e 0x8c58181cd0c26) (w 0x41e4273802900be 0x429c83e8053184e 0x4013897b20fe 0x5c00780090576)) (q (w 0x24483a80110032 0x14f2011c0091c5e 0x2400b8445168e 0x8c00780190022) (w 0x15040e6801c804f 0x270a00ec55117de 0x226400e8e61039a 0x442bd8023004e))) (q (q (w 0x2400780170032 0x263cc80010576 0xd9c001400f9f4a 0xd9c00440038012) (w 0x5e77c800e8023 0x387c2a78115001d 0xadc0554019801e 0x841178413035e)) (q (w 0x309c27e87df0252 0x17744458845111e 0x159c0058bef0f36 0x4c002855115ee) (w 0x6421e857b22ce 0xc0048017001e 0x3e44067401d8002 0x863d0882f1c56)))))))) (q (q (q (q (w 0x8e425807d0495 0x8c3d890990f45 0x3943d08f4b0042 0x2400b8019087a) (w 0x7600e80010006 0x1e6c2ee828910e1 0x105c00089a08043 0x82a011c0170006)) (q (w 0x240018c2b07c2 0xc40014027802e 0x401380d48053 0x387c00e8023001e) (w 0x30bc5974023801e 0x187431d8c6d13f6 0x2c037828f08e6 0x82013d167000a))) (q (q (w 0x240138001087a 0x8c007801d027a 0x763ca80170006 0x2a5c2a88f8901b1) (w 0x400c90b11952 0x1114001800f0012 0x44a000c017003a 0x6bc2de8ddf075e)) (q (w 0x4dc01482f5181a 0xc007800922ce 0x3c70f8017088a 0x40198001003a) (w 0x5c00e84450006 0x411082390003 0x60078efd0022 0xe41f8e0b0f75)))) (q (q (q (w 0x2124420919d1095 0x3e14580008013 0x2008c1ff0001 0x23ac0004017840e) (w 0x7609a80008033 0x2010c12f0001 0xd7c00040238686 0xa68278000804f)) (q (w 0x2015c3630001 0xc84000402d863e 0xc61ab8000805f 0x2019c3190001) (w 0x319c00040398636 0xf660280008077 0x2020c31d0001 0x36b4000404799d6))) (q (q (w 0x13e58980008093 0x2029ce370001 0x380c0004055979a 0x17e7bf800080af) (w 0x2032c2e50001 0x446400040679aea 0x1be148800080db 0x2039d1a50001)) (q (w 0x481400040799002 0x1f650b800080f7 0x1382000d1270001 0x22da03fc50308ce) (w 0x8185c6 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1288072926284996630),(1,6937123884340047407489206716989462),(2,14698537099),(4,7140032177226853643078973828366365),(6,1062181873515685699593299025945),(7,12148170866),(8,15772000427),(9,623997044324491785664011559027),(10,76473745654668521614262319),(11,15771984011),(12,98415552807026),(13,309518863618569940569451634728),(14,14698111123),(15,14161666199),(16,14698127515),(17,16980091037),(18,131954280759343),(19,183),(20,46),(21,159),(22,1466539),(23,1466523),(24,193),(25,1548467),(26,1058466873409659014),(27,1139543212648259791),(28,1548459),(29,120410080436338),(30,139103993299117),(31,874053976508912225204654497830),(32,1139534965237260402),(33,76171514199764863582126195),(34,344405803104593280469449782231131922817056),(35,136904365744242),(36,120960977617053),(37,1080983764987543599),(38,1121528812058116210),(39,129207314825355),(40,8701750478396590071391828172013600),(41,139103388999794),(42,16980091048),(43,120960977551517),(44,1058472920454709362),(45,995415378846400626),(46,76473708761182573151199346),(47,129207784521867),(48,1121528813869957273),(50,1058466322848481437),(51,139103993348269),(53,7140032177226632345205983198953504),(54,132506923581613),(55,124259243548786),(56,16712007737),(57,139104395952301),(58,4594123668199524474959420227150868515209469984),(59,8670956117324985417866),(60,16107618358),(61,1058466873409642653),(62,120410953302163),(63,1013430326977052786),(64,299607786041963093164753674254),(65,2535600816706494325583344669671456),(71,66797763742179984220291104),(74,9298240006267967594703),(80,72846451641938078321229871),(82,8892389116449130242255),(91,129206643695786),(99,479156623139417778155876111317073861459982),(108,864788446778294319),(114,15503909071),(116,4766908537162942745316768503562271),(118,53174251895117464725847500555589107744),(121,1040451924875903126),(122,42041866001037801908814889798954762354),(123,4766908537161725260207902129643542),(131,96716463893623736394522639),(139,16108044335),(142,1040430481513177223),(149,7160203125073955357503323803738134),(156,864792845160382511),(158,9187564045425672339503),(159,123709286916303),(160,1139543212646965297),(162,1042382087327481035551121268758),(165,1121528813870399535),(167,792358098593123057195991621664),(169,626472622171607642006491906256),(170,8523413684433464639535),(171,5132031531366104849971841668333682),(172,9335110970919221911666),(185,1058472921126355058),(196,9298086840439994327101),(198,8671010155020405497970),(204,123708950945945),(218,8523413693780991590447),(226,1121520566727778418),(233,1080987620257710127),(236,71032952232041246001872943),(243,3568463638731180204319252985784975656311185440),(251,76473708761182573486997692),(257,195611453197918226425913270294),(260,7140004938915411448747889822990368),(263,136354877866031),(270,614090802672497231485666066463),(271,8670938105125566800014),(277,139104395567159),(281,66801010747491558844711046),(290,5801351044659167882822575827714079),(303,1819489987075645487),(315,26599578134303431016497166),(331,1085473073916026911),(334,1067469673812541582),(342,1013430326641557661),(346,1884366),(377,96723215973969593341706272),(379,4178651795082777512440015679045646),(457,3579060206902842753046),(512,5030631855493097532009655514169375),(518,160949132097927575430135726094),(522,963870386419859479),(549,9335137998015014060238),(550,1121514519010885746),(551,9150643533480057020530),(555,1013423728498032673),(561,118211795902578),(563,120410819158130),(566,120410953375858),(590,1139547610761625714),(621,12987642858157554401312),(659,7933045807684426907800),(660,120410952876146),(671,1058472920454586482),(677,129208120270962),(729,9298276029016866521177),(765,76473450479741743960539250),(777,134705409843314),(783,2150160748464657939917601346150427),(784,124258908258418),(797,136905641074802),(810,9298276030116244635762),(817,23112760260770772661238221772779503024629979996192),(831,2398324453952576544793),(838,1966314),(845,3449143),(858,3383583),(861,128105185640615),(879,3383607),(888,69955653855569445169670854628402978838),(898,1085496717980950733),(926,3514721),(946,3416435),(963,3416445),(987,1116998272919207993),(1068,9298276019114752237646),(1100,15705161775),(1113,3449209),(1117,1058473471284658290),(1139,123158188507169),(1152,725165861937872960),(1154,1139543212648366288),(1162,132506252337312),(1163,9298276029017134923869),(1172,11806461178467179749408),(1178,225331384312115152915699851293),(1189,2629943),(1190,1445686270402805782),(1194,3449175),(1195,27808651527870649867649046),(1199,7896026205551691227270),(1203,9150593972441799458873),(1209,623997044324473768516387455091),(1214,1062978720179241074),(1215,3416411),(1219,9187577556224219463794),(1229,113262583087151),(1230,19647110820264355939139598),(1236,9150670557827942449320),(1237,9150404801458388541468),(1247,1445719259778662482),(1253,37783211921949166198521888),(1275,1116976274834137143),(1277,132505379938511),(1280,1058466322848465038),(1287,1139544862318485724),(1304,9150512907648506642489),(1321,9150670557827942711496),(1323,968389382498762887),(1330,1085491219147604166),(1335,124259109585010),(1336,1017933926604423282),(1350,11806479192865420607517),(1382,139104932405362),(1401,136904701657257),(1404,9187537018878160076914),(1406,71032952232058840738758770),(1409,136905574195431),(1425,8670983144970466771151),(1431,1121528814205984976),(1449,1666466567536140370),(1467,1139543212648267957),(1486,1139534962686836850),(1496,127008761258150),(1499,9335137998014275797193),(1503,118207768879242),(1516,1040455768535589002),(1521,1058466323184050376),(1522,1085496717980852429),(1524,1121523315976560841),(1527,9298280541963484373107),(1528,284753715308100461477128036381),(1552,1139547607003398258),(1557,75264524660120517112094834),(1563,9187537021627811831922),(1571,986399382491603098),(1572,10551929453568162258958),(1604,105563720712225),(1606,9335169526510470668403),(1607,136904701190297),(1615,27808651550416138681237526),(1638,1824007878944710662),(1655,10551947455322220896270),(1656,1040448076048335047),(1662,616564261504849560192244039702),(1666,1008921229322182856),(1668,19647073926779507122053142),(1687,128107534688406),(1695,8486511180284925698087),(1704,9335174026812368273522),(1705,129207784546474),(1706,1966286),(1707,113260301246479),(1712,12987070831177165439005),(1713,2398324453952106733582),(1718,1058472919313989746),(1719,1058473471284396146),(1744,1121528814205984944),(1755,1058466322848104590),(1757,1121524415823773900),(1759,1058466322915647630),(1765,8892344068353730928655),(1777,132506251927705),(1798,136903225057464),(1806,126456051392551),(1807,15705358383),(1815,1916975),(1818,11437373169657520111647),(1822,9335137993614417010803),(1829,1139528917520367730),(1839,8338910223695174844530),(1862,136905372786805),(1893,123159127523375),(1897,7018189138991282721664266175774751),(1899,9298280541963484291187),(1901,10551893420373096783894),(1904,8707921672962383143112),(1916,1966127),(1918,1687599),(1921,126457663193152),(1924,136905372786872),(1926,215421213946507966182341214239),(1927,299610809168213914324107051039),(1929,792352958149339777467081490464),(1941,136901345615986),(1944,9150512902143969075257),(1954,9335110971468507898056),(1959,117651435413527),(1965,1884207),(1967,8855446079355061403737),(1972,9298275991627162722397),(1994,1099007517198532722),(2028,1966310),(2031,9150593986731289845789),(2053,126456722620463),(2086,1040445326731919498),(2094,9187564045425672847533),(2155,9298194926832661831741),(2165,1139543212648169641),(2171,623994324019996184319509495980),(2172,26297162157928485549760526),(2187,105563720744993),(2203,9150449851754554531870),(2209,9298140911124588765262),(2236,16108011567),(2255,1058466322847948881),(2265,1085494517682487497),(2278,1085491219147604110),(2279,856729466342246424166632407071),(2292,9150593986729276547159),(2309,139104932995279)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2574519 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0xa2042c0310f39 0xef400d40879eb6 0x1dd4494865d0cbe 0x136a00dc2e30dea) (w 0xb0a044c4351b96 0x2e41708d63047e 0x2360ee83768117 0xa200dc6250035)) (q (w 0x1bd407640919c5e 0x24e0b285e30d6a 0x198a04bcc8d01e5 0x1ad467787d70046) (w 0x216c076884f0dea 0x1e8404b85e30062 0xc404980b50192 0xc4014899b0052))) (q (q (w 0x26740a083728047 0x1e5401180868127 0x8e0148d570122 0x38341c78039016d) (w 0x36409c86451c7a 0x3684597857b0cca 0x8ac2dc8023002a 0x21c04880310052)) (q (w 0x3be401440159aaa 0x25e00a920b0047 0x26600a80e5010d 0x25c00a821d0051) (w 0x3f7a04dc0850f2a 0xe444ab83cf14ca 0x1f8c87c810d126a 0x53c43a81e708b2)))) (q (q (q (w 0xc462486b50dea 0x252c179409d8192 0x27dc12382410586 0xb8c4a6814e813f) (w 0xdc04e82470f5e 0x1e8406480850136 0x1e5400a80970132 0x1e6404380910052)) (q (w 0x41741168f12802b 0x18416c80110b7a 0x1bd404587bd0cd6 0x15ec35c86b50d36) (w 0x2d4021408b8bc6 0x10e014808b02ca 0x12416c8a8d0fad 0x21745f78ed71e12))) (q (q (w 0x1164746860a8093 0x1bd42f18049109e 0x151c35b86b50eca 0x10c3d089731892) (w 0x10e01480311336 0xbdc35a82610035 0x1972024c36d02ca 0x22cc37a801b011a)) (q (w 0x23a00dc6b90d6a 0xf6c62384e30312 0x22e42e80f30712 0x97c22889bf06ed) (w 0x13b44e583370962 0x1d246f1854910a2 0x213c6778ccd0fae 0x16442a980290116))))) (q (q (q (q (w 0x58c084885910ba 0x3143de801b1e9e 0x216c02480b50172 0x178c42e8f3110b2) (w 0x154c0148043010a 0x35542f38015010e 0x22640148d570f2a 0x74826401b8052)) (q (w 0x14da00ecdb71402 0x12e44ab84cf0c3e 0x27c3ce404389da 0x21c072801a8093) (w 0x52c5a98b02810b 0x1c4206408b88b2 0x15ec009808b107e 0x1adc3b280c90052))) (q (q (w 0x51444b40719892 0x8ca045c84b0b66 0x27ec4af80350342 0x28046df8db7074a) (w 0xd61f091b300ca 0x1d2004c0090fa9 0xcf425d80758972 0x259c4d580c71ed2)) (q (w 0x22c004840d05c6 0xf8405291b300ca 0x1cdc35c80c90052 0x1e840388c490d6a) (w 0x21044b3840c8013 0x116487c83b50086 0x1cdc4bf808b23d2 0x32437886b70d6a)))) (q (q (q (w 0x10e3d08c490d72 0x212c44b82e30819 0xc4808ed280cb 0x473a001c83f1092) (w 0x27dc43a819908b2 0x194001840d05c6 0x24021852f122a 0x1ae44bf895500e2)) (q (w 0x1e840648c490d6e 0x164420b8029010a 0x21c00a801b0046 0x1b42a38cfc8007) (w 0x1e8c22c879100c2 0x15ec009879d0cfe 0x122004c7a10192 0x21c01480a5006a))) (q (q (w 0x4e04280630036 0x212c4408f0f112d 0x21040418848806b 0x3c3c43a4043907e) (w 0xe4464f404990da 0x2242178431079e 0x3c32030c0630256 0x1164030891705c6)) (q (w 0x105c01a80430092 0x2fc43c940358192 0x1e7404f81990f46 0x4c01a91cd079e) (w 0x2143d080c90012 0xc03182470482 0x6c01185910052 0x14da001c087002a)))))) (q (q (q (q (q (w 0x3dc7b4800b233e 0x1400e4009800a 0x38bc01880028027 0x9c3cc87950052) (w 0x561f2805e8007 0xc400182971aa9 0xc447380028037 0xc22b801a803b)) (q (w 0xac3ca8031003a 0x6e1f0807c8007 0x43ac5db8d050b59 0x1a240d786130072) (w 0x16c5bb8073141e 0xc2dc80f50896 0x1ad437a8092803b 0x55a011cedb00d2))) (q (q (w 0x152c0b9804102b2 0x15fc57e40358006 0x1954227838b035e 0x2f8a01cc54b00da) (w 0x2bcc0ec8af90b02 0x10e77e80288083 0x6bc1c4858315f9 0x152c023801121ee)) (q (w 0x2ec408e81548023 0x29bc0338f450736 0x9c014854b173a 0xe940c640478006) (w 0x540338019035e 0xc2a5804700a6 0x54c00f8d2e808f 0x7e2dc8a53120a)))) (q (q (q (w 0x27ec0fb80331c95 0xc905801f0886 0x1143fe401f808e 0xce2dc87e90fea) (w 0x10c01480471eb5 0x39402140458122 0x14e2a580948093 0xc02180450d1a)) (q (w 0x16e2eb8820808b 0x3420686fb020d 0x1f247af887305c2 0x1e7402d85d70096) (w 0x1054014879502e6 0xc0138049008a 0x38ba006c029022e 0x340018029027a))) (q (q (w 0x1162368a56801b 0xf84615803b00ed 0x45e2024c003000a 0xa2025c029001a) (w 0x113202dc00d2016 0x103202fc4630a4e 0x87c05c82e100c6 0x1e5470f881d0f8a)) (q (w 0xa402f89fb0bc2 0x340018043004e 0x3422025c05b0096 0x17e2068241048e) (w 0xa42f087c505c2 0x1e6401384150f2a 0x9c006805b0096 0x4c01d8bd8801b))))) (q (q (q (q (w 0x14001854b07c2 0x5545378cf08027 0xc01380290032 0x35b400786ba8033) (w 0x1c1d28e5f1176 0x1b45f280078032 0x1f1c02f881e801f 0x5400740198bba)) (q (w 0x105400c854b0026 0xa42eb840101ca 0x10c013800d0f6e 0x3e3ca80030f3a) (w 0xf8400d80450015 0x17a009c003000a 0x178440e87c50172 0x3c3ce87b70052))) (q (q (w 0x32243ca8027001a 0x1cdc004400d8056 0x32004c0210d6a 0x714020400d8062) (w 0xc2a580270052 0x29c40178a6e801f 0x6e0238d548033 0x6c017c0531aa9)) (q (w 0x2841c7401b8006 0x152c00c80290e0a 0x9c00d80198006 0x1542e0849c8037) (w 0xc7958acd1842 0x13c5df4041801a 0xc006846d0a52 0x11600d8fd88087)))) (q (q (q (w 0x2a32025c51100f5 0x435c27e8d6100ea 0x1cdc2ef88890fba 0xe4c00086b50dea) (w 0x1243cf80c90052 0x1e7a000c0430f42 0x13416c8e1d0406 0x12400180290096)) (q (w 0x13602187a10192 0x3c0c02680011d95 0x1043ca80490052 0x1e6400d8027008a) (w 0x6c15a4001804e 0x3a400482448037 0x32400183e10076 0x4c3d080370f4a))) (q (q (w 0x4022801b0f2a 0xe2000c0270f32 0xc3ca827708a2 0xf7c57c40098f42) (w 0x1bc647838f0016 0x152c0068c370a7e 0x36ec0ec40138006 0xa40088af31aa6)) (q (w 0x152c4c3863b0026 0x1e2008c0031aa2 0xe44310845121f2 0xa74216802d00c6) (w 0xe3c202840b1aa6 0x1e840088be91dc2 0x152c4c3863b0026 0x45e400180010f2a))))))) (q (q (q (q (q (w 0x9401440118052 0x6e2f188148027 0x3552012c5d70051 0xa400980250802) (w 0x4601387950022 0x4e00180470bf5 0xa400080112016 0x1041078028804b)) (q (w 0x144428402d8026 0xb8c0a780230df6 0xb43cc85b90192 0x4c014801d0f42) (w 0x82469f40238082 0x1bec36f873d1c6a 0x16e4171814f0dea 0x7c3d087af0f32))) (q (q (w 0x4c01480250046 0x8e00880410002 0xcc3d0801f0039 0x4c01187ed226e) (w 0x4e00880010082 0x21c001813d0051 0x450c339401d8022 0x1e1c2f1885110ba)) (q (w 0x35bc0d882c50dc2 0x6bc13d85b10afe 0x113c310897d0c46 0x2c25580171f2a) (w 0x14fc03780b502aa 0x152c036802900b2 0x91c01f400b8006 0x216c25e806b0012)))) (q (q (q (w 0x3242f188511462 0x4014800b0f42 0x152c00e80130022 0x26014801b0006) (w 0x6d45f28015000d 0xa42a5806d0012 0x21c00880010006 0x5ca000c0270f2a)) (q (w 0x40438003001e 0x260238034800f 0x16e402e80d91351 0x3f6400480030052) (w 0x4283803d0012 0x640174009800e 0x2c8a004c0090006 0x2043d7400b88ce))) (q (q (w 0xa46ab87a70372 0x4fc03b400f8f32 0xf84002803b0016 0x1e7402187a1001e) (w 0x1c00080030012 0xc0b98086800b 0x9c3ca8001000a 0xad2002c8e70003)) (q (w 0xab41e383c11176 0x15c03f83e1071e 0x5ec28480210096 0xc0009117000a) (w 0x146f1802903a6 0x340018001222e 0x18802b0122 0x0))))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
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
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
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
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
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
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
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
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h8 h55 h59 h61 h72 h95 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3898 u8 8) u72 72)
  have u81 := (R (R Z3899 u8 8) u72 72)
  have u33 := (R (R Z3904 u8 8) u72 72)
  have u97 := (R (R Z3905 u8 8) u72 72)
  have u50 := (R (R Z3910 u8 8) u72 72)
  have u114 := (R (R Z3911 u8 8) u72 72)
  have good : Claims4 f s2574519 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4017,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1059,(R u98 Z1932 98),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨(R u1 Z408 1),Z4140,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1248,(R u34 Z2122 34),Z3223⟩,⟨(R Z614 u108 108),Z1438,Z2354,Z3632⟩,⟨Z781,Z1649,Z2681,Z3866⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4046,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z1095 18),(R u55 Z1977 55),(R (R Z2964 u123 123) u125 125)⟩,⟨(R u65 Z450 65),(R u18 Z1302 18),(R (R Z2191 u47 47) u59 59),Z3341⟩,⟨Z645,(R u95 Z1485 95),Z2375,Z3718⟩,⟨(R Z827 u72 72),Z1789,Z2733,(R (R Z3907 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4070,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u55 Z1139 55),Z2042,Z2998⟩,⟨Z525,(R (R Z1364 u31 31) u59 59),Z2231,Z3489⟩,⟨Z670,Z1535,(R (R (R Z2484 u108 108) u111 111) u128 128),Z3764⟩,⟨Z952,(R u98 Z1826 98),Z2788,Z3930⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u72 72),Z4115,(R (R Z296 u66 66) u72 72),(R (R Z296 u66 66) u72 72)⟩,Z1187,Z2091,(R (R Z3096 u59 59) u64 64)⟩,⟨Z556,Z1400,(R (R Z2325 u111 111) u125 125),Z3574⟩,⟨(R (R Z747 u31 31) u47 47),(R u127 (R u95 Z1594 95) 127),Z2624,Z3824⟩,⟨(R u82 Z998 82),Z1892,(R u63 (R u55 Z2824 55) 63),Z3957⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4028,(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z1070 u81 81),(R u98 Z1942 98),Z2922⟩,⟨⟨(R u1 Z420 1),Z4157,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1265,(R u34 Z2132 34),(R (R Z3227 u125 125) u128 128)⟩,⟨Z618,Z1442,Z2359,Z3639⟩,⟨Z789,(R u98 Z1735 98),Z2692,Z3875⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4053,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1109 82),Z1991,Z2969⟩,⟨Z486,(R u82 Z1319 82),(R (R Z2196 u47 47) u59 59),Z3432⟩,⟨Z651,Z1502,Z2379,Z3733⟩,⟨(R u82 Z906 82),(R Z1793 u97 97),(R (R Z2748 u119 119) u125 125),(R (R Z3913 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4077,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1156,Z2054,Z3007⟩,⟨Z531,Z1369,Z2241,Z3496⟩,⟨Z695,Z1540,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3773⟩,⟨Z963,(R u98 Z1838 98),Z2795,Z3936⟩⟩,⟨⟨⟨Z320,Z4122,Z320,Z320⟩,(R Z1205 u8 8),Z2097,(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,⟨Z561,Z1407,Z2330,Z3589⟩,⟨(R u95 Z753 95),(R u127 (R u95 Z1599 95) 127),(R (R Z2642 u119 119) u123 123),Z3840⟩,⟨(R u82 Z1009 82),(R Z1899 u97 97),(R u55 Z2860 55),Z3964⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4034,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1076,(R u98 Z1949 98),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R u1 Z426 1),Z4162,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1280,(R u98 Z2151 98),Z3323⟩,⟨Z630,(R (R Z1469 u31 31) u61 61),Z2364,Z3651⟩,⟨Z804,Z1746,Z2700,(R (R Z3895 u8 8) u72 72)⟩⟩,⟨⟨⟨Z187,Z4059,Z187,Z187⟩,(R u82 Z1119 82),(R (R Z2009 u111 111) u119 119),Z2978⟩,⟨(R Z509 u66 66),(R u82 Z1328 82),(R (R (R Z2219 u108 108) u111 111) u123 123),Z3452⟩,⟨Z657,Z1508,Z2446,Z3741⟩,⟨Z917,Z1799,Z2753,(R (R Z3917 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4105,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1161,Z2064,(R Z3015 u114 114)⟩,⟨Z542,(R u95 Z1379 95),(R (R Z2299 u47 47) u61 61),Z3506⟩,⟨Z718,Z1546,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3800⟩,⟨Z970,Z1866,(R u63 (R u55 Z2808 55) 63),Z3944⟩⟩,⟨⟨⟨Z344,Z4128,Z344,Z344⟩,Z1223,Z2106,Z3196⟩,⟨Z565,Z1424,Z2335,Z3596⟩,⟨Z761,(R (R Z1628 u31 31) u64 64),Z2647,Z3849⟩,⟨Z1021,Z1905,(R u55 Z2866 55),Z3970⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4040,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z1087 18),(R u55 Z1961 55),(R (R Z2959 u123 123) u125 125)⟩,⟨(R u65 Z443 65),(R Z1287 u81 81),(R u98 Z2163 98),Z3328⟩,⟨Z634,(R u95 Z1474 95),Z2369,Z3697⟩,⟨Z816,Z1777,(R u55 Z2712 55),(R (R Z3901 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4064,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1129,Z2016,Z2992⟩,⟨Z518,Z1337,Z2224,Z3463⟩,⟨Z665,Z1514,(R (R Z2460 u47 47) u64 64),Z3759⟩,⟨Z935,(R u34 Z1811 34),Z2781,Z3924⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4111,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u95 Z1172 95),Z2076,Z3087⟩,⟨Z547,Z1394,Z2309,Z3553⟩,⟨Z722,(R u127 (R u95 Z1586 95) 127),Z2604,Z3817⟩,⟨(R u18 Z981 18),Z1882,(R u63 (R u55 Z2817 55) 63),Z3951⟩⟩,⟨⟨⟨(R Z348 u72 72),Z4135,(R Z348 u72 72),(R Z348 u72 72)⟩,(R Z1234 u72 72),(R Z2115 u97 97),(R (R Z3201 u61 61) u64 64)⟩,⟨Z597,Z1432,Z2342,Z3616⟩,⟨(R Z772 u111 111),(R u95 Z1633 95),(R Z2670 u50 50),Z3860⟩,⟨Z1043,(R u34 Z1916 34),Z2901,Z3976⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4018,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z1064,(R u98 Z1936 98),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨(R u1 Z411 1),Z4153,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1251,(R u34 Z2125 34),(R (R Z3224 u125 125) u128 128)⟩,⟨(R Z615 u108 108),Z1439,Z2356,Z3633⟩,⟨Z783,(R Z1658 u128 128),Z2682,Z3868⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4048,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1103 82),(R Z1980 u47 47),Z2965⟩,⟨(R u65 Z452 65),(R u18 Z1303 18),(R Z2192 u47 47),Z3385⟩,⟨Z646,(R Z1498 u125 125),Z2376,Z3719⟩,⟨(R Z828 u72 72),Z1790,Z2736,(R (R Z3908 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4073,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u55 Z1142 55),Z2043,Z3001⟩,⟨Z528,(R (R Z1366 u31 31) u59 59),Z2233,Z3491⟩,⟨Z671,Z1536,(R (R Z2485 u111 111) u128 128),Z3765⟩,⟨Z953,(R u98 Z1828 98),Z2789,Z3931⟩⟩,⟨⟨⟨Z300,Z4118,Z300,Z300⟩,Z1191,Z2093,Z3112⟩,⟨Z558,Z1401,(R (R Z2326 u111 111) u125 125),Z3575⟩,⟨(R (R Z748 u31 31) u47 47),(R u127 (R u95 Z1595 95) 127),Z2630,Z3833⟩,⟨(R u82 Z1000 82),Z1893,(R u63 (R u55 Z2826 55) 63),Z3959⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4029,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R Z1071 u81 81),(R u98 Z1943 98),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R u1 Z421 1),Z4158,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1268,(R u34 Z2135 34),Z3317⟩,⟨Z621,Z1447,Z2361,Z3641⟩,⟨Z790,(R u98 Z1736 98),(R Z2696 u114 114),Z3876⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4054,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1113 82),Z1997,Z2971⟩,⟨Z491,(R u82 Z1322 82),Z2211,Z3437⟩,⟨Z652,Z1503,Z2380,Z3735⟩,⟨(R u82 Z907 82),(R Z1794 u97 97),(R Z2749 u119 119),(R (R Z3914 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4078,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u95 Z1157 95),(R Z2059 u72 72),Z3010⟩,⟨Z532,Z1370,Z2242,Z3498⟩,⟨Z700,Z1541,Z2525,Z3774⟩,⟨(R Z964 u81 81),(R u98 Z1841 98),(R Z2802 u114 114),Z3938⟩⟩,⟨⟨⟨(R Z323 u8 8),Z4123,(R Z323 u8 8),(R Z323 u8 8)⟩,Z1212,Z2100,(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨Z562,Z1412,Z2331,Z3591⟩,⟨Z755,(R u95 Z1600 95),(R Z2643 u119 119),Z3841⟩,⟨(R u82 Z1010 82),(R Z1900 u97 97),(R u55 Z2862 55),Z3965⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4035,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z1077 18),(R u98 Z1950 98),Z2946⟩,⟨⟨(R u65 Z434 65),Z4163,(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1282 u81 81),(R u98 Z2152 98),Z3324⟩,⟨Z631,(R (R Z1470 u31 31) u61 61),Z2365,Z3661⟩,⟨Z807,Z1751,(R u55 Z2703 55),(R (R Z3896 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u72 72),Z4060,(R (R Z188 u66 66) u72 72),(R (R Z188 u66 66) u72 72)⟩,(R u82 Z1120 82),(R (R Z2010 u111 111) u119 119),(R Z2989 u50 50)⟩,⟨(R Z510 u66 66),(R u82 Z1329 82),(R (R Z2220 u108 108) u123 123),Z3456⟩,⟨Z659,Z1509,(R (R Z2456 u47 47) u64 64),Z3745⟩,⟨Z922,(R u34 Z1800 34),Z2755,Z3918⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4108,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u95 Z1163 95),Z2065,(R Z3016 u114 114)⟩,⟨Z543,Z1381,(R (R Z2300 u47 47) u61 61),Z3521⟩,⟨Z719,Z1547,Z2594,Z3810⟩,⟨(R u18 Z971 18),(R Z1875 u33 33),(R u63 (R u55 Z2811 55) 63),Z3945⟩⟩,⟨⟨⟨Z345,Z4129,Z345,Z345⟩,Z1226,Z2109,(R (R Z3198 u61 61) u64 64)⟩,⟨Z588,Z1427,Z2337,Z3613⟩,⟨(R u95 Z762 95),(R (R Z1629 u31 31) u64 64),Z2652,Z3854⟩,⟨Z1023,(R u34 Z1906 34),(R u55 Z2869 55),Z3971⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4041,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z1088 18),(R u55 Z1964 55),(R (R Z2960 u123 123) u125 125)⟩,⟨(R u65 Z446 65),Z1288,(R Z2166 u108 108),Z3333⟩,⟨Z637,(R u95 Z1475 95),Z2370,Z3703⟩,⟨Z819,Z1778,(R u55 Z2713 55),(R (R Z3902 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4067,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1130,Z2019,Z2994⟩,⟨Z519,Z1341,Z2228,Z3465⟩,⟨Z666,Z1515,Z2476,Z3760⟩,⟨Z937,(R u34 Z1812 34),Z2782,Z3925⟩⟩,⟨⟨⟨Z244,Z4112,Z244,Z244⟩,(R Z1178 u119 119),Z2080,(R (R Z3092 u59 59) u64 64)⟩,⟨Z548,Z1395,Z2320,Z3559⟩,⟨Z723,(R u127 (R u95 Z1588 95) 127),(R u55 Z2606 55),Z3820⟩,⟨(R u18 Z982 18),Z1886,(R u63 (R u55 Z2820 55) 63),Z3952⟩⟩,⟨⟨⟨(R Z350 u72 72),Z4136,(R Z350 u72 72),(R Z350 u72 72)⟩,Z1235,(R Z2116 u97 97),Z3220⟩,⟨Z608,Z1433,Z2343,Z3618⟩,⟨Z777,(R u95 Z1635 95),Z2678,Z3861⟩,⟨(R Z1046 u17 17),(R u34 Z1917 34),Z2904,Z3977⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4019,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1065,(R u98 Z1937 98),(R Z2911 u128 128)⟩,⟨⟨(R u1 Z414 1),Z4154,(R u1 Z414 1),(R u1 Z414 1)⟩,(R Z1259 u17 17),(R u34 Z2128 34),(R (R Z3225 u125 125) u128 128)⟩,⟨(R Z616 u108 108),Z1440,Z2357,Z3635⟩,⟨Z784,(R u34 Z1719 34),Z2690,Z3873⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4049,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1107 82),Z1985,Z2966⟩,⟨Z455,(R u18 Z1305 18),(R (R Z2193 u47 47) u59 59),Z3412⟩,⟨Z648,Z1500,Z2377,Z3722⟩,⟨(R u18 Z894 18),Z1791,Z2745,(R (R Z3909 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4074,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u55 Z1145 55),Z2045,Z3003⟩,⟨Z529,(R (R Z1367 u31 31) u59 59),Z2235,Z3493⟩,⟨Z678,Z1538,(R (R (R Z2486 u108 108) u111 111) u128 128),Z3767⟩,⟨Z961,(R u98 Z1829 98),Z2793,Z3934⟩⟩,⟨⟨⟨Z315,Z4119,Z315,Z315⟩,Z1197,Z2094,(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨Z559,Z1403,(R (R Z2328 u111 111) u125 125),Z3578⟩,⟨(R (R Z749 u31 31) u47 47),(R u127 (R u95 Z1597 95) 127),Z2636,Z3835⟩,⟨(R u82 Z1007 82),Z1894,(R u55 Z2829 55),Z3960⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4030,(R u1 Z89 1),(R u1 Z89 1)⟩,(R Z1072 u81 81),(R u98 Z1944 98),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R u1 Z423 1),Z4160,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1271,(R u34 Z2137 34),Z3318⟩,⟨Z622,Z1452,Z2362,Z3644⟩,⟨Z793,(R u98 Z1739 98),(R Z2697 u114 114),Z3879⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4055,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1114 82),(R (R Z2005 u111 111) u119 119),Z2972⟩,⟨Z497,(R u82 Z1323 82),(R (R (R Z2217 u108 108) u111 111) u123 123),Z3439⟩,⟨Z653,Z1504,Z2381,Z3737⟩,⟨(R u82 Z910 82),(R Z1795 u97 97),(R (R Z2750 u119 119) u125 125),(R (R Z3915 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4103,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1158,(R Z2060 u72 72),(R Z3012 u114 114)⟩,⟨Z539,(R u95 Z1372 95),Z2276,Z3500⟩,⟨Z703,Z1542,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3794⟩,⟨(R Z967 u81 81),(R Z1850 u108 108),(R Z2804 u114 114),Z3939⟩⟩,⟨⟨⟨Z341,Z4124,Z341,Z341⟩,Z1215,Z2102,(R (R Z3123 u108 108) u128 128)⟩,⟨Z563,Z1413,Z2332,Z3593⟩,⟨(R u95 Z756 95),Z1606,(R (R Z2645 u119 119) u123 123),Z3847⟩,⟨(R u82 Z1011 82),(R Z1901 u97 97),(R u55 Z2863 55),Z3966⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4038,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z1081 18),Z1955,Z2948⟩,⟨⟨(R u65 Z437 65),Z4164,(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1283 u81 81),(R u98 Z2160 98),Z3325⟩,⟨Z632,(R (R Z1471 u31 31) u61 61),Z2367,Z3670⟩,⟨Z810,Z1753,(R u55 Z2704 55),(R (R Z3897 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u72 72),Z4061,(R (R Z190 u66 66) u72 72),(R (R Z190 u66 66) u72 72)⟩,(R u82 Z1121 82),Z2011,(R Z2990 u50 50)⟩,⟨Z512,(R u82 Z1331 82),(R (R (R Z2221 u108 108) u111 111) u123 123),Z3460⟩,⟨Z663,Z1510,(R (R Z2458 u47 47) u64 64),Z3756⟩,⟨Z926,(R u34 Z1801 34),Z2773,Z3919⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4109,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u95 Z1166 95),Z2067,(R Z3017 u114 114)⟩,⟨Z545,(R u95 Z1384 95),(R (R Z2302 u47 47) u61 61),Z3525⟩,⟨Z720,Z1548,(R u55 Z2600 55),Z3813⟩,⟨(R u18 Z972 18),Z1880,(R u63 (R u55 Z2814 55) 63),Z3946⟩⟩,⟨⟨⟨Z346,Z4131,Z346,Z346⟩,(R Z1229 u72 72),(R Z2112 u97 97),(R (R Z3199 u61 61) u64 64)⟩,⟨Z590,Z1429,Z2339,Z3614⟩,⟨(R u95 Z764 95),(R (R Z1630 u31 31) u64 64),Z2655,Z3858⟩,⟨Z1025,(R u34 Z1910 34),Z2897,Z3972⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4044,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z1089 18),(R u55 Z1968 55),(R (R Z2961 u123 123) u125 125)⟩,⟨(R u65 Z447 65),(R u18 Z1293 18),Z2170,Z3337⟩,⟨Z638,Z1479,Z2371,Z3706⟩,⟨Z822,Z1780,(R u55 Z2716 55),(R (R Z3903 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4068,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u55 Z1133 55),Z2039,Z2995⟩,⟨Z522,Z1344,Z2229,Z3467⟩,⟨Z667,Z1516,(R (R (R Z2482 u108 108) u111 111) u128 128),Z3762⟩,⟨(R Z940 u17 17),(R u34 Z1813 34),Z2783,Z3928⟩⟩,⟨⟨⟨Z281,Z4113,Z281,Z281⟩,Z1182,(R Z2086 u33 33),(R (R Z3093 u59 59) u64 64)⟩,⟨Z551,Z1398,(R (R Z2323 u111 111) u125 125),Z3560⟩,⟨Z724,(R u127 (R u95 Z1589 95) 127),(R u55 Z2613 55),Z3821⟩,⟨(R u18 Z983 18),Z1887,(R u63 (R u55 Z2821 55) 63),Z3955⟩⟩,⟨⟨⟨(R Z351 u72 72),Z4137,(R Z351 u72 72),(R Z351 u72 72)⟩,Z1242,Z2117,Z3221⟩,⟨Z612,Z1436,Z2345,Z3619⟩,⟨Z778,(R u95 Z1637 95),Z2679,Z3863⟩,⟨Z1053,(R u34 Z1918 34),(R (R Z2906 u119 119) u128 128),Z3979⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4025,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1069,(R u98 Z1938 98),Z2912⟩,⟨⟨(R u1 Z417 1),Z4156,(R u1 Z417 1),(R u1 Z417 1)⟩,(R Z1260 u17 17),(R u34 Z2131 34),(R (R Z3226 u125 125) u128 128)⟩,⟨(R Z617 u108 108),Z1441,Z2358,Z3637⟩,⟨Z787,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2691,Z3874⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4050,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1108 82),Z1988,Z2968⟩,⟨(R Z484 u2 2),(R u82 Z1316 82),(R (R Z2195 u47 47) u59 59),Z3417⟩,⟨Z650,Z1501,Z2378,Z3724⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1792,(R (R Z2747 u119 119) u125 125),(R (R Z3912 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4075,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u55 Z1148 55),Z2051,Z3004⟩,⟨Z530,(R u95 Z1368 95),Z2240,Z3495⟩,⟨Z694,Z1539,Z2488,Z3769⟩,⟨Z962,(R u98 Z1837 98),Z2794,Z3935⟩⟩,⟨⟨⟨Z318,Z4120,Z318,Z318⟩,Z1200,Z2096,(R (R Z3119 u123 123) u128 128)⟩,⟨Z560,Z1404,Z2329,Z3579⟩,⟨(R (R Z750 u31 31) u47 47),(R u127 (R u95 Z1598 95) 127),(R (R Z2641 u119 119) u123 123),Z3837⟩,⟨(R u82 Z1008 82),Z1898,Z2859,Z3963⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4032,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1074 u81 81),(R u98 Z1948 98),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R u1 Z424 1),Z4161,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1277,(R u98 Z2148 98),Z3321⟩,⟨Z628,Z1453,Z2363,Z3649⟩,⟨Z796,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2699 u114 114),Z3881⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4056,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1115 82),(R (R Z2008 u111 111) u119 119),Z2977⟩,⟨Z498,(R u82 Z1325 82),(R (R Z2218 u108 108) u111 111),Z3445⟩,⟨Z654,Z1507,Z2435,Z3739⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R Z1796 u97 97),(R (R Z2752 u119 119) u125 125),(R (R Z3916 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4104,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u95 Z1160 95),(R Z2063 u72 72),(R Z3013 u114 114)⟩,⟨Z541,(R u95 Z1378 95),(R (R Z2297 u47 47) u61 61),Z3505⟩,⟨Z716,Z1545,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3799⟩,⟨(R Z969 u81 81),Z1852,(R Z2805 u114 114),Z3940⟩⟩,⟨⟨⟨Z342,Z4127,Z342,Z342⟩,Z1217,Z2103,Z3177⟩,⟨Z564,Z1414,Z2333,Z3595⟩,⟨(R u95 Z758 95),Z1617,(R (R Z2646 u119 119) u123 123),Z3848⟩,⟨(R u82 Z1012 82),(R Z1903 u97 97),(R u55 Z2865 55),Z3969⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4039,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z1083 18),Z1958,Z2958⟩,⟨⟨(R u65 Z441 65),Z4167,(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1286 u81 81),(R u98 Z2161 98),Z3327⟩,⟨Z633,(R (R Z1473 u31 31) u61 61),Z2368,Z3680⟩,⟨Z815,(R Z1769 u33 33),Z2710,(R (R Z3900 u8 8) u72 72)⟩⟩,⟨⟨⟨Z194,Z4063,Z194,Z194⟩,Z1126,Z2013,(R Z2991 u50 50)⟩,⟨Z513,(R u82 Z1332 82),(R (R Z2222 u111 111) u123 123),Z3462⟩,⟨Z664,Z1513,(R (R Z2459 u47 47) u64 64),Z3758⟩,⟨Z934,(R u34 Z1810 34),(R Z2776 u50 50),Z3923⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4110,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u95 Z1169 95),Z2070,Z3071⟩,⟨Z546,(R Z1391 u123 123),Z2307,Z3546⟩,⟨Z721,(R u127 (R u95 Z1583 95) 127),(R u55 Z2601 55),Z3816⟩,⟨(R u18 Z974 18),Z1881,(R u63 (R u55 Z2815 55) 63),Z3949⟩⟩,⟨⟨⟨(R Z347 u72 72),Z4132,(R Z347 u72 72),(R Z347 u72 72)⟩,(R Z1231 u72 72),(R Z2114 u97 97),(R (R Z3200 u61 61) u64 64)⟩,⟨Z594,Z1430,Z2341,Z3615⟩,⟨(R u95 Z767 95),(R (R Z1631 u31 31) u64 64),Z2656,Z3859⟩,⟨Z1038,(R u34 Z1911 34),Z2898,Z3975⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4045,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z1094 18),(R u55 Z1974 55),(R Z2963 u125 125)⟩,⟨(R u65 Z449 65),(R u18 Z1297 18),Z2174,Z3339⟩,⟨Z643,(R u95 Z1484 95),Z2374,Z3716⟩,⟨(R Z824 u72 72),Z1782,Z2732,(R (R Z3906 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4069,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u55 Z1136 55),Z2040,Z2997⟩,⟨Z524,(R (R Z1363 u31 31) u59 59),Z2230,Z3488⟩,⟨Z668,Z1533,(R (R Z2483 u108 108) u111 111),Z3763⟩,⟨Z950,(R u34 Z1815 34),Z2787,Z3929⟩⟩,⟨⟨⟨Z293,Z4114,Z293,Z293⟩,Z1184,(R Z2089 u33 33),(R (R Z3094 u59 59) u64 64)⟩,⟨Z554,Z1399,(R Z2324 u111 111),Z3572⟩,⟨Z735,(R u127 (R u95 Z1592 95) 127),Z2623,Z3823⟩,⟨(R u82 Z997 82),Z1888,(R u63 (R u55 Z2823 55) 63),Z3956⟩⟩,⟨⟨⟨Z406,Z4139,Z406,Z406⟩,Z1247,(R u34 Z2119 34),Z3222⟩,⟨(R Z613 u108 108),Z1437,Z2351,Z3620⟩,⟨Z780,(R u95 Z1640 95),Z2680,Z3864⟩,⟨Z1058,(R u34 Z1922 34),(R (R Z2907 u119 119) u128 128),Z3980⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
