import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s1314897 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 102265185058846) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1400995) (lf 15906513101) (lf 925803)) (node (node (lf 87420906365067) (lf 133053390143546) (lf 87420906365067) (lf 87420906365067)) (lf 3288719403) (lf 120410953375891) (lf 136905574121688)) (node (node (lf 954862087250813074) (lf 16107044965) (lf 954862087250813074) (lf 954862087250813074)) (lf 2039993) (lf 9150593986187843240136) (lf 3227973)) (node (lf 85837127663781805736280084) (lf 1876169) (lf 860261) (lf 3375485))) (node (node (node (lf 10134610055) (lf 12483584058) (lf 10134610055) (lf 10134610055)) (lf 11745419399) (lf 114363102478534) (lf 132507057856689)) (node (node (lf 7600770206283894702214) (lf 15704342595) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 11879686289) (lf 14295916693) (lf 1711436585663037532)) (node (node (lf 118207768879239) (lf 136355548954736) (lf 118207768879239) (lf 118207768879239)) (lf 103916399648923) (lf 990912328639266970) (lf 3359063)) (node (lf 10551681742394114621454) (lf 127008023109831) (lf 1044962122311188646) (lf 119856431841296))) (node (node (node (lf 2885787659) (lf 15704342563) (lf 2885787659) (lf 2885787659)) (lf 1400875) (lf 123709085573325) (lf 16443662515)) (node (node (lf 7674566190327676371080) (lf 133054732320846) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 16308920467) (lf 118211661586583) (lf 3449251)) (node (lf 6789122479188201341064) (lf 16980091061) (lf 139103322218701) (lf 3539297)) (node (lf 18144022437905) (lf 14564335817) (lf 8855486620552901755048) (lf 13087473688))) (node (node (node (lf 42333143965709) (lf 15369355310) (lf 42333143965709) (lf 42333143965709)) (lf 1417261) (lf 8855378520966094717072) (lf 136905641320661)) (node (node (lf 14161207443) (lf 126458467762266) (lf 14161207443) (lf 14161207443)) (lf 12416606375) (lf 123709622509781) (lf 3490079)) (node (lf 102815008792731) (lf 1597507) (lf 123709890961617) (lf 3482023)) (node (lf 88521223381137) (lf 129206509461643) (lf 15772442795) (lf 102265050841116)))) (node (node (node (node (lf 1597575) (lf 119857371365406) (lf 1597575) (lf 1597575)) (lf 1417379) (lf 8707854109071898132620) (lf 876647)) (node (node (lf 113809185431687) (lf 13826023502) (lf 113809185431687) (lf 113809185431687)) (lf 792729753094504590) (lf 8929206032956583854226) (lf 1121530463204868280)) (node (node (lf 47830433718291) (lf 16644874360) (lf 47830433718291) (lf 47830433718291)) (lf 16711622837) (lf 9150593986187843141784) (lf 3211591)) (node (lf 103914654638221) (lf 1026937276964864194) (lf 1908965) (lf 3506557))) (node (node (node (lf 13355901063) (lf 13825064995) (lf 13355901063) (lf 13355901063)) (lf 7046897705) (lf 113813011087502) (lf 132506990739632)) (node (node (lf 7600842271574514024582) (lf 16241942642) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 16174686377) (lf 16443482325) (lf 16980549821)) (node (node (lf 14429642899) (lf 138555109113976) (lf 14429642899) (lf 14429642899)) (lf 12550824107) (lf 68725987057755) (lf 3539287)) (node (lf 1288046537603203086) (lf 7896134315035445444742) (lf 66528037642343) (lf 128652524994576))) (node (node (node (lf 9597722763) (lf 16241680498) (lf 9597722763) (lf 9597722763)) (lf 102816082665643) (lf 132505178595529) (lf 16309313715)) (node (node (lf 1543675923) (lf 123159664394326) (lf 1543675923) (lf 1543675923)) (lf 7852236853) (lf 118211594469526) (lf 3244301)) (node (lf 7969822190145161560200) (lf 139100905971869) (lf 8265136760400524181660) (lf 3178857)) (node (lf 53328528777241) (lf 14564270217) (lf 7315742819) (lf 123155503644696))) (node (node (node (lf 112709673787531) (lf 133052584837166) (lf 112709673787531) (lf 112709673787531)) (lf 11879686315) (lf 1728595) (lf 136905641074869)) (node (node (lf 7748434236364146507923) (lf 136354072559706) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 101167016493206) (lf 136904298930391) (lf 3326251)) (node (lf 102814874558603) (lf 811075) (lf 123709823844560) (lf 3506547)) (node (lf 123705863938193) (lf 1679437) (lf 68727060930637) (lf 119857237147676)))) (node (node (node (node (lf 1335443) (lf 126454441230366) (lf 1335443) (lf 1335443)) (lf 1876137) (lf 5436465167) (lf 843823)) (node (node (lf 96217938911371) (lf 14631329882) (lf 96217938911371) (lf 96217938911371)) (lf 96218677297294) (lf 6241820755) (lf 2072763)) (node (node (lf 47830836371463) (lf 133056342933606) (lf 47830836371463) (lf 47830836371463)) (lf 136901614182553) (lf 1558296054712647754) (lf 3244363)) (node (lf 8117414157133615939732) (lf 56630687948871) (lf 7047274595) (lf 85771570872336))) (node (node (node (lf 22541666230281) (lf 14631067738) (lf 22541666230281) (lf 22541666230281)) (lf 15637749927) (lf 62128917192783) (lf 1990771)) (node (node (lf 97316511015049) (lf 117661569302606) (lf 97316511015049) (lf 97316511015049)) (lf 1466419) (lf 1761367) (lf 139104664395965)) (node (lf 14429642887) (lf 68723570860085) (lf 68725987057749) (lf 3490139)) (node (lf 87971601793174) (lf 7047028807) (lf 136905372803303) (lf 138548129792016))) (node (node (node (lf 10403045515) (lf 102266258800686) (lf 10403045515) (lf 10403045515)) (lf 129204227498123) (lf 132506252353741) (lf 68727597867123)) (node (node (lf 3422773267) (lf 128657222615126) (lf 3422773267) (lf 3422773267)) (lf 12148170901) (lf 66526963769431) (lf 3522841)) (node (lf 50029725442067) (lf 12685090977) (lf 9298167940976408625308) (lf 3178861)) (node (lf 88521357631633) (lf 58829979639883) (lf 59930564976683) (lf 128653061865496))) (node (node (node (lf 1171471) (lf 113262180548666) (lf 1171471) (lf 1171471)) (lf 12685025453) (lf 63228026216531) (lf 9298276040562678857908)) (node (node (lf 86321931657363) (lf 128657893703776) (lf 86321931657363) (lf 86321931657363)) (lf 11946737814) (lf 136903762043033) (lf 3359035)) (node (lf 120407194820755) (lf 1859779) (lf 1859683) (lf 3375481)) (node (lf 15100813465) (lf 7315529805) (lf 132507057873069) (lf 128653330300956)))) (node (node (node (node (lf 4764917767) (lf 136350046027806) (lf 4764917767) (lf 4764917767)) (lf 1026919682631073954) (lf 114912858300615) (lf 7584194665)) (node (node (lf 113810124955783) (lf 1597541) (lf 113810124955783) (lf 113810124955783)) (lf 132503030849709) (lf 7852433429) (lf 1925339)) (node (node (lf 87421443301511) (lf 133056611369066) (lf 87421443301511) (lf 87421443301511)) (lf 1414163272303001626) (lf 14832853203) (lf 3490127)) (node (lf 1302559) (lf 127007486189767) (lf 128108608413863) (lf 102264245534736))) (node (node (node (lf 900812294652502150) (lf 1335397) (lf 900812294652502150) (lf 900812294652502150)) (lf 12416524425) (lf 62128917192777) (lf 1666395641519685682)) (node (node (lf 114910844559503) (lf 15369617486) (lf 114910844559503) (lf 114910844559503)) (lf 12148170899) (lf 1540279456911376406) (lf 3260675)) (node (lf 84628054144109948558278664) (lf 12685107373) (lf 123709890977997) (lf 3408225)) (node (lf 1318945) (lf 14027399367) (lf 136904835915945) (lf 10939990040))) (node (node (node (lf 13624369291) (lf 117659421818926) (lf 13624369291) (lf 13624369291)) (lf 6862972516324592599178) (lf 123709085524113) (lf 68727597867093)) (node (node (lf 12013707411) (lf 138552827412566) (lf 12013707411) (lf 12013707411)) (lf 12685058197) (lf 53332287332377) (lf 3359007)) (node (lf 50031738740763) (lf 12617973936) (lf 1585320401323098192) (lf 3342701)) (node (lf 10805829785) (lf 129206509478091) (lf 15906726091) (lf 138548666662936))) (node (node (node (lf 25840603766799) (lf 15369453626) (lf 25840603766799) (lf 25840603766799)) (lf 15906349229) (lf 133605092925651) (lf 1693419988130136120)) (node (node (lf 117108525703317) (lf 138553498501216) (lf 117108525703317) (lf 117108525703317)) (lf 12416622745) (lf 136904298930377) (lf 3350935)) (node (lf 8043618171440365453450) (lf 1679555) (lf 8634112179769926238370) (lf 3506553)) (node (lf 352291) (lf 14832738507) (lf 132507057627309) (lf 138548935098396))))) (node (node (node (node (node (lf 1138823) (lf 13087522846) (lf 1138823) (lf 1138823)) (lf 1466531) (lf 14027432077) (lf 925799)) (node (node (lf 96216999387275) (lf 136351925076026) (lf 96216999387275) (lf 96216999387275)) (lf 3154468879) (lf 133605092909203) (lf 136905574121656)) (node (node (lf 954862087519248530) (lf 16108003440) (lf 954862087519248530) (lf 954862087519248530)) (lf 16711622825) (lf 8265118743802991411352) (lf 3293509)) (node (lf 85837127663781805736280076) (lf 1745101) (lf 893029) (lf 3391869))) (node (node (node (lf 11208351879) (lf 1597475) (lf 11208351879) (lf 11208351879)) (lf 15503581351) (lf 936862535504150670) (lf 132507057660081)) (node (node (lf 7600842263877932630150) (lf 15705071722) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 16174686381) (lf 14832836821) (lf 1711436585663037500)) (node (node (lf 14429659287) (lf 138554572243056) (lf 14429659287) (lf 14429659287)) (lf 12685107379) (lf 1810525) (lf 3408215)) (node (lf 1288047087694594070) (lf 118211393151111) (lf 127558852591782) (lf 123154966773776))) (node (node (node (lf 5033271307) (lf 15704809578) (lf 5033271307) (lf 5033271307)) (lf 32438747504683) (lf 132505178595533) (lf 134706483716307)) (node (node (lf 7674638247921714299016) (lf 136353267253326) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 8929061900174174208146) (lf 118761685926086) (lf 3514795)) (node (lf 7969822190145161576596) (lf 12684992669) (lf 123709890863261) (lf 3195235)) (node (lf 53328528793625) (lf 15638077641) (lf 9150634525732254580904) (lf 113259898847256))) (node (node (node (lf 9887797121270329483274) (lf 126455514972206) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 3020251149) (lf 8855446076609906966672) (lf 136905641320629)) (node (node (lf 12013756563) (lf 128657491050586) (lf 12013756563) (lf 12013756563)) (lf 12416606359) (lf 136903762043093) (lf 3522847)) (node (lf 120407194837147) (lf 581699) (lf 123709890961569) (lf 3359091)) (node (lf 10805813401) (lf 8043708269824413548682) (lf 1062978719843958954) (lf 13087506460)))) (node (node (node (node (lf 1204363) (lf 123155906297886) (lf 1204363) (lf 1204363)) (lf 1482915) (lf 1695823) (lf 876623)) (node (node (lf 96217938927759) (lf 14362001475) (lf 96217938927759) (lf 96217938927759)) (lf 96768768688294) (lf 8929206034056095482002) (lf 2072819)) (node (node (lf 17044108140551) (lf 16913309820) (lf 17044108140551) (lf 17044108140551)) (lf 12416524441) (lf 9150593986187708924056) (lf 3342663)) (node (lf 121508719730837) (lf 1630279) (lf 1941733) (lf 3539325))) (node (node (node (lf 13356032135) (lf 13825761358) (lf 13356032135) (lf 13356032135)) (lf 11879653543) (lf 1712209) (lf 132506990543024)) (node (node (lf 1187857) (lf 16643981379) (lf 1187857) (lf 1187857)) (lf 132503030800529) (lf 14832803989) (lf 16980484317)) (node (lf 10671546503) (lf 12550824091) (lf 53332555816989) (lf 3359067)) (node (lf 88521357615247) (lf 8486430125394151096454) (lf 66527500755017) (lf 131951059927056))) (node (node (node (lf 10403029131) (lf 16643981347) (lf 10403029131) (lf 10403029131)) (lf 96218878664843) (lf 132506252353743) (lf 16309182643)) (node (node (lf 3422724115) (lf 14362124374) (lf 3422724115) (lf 3422724115)) (lf 7852171285) (lf 1777753) (lf 3522833)) (node (lf 1269787) (lf 139100905906333) (lf 9298167940976811344028) (lf 3211625)) (node (lf 53328528777233) (lf 15638012041) (lf 7315742795) (lf 10201374744))) (node (node (node (lf 95118293049483) (lf 136351119769646) (lf 95118293049483) (lf 95118293049483)) (lf 12684992683) (lf 50033618231379) (lf 9298276040563618513076)) (node (node (lf 1220629) (lf 138553095848026) (lf 1220629) (lf 1220629)) (lf 12349489318) (lf 123709622509721) (lf 3277107)) (node (lf 120407060603019) (lf 1630403) (lf 123709823844512) (lf 3309941)) (node (lf 15100813469) (lf 5436448843) (lf 110016382146554406048989228) (lf 123155772080156)))) (node (node (node (node (lf 1597587) (lf 128653464518686) (lf 1597587) (lf 1597587)) (lf 1482925) (lf 5302214727) (lf 647215)) (node (node (lf 113810124955787) (lf 15033172035) (lf 113810124955787) (lf 113810124955787)) (lf 1450033) (lf 7852433491) (lf 1990891)) (node (node (lf 87421443301523) (lf 136354877866086) (lf 87421443301523) (lf 87421443301523)) (lf 1531963) (lf 1558296054712647706) (lf 3342667)) (node (lf 8117414157133615939724) (lf 47834057990151) (lf 6913024071) (lf 86871082516496))) (node (node (node (lf 40133852274697) (lf 15033172003) (lf 40133852274697) (lf 40133852274697)) (lf 12416589993) (lf 53331750412305) (lf 64329148424243)) (node (node (lf 114908697059465) (lf 119860592590926) (lf 114908697059465) (lf 114908697059465)) (lf 11289668610479358230546) (lf 1540279456911474758) (lf 1139544861982818492)) (node (lf 7895918115861830975622) (lf 68723570860077) (lf 68725987057741) (lf 3539291)) (node (lf 87971601793166) (lf 4899528713) (lf 132506789404873) (lf 85772107743256))) (node (node (node (lf 11476787339) (lf 11677491246) (lf 11476787339) (lf 11476787339)) (lf 102816082649227) (lf 123709085556881) (lf 66528306159701)) (node (node (lf 5570453523) (lf 131955757547606) (lf 5570453523) (lf 5570453523)) (lf 16443154611) (lf 53332287348761) (lf 3391773)) (node (lf 50031738724379) (lf 12685025441) (lf 1843297) (lf 3244397)) (node (lf 10805829789) (lf 50033081278475) (lf 7181459531) (lf 131951596797976))) (node (node (node (lf 17043571204107) (lf 117660227125306) (lf 17043571204107) (lf 17043571204107)) (lf 11879686285) (lf 63228026183699) (lf 2039929)) (node (node (lf 99516339626131) (lf 131956428636256) (lf 99516339626131) (lf 99516339626131)) (lf 1515577) (lf 136904298930389) (lf 3391803)) (node (lf 102815008776331) (lf 630857) (lf 63229100089443) (lf 3408249)) (node (lf 15100813457) (lf 5436448781) (lf 130307900154029) (lf 131951865233436)))) (node (node (node (node (lf 9597689991) (lf 138549069316126) (lf 9597689991) (lf 9597689991)) (lf 11745435815) (lf 114912858300559) (lf 7584194641)) (node (node (lf 113811198697607) (lf 1876163) (lf 113811198697607) (lf 113811198697607)) (lf 11879702697) (lf 14564368595) (lf 1925307)) (node (node (lf 10671562903) (lf 136355146301546) (lf 10671562903) (lf 10671562903)) (lf 1414163272302936090) (lf 14832853195) (lf 3244369)) (node (lf 18144022454295) (lf 113812943986823) (lf 127008828350631) (lf 13087408144))) (node (node (node (lf 1138699) (lf 1876131) (lf 1138699) (lf 1138699)) (lf 15637881001) (lf 53331750363153) (lf 1666395090623021106)) (node (node (lf 114910844559497) (lf 126457662455886) (lf 114910844559497) (lf 114910844559497)) (lf 16308936883) (lf 1540278906820018198) (lf 3293443)) (node (lf 84628054252200188107210772) (lf 12685107357) (lf 123709890977949) (lf 3440993)) (node (lf 18144022470681) (lf 14564270279) (lf 136905372803273) (lf 95667712540696))) (node (node (node (lf 13624500363) (lf 119858445107246) (lf 13624500363) (lf 13624500363)) (lf 8633913991695816810658) (lf 132505178546321) (lf 68727597867061)) (node (node (lf 14161191059) (lf 123159932829786) (lf 14161191059) (lf 14161191059)) (lf 16443220149) (lf 66526963769417) (lf 3408159)) (node (lf 50031738707987) (lf 12617973920) (lf 1585320401323098144) (lf 3162479)) (node (lf 123705863954585) (lf 113813212455051) (lf 15906726059) (lf 86871887822876))) (node (node (node (lf 43432789811215) (lf 126456320278586) (lf 43432789811215) (lf 43432789811215)) (lf 15906218125) (lf 118211795902611) (lf 1693419987324829752)) (node (node (lf 117110136316053) (lf 15436914790) (lf 117110136316053) (lf 117110136316053)) (lf 16711622837) (lf 123709622395033) (lf 3547567)) (node (lf 8043618172539877081226) (lf 1745091) (lf 8929260084949279064226) (lf 3539321)) (node (lf 417827) (lf 15906480331) (lf 9298240007368016167084) (lf 10603487262))))) (node (node (node (node (node (lf 1204359) (lf 113260301500446) (lf 1204359) (lf 1204359)) (lf 1859747) (lf 15906611405) (lf 925775)) (node (node (lf 113809185431691) (lf 138550948364346) (lf 113809185431691) (lf 113809185431691)) (lf 97318524510375) (lf 8043744303020015894674) (lf 136905573990584)) (node (node (lf 1237015) (lf 16242221170) (lf 1237015) (lf 1237015)) (lf 16711622809) (lf 9150593986187843240088) (lf 3342661)) (node (lf 103914654638235) (lf 1876173) (lf 958565) (lf 3416479))) (node (node (node (lf 13355835527) (lf 1335363) (lf 13355835527) (lf 13355835527)) (lf 15503515783) (lf 114363102478478) (lf 132506789224625)) (node (node (lf 7600842271574581174410) (lf 16107044931) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 132503030833297) (lf 16443449557) (lf 1711436585662906428)) (node (node (lf 10671546515) (lf 136355683172466) (lf 10671546515) (lf 10671546515)) (lf 12685107371) (lf 53332555817045) (lf 3424599)) (node (lf 1288047087694594062) (lf 127007486173319) (lf 127008761233574) (lf 15369109520))) (node (node (node (lf 5033385995) (lf 16107044899) (lf 5033385995) (lf 5033385995)) (lf 58827831894059) (lf 114912858316945) (lf 134706483585203)) (node (node (lf 7674638256168252850316) (lf 138552290541646) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 7852171315) (lf 118761685926038) (lf 3547567)) (node (lf 7969822186296669536392) (lf 16980091053) (lf 139103322218653) (lf 3228003)) (node (lf 53328528793617) (lf 14027399305) (lf 9150666052578913616040) (lf 117657945423896))) (node (node (node (lf 86321394720907) (lf 128654538260526) (lf 86321394720907) (lf 86321394720907)) (lf 7315365933) (lf 8855446076609906933904) (lf 139104933028053)) (node (node (lf 14161240211) (lf 131956025983066) (lf 14161240211) (lf 14161240211)) (lf 12416508055) (lf 119311441764505) (lf 3227941)) (node (lf 102814874558611) (lf 614467) (lf 123709890896033) (lf 3391859)) (node (lf 123705863938201) (lf 8634004080183119200394) (lf 1941613) (lf 113260167282716)))) (node (node (node (node (lf 1335435) (lf 10604027934) (lf 1335435) (lf 1335435)) (lf 1417385) (lf 5436465227) (lf 876591)) (node (node (lf 113810124972175) (lf 14362894422) (lf 113810124972175) (lf 113810124972175)) (lf 96768768688270) (lf 1744981) (lf 2072811)) (node (node (lf 47830836387863) (lf 128658296356966) (lf 47830836387863) (lf 47830836387863)) (lf 16711622825) (lf 1794139) (lf 3162443)) (node (lf 6936696433977169445004) (lf 47834058006599) (lf 2007269) (lf 3383707))) (node (node (node (lf 1122313) (lf 14362001443) (lf 1122313) (lf 1122313)) (lf 12416524455) (lf 53331750412365) (lf 132506722107568)) (node (node (lf 82209907429036952849072140) (lf 16644595832) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 16174686353) (lf 16443416725) (lf 16980484285)) (node (lf 118208171532423) (lf 846779546229620890) (lf 68725718605901) (lf 3391835)) (node (lf 88521357582479) (lf 8486466154191170060422) (lf 66527500754985) (lf 133050571571216))) (node (node (node (lf 11476770955) (lf 16644333688) (lf 11476770955) (lf 11476770955)) (lf 129204361732267) (lf 123709085573265) (lf 1099011914909499570)) (node (node (lf 1812127763) (lf 15369683030) (lf 1812127763) (lf 1812127763)) (lf 12416622771) (lf 53332287348821) (lf 3277077)) (node (lf 32437673631771) (lf 9298010295745849426076) (lf 9298167940976811278492) (lf 3309929)) (node (lf 53328528744465) (lf 1663051) (lf 7315742763) (lf 15369175064))) (node (node (node (lf 95118293082253) (lf 138550143057966) (lf 95118293082253) (lf 95118293082253)) (lf 11611234445) (lf 63227757764691) (lf 9150688575524852891828)) (node (node (lf 15944596496403) (lf 15369764960) (lf 15944596496403) (lf 15944596496403)) (lf 12349489302) (lf 136903762043081) (lf 3309875)) (node (lf 120409073885339) (lf 1663171) (lf 123709823778976) (lf 3342709)) (node (lf 10805780625) (lf 7315497035) (lf 139104396091627) (lf 15369207836)))) (node (node (node (node (lf 873787397950750854) (lf 131951999451166) (lf 873787397950750854) (lf 873787397950750854)) (lf 1876141) (lf 5302214671) (lf 13503521123394619293742)) (node (node (lf 113811198697611) (lf 15033983072) (lf 113811198697611) (lf 113811198697611)) (lf 11879702701) (lf 5704933397) (lf 1990875)) (node (node (lf 10268893331) (lf 138553901154406) (lf 10268893331) (lf 10268893331)) (lf 33539064487963) (lf 1558296054712582170) (lf 3359055)) (node (lf 8117414155484147122316) (lf 98531217785703672605851654) (lf 128108608643271) (lf 10939924496))) (node (node (node (lf 92919001391241) (lf 15033720928) (lf 92919001391241) (lf 92919001391241)) (lf 11879653513) (lf 62128917192781) (lf 1666395641519816786)) (node (node (lf 97317584773263) (lf 123159127523406) (lf 97317584773263) (lf 97317584773263)) (lf 11289920812058490978322) (lf 12617969311018801217558) (lf 3162371)) (node (lf 1253401) (lf 68723570860061) (lf 68725987057693) (lf 3318163)) (node (lf 87971601760398) (lf 5973352521) (lf 132506789404841) (lf 86871619387416))) (node (node (node (lf 13624270987) (lf 13087653934) (lf 13624270987) (lf 13624270987)) (lf 129205167055019) (lf 132505178579089) (lf 68727329415253)) (node (node (lf 10134659219) (lf 133055269191766) (lf 10134659219) (lf 10134659219)) (lf 12685090997) (lf 66526426882073) (lf 3490077)) (node (lf 32437673615379) (lf 12416589985) (lf 53332555800609) (lf 3260781)) (node (lf 123705863954589) (lf 99740291179273090748661770) (lf 7181262891) (lf 133051108442136))) (node (node (node (lf 43431850270731) (lf 119859250413626) (lf 43431850270731) (lf 43431850270731)) (lf 15906250925) (lf 102158438002440724053245970) (lf 1693419988130267224)) (node (node (lf 117108525670547) (lf 133055940280416) (lf 117108525670547) (lf 117108525670547)) (lf 66524279021593) (lf 123709622493337) (lf 3506491)) (node (lf 120407194820747) (lf 11953940565911115726914) (lf 106993846205060452603936802) (lf 3424633)) (node (lf 8264866511433774596240) (lf 7315496973) (lf 139104396091597) (lf 133051376877596)))) (node (node (node (node (lf 11208302727) (lf 11677319203) (lf 11208302727) (lf 11208302727)) (lf 11342766215) (lf 114912858267791) (lf 7584161873)) (node (node (lf 113811198828687) (lf 15435874371) (lf 113811198828687) (lf 113811198828687)) (lf 11879702673) (lf 14832804051) (lf 1794235)) (node (node (lf 118208171548823) (lf 138554169589866) (lf 118208171548823) (lf 118208171548823)) (lf 1414162721943142426) (lf 14698569931) (lf 3162451)) (node (lf 18144022454287) (lf 127008023060679) (lf 127558852821190) (lf 113259361976336))) (node (node (node (lf 1006739467) (lf 15435874339) (lf 1006739467) (lf 1006739467)) (lf 15637749897) (lf 62128917192721) (lf 16443662563)) (node (node (lf 114910844690577) (lf 128656685744206) (lf 114910844690577) (lf 114910844690577)) (lf 12550824083) (lf 119311441748119) (lf 3326211)) (node (lf 84628054252200188107210760) (lf 16980091067) (lf 139103322218709) (lf 3490145)) (node (lf 18144022470673) (lf 15638012103) (lf 136905372803241) (lf 102264782405656))) (node (node (node (lf 7453250302387237781643) (lf 123156980039726) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 8633859947400709554314) (lf 132506252353681) (lf 112434528969722038816768052)) (node (node (lf 10403111059) (lf 14630559834) (lf 10403111059) (lf 10403111059)) (lf 16443154581) (lf 53332287234073) (lf 3440927)) (node (lf 87421711769747) (lf 12617908384) (lf 1585320401323032608) (lf 3211631)) (node (lf 10805829777) (lf 129207314800843) (lf 130307900137643) (lf 10940022812))) (node (node (node (lf 43433863553039) (lf 128655343566906) (lf 43433863553039) (lf 43433863553039)) (lf 8707709976289488486540) (lf 133604958691475) (lf 136905641238745)) (node (node (lf 117110136348821) (lf 15704342629) (lf 117110136348821) (lf 117110136348821)) (lf 1515689) (lf 136904298930329) (lf 3178821)) (node (lf 1286173) (lf 1679561) (lf 8929278099347788546210) (lf 3187075)) (node (lf 811043) (lf 13758980237) (lf 9298226494919463764140) (lf 10940039198))))) (node (node (node (node (node (lf 1335431) (lf 117658348077086) (lf 1335431) (lf 1335431)) (lf 10773348927599370633250) (lf 14832738445) (lf 925743)) (node (node (lf 87420906365063) (lf 13825065027) (lf 87420906365063) (lf 87420906365063)) (lf 97318524477583) (lf 8929188018558074372242) (lf 136904768684216)) (node (node (lf 17044108140563) (lf 16643981413) (lf 17044108140563) (lf 17044108140563)) (lf 12416622745) (lf 9150562459341049888920) (lf 3162439)) (node (lf 103914386186389) (lf 1876181) (lf 1876195) (lf 3441021))) (node (node (node (lf 11208417415) (lf 1597603) (lf 11208417415) (lf 11208417415)) (lf 8486285992611741450374) (lf 114363102445710) (lf 132506990739664)) (node (node (lf 7600842271574581174406) (lf 16107724912) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 11879653521) (lf 14564368533) (lf 1711436585126035516)) (node (node (lf 118208171532435) (lf 138554706460786) (lf 118208171532435) (lf 118208171532435)) (lf 12685107355) (lf 53332555817037) (lf 3490135)) (node (lf 1288047087694561294) (lf 127008023044231) (lf 1908841) (lf 126453501706256))) (node (node (node (lf 5033517067) (lf 16107462768) (lf 5033517067) (lf 5033517067)) (lf 90068884478223274941366282) (lf 123709085573321) (lf 16309313747)) (node (node (lf 7674638256168252833928) (lf 119861129461846) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 4094107701) (lf 118761685827734) (lf 3383707)) (node (lf 7969822190145161576584) (lf 16980091037) (lf 9298167940976811344076) (lf 3309923)) (node (lf 18143888220177) (lf 15638143177) (lf 1925227) (lf 119856968712216))) (node (node (node (lf 95117487743115) (lf 131953073193006) (lf 95117487743115) (lf 95117487743115)) (lf 7315234829) (lf 8855446076609772716176) (lf 139104933028021)) (node (node (lf 14161436819) (lf 133055537627226) (lf 14161436819) (lf 14161436819)) (lf 12013854871) (lf 123709622509769) (lf 3326245)) (node (lf 120407060603027) (lf 680003) (lf 123709622460577) (lf 3424627)) (node (lf 10805813393) (lf 8634058123378647646346) (lf 68727060930667) (lf 117658213859356)))) (node (node (node (node (lf 1597579) (lf 15369224222) (lf 1597579) (lf 1597579)) (lf 1482921) (lf 5436465223) (lf 843855)) (node (node (lf 113811198713999) (lf 14630469699) (lf 113811198713999) (lf 113811198713999)) (lf 96768768655502) (lf 5973385299) (lf 2072795)) (node (node (lf 47830433718279) (lf 131956831289446) (lf 47830433718279) (lf 47830433718279)) (lf 16711622809) (lf 51133398278219) (lf 3195211)) (node (lf 8117288054694580748428) (lf 56630687899719) (lf 1892455) (lf 83572547584016))) (node (node (node (lf 13745036271623) (lf 14362632278) (lf 13745036271623) (lf 13745036271623)) (lf 11342766217) (lf 53331750412361) (lf 1085497268139327664)) (node (node (lf 82209907429036952849072136) (lf 16913031292) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 8855234388183685070992) (lf 9003002018649834406036) (lf 16980353213)) (node (lf 14429708439) (lf 1548349) (lf 68725718605853) (lf 3440987)) (node (lf 87421577519247) (lf 5436416071) (lf 108807456308923179341512744) (lf 136349106503696))) (node (node (node (lf 13624254603) (lf 16912769148) (lf 13624254603) (lf 13624254603)) (lf 102815948431499) (lf 132505178595473) (lf 2007157)) (node (node (lf 5570224147) (lf 126458199326806) (lf 5570224147) (lf 5570224147)) (lf 12685058227) (lf 53332287348809) (lf 3424537)) (node (lf 50029859676187) (lf 12685090993) (lf 9298154428528259072156) (lf 3342697)) (node (lf 88521357631641) (lf 50033081294923) (lf 59930565173323) (lf 126454038577176))) (node (node (node (lf 918828891648401546) (lf 13087752250) (lf 918828891648401546) (lf 918828891648401546)) (lf 15906218155) (lf 63228026200147) (lf 9298262528114529304756)) (node (node (lf 10182981059645553156114) (lf 126458870415456) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 12349390998) (lf 119311441666201) (lf 3326259)) (node (lf 102815008776339) (lf 1728707) (lf 123709555343520) (lf 3252619)) (node (lf 123705863905425) (lf 5167996941) (lf 132507057873101) (lf 126454307012636)))) (node (node (node (node (lf 1543626759) (lf 133051511095326) (lf 1543626759) (lf 1543626759)) (lf 1876149) (lf 12322785372643846045710) (lf 1974385)) (node (node (lf 96217938911367) (lf 1876035) (lf 96217938911367) (lf 96217938911367)) (lf 97318524526737) (lf 7852466261) (lf 1990843)) (node (node (lf 118207768879251) (lf 131957099724906) (lf 118207768879251) (lf 118207768879251)) (lf 1414163272303001642) (lf 1558295504352788506) (lf 3457359)) (node (lf 8117414157133615890572) (lf 118211393167559) (lf 128108608643239) (lf 95667175669776))) (node (node (node (lf 900812294115631238) (lf 1876003) (lf 900812294115631238) (lf 900812294115631238)) (lf 15637815465) (lf 53331750395921) (lf 1666395641519816754)) (node (node (lf 114909770817679) (lf 13825253454) (lf 114909770817679) (lf 114909770817679)) (lf 12550840499) (lf 1540279456911474710) (lf 3227907)) (node (lf 48932092846103) (lf 12685107381) (lf 123709890978005) (lf 3375457)) (node (lf 87421510402190) (lf 7047094345) (lf 136904835915977) (lf 10200834072))) (node (node (node (lf 11476885643) (lf 113261375242286) (lf 11476885643) (lf 11476885643)) (lf 129204361715851) (lf 132506252353737) (lf 68727329415221)) (node (node (lf 10403094675) (lf 136353804124246) (lf 10403094675) (lf 10403094675)) (lf 16443187381) (lf 66526963769429) (lf 3522845)) (node (lf 32437673615371) (lf 103366442483872) (lf 53332287299617) (lf 3309933)) (node (lf 88521357598865) (lf 120410416455883) (lf 15906726115) (lf 136349643374616))) (node (node (node (lf 43431850270727) (lf 123157785346106) (lf 43431850270727) (lf 43431850270727)) (lf 12684992653) (lf 120410953392339) (lf 1693419988130267192)) (node (node (lf 99516339658901) (lf 136354475212896) (lf 99516339658901) (lf 99516339658901)) (lf 1515701) (lf 136903762026649) (lf 3522875)) (node (lf 6862900449933387776138) (lf 1646787) (lf 133606435250403) (lf 3449251)) (node (lf 1335331) (lf 14027432139) (lf 139104396091565) (lf 136349911810076)))) (node (node (node (node (lf 13355786375) (lf 11678277678) (lf 13355786375) (lf 13355786375)) (lf 15503532199) (lf 113813078204559) (lf 132507057856721)) (node (node (lf 6420178585566483398790) (lf 15436636262) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 16174686383) (lf 16443416787) (lf 1135040162709586106)) (node (node (lf 10268893319) (lf 133057014022256) (lf 10268893319) (lf 10268893319)) (lf 103916399648939) (lf 14698504347) (lf 3293523)) (node (lf 17044242358287) (lf 118210990497927) (lf 127558852821158) (lf 117657408552976))) (node (node (node (lf 1812045835) (lf 15436374118) (lf 1812045835) (lf 1812045835)) (lf 8560118009301034123400) (lf 101553901283135817486237712) (lf 16443662547)) (node (node (lf 6493974569610265067656) (lf 131955220676686) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 16308986035) (lf 119311441649815) (lf 3350935)) (node (lf 119307817394327) (lf 12685058205) (lf 123709890928797) (lf 3514795)) (node (lf 53328528793629) (lf 13490512009) (lf 132506789159081) (lf 10201096216))) (node (node (node (lf 15944059559947) (lf 11677769774) (lf 15944059559947) (lf 15944059559947)) (lf 8633913990596238000266) (lf 8265082710607389065360) (lf 139104933028083)) (node (node (lf 12013723795) (lf 15369715802) (lf 12013723795) (lf 12013723795)) (lf 9002857885867424759956) (lf 66526963769369) (lf 3473695)) (node (lf 87421711769739) (lf 12349472928) (lf 1585320401054597152) (lf 3285391)) (node (lf 15100813471) (lf 120410416439435) (lf 15772442827) (lf 95667980976156))) (node (node (node (lf 43433863667727) (lf 131953878499386) (lf 43433863667727) (lf 43433863667727)) (lf 1433647) (lf 133605361377491) (lf 136904835801273)) (node (node (lf 810733705035423890) (lf 15705350250) (lf 810733705035423890) (lf 810733705035423890)) (lf 1515673) (lf 136903761928345) (lf 3195205)) (node (lf 33537319477275) (lf 1745097) (lf 827491) (lf 3219847)) (node (lf 1368227) (lf 14832771277) (lf 9298240007367613317292) (lf 95668115193886))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24ae30186051175 0x218a496c3c10711 0x219a497c90f0c0e 0x24be49786030c22) (w 0x1f3a498c78d0db1 0x137c3e9493389be 0x27a49ac92111e6 0x24cc477493780a6)) (q (w 0x1ddc3ba49339226 0x24ee1e0850a9273 0x1cea277c4ef0711 0x24fe3ba893d8eee) (w 0x16a433a49418abe 0x250e49887368b53 0x1e343784945834e 0x243c21e87a68de3))) (q (q (w 0x252611682ec928f 0x17124a5c2f305d9 0x84213494d8462 0x25461fb892c929f) (w 0x1b0c3bc4953884e 0x1b8e36286e292ab 0x243a4abc10505d9 0x6924acc6010c12)) (q (w 0x254c214495b82b2 0x257609781b692a7 0x257e1de85990b85 0x258622183db0841) (w 0x1a8a4b1c2d70ce1 0x18a24b2c65b0662 0x131a4b3c62d0802 0xe224b4c3b90782)))) (q (q (q (w 0x25ae1dc83ab0886 0x189a4b6c1df0369 0x16c4314496f8bda 0x25ce183821892e3) (w 0x25d63c187850e71 0x112c2b749778aba 0x216408e81b092f3 0x20bc00a497b8ffe)) (q (w 0x1b1c3c0497d911a 0x1cf639f873c8d8f 0x1a2238bc7610e2d 0x1634484830f09fa) (w 0xaa41af46898b12 0x25fe22b856e8ec3 0x1b6238cc73f0e31 0x250c2ae46d98d8e))) (q (q (w 0x59c0b580149303 0x1cae3c6872a82d7 0x1b0c37a49838e6e 0x1bce3c286f2930b) (w 0x261439849878db6 0x20840b58874930b 0x20c400a416b90de 0x5940b488319122)) (q (w 0x1e020b5c16b02da 0x22bc00a416d8e56 0x225400a48af909e 0x208400a4835906a) (w 0x9c41a6482190de 0xdd435f87049313 0x111c1c4498b8dce 0x15ac2b785410a7a))))) (q (q (q (q (w 0x263e1d08420931b 0xe242a084410ad9 0x26364c684fb09ea 0x15062a0853d0711) (w 0x25ca4c8c27506b9 0x139427749738616 0x264e111828a89df 0x265641880931165)) (q (w 0x5da4cbc4410711 0x520bbc00f0026 0x19e241dc3891076 0x1ddc392495592aa) (w 0x12e44cdc6dd1333 0x1c863c68720933b 0x267e17f811b0281 0xd724aac9550e4d))) (q (q (w 0x1c8439b49a1852a 0x26963c287829347 0x862361c6c30dc1 0x213c43686e1852a) (w 0x27414649a79216 0x269c14d886c9353 0x23344178218934f 0x26ae37e8374905f)) (q (w 0x213e485884f0431 0x269c4d6c6071245 0x20543028804934f 0x181c30885ae935f) (w 0x81c35f86e69363 0x1b9e04881b28d7f 0x26ce0b781130361 0x1b824dac65f0d09)))) (q (q (q (w 0x80c17846e18536 0x95414549b783fe 0x26e62fa862684ab 0x26ee1b5836f0991) (w 0xd624dec09d036d 0x5c40d849bf853e 0x1c563c687149383 0x1c8c4e1c7850e59)) (q (w 0x271e1d08426938b 0x2726462844b1245 0x272e46985b1119d 0x273643185b110cd) (w 0x1a1c16d82370431 0xd724e7c2710d0a 0x274e1a289d18546 0x27560ff820305d5))) (q (q (w 0x19cc27e8689139e 0xbfc0f8835b06be 0x12ac0c581028d13 0x15404f418b85b2) (w 0xeb24e7c4270842 0xfe41c449d786d6 0x27662b6842106da 0x69a4edc2cf05d5)) (q (w 0x1ffc42c89dd933a 0x227c30188a693bf 0x110622089d893c3 0x15ac0c5c0d50315) (w 0x1b824f1c149028e 0x1b864ea822313b6 0xb6406b81870205 0x267c4f181b1094e)))))) (q (q (q (q (q (w 0xbfc0f8835b0236 0x2054300881281af 0x267e1118290830f 0x2756408860f1009) (w 0x276e488847111c1 0x278e402860b1025 0x27961b583710b49 0xa64315826f0515)) (q (w 0x16c44d749e78896 0x215400a49e993aa 0x26dc00a49eb903e 0x183c46749b79376) (w 0x20ac00a49ed9162 0xb44081482b9112 0x1fac0a788da8207 0x27c6129828c93df))) (q (q (w 0x17cc2f149f3812a 0x189a2f9c3d9049a 0x25ae1c4896b0bf2 0x13944fac47b0989) (w 0x89e0ff822689cb 0x18ac31483c30b85 0x1824301891693ef 0xb4c32082c293f3)) (q (w 0x86c14d828e93f7 0x20440a687ee93fb 0x163434149ff90f6 0xaf41764a018b12) (w 0xf041e3862c9407 0xf041fb8466940b 0x219a503c4270852 0x2192504c9170c1a)))) (q (q (q (w 0x282650486070c02 0x282e42c84d110d5 0x2174506c60d11e1 0x23e429788da941f) (w 0x10042ff4a118fd6 0xe0c2334a138b16 0x194433c4a1586fe 0xcd4122831a942f)) (q (w 0x1d9e3bb87669433 0x1d8a3c6c78d0ec5 0xb541a646c78d8e 0x1a9436087868ec7) (w 0x49c00a46c18eea 0x10ac2134775825a 0x28762c585fc9437 0x1ad250fc9a50ee5))) (q (q (w 0x194440c46b58efa 0x1d963c287649443 0x206a511c3c9006d 0xee44eb4a219442) (w 0x289e0e981b2944b 0x20d2514c2210521 0x28942124a2b82e2 0x9a412f4a258852)) (q (w 0x28be1a68358945b 0x8341078a318552 0x28d622483889467 0x15ea362c6c50ded) (w 0x1e022bdc2050b0e 0x2640da46f78de2 0x28e61ee8428946f 0x18a431583c308bd))))) (q (q (q (q (w 0x15c02981b29477 0x28fe07081b0947b 0x290613582710519 0xd62521c22b0519) (w 0x16cc3134a4585fa 0x29262f28626948f 0x1c7637e877d0e39 0x6c2386c77d0e19)) (q (w 0x19444624a4b83be 0x293e2258568949b 0x294604c809d13d5 0x8fe1df83bd047d) (w 0xbb2529c5e70d4d 0x13841c44a558562 0x295e26484c5072e 0x10a24a4c949044d))) (q (q (w 0x14e41c44a598742 0x9c01584c894b7 0x297e251838894bb 0x170a530c3970841) (w 0x298e313862b046e 0x299627084e70711 0xe22533c3a30991 0x29942634a6989f2)) (q (w 0x1a1c16b866e94d7 0x14dc52d4a6d8d02 0x29be3c2872294b7 0x1a02538c4d50cf1) (w 0x8ec2e04a738c9e 0xa4253ac6810d0a 0x111c4cb425784ae 0x11340468422888f)))) (q (q (q (w 0x284c13c89908847 0x265e04e84289323 0x26ea509c44b0841 0xbc2446c88d025e) (w 0x1ee400a49499292 0xb541ae47b98f82 0x1ad437e4a7786be 0x19c235ac3750002)) (q (w 0xe2237ec6b105b6 0x4bc0d84a7988ae 0x29f604081b294f7 0x29fe2b783ff0ad5) (w 0x2a061be83830a0e 0x25b2541c2f305d5 0x6c2542c1b301ba 0x2a260b88a87824a))) (q (q (w 0x81a545c2fd06b5 0x9c41ad498b9316 0xc043434a8d86be 0x15b41e0856a951f) (w 0x231c0a987e69523 0x8fe11f83ac9527 0xea22bcc5870af1 0xe0c2a64a958776)) (q (w 0x24c0da454b8a96 0x26ce0ed89b28a9b 0x156a54bc3dd0841 0x2a6e0d18a999286) (w 0xbb254ec10d0345 0x1e1436d4a9f8572 0x7cc229856c9543 0xc417a813c9547))))))) (q (q (q (q (q (q (w 0xf3c1e986b48063 0xf0c1dc85a287a7 0x2a744c3831a954b 0x10142fe4aa7829a) (w 0x130425f84ae8bfb 0x2aae15486289553 0x8e400f83bf0071 0x8e62d8862c803f)) (q (w 0x2ab625c89a30abd 0xd6a557c1590345 0x2a843964ab183c6 0x56428a8aaf1543) (w 0x13ec27a83889567 0x29a62798a68956b 0x145253cc45114f1 0x17f255bc3d1029e))) (q (q (w 0x2ae6316862704ea 0x25441c484010bc5 0x1a4c2444abb8782 0x250c2af4abd8d32) (w 0x2b060a681a2957f 0x2a7408684d31339 0x1e3c0de87b2933b 0x31400d80389587)) (q (w 0xe8426440c7818e 0x2b1e2948514958b 0x273a521ca430521 0x1092564c4270046) (w 0x156a565c05900a2 0x1da2566c5131306 0x2b3e39886350e7e 0xf5435e86f90e25)))) (q (q (q (w 0x58c0d94ad18002 0x1c9449e855a95a7 0x12dc4cd81a68e4b 0x2b5655f81a2927b) (w 0x7243ff815f0fbd 0x16d42cf4ad78386 0x137c2ad4ad9843e 0x2b76153835e95b7)) (q (w 0x1eea56fc34706b5 0xcec5584ae18386 0x3ee07d814495c7 0x12e2382c70506e9) (w 0x26323c1c78314de 0x1cfc393498d83e2 0x25ce4b9835e8e4f 0x1f7a537c1b10ffd))) (q (q (w 0x4c42624ae5866a 0x2ba6215842095cf 0x2bae21280250841 0xc62576c3050d09) (w 0x8ec1af4aef866a 0x2bce0f8835a95e3 0x167a57ac2a906b1 0xeac2614af7843e)) (q (w 0x2bac1d64af995ce 0x250c0d243ad8842 0x2bee18186869287 0x89a57ec4e90ad1) (w 0x2bfe17582ed004e 0x2bda580c1db0ffd 0x260c2ae4af78b72 0x2c0e18287ba9307))))) (q (q (q (q (w 0x52c0bf81910fbd 0x15a20bfc1b9065e 0x141a582c4050802 0x7cc2304b0783e2) (w 0x1eea584c5690ad6 0xab44b94b019602 0x7140e187970f76 0x25ce430881f0372)) (q (w 0xbaa585c999096d 0x3841764b0d85fa 0x167c1168686961f 0x1c041ba4b118b72) (w 0x167c01583a88e03 0x2c562d38b138b3a 0x25362ce894d0b49 0x1eea58bc5b10d01))) (q (q (w 0x2b843ff4b1983e2 0x543ba811715c3 0xc723bac855103e 0xf641d6481f82b2) (w 0x15ba58dc389088e 0x77c2b54b1d83be 0x170258fcb1d07fe 0x2c8e3438b218462)) (q (w 0x1562592c1590a29 0xbaa593c4b91346 0x48c2854b298602 0xdd2595c4c30992) (w 0xbfc17647038e06 0x2cbe2748af8965b 0xdd2598c2ad0f2d 0x714598471d8e3a)))) (q (q (q (w 0x1cc639f87309663 0x2c62599c2a30c55 0x5fc3524b1989aa 0x1cbc3c3855b158e) (w 0x15ba0bfc5290e76 0x19d259ac56d0946 0x10ac2af4b378b4e 0x2cee1d084c29673)) (q (w 0x19ea59ec5b10c4d 0x6dc3ff494b9296 0x1ec0f98796967f 0x1cb43c286db034a) (w 0x6e43ef814f0a26 0x2d0603d81a48e5b 0x15ea5a1c3010d09 0x364081457b86e2))) (q (q (w 0x15e610285788207 0x1212161c2030585 0x1634336448586de 0x19be2c6866e8cdb) (w 0xea22bec2050af9 0xdbc24443a986d6 0x96610082588913 0x97a12dc20104b5)) (q (w 0x80412e425f8402 0xf8e1b683e284bb 0x122a243c36f090d 0x16244af448b86de) (w 0xeae1b583aa92bf 0x258a335c58d0cd5 0x163433849638b1a 0xf9e1b683e68ce3)))))) (q (q (q (q (q (w 0x25421f2c36d07c9 0x16242e0495186da 0x17162c485c48b83 0x17ea2ffc58b0bfd) (w 0x16242e145fb8b16 0x27ee10189fa8b87 0x28b2528c09314a1 0xdac54a4a2d8402)) (q (w 0x1bf625486fc952b 0x91a55ec36f1579 0x16042d741f983f2 0xf561b283d4848f) (w 0xad22d7c5850cb9 0x7ec15942b583f6 0xace2c185ea83f7 0xe5223ac36708e9))) (q (q (w 0x7f42ba439586c6 0x15d62c089b083fb 0x95a272c11709c9 0xd3c37045838122) (w 0x8fe1b5823e8bd7 0x295a32ec36515a1 0xd941e946e19376 0x11061be844087a7)) (q (w 0x2aba4b5c21512d5 0x1aec00049b18382 0x1af635e80008d77 0x235bc6b70001) (w 0x1b9410340018d72 0xdd637f8374840f 0x185235cc75d0c29 0x1e1436946158eb6)))) (q (q (q (w 0x1b3e3bb86ce8da7 0x1b2a36ac73f0da9 0x1bec36846cb8df6 0x1b5e37d86d68da3) (w 0x1852372c77d0e0d 0x1dfc3a146158efa 0x1bfe3bf870e8df7 0x1d121bac77f06e9)) (q (w 0x1dbc35b47078ede 0x81e3b782068d6f 0x1d52380c76f0e01 0x1d7c000470f8ebe) (w 0x1c7e39a871e8003 0x1c0a35dc7350d75 0x1be437447038e6a 0x1bbe37c86ee8dd3))) (q (q (w 0x5235ec6f90d79 0x82c00a41ff83fe 0x81610280148417 0x520fbc1f70029) (w 0x80c00a42018402 0x82610480148407 0x5237cc8250029 0x1ff400a47359072)) (q (w 0x1d0e41f80148e7f 0x523a2c8490029 0x1f7400a4755908e 0x1d7642680148eb7) (w 0x523afc8430029 0x1c10c40158f2a 0x360068218800f 0x862008c0110431))))) (q (q (q (q (w 0xda40fe4219904e 0xdc42bc41fd8afe 0x15f62c3857c86d3 0x1bf22bfc23112bd) (w 0xdc410246fd8b1a 0x7de41181f6840b 0x1cd237cc3610df1 0x226c10c47359132)) (q (w 0x1cfe401873e8433 0x1d123a1c89f0e85 0x229c3aa47459152 0x1d6e3f1875a8eab) (w 0x1d7a3aec8ad0eb9 0x1e6c00a475f9146 0x1dbe0dd8aa6802b 0x11023bbc1c31339))) (q (q (w 0xdac4b54441870a 0x1dfe1c584208efb 0x9d410685c30c59 0x1e565318785943a) (w 0x1ffa3cdc15315dd 0x182443147dd825e 0x1a4c3fec8650fc7 0x209630488649047)) (q (w 0x80a413c1eb0fbd 0x18aa41cc00d000e 0x18aa41fc40506aa 0x16b44c54843880a) (w 0x1c7c37645ab8b56 0x1a922d6c2b508ea 0x1c7e291854315ca 0x1ffa423c4bd05d9)))) (q (q (q (w 0x1541f34849834a 0x22662138421109b 0x189c31682751439 0x1a9c0b68514913f) (w 0x257e19a852f02a6 0x1eec297810d1565 0x77c0f887df0ffe 0x21644b5c1b903d6)) (q (w 0x26763308b169317 0x63a52bcaaf0fb9 0x2a9e0af81b30092 0x215a568c34306b9) (w 0x1a4c4328ae58c16 0x1e042e586a695df 0x193415883190de2 0x112c509889f0b2a))) (q (q (w 0x148c43283cd1412 0x21b419a849d0952 0x2d1629f87df02a6 0x219c225896b0add) (w 0x21645a2895f0bce 0x14fc24e87df1676 0x1a9a5a2c86d10ca 0x54c54e8b478db2)) (q (w 0x1ffc3dd83350a5e 0x7ac0ef81f10fbe 0x11e459d4b498372 0x219c2f38b4910b2) (w 0x21945a2856b149e 0x1a4c5044b4590da 0x19ec2cb8a829697 0x25ac2e58b489507)))))))) (q (q (q (q (q (q (q (w 0x21645a5844b0ada 0x2bbc5a284e10946 0xe24411869310ca 0x1a2c436885510c2) (w 0x1a5442d869710a2 0x2ade2978ab695df 0x2d161c585711299 0x121258ac5711629)) (q (w 0xb64080448581c2 0x6c40c7819301aa 0x114c0f4856c81ab 0x263c42b4b4d8a86) (w 0x27aa5a7c3cd07a2 0x345a8c011000e 0xc2c18382a316a7 0x2d56430835b06ba))) (q (q (w 0x2a725abc14b0a2d 0x7ac3dd87df029e 0x5025acc1b903e2 0xb3c16c864d090a) (w 0x1bf41a78037069a 0x16d42ca82a3055a 0x282455c862b16aa 0x215c540842115d6)) (q (w 0x208c43083d1169e 0x1a4c432850d0706 0x150c1ff83f9080a 0x1bf6345869715de) (w 0x1ccc36285cd0635 0x219437e895f0a2a 0xcd40a985230d26 0x1a5c42885430fbe)))) (q (q (q (w 0x1bf6577868b10da 0x21645a485d10edd 0x77c3ff8335169e 0x215a5a4c1f10f76) (w 0x1ccc4c786e31682 0x2d244b5851510b2 0x77c0f987ff0f2e 0x1f7c0a986fd0372)) (q (w 0x148c1fc854307fe 0x1a4c4328aef1046 0x1a5c428868b10da 0x2bbc2288a088dfb) (w 0x2d3c583496b8d26 0xe0c411869310ca 0x25ac2b6856915de 0xd5452a4b498dfa))) (q (q (w 0x219c362862b0632 0x17942f38733020a 0xcd44af85151566 0x1ffc3ef81590a5e) (w 0x2d240dc81df03d6 0x219437e896b0ada 0x2144345886d0d26 0x49417646fd8d2e)) (q (w 0x17445a34b498582 0xcd40dd876f034a 0x2d6e1808b48968f 0x29425aec5b11571) (w 0x1c45a387ff16b6 0x54c1e88857084a 0x219c2f3895f16b7 0x1eec42c87df16ba))))) (q (q (q (q (w 0x13a429183f90a86 0x218453f856d09fa 0x2c025afc86d10ca 0x1e2c3718b5b034a) (w 0x54c19a85e70d4e 0x150c5ae87df10ce 0x6e443688610a46 0x1c45a7885916be)) (q (w 0x21941e88857084a 0x2d1c4134b01879a 0x1b744cc84b50a1e 0x1ffc0ac810d034a) (w 0x1eec03888590372 0x15a426584fd03be 0x1094210838b1602 0xf341e88b4f10ae))) (q (q (w 0x12d65af886d10ca 0x1f7c43385e712bd 0x2194430854316ba 0x2bf44c5450f90da) (w 0x25ac5af84b50a1e 0x1a5c43688510dfa 0x2bbc41186930d16 0x1b7426a8b0a896b)) (q (w 0x4a409889ea8a1f 0x209e09184c48dfb 0x25ae3ff8a9d0f75 0x10924c5c22b05d5) (w 0x1a5442d4aef87ae 0x132225ac4b51603 0x1b1c3504b0b874e 0x11cc1e946c78c6a)))) (q (q (q (w 0x2d6e2898515168f 0x12da0b6c16d0a25 0x13540868513138a 0x41425d4b5f88e2) (w 0x1ffc4a681b10716 0x18d40a5814f0ae2 0x2d8643084710a26 0x2184184830d16a5)) (q (w 0x2a74550851296c7 0x7c43ff87bb029e 0x1a925b2c1b903be 0x2d9e19a815302da) (w 0x1c84395878d16c1 0x21942f386a10f02 0x11c45b388510d36 0x2d86433886b0ca2))) (q (q (w 0x216459d860510ad 0x15944978b6116d3 0x219c25a88690a46 0x2dae34d885096c3) (w 0x2c642594b6d90ca 0x1a841c587810e42 0x21942be85e7129a 0x11c45b388510d36)) (q (w 0x21ac328886110aa 0x2dbe43384b510d2 0x1a8419a85e716d9 0x2dbc5b44b6d8d4a) (w 0x219c5b0856f125e 0x1f7c24e84a30a46 0x21b429b885b0a7e 0x215443083890a7a)))))) (q (q (q (q (q (w 0x214434d882496c3 0x21ac328847116ce 0x2da643184b510d2 0x227c2fe820d0b85) (w 0x6b43ff4b6f94c6 0x17644288425155e 0x1e2c3718b6f0d36 0x15bc2f281b90d42)) (q (w 0x1b84225810514c6 0x148c5b4885915f2 0x14fc3ef849d0946 0x21ac328853710b6) (w 0x14f443684b510d2 0x2d8442a88610712 0x2dbe2258ae496d3 0x144431a85cf0d41))) (q (q (w 0x1cac3c685cf934a 0x2dc632887710ee6 0x169c5b88b190ce9 0x21945b7856f113e) (w 0x11c45b388510d36 0x1f7c251852310b2 0x194429b885b0a7e 0x21b425a886910d6)) (q (w 0x215443083890a7a 0x6a43ee4b1996c2 0x1b8c3958515082a 0x54c352878b0f02) (w 0x4143288851066a 0x2d8630588648fbb 0x131442b87dd0d36 0x148c5b48b191676)))) (q (q (q (w 0x14fc3ef849d0946 0x21a4435853710b6 0xe2429e886d096a 0x12a45a1885510c2) (w 0x215443083890946 0x1e6c31985128a7b 0x17c43154b198d4a 0x12dc4cd81a096d3)) (q (w 0x4ac09289ea96df 0x10a41c584ba96e3 0x2dd652881b296e7 0x143a5bbcb3b125d) (w 0x1ffc2388b59021a 0x143e0f887bb03be 0x255a5acc02303fd 0xbcc31c84b70562))) (q (q (w 0x1b06360867892af 0x24f25bcc64f0c69 0x2dee26a810d0382 0x2c5631a8b150ce9) (w 0x43403d814f16dd 0x7cc3ef87ff0f2e 0x13540dc81eb03be 0x1d5a5b7c1f10f76)) (q (w 0x9945bec2b30e06 0x2e063a5824696ff 0x2e0e25985930c69 0x6d25c2c05513d5) (w 0x1644f54b87810e 0x2e2e57589ea9713 0x2a725bdc07b16f5 0x2e242144b8d8382))))) (q (q (q (q (w 0x6cc0da84c1025a 0x8dc5784b8994a2 0x2dbe2388b6e95e3 0x1a6c436852f0fb9) (w 0xf4443287dd8d1a 0x68436f8717082e 0x1f7c3ff807b029e 0x7cc0f581df0f2e)) (q (w 0x13141c581050372 0x215c5b788590986 0x143c5bb88588dbf 0x10ac2b586df149e) (w 0x14bc43646df8ad2 0x21944e1868d0a26 0x53c0d2860b0db6 0x1e5c3ef87ff00f6))) (q (q (w 0x6e40f981eb03be 0x21ac36f84690ad6 0x215c25a88690a7a 0x14bc0b68b6c8e2f) (w 0x1a34504416d8ca2 0x53c0b6886d16db 0x7ac0ef87df0ffe 0xfb432e416d90ce)) (q (w 0x1c5c527816c96df 0x21a443586df08d2 0x5b629e856b096a 0x215c36fca4f1411) (w 0x216c34c88650c16 0x2d9a0b6c53d02da 0xcfc5a847178a5e 0xd6c153827116a3)))) (q (q (q (w 0x2d425b3c86106be 0xd7c1ad82a30552 0x19444364b5190c2 0x219458a8b778d1a) (w 0x183c3058863162b 0x1c8c39087650ee2 0x2c525c7c85710aa 0x1cbc3b389390c16)) (q (w 0xf4c0d8814b0a2e 0x43408488630ffe 0xe4c1c8838d020a 0x217c42a84b3096e) (w 0x215c42c8471103a 0x132c435848d171e 0x216423884f50f76 0x21841c4816d09c2))) (q (q (w 0x42625a886910aa 0xd7c1ad8271055d 0x1a8c197835a871b 0x19d433c861905e6) (w 0x18d21c9c7710f02 0x1c843c684b3168a 0x1a3443686510726 0x21ac4308a09125e)) (q (w 0x424225886710d2 0x132c25a886908e2 0xe240b684e110b2 0x14f42b6885510c2) (w 0x5d40b889ea8213 0x2b942258a088727 0x42442d869910ca 0x1a8a084c53d0ada))))))) (q (q (q (q (q (q (w 0x68c2e686db134a 0xcd4086814d0ede 0x7ac0ef87df0ffe 0x214443686510372) (w 0x1a6434e868f10ca 0x1eec084850f10b6 0x5b427084f510b2 0x21ac42a88610712)) (q (w 0xd72084c4b510d2 0xd7a0b6c2a30672 0x193c5a14ae58c4a 0x21625a2c635162b) (w 0x19945a14b8f88e2 0x13cc5844b9190da 0x14f442a88610712 0x17c43144b098212))) (q (q (w 0x1a1c5b183551727 0x183c4314b958b62 0x15ac42b8b95172f 0xe24279853d1612) (w 0x2d84084885510c2 0x2cec5c74b0990ae 0x1a14327849f0e2e 0x13cc0f587df0602)) (q (w 0x14bc0a98b18971f 0x2e3e5c7892e9633 0x21445cac69b1411 0x2c245278b91171e) (w 0x14f42b584b510d2 0x2154430838909e6 0x1a645b04b8f8212 0x1a6436f8b089723)))) (q (q (q (w 0x13cc29e8b8f10b6 0x215443083890212 0x53c29785128213 0x1b7e53f81088a7b) (w 0x7943cb8b7b0f75 0x14bc39641e583d2 0x4dc33a472d8fbe 0x1b8c49c81a10cee)) (q (w 0x2adc0a787330e5e 0x1f74262413780f6 0x1cb409b846910ca 0x1ffc3dd88590f2e) (w 0x2c7c0f8850f03e6 0x150c31387df0b4e 0x219c2288569080a 0x4de0dc86510c0a))) (q (q (w 0x21b40d0c68d16c1 0x42436f81370cef 0x21a4435885b10ae 0x143c42c4137896a) (w 0x1b7e56785108a1f 0xcec396c2ff1561 0x9c411a82ae8fbb 0x35c17f835b06be)) (q (w 0x2c2601284c8959f 0x24e433a85a70c4d 0x18144334b1f8e5e 0x14425c7c45116f7) (w 0x287c38f4b99963e 0x1a6c2d388510cea 0x182c43388650c4e 0x194420283ff0c0a))))) (q (q (q (q (w 0x1c7c5c7856c8e3f 0x21a443588570212 0x215c33b84cb096a 0xd1c3ef471f826e) (w 0xf341fb8b98971f 0x2d4e4308b529733 0x9c45a94b9b8682 0x11d638e8474973b)) (q (w 0x1ce4259840f0ab1 0x1c7639789c31332 0x104c2ac89a30965 0x104e38e8511081a) (w 0x104a38ec229048d 0x474262441388e2 0x268e1858b52823b 0x2d4a5cfc4150349))) (q (q (w 0xd1c3594ba1854a 0x26943504ba3894a 0x130c0708488974b 0x1a344364ba7898e) (w 0x1a941978b549753 0x1a9413282b29757 0x5c5ad4bad8d42 0x1d4c1594b5b834a)) (q (w 0xe742d9859c975f 0x1a842d38a489763 0x11a44134bb38cea 0x67420b48278c6a) (w 0x47426187ff0716 0xf3c563851108d2 0x209c0fe87470e06 0x1cc438c885310be)))) (q (q (q (w 0x2eac32887810f1a 0x1e245d5419d8ca2 0x144a0cec651033a 0x25ec08e814b08d2) (w 0x2d6c55743cf8ffe 0xf3c38ccb6b02b2 0x2b1a1e7c81d10be 0x1cac1e74827973e)) (q (w 0x15743a087370dc6 0x183c3058865033a 0x1b8c3958718833b 0x1ffc5d6878b0f02) (w 0x7f436f8469023a 0x1c0438187530e8e 0x217c2ab840d085a 0x182c432881d10a6))) (q (q (w 0x1f7a1e7c60f0996 0x209c0a7855783c6 0x1b8c39581d90ffe 0x6e42ae87410e6e) (w 0x19dc32883cf033a 0x136c265860510ce 0x1eec50584d709a2 0xd720cec86b09be)) (q (w 0x1f7c1a383cf855a 0x6e40e681c90f2e 0x8a41ba8b808e33 0x144433a867908de) (w 0x1e043c3872b1272 0x1c042378510904f 0x2eb42f28753163e 0x10bc21688270d42)))))) (q (q (q (q (q (w 0x182c307842b081a 0xdcc5d6440d8ca2 0x1afc3a78759048e 0x19e41328229058e) (w 0x24e435086a50cea 0x156439c873b134a 0x217c33b8651081a 0x219c435881d10a6)) (q (w 0x674305860f0c0a 0x8a61a38b54833b 0x19da132c57d0b39 0x21920cec19d0a52) (w 0xc1c5a942c78d26 0x18ac1e18628881b 0xb1e30582c6885b 0x18b20cec19d10d2))) (q (q (w 0x48c263442f855a 0x1eec08687fe8cef 0x1d4e1ad8ab103a6 0x2c7e1798827865e) (w 0x2d4a5adc68f10b5 0x1a3c4364b6b8576 0x19d438e86789703 0x2e7e0f3835c8e3b)) (q (w 0x1c725dac33f16a5 0x216a3a5c3750e96 0x6760ce8bb79722 0x1d4e17983470ea5) (w 0x79c5dcc2ad06bd 0x4b40908ae09777 0x4c458547758eea 0x2eb41b9871c95c3)))) (q (q (q (w 0x2c2e4ba855a8e3b 0x1d5c5d64bbd8d4a 0x1a6442d47578e06 0x2f060818144977f) (w 0x2f0e2d283bd0b3d 0x68a1d3c3a7098d 0xf1c4b74bc59302 0x132c33b496f8782)) (q (w 0x27aa33bc4df0f76 0xbb208bc121022e 0x7943ff412181c6 0x29e42b641d583aa) (w 0x175c1dd859c83cb 0x16cc53c86270ade 0x183c302886310ce 0x1f7c0ea871f06fe))) (q (q (w 0x216c34f84710e2e 0x215443486511722 0x2174435840b10c2 0x214442c886d033a) (w 0x2f1e2ce886283ab 0x1a6c5b0869303a9 0x62c0a441d596c2 0x15aa0c5c35b028e)) (q (w 0x4220f2c1e509c2 0x2f262b4845708a2 0x2f2e1bf83b9174d 0x1c7e38f84e712fd) (w 0x2f361bf839d174d 0x2f3e1be85b3113d 0x42409b85391791 0x269449c8bb2826f))))) (q (q (q (q (w 0x2d0436d86dd1767 0x2e4442d852f029e 0x77c3cb87df0ffe 0x79455181b903d6) (w 0x21a4328886110aa 0x424228886b10da 0x21740ea81370996 0x1c7a5e8c40b033a)) (q (w 0x4dc5e885390ac6 0x21740ea840b0212 0x2e442a74137833a 0x139c5e4897f03d6) (w 0x75409b837d06fe 0x4de5bd819d10ba 0x12d4273897f16f5 0x67442e81d5026e))) (q (q (w 0x1b6c4e1853c8e3f 0x53c2618b4108d2 0x1a542b4885b0772 0x153a5c8c4b509ce) (w 0x1ffc3cb8b910d2a 0x7ac0ef81f30fbe 0xdf41bf871f0372 0x21b40ea8137096a)) (q (w 0x4de0d0819d10ba 0x1f7a0cec2bf05d5 0xc3c5dc41a182c6 0x72c0e487970f76) (w 0x7343cb41d58372 0x6cc3ba87bb0102 0x21643ff81b112f6 0xc041ac471f8372)))) (q (q (q (w 0x2e464ba86a692f7 0x2f2629a83350aba 0xbc417782cd0585 0x2f4e095822517a3) (w 0x1a125eacb030d0d 0x49c4f54bd78996 0x2b9e57384c517b3 0x117a4a8c49b12a1)) (q (w 0x18a431382331742 0x2f6e2dd83889743 0x2f7627684e30711 0xe9a5efc5b70b39) (w 0x13342ac43a78262 0x2c0c1af4be18a62 0x16741dd8b129607 0x13fc27b838897c7))) (q (q (w 0xbb4169866e97cb 0x4343dd83050d06 0xc3c1af4be7820a 0x128c1ff892c97d3) (w 0xdfc2dd8a6c925b 0x2fb62f7862697d7 0x2d4a5f7c66f0d09 0xc3c3434bf18466)) (q (w 0x2fd62cc82ee97e7 0x2fde33382fb0d05 0x2ab257dc5b915f5 0x29b25fcc1c3021a) (w 0x2d4a5fdc37f0786 0x19a45d083110be2 0x2c5c5f58a6d0d0e 0x181443188670b62))))))))) (q (q (q (q (q (q (q (q (w 0xc4620588610c1e 0x219c1c185b114d9 0x183c302831110c6 0xbec342431190c2) (w 0x2ffe16d866e97fb 0x1eea600c2fb16a5 0x4dc20984d30622 0x2edc436852910d2)) (q (w 0x2c445a9431190ba 0xe0c5d085d70be2 0x2c5c53686870cd2 0x2f345bd88610b62) (w 0x4dc205831110b2 0xc465cb8bb70a1a 0xc425bcc1fd16f1 0x16c45cb43118d1a))) (q (q (w 0x2fac084838314da 0xc4609b831110c2 0x2e861bf83830211 0x2732188c31116f5) (w 0x19ba4e6c60f0c0a 0xc42601c5c1041e 0xd2c5a943118d1a 0xc445b043498692)) (q (w 0x54c07781388623 0x6dc4288657020a 0x1b3434d8bad0066 0x43ff87590e0a) (w 0x1dc03a807b0d7a 0x2074429885f00e2 0x21845ee83e90c0a 0x1eec0e6886510aa)))) (q (q (q (w 0x132c209885909e2 0x4dc4348bb70a52 0x1ad203ac14b0622 0x2b401783b3007e) (w 0x11cc03a80af082e 0x217c563851108de 0x2f741f4881d10a6 0x1eec0e6885510c2)) (q (w 0x21a4209885909e2 0x1d0436886cb026e 0x269439b872b0e2a 0x2edc29485590e72) (w 0x2d1a01fc3110996 0x56459f407588de 0x964428805300ef 0x2aec34d84bf04d2))) (q (q (w 0x52c43088550b3a 0x195406883d280f7 0x2b603a86350c76 0x144c056857100f5) (w 0x2bc017803300ea 0x1cac3c6803f082a 0x1d0439b81cd0d96 0x115414985590f2e)) (q (w 0x17bc31386290856 0x207442f860b10ca 0x2f7430288670b62 0x1eec271885510c2) (w 0x132c209885909e2 0x4dc4348bb70a52 0x2fd4264403f8622 0x1ee0828a5680eb))))) (q (q (q (q (w 0x2ea2056c1590ffd 0xd24359403f807e 0x217401f8b6081a3 0x273409b403f972e) (w 0xa4e53c8bec81df 0x21845348ba116f6 0xc4409b803f10aa 0x18aa01fcb6101de)) (q (w 0x156c2ac8b310856 0x4de3318bfc81df 0x2d0a188c3c1179d 0x2d4a1a5caf90c7e) (w 0xd0c5da43b38bf2 0xfe163803e87a7 0x1564350842b1491 0xb1e29487370f02))) (q (q (w 0x2fa209ca730d41 0x17c45f8406d80da 0xd6220ac6270c5a 0xafc57f44178672) (w 0x1c560cf85128d9b 0x1dfa20ac415113d 0x14c12c4759879a 0x18ac34d85e304d2)) (q (w 0x10942bd892f0bde 0x2c62134c3d9131e 0x74c3ef877f866a 0x21441c6895b0ffe) (w 0x26944a980710d36 0x73437186c50e56 0x1cdc39c83a10b72 0x156449787970e82)))) (q (q (q (w 0x9a42158443088a 0x2f7427884e30f76 0x132c434886110aa 0x292601f88570cfe) (w 0x295e04681d10365 0x5640a987ff0fbe 0x19541ba4a738296 0x10d41ca86a10e12)) (q (w 0x10d61d786030c36 0x1ffc21a80ef10cd 0x108421385d9011a 0x12dc2ac838b0032) (w 0x266439c87810966 0x144c39789c30e56 0x215c429885f14e6 0x10d634d885108e2))) (q (q (w 0x1cac25987590a21 0xf6c1d647598e42 0x13dc2d88b510712 0x10f43dd87df10ce) (w 0x10d43cb81cd0396 0xf1c33f886110aa 0x1cdc2ad81b90ab2 0x215c42c84710eb2)) (q (w 0xc540fd4abb8996 0xe5432b85930c76 0x1c2c37686a10d4e 0x1af435d837307da) (w 0x6406680450cba 0x12cc25b85110a26 0x1c84395878d134a 0x10ac2ac87370e72)))))) (q (q (q (q (q (w 0x21642388abb03f7 0xfc40e88531492 0x2efc2e388690996 0x8dc2e0465790da) (w 0x28242d888628d77 0x1c7a376c8650c12 0x70c0e487ff0342 0x217432b86ec8343)) (q (w 0x3540ae8a508caf 0x256c3ef87ff03a6 0x215c34d88510efe 0x26942148071007e) (w 0x73437186c50e56 0x1d0439b87390742 0x11142ac892f0f2e 0x10ac49684430806))) (q (q (w 0x138c1ec82690f76 0x218442a8bdd09e2 0x21a401f88570996 0x100e2f7838881ab) (w 0x219c27f84f70c4e 0x21540e6843d0f76 0x10d43cb444590c2 0x156c2ac8445086b)) (q (w 0x215c26587590e6e 0x216423881fb08e2 0xfc40e885301aa 0x2efc2e388690996) (w 0x7ee1d0859c81ab 0x2b5c04687750369 0x7343ff871f0f2e 0x6ca222c1b90386)))) (q (q (q (w 0x1f7c3cb8163011a 0x70c0e481cd0ffe 0x2ffc1ad44ff8372 0x1eec27b830f0d06) (w 0x2d8a38fc1b909fe 0x1a0c313889f0bf2 0xb1c2ac864f0856 0x12cc4cc87210e76)) (q (w 0x1ffa524c86d08e2 0x14841c1839317ce 0x189c55c889f07f6 0x13dc4b54abb90c2) (w 0x14841c4814b0726 0x2aec49684430832 0x1c8425984b908d2 0x156c3a087370dc6))) (q (q (w 0xc44265886110aa 0xfc42b83a50716 0xe2c524885b0e3e 0x7ec42c88690996) (w 0x15f42ce803f10ae 0x2194304886310aa 0x195c43680d51412 0xeec1d640d590ba)) (q (w 0x1a3437643938842 0x11124b5c0d50caf 0x26e450444458962 0x110c5b649b98d1a) (w 0x21545ee896b1372 0x35401f885710c2 0x66e0cd8a6e92d7 0x189c3dd85f517c9))))) (q (q (q (q (w 0x156c3468a090e32 0x218442a87590e6e 0x2f1a4dcc6570996 0x1a34432857d0c12) (w 0x1cdc39084b30716 0x195c4dc842b0ab2 0x21544b5885908e2 0x21a442e803f10ae)) (q (w 0x212232bc0d50996 0x2d6a424c07114a2 0xe5206ac0d50cae 0x1af432e870b06e6) (w 0x6402280cd819a 0x12dc25985110a26 0x1cdc390872b0caf 0x49c4fa465d8ab2))) (q (q (w 0xe244ad87ff14a2 0x1084212839700e2 0x1ffa385c86110aa 0x14440ac846915ce) (w 0x1c2c1e683e1158e 0x1d0439b86e30e56 0x25ae01f88570ab6 0x8dc13882db16a5)) (q (w 0xc3c1ad835f0d0a 0x25ac0dc84450f76 0x1bb4134869b10a2 0x1ffa4b5c03f10ae) (w 0x11c18e49b997b2 0x1d5c386863307aa 0x2acc28983eb1356 0x49c528475782b2)))) (q (q (q (w 0x217c08287570ffe 0x1d5e01f885710a6 0x11ec2898a510159 0x1d5c26280ad88d2) (w 0x269439b855d076a 0x1b6c49886f31386 0xe2424684250e16 0xfc42b8421072e)) (q (w 0x2d523abc85510c2 0x7543dd87df07a6 0x16f43ab81b9088a 0x263c431892f0c06) (w 0x21442e3803f10ae 0x131a1e9c6ed0d36 0x1a123abc3a10dfa 0xa8c5b18b530cd2))) (q (q (w 0x16f4315838913eb 0xf843ab892f17d6 0x218442a83d30bb2 0x1bb4134886d10d2) (w 0x131a1e9c03f10ae 0x25aa3abc3a3129e 0x24ba1e9c86d07a6 0x127c1c18b3b082a)) (q (w 0x1a043438a6d0cd2 0xfc42b886107a6 0x18240fd886287a7 0x1056432857d0dda) (w 0x215c42a83d30d1a 0x127c1c443d3807e 0x22404289ea929f 0x14443ba89828113))))))) (q (q (q (q (q (q (w 0x22421483cd07c2 0x127c23d8b17142a 0xe842348ba7098e 0x10ac286885d1676) (w 0x84528893692d7 0x14441e684290bc6 0x130c263846908f6 0x144c0a58076926f)) (q (w 0x214403d84c508d2 0x1cac49b841d0d36 0x15743a087370dc6 0x1de215803f10ae) (w 0x1dc0dc84451605 0x215c22786250c3e 0x17945d24937807e 0x10ac2ae80770e72))) (q (q (w 0x1dc2228bd480ef 0xe2449b86810c9e 0x15ec497844f0886 0x2f2c430885512d6) (w 0x217401f885707a6 0x10521e9c0d50a1a 0xf4c5d4441590aa 0xf4e01f8857082a)) (q (w 0x1c364d5870d07a9 0xe2c25d81050335 0x66e0dc814b0842 0x24de350864f15d9) (w 0x16c4113496b90da 0xfb449b49838b7a 0x114524c7bb0e1a 0x144c26784cd09a6)))) (q (q (q (w 0x1cac3ac89a50a22 0x214c42f87370e72 0x24da537c47110ae 0x2b5e2d888670bd2) (w 0x2b5c35c85e90825 0x7f43a386fb0e06 0x1cac3b38781168a 0x163c429885f0e5e)) (q (w 0x134c3dd84cf17c2 0x2b5c5f944138ab2 0x66c3868723134a 0x144428983cd008a) (w 0x133c26987bb0826 0x217c5f0855d0ab2 0x29bc238885710a6 0x156c0e684348337))) (q (q (w 0x1954363443589a6 0x7f430d84390e02 0x1c4437f87070d72 0x144c1f5804507aa) (w 0x10e6429885f0a22 0x2de22f4c61b126d 0x219c35c8b170df6 0x1e042f486558b1e)) (q (w 0x10e4397872b0ece 0x29bc0cd84350f76 0x163c2e38471007e 0x64066419b9752) (w 0x33602284b3096e 0x133421ac4d31491 0x144c02280cd099e 0x1c8439589a50a22))))) (q (q (q (q (w 0x214c42f87370e72 0x163c238885d103a 0x2cc5b940cd90da 0x12b40a18149020a) (w 0x185c23383010d0a 0x1e04390878d0caa 0xfa41f6838912d6 0x1eec1e680450e1a)) (q (w 0x133c26985110a26 0x15742ac84130372 0x21b45fd80cd17c2 0x214c42f886110aa) (w 0x21a4238885710ba 0x21a40cd868d0856 0x35401f83d310b2 0x27d2059c5c710ba))) (q (q (w 0x1794313862b0b7a 0x1cac3c08b150d42 0xf341ec85110712 0x21544368beb075a) (w 0x11c401f885710c2 0x1a3442c892f10d2 0x1a6c18a8850819b 0x18ec38683ed0d4e)) (q (w 0x214c42f8593071e 0x110c1c4848d0b8e 0x215443088570892 0x133c21a419b808a) (w 0x144c022819b0966 0x1cac3c689a50a22 0x217c39b87390e42 0x12342e3847110a6)))) (q (q (q (w 0x215c22484430712 0x2b92022c85510c2 0x7343dd8bf3061e 0x1145d4419b8372) (w 0x113c3cb819b0aba 0x218c49780cd0856 0xf4c42c88690166 0x217406a803f10ae)) (q (w 0x2ce3768a8e808b 0x1052022c0d5008a 0x1145df40cd8d32 0x1a1c13a8c00808b) (w 0x282437686270c5a 0x114059419b9622 0x1a64412404581aa 0x2e1421340b390c6))) (q (q (w 0x3561d0898f0eae 0x26e218ac11314a1 0x13240828021034e 0x1b8c395851108d2) (w 0x11142ad87410e6e 0xf8403884ef0f76 0x263c21383cd07b2 0x215c43088550742)) (q (w 0xe521c7c4cb007e 0xf4e25b84b30032 0x156430e8b770ce9 0x11c43ac87370ee2) (w 0x132c1c788590827 0x215c022886b10ba 0x131a20ac869007e 0x2cec1d080d501c2)))))) (q (q (q (q (q (w 0x2164505841281ab 0x21ac42e841501aa 0x21a401f8857008a 0x19d430c86a08827) (w 0x11c432b44158ca2 0x24e420a8ba8886b 0x156439c873b134a 0x219c434886b0996)) (q (w 0x177c21444398856 0x253450a847b0112 0x2cec1d08bcd174e 0x11c432e448d90c2) (w 0x10e424688591416 0x214c2c784130856 0x217401f8857103a 0x21a442d85c7008a))) (q (q (w 0x1dd4263441390ce 0x104e209892e8873 0x1d445d486510e39 0x269449c86150e92) (w 0x10ac2ac87390e76 0x171c01f84cb071e 0x2eb21c7c58f0c2e 0x1d9c3c386a107da)) (q (w 0x1bec0fe86350dbe 0x194430a86b90ea2 0x171c01f868d10da 0xe3c59d846903fb) (w 0x216c01f88570b1e 0xb1a1c7c61710d2 0x2ecc39d42c7966e 0x11142ad83ed8e72)))) (q (q (q (w 0x215413484ef0f76 0x21a432884cb10c2 0xac416f8b52891b 0x18a431b8aab0546) (w 0xcbc2d3859105e6 0x1a9433a86790bca 0x1e344d289390d42 0x1ce439d84a5094e)) (q (w 0x110c2ac83890e6e 0x1944246842b0782 0x218442a868d10da 0x132c434803f10ae) (w 0x2e9a246c86310d6 0x2942266c37f072e 0x25cc3dd87ff09ca 0x1e2c371870b088a))) (q (q (w 0x17642f886a1084a 0x9a453183890bca 0xfc42b886110aa 0x21b4328869b10a2) (w 0x21a4435848d0d1a 0x13945c4811c899f 0x11140e287bb0ffe 0x1e5c1c480770372)) (q (w 0x1944267844f0886 0x218442a868d10da 0xfc42b886b10d2 0x1234266848d0af6) (w 0xfc42b886b071e 0x1dc4163407790b6 0x1c843c68b82823b 0x21b42388651023a))))) (q (q (q (q (w 0x11c430b868d03fa 0x104c03b88591416 0x114435885d10b6 0x24e420a407790d2) (w 0x156439c873b134a 0x1de34c8076823b 0x144439789391295 0x1bf4595846901ce)) (q (w 0x8c1f389eb0706 0x2d3c26583c700aa 0x21ac06a898f084e 0x16942d38865008a) (w 0x1dc2be81fb0742 0x216c01f885710aa 0x4bc0fa835e83fb 0x2b1449684ef1746))) (q (q (w 0xbcc43088551676 0x1a4442880ad058f 0xb1a056c03f10ae 0x10a41e6851108d2) (w 0x19ec328886d015a 0x1cec39589390cea 0x21ac42e85590e6e 0x10ac42d85a710d2)) (q (w 0xe2422786250c3e 0x1141d0894d0886 0x15f40fd81fd0786 0x218401f885700ee) (w 0x4a456240ad90aa 0xe244f5847703fb 0xf1c1eb83df0046 0x215406a898f084e)))) (q (q (q (w 0x2e02163c3a110c2 0x1cec49c86750ca2 0x2b4163842b0ab2 0x7ec2d285a70cee) (w 0x114435885d0742 0x215403b857d10d2 0x2e3a056c03f10ae 0x1eec4288b5502a6)) (q (w 0x194443687190d22 0x144428985d30c6a 0x12cc39189c30eca 0x6e423884210716) (w 0x194c1f48374871f 0x154384867507ce 0x167421383950b4e 0x12dc1c583af0032))) (q (q (w 0x144439789990966 0x1d643b8858f079a 0x156c2ac838f08e2 0x214c42f87590e6e) (w 0x11c401f885710ca 0x252a00cc85b1412 0x167431d85a70562 0x14441c581050ba6)) (q (w 0x1e3449c84b3096e 0x1cdc39d87210e56 0x11c400c842b0ab2 0x1d2a00cc86510b6) (w 0x169c1db889f07d2 0x24e4259867508da 0x1a943c087870e42 0x13fc3dd8b55065e)))))))) (q (q (q (q (q (q (q (w 0xfb42ad85590372 0x217c347886d0ca2 0x282430b858f10a6 0xfc42b84210716) (w 0x21542be88590032 0x2eac3dd437590d2 0x1dcc0dc84ff134a 0x169c1f686750ab6)) (q (w 0x1a3c436889f0ca2 0x215c1ba83d71412 0x15f442c8019007e 0x2c9a1bac86910aa) (w 0x16743ef838b163e 0x1a9433c85a7066a 0x214443686510cea 0x1a921c7c69d0d1e))) (q (q (w 0x24e41c743958ca2 0x156439c873b134a 0x282c00c83750856 0x21ac42e80ad10b2) (w 0x1dc42a857d008a 0x24fc2ad401990d2 0xf7c2778438808b 0x218442a842107ae)) (q (w 0x2b625881a10f76 0x6603b80190ff9 0x19d203bc3451735 0x186c30e86a1143e) (w 0x1d6208ec651023a 0x44c5ba41a188e2 0xe3e349801886eb 0xd6a209c1e706b5)))) (q (q (q (w 0x1dac2d744158602 0xe3c50444398e06 0x11b61fc8a5e871f 0xb2616484970871) (w 0x109221cc3bd0841 0x4a4262448d87c2 0xb2435044978906 0xfec31342c98d4e)) (q (w 0x110c2d8898f099f 0x16464ad87fe89cb 0xf6c21280710126 0xcbc09f8b548b27) (w 0x1904352850305da 0xc04341864f0cc2 0x21742ad8739134a 0x139441145d38b62))) (q (q (w 0x215c430885517ba 0x113c44f45e9807e 0x140c0e683830f2e 0x2d4230ac85d0f76) (w 0x1ffc212809316c6 0x189c598827507f6 0x13dc1c4844312ce 0x6e40ea87df0c2a)) (q (w 0x215434983110ba6 0x17a401f885710c2 0x16c442e801910da 0x44c3dd41d5871e) (w 0x28d22e9c1cd14a2 0x75441145e98886 0x190c0fd41d58032 0x18562d88b171676))))) (q (q (q (q (w 0x131434282e30c99 0x227a30cc4790cc2 0x186e1c484490b76 0x131230ec44914c1) (w 0x16c454746438906 0x198c11983b28ca7 0x1a1c313862d113e 0x21943f185b1162e)) (q (w 0x26743f143b38d26 0x21941d984430c36 0x218442a81d50d26 0xe3c00c803f10ae) (w 0x34c2e8831c83ab 0x123c1da84750592 0x1cdc28985150aba 0x24c437989c3134a))) (q (q (w 0x7140ac895b0db6 0x21404987970ffe 0x1a54212885b00e2 0x214430d83db07d2) (w 0x125c34b861913d6 0x18c4429885f10c2 0x185442a85790962 0x21b4435869310ca)) (q (w 0xfc42b84cb0eae 0x110c30c861a8593 0x185434985790592 0xfc42b886110aa) (w 0xeca164c4cb10d6 0x2bb21d9c86b0996 0x110c22483890cc2 0x216426987bb0766)))) (q (q (q (w 0x21540ea84cb0592 0x215c00c885d10c2 0x1a2c1c7886b007e 0x8c2d241d58032) (w 0x2b14241864713d6 0xe844a98961022e 0x1f8c1c1886110aa 0xe3c1be83830a16)) (q (w 0x754339803f10ae 0x45e00c869310ca 0xe844c7884d084d 0x1a4c08b88230593) (w 0xfc42b80190d2a 0x208c03d8ac4822f 0x1a5c34a885110b6 0x1b8c222803f10ae))) (q (q (w 0xe243a087bb08f2 0x110c224855909de 0x218442a81170856 0x215c1c7801910ba) (w 0x140203dc4cb007e 0x109a08bc37d0706 0x2abc1c587ff062a 0xbcc17781050972)) (q (w 0x1b8c39089390cf6 0x156c3a087370e76 0x63a18ac03f10ae 0x27ac5a98acb00d6) (w 0x1e6c3ef82c10576 0xf6e15886f10767 0x12e439486c50765 0xac41d2838b020a)))))) (q (q (q (q (q (w 0x1dc433d82f305de 0x193418a81b907b6 0x22641d285950afe 0x215c44f85a70b6a) (w 0x1a4c4368673007e 0x1a5442d869710a2 0xece02c81b2862b 0x44c52889eb0852)) (q (w 0x4fc55787ff0232 0x155c0a04113820a 0x89415880370f36 0x19ec17982ef05da) (w 0x2cb21edc5a70b6a 0x21441ed859d0c92 0xf6e34a885b0d2e 0x14543ef85cb1791))) (q (q (w 0x29440a5815d07d3 0xf6a222c1b50362 0x2144188886d0226 0x1a4c34a885b0d2e) (w 0x1b8c01f8857089e 0x1cec49c87410d8a 0x44e265842b0ab2 0x1bac18e89650569)) (q (w 0x145400085d50b96 0x256c0ac811100e6 0x1ffc0ec84448003 0x215c40e88530002) (w 0x1b14371886d007e 0x269439b872b0e82 0x41426585590e72 0xe2c59384b3019e)))) (q (q (q (w 0x1a5c42886310226 0x1a4c432869510b6 0xfc42b844f0f2e 0x10ac2ac87370e42) (w 0xd0c4d141138996 0x2a9c5aa8b5105aa 0x7140e587ff0fbe 0x113c3cb81130372)) (q (w 0x128c24d84a7062a 0xc442808509094a 0x6442e86931046 0x132c01f8857071e) (w 0x19cc03d811710b2 0x173418b407b83aa 0x11e42f441138d4e 0x218442a8b3b01aa))) (q (q (w 0xf6e1cb8898862b 0xfc42b83151045 0x11161fd8784862b 0x19ec17981d316a1) (w 0x1ffc0a985a70fbe 0xfec4ad85150c4e 0x109c2108071079a 0x123e01f88570b26)) (q (w 0x414326859b05e1 0x12e44f582c109df 0x164c247838b074a 0x1a5c428803f10ae) (w 0xbba247c69510b6 0x19ec25c82f3020a 0x22642d3857f0716 0x193c2478557913e))))) (q (q (q (q (w 0x1b8c390872b1272 0x1d0439b873b07da 0x19cc01f88570ab6 0x632247c69510da) (w 0x2d4c528833f01e6 0x16d415187ff0fbe 0x18ac0a5815902a6 0xfec1fe85150c4e)) (q (w 0x6e42138421079a 0x19ec17982ee81e7 0x15e633985a70afe 0x189c154827516d5) (w 0x24e4277857912ce 0x4141f6864f0e76 0x215c079838b0972 0x216c34b8851007e))) (q (q (w 0x1cdc39587210d2a 0x1cec39089390aae 0x19cc01f88570e6e 0xfb6247869510da) (w 0xbcc0e58b510fbd 0x169c156867b0f2e 0x1cbc313862b1272 0x10844b080f307f6)) (q (w 0x3ce0dc86731416 0x19c44b182db06b5 0x6c40ae87de89df 0x1ffc21281cb14a2) (w 0x10bc59883fb0f2e 0x155e0dc89670c4e 0x3be4b985f901dd 0xfec3cb85d30849)))) (q (q (q (w 0x155e313842f0aae 0xd6c1af82cf1739 0x2d4c2fc8b328af3 0x16543268579059a) (w 0x6e427785570b6a 0x3cc07787ff0706 0x1a5c42886731416 0x1a82077c69510b6)) (q (w 0x24e44d2817f0b96 0x12a425686750ee6 0x9e41ae417f8c9e 0x2d4c151862b09df) (w 0x19342abc579059a 0x169c2da859502fe 0x3bc1c4889f1132 0x215424781b907da))) (q (q (w 0x216401f885710c2 0x1a4c43286731416 0x3be34a885b10da 0x3ce42d80f31131) (w 0x10943ff8a3f14a1 0x144c1e6814b02b2 0x12cc39189c30a22 0x156c0dc80f30716)) (q (w 0x3bc23487590e6e 0x1a5c34a885110b6 0x282c42c803f10ae 0x227a077c6930ce6) (w 0x111453140f3899e 0x215407783ad07db 0x19cc01f885710c2 0xcbc08940ef8d26))))))) (q (q (q (q (w 0xbcc32683590562 0x169c312867b02fe 0x26943a086c50b3a 0x218c39d89390e72) (w 0x214421585590c12 0x44e34a885b0d2e 0x19cc50585a71505 0x40678acc82ff)) (q (w 0x2d22000c159155e 0x2aac1518b5305ee 0x74c1ae40cf8c52 0x28745e482790fbe) (w 0x10ac43685e50c46 0x33e0678a50888b 0x54c0d981d30fbd 0xf341f3851500b2))) (q (q (w 0x5fc22280cf0852 0x110c1c481130c92 0x1cec49c885510c2 0x43ff860910c6) (w 0x1a5c428869510b6 0x1cdc3958739134a 0x15643a086e30d8a 0x3bc22787970856)) (q (w 0x1a4c432803f10ae 0x21b442c86731416 0x33e429881d0c62 0x144452883cd0851) (w 0xe24067846908fa 0x1ffc42a88610886 0x1cac34a885b0002 0x215c22787970dc6)))) (q (w 0x20743188859007e 0x269434b885110a6 0x1d0436287370e72 0x282c077842b0ab2) (w 0x21b434988650ce6 0x19f 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,10491820594001481746895511090589070576117716216165727206995824636416221201),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(12,1089994266803666990),(15,109413823348873),(24,693282995252667918627511648273),(31,11677589550),(34,1697910392007360544),(54,53199119357155448965939336),(58,8597223188074167992470),(59,1139514621251878958),(61,9298167938774834315310),(68,7637735753124997619758),(86,4442380080288389000178277735055393),(89,126458535460910),(99,515043509127709532471063355532),(102,75264561481548871335526446),(103,2810224689522839971931622993404990273297432608),(104,626471413061253001856330997806),(106,69823436044572960352485422),(107,123705729687688),(119,343045006045268553679109873642685789339694),(121,9298244509318241714379),(125,65289853400927223210492040),(129,116560246309013),(132,1013422079767593006),(139,1117015867454570701),(142,37783396492999085485949016),(144,101165472858259),(155,136905506881717),(181,707150362641645626),(182,132503701921952),(187,878304192523108507),(195,131957100101662),(197,8154433759264942268552),(205,616564870247980527037298622510),(206,133603213639846),(208,1022601344229814078840305811543),(234,1008901982096425006),(242,72846193360509896198996128),(251,80273610948643),(252,10994736874783114616842),(253,1044962122311327951),(254,1040449725517127827),(255,873790146729820294),(256,873792345753075846),(257,873796743799586950),(258,124804368777350),(259,14647165183078376472610),(260,873793445264703622),(261,873797843311214726),(268,107214464712872),(275,1035923583082487942),(276,76473450204983129934077998),(284,1121528813870252208),(287,569517102945257209550647640198),(291,13282160193960348811304),(298,1058448728581857446),(299,1058442130840731787),(300,837765199746654346),(301,1053944579064430763),(302,1053937981860438154),(303,1053944578930204810),(306,8929278101547080270018),(308,73148683024787991546142894),(329,596758131887771846590951170242),(345,13429734148749316948012),(346,1378164161628233746),(353,1089973376486105234),(355,4726373432145610715181888992239662),(356,70730683825120790760251596),(392,9298244509318174679241),(394,8966203106094724005934),(420,9334903777295393333294),(421,616567590294136135259359084738),(436,15705358563),(442,62567814839317660263702574),(454,8855265913380808163472),(455,1080987067548925998),(457,69521241478653850850771138),(458,14020088512500852293692),(467,127008090284167),(468,963883583378350214),(469,1035941177416278150),(470,69521130771167260737863874),(473,914318695957905547),(487,132503768924305),(489,846849518089030855946956030024),(490,12175328513094859710474),(493,70730204196260227071967433),(497,981897982156300426),(498,1053955576194228362),(499,1053962173263995018),(500,31606913284470016086925754393640835744232150138906),(502,5111781311226121239412233716981960),(513,72846525446943617089863874),(518,6826079028176972095534),(521,103366442328209),(522,16711647392),(523,102816686669997),(529,8301967189356127182993),(534,132506990485680),(535,132506722107537),(538,3858494444733548274697426573460796666391576610),(540,1049453076279804105),(544,8301989710103513186464),(547,8412728724089973891266),(566,8412710712439840768194),(570,2312442308819152052944432278290450),(578,981902380739747991),(579,1089988771796639890),(580,1089990970819895442),(581,1089990970954113170),(582,1058460275534053515),(587,133605160050835),(602,1094498417932353582),(614,8929206035155875651785),(626,9187564043225576104141),(631,130303940468896),(639,66196326359627127633223705),(647,557137701629962590084555038766),(670,12765709898993713274909),(672,9335079445721964413122),(677,1135030266232520860),(678,932333094467453067),(683,72845455283556073036054574),(698,1621353595046060072),(701,16242229475),(702,133056612294850),(703,136355079839911),(705,1058442130840871051),(712,708154296573971740908388089870),(724,13872496542763753201752),(725,20106703344301110340738612848971055138),(726,34457559077345611443757074),(727,13724918087124272185396),(736,1080992019110232232),(737,1117020816129196200),(738,1117024664621220008),(743,69293514628534381390676508779802746962),(756,8892357580805304344770),(757,1040456870933176495),(761,8670987641972487217325),(765,1135039063399415980),(766,9298226494919463903404),(767,1135039063399170220),(782,1085485721589465289),(801,1094493471136465043),(809,136905372786904),(821,1135043461982863540),(822,1117027414004367540),(823,1135041812513849524),(827,64987068498632369249132590),(836,16711950489),(858,2028448957264014187361744988487686),(859,14647012050793696149510),(861,1080992019110232241),(862,15089733908562725388294),(863,15089887040847405711394),(864,37783396497491139636985912),(865,3514655),(866,3547451),(869,3547409),(870,8966153550553823953064),(871,3449113),(872,3547417),(873,3416349),(874,3514653),(875,3547421),(876,3121439),(880,68917073721256414755258518),(881,3547423),(882,3187015),(883,788217906391629963),(884,3350827),(886,1121524965713494062),(887,3350835),(888,3383611),(889,3416379),(891,3121467),(892,80273610948675),(896,14647165200672710262850),(897,14942313105852063088706),(898,15052993570294320398402),(902,2150183031385254387290908018622474),(903,3285357),(906,104575478007447634317598735),(907,4612208486017445355549),(908,76473450204948487867736089),(911,343046002986592371136253837498485735538721),(912,3383639),(914,1544788004676763680),(915,3514711),(917,3383643),(918,12617752729),(920,3514715),(922,80273610948709),(926,3514721),(927,711649014735487006),(929,1035908187906162790),(930,1089951383434608754),(933,511804786775564539325184919369362346410050),(937,76470978264675920302686231),(938,1080944184179867760),(940,1022601344229710495498919141458),(941,702641815480746012),(942,1116972981198831736),(943,1053922586415644778),(944,132503500562592),(945,9298010295746184970396),(946,3416435),(951,26296350451642499535708185),(955,3579060201952221806617),(958,596757225119548087985425981574),(959,940939013525403965817992208413),(961,1715919842378825750),(966,3383667),(970,5111781311226121239412233716990152),(973,11585118278274758623261),(988,684627416971264024),(1006,12550643865),(1009,126455515013166),(1039,11584965138294637936671),(1040,837749804301860922),(1042,128654538235950),(1043,55617007876323567307440151),(1045,927821796849270862),(1047,963869287847886934),(1048,981864992377716826),(1050,1008886590141939808),(1052,68915929865480813025755282),(1053,64080595611984007657504902),(1055,8892326053408620880033),(1057,1085489020191482032),(1059,977399330800861362),(1060,708164270802527116116778811418),(1063,1135006073687965820),(1094,13087531094),(1100,8634058125577939419334),(1103,9298244509318241714380),(1111,1134987379708313724),(1173,15436726385),(1174,1026942225639678146),(1175,16108011694),(1176,3383583),(1177,9150621011629736509529),(1178,9150666047626010296409),(1180,3449209),(1181,9150593986187708997784),(1182,26599578134303431016497166),(1184,1697910391738859552),(1185,1589788262728417294),(1186,1589788262728384526),(1187,8855473062466563088465),(1188,1035925782508257414),(1190,74962256293719262832951494),(1191,9039931532844889342146),(1192,1026940026213769419),(1193,68916778559838786648817806),(1194,1544801200426909752),(1195,916178996508921041661903650873),(1196,16108011627),(1197,10551947470165694996494),(1198,118208171557006),(1199,4612172457219889520669),(1201,1135043461982617785),(1202,14020088512500382261301),(1203,132506722082992),(1204,118211527385238),(1206,123705729663118),(1207,1139543212648243401),(1208,1121528814205984944),(1209,72844200873391524008960031),(1210,3121505),(1211,1715924790516776992),(1212,1085491219751624864),(1213,16711647408),(1214,963850593868234838),(1215,1085491219751575712),(1216,1292586425543950368),(1217,9187564044322335940742),(1218,2842939),(1219,2580767),(1220,9298010295745849467036),(1221,101167016583337),(1222,9335079445721024839833),(1223,1040449725382910154),(1224,1135039063399211168),(1225,127005405601962),(1226,65892323891216899329704014),(1227,932356186829086879),(1228,3449175),(1229,2810143),(1230,9187573055923462799573),(1231,127005338452110),(1232,103365838479520),(1234,3416445),(1235,1135039059573743740),(1236,932341891634380959),(1237,14315123807345938333762),(1238,138554572242991),(1239,131955221053470),(1240,86441553675596823252877329),(1241,1013412731167121555),(1242,1139547611231617208),(1243,968356393055764614),(1245,14430003350),(1246,932341340804694166),(1247,132503769120943),(1248,986376289995899027),(1249,3416411),(1250,2842967),(1251,1040449725382910094),(1252,9298172437973059895374),(1253,9187528005075795230806),(1254,1121524411997478958),(1255,62871780463815627174445190),(1256,132503769030816),(1257,139104395567264),(1258,126457662914590),(1259,1035945575462789254),(1260,564568667813843078033297686688),(1261,8929260079443331440723),(1262,26599578080260235488051214),(1263,4340866506070945600072466783453198),(1264,16108011715),(1265,128656686170142),(1266,15503745190),(1267,8892344067255361183910),(1268,1121524414145609758),(1269,783706608773414958),(1270,126458200178774),(1271,8265123215508995563547),(1272,842269899086741643),(1273,932347939015483531),(1275,74962293209726508034556072),(1276,16108044391),(1277,134702658117778),(1278,11745435790),(1279,8486340030308973068315),(1280,16711983288),(1281,102816686456979),(1282,132505715417264),(1283,72543814295617704243101838),(1284,16108044462),(1285,9150548926544216793134),(1286,128657893621807),(1287,128657894260832),(1288,9298167939323382202461),(1289,1085491219147604166),(1290,1080987070167130256),(1291,13872514559911175847992),(1292,94905289007684416478355482),(1293,113812742193233),(1294,1135037413930401964),(1296,9298275992726473170974),(1297,977373487780929670),(1298,8486466158039661658246),(1299,87421711761550),(1300,96218677100679),(1301,67707926288481080732336224),(1302,1053944579265749130),(1303,76169189653278357254930588),(1304,623994624443480996675914637468),(1305,9298244482926741102748),(1307,932333094467453063),(1308,1058466322848465038),(1309,72846488503903778604712080),(1310,94018982895755),(1312,103915594293390),(1313,96218677321870),(1314,12617908393),(1315,1085497268072218825),(1317,123705729695894),(1318,9298086821201158496334),(1319,1085491220020134095),(1320,932332543839166510),(1321,14020088508102268911676),(1322,12349259827),(1323,932332544577454225),(1324,1040449725315760270),(1325,8412728729038447247554),(1326,118211594215559),(1327,8412710712439907877058),(1329,74962293209726508034818248),(1330,8412728726839155589314),(1331,968389382498336903),(1332,9187505493132019597506),(1333,68917073721253115616313494),(1334,76171514204269013838266580),(1336,13872496542762007986201),(1337,62568331285066688422592539),(1338,75264635363109006095352008),(1339,12148146336),(1340,8892357587952331268290),(1341,118208238706842),(1342,720663361889640587),(1343,123709555318944),(1344,9150598488137598763160),(1346,1013397887760097422),(1347,87971601793171),(1348,120407261962387),(1349,12617851040),(1350,12349448352),(1351,16712007896),(1352,123709823721632),(1353,8043744272225300602907),(1354,977398780709625990),(1355,1058466322915647686),(1356,1292586425544015904),(1357,29319845722898681519357974),(1358,10551929440923711389721),(1359,101167217688723),(1360,2842911),(1361,123709823754385),(1362,127007620407462),(1363,8117288055794293702795),(1364,73752592532275843088703636),(1365,132506990739625),(1366,29319698144468883111936022),(1367,10551947470165694996502),(1368,103366442328217),(1369,27808651491856696322809878),(1370,8412728726838417309849),(1371,104576695564619044209549341),(1372,76171219020335037466517712),(1373,188591534572931620403518899524245408724871787095375895),(1374,129206845071506),(1375,1292586425275514912),(1376,10551803340134145040406),(1377,5756068777307792465944),(1378,1040449725517127830),(1379,12765709902292852490266),(1380,62871780463815627778539664),(1381,114363102093451),(1382,29319845736440270149648410),(1383,72543850995425226544849040),(1384,96768634388637),(1385,986376289995956366),(1386,29319698112917294823981078),(1388,132506655146153),(1389,12987052816778924392473),(1390,101166412464273),(1391,139100570255517),(1392,127008023134343),(1393,102816686514329),(1396,113813011087441),(1397,114363102478471),(1399,986402681496641678),(1400,15637749920),(1401,123707676098713),(1402,132503769120937),(1403,136904701657257),(1404,69521204589670402503540930),(1405,136904701575337),(1406,1121520017039089872),(1407,1035929081311772840),(1408,133602340454446),(1410,130307229155533),(1411,74961702828338959242297505),(1412,968389378673074311),(1413,1715924790516842528),(1414,11946762406),(1415,116010826219667),(1417,70126220951341723301773506),(1421,4766935778193287541307972288839874),(1422,123709555343519),(1424,8855486620552901755047),(1425,616566683599825468032359530663),(1426,12765561280205473407007),(1428,16711565478),(1429,74961665925842512922607814),(1431,616563661100750440629039333570),(1434,123709354016928),(1436,1585381974309797920),(1437,1040450275608510671),(1438,1121528814205984976),(1440,10551893412126692425745),(1441,16712106200),(1444,133603012108435),(1445,16309420206),(1446,123708816728209),(1448,72844569817314839520952366),(1449,810743601982406702),(1450,8892177415926199820334),(1451,1558330689328922698),(1452,873790146729861258),(1454,623997044324487282064988283088),(1455,299616249518986732073845473305),(1457,1121498023719174190),(1458,4563973012617956007997583623831581),(1459,55617007889872854734422062),(1460,1085496716772638893),(1462,16980508846),(1463,269902967976462551764787347462),(1464,783713756471443502),(1470,2271899778577775247328590166507564),(1471,2271899778577775247328590166507581),(1475,720663361621205127),(1477,62871780481830024878571566),(1478,10551929440373620023313),(1480,1589839395187032124),(1481,1085496718383251629),(1482,16107659438),(1484,40047780529303826022433128359635124306),(1487,103365905457297),(1488,123709353738286),(1491,8929206035155875692742),(1495,14610325769466728251436),(1496,1085494518957662409),(1500,132503500488849),(1501,132503500464273),(1502,37783211944482009621430304),(1504,534854176828931903333271257224),(1505,127008761258150),(1506,29319845686869884500394006),(1508,37782916796570231252451357),(1509,8929206035155875668169),(1510,8929264583050610270409),(1511,9298244509318174605513),(1512,1089973375546343570),(1513,8929264565454598455431),(1515,136905573728345),(1517,75264524651118265860980930),(1518,9187505488733838868674),(1519,1121523315976511686),(1521,70126220951343373106135234),(1522,9187505488733100589209),(1523,41875732786449263796270348227565576215),(1524,136901010129049),(1527,76171514204260216671240372),(1529,136904768684185),(1531,139104932921525),(1532,29319698144468883111927833),(1535,1135041812513849533),(1537,623995835435588178280642674888)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1314897,get4 s1314897 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1314897 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6dc0e9814b07d1 0x107425c8105036a 0x43ff80cf0716 0x2164318881d10a6) (w 0xfc42b844f0f2e 0x1c843a086c50dc6 0x1a4c43287370e56 0x156439c89a510da)) (q (w 0x19cc50580ef0856 0x1a5442d869710a2 0x2d4c2da8aaa8003 0x2d541a1833f143a) (w 0x7340e587bb0fbe 0x1e5c22180010372 0x218c01f8857089e 0x1a4c43280ef0c12))) (q (q (w 0x22641de889e8003 0x11241be86950d26 0x145455081a8819f 0x33c00040ef82b2) (w 0x6442e807b062a 0x75401f8857071e 0x1f7a000c0190d16 0x1eec0dc81cb0452)) (q (w 0x1cac21a40198e32 0x1ee2ad87370e42 0x2822089c2a10819 0x14a442d817f8d32) (w 0x8a642e800103ab 0x148218ac5b103f5 0x216a1c7c4c9083e 0x44368529019a)))) (q (q (q (w 0xfa601f885710ba 0xb1c33a842b1281 0xe840fd85a50b4e 0x21ac328860910c6) (w 0x1a642be886507d2 0x4436852910b6 0x215c434885510ba 0x33442b42c7807e)) (q (w 0xe8433b40cd807e 0x33443587e307d3 0xfc42b8859058e 0x14a442d869910ca) (w 0x336436885d0002 0x10ac0388aef113d 0xb1e2588aad13be 0x2f9c3dd84f717e5))) (q (q (w 0x16741c582c7021a 0x215c30486ed10c6 0x15f44328199007e 0xe2c50d440d90aa) (w 0x69c25c855f00e2 0x1de437187210e7a 0xb1a21ac77b0ee2 0x1d2c33a85a70762)) (q (w 0x215c429885f086a 0xb1e30b8199007e 0x784078855701d1 0x2b2428e851f0112) (w 0x2262d284270842 0x2242bf82ff05dd 0x1de439e855f0856 0x215c2d385b50cea))))) (q (q (q (q (w 0x216c29a87df007e 0x2174000886d0a52 0x209c351408990d6 0xbb415886370b92) (w 0x269449c867905e6 0x1cdc39c873b0f1a 0xda078c1050ca2 0xbe407b81450162)) (q (w 0xf5c2fc842516a6 0x227c313862d022e 0x87c078855f0856 0x16742cf8399074a) (w 0x41408687bb0112 0x19443048863058e 0x14cc298840d10d6 0xfc42b85350fbe))) (q (q (w 0x15f411488650332 0x4294885b0d32 0x12c4436885510ba 0x2fca044c869019a) (w 0x282c26987bb0dda 0x33425880890996 0x21b4294885b0d32 0x21aa044c85d0002)) (q (w 0x1d2a066c31507d2 0x1dc42af8675076e 0x12041c740f18e6e 0x58c5138a51024e) (w 0x6dc20e8aba81ef 0x12e4259810508d2 0x45e1d2838b0b62 0x2d8c0ec809316a1)))) (q (q (q (w 0xf5c2fc8503084a 0x66c44f86270706 0x266439d855f0856 0x16c42ce8399022e) (w 0x58c50488550afa 0x2243ff80f710b2 0x215c29185350fbe 0x14a442d8699007e)) (q (w 0x45e42e886d0002 0x414290841f036d 0x167425c819b88d2 0x19e42d383b112ae) (w 0x214c42f86750e96 0x19ac25741e18b1e 0x3a40e782b90a12 0xe2409280f50362))) (q (q (w 0x109c28e83d714a2 0x21540b188610842 0x12ca074c699179e 0x3a41c584b90336) (w 0x1de439e855f0856 0x3c4390878d03c2 0x163c08b886b0ca2 0x21542be885310be)) (q (w 0x21640b18a090c2e 0x1f7c04487ff01ee 0xfc42b85230a6a 0x14cc434885b0d32) (w 0x21b400085290a62 0x1a6443287e310ba 0x21b4000852910b6 0xdd40d840e990ba)))))) (q (q (q (q (q (w 0x3a426987bb039e 0x215c29180f710b2 0x2243ff8163007e 0x14d43ef852910b6) (w 0x1a5442e800110da 0x2174436852910b6 0x1c42c840898002 0x126c24440e9811a)) (q (w 0x27ac0108ac501ef 0x263c06a842700aa 0x138c24440d58742 0x66e5b68088822f) (w 0xe0c0ca80db1655 0x263c16480d507fa 0x129459d40db8742 0x187c1c486b3093e))) (q (q (w 0x8c41a480db0886 0x16942ce83151762 0x21540cd868d0afa 0x1f7c044852310c2) (w 0x2174000885b0a56 0x216401f88570742 0x39406e8ac481b7 0xfdc34683e68337)) (q (w 0x1b8c424842900b2 0x354215855f0e82 0xe8406d814b0336 0x215c42c885d0112) (w 0x1a3404440d5807e 0x218c346882481b7 0x1a1206ac08901aa 0x131c24f894d05ca)))) (q (q (q (w 0x2f342d280cd174e 0x132c43083a11676 0x1a34432857d0fc6 0x215c42a885901aa) (w 0x33642e8089007e 0x3562ce83c71299 0x73e4d586e507a5 0x2d4a0f0c7270ed1)) (q (w 0x189c115827517ee 0x1cec2af842b0c5a 0x167c1c584b31332 0x342114c5b10b3a) (w 0x19d42da85f50c9e 0xe2c1d8859d1132 0x1c8449c84b3039e 0x214c42f87370e76))) (q (q (w 0x652068c8570b1e 0x3c416e872b16ae 0xd24359864f0cda 0xe0c2fa83cd07fa) (w 0x167444c84210b6a 0x15f442d885310be 0x21ac30b858f10aa 0xf34074842484eb)) (q (w 0xd22074ca730a2e 0xb1e31386b30b6a 0x57403780f50329 0x256c3ff8a510126) (w 0xbc09c42f980e2 0x3ac07c87bb021e 0xec0ca815b0d7a 0xf9c02c804f0a2e))))) (q (q (q (q (w 0xe2417c8425079a 0xb1c2fb85f50d5a 0x3a43cb843b0e0a 0x1b444e180f10c9e) (w 0x1ca439187210dc6 0x9d41c583990966 0x1a4442880d10abe 0x2074429885f10c2)) (q (w 0x185c29587df0a46 0x163c504822910d6 0x15f400085270a4a 0x216c238885501b6) (w 0x217404480cd10d2 0x19ea017c03f10ae 0x12cc0e783b10ea6 0x1cec3908939096e))) (q (q (w 0x217c215855f0e6e 0x8a4435858f10a6 0x22401f8a09005e 0x14ac3ef85250a4e) (w 0x334238885d0002 0x36c2be885b10d2 0x36c43287e310aa 0x2fcc2d88a08805f)) (q (w 0x36c412403b8d1a 0x134c3dd803b10c6 0x12c401784cb1416 0xbe044885d019a) (w 0xba01dc39917bd 0x22434580890d1e 0x1eec38f8bf2805f 0x754436404f89fe)))) (q (q (q (w 0x13a02cc85d0002 0xe84056404f8b62 0x1bc52b87fe8113 0x63c0c8827712e6) (w 0xf7c1eb838901f2 0x6e443088550a42 0x2e2a037c4ff0f76 0x2b656581670a3e)) (q (w 0xcbc31a85c90d45 0x1c8c5aa8765134a 0x1474210838b0966 0x2164056806f08d2) (w 0x13c43586510112 0x15540dc8523179e 0x1a6443285350fbe 0xbc27f87bb10d2))) (q (q (w 0x4436852910b6 0x16401f885710ba 0x1bc0708a50809f 0x1ffc0b181b30362) (w 0x113c2248797038a 0x6e42918059009e 0x216c29a87df005e 0x2174000886d0a52)) (q (w 0x21943f1803f10ae 0x4294885b0d32 0x2c02027c86d10ba 0x13c42e80010a52) (w 0x11c425b404f90da 0x8cc08987ba80b3 0xd1c5b381c306ba 0x13a037c08d0ffe))))))) (q (q (q (q (q (q (w 0x214037408996da 0x8d41a4406f8372 0x1940c980c50182 0x11c425940659596) (w 0x1acc16e8196815b 0xa94155834916a6 0xf9c2fa83fd0c56 0x1a34037842500ca)) (q (w 0x1f7c044844f0372 0x148c027885b0a56 0xbc01f88570002 0x22400c879710ba) (w 0x1a3c027885d005e 0x1a5c4344001809e 0x1b6c4e1851108e2 0x43455981a710a2))) (q (q (w 0x24ba00cc8590ffe 0x111c21085df01aa 0xfc42b80011742 0x2264217885510c2) (w 0x29a429d83c70776 0x15bc5a6856d0212 0xfc42b8ba1088e 0x40f4885510c2)) (q (w 0x434238893c805f 0x4341c589de809f 0x13a41eb88590842 0x132c430885514d2) (w 0x7ac2b640658ffe 0x215c0008ba1088e 0x1be42a8861007e 0x2944044c15d150d)))) (q (q (q (w 0x216c2918019019b 0x14ec5328ab50f76 0x10841e6842700e2 0x150c084856f0776) (w 0x45d0844700de 0x2154430803f10ae 0x70406687fe81a3 0xeec3dd842701a2)) (q (w 0x2e84223856f156a 0x2154430803f10ae 0x150c084802f0f2e 0x12ea017c00100de) (w 0x284a037c511138a 0xba066c3cd0716 0x15f2017c00103d6 0xdf44a6842107b2))) (q (q (w 0xe84531892e81a3 0x45d0844709d2 0x2154430803f10ae 0x1a6c5ae8a0881b7) (w 0x1ffc52889b31502 0x270c3bf853d10a2 0x1e0439487230d8a 0xeb42388759015a)) (q (w 0xe2c21280db10b2 0xdf422083f9080a 0x15bc2b684cb0a9e 0x215c0008ba1088e) (w 0x14bc42a8861007e 0xbc3ef886d10b6 0x24bc1d080d081d3 0x215c0008ba1088e))))) (q (q (q (q (w 0x34642a8861007e 0x2d456481ad1589 0x2e6431585a508d2 0xf641fd83ed0afa) (w 0x2092078c4270842 0xe8406d88630bde 0x21ac32880d101e2 0x111c27484e714ca)) (q (w 0xfc42b80011742 0x14bc318885510c2 0xbc3ef886d10b6 0x2d92068c4cb01d2) (w 0x3c642c80db88e2 0x216c297800101a2 0x3a401787df10da 0xfe44c7892e81a3))) (q (q (w 0x3442b4802f0a9e 0x21544308ba1088e 0x3e601f88570002 0x2e84223863104d1) (w 0x215c42a88610002 0x189c53186ed007e 0x2c141be898f01f2 0x15a4017854f07f2)) (q (w 0x21845d0844701a2 0x401f885710aa 0x3e64c2831a81a3 0x14bc07480d101e1) (w 0xbc3ef800110b6 0x263c05940d190da 0x2e842238a6507ae 0x218401f88570002)))) (q (q (q (w 0x146c21040b390aa 0x111c29c81090776 0xfc42b80011742 0x3a6068885510c2) (w 0x1c4032c1df00c9 0x13f41eb87bb084a 0x45d0844714d2 0x2154430803f10ae)) (q (w 0xdf458340f18372 0x992087c0011742 0xf1c1dd842107ba 0x3c4497810f0212) (w 0x2e8422380e90ada 0x218401f88570002 0x344059863110aa 0xeec54b889e81d3))) (q (q (w 0x2e842238109078e 0x1eea078c85510c2 0x15b40dc84fd00ca 0xf5c21280710a72) (w 0x2b2c243852080cb 0x76c0f7809f0016 0x2bac21280650a0e 0xdf429c83d70ada)) (q (w 0x111c05980e901e2 0xfc42b80011742 0x344318885510c2 0x2ce0bf80d080cb) (w 0x1a644328bcf0fc5 0x15a429c81090166 0x2e8422380d100ca 0x218401f88570002)))))) (q (q (q (q (q (w 0x77c00c406590aa 0x109c2108071079a 0x13ec1dd81b90f76 0x14bc2b4856d09ce) (w 0x2e84223885b0a9e 0x2154430803f10ae 0xdf401787df10da 0x40328869096a)) (q (w 0x6603288690d2a 0x1aca017ca090d1a 0x189c11b867d00ee 0x29a42a085f50c56) (w 0x21845d0844709f2 0x215c000801910aa 0x77c5644065807e 0x109c2d280b500ef))) (q (q (w 0x2e84223862b0742 0x298c287885510c2 0x1a342fa856d0afa 0x2e8422381090a82) (w 0x400c885510c2 0x194435803f10ae 0x25bc44c406590d2 0xbc032837d0776)) (q (w 0x215c0008ba1088e 0x6442a8861007e 0x36c000402f90b6 0x15bc42d84cd10b2) (w 0x1f7c43485410a46 0x111c01785690a8a 0x215c42a88611742 0x1a2c00c8001007e)))) (q (q (q (w 0x600c868f0032 0xd6a00cc6670d09 0x2b242d2402f85ee 0x19616182ec807f) (w 0x1a7a059c5b10b39 0x2e442ad40d18bc6 0x3a6252866e81b7 0xb6c34140f18d06)) (q (w 0x14d40e58bbc8213 0x44e0a98512821f 0x7fa09cc32305d5 0x1a9a070c02701c2) (w 0x126c4a9415b866a 0x59e53383a3098e 0x5560aa81570d79 0x55e2a1853f0711))) (q (q (w 0xa420c7c2990519 0xa2a0c8c28f145a 0x4344ee41cf84be 0x13cc1498a6883ab) (w 0x7be2ed862a83d3 0x1422114c49b0909 0x15b211ac50506fe 0xc1c1ad4265889a)) (q (w 0xa845684269867e 0xa9619f835a84eb 0xaae0da8025098d 0x2862163c1dd06bd) (w 0xa8404f42dd82a6 0xbe60058005052a 0x1f6a183c14f0349 0x1bdc52943498396))))) (q (q (q (q (w 0x14821bac3351432 0x1084214892d00a2 0x300c53a438f87be 0x38426343a594da) (w 0xa644fb43ad8986 0x189414643b1841a 0xf661fb845e87a7 0x80a1eec0f7098d)) (q (w 0x254426343e981be 0x38c17843f9884e 0x103609389c087fb 0x132426283bb0755) (w 0x10be11182ee883f 0x10d610081ff0521 0x11161b5836d132d 0xe8c533849b098d))) (q (q (w 0x12160ba8a2a88fb 0x168a243c1270361 0xe842d2448f878e 0x12d60ba81b28967) (w 0x192267c12f0369 0x2f44113820f045a 0x8b6500890880cb 0x23ea27cc7650c71)) (q (w 0x13fe2c3858903f6 0xe8452c83f91589 0x1416151841687f3 0x14261e383bd098d) (w 0x18e35b86c900c5 0x172287c6b117fd 0x2f42288c26f04f6 0x169228bc0650046)))) (q (q (q (w 0x131228fc023004a 0x128c26245258a16 0x4ac1f4454588f6 0x4ac092897c8aab) (w 0xbaa2bcc1b70aaf 0x109a2aac2ef0aaa 0x1126224889f077a 0x83c106822b145d)) (q (w 0xbb4175812b044e 0x194426f86c08b23 0x123e1cc848e8b27 0x275a2e4ca050805) (w 0xeec4eb45cb877a 0x54407681808b9b 0x1f403f879281db 0x201403c879c80fb))) (q (q (w 0x5343f2407d80fa 0x1fca0a8c871100a 0x174e43f8815029a 0x1d122eac5350ab5) (w 0x17d6482800d000e 0x185614d8295000d 0x186614d82951071 0x186e145826b04bd)) (q (w 0x21e400680071041 0x8040ff828a8c47 0x18de10c800d000e 0xa34145805116b1) (w 0x19562388acc8c73 0x18da311c0110c45 0x3439f46378022 0x203c008880f000e)))))))) (q (q (q (q (q (q (q (w 0x18b42008a1c8caf 0x194438b44018c52 0x25c100465d88e2 0xa64145828f0496) (w 0x8c04e8226812f 0x19b65e183a88497 0x2e1a338c4710e2d 0x17dc1d841d783ae)) (q (w 0x10cc21e88be8cef 0x14a429587f88d63 0x5cc0b788348d6f 0x76c0da46b990ee) (w 0x8542f889f683b7 0x11fe23f81788d7b 0x1eca360c49b0a15 0x1f1a363c7f709be))) (q (q (w 0x170a364c8e909be 0x29e431646df8a12 0x1bb6290869e8dcb 0x107426443e587ca) (w 0x5be0b784868def 0x26da243c22105e1 0x21e0978081010e 0x6da37dc54b0811)) (q (w 0x149237ec3e90146 0x14961be83830912 0x1adc3f4853511d5 0x1bfe52688c08d6f) (w 0x1c1e3d886510f59 0x1522384c65111cd 0x29fc2a745498946 0x1a6c12e470b8ad6)))) (q (q (q (w 0x1c46392805884bb 0x153a38cc33706b5 0x284238ec37d06fe 0x1c7454846b78d6e) (w 0x1c96186835e8e3f 0x1a6c34b857d0b3d 0x114c22c83888e4f 0x84013828e88a7)) (q (w 0x178c349857a88b3 0x411188108e5f 0x2c823a3c60d0c12 0x1d263418685078e) (w 0x19bc252837f1645 0xdf4232474b8e92 0xe0c22f446388c6 0xcf619e835888cb))) (q (q (w 0xdfc1bb8a79179d 0x1d4e186833c8ea3 0x14522b4ca790ad1 0x116c1c4475787a2) (w 0x1d9e24f84468eb3 0xeaa3b4c9a50e45 0x1dae2448ba7000a 0x19fc11d83c70b89)) (q (w 0x1e1629488088eeb 0x61a3c6c6991025 0x182440847978d26 0x1a4c40987970b62) (w 0x1f7e18084168f77 0x1ba3f1c1ff1651 0x13543de406f88e2 0xac1d647fd9106))))) (q (q (q (q (w 0x1ffe1e185c4875b 0x207610a827913ed 0x208e47684d10459 0x209626884d50f91) (w 0x20943eb84d311ed 0x232426f87c4904b 0x209e17e835e8f8b 0xff454348498536)) (q (w 0x39c16143fd824a 0x1702322c2d30c8a 0x7fa1e9c3c307a6 0x235a426c17102ea) (w 0xbaa3e2c8250f8a 0x1914176485185a6 0x214e1808b43098a 0x1cfa42ac9b712f9))) (q (q (w 0xef457c48578252 0x340ff48598986 0xa541a2835890b7 0x217e029828a90bb) (w 0xbbc17580df0585 0xa2c11189f690c3 0x218e106826b04f2 0x195a432c3c5006d)) (q (w 0xa3a434c343067e 0x2ad44bf485f90be 0xa8c32b489986fa 0x117403e492d8552) (w 0x12942e449378896 0x172634384010d06 0x18ea09cc13910c1 0x786238805903c2)))) (q (q (q (w 0x18ee2e583d3084d 0x1002224c37d0891 0xc3c579493d8b7a 0x130c1de8686861f) (w 0x25060928a02927f 0x1f124a5c09113e1 0x1c4a4a8c4cb0d0e 0xefc01b46e98dd2)) (q (w 0xefe26381470056 0x3ac158864f05bd 0x26940c083190d4a 0x1c4e19a86d30de6) (w 0x3822bec3710af9 0x12f411440e186de 0x143e254850e8453 0x2c822fec58b0bf9))) (q (q (w 0x184c4e649578b12 0x155e097855692c3 0x11b2134c1e304d1 0x4441c446d86da) (w 0x46608c81d69073 0x63a0ebc2150ced 0x4c42434677849a 0x25ae1e08bca890f)) (q (w 0x24fa2bcc95d0af1 0xe0c220493f89da 0x11d61b384748883 0x2fe24b7c00517a5) (w 0xd94386497389a6 0x1c36500874886cb 0x24f235ec20d0d79 0x3c1c74749841a)))))) (q (q (q (q (q (w 0x59e0048166871f 0x29a2d5c5810b55 0x20e2052c0a50006 0x13b426640a78432) (w 0xec610a83b09073 0x188a31dca430c75 0x84584462390f2 0x2b4328895490f3)) (q (w 0xbdc1a08358927b 0x1ec24bfc63712ab 0x1f924c2c8c50866 0x97a4cbc7910866) (w 0xa2c42f89a384de 0x26ce17b83589357 0x26e617e82f70c6d 0x15a24e0ca691685))) (q (q (w 0x273654b89c58e3a 0x28724eec13305d9 0xf444af49df86fa 0x27c60928a9e92bf) (w 0x21824fac2cf05d9 0x141134a038d16 0xb3c09c8a0b8586 0x16242c586289423)) (q (w 0x23141c889149437 0x287e35686288723 0x147a513c55f1015 0x86c4fb4a2b8c92) (w 0x841774a2d8446 0x277e4ef85c2945f 0xbc251ac2230e19 0x16c5124a3f8582)))) (q (q (q (w 0x3410c81fe9487 0x293651a82ee9493 0x2b2528c0570c71 0x17842be40ad9332) (w 0x167c5e185c494a7 0x2986338880894af 0x299640581f30f25 0x2a1a536c9f10021)) (q (w 0x43a537c1250242 0x29d619a8a738ca2 0x2b7a53fc08f084d 0x8ac09c4a8383a6) (w 0x2ab611588609543 0x1a0a55ac1d30549 0x8840ff4abb8b62 0x4ac21a4ad18aaa))) (q (q (w 0xae41754ad7824a 0x1a0c16982ec95bf 0x2b9e434835a95cb 0x10d2575c3350729) (w 0x18540068aed8022 0x2bbe14a829b0432 0x185400680110e85 0xbdc30ac29b052a)) (q (w 0x443ae4af391f6 0x2424580c007001a 0x19b633685a49607 0x2892090c1250241) (w 0x26f2582c00307c2 0x2745688ad70242 0x1644644121888a 0x236256bc8f511b6))))) (q (q (q (q (w 0x140a583c8d50ca2 0x11433d4b09942a 0x2c4610d82ea808b 0x2d0a58ac3cb0071) (w 0x112c0fa4b1789c6 0xcdc31b4b19889e 0xa8c3ef4b1f8672 0x1a0c2528bfe9643)) (q (w 0x1d4c2de897b151e 0xadc15f80a70552 0x1d4e59083011402 0x2c06e825d0659) (w 0x2c8e34d857c84bb 0xbb2522c2a91489 0x8c409c4b278246 0x2cb62978b5e9657))) (q (q (w 0x672598c0290265 0x26e2366c6cd0456 0x19444854b338b0e 0x17d2485c909120a) (w 0x443ae88af0ca2 0x242e4858007001a 0x1c00680110409 0x88c52b4b378b0e)) (q (w 0x2d1615b80a6967f 0x345a3c01103fd 0xa5420b4b4d8432 0x2d4624f866e969f) (w 0x2d564918651123d 0x2d5e3fb852f11d1 0x10e25acc21b163d 0x108221cc5c10786)))) (q (q (q (w 0x109a1c9c39306d6 0xa9c5a24b5b8056 0x5941964b618542 0x2d141764b638676) (w 0x169210ec027043a 0x12fc0994b239646 0x2d9e028873e96cb 0x13244dd83bb14bd)) (q (w 0x135402c4a5f898a 0x215e243885696d7 0x1a1a011c023145d 0x4ca1e0c3c30782) (w 0x19ba517c4e909fa 0x25ea5b9c2bf056e 0x3741764b758272 0x2d9a5bbc2bd065a))) (q (q (w 0x277c2004b678042 0x2de609482ec93bf 0x10925bdc22305d5 0x2d1202dc05300b6) (w 0x2e0617682ef043e 0xe525c1c31f06b1 0x18b24bac55b12ea 0x3c45474b858896)) (q (w 0x2bea5c5c5bd1713 0x3c618685b901e2 0x1ee2186c12f085d 0x1c3e6800d0022) (w 0x1c3af47b98f9a 0x1f3647f8011001a 0x2bee00880070401 0x4400680071055))))))) (q (q (q (q (q (q (w 0x18344864b8f9172 0x5343f44b918c22 0x2e660d2895b172f 0x2e6e43e860910f5) (w 0x16c45cec68d1721 0x2e864df80010d06 0x8645d1c1ff05d5 0x4400680070546)) (q (w 0x2e842c68667014e 0x2bd61ac82a315ea 0x345d0c0071745 0x2e9605382190022) (w 0x3405380111741 0xd1410c8673045a 0x1a0a5d0caf50682 0x2e8457a85bd0d52))) (q (q (w 0x197e32f868295eb 0x2e8645a83d111b5 0x2bd25cbc159172d 0xf445594ba78602) (w 0x2eae50d86369753 0x2d4c5d6c60d0f99 0x1acc14f82a305ae 0xb5e3468aab0c52)) (q (w 0x45a9c2f71759 0x4400388349767 0x7243c74bb5801a 0xa7c5d94bb78396) (w 0xbf45d94bbd8466 0xc00483ac977f 0x162c4dc8bbe875b 0x54c0ac87da9373)))) (q (q (q (w 0x2f1e0a787e0977f 0x1ef4400810d10e5 0x17dc5de89b89797 0x287a16bc68d05ae) (w 0x70c3d149b9869e 0x3400a4bbd8382 0x2ed64768bb4979f 0xa7c555868d1765)) (q (w 0xb5c35586290546 0x1c3a142d79372 0x23ec00680110d57 0xb5c50f83589373) (w 0x2ece1a0835a943f 0x2f8a5e9c0110be9 0x15ac176844b097e 0x1ab435782c30c4e))) (q (q (w 0x77c1ad8a6f0682 0x16741b582d70d22 0x1ab6345868d0afa 0x1e40e084d5009d) (w 0xe8440987d111a2 0x22f42ce86ad131a 0x246447f87a91236 0x184c3068b911146)) (q (w 0x1a2c346857d174e 0x287c14f8001055a 0x1abe5088afe8d5b 0x1834471498d86b6) (w 0x1a3c00086ad17ab 0x283c50f829f0d1a 0x1ab650f829f0d1a 0x2e4446881fb1179))))) (q (q (q (q (w 0x137c56684710c26 0x54c1ad81d90fa2 0x1fc41a081cb0a56 0x1f3448c87a91236) (w 0x1a342be8ba70c1a 0xa8c15682a90d16 0x287c14f86ad0002 0x21f20e5c2d71506)) (q (w 0x1a340e582d78c1a 0x287c14f86910002 0x4346868f17aa 0x1b720e5ca1f053e) (w 0x23440d284d1015a 0x56403c81c50716 0x1ea4409859d03f6 0x184c3068b91117a))) (q (q (w 0x183448c40ad855a 0x2f66306891a9507 0xb5c2be8a83015a 0x1ab400081cb17aa) (w 0x1a3c3458a1f053e 0x2b65d3868d0d22 0xd720e5c44f0c59 0x12944b146ad83ba)) (q (w 0x16bc377876c92c7 0x1a02162c2c5056a 0x22f22c6c58d0b12 0x2b422d7c6130c1a) (w 0x109a377c94b1282 0x26622380990736 0x69207cc0f90a29 0x111e0ac839b80f2)))) (q (q (q (w 0x1c0a3b6c1df0365 0x14c438247038a62 0x14cc38145318a66 0x5960b2897c8a67) (w 0x1572381c577119d 0x57c53e47058a52 0x3861ef80e09283 0x2eba27ec4fd0d09)) (q (w 0x5343f34207840e 0x287e226856e9297 0x145253ec699118d 0x20ba2e8c6a70ba2) (w 0xb6c1a64a838686 0x8e6225823895a3 0x6a2541c33f1505 0x1c125d7c31b130e))) (q (q (w 0xed435a4705887a 0xf424c80c9002e 0x156c2ae86a507e6 0x60c0c081a50346) (w 0x1b54361873d0f02 0x14d418c86f50de2 0x2f1201ec335029a 0x26fa064c1590a52)) (q (w 0x632166c2cf059a 0xf1431643b584e6 0x7451143cb8796 0xb5416c81430282) (w 0x50630188ce803b 0x1804301870311a1 0x126630488ce87e7 0x2d0235ac5bb0dc9)))))) (q (q (q (q (q (w 0x10141c447038dc6 0x72a202c62b140a 0xa8c5b44a23855a 0x2f5634988d096d3) (w 0xcd40874bdf8c1a 0x2f8e29486a497c3 0x1012132c1f304c9 0xf4459244058946)) (q (w 0x18b42fc8bda97cf 0x11543ac4bdb8c56 0x91418b475997b6 0x14ce299874c862f) (w 0xfa23a6c105155d 0x10bc175885f08b2 0xb4c3a54bdb8446 0x217c0e74beb8e1a))) (q (q (w 0x197c1e386ba839f 0xf1c34246bb936a 0x26d65fb86670b82 0x18b25f6c6131161) (w 0xbaa22dc5b308b6 0x256a5f8c2cf05aa 0x86c4304bf380fe 0x83c00e82e897eb)) (q (w 0x2a64223401d859e 0x17243144bf98a52 0x10413380628b93 0x1a9c083810b07ea) (w 0x269456081830636 0x1ce437186d70d8a 0x1060a683350e82 0xc042d8829f15fd)))) (q (q (q (w 0x1fd432887f880c7 0x25644fc890c820f 0x246430588c08217 0x25664a2855e84cf) (w 0x12ea4fcc6091235 0x14c21b1c36306ce 0x25c225dc55f0876 0x22fa298c27904e2)) (q (w 0x205a5fdc60b0c02 0x1e5e40a8797023a 0x1ac43ce84310f55 0x2c842de8b448d63) (w 0x53c32a4bfd9712 0x1e443d087ad09a2 0x183c47d46558f5e 0x162444d88b91626))) (q (q (w 0x2a6a44dc5870702 0x13e436d4a9b829e 0x2dca27cc30708e2 0x10cc4594b138952) (w 0x2ffe2ad855f0a52 0x1a0c25183c70a05 0x14a43884c018d0a 0x92414b828c9807)) (q (w 0x1834308807a852f 0x20a445988c10a52 0x1fc0d34c05910e 0x30144624c07821a) (w 0x2bea604c0010c26 0x16257dc219001a 0x14ac03d4c0b9336 0x24643f888a11082))))) (q (q (q (q (w 0x2a6e2958a9a9083 0x22fa482c90517a5 0x244a5e9c6130c0e 0x14a43d049f993f2) (w 0x1e1440d4c0d8f62 0x1fcc0a788e48f0b 0x22cc0a987e4981f 0x1cac4d2877e9823)) (q (w 0x305610f88609827 0x16062c285810ce9 0x1a8435283f116fd 0xdc41b5859c87e3) (w 0x2dfe5a28afe8b0b 0x21020b2c16902c9 0x210648d88e309a2 0x2f3e0038011179d))) (q (q (w 0x5ee001800502f5 0x2e8a60bc23110c1 0x8bc1774ba38406 0x1c0438d843e845f) (w 0x156c24883af0a4e 0x16041b184b70972 0x24c449c89990e6e 0x13445578ad50dba)) (q (w 0x2dcc342436382b2 0x240098744875f 0x22f42f388be887f 0x1c008875a8923) (w 0x17bc59e4527801a 0x1c00887548b03 0x14a44714701801a 0x8bc0a3471b923a)))) (q (q (q (w 0x30663318682845f 0x160240fc245103d 0x1a1c27b8be50bd2 0x18a2182c3050b62) (w 0x111c3ce458184f2 0x6fc5cc4c1b900a 0x22cc40487e900fe 0x26041834c1d90ea)) (q (w 0x7143c8452b8a56 0xb744744c1f837e 0x220c48d89290fee 0x308e0a68a189843) (w 0x220c49487f71032 0x309e1838c1c984b 0x2f060918bc1164d 0x30a61078213055d))) (q (q (w 0x1e4a5dcc1ed1771 0x20021a4cc1f0692 0x1f82615c87100fe 0x30b65cc8c27984e) (w 0x21ca617c1bd0fd5 0x181c3aa494b9296 0x30ce42088d09863 0x2fe261ac8691561)) (q (w 0xa8c1ac4bf9838a 0x32c24a82c4986f 0x1e6c29e877f0d4a 0x1bcc4e189a50302) (w 0x6f418386db0da6 0x1ed2065c33500f2 0x1f0c3e387bd17e6 0x340038830858b))))))))) (q (q (q (q (q (q (q (q (w 0x197c43044958022 0x1eca2dcc21f0b72 0x1f6a32fc1c3037e 0x30e632f87b50392) (w 0xd6c1ac82ad03e9 0x2cc606f8b309877 0x230a380c9030e01 0x125261ec7c309be)) (q (w 0x34355449591be 0x30fe26f88828d57 0x1b2461e82c517e6 0x1ebc26f878e858b) (w 0x156c2ae8c3d0866 0x1ab615086ac8867 0x2a4e4398a930631 0x2edc3d981cd0f21))) (q (q (w 0x31061a286ac976f 0x1c6c4918b69109d 0x1834303842b0a52 0x24c439b855f0ab6) (w 0x1e43cc450d8a1a 0x137c4944b69834e 0x30ac6134c438fb2 0x30fc3de4c279002)) (q (w 0x1f0c0a88a9c9857 0x311629a87f6987f 0x311e3f285351189 0x5642238a9d0f1d) (w 0x2a745e58b68953b 0x14a44c24a9d8962 0x1025b4c55f0ab6 0x2fcc3f288c51052)))) (q (q (q (w 0x310a624c7410dc6 0x2362625c4330a52 0x1c02626c7d909a6 0x24a2627c2a1055a) (w 0x312c5b44c45988a 0x1e7c1cd88069897 0x30ce3068c328737 0x2aba628cb190c55)) (q (w 0x79c392450d8a1a 0x79c1af4c53854e 0x2e2262bc2a718ab 0x83c1158237033a) (w 0x2fac177419d85fa 0x30f4218893498b3 0x316e2a9855b0aba 0x31760e281cd0f69))) (q (q (w 0x31743c981c30f1d 0x1d8617e876098bf 0x318613f8c0917d9 0x318e3e181c90fc9) (w 0x7263e981c90fe5 0x1a92632cbf110c1 0x319e46c88d7160e 0x140c2f283c1148d)) (q (w 0x1a1c32784a50d42 0x402634c5b11576 0x6360c681930956 0x64e2948a99155d) (w 0xd6c546833f171d 0x89409944ab83ce 0x2a6657f82eb05da 0x2e7a635c6990b5d))))) (q (q (q (q (w 0x12ac03e4b9f8686 0x201461f810d034e 0x8b405344ab826a 0x7541c5803e98db) (w 0xfe13f87a900f2 0x183434c857d1722 0x1fc2638cbbb18df 0x31c6638860d0d32)) (q (w 0x31c43c6c60d0f19 0x1a5429a8c6b0856 0x1ea2638c27f02fe 0x18345048c73889e) (w 0x1c403c8699084e 0x4344b981a70716 0x157c3a086e304fe 0x31ac638878d12e7))) (q (q (w 0x1fc45cf87cc98e3 0x31bc156869918eb 0x10ac0bf86950c1a 0xbdc29a827f12e6) (w 0x31c63c68c6b18e2 0x2b9c17b82750cad 0x30e462e81c30f26 0x195e09a8c710372)) (q (w 0x2e3c01682a100d9 0xbcc17b81e7027a 0x30fc255807100fa 0x4d40868c07034e) (w 0x1b63098804805b 0x1d0436886e3005a 0x2a32016c6570ab6 0x31cc213413d83ce)))) (q (q (q (w 0x28e450444ab9472 0x183425c838b0956 0x156c39b872104fe 0x4340d3807100f2) (w 0x195c2ad87410dc6 0x1e5a016c78d005a 0x1e4c20a8819079e 0x30e462e81c310d2)) (q (w 0x4d432b802d0372 0x12ae30988c4805b 0x195e30686991239 0xcfc24a402d805a) (w 0x64c45946d18686 0xe64564478d90e2 0x19a417585e90a06 0x2eec5c48a8f05a6))) (q (q (w 0xe661808abb0b62 0x157c1db8533048d 0x1b3c39b86750062 0x69c36e89311272) (w 0xf3a018c1c300f2 0x19440188c0d03ce 0x1a4c473839911d2 0x184430688e111c6)) (q (w 0x4d4258827f0c2e 0x237c2a986b7021a 0x14a446e888f1122 0xc430388e48063) (w 0x154c29486b70da2 0x70c08686130f1a 0x1ac44ac4031805a 0xd1c209424780fa)))))) (q (q (q (q (q (w 0x12ac309878c876f 0x134c0e1802d0827 0x2bd45e94533821a 0x31a23cbc3010a66) (w 0x282438d891d1616 0x12c42a9827f0c1a 0x1a4c0168b91111f 0x134c0e181350d16)) (q (w 0x4c1cc48dd8602 0xb6c1698c3b1532 0x280455d85b11712 0xc403d43998602) (w 0x247c47288a5108a 0x181c1cc88df9246 0x9fc2c7888f0b8e 0x12c40e181350aa6))) (q (q (w 0x23743cb840b0602 0x1c423cbc4d3005a 0x245447089110062 0x134c016810d0386) (w 0x1e5e46e87970c22 0xc043cb8af516d9 0x2fe41b1479784fe 0x2474471891b10fa)) (q (w 0x1a4c447c60d0c0e 0x70c01685330816 0x1a2c3cb810d09a6 0x113c54e87a091bb) (w 0x1c403c838b084e 0x1b8c39081a70972 0x13a4acc7410e6e 0x23ac3d88a3980f2)))) (q (q (q (w 0x1adc0188bbb124e 0x4d42a989590ab6 0xb446e810d0386 0x237a54ec53309a6) (w 0x134c01688dd0386 0x183430885330816 0x143447548df8c0e 0x156c17b8031110a)) (q (w 0x14cc46f8959153a 0x134c0e18135005a 0xc6347802d821a 0x230402c899b155d) (w 0xc430988711166 0x237408684d30386 0xfc05583628063 0x2e44471891b10fa))) (q (q (w 0x1834215868d0afa 0x4d430b89590abe 0x102c08684d30386 0xc45b683638d1e) (w 0x9fc3cb88dd005a 0xb2018c697005b 0x14a403d450d8d3a 0x245441e889d1222)) (q (w 0x1c6c388453391c2 0x183434d88e31232 0x2394601891e8f2f 0x14343cb483d9246) (w 0x43426981c30062 0xb60168691005a 0xbbc1758b310b49 0x12c4497821f0aee))))) (q (q (q (q (w 0xbf409a827f1412 0x1d244474031805a 0x184c01882a90d26 0x43426981c30d2a) (w 0x10ac6374031805a 0xd641a681e712e6 0x134c0e182a906be 0x31ac17e820d041e)) (q (w 0x15ea286c02d0062 0x5fa447c20f182a 0x14ca286c27f0a1a 0x184c56c86110c1a) (w 0x2376303883c913b 0xc4447850d113a 0xbf408684d30386 0xc6345802d805a))) (q (q (w 0xd8a286c68d0b5d 0xb4018850d174e 0xb613f802d16da 0x1a743cb40318d2e) (w 0x43426981c30062 0xb60168691005a 0xf41ac83430fcd 0x222c46588730546)) (q (w 0xc641788d9105a 0x107a1b1c4a50989 0x143617784c90056 0x5423cbc60d11a1) (w 0x223e0d381a300fe 0xd6c1ac82a703e9 0x2276106820f069a 0x1b6c4e1875717a9)))) (q (q (q (w 0x22c40ac852917e6 0x1d5e46388d910e6 0x2d0c34184ed0b81 0x2abc60e44ed8602) (w 0x237e3a086e3184e 0xd0c1ac82730329 0x188c2948ab292b3 0x316a4b9c495109e)) (q (w 0x237e2a986b711be 0x1cac61687151839 0x316c3a087370dc6 0x1c562a986b711be) (w 0x1cdc2af8c4b0d91 0x1f435881a51262 0x6540cb814b03ce 0x310c06486c8832f))) (q (q (w 0xf444b9499b9856 0x25ce24a8b8f0f9a 0x1e8254ec3cd1565 0x157c5b4898517fe) (w 0x2ffa56cc9310e6e 0x312c60688eb0d92 0x2b6c6104ae78866 0x1b6c49886f30e6e)) (q (w 0x2b3256dc5530d6e 0xb146138c1d02b2 0x4d42a986b715b6 0x137c56642c58386) (w 0x188c581852902b2 0x2bd60e18495109e 0xed61a183550769 0x251603e894515cd))))))) (q (q (q (q (q (q (w 0x1e364628c3d0f19 0xbb40828b0b8c26 0x192c4238b429663 0x165c32648478c7e) (w 0x19f42ce4b698d06 0x16645474bd58986 0x2da431e8bd5097e 0x2da642382ed1652)) (q (w 0x2f5617384bf0b49 0x1d25ffc5990991 0x19045a1868317aa 0x1d64238b690c92) (w 0x2cc60e181351661 0x2eec03f8adb034d 0xb9c4a2878d14ae 0x2da60e18135020a))) (q (q (w 0x2f56151858106b1 0x65e1a1806b032d 0x309c60e80791891 0x316c601c367185a) (w 0x65c35b871515b6 0x129c25180a717aa 0xe742cc850b070e 0xbbc26484c5136e)) (q (w 0x19243258ae116d2 0x1d459882bb0582 0x1a543ab81350aa6 0x65e34981c3005a) (w 0x130617284c10b49 0xe24263859912cd 0x8545d882a30a16 0x13041788bd30e2b)))) (q (q (q (w 0x11a423c864715ea 0x1d5c09a855306de 0xbdc0e1802d0d2a 0x2b6a260c1970602) (w 0xa8403f81a7173e 0x4d44a2878d12e6 0x129432649738386 0xe742cd850b1663)) (q (w 0x130417884c9098a 0xb43ab81350aa6 0xc044b981050386 0x1a54349819705ee) (w 0x1f44a18ae6873b 0xd740ca81e70296 0x156a260c34300d6 0x1adc56d82c51806))) (q (q (w 0x128c05382a30982 0x16244db84cb094e 0x167c57084c50a16 0x192c1708a571786) (w 0x4141ce82c10c92 0x65c17b830112e6 0x1a543ab81350aa6 0x65e34981c3005a)) (q (w 0xd844488c4910dd 0x7d42ad80ab0eb2 0xd7c1ac83430d6e 0x13b415184cb09c6) (w 0xaec3208c6d1686 0x19cc1808a0115fe 0x1d5c09a855304fe 0x65c0e1802d0d2a))))) (q (q (q (q (w 0x25cc082850c86c3 0x9fc57f82bb0c96 0x70c01686950eae 0xe761b081970d26) (w 0x142c1da8a0517a5 0x11e41628af50202 0xeb40bd8a5d08d2 0x9fc1788949000a)) (q (w 0xb43ab81350aa6 0x25cc08281970386 0x1a4c1b0839d05ee 0xd9c62443ad8d2a) (w 0x1adc1628c27183a 0x9e43a081950dc6 0x27dc2af80ab04f6 0x1e54151842b08be))) (q (q (w 0x29c5e981c30aa6 0xe1c1c184a70946 0xe7c265817b0a16 0x192c26484c5083e) (w 0xbdc4b98105075a 0x1a4c0cb8361073a 0x1a543ab81350aa6 0x25120bdc1c3005a)) (q (w 0x41403a889d18ae 0xbf42a9821f05de 0x8c43228682832f 0xb1617682ef0a1a) (w 0x91c1b0c2a90e91 0x24fc1d584c30996 0x4140988693108e 0x154c44e8c53058a)))) (q (q (q (w 0x2272123c19705fa 0x1432162c2a718aa 0x251408282ed0c96 0xbf40cb8247058a) (w 0x4d42a9875702f6 0x5ee34a802d0386 0x34c26c84dd08e9 0x1cdc40f85130ab6)) (q (w 0x24c41f586f31386 0x2abc55980c90db6 0x34e0ac85290386 0x4f439e87050f3d) (w 0xc43f386f511a6 0xaec053803d103e 0x34c08282ed0562 0x2334439869311a2))) (q (q (w 0x2364416888b1196 0x65e31881c3118e 0x1e843cc881f0f51 0x9e4628424780f2) (w 0xa8c4bd835f0686 0xaec053864109da 0x9fc500807515fe 0x17a407e82de86cf)) (q (w 0x18940fd83710c7a 0x7ea07ec33f06b2 0xb7e1518625166e 0x1b4442780c90c45) (w 0x3f416f83590686 0x2a743cc40fd8856 0x1c403c84290f42 0x154c35b8adb034e)))))) (q (q (q (q (q (w 0x191c59d42df8386 0x1ffc50a81fb1276 0x2b2427f82df01fa 0x2bfc175858f0742) (w 0x70c09a855304fe 0x1a4c0168695032e 0x12cc5c840fd82f6 0x3f41cec2e70c92)) (q (w 0xb40cb83670d26 0x41409a869502f6 0x263c1fd862a81fb 0xb2622782ad0592) (w 0xd6c1b3c33f1491 0x24721cfc13d03ce 0xeae43e88e30192 0x9fc57f82c91411))) (q (q (w 0x65c34980fd073a 0x3f6016869502f6 0x299a1cec64b1589 0xbbc1ce82270c96) (w 0x35426343ad85da 0x65c07e83ac876b 0x5ec34a802d04fe 0x21cc06988d081fb)) (q (w 0x65e46388d91196 0x1ac56a814b0329 0x129c251842b0686 0xb2428589cf05be) (w 0x2cec2658775091e 0x168c3238205166e 0x154c13f83a10966 0xc0417b81c3026a)))) (q (q (q (w 0x4a409880fd05ca 0x5ec3498105032e 0xb7e01686310d2a 0x11e457a82150bd1) (w 0x151a1d6c36f08d2 0x1ac0ca43eb87fe 0x79c13a406b8686 0x1a4c16f8b9084eb)) (q (w 0x10413a87e685bf 0x14a45fc855b0f3e 0x222c439882f0f8a 0x154c46388d9105a) (w 0xbc2020c1c3026a 0xe8416483ad1592 0xe763498ac5073a 0x299c1d183ad1591))) (q (q (w 0x6921d1c2f11292 0x52c37186c5048e 0x27dc2af85110e82 0xa8c215841d0832) (w 0xe1c1c180a7113e 0x299c26589b70a16 0xb0432584c9098a 0x1b7c51183a30562)) (q (w 0x154c13f80cf073a 0x5ec34981c3026a 0xbdc180804105be 0x3f6016869501fa) (w 0x2d2a123c27f1411 0xf2426342df84fe 0x30a00fc039003e 0x26dc00f808500ce))))) (q (q (q (q (w 0x1a4c07e8246873b 0x1a4c1b08a0881fb 0x34c418436184fe 0x1cd43af8821115e) (w 0x1e6406487b081a7 0x1b8c0d380790f42 0x130c265855f0e82 0xe8e1f6842b0832)) (q (w 0x130c4e784cb1671 0x22142948874875b 0x310a18bc71b062e 0x179418b855b0d4e) (w 0x1cdc1d6841d0c56 0x1b6c49886f3134a 0xe8c02e8071034e 0x16d458682b10c96))) (q (q (w 0xcbc0c481850462 0x33c1af83590802 0xb1444e82110552 0x1a4c12d855305fa) (w 0x1e620c2c27f041a 0x68c03c87a102b2 0x6141234189834e 0x4c4094836101a6)) (q (w 0xb40e18105032e 0x5ec34986950c62 0x91a069c13501fa 0xbbc118822b0802) (w 0xbf4106869301a6 0x4c410240d381fa 0x1a5c06940fd8252 0x166421088b081a7)))) (q (q (q (w 0x156c46989510862 0x269439b83cd18d2 0x10ac36d89311566 0x231c0648aaf0a52) (w 0x5ee2a988d910e6 0x16c454784cb0825 0x65e19f89b2830b 0x84c1c682af03ea)) (q (w 0x70c0c28bd28423 0x2a3c1b88bdc830b 0xc562d8831509ca 0xdb4064842b131d) (w 0x20840ff88af1062 0x4041ff8958862f 0x119c50a81f5001a 0x214028838d0422))) (q (q (w 0xc5c1f0898f14b2 0x2de40c28839062a 0x4d42a9869902f6 0x2804069802d0386) (w 0xc0413f8aff1652 0x2cc25f8a8e8203 0x12f41c7417b8b62 0xde433781ff1686)) (q (w 0x273c1088467142a 0xdd20c2c0270602 0x1d7c3ad8535029a 0xd8641088af0eaa) (w 0xf7c042c08514b1 0xe840c2839f06c2 0xec3cb8b7902f6 0x4042be869f0b5e)))))))) (q (q (q (q (q (q (w 0x9fc5948aff004e 0x34c01681350aa6 0xee1808a01020a 0x79c3cf8bf914f9) (w 0x232c439803d0fce 0x40646c882d1116 0x1a405e81e70df5 0x2f742ef85d70422)) (q (w 0x27942d28abb0416 0x1a645a183011402 0x1f456c81a682f7 0x13b41568625139e) (w 0x4c425f869902f6 0x4142a9827f0202 0x2d0c26583010d06 0x12fc2d28b9082f7))) (q (q (w 0x2d0c0bd857d0f2e 0xb3c169897b082a 0xac406f82e70586 0xb40e181350076) (w 0x64c463403b81a6 0x236443987c50d32 0x1dfc492417b8aa6 0x310c26f86c90d8e)) (q (w 0x1cdc0c2c55b1856 0x24c437989c3134a 0x1fc35b81a70db6 0x154c4a2878d1776) (w 0x2afa0c9c1c3026a 0x1c421581a71336 0xf841b0ca59131e 0x2bfc34c8b0b062e)))) (q (q (q (w 0x4c4094827f05d6 0xb4082803b02f6 0x2f8a18bc1350386 0x213c24a890b065e) (w 0xdd60f38275079e 0x1cdc1ba86b70309 0x24c437989c3134a 0x1e3403f81a70db6)) (q (w 0x70c09a8553128a 0x12cc2ef836080ff 0x14a424a41858d32 0x2aa42e1877d109e) (w 0x10ac29189cf072e 0x4ec2af855b01d6 0x1b7449886cf0e6e 0x17c453140eb820a))) (q (q (w 0x13344848b010856 0x4d426584df1336 0x3ac0c4413b8386 0x3ae08281c304fe) (w 0x27dc2e185d90c39 0x3ac1568a231436 0x1a6403f81850276 0x19ac08281c3026a)) (q (w 0x2c2c0c2892e81d7 0xbdc17280eb0d32 0x5ec098831705e6 0xb40e1813504fe) (w 0x3ae01d810501a6 0xd9a09dcc251235 0xd641af8c510686 0x13fc4e786250c3e))))) (q (q (q (q (w 0x1e5c09483a103f6 0x15f4016813504fe 0xc5e2c7802701a6 0x9e450e83d70841) (w 0x288c31583590b32 0x16bc18b844f055a 0x2bfc50480d30d3e 0xd86075827f05d6)) (q (w 0x1e5a1b3c0eb0b5d 0x2e442be83758966 0x3ac0168367071f 0x3ae1b082e501a6) (w 0xe5c554840314c5 0x148c21589cf06d6 0x24ca1b0c55b0abe 0x1cdc1b083678c22))) (q (q (w 0x64c0c481851262 0x154c13f82ad0d32 0x61608281c3026a 0x70c09a869911bd) (w 0xdb41f082028327 0x2d40f38193084a 0x4c40c28211017a 0x4d42a9827f02f6)) (q (w 0xec082802d0386 0x26cc16882d3042e 0xb0c1738bf106b6 0x3ac17180d301be) (w 0xb41c785ae8077 0x3ac01d80d305ce 0x28442d88b888077 0x1432075c301059e)))) (q (q (q (w 0xac0808ac9022e 0x2aec03286250996 0xb4c15c8ae51686 0x105415182ad014e) (w 0x9fc34c80eb12f6 0xbb415882ef1402 0x12a433741178602 0x39c4ac84c91802)) (q (w 0xb0c2cc80e301b2 0x8440fa8b8918da 0x28045f58673071a 0x5ee18082ef05da) (w 0x4042718abd0991 0x10545a185990996 0xb3c16982b915ca 0xc0417682b105de))) (q (q (w 0x21cc01e87e6830b 0x2364416888b1196 0x166409e80e70992 0x6145c48c6d0586) (w 0x9fc08b8beb02f6 0xbbc50086730aa6 0x45e18082ed0562 0x6161808ae51711)) (q (w 0x10220c9c5b11721 0x17ec4bd8415017a 0x21540348213059e 0x147428c8bdd0586) (w 0x26ec26484c701ce 0x1e5c34f830105da 0x2fac0bd82250b32 0xbbc08b81850326)))))) (q (q (q (q (q (w 0x9fc1808a0105da 0x306c45940698aa6 0x1b8c30980bd90e2 0x4d408bcae70e82) (w 0x1f14080417b8386 0xe841ee41018aa6 0xae41ad8101158a 0x64e17682b1059e)) (q (w 0xb0c01880e71589 0x1a6417682b10326 0x85c23e85e88327 0xd6c1618ac90202) (w 0x284400280090056 0x9fc0bd8193044e 0x70c01680d300d2 0xbbc17682b1026a))) (q (q (w 0x1322080c6990076 0xc45ea80e70afe 0x286c16780a70586 0x1a408082ad06b2) (w 0x4d40e1802d01a6 0xec17682b105de 0x7ea0bdc5af0203 0x21541ef898f0c4a)) (q (w 0x145c0b34193844a 0x26cc3cb8193044e 0x9fc10b82cf0572 0x2b1411341678afa) (w 0xb0c01880050902 0xbbc13f869f02ce 0x4040bd82ed0562 0x70c01680d30076)))) (q (q (q (w 0x309c0cf831c8063 0x90437186c5185a 0x157c13a85e30e82 0x117c2ca807f07c6) (w 0x18ac3148ac50856 0x29c15185f113ee 0x132c28583870706 0xac426484c50776)) (q (w 0x2f44178800b01ce 0xbdc34c80410aa6 0x34c01d80690062 0x1fe01681350386) (w 0x2b24263849b0bd1 0x163c56283a109fe 0x11f424441019376 0x404113800514ba))) (q (q (w 0x178a08bc27f022e 0xd442cb80bf00aa 0x9442f8827d0c52 0xab450d800d00ce) (w 0xe2423d84c880cf 0x18ac31484550afe 0x19c0ff80110be2 0xbdc112845b003e)) (q (w 0x7e1568a1b1376 0x89c4fb85f1000d 0x45c1568a1b003e 0x9fc34c804100fe) (w 0xb4069803b00d2 0xc417b81350386 0x15f425983e480cf 0x1a7c20c852080ff))))) (q (q (q (q (w 0x1fc20f86df0c5a 0xe1c1c180a70546 0x13141dd850b0946 0x2c07180e70992) (w 0x1fe5e882f1000a 0x45e13f81010b5d 0x113c56284810739 0xab430685af0f9a)) (q (w 0x1fc112869f022e 0x2e442a9813505ee 0x1a401880670f2e 0x70c01680d30076) (w 0x2b145e94031826a 0x1fda020c6990082 0x212c4838929007a 0x1eba033c8831156))) (q (q (w 0x220c49488e917f2 0x39c020892e822f 0x9fc5e882f10572 0xb4069803b00d2) (w 0x10601881350386 0x2f4a0bdc60711a5 0x24ec4c741938062 0x131c06a849b0bbe)) (q (w 0x64c56283a109fe 0x1a42a9858f02f6 0x70c01680d30076 0x234a034c031026a) (w 0x126c55e41418282 0xac0a08a5d098e 0x1040348227000a 0xc4016803b04fe)))) (q (q (q (w 0xe8427f83b48077 0xc401d8a088083 0x3844c7403184fe 0x25343ff8b3b179a) (w 0xe8427f81fb01aa 0x215201dca570b1e 0x102034cbd1044a 0x2d6c03240418b1e)) (q (w 0x305206acbd10a2e 0x194435140e1841e 0x269430889151222 0x17942af81170e72) (w 0x1004555842b0d32 0x21841188b890c5a 0x384106820f0386 0x154c09a82c501a6))) (w 0xbf41548359065e 0x9fc070892f0062 0x64e01882fd01a6 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1425454),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(12,1139547609419415733),(14,57128534193849857373028496),(15,337600155745882226489220089364759954243729),(17,12349202567),(22,5829608024287983427609),(23,12617949344),(24,623978001049261369642784645145),(29,5030636817228700979763500968902807),(30,20771215915279992755492794126762762269),(31,175120691115497138495246642143828740578776505630580761),(32,74962256293718162583183510),(34,36573843403009611417452576),(39,284753715345052483775252078606),(44,12618090910408166268950),(45,114363102224523),(49,9187564044322604458152),(50,73148498426724169733521542),(51,5111781294600513032167596247744543),(52,73148535320199122744590422),(53,8117346601489736564875),(54,113260301246494),(55,34760011924705551143452694),(58,1121529913381937336),(59,557135889458884939332384465040),(61,1282437145588709876344517400990511179273355296),(62,927828394320977935),(63,23021416409799717678457549146281646526903000170646),(66,8523364149786708156555),(67,968361340858146959),(68,87971601817747),(75,72844938756707060769087634),(76,564568667813838571134732460167),(82,927837191354318991),(83,1026919683100868776),(86,16980517096),(89,1121528813870399686),(94,5801308950768048777645503533146144),(99,515043509127709532471063355532),(100,309514329630138465305336471574),(101,20771621551100221182406549306788233233),(102,1085491219146563655),(103,1135040712935071945),(104,623994928519799479781247369386),(105,76171292464963531441430553),(106,599232499923529776281020448914),(107,123705729687688),(109,37782916796576830268604448),(112,1089998115900424361),(116,1135041812513890484),(117,5111783787408689334822796329861288),(118,703177750965524787600633831443),(119,27808651491856696255627278),(120,9298280542513239851177),(121,9298244509318241714379),(123,1089990971155439762),(124,27808651491857247890653210),(125,65289853400927223210492040),(126,124808999395466),(128,4888632707765602957909279837962384),(129,116560246309013),(131,9298248970029465772060),(132,1121523863249158325),(133,16108044518),(135,37783211944479808718872593),(137,12765561280206010277917),(139,41875712444604633102975719945647022111),(140,87421443252359),(142,37783396492999085485949016),(144,932346289680801930),(155,136905506881717),(156,1089975026021990566),(157,6369300612288459074867893543829551),(158,101166680875153),(160,131956832125014),(168,7600896314770914394139),(170,123615100291544634567647238),(171,8412728729037172129949),(173,14020088505352482938909),(178,7896048723000072126550),(179,22107899822967016831221658383632976930526022254639),(181,707150362641645626),(182,132503701921952),(183,968376734960574611),(187,878304192523108507),(189,131955757334575),(191,16107921582),(194,1135044011537268886),(195,131957100101662),(196,708167595791243854139286085654),(197,8154433759264942268552),(198,465519862336850895076083253388),(199,1085463729074946190),(200,8633913992245169733770),(201,623978000680051763643521687577),(203,12148146333),(205,1040449725315375251),(206,1135044007845830825),(208,1022601344229814078840305811543),(228,8855139800492855271457),(229,1085495067438088337),(231,8633913992795529773222),(234,26599578080260235488075790),(235,9335169526511208620205),(237,1013397337601654926),(240,34760233285634986286137366),(242,72846193360509896198996128),(244,616566986015765833424005963970),(247,1085496716772638891),(251,80273610948643),(252,10994736874783114616842),(253,1044962122311327951),(254,1040449725517127827),(255,873790146729820294),(256,873792345753075846),(257,873796743799586950),(258,124804368777350),(259,2271899778577775211286597128749090),(260,873793445264703622),(261,873797843311214726),(268,107214464712872),(270,8412557571908487667847),(275,1035923583082487942),(276,119861331779735),(278,15369437304),(279,7969822195093433688214),(282,1117015867454570648),(284,9187564043226247192752),(287,569517102945257209550647640198),(291,16108044335),(293,8486434611399444652175),(298,1058448728581857446),(299,1058442130840731787),(300,837765199746654346),(301,1053944579064430763),(302,56826413405907541311021203),(303,1053944578930204810),(306,123709823770769),(307,133056612122738),(308,12147990681),(314,11611119761),(329,596758131887771846590951170242),(331,842269349196734606),(338,101167217770653),(341,7969961801734012715143),(345,13429734148749316948012),(346,1378164161628233746),(353,1089973376486105234),(354,623989486508747628453668520081),(355,101166882218129),(356,72846414748459278966317201),(358,132503299317935),(363,128655343173679),(366,94905289007702009469853725),(367,16309420079),(380,797232252404785295),(386,616566986015761329823170445465),(387,10551947455322220896270),(390,1040449723772035231),(391,136904298692761),(392,9298244509318174679241),(394,9187564043226448584911),(395,1544935864179886967817357720446562196112531278844913770521),(414,139100771778736),(420,711654512695975969),(421,616567590294136135259359084738),(433,1103500120501665942),(434,262473514573395310948597170186),(435,9150621011629736402991),(436,15705358563),(442,70730683861145186913140783),(454,8855265913380808163472),(456,9298194954321929101383),(457,8486479672687237652682),(458,14020088512500852293692),(460,2810232856466347275747301123257941028452417688),(461,708166385832406592823859871770),(463,564556274700693874521679208582),(466,5111783787408652626005325860470984),(467,127008090284167),(468,963883583378350214),(469,41875428490870180577533642941166510102),(471,76171514087164425658630323),(472,9150670557827942441133),(473,914318695957905547),(475,139100570230929),(479,4381532844222440085561630317002896),(480,136903225057464),(485,132504641470601),(487,132503768924305),(489,70428415436174596618125454),(490,12175328513094859710474),(492,8265082710607321956496),(493,70730204196260227071967433),(497,981897982156300426),(499,1053962173263995018),(500,873796744135131270),(501,9298167940976811344081),(502,5111781311226121239412233716981960),(504,517249969260297448407461202620828797698114),(505,1094499518383005782),(508,8523422700980246069390),(510,91270203826323),(512,9298244509318241452204),(514,72846193342493847952310448),(518,986406526632845459),(522,16711647392),(523,102816686669997),(527,8486470663288824971398),(529,8301967189356127182993),(534,132506990485680),(535,127005942472854),(537,871584748658467005220858331168),(538,7158124910807975280774),(540,8855486620551492485288),(543,133053994319986),(544,1013423729370775712),(546,113812541137055),(547,86441553675605619815735313),(548,9298244509316563935374),(553,8412728724089973784721),(556,96768768532615),(557,1085494517279621265),(561,1080987069898670224),(562,8265100726655300206736),(566,1026942225639629000),(575,601703846640862854327546560650),(578,8265127720761850642528),(579,118209446797447),(580,1089990970819895442),(581,1089990970954113170),(582,1058460275534053515),(584,8855491110951476633678),(586,981883686357368922),(587,133605160050835),(588,126458199367766),(597,138552290541615),(601,1040455773166624934),(602,986376289995833483),(605,67797767502726431452006057408838500369),(615,118208238706830),(631,130303940468896),(636,2353044267738901761540322769477646),(638,1121530462734844057),(639,125908511481958),(642,132503702012077),(644,128107534688406),(646,8486470663288825249942),(647,134706416558269),(651,73148498426724169733521551),(655,127008760782983),(658,5030636812392518036413970671386770),(659,8412526040113757782044),(661,29319808793381737081315342),(664,1121528813870096557),(665,343044839668672447613547360238777735430176),(670,12765709898993713274909),(672,9335079445721964413122),(674,995413729444282515),(676,8265136760400859725980),(677,1135030266232520860),(678,932333094467453067),(682,873799493921005706),(683,87421308977238),(692,72846193360509896266252482),(698,1621353595046060072),(700,716157012677836886),(701,16242229475),(702,16242262243),(703,136355079839911),(704,1085495066230128813),(705,1058442130840871051),(706,15571148995),(710,16711983320),(712,623991299897477055346306703516),(713,309521584070576447955929595929),(724,13872496542763753201752),(725,2454431560583041301546289728946210),(726,34457559077345611443757074),(727,15705161775),(732,76473745609607783510343849),(736,1080992019110232232),(737,1117020816129196200),(738,1117024664621220008),(740,5111783787106126014170596113776812),(741,1049465171377447046),(742,1035947225669755014),(743,69293514628534381390676508779802746962),(744,7708172341677700124820318760296474),(745,8855274911783164182555),(746,12987070831177165439005),(756,8892357580805304344770),(757,1040456870933176495),(761,8670987641972487217325),(762,8929034874177625145458),(766,1135037413930541228),(767,1135039063399170220),(778,8486529193589360418918),(780,68915929865480813361356946),(781,70729134154481968390389898),(795,8412526042313250930856),(796,7158129430352400441490),(797,576949579437753854169768378502),(801,1094493471136465043),(802,134704335896755),(809,136905372786904),(810,337600321554395023874052730658103417364496),(811,138553162956847),(814,37783396492986990186684445),(815,702645111263338527),(821,1135043461982863540),(822,8523413693231168536710),(823,1135041812513849524),(824,37783212025546253091168285),(827,1085496714558021774),(836,16711950489),(853,69521647153881291303305318),(854,103365704147089),(855,73148498440241567967330472),(856,1080977169931051089),(858,616566985757479882396976824496),(859,1135030266030686301),(860,8264857502583775559738),(861,76473745663680668939780273),(862,9150670557278186635437),(863,15089887040847405711394),(864,9150593986187641815192),(865,3514655),(866,3547451),(867,9150287705671201398812),(868,9150566928848098377817),(869,3547409),(870,8966153550553823977646),(872,981888633891168346),(873,3416349),(874,3514653),(875,3547421),(876,3121439),(879,9150634525731381903510),(880,68917073721256414755258518),(881,3547423),(882,72846340947976033335263408),(883,788217906391629963),(884,2711851),(886,623994928445985477490598428826),(887,7158178974896506658975),(888,3383611),(889,3416379),(891,7933045822529712865423),(892,80273610948675),(894,4178656753193337445729113929236614),(895,9298248997517256466510),(896,1080962878159519856),(897,15975236169797300600849),(899,9298248963432396005392),(900,8929205985121787617370),(901,76170628652458287555674268),(902,9187577558973266985127),(903,3285357),(904,284755528881373903497283764246),(905,69289822828910869351608530264234631194),(906,2765620475205551811751204051491132168155103382),(907,4612208486017445355549),(908,102816686710944),(910,1135028616763613340),(911,9298172442926029996188),(912,3383639),(914,136901010202784),(915,1044962120163614886),(917,3383643),(918,12617752729),(919,1062978720112394410),(920,3514715),(926,3514721),(927,711649014735487006),(929,1035908187906162790),(930,1089951383434608754),(931,91819824996382),(932,9298280541963685331113),(933,5111783787408652626005323712725159),(934,10552217703737335218207),(936,76171219020334487710736585),(937,136905372426419),(938,1080944184179867760),(941,702641815480746012),(942,1116972981198831736),(943,1053922586415644778),(944,16174620832),(945,9298010295746184970396),(946,3416435),(947,74055119180119577168830658),(948,3121495),(949,4908912642396202648349303235002568),(950,123705729695886),(951,26296350451642499535708185),(955,3579060201952221806617),(959,940939013525403965817992208413),(961,1715919842378825750),(962,9298140884736309698590),(966,343045836346250684676050210574561551048726),(970,5111781311226121239412233716990152),(971,128657222451247),(973,11585118278274758623261),(988,810742502202212376),(989,1121529913515687966),(994,1117015867252736089),(998,1053941280395296874),(1006,12550643865),(1007,136901748457645),(1009,9187352344901400477830),(1022,9150422813659485626426),(1023,1117024664621293736),(1038,74962293182682366792278184),(1040,837749804301860922),(1041,1031447472318914647),(1042,1117015863091470423),(1043,11812544672),(1045,927821796849270862),(1047,963869287847886934),(1048,981864992377716826),(1050,1008886590141939808),(1052,9187568539678377894089),(1053,64080595611984007657504902),(1054,41875590804626043147371616934388039702),(1055,8892326053408620880033),(1056,337600321879067085724460389874058748608544),(1057,1085489020191482032),(1060,11745435808),(1062,8080547694432385982598),(1063,1135006073687965820),(1064,134702523916454),(1065,1121515068900982934),(1066,675620217716523094),(1067,64986330633393365083832350),(1068,70428415467721786926940354),(1069,564559297457987292910505312390),(1070,139100570378413),(1071,96768768655499),(1072,1089973376754548902),(1073,74962293173675167537553581),(1074,941344690761965702),(1076,851272699154243614),(1084,118211594018951),(1094,13087531094),(1095,5801279234161443803717103689916438),(1100,72846193360499449428967577),(1101,15369683150),(1111,1134987379708313724),(1134,41875590804626042593928761774014988310),(1154,1089970077414260850),(1157,76171477310752275358351477),(1173,15436726385),(1174,1085466478122352670),(1175,16108011694),(1176,3383583),(1177,9150621011629736509529),(1178,9150666047626010296409),(1179,8892344068353730928655),(1180,3449209),(1182,309521584070549424160954171448),(1183,1121514518809747640),(1184,720663362090967179),(1187,8855473062466563088465),(1188,1035925782508257414),(1189,7896044218846057586715),(1191,9039931532844889342146),(1192,8560298174177856389209),(1193,68916778559838786648817806),(1194,16980025520),(1195,1080992019110232231),(1196,8117396149881932038292),(1197,10551947470165694996494),(1198,118208171557006),(1199,37782916841612276182507549),(1200,136904835448911),(1201,1135043461982658745),(1202,14020088512500382261301),(1203,132506722082992),(1204,118211527385238),(1205,1089990971021205705),(1206,123705729663118),(1207,1089998115900219527),(1208,1121528814205984944),(1210,309521584070576447957808676896),(1211,1715924790516776992),(1212,1085491219751624864),(1213,16711647408),(1214,963850593868234838),(1215,9335079418780842295464),(1216,1292586425543950368),(1217,9187564044322335940742),(1218,9298086833846011830353),(1219,2580767),(1220,9298010295745849467036),(1221,101167016583337),(1222,73148498426729668902453408),(1223,1040449725382910154),(1224,1135039063399211168),(1225,127005405601962),(1226,65892323891216899329704014),(1227,7600761199081552486428),(1228,3449175),(1230,9187573055923462799573),(1231,127005338452110),(1232,103365838479520),(1233,1067481767030907018),(1234,3416445),(1235,1135039059573743740),(1236,932341891634380959),(1237,8744810635517526139046),(1238,138554572242991),(1239,131955221053470),(1240,86441553675596823252877329),(1241,12617949360),(1242,76473745650164369412497576),(1243,968356393055764614),(1244,1035926881885814886),(1245,14430003350),(1246,932341340804694166),(1247,132503769120943),(1248,9187577552375861838018),(1249,3416411),(1250,41875570492507998084282132150068199580),(1251,1040449725382910094),(1252,9298172437973059895374),(1253,9187528005075795230806),(1254,23021338347661456369435631926623548306756984127644),(1255,62871780463815627174445190),(1256,132503769030816),(1257,139104395567264),(1258,126457662914590),(1259,1035945575462789254),(1260,564568667813843078033297686688),(1261,8929260079443331440723),(1262,64684320552929391254061190),(1263,5111781311226231937892171847663784),(1264,16108011715),(1265,128656686170142),(1266,15503745190),(1267,8892344067255361183910),(1268,1121524414145609758),(1269,783706608773414958),(1270,126458200178774),(1271,8265123215508995563547),(1272,101167217762451),(1273,932347939015483531),(1274,103916198338710),(1275,74962293209726508034556072),(1276,136355147202680),(1277,134702658117778),(1278,11745435790),(1279,8486340030308973068315),(1280,16711983288),(1281,1139512972655624358),(1282,132505715417264),(1283,72543814295617704243101838),(1284,16108044462),(1285,599232499111751435999570624679),(1286,128657893621807),(1287,128657894260832),(1289,1085491219147604166),(1290,1080987070167130256),(1291,13872514559911175847992),(1292,94905289007684416478355482),(1293,16175112368),(1294,1135037413930401964),(1295,1013428677307007121),(1296,9298275992726473170974),(1298,8486466158039661658246),(1299,106393736979049514258399262),(1300,96218677100679),(1301,1094501715057696903),(1302,74962293209725405033259175),(1303,75263934283211826116313222),(1304,623994624443480996675914637468),(1305,9298244482926741102748),(1306,9187577558970179903655),(1307,932333094467453063),(1308,2332702436106670014641409597054993),(1309,72846488503903778604712080),(1310,94018982895755),(1311,133601804075155),(1312,103915594293390),(1313,69521130766643865874161798),(1314,16174776489),(1315,1085497268072218825),(1317,123705729695894),(1318,9187577558970179903638),(1319,1085491220020134095),(1320,7158129430351393734795),(1321,16242204843),(1322,12349259827),(1323,9150666051479267508390),(1324,1040449725315760270),(1325,8412728729038447247554),(1327,8412710711340798935190),(1328,4421956520431690358131421092233245),(1330,725166407867940880),(1332,9187505493132019597506),(1333,68917073721253115616313494),(1334,8412544054512267288723),(1335,101165808476307),(1336,13872496542762007986201),(1337,309521584070576445756906119185),(1338,309521584070576445756839010321),(1339,12148146336),(1340,8892357587952331268290),(1341,118208238706842),(1343,936862535235526801),(1344,9150598488137598763160),(1345,963874235381686358),(1346,1013397887760097422),(1347,87971601793171),(1348,120407261962387),(1349,12617851040),(1350,12349448352),(1351,16712007896),(1352,123709823721632),(1353,777492239024432028772729323570),(1354,977398780709625990),(1355,1058466322915647686),(1356,529893953969669639544205672594),(1357,29319808829410534100279318),(1359,101167217688723),(1360,8929075413172146806953),(1361,123709823754385),(1362,127007620407462),(1363,8117288055794293702795),(1366,8929061902373264695465),(1367,10551947470165694996502),(1368,103366442328217),(1369,27808651491856696322809878),(1370,101167217762461),(1371,104576695564619044209549341),(1372,76171219020335037466517712),(1373,1121530463808970936),(1374,129206845071506),(1376,10551803340134145040406),(1377,5756068777307792465944),(1378,1040449725517127830),(1379,12765709902292852490266),(1380,62871780463815627778539664),(1381,114363102093451),(1382,29319845736440270149648410),(1383,72543850995425226544849040),(1384,9298262498974652268700),(1385,986376289995956366),(1386,29319698112917294823981078),(1387,846824135148410040490903928854),(1390,101166412464273),(1391,101167217819795),(1392,127008023134343),(1393,102816686514329),(1394,1121523862913589398),(1395,7140032177226632345236223594078240),(1396,113813011087441),(1397,114852565094406981989916701),(1398,4624869764775942602002249773301894),(1399,1026919682966675598),(1400,15637749920),(1401,1035929631000485990),(1403,136904701657257),(1404,69521204589670402503540930),(1405,1026919682631098536),(1406,1121520017039089872),(1407,1035929081311772840),(1409,1116991675178483832),(1410,8671005660219421343883),(1411,9298249001915302977622),(1412,594278926709731764407953981584),(1415,116010826219667),(1416,101167016566953),(1417,1135041811104358579),(1418,1049431082355728518),(1419,136905573982421),(1420,72845492303137862524829848),(1421,4766935778193287541307972288839874),(1422,123709555343519),(1423,8412566580757278351528),(1424,136905372426413),(1425,1089998116705755302),(1426,12765561280205473407007),(1427,118209849475225),(1428,16711565478),(1429,8929273574304798638249),(1430,2535600816705940878192147867844633),(1431,616563661100750440629039333570),(1432,8966135552649935339698),(1433,1022418832051265708),(1434,123709354016928),(1435,124806650757288),(1437,1040450275608510671),(1438,1121528814205984976),(1439,9150666051479267565736),(1440,10551893412126692425745),(1441,16712106200),(1442,1026923531391565992),(1443,564559297457987292910505246854),(1444,133603012108435),(1445,16309420206),(1446,8412526040113757872262),(1447,102816686661805),(1448,1135041812513841332),(1449,1053944029174366255),(1450,9298249016208954138736),(1451,9150566931049000927325),(1452,8412566580757278351527),(1454,623997044324487282064988283088),(1455,299616249518986732073845473305),(1456,1026923531391606929),(1457,842270998262947987),(1458,65591568229887283272237190),(1459,5829869268257387700254),(1461,103367622207080622914215958),(1462,16980508846),(1463,269902967976462551764787347462),(1464,783713756471443502),(1465,1135041810500378803),(1466,9187568520984331157670),(1467,846779546632274067),(1468,118209849475219),(1469,127005942497455),(1470,2271899778577775247328590166507564),(1471,69521647185413086167531688),(1472,8523422685585539956886),(1473,842274297401966763),(1474,1085495068646301872),(1475,720663361621205127),(1476,9298280542513306992820),(1477,76171514204273958687506601),(1478,10551929440373620023313),(1479,927840490828922958),(1480,15705358383),(1481,1085496718383251629),(1482,16107659438),(1483,981870484633411611),(1484,86446239585456102966550542),(1485,128658297012282),(1486,16980426799),(1488,8265123242997524987979),(1489,873799492578656390),(1490,1026921882191233192),(1491,16980582641),(1492,264946977058585753522872246294),(1493,8892141388229699272872),(1494,1053941280395296815),(1495,18136064199188363872485390),(1496,1085494518957662409),(1497,139100570427552),(1498,1008905284121591904),(1499,702645114417979425),(1500,132503500431505),(1501,132503500464273),(1502,1008885483583037465),(1503,711654509138894875),(1504,65289927314005957083865224),(1506,29319845686869884500394006),(1507,6862891406993494630427),(1508,37782916796570231252451357),(1509,7896044219949998620695),(1510,8929264583050610270409),(1511,8412526040113757683728),(1512,1089973375546343570),(1513,16107814959),(1514,132506721910957),(1515,136905573728345),(1516,136355146301487),(1517,1040438178899951791),(1518,9187505488733838868674),(1519,133605024776239),(1520,37783211944479808651763729),(1521,14020088509750865256508),(1522,9187505488733100589209),(1523,104576031414278396255363103),(1524,136901010129049),(1525,5111783787408652626005323712716967),(1526,117661569302575),(1527,76171514204260216671240372),(1528,12685058214),(1529,86441553765684210439553055),(1530,8929061902373264679081),(1531,139104932921525),(1532,309514329630174494103362068497),(1533,16107815019),(1534,5111783787408689510463731888718003),(1535,8597223188074167853206),(1538,40213568947856379915996929395261825056),(1540,5111766448993293082123084239659040),(1541,10588949062300115591190),(1543,8855419025868774957083),(1544,8043708243427744768027),(1545,1032566825940000651199203729437),(1547,8929273572655531196585),(1548,1121529913448792245),(1549,5801279225698446264863704062746656),(1551,702640713216827423),(1552,6369300612288459218998474782474287),(1553,94905289007684416478371869),(1556,1080963428250927248),(1557,9150422813660022513722),(1558,389319253399075680964821144243586019352590),(1559,8264843959342521901073),(1560,1080944184179867695),(1561,337600321879067103255729448693552132775968),(1562,6789158510734469177374),(1563,132503769120941),(1564,711654513232846881),(1565,72846045619904325275058328),(1567,47524079486250547640523421628393324575),(1568,139099832049809),(1569,9298275989428407902297),(1570,9298275991627162722397),(1571,9298086840441269624910),(1574,9298122867041077305433),(1575,810745250981224560),(1576,596758433196655324194147631256),(1580,5111783787408652626005323712716950),(1582,711652310518079505),(1583,711652313672720417),(1584,5111766448993588374143451668013088),(1585,7600761203479598972961),(1586,1089975026156241062),(1587,940910601334199779885021052988),(1589,14698528815),(1590,6789212565475876470904),(1594,70728802068048245284487196)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1314897 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21841188a8f06cd 0x132c17e80e1041e 0x4d42a980310326 0xb9418b403181a6) (w 0x40461b882e8327 0xbb417782b70646 0xb240c98100833f 0x18342d788d10966)) (q (w 0x9fc34d857d0d3a 0x64e01880d3005a 0xc045008b2116fd 0x94634d85ae8423) (w 0x64c13ec69b1721 0x9fc5ca41938062 0xc761728a56862f 0x64e0c983170061))) (q (q (w 0xc045008c5915fd 0xdfc1e38bee86c3 0x2bfc15b8b890b82 0x9fc49743678602) (w 0x83c10f8138871f 0xe5e17e82a906b2 0xe7617e820f1715 0x7d41288b2b0395)) (q (w 0xaa41ac835f0676 0x72e17e820f0aa6 0x83c0ce874b16e9 0x72e0e5831684a3) (w 0x64a1d1c32306b1 0x4d406980310396 0x34e30889128063 0x25220c9c345186d)))) (q (q (q (w 0x19d20e5c0a7000e 0x156c29186b30c9e 0x1b7449889390e6e 0xd641db86210312) (w 0x169c34785531876 0x1c5a343ad815a 0x4e41dac00d0432 0x64c5ec83ad0682)) (q (w 0x2b42c48397174e 0xb941ba85ae875b 0x1a342be8105075a 0xb2408043758d16) (w 0x16bc3cb83ad8966 0x15f413f868f06ea 0x2b21bac68b0d1a 0x26cc16986b30c42))) (q (q (w 0xdd45c843b78682 0x70c01680310d1a 0xb60188691026a 0xdd65d3868d17b1) (w 0xb6018802d09be 0x131426483bb0a15 0x2bfc115835887bb 0xdb44a943e585d6)) (q (w 0x191458b848887f7 0x9fc5b6440381ce 0xb45b680308827 0x1aa44bd402d84fe) (w 0xc0403a40318456 0x1b6016806c80eb 0x2eec1e782fd10d1 0xaa406783988833))))) (q (q (q (q (w 0x2f542e484a50a06 0x16c455d8315151e 0x184440840cf8602 0x154c13f80cf062b) (w 0xb4401880f026a 0x181c40a406d80da 0x1b6016806d0733 0x83415485b50801)) (q (w 0x113e30688128863 0x11ee01684758d26 0x81c3a783730ae9 0xccc19882f50d7e) (w 0x1a9435086750cf2 0x1ce439d89a51272 0x171c34c87850ab6 0x137c40d880d0ff6))) (q (q (w 0xbd656484b2840f 0x205c5108207089d 0x1b440c880108f6 0x1e4a036c617005a) (w 0x6e461c8c5d0832 0xe64016813500da 0x1a34227406d805a 0x1b6016806d026b)) (q (w 0x1b4103c69b089d 0xe74108402d805a 0x9a41a1870080db 0xcce00887e28663) (w 0x3410c80a7000e 0x2a521b9c2690686 0x1e3a20cc029097e 0x10540e28c1f06e6)))) (q (q (q (w 0xcfc61c444f8372 0x2fe43e3447b8f72 0x1e3c162847a88fb 0xd6c1af82710aa6) (w 0x9a45e7447b8372 0x123e0e28c1f0f4a 0x238c5fc8bb90f51 0x1a543e8887d123a)) (q (w 0x9fc349860d1412 0xf43f944bd805a 0x21fc45288451202 0xd341ab44c19246) (w 0x1ef423e87d886af 0x1054156813f0f1e 0x2e240c282db12f6 0x11f62d88abb151e))) (q (q (w 0xb4266c6070fa5 0xe6e4a5839a89b3 0xbb415886070981 0x1d043718189020a) (w 0xe340f186b70ab6 0x10a2260c55304fe 0x69c447807107f6 0x1b8c08284f70b32)) (q (w 0x1d041768b430d06 0x156c16782db17e2 0xdcc13886b7069a 0x13040f6841506be) (w 0x11f426c8a010aa6 0x12f40708699005a 0x138e30387f287f7 0x6e40df841506e6)))))) (q (q (q (q (q (w 0x280423e84d907f6 0x1a6425e80e1005a 0x1ecc3628c1287f7 0x2eec3a087370e72) (w 0x2fe423d878f0ab6 0x1f643ea87c70a52 0x14a44ba447d8f7a 0x1b444278905065e)) (q (w 0x13961348ab10686 0x21d2276c07d1859 0x6945cc87e1029e 0x4041cd865500f2) (w 0x62408282ef09da 0x1adc2ad87410dc6 0x154c13f811709ca 0x1a6423e83fb01c2))) (q (q (w 0xd6a08bc02d097a 0x6e460f848f0686 0xb423e8bb9022e 0x45e34c84bd01c2) (w 0x11f613484e51605 0x269408288dd18cd 0xb3c39c82ed164e 0x11f435b834d0ab6)) (q (w 0xd6c1af832f04e2 0x13342a984c103da 0x181c19844c1805a 0x6fc1ad84e309cb) (w 0x45c26684c10372 0x384016869907f6 0x18343e84117897a 0xb6c09f841487f7)))) (q (q (q (w 0x2aec5478b89030a 0xd0c5d644c18b62 0x13b61348ab109c7 0x246c3d48a750fe1) (w 0x183432b887d1232 0x2ee426084ed0a23 0x384016869f07f6 0x2ac225ec117097a)) (q (w 0x282228cca0106e6 0x45e13f8117097a 0x131225ec115153d 0x14760918b270c96) (w 0x14743cb84d117b1 0x194c016869307f6 0x157228ec1170996 0x24c44d2873707e2))) (q (q (w 0x14a40e284470db6 0x11a459d87c287e3 0x2eec36387170c26 0x135c26d83f10f1e) (w 0x1f5c3e387c50ca2 0x1efc3de87d90faa 0x185c26585530f96 0x2a0c09183be8aeb)) (q (w 0x21841a18b0309a2 0x132c0f182691562 0x23a40a680ca877f 0x24a444187af0fee) (w 0x21cc58383f08b2b 0x2364463888b1196 0x20a401e45b58f3e 0x1f944388887116e))))) (q (q (q (q (w 0xbbc08082b1118a 0x13442da8123164e 0x184c2ca84d709b6 0x2ee41df86b70692) (w 0x9fc2e386990aea 0x194c30b802d0aa6 0x147407081170996 0x15d401683fa8aeb)) (q (w 0xdc23b8bc08bf7 0x48c1d38bb1098a 0x1b6c3798a188c3b 0x1f9c46c894b10e6) (w 0x2f64268839b11a2 0x2ee427683490c3a 0x15d42be869f0bf6 0x132c329851d01c2))) (q (q (w 0x136626c84ed822e 0x3840f184e506b5 0xb6c4bd44e58d26 0x2b245e9451d9852) (w 0x21843378599142a 0x2a3c349827f0a3a 0x13b42a984cb0d0a 0x9c45684575822e)) (q (w 0x15d40f68be9082a 0x136427284cb0d0a 0xb0a2bac11709da 0x39c55e803701f6) (w 0x2c9c1d384c5179a 0x1654268817b0246 0x132c2a986990d6e 0x248207dc0e109ca)))) (q (q (q (w 0x3ec26c43a78c0e 0x15d4349811709da 0x230c246875c81f7 0x2c40bd861309a2) (w 0x2c9c11281490176 0x12f41678bf105b2 0xd6c1af8271069a 0x2ee0f684e50996)) (q (w 0x13140a184a10205 0x3ea081c123164e 0x45c26c85750176 0x13b412340bb89da) (w 0x18443e740bb8176 0x30244f640fb805a 0x13c409f862501aa 0xb4c5a186830996))) (q (q (w 0x10541518c6d097a 0x2bfc22780eb12f6 0x19cc3498699073a 0x8dc5f440eb9402) (w 0x9a45c481e30a32 0x28043a58860822f 0xe3409f8b42889f 0x113c107851d06c2)) (q (w 0x9fc07d80eb0d26 0x1052075c0bb005a 0x4f40f387b9067e 0x2bfc158803d0f66) (w 0x1ef43ec847b058a 0x154c3e587b70f7e 0xb3c57f403d8156 0xa9c1508373069a))))))) (q (q (q (q (q (q (w 0xf40f68be9082a 0xb413f8a0101d6 0xefc23e403d8176 0xd7c1a182a9091e) (w 0x2382075c1e31562 0x21ec48a87a717f2 0x39c032413d8c22 0x131c26282ef0056)) (q (w 0x13442da8123164e 0x4f426584d709b6 0x1a6407586b70b2a 0x154c13f86170d26) (w 0x2ec01e80fb0b8e 0xe34556835e807b 0x9fc01e892e80cb 0x2ec07d403d8176))) (q (q (w 0x1fdc0df806681d7 0x834153835680cf 0x282c43040fb841e 0x9a456e813d95fe) (w 0x3ec4c642c583da 0x3ac0f68693058a 0x2e4401e80bb04fe 0x2ee23a803d8176)) (q (w 0xf40168c350f69 0xe62075c0bb01c2 0x11c1b240fb8982 0x11bc26d84370636) (w 0x15745df8ac70e2e 0x1e4c1a48809021e 0x204c40a8bb90d32 0x181c362872b0e7a)))) (q (q (q (w 0x1e043c486130c1a 0x206451083950f16 0x1f6c29a833501f6 0x1ed405d881701d6) (w 0x200440d880d005a 0xf601e8315007a 0xf417f869307f5 0x136c1f84047805a)) (q (w 0x1a643e38bf909ae 0x1efc3e5860d0fa2 0xb43eb86510f6a 0x1ef413a878f0c2e) (w 0x1f5417e82f70f72 0xb417f87d9008e 0xbfc266803d0602 0xe52023c02d007a))) (q (q (w 0x18ac3ea842b12ee 0x133415185f10d26 0x14d419a860d0fa2 0x1f5c023865f0f66) (w 0x1ee43da87bd0fb2 0xbdc17f830105fa 0xfea01ec02d007a 0x11e01e802d0d1a)) (q (w 0x11a05dc68b0079 0x3ae01e83470e5a 0xd0407dc2a70a4d 0xd6c1af8a8d0fda) (w 0xb160dc81bf183e 0xc565608aaf0fd1 0xd1e01e83750825 0xeb21abc68d0079))))) (q (q (q (q (w 0x16bc42088d10246 0x9fc34786130c1a 0xd1c339804701d6 0xf4346857d0b1e) (w 0x9fc3468a090176 0xd5c5c840bb807a 0x3ac01e82c50176 0xf2023c04705fe)) (q (w 0xfea01ec047026a 0xb6016803d0d36 0x1a5c34d84c117b1 0xb434d8a0905fe) (w 0xf2023c27f007a 0x9441b340bb8d2e 0xbfc13f8a0100da 0xb405d80d3007a))) (q (q (w 0x48c0cf4047808e 0x21044688bb9072e 0x184c3068a090b5e 0x2b8c34d86970d3a) (w 0x11c339803d04fe 0x11e2c7802d05fe 0x2ee10f82370b3d 0x11e023827d0079)) (q (w 0x43a069c7ed0a4d 0x1e9c467865109a2 0x3ae48a89110fde 0x11c17f8ae30691) (w 0x3ea087c03d005a 0xd6c1af83370672 0x43c0df87dd0fda 0xb417f80470372)))) (q (q (q (w 0xb601e8691007a 0xb601682070079 0x1d418886610a05 0xf634986531576) (w 0x192c053838707b9 0x11e09782ed0576 0xbbc5ea864b17fd 0x11e097804705da)) (q (w 0x74c55a84e306b5 0x1a4c218802d01f7 0xcc21d80ae821f 0xfd45be82830502) (w 0x1a9c235831b04c6 0xcd408981530306 0x1b5c362872b134a 0x1fc43d488e30d96))) (q (q (w 0x21f448e88a111fa 0x1d0439b87390fa2 0x1adc2ad860d17be 0x1a5430b810f176e) (w 0x1a4c21880470f8a 0xce2a9803d005a 0x15e201ec2a91759 0x11e001802302f2)) (q (w 0xce34980331721 0x1c42057c20d1461 0x3441187a5039a 0x4140978ba31506) (w 0x1ee410c884f0a52 0xd0c36882ed0bea 0x22455a835b0586 0x2ca087c55303a6)))))) (q (q (q (q (q (w 0xf041dd8a470bae 0x614252812f0a06 0x67e32985b11576 0x7361b683e11745) (w 0x24c02c843f1745 0x12e41c58429132a 0x23643bf88c6840f 0x94643988d50fce)) (q (w 0x41409281cd040d 0x7dc37c807a840f 0x10920fbc8310e8a 0x7dc00780930bd2) (w 0x27ec10b82d1095e 0x171c24581cd0586 0x225c03d41f78d32 0x29b424a8905106e))) (q (q (w 0x17a4315428193e2 0x12bc10a82a30be2 0x364073866b0502 0xbb40fb801313e2) (w 0x1cac4d28251040e 0x1cdc39c86c50e42 0x156c63086130e82 0x25bc2c787c5046a)) (q (w 0x152c35b85c7072e 0x154c016819f0d32 0x126c0738abc81b3 0x7de1d08ac5098e) (w 0x1f94462877f1165 0x269430988711182 0x1cdc39c86c50e56 0xbb40fb84330e82)))) (q (q (q (w 0x1adc5db80d9025e 0x1a644b78397021e 0x154c0168033033e 0x129425f850281b3) (w 0x2cc1888185021f 0x15f432985b11576 0xdb41ef8ba2833f 0x24c1b58ba2840f)) (q (w 0xa0610384250842 0x1a7c07d87c50a21 0x3640cf802d072e 0xb0a07dc5530066) (w 0xe5c56281670902 0xbb417785af0962 0xb434f80fb025e 0x143206cc03301b2))) (q (q (w 0x3ee097840301aa 0x94430886130a65 0x1cdc39587410d8a 0x1adc2ad8739134a) (w 0x189407d81678aa6 0xd645a186830996 0x2ad416789fb176e 0xe7409e8aff13e2)) (q (w 0x364019802d04fe 0x4f207dc6990b8e 0x74c55a835f0552 0x154c3e28166858b) (w 0x89c4f8804682cf 0x4bc17784b1027a 0xb145db8a3302ce 0xb413f869901f6))))) (q (q (q (q (w 0xce2e380d90066 0x11e4c28535132d 0xce06c80331721 0x36621584270d61) (w 0x3ee13f80331695 0x59e3de84d310e5 0xb163d984d30fcd 0x19212cca3d04b1)) (q (w 0xb413f81d3156a 0x2ffa032c0fb0066 0xbb417781850806 0x1ec4724347825e) (w 0x181c4528845123e 0x2694128807b8c26 0x1cdc39c86c50e56 0x154c35b855b0e82))) (q (q (w 0x2a4c26987c684a3 0x6b417682b10f36 0x1b1439e855d01b2 0xcd4352878b0f12) (w 0x16641628167176e 0x1a14327851d10c2 0x9442658c4d12a2 0x163c5db802d068e)) (q (w 0xcc07d80e1071a 0x1942a986b704fe 0x1ee03d817a81b3 0x4bc17681f717a5) (w 0x1ea0b3c033005a 0x1adc06c81670f8a 0xcc2a9858f0d32 0x171c0328bb701f6)))) (q (q (q (w 0x2824019827f125e 0x2e8a019c27f0066 0x6c40da815f0046 0x196044812f1376) (w 0x1fcc5aa8be10f55 0xe9c303892310fe 0xd7c15682de81b3 0x3ee016803303ba)) (q (w 0x15520b3c0810969 0xeca0fbcba3044a 0x4ac5c342518102 0x2244a08c30858b) (w 0xcc0ee82c51776 0x9440684347805a 0xe0c5d185ff02ce 0x16dc2cb850306f6))) (q (q (w 0x16443428683025e 0xb3c5f882db13ea 0xa84156834d04b2 0x29bc162841506be) (w 0x181c0e440d183ba 0x724306807a8393 0x59c2a986b70f8a 0x1644097858f1862)) (q (w 0xab41a682cf13ea 0xb141ad835f0542 0xd1c06881dd14de 0x154c016803301f6) (w 0x21c267403384fe 0x14641158be880f7 0x51c1178036810f 0x2fa4043898881a3)))))))) (q (q (q (q (q (q (q (w 0xdec0688501082a 0x2e8c15d89b706ee 0x2d2417682ef0046 0x46c0d881b500a2) (w 0x14040a1408783b2 0xb0c168837706f6 0xbb40118ba300ca 0x46c0d881b500a2)) (q (w 0x1960ec81170112 0xd6c1af801d1311 0x46c0ec808700ca 0x29bc309882a80cb) (w 0x2340d881b500a2 0x46c0da80650232 0xb42a9803303b2 0x21e306875e8067))) (q (q (w 0x74c04480d18d26 0x226c00640fb805a 0x24c024818d0686 0x57c0d881b3025e) (w 0x22417e82ff05ee 0x1a4c2d7411783a6 0x3ec09581d3146e 0x3ee0168033022e)) (q (w 0xe22068c12501a1 0x18b43238aa5095e 0x169c327859f12ce 0x24e4610867b0cf2) (w 0x156c3a0873b0d8a 0x1a5450d86b70a96 0xd5407d8bb705e6 0xc042a982350f8a)))) (q (q (q (w 0x45e349803305fe 0xb7c00786931722 0x49417280ff01a2 0x3ec17b802d025e) (w 0x1fc2068c03305fe 0x183443e891d1792 0x18b4314842b0bca 0x24e4610867b0b4e)) (q (w 0x156c3a0873b0d8a 0x1adc5db87c50233 0x166c59841438aa6 0x125c17884c907ba) (w 0x50c4db82c10906 0xbfc17985530d2a 0xcc1aa80fb0602 0x21a0a1c69301a2))) (q (q (w 0x50c11382f10582 0xcc17e827f0d26 0x4620a1c2df01a2 0x2edc17986950d6e) (w 0x1f1434980fb06aa 0xcc17f83010aa6 0x51e30987e48233 0x26940a3815b0955)) (q (w 0xe0c38a41478e72 0x10b4314845f0b2e 0x1adc0a385e50c56 0x8be04983f88393) (w 0x192c22f838307b9 0x1794178862b085a 0xc0417f81470392 0x51e34a86b706aa))))) (q (q (q (q (w 0xbfc5db855b05ae 0x1a5435b8693001e 0xbf400680fb0aa6 0xd5450d822f05ee) (w 0x3440a181190066 0x51c61541c9805a 0x3411781c915ce 0xb42a986951436)) (q (w 0x2edc17e830105ee 0xcc1aa82ff01f6 0x4640a1800f01a2 0x34616f86931722) (w 0x2408b864b15c1 0xbfc07d800501fe 0x894178803305ee 0xb7c01680d10256))) (q (q (w 0x3443498b9081a3 0xa8c2c0835c81a3 0x19ec2d38bad01ff 0x1cec36289391842) (w 0x1adc3e2855b0e82 0x1405141178aa6 0x6d402881790336 0x1a5408b812f0362)) (q (w 0xbcc016827f0d26 0x2edc17e830105ee 0x34401982ff01f6 0x66c4db411985be) (w 0x45a0a1c0510146 0x45e3498bb70d2a 0x51e002822707f9 0x6c40da805102f1)))) (q (q (q (w 0xbcc08b812f0d2a 0x3ec18082ff05ee 0xbf40688119028e 0xe3c13f802d0066) (w 0x183463a40d18232 0x308207dc2ad02fa 0x1cec36289390cf6 0x18ac21585590e82)) (q (w 0x1adc07f82790b4e 0x154c3e280fb0ec6 0x3ee15683cf05e6 0x44264857f01fd) (w 0x4bc03d848307fa 0x1a4c50d869501f6 0xc0417f82f7055a 0x3440ee803305fa))) (q (q (w 0xf1401c40d1805a 0xb7a05fc0bf018a 0x1a6428840d181a2 0x24943bf88e881f7) (w 0x45e44189290fee 0x19e42d38b931215 0x269449c81170cf6 0x1ce439d86c50e56)) (q (w 0x1a7c2ad87410e6e 0x154c3e280fb0d6e 0x74c1aa82fd05ee 0xc0406881b9005a) (w 0x46601982f305fe 0x2b1429080550145 0x5f61c1847714be 0xf7438a848110b5)))))) (q (q (q (q (q (w 0x1fc42681b702fa 0x26ec4b786990afa 0x24e433d417d825e 0x1ce44d281170e76) (w 0x1d0436287370e56 0x66e2a986b70aba 0x1b2426f877f0fa9 0x66c62186c71856)) (q (w 0x1b1439589a5022e 0x15743a087370e72 0x18ac314842b0b4e 0x1adc50d80110be2) (w 0x17c451d419b8aa6 0x7fc292800d045e 0x5f434f819b17a2 0x286c08c812f1376))) (q (q (w 0xbdc179855304fe 0x6e417e830105fe 0x25bc0e9803306aa 0x3620bec02d01a2) (w 0x5fa0cdc5530f8a 0x2b9a0e4c17d04fe 0x44c1d0872b0e6e 0x1b2426284c708d2)) (q (w 0x36426586c71856 0x66c09781c90d6e 0xb40e9855302fa 0xbfc18080d10372) (w 0x66e5c8817d8066 0x27dc0cd85f10395 0x9fc08c812f1436 0xb41aa82fd05ee)))) (q (q (q (w 0x24bc019830102fa 0x21a08cc27f02fa 0x15f4172866d0126 0x2b4c0b186990362) (w 0x2742043c08912de 0x15340ff41638686 0x184c2d28b8f05ca 0x20bc24a893d0716)) (q (w 0x25bc17987c5010e 0x2c0c48282190112 0x6c2043cb37109e 0x12c4097806902be) (w 0xbdc0448163010e 0x21e17e830105fe 0x19e42d380ff1215 0x269449c81170cf6))) (q (q (w 0x1ce439d86c50e56 0x1adc2ad87410e6e 0xbdc2a987c501f6 0x3445db811905fa) (w 0xcc17982ff0602 0x6c40a181b481f7 0x21c07d40ff825e 0x25bc07f80330aa6)) (q (w 0x9fc016811901a2 0x6cc0498bd282fb 0x66e0448c3102be 0x3fc3e2817d01b2) (w 0xb42a9827f12de 0x344019830105fe 0x23ec35540d98232 0xb404481630c22))))) (q (q (q (q (w 0x36408c82fd05ee 0x6d207dc0fb0066 0x51e09781470a2e 0x3640a380fb125d) (w 0xbf4016827f0232 0x82206cc0d10066 0x3ee09282e513ca 0x22c446286991809)) (q (w 0x1f1430985af18c6 0x7c34f41198aa6 0x46403d840d07fa 0x2fc040808d01f6) (w 0x154c043876304ee 0xcc17e830105fe 0x7741e782c501a2 0x34606c82ad005a))) (q (q (w 0x2244a086110e85 0x20743b14119858a 0xf3c15680d10232 0x77401982fd0602) (w 0x2f4a068c02d01b2 0x77409281b5011a 0x46601680d901a2 0x12c05f8607189d)) (q (w 0x46461880810366 0x36406881dd058a 0xbfc01682f705fa 0x1a6c0cf40338066) (w 0x30ca025c30100da 0x2dac24a40d18c26 0xbc419581b681b3 0x34208cc2250a3e)))) (q (q (q (w 0x163c0ec804b0372 0x1a7413f86970d36 0xb40e985530066 0xe1c24483dc82fb) (w 0x14141768b81057a 0x285c48e419f8d3a 0x24e4306891b1232 0x16ba0dbc55b0e76)) (q (w 0x6dc26584c70742 0x5f4097819f05e6 0x6e434d869d0d6e 0x1a5c0ec804b03a6) (w 0x9fc2a98033005a 0x67e11e8b1482fb 0x313a0d7c1af16cd 0xe043a841b7854e))) (q (q (w 0x72e47d86148393 0xa4a0e8c1d11281 0xbec572422f870a 0x8f606f825c846b) (w 0x3c2128c3771131 0x4bc42b40f1841e 0x18e2de806284b3 0x27da12ecba70739)) (q (w 0xb544fa42939436 0x7616a801c85a3 0x16e216bc37f0d69 0x4ac07d432b8606) (w 0xd1e1808b8881f7 0x2621abca010e95 0x28045f5409986fe 0xdce50d85c886c3))))))) (q (q (q (q (q (q (w 0x6ba1bac1d315a5 0x77c54241af81ba 0x8be1bc822e8733 0x2c3a128c38104a1) (w 0xddc16b439d81ce 0xcae107832a85af 0x2a6a1d6ca1b0809 0x6fc29543b3837e)) (q (w 0x12c260806c837f 0x414388404b8602 0x1adc4828495105e 0xcec19b81b1176e) (w 0xefe34e8553064e 0x5b434d839716a5 0xab41df43c18d2e 0x1f141e0835b06be))) (q (q (w 0xb434b83970096 0x5f40b6827f0aa6 0x5cc4db404b8066 0x4bc0b781b10232) (w 0x6c4193835a8233 0x464025811b05fe 0x1a5c34d857d02fa 0x22ba025c02d0066)) (q (w 0x1d6c00a875d14e6 0x12c13e40158e8a 0x11c2ad404b8066 0xdfc23240478abe) (w 0x4ac092820082df 0x1a6c025824682fb 0x2d5453840338066 0x12e3e9892111a6)))) (q (q (q (w 0xd7c1c683371541 0x340fb424786b6 0xd7413982ae864f 0x58419d8089031a) (w 0x63617f82f705fa 0x2bea157c3390d59 0x184406843bf84de 0xb40e981b90d1e)) (q (w 0x346019868d0066 0xca1e0c5f70c55 0xd0401e43c58826 0xf61ad819306be) (w 0xbf417b89d31759 0xf1401ec68d007a 0xc9a068c03301a2 0x2822193c21914da))) (q (q (w 0x9fc01980d1174e 0xd0461489b281a3 0xcc34680d08683 0xf7e153882681a3) (w 0x3421f0c2f71765 0x1bf2068c0330d16 0x2c07180e7158a 0xbf460b40e38586)) (q (w 0x2b41f8c6df041e 0x4bc1e2868b0d22 0xfe601980d1005a 0x15fc2928549098d) (w 0xbbc5368327076e 0x74c09782ed0326 0x1a2c1cb868f03b2 0x13220c9c0ad0b12))))) (q (q (q (q (w 0xbc42bf84c70d82 0x14240c982f701c6 0xfe434580ad12de 0x154c13f83c50d22) (w 0x12c4446812f0066 0xb40ec81dd01a2 0x1c34018813c8327 0x1a44161800501c6)) (q (w 0xbbc17684b1111a 0x2e9c1a0812f0602 0x9fc0c9868b03ba 0xc601680d10066) (w 0x51c28b82fd14dd 0x42071c12f036a 0xf7c17f83dd070e 0x50c53780e51882))) (q (q (w 0x1a44071896f00d2 0x6d402883e10962 0x26da071c12f0362 0x6d40288a6f0046) (w 0x38a072c12f0362 0xc407283010d16 0x154c016803301a2 0x181c479402d84fe)) (q (w 0x77c068c02d0063 0x50e30788b481c7 0x77c0a3c61111dd 0x1d942e74193805a) (w 0x14145c043279386 0x19e456b82f3020a 0x11c419387730e46 0x1a7447888db0d6e)))) (q (q (q (w 0x194446488ed0d36 0x2832193c8f911ea 0x19c446d4341805a 0x21dc1a08699070f) (w 0x74c3f58193064e 0x23e447a86511192 0x209447b802d03be 0xb40ef88c903b2)) (q (w 0x1a4c50740e381c6 0x77c13f80e3064f 0x1a3450740e3805a 0x77c071827f076f) (w 0x28e43d140e3805a 0x1fac0f181e70f92 0x1a6446d84710e2e 0x6e41a0869b10ee))) (q (q (w 0x23e447a86511192 0xe1c43b43c5805a 0x1fac507869b0d32 0x9fc1e287c503c6) (w 0x23e447a88f70ca2 0xb407188c91016 0xf1634c8874870f 0x5fc03c804f11c9)) (q (w 0x1f4c3d58815123e 0xfe60bd827f0c0e 0xfe40bd84d50999 0x298440043f9874e) (w 0x2884409869b0d32 0x23aa1fdc81b0fb6 0x1f6432b8403809e 0x1016383865100f2)))))) (q (q (q (q (q (w 0x16bc3e8844b007d 0x1036306857d1722 0x24543f78b2d0f9d 0x2b22219c9ff11c2) (w 0xe2c45985a30896 0x19d425c80590b4e 0x62436e89391332 0x1c5c3ec418984fe)) (q (w 0x2f2c3d987c708e2 0x1a642198189021a 0x1844309840d0d36 0xfe430683fb080a) (w 0x2b242ef85a48313 0x2464202c44b1426 0x184430688c11222 0x1e40ea838b0c26))) (q (q (w 0x62440b87ad0faa 0x1f1a0c4c3f904fe 0x1a643fe83f98ce2 0x194430687d10d36) (w 0x13543d987d50fb2 0x269463341898312 0x231c19a86db0a5e 0x1a6c34c88730736)) (q (w 0x201c3f3860d11a2 0x6260c4839b91b2 0x1a6c21bc699022d 0x246c37989c3134a) (w 0x4340d3860d0db6 0x1ebc3eb88d700f2 0x7cc0f881891032 0x38c0dc838703d6)))) (q (q (q (w 0xc9e13f8326870f 0x202221dc387005a 0x1a5c34a880105ba 0x75406680ee887f) (w 0x135408680790a5e 0x234440988e310fa 0x1ea448e88bd122e 0x1a5c48d87d10fe2)) (q (w 0x183430386930d2a 0xe1c07181b90c26 0x10ec0f881f303d6 0x3340718134819b) (w 0x4d634688f081df 0x234422584d5007d 0x2e442d7891b0fa2 0x183413f8a090afa))) (q (q (w 0x4d40f981f10d1a 0x38c0dc802d0c1a 0x33434580ef019a 0x23cc0318970807f) (w 0x181c15885e511de 0x1a0c3cd815b0c22 0x1cac32786c50f02 0x11c408987170e66)) (q (w 0x1fac34c88db0d6e 0x23d447c830103a6 0x336016869b10ee 0x23bc4798305019d) (w 0x184c3088607116a 0xc04500827f019a 0xfc1a0802d112a 0xc2066c02d1192))))) (q (q (q (q (w 0xb401f80cd174e 0x1dba066c02d064e 0x14bc06540cf866a 0x27fc43d88e10197) (w 0x204448a806d0d32 0x24bc5c887a70fde 0x1b6308867304fe 0x234420684cb0ca5)) (q (w 0x1a2413f8a091026 0x7a432940e38c1a 0x200c40a80ef8b62 0x239209ac3011402) (w 0x1eac43f87f30196 0x2a62182c5d31246 0xd1c0f482d30026 0xc1455d85b10ca6))) (q (q (w 0x38c34d8699026a 0x9fc303806d01e2 0xc0450086730372 0xfc34481f303d6) (w 0x2db2036c0cd03be 0xfc13f806d174e 0x238c0a680ca80db 0x204c3f887a910fa)) (q (w 0x18343498695123a 0x1a5c0f981eb0ce6 0xfc06681df00da 0x19201fc06d0d16) (w 0x29bc0fb406585fe 0x32e070838c80db 0x6cc54380811069 0x74441a4081858a)))) (q (q (q (w 0x11c438b87eb0112 0x20435c848511b6 0xbdc38c4081858a 0x1d840b68bb5019b) (w 0x3c6016814681c7 0x4d646d86710fd5 0xd045da8699156a 0x19441ad835f04e2)) (q (w 0x38c43b876111f2 0x1dfc46d41e9805a 0x1a64362872b134a 0x283c3bd87710ee6) (w 0xbcc0438a710fd6 0x1943e480f103d2 0x20406880e310ee 0x232447a88f90ca2))) (q (q (w 0xfc016827f11ee 0x20659a850680cb 0x10744b640878ade 0x11842cf859d05ca) (w 0x63438f85c5010e 0x1a6c2be824705fa 0x2b3c540869d071e 0x63601f806504fe)) (q (w 0x7a617e831d1495 0x25bc0f481751861 0x1a7c544827f0196 0xfe43d941e98afa) (w 0x7de32884d50ffa 0x1fcc123c77f11c9 0x1b1439589a510fe 0x1dec3b887730c0e))))))))) (q (q (q (q (q (q (q (q (w 0xe9c32881f70cf2 0x2b3c0bd819b135a 0x9fc06582f312de 0x6341c781e90d32) (w 0x247a0bdc03f00ca 0x6da0bdc17b0c0e 0xd7c19b818d8c0e 0x181c380419b86b6)) (q (w 0xf7c0cd81e985ee 0x66e0bd82af007e 0x35c0ed80b106bd 0x4f2058c11b05fe) (w 0xb1413f822717e2 0x5ec1ad819b07be 0x74403641f7807e 0x1f82036c34d0432))) (q (q (w 0x2f4a0e8c8750a5e 0x2ad438f8087089a 0x66c1ef81f700da 0xd7c138817b0162) (w 0x1b601f806506b6 0x1b40b38a891861 0x1b601f817b058a 0x2fa0b3c18d06b9)) (q (w 0x2f4c380808d04ee 0xbdc0b3834f0c0e 0xb141ef80b100da 0x1b6032803f02f6) (w 0x584289852f01a5 0x2dac0828a4b0296 0x11c43b887210e56 0x2c0c24a882f14e2)))) (q (q (q (w 0x241442787b91216 0x292a046c2f305ee 0x2dac28981050296 0xe543c087210e56) (w 0x1254417852f08e2 0x241442787b91606 0xcbc19d833701a6 0xda046c08d06b6)) (q (w 0x35c0ed801b0162 0x6e3b0811b04a2 0x1d840b6869d0119 0x148c0d0408d8036) (w 0x1dc45c7844b0ada 0x20bc26a8a710c26 0x1ee44858b03092a 0xbcc17b82a3120a))) (q (q (w 0x6c3b0835b06ba 0x2c601f806500da 0x340ff85a10e85 0xe0404c83c70776) (w 0x2e3c4bc844b010e 0xd3404486130c22 0x6c3b08b370432 0x26601f835f04e2)) (q (w 0x2fe095802312d9 0x1bfc069c6710fc9 0x231406bc8711166 0x112c5f686131186) (w 0x26455a871f010e 0x1b404680b10036 0x230204cc065007e 0x1c7c043844b0c26))))) (q (q (q (q (w 0x2644828ab50297 0x6c3b0835f04e2 0x2c401f806500da 0x272406b88c28133) (w 0x185c38f80870896 0x206502808081af 0x58c5c789790896 0x2fb20b0c61301ae)) (q (w 0x2a0c38f80870896 0x58c0a5416182c2 0xbdc1a78161120a 0x1b4046801b0ec2) (w 0x264058803f00ca 0x129c55380a28133 0x15ac548844b0a0e 0x28e1ba853b0ada))) (q (q (w 0x2c6544844b0501 0x21c1e386991571 0x52e10b856f0ada 0x5d40d980550a41) (w 0x141c24d837b0416 0x184c44441618ad6 0x115c0b0853714f2 0xd3410b80b10296)) (q (w 0x2fc13882ad0146 0x6c13f835b06be 0x1a643e640a39512 0xf1c04340b18c1a) (w 0x31aa0a5c56f0c5e 0xd7413c814b0896 0x28c17b80b10546 0x1d8400d808d0132)))) (q (q (q (w 0x6e01f806500da 0x1e42032c2bd16c5 0x6f4183406d8382 0x1ec447587f900f2) (w 0x26c43d5408d9036 0x1ca429186e304ca 0x4340ac8b6b16be 0x247c3e988e510fe)) (q (w 0x2f4c490881511a6 0x6c01680310c0e 0xcfc0db4099862e 0xe341ad835f0fe6) (w 0x21fc07084710e2e 0x234c48f88e516aa 0x181c49789211246 0x9fc18b809905fe))) (q (q (w 0x2b0c3da4099807e 0x206c0dd87f88147 0x20540dd87f28163 0xce419b8b028297) (w 0x59e0dd8ac082c3 0x26613f817f0131 0x21a43ed81c70311 0x1d8400d87b50f26)) (q (w 0x1b20bac099007e 0x624036c0a30376 0x5d60ba817b8036 0x15b4390853b01b1) (w 0x434538844b0ee2 0x2c0c3dc8b8f02f6 0x2ed4482882f1216 0xbcc17b82a3125a)))))) (q (q (q (q (q (w 0xb41ad835d079e 0x26401f87610036 0xa0c18d40d98c26 0x1ca437186c50352) (w 0x1a6446d8ad702b2 0x1f143e48877021a 0x23244058a0f01c6 0x21a41fd417b84fe)) (q (w 0x15ba0bfc807102e 0x20622e82ad0102 0xe041dd8007139d 0x2e3c4bc844b010e) (w 0x21e0408163067e 0x246c34d869901ad 0x21c0ba88d7124a 0x364197817b0102))) (q (q (w 0x1d8400d802d04fe 0x18343098099007e 0xcfc34c81348103 0x38c5da865110ee) (w 0x232447a88f9141e 0x1f32043c76111ee 0x9c43b083370d36 0x35e17f835b06be)) (q (w 0x148c1c587830d49 0x366225856d13b2 0x36443880d31165 0x302c47540d38ca2) (w 0x1f9a046c0d3011a 0x34e3cf839b037a 0x195c32880d918d5 0x41410b832f011a)))) (q (q (q (w 0xdc0a484f50996 0xb64128801d023e 0x9c404380d7069a 0x34c13f802d06be) (w 0x184c306835b02fe 0xbfc5dc803f0ec2 0x23600d80990102 0x1104117857f17e1)) (q (w 0x22a446089190712 0xdc0a484f5011a 0x85c16c801d023e 0x9445dc8761069a) (w 0xd7c138808701ae 0x9fc01682ff06b6 0x264309860d0102 0x6843c0408d807e))) (q (q (w 0x148c29d86a5092a 0x25e422584cb0ada 0x2414427890b171e 0x34e19782691506) (w 0x15b434c85230b29 0x234461891b0896 0x9c404380d701a6 0x2ee41ad835f02fe)) (q (w 0x184c306808105fe 0x9fc00d80990ec2 0xcca00dc03f005a 0x8646368007001a) (w 0x28043398337033a 0xd1a040c2710602 0xe7a043c20f046e 0xd3443080070022))))) (q (q (q (q (w 0x110405480c0811b 0x27042298aa3080e 0x280454c80130016 0x13cc3448683033e) (w 0x108a04cc3010d0a 0x29bc5e98a09039a 0x1a0c11285990132 0xb3c16d8bf115fe)) (q (w 0x9fc068838d011a 0x105404082711402 0xfc180835f010e 0x18c341408d8036) (w 0x26618082cf05b6 0x2641a385b10279 0xd7c0408087011a 0x9fc00d8301082a))) (q (q (w 0xf4209801b807e 0x2a2a00dc03f0036 0xb7c00d403d807e 0xbdc1518bac811b) (w 0x234349835b06ba 0xf600d803f007a 0x2a646884d50fa1 0x9c42bf8bf10f99)) (q (w 0x2cd41d68ab913b2 0x7244bc844b0ada 0x2e442d788a311fe 0x1a4c3b0860d064e) (w 0xfc016803d011a 0x54c470403d8036 0x1a2c01e403f8fde 0xa6c000401b8036)))) (q (q (q (w 0x23610d8138807b 0xf41ac820f0002 0x23ba01ec2fd0036 0x180c48940c18286) (w 0x86c12a40d39242 0x23cc30188ee81af 0x15f459f810a81b3 0x38e00d8001007a)) (q (w 0x4d630286030a65 0x248c3f98aeb10fd 0x1ce44d28135123e 0x20f20a1c6b70ab6) (w 0x4d440a87d3021a 0x1f140dc814303a6 0x5ee06c81758282 0x5020a1c1430281))) (q (q (w 0x1faa0a1c14309a2 0x23d446d88770cba 0x50e0a188f91192 0x5ee0dc817b1562) (w 0x24ac487860f117d 0x171c34c817a82ff 0x5d20bdc69b01a6 0x12a0bac5c70d32)) (q (w 0x156c39d81351272 0x36209ac7c50d6e 0x5ec34d82ff02ea 0x7820bdc0d301c6) (w 0x220443b887509a2 0x1b8c5cc418990e6 0x15744d787410337 0x67635b81b90d62))))))) (q (q (q (q (q (q (w 0x23cc0cfc6051169 0x20620c4c189033a 0x2ac40c488f700ce 0xac41028133012a) (w 0x8c56f8105035a 0xd5459b842f05d6 0xa2c03880b5052a 0x1a642b885e1133e)) (q (w 0x5ec34d822314ae 0xf400d800101c6 0x233c26a87ce80cf 0x1c8402c83c481c7) (w 0x135432885a90ee2 0x220443f887b1796 0x220c3de8873110a 0x233c34c843280b3))) (q (q (w 0x5ee30189111022 0x270c4d28699048d 0x1fcc5c686db0de6 0x1eac3e985d3102a) (w 0x5ec48f892311a6 0x1f5457587d88313 0x62402c419d8f66 0x166085869b01a6)) (q (w 0x7cc0ef81f103d6 0x2cfc000418980ce 0x37c09941a18afa 0xd5421782eb0046) (w 0x2cfc2f0899f0516 0x6240d080010446 0x6c03381f103be 0x1a640a14067807a)))) (q (q (q (w 0x6262e381b90287 0xcfc1a181751769 0x1a6c069818903c6 0x2fc409c41758216) (w 0x40ba81898446 0x19c1a8803d0036 0x5d634c88e4807b 0x68611189e517b5)) (q (w 0x77c0f980590002 0xd4c01e81eb03e2 0xf600d806706a2 0xa3417081ab0659) (w 0x286c31b826f0516 0x26fc14f82f70526 0x6a60008067948a 0x169c35b80450181))) (q (q (w 0x23c05b862d0d3a 0xbdc50d8637052e 0x7d461d829f05e6 0x6e400d81a90002) (w 0x27e43e2803d148a 0xbfc4df8000837b 0x1f0402788028383 0x18e40b581651152)) (q (w 0xb840388065065a 0xa2c14681bd0442 0x286c31b826f0be2 0x26fc14f82f70526) (w 0x6e418981a90002 0xf40e087c5148a 0xcd443b41658036 0x1cf435180470fd6))))) (q (q (q (q (w 0x19e43b98779134a 0x182448a416b8ca2 0x99c0b581a9923a 0x74c0ee824b13f2) (w 0x27fa0b5c7c50372 0x1b8c0d28c3f0c1e 0x278c4f681bd8ef6 0x169c4fc87c50cf6)) (q (w 0x7d404780b70c5a 0x76e038829f0372 0x12ea0fbc7471025 0x1f2c3db87bf02aa) (w 0x43408887c90f1e 0x69c0d286a11796 0x1de437189a50e7a 0x44633c877b0ee6))) (q (q (w 0x55648c86091221 0x2342088c6510221 0x5540d481110932 0x76c0f389f903ee) (w 0xa2c146807102d6 0x18dc2f2826f0be2 0xbcc17b82931436 0x59400089bf053e)) (q (w 0x7043e28a450372 0x19b2088c01b007a 0x147c31585a5083a 0x286c31b826f14a6) (w 0xa7c17b828b051e 0x44400089bf0446 0x44601e801b148a 0x450d808d163d)))) (q (q (q (w 0xd4c1a8803d0036 0xa4a0b2c111066e 0x26940ad416b93be 0x1ce443887e5188e) (w 0x11e07580470c1e 0x11c0edc60f1189 0x274023c0c101d6 0x6c00085db051a)) (q (w 0x311406d40eb8bca 0x3aa06dc8f71252 0x6e42f280db03ba 0x1b8c0d389d481d7) (w 0x2fc41a642058f16 0x14d4083420b84f2 0x1f3a123c6a70d46 0x1044207860f03aa))) (q (q (w 0x1b8c39e8c3f0abe 0x27b4123878b0f12 0x1dbc43b41d593aa 0x23243e4880b0fd6) (w 0x9042ee8a2503aa 0x302123c5e5051a 0x6e4123808f03aa 0xe420eac1f50bca)) (q (w 0x23ac215838b152e 0x5341d98ad50eee 0x206c3ec8885021a 0x75447c88d90ff2) (w 0x36c075820b0442 0xa4c2f2827902d6 0x41a9832f0372 0x59451987c50036)))))) (q (q (q (q (q (w 0x3ae01e811106a2 0xcfc1a1808d0c6d 0x6241a98a1b01d6 0x4441a8801b0002) (w 0x5441a408d807a 0xba40118115002b 0x3ae197828f10be 0x43614685dd1449)) (q (w 0x43404a84bd0029 0x36c0758221008e 0xd340b585e5065e 0x560c4829304f2) (w 0x20843ad814d175d 0x8c08281150e7e 0x217c174824100e2 0x11e197828b051e))) (q (q (w 0x81201bc3cb006d 0x319c4be80db812a 0x25406040eb80e2 0x36c353410d906a) (w 0x43426889290eba 0xa3435b807101d6 0x41408a85db0d32 0x11c1108037028a)) (q (w 0xb3416c80150996 0x179413c834d02d6 0x7640f18a330526 0x40c4808d03da) (w 0xcbc1a8835302ca 0xf40dc801b0222 0x284c2bf862c802b 0x14405083e71632)))) (q (q (q (w 0xb8434e85f9065a 0xa3434d8a2d0442 0x26cc31b82490516 0x7c40f58a45137e) (w 0xa7c50d81f303be 0x284c58c83ec808f 0xba422c823f0142 0xa2c42f85bf063e)) (q (w 0x35c10d89fd0802 0xd4419c8b1f0312 0x77c0f881eb008e 0x23614f8a1b03e6) (w 0x2841d8857d0a3d 0x217c4f3826f049a 0x15a206bc28b051e 0xdfc5028a130a36))) (q (q (w 0x18b43ca857f06ee 0x19e206dca1b1632 0x5544f68651037a 0x182407140eb83ee) (w 0x6a44fc80eb0152 0xa3434f807101b6 0x88c13785f90be2 0xbcc31b80d7145a)) (q (w 0x6e452289bf1366 0x286c0f981f103d6 0x77c000808d053e 0x2a601e80150036) (w 0x284c58c85cb0c59 0x217c2ee80230142 0x271206bc28b051e 0x2a5c1bb837f140a))))) (q (q (q (q (w 0x2c64316857f0b86 0x14bc08340e39436 0x1a8c38486a70d46 0x28400589dc81d7) (w 0x88407185db051a 0xd340b582cd01ae 0x624519829304f2 0xa7c04680a906a2)) (q (w 0x7c40ef81f30002 0x6c01e801503d6 0xf634d810a802b 0x15f43938af114ad) (w 0xf434d822313ca 0x23600d8001002a 0xbdc57986030e01 0x50a054c2950536))) (q (q (w 0x35e2e380d9176e 0x41e14e810b01a6 0x161c59b85eb005d 0x43614a829b167e) (w 0xd243d18c2f1015 0x34c2e381430223 0xd3400e811b0216 0x43408382ff06b6)) (q (w 0x4d2083c29d052a 0x35c06c808b1872 0x1a6406985c70282 0x9ac4c9810b1482) (w 0xd7c1a682f305fe 0x22e0838a7706ba 0x1c0406bc6030395 0x2a41ad80d9867e)))) (q (q (q (w 0x43414a829b0116 0x9a406b8330820f 0x180c47d863681af 0x2ccc3808b3f0237) (w 0xd741af834305fa 0x234045810714ee 0x22e00a801b0002 0x2741cc8b050869)) (q (w 0x42c05f89e102fe 0x6c000810d0152 0xa7402c80150116 0x5400d8001021a) (w 0xa6c054835b01b2 0x6c000810d052a 0x2545824059802a 0x1d54085817f0153))) (q (q (w 0x21940a440bf8c06 0x2c6c0bf40d98ade 0x2fc3a1800f0216 0x47c06c84f509f6) (w 0x85c16c801d022a 0xa5414e829b069a 0x22c06b82ff06b6 0x234000810d0536)) (q (w 0x16417f835b0036 0x52c027401d802a 0x1c404e881511ca 0x1a6448f88d30fa6) (w 0x42c0bf86031482 0x1ff426a819c809f 0x180c025405998ce 0x148c02c87871272)))))))) (q (q (q (q (q (w 0xcbc02784cb0ad6 0x290404e817a8097 0x12c487810b02fe 0x46c380404b869a) (w 0x12c069404f85fa 0x4045804f0686 0xd7453b801b011a 0x741af82ff05e6)) (q (w 0x294c145404b802a 0xbf40258b3f0446 0x6c000801d06be 0x29dc5d5401d802a) (w 0x12e3b08001053e 0xa8c1ae88630001 0x5400e804b042a 0x1a4c08540158036))) (q (q (w 0xbaa027c015003b 0x13c59f82230c92 0x5400083550536 0x10f43d440598036) (w 0x22f447883ab011e 0x156a045c6050c02 0x23cc472808d8a52 0x22e3e2808b1246)) (q (w 0x21f43e880cf0fe1 0x2fe1f98601123a 0x21fc3e980cf0fe5 0x7ac05f892311a6) (w 0x69c49887370116 0x3ec03881b9030e 0x2cfc32482f1020a 0x90412f82ff05fa)))) (q (q (q (w 0x2794145885f17b6 0x13c1118695051e 0x1a5c000869300b2 0x1c02027c0150036) (w 0xd6c14d8295067e 0xd0c4d0405986be 0xd7442f861a8117 0x7405fc10d0446)) (q (w 0x1a5c0008693009e 0x5aa027c0150036 0xa7c4df8a33103a 0x5ac11881ce819f) (w 0x18243f840d78802 0x27406040d98fde 0x1cf45cc855b03ee 0x56c3c587890dc6))) (q (q (w 0x6a403887c50d6e 0x182447140fb81b2 0x66c3c5410791c2 0x14bc0ef815b03ee) (w 0x6a403880d901f6 0x16aa06cc1070372 0x224c41988ef0a5a 0x10ac234855f0a26)) (q (w 0x193c32c862d0c9a 0x259433d86790b4e 0x3ec04688f681f7 0x270c4d289390e6e) (w 0x56436d86dd1262 0x7ac0fb87c512b6 0x2e6c08380d903a6 0x26fc0dc82f305c2))))) (q (w 0x1c413c81a906ba 0x179413789ab051a 0x1a5406b82610762 0xda434b8001053e) (w 0x5402786930036 0x11b 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1425454),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,138555110080726),(12,1139547609419415733),(13,16644751407),(14,16309420262),(15,337600155745882226489220089364759954243729),(17,12349202567),(22,794671),(23,12617949344),(24,131956428505135),(25,16912228399),(27,8892123369431062618246),(29,5030636817228700979763500968902807),(30,16108011707),(31,8486484144393913065499),(32,74962256293718162583183510),(34,36573843403009611417452576),(35,74962293160163819637825697),(37,132502695182382),(39,138555110064342),(44,8855265913930027081840),(45,114363102224523),(49,1121528814004224177),(50,102815746990227),(51,614091105752529451210163626143),(52,73148535320199122744590422),(53,8117346601489736564875),(54,5829873772406635765791),(55,34760011924705551143452694),(58,136905507004631),(59,557135889458884939332384465040),(61,968361891486384273),(62,927828394320977935),(63,23021416409799717678457549146281646526903000170646),(64,1135044007980130481),(66,8523364149786708156555),(67,1135044011536818345),(68,87971601817747),(69,96218878574749),(70,1135043460976001176),(75,72844938756707060769087634),(76,1121528811051458737),(81,5829873772406635765784),(82,927837191354318991),(83,1026919683100868776),(84,8671005660219421614219),(86,16980517096),(87,76171218804135863852015772),(88,9297870667660967288857),(89,1121528813870399686),(93,127008761061545),(94,5801308950768048777645503533146144),(95,74962256307231708297945248),(96,126458871267424),(99,515043509127709532471063355532),(100,309514329630138465305336471574),(101,599235523086534463552910262416),(102,12550840480),(103,5111781311226121239389142361956508),(104,16107962415),(105,136355549855864),(106,599232499923529776281020448914),(107,5111781311226121239389141825085612),(109,1544941102841195610536275469808502294588140847461473419416),(112,1089998115900424361),(113,188591443217920747181259093219530597598522162963251352),(114,118209849327775),(116,1135041812513890484),(117,7707939644315490162489976549113916),(118,703177750965524787600633831443),(119,75264524660127115457077442),(120,15436873775),(121,9298244509318241714379),(123,1089990971155439762),(124,27808651491857247890653210),(126,124808999395466),(127,69823398966410836710654086),(128,4888632707765602957909279837962384),(129,7969961814928219406489),(132,1121523863249158325),(133,16108044518),(134,9150666051475979231392),(135,74054971570132142487961751),(136,1008893188419747873),(137,12765561280206010277917),(139,63145348291008883589427106915930046584),(140,8523413693779649233055),(142,37783396492999085485949016),(144,932346289680801930),(155,136905506881717),(156,1089975026021990566),(157,6369300612288459074867893543829551),(158,73148498426729669305155752),(163,126458870366255),(165,8855148809891132743705),(168,7600896314770914394139),(171,8412728729037172129949),(173,14020088505352482938909),(176,1116996623987441784),(177,132502762291357),(179,10551803339584254976022),(181,623996742093032377854448730280),(182,132503701921952),(183,1008923428546789520),(186,131957166833754),(187,878304192523108507),(190,873792346625597578),(191,16108011726),(194,1135044011537268886),(197,8154433759264942268552),(198,98967925956655),(199,1085463729074946190),(200,8633913992245169733770),(201,126454643023919),(203,12148146333),(207,123159127662688),(208,127005942481071),(215,85222285762590),(219,98967925956720),(223,3579078221848289452046),(224,132503768866862),(228,9298244509318174744777),(230,8670902071379134398598),(231,8633913992795529773222),(232,8043618171438351753274),(235,9335169526511208620205),(237,138552290541671),(240,34760233285634986286137366),(242,72846193360509896198996128),(244,1080965626938589231),(247,1085496716772638891),(252,10994736874783114616842),(253,1044962122311327951),(254,1040449725517127827),(255,873790146729820294),(256,873792345753075846),(257,873796743799586950),(258,115158670748395722089086990),(259,8080606261020428746886),(260,873793445264703622),(264,9187564042673940971688),(268,107214464712872),(270,8412557571908487667847),(275,1035923583082487942),(276,119861331779735),(278,15369437304),(279,8892389116998885998797),(282,136904768397462),(284,9187564043226247192752),(286,6936818040514165268627),(299,1058442130840731787),(300,7932901688646181142558),(301,1053944579064430763),(302,136905439977641),(303,1053944578930204810),(306,123709823770769),(308,12147990681),(314,11611119761),(318,15436570671),(329,9150670557827942449320),(338,101167217770653),(341,7969961801734012715143),(345,13429734148749316948012),(346,1378164161628233746),(353,1089973376486105234),(355,101166882218129),(356,72846414748459278966317201),(358,132503299317935),(360,12685058198),(363,9187564041576979701936),(366,94905289007702009469853725),(378,4685796232328730441991036960227472),(380,797232252404785295),(387,10551947455322220896270),(390,1040449723772035231),(391,136904298692761),(392,9298244509318174679241),(394,86446239585456102966550550),(403,133605695946799),(405,1139547610426065065),(414,139100771778736),(416,15705309231),(421,616567590294136135259359084738),(427,623997044361407791257462669479),(432,623997044361407791257462661287),(433,1103500120501665942),(434,262473514573395310948597170186),(435,623997044361407791257663946920),(436,15705358563),(441,623997044324478254521815269548),(454,8855265913380808163472),(457,8486479672687237652682),(458,14020088512500852293692),(459,133057082089641),(462,14161477779),(465,102816686694576),(466,5111783787408652626005325860470984),(468,963883583378350214),(470,8892326058356624605360),(471,76171514087164425658630323),(472,9150670557827942441133),(474,1026919682631073959),(475,139103254724704),(479,1067478468093370536),(480,1139543210835968173),(487,132503768924305),(489,70428415436174596618125454),(490,12175328513094859710474),(492,8265082710607321956496),(493,70730204196260227071967433),(494,74961665925842512922214550),(495,11342708881),(496,16980025504),(497,981897982156300426),(498,1035931280737714350),(499,1053962173263995018),(500,873796744135131270),(501,9298167940976811344081),(504,74962330089703855699214486),(510,91270203826323),(512,9298244509318241452204),(513,41875103739562335667729359398095757326),(514,4888642616122284750832480480903312),(522,16711647392),(523,102816686669997),(524,119310837670039),(527,8486470663288824971398),(534,132506990485680),(535,127005942472854),(536,1135039612953878697),(539,63145348291008883589427116261778882680),(540,8855486620551492485288),(543,777499792744494537431679483933),(544,1013423729370775712),(546,113812541137055),(547,86441553675605619815735313),(548,9298244509316563935374),(551,623997044361407791257596919988),(553,8412728724089973784721),(556,96768768532615),(557,1085494517279621265),(561,1080987069898670224),(566,1026942225639629000),(575,601703846640862854327546560650),(579,118209446797447),(580,1089990970819895442),(582,1058460275534053515),(583,51990009038567735256424479),(584,8855491110951476633678),(587,133605160050835),(601,1040455773166624934),(615,118208238706830),(625,8633927505792965255215),(631,130303940468896),(636,2353044267738901761540322769477646),(638,1121530462734844057),(639,125908511481958),(642,132503702012077),(647,134706416558269),(654,9187582062569605939344),(655,127008760782983),(658,5030636812392518036413970671386770),(664,1121528813870096557),(670,12765709898993713274909),(672,9335079445721964413122),(674,995413729444282515),(677,1135030266232520860),(683,87421308977238),(701,16242229475),(702,16242262243),(705,1058442130840871051),(706,15571148995),(710,16711983320),(713,309521584070576447955929595929),(714,41875712444604633545805676750385307679),(726,34457559077345611443757074),(727,15705161775),(736,1080992019110232232),(737,1117020816129196200),(738,1117024664621220008),(742,1035947225669755014),(744,7708172341677700124820318760296474),(745,8855274911783164182555),(746,12987070831177165439005),(756,8892357580805304344770),(757,1040456870933176495),(761,8670987641972487217325),(766,1135037413930541228),(780,68915929865480813361356946),(795,8412526042313250930856),(796,7158129430352400441490),(797,576949579437753854169768378502),(801,1094493471136465043),(809,136905372786904),(822,8523413693231168536710),(823,1135041812513849524),(824,37783212025546253091168285),(827,1085496714558021774),(836,16711950489),(855,73148498440241567967330472),(856,1080977169931051089),(859,1135030266030686301),(861,76473745663680668939780273),(862,9150670557278186635437),(865,3514655),(866,3547451),(870,8966153550553823977646),(873,3416349),(874,3514653),(875,3547421),(876,3121439),(879,9150634525731381903510),(880,68917073721256414755258518),(881,3547423),(882,72846340947976033335263408),(883,788217906391629963),(884,2711851),(886,623994928445985477490598428826),(887,7158178974896506658975),(888,3383611),(889,3416379),(891,7933045822529712865423),(896,1080962878159519856),(897,15975236169797300600849),(901,76170628652458287555674268),(902,9187577558973266985127),(903,3285357),(905,69289822828910869351608530264234631194),(907,4612208486017445355549),(910,1135028616763613340),(911,9298172442926029996188),(914,136901010202784),(917,3383643),(919,1062978720112394410),(920,3514715),(926,3514721),(929,1035908187906162790),(930,1089951383434608754),(932,9298280541963685331113),(934,10552217703737335218207),(937,136905372426419),(941,702641815480746012),(942,1116972981198831736),(943,1053922586415644778),(944,16174620832),(945,9298010295746184970396),(946,3416435),(947,74055119180119577168830658),(948,3121495),(949,4908912642396202648349303235002568),(950,123705729695886),(959,940939013525403965817992208413),(966,343045836346250684676050210574561551048726),(989,1121529913515687966),(994,1117015867252736089),(1007,136901748457645),(1023,1117024664621293736),(1040,837749804301860922),(1045,927821796849270862),(1048,981864992377716826),(1050,1008886590141939808),(1052,9187568539678377894089),(1053,64080595611984007657504902),(1055,8892326053408620880033),(1057,1085489020191482032),(1060,11745435808),(1064,134702523916454),(1065,1121515068900982934),(1066,675620217716523094),(1068,70428415467721786926940354),(1070,139100570378413),(1071,96768768655499),(1072,1089973376754548902),(1084,118211594018951),(1094,13087531094),(1111,1134987379708313724),(1173,15436726385),(1174,1085466478122352670),(1175,16108011694),(1176,3383583),(1177,9150621011629736509529),(1178,9150666047626010296409),(1179,8892344068353730928655),(1183,1121514518809747640),(1187,8855473062466563088465),(1191,9039931532844889342146),(1193,68916778559838786648817806),(1194,16980025520),(1195,1080992019110232231),(1196,8117396149881932038292),(1197,10551947470165694996494),(1198,118208171557006),(1199,37782916841612276182507549),(1200,136904835448911),(1201,1135043461982658745),(1203,132506722082992),(1204,118211527385238),(1205,1089990971021205705),(1207,1089998115900219527),(1212,1085491219751624864),(1213,16711647408),(1215,9335079418780842295464),(1216,1292586425543950368),(1217,9187564044322335940742),(1219,2580767),(1221,101167016583337),(1223,1040449725382910154),(1224,1135039063399211168),(1230,9187573055923462799573),(1231,127005338452110),(1233,1067481767030907018),(1234,3416445),(1235,1135039059573743740),(1236,932341891634380959),(1237,8744810635517526139046),(1239,131955221053470),(1240,86441553675596823252877329),(1241,12617949360),(1242,76473745650164369412497576),(1244,1035926881885814886),(1245,14430003350),(1246,932341340804694166),(1247,132503769120943),(1248,9187577552375861838018),(1249,3416411),(1251,1040449725382910094),(1253,9187528005075795230806),(1254,23021338347661456369435631926623548306756984127644),(1255,62871780463815627174445190),(1257,139104395567264),(1258,126457662914590),(1259,1035945575462789254),(1260,564568667813843078033297686688),(1261,8929260079443331440723),(1266,15503745190),(1267,8892344067255361183910),(1268,1121524414145609758),(1269,783706608773414958),(1271,8265123215508995563547),(1273,932347939015483531),(1277,134702658117778),(1278,11745435790),(1279,8486340030308973068315),(1280,16711983288),(1281,1139512972655624358),(1282,132505715417264),(1283,72543814295617704243101838),(1284,16108044462),(1286,128657893621807),(1287,128657894260832),(1289,1085491219147604166),(1292,94905289007684416478355482),(1293,16175112368),(1294,1135037413930401964),(1295,1013428677307007121),(1298,8486466158039661658246),(1299,106393736979049514258399262),(1300,96218677100679),(1301,1094501715057696903),(1303,75263934283211826116313222),(1305,9298244482926741102748),(1306,9187577558970179903655),(1311,133601804075155),(1312,103915594293390),(1313,69521130766643865874161798),(1314,16174776489),(1318,9187577558970179903638),(1319,1085491220020134095),(1320,7158129430351393734795),(1321,16242204843),(1322,12349259827),(1323,9150666051479267508390),(1324,1040449725315760270),(1325,8412728729038447247554),(1330,725166407867940880),(1332,9187505493132019597506),(1333,68917073721253115616313494),(1339,12148146336),(1340,8892357587952331268290),(1341,118208238706842),(1343,936862535235526801),(1351,16712007896),(1367,10551947470165694996502),(1369,27808651491856696322809878),(1370,101167217762461),(1371,104576695564619044209549341),(1372,76171219020335037466517712),(1373,1121530463808970936),(1376,10551803340134145040406),(1378,1040449725517127830),(1380,62871780463815627778539664),(1381,114363102093451),(1382,29319845736440270149648410),(1386,29319698112917294823981078),(1392,127008023134343),(1396,113813011087441),(1397,114852565094406981989916701),(1398,4624869764775942602002249773301894),(1399,1026919682966675598),(1401,1035929631000485990),(1403,136904701657257),(1404,69521204589670402503540930),(1405,1026919682631098536),(1406,1121520017039089872),(1407,1035929081311772840),(1409,1116991675178483832),(1412,594278926709731764407953981584),(1416,101167016566953),(1417,1135041811104358579),(1420,72845492303137862524829848),(1422,123709555343519),(1423,8412566580757278351528),(1424,136905372426413),(1425,1089998116705755302),(1426,12765561280205473407007),(1427,118209849475225),(1428,16711565478),(1431,616563661100750440629039333570),(1434,123709354016928),(1435,124806650757288),(1437,1040450275608510671),(1438,1121528814205984976),(1439,9150666051479267565736),(1440,10551893412126692425745),(1441,16712106200),(1442,1026923531391565992),(1445,16309420206),(1446,8412526040113757872262),(1447,102816686661805),(1448,1135041812513841332),(1449,1053944029174366255),(1450,9298249016208954138736),(1451,9150566931049000927325),(1452,8412566580757278351527),(1454,623997044324487282064988283088),(1456,1026923531391606929),(1458,65591568229887283272237190),(1462,16980508846),(1463,269902967976462551764787347462),(1464,783713756471443502),(1465,1135041810500378803),(1467,846779546632274067),(1468,118209849475219),(1469,127005942497455),(1472,8523422685585539956886),(1473,842274297401966763),(1474,1085495068646301872),(1476,9298280542513306992820),(1477,76171514204273958687506601),(1479,927840490828922958),(1480,15705358383),(1482,16107659438),(1483,981870484633411611),(1484,86446239585456102966550542),(1486,16980426799),(1488,8265123242997524987979),(1489,873799492578656390),(1490,1026921882191233192),(1491,16980582641),(1492,264946977058585753522872246294),(1494,1053941280395296815),(1496,1085494518957662409),(1498,1008905284121591904),(1501,132503500464273),(1502,1008885483583037465),(1503,711654509138894875),(1506,29319845686869884500394006),(1507,6862891406993494630427),(1508,37782916796570231252451357),(1512,1089973375546343570),(1513,16107814959),(1514,132506721910957),(1515,136905573728345),(1517,1040438178899951791),(1518,9187505488733838868674),(1521,14020088509750865256508),(1522,9187505488733100589209),(1523,104576031414278396255363103),(1528,12685058214),(1529,86441553765684210439553055),(1530,8929061902373264679081),(1531,139104932921525),(1533,16107815019),(1534,5111783787408689510463731888718003),(1543,8855419025868774957083),(1544,8043708243427744768027),(1548,1121529913448792245),(1549,5801279225698446264863704062746656),(1553,94905289007684416478371869),(1556,1080963428250927248),(1576,596758433196655324194147631256),(1583,711652313672720417),(1586,1089975026156241062),(1590,6789212565475876470904)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1314897 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25e0be8a3f012d 0xa3c22c8a2b05e1 0x21da06cc29f0446 0x289a022c883008a) (w 0x1de4371873d034e 0x32449440fb8ef6 0x19ec47b88e91032 0x654291804501f6)) (q (w 0x1f1407a810501ba 0x279c62885e905e2 0x36410080a10582 0xd740dc80b7012e) (w 0x10ac179826b04da 0x2f6c12f80710b4e 0x217c14786290c56 0x286c4d5828b13ca))) (q (q (w 0x1a5c000829f0446 0x1a4c00d808d0d2a 0x35a022c015009e 0xa7c4df80cf0686) (w 0x23634986970002 0x234000829f0341 0x54027804505fe 0x52c3e940158036)) (q (w 0x13e05887d8808b 0x26c14582e510a9 0x8ac09e40b193e6 0x295418c40f590c2) (w 0x20444ff8167020a 0x21ec0f881df0f9e 0x7b449940fb8fde 0x23bc5e485d5128e)))) (q (q (q (w 0x6e443d87ef01f6 0x21fc301887a81f7 0xf342f14107807a 0x3ec28a82410bca) (w 0x1b14395873d0636 0x1e2c3c087890dc6 0x194419a852f0d4a 0x24443f788e1007e)) (q (w 0x15ec08586030d32 0x109201fc107007a 0x5fc0e6872f1322 0x2bfc2438287050a) (w 0x8ac1a682cf16f2 0xd6c1af8c6504e2 0x3ee01e810b002a 0x7e41f786e907a9))) (q (q (w 0xc6c28a804304c6 0x1b5c362872b0306 0x54c352878b0f02 0x183c34c88e50a5e) (w 0x243c3f983350c22 0x3ec0dc803f16aa 0x1a4c08585c7020e 0x180c48a403f8216)) (q (w 0xfe01f80439246 0x164c17286e111dd 0x1c5c297828b08d2 0x194419a824d0be6) (w 0x1fbc4dc87cf11c2 0xbcc48888fb10f6 0x1b8447940fb8af6 0xa2c234859305ca))))) (q (q (q (q (w 0x9342f987170a5e 0xbdc57980fa820f 0x41a07dc2fd05fe 0x1c044728335052a) (w 0x2d5443f87f30fa6 0x3ec301891f1206 0x54497817f0d32 0xbdc179810b007a)) (q (w 0x15ec01f82fd05fe 0xfe08586930086 0xd6207dc20f17e9 0x472083c343052a) (w 0x23bc49988e10a52 0x78c30186991222 0x180c4dc411583d6 0xd0c19f80f50536))) (q (q (w 0xfc08a835b06be 0x26e208dc03d0216 0xbf449786030116 0x42c08a811b05ee) (w 0x1cc5b74115807e 0x256c59286a1002e 0x1b8c39589a51362 0x1d0439b873908e6)) (q (w 0x5642ad860f159a 0x1f4c34c88e50a52 0x23cc49a87ab102a 0x7ac0f381d303c6) (w 0x247c08585c70372 0xf443f890f108a 0x16419f80f4802f 0xf400b835b06be)))) (q (q (q (w 0x2394038895a802f 0x93434c86e3051a 0xb433c88670ef6 0xd544798935102a) (w 0xbcc0dc81eb03a6 0xbf417b870105fe 0x164045892e80b3 0x5c17b82fd0e02)) (q (w 0x42c08a8b5510fe 0x1a4c021803d007e 0xea00bc0d30216 0x7ec25980410462) (w 0xbf405d8bda8077 0x2e541118b3f13ca 0xf600b869b0afa 0x38201fc6070001))) (q (q (w 0x261c18c404185fa 0x1f946088ac1066a 0x18144d788c510e2 0x4141f482b1012a) (w 0xc3421782eb0046 0x1a644cf828b06aa 0x279459f857d0bc2 0x6e400a803f0446)) (q (w 0x10e00b803d0082 0x26943bf81751411 0x69436d86f31386 0x174c40a87ab00f2) (w 0xb447981df03e6 0x21fc3f981b90002 0x205436d895a80b3 0x54c18688610e26)))))) (q (q (q (q (q (w 0x1c42f583550a5e 0x1a644cf828b11ca 0x88c59f857d0bc2 0x248c43f87f300b2) (w 0x104021891f1206 0x6e400b8015007a 0xcd40a68318807b 0x1665a5803c8087)) (q (w 0x2f6c324829b14ad 0x1ce11189e505d6 0x217c32480fd05e1 0x1cc17e8355167e) (w 0x5401e80590446 0x21407e403d802e 0x28245e9803b039a 0x89416782d116f2))) (q (q (w 0x32c0008c65069a 0xd6c1af8271172a 0x16601e8017002a 0x3fc03d81710d3d) (w 0x1ee4b7812f0362 0x11041b882e514d5 0xe8427f803b0b46 0x1c7c2e240858b1e)) (q (w 0x181c5e988f3010a 0x40168a090d32 0x5c00a805905fa 0x11fc43c4059807a) (w 0x1932045c051000a 0xb04264859b12c6 0x215424183fd092e 0x6c40da80510116)))) (q (q (q (w 0x162045c4b1025e 0x9ac3b140599696 0xd7c1ae828b064a 0xf402c8223021a) (w 0x7ac018403d802e 0x166000802d007a 0x2240d8815f10a9 0x226258896f025e)) (q (w 0xbe423382e50a49 0x25ac1ae80850b46 0x296421083430ffe 0xe8401d85df166e) (w 0x2f4c34c82ff05ee 0x402080cb1412 0xf45ca80590112 0x63201dc015002e))) (q (q (w 0x7a41ad835f067e 0x5c020803b04ea 0x1645ca8001007a 0xd6c19f84e28077) (w 0x2d2c01d404196a6 0xbf414d8bda8077 0x67c302878c80b3 0x1ac40ac8ad4810b)) (q (w 0x23cc49a88e50113 0x2544d7808510fe 0x78c217810501fa 0xa740dc81eb03a6) (w 0x267c145810d06aa 0x15f42f0869b0d32 0x279402c8b3f007a 0xec00b80150446))))) (q (q (q (q (w 0xd5442f80fc807b 0x1a5c03982f1017e 0x2cfc01e85770c92 0xec11189e500b2) (w 0x3fa00bc017002a 0x13ac081403b92de 0x9f4000403d85fe 0x21b401688f880e7)) (q (w 0x2ee5c88000810b 0x1a742fc83db0b85 0x2c64628862d02d6 0x32e0c98000817f) (w 0xe52069c4470f45 0xcd429784470db2 0x1fbc40888e110f6 0x6e430889110f4e))) (q (q (w 0x1a640a381f303d6 0x401680cb0176 0x184448a40cb80e6 0xa92065c0010196) (w 0x308c48c40e185ee 0x153a07ac7f51102 0x13842b685c3045e 0x1a644bc844b0e3e)) (q (w 0x2e4430886131176 0x5407880170ec2 0x4f2078c0010196 0x26e207ec35b067e) (w 0x58c07e82f70c22 0x4065876101e2 0x2c0a039c01700e6 0x1d840b68161005e)))) (q (q (q (w 0x244c308886a805f 0x271c03e407380e6 0x284a065c071126e 0x3f61e680f18742) (w 0xe84259844b00ed 0xb42d78a0f0592 0x1a6c2be80730d3a 0x1de0008017002a)) (q (w 0x401686991419 0x11a456288b481ff 0x3fc46d87170c26 0x21447a87eb0ca2) (w 0x5409781df10ee 0x1dc000802d00e6 0x2b14371874c81ff 0x1c5c1ca84690f16))) (q (q (w 0x22d434c88db0d6e 0x194419a8613141e 0x21440588f50fd6 0x40e000802d10ee) (w 0x16b2086c4770dc9 0x14f435286590cb6 0x1a64473852f01da 0x270c4d280f50086)) (q (w 0x69436d86d30de6 0x220440b8335029a 0x3d649387d50fea 0x16bc1d0844b05e9) (w 0xe8420241158afa 0x4762978aea8237 0x1f9436d89a5118a 0x46c05e88b310e2))))))) (q (q (q (q (q (q (w 0x3d430981150d32 0x40c0f881f30196 0x1cc00a84b101fe 0x1dc00081b9002e) (w 0x178c0298a58817b 0xb9430f8835039a 0x8940808ac90252 0x14e1d084b303f6)) (q (w 0x1ac0ca833f166d 0x128c25380510092 0x17a45708b3b013e 0x18d44c78a5908d2) (w 0x1d9402985710bbe 0x1a6446d895b0db6 0x1e43098a0f116a 0x225447687a30ca2))) (q (q (w 0x21dc042880b11ea 0x2f40f581e703a6 0x5403b8001005a 0x6e400b8073072e) (w 0x145407e88c280a7 0xc1c36d89c3156e 0x246c4748b57029e 0x1ae3fb869b0d3a)) (q (w 0x270c4d284370275 0x5340d286db0de6 0x2064065806b1106 0x7ac0ef81f30fee) (w 0x24a4435802d11ee 0x1cc00a81b900a6 0x15f408c4053802e 0x7c1fe406b8d36)))) (q (q (q (w 0x1ac03d803b00d2 0x6c40da82ff00a2 0xe5c258812f01ca 0x5b40668bac803f) (w 0xd7a01dc3970d36 0xab43e4806985fe 0x1fac08181110376 0x9ec3b1406b9016)) (q (w 0x11741af80c70c56 0x1de1e782ad08b6 0x1b40d286d90239 0x20140a888710fca) (w 0x46c45988c51182 0x32c30981150d32 0xec035803d00ee 0x1cc029801f072e))) (q (q (w 0xee0168017002a 0x112c27f84e113b1 0x184c5c789790742 0x3845da8b371762) (w 0x163c016803b02c6 0x5c0398053072e 0x7241c4403b802a 0x1ae34c85370a72)) (q (w 0xbc01e80770b29 0x540f2806b0a46 0xb447b8909115a 0x384581402f802e) (w 0xec40c802f02c6 0xe5c029801f0002 0x7e00b801500e6 0xbe10782fd015d))))) (q (q (q (q (w 0x1f843cc8079060d 0x1a4c05d403b90ea 0x11a40894053803e 0x1bd45d08731158a) (w 0xcd40a982dd01f2 0x23c446d86b7048a 0x74c43b80850fd6 0x4016812f03be)) (q (w 0x1b0c16480d280d7 0xb7407c86f51742 0x1adc4f78245066a 0x202c3f588f111b6) (w 0x40168877010a 0x306a039c06b0372 0x1b0c1e683d101e2 0x2efc29786f501f2))) (q (q (w 0x20241228335087e 0x20043ed881b1026 0x145407e887080f7 0x53c36d89c3156e) (w 0x7443f0887d0076 0x1baa01dc88510ea 0xb2c15a82b30e1e 0x1a9c352824307ea)) (q (w 0xc6c0c1818101da 0x1f4419a80430a5e 0x2be306891d0fe2 0x23ac4718a190fd1) (w 0x1bcc4d28b97015e 0xec5cc86db0da6 0x7cc065807b0077 0x18c430b807303e2)))) (q (q (q (w 0x1a4c03581b90002 0x1ce0f5832680d7 0x1ae000802d00d6 0x58c42a8b370a3d) (w 0xbdc045815d00a2 0x4bc07281b1036a 0x22e34984310962 0xb243d18111088d)) (q (w 0x3e437a8ba10d86 0x27bc19a82dd048a 0x1fac47888db0d6e 0xb443b80851016) (w 0x71c03d40858002 0x1ee3ed87b50f26 0x32c03d806d0075 0x185c042803d00ee))) (q (q (w 0x434984310c62 0x10201dc69500d6 0x1ac045803b02c6 0x1a5c21886950002) (w 0x5400f869300a6 0x19c0b6401f802e 0xbdc17e8637163e 0xa7c50d888d0dde)) (q (w 0x70419182ec8077 0x27f201ec12305fe 0x1a6c14f80bf011e 0x22ea020c4b10076) (w 0x2432029c6090c16 0x14e02988bd0c1e 0x9fc01e81f50082 0x12c400f803b0d36)))))) (q (q (q (q (q (w 0x2c4201ec017002a 0x1061a88b1f0646 0x2c405081690659 0xa34032822105c2) (w 0xf41df81e70516 0x26fc02389b30526 0xa7c50d8041148a 0x12c400b801f0076)) (q (w 0x5b4025403b802a 0x7c13f80170076 0x15c2ed89a28077 0x117c4de809d051a) (w 0xfc4316896712d2 0xa7c09781df03ba 0xfc405b862c807b 0xbfc172828d03ea))) (q (q (w 0x35c06789ab04de 0xa7c0178293007a 0x1d1408e88ae8083 0x1d6c41888210eba) (w 0x414041808f040a 0x2de459382ed03ea 0xb3417b822100e2 0x176c31b828b051a)) (q (w 0x286c02086990be2 0xbc149803d0372 0x5400f803b053e 0x43420f4041802e) (w 0xb9406d89bb07e2 0x33c4d585f90442 0xf450d869f01ae 0x7c414f802f0526)))) (q (q (q (w 0x3ac0ed8914808f 0x1b6c37989c3022e 0x41410289d5034e 0x38c03882ed065e) (w 0xa3416682f71366 0x1af42ed86370516 0x1040f880470d32 0xbc14985e5007a)) (q (w 0x5c00f829f1436 0xf60dc803b002a 0xe2422f84770ded 0x26ec1f8862d12d2) (w 0x17e44d5828d05ca 0x35c1d8810704de 0x10614f8a1b0d3e 0x18da023c2fd01f5))) (q (q (w 0x79c02085f1032e 0xa4c50d803d03d6 0xa7c00a803b008e 0x12a01ec017003e) (w 0x11c149803d09de 0x7c14f827f0076 0xd8c326403b802e 0x18b44b4838908f2)) (q (w 0xb9417089bb0dbe 0xbf41d885f91356 0x1a5c046836901ae 0x9fc00a803b0d26) (w 0x5c00f829f1436 0x4bc0ef807e8077 0x294c259851f0142 0x28424181fc807b))))) (q (q (q (q (w 0xf406c80970402 0x9ac315835d016e 0x18dc1df8249049a 0x1645ed82f705fe) (w 0xa2c4f2828f10be 0xa7c50d803b0446 0x5600a8017003e 0x2db400a40178d22)) (q (w 0xee4c58afe803f 0x28c3ed81c70f25 0x1a34085403d80da 0x2e740004041802a) (w 0x11c31b404b802a 0x75c50d89550d16 0x5c020804b053e 0x11c59f4017802a))) (q (q (w 0x7c34586910afa 0x7e00a80170d1a 0x54000802d076d 0x77c0f981148083) (w 0x6c346868b0082 0x5400b801f0002 0x8642a081e48083 0x1041f089d3176a)) (q (w 0xe5c000802d0036 0x2b42d985890d16 0x6e00b801f002a 0x77c073816f07b9) (w 0xea409480a105e2 0x82417f80b7083a 0x21844e983c1004a 0x27942d2885f051e)))) (q (q (q (w 0xa7c11189550c6e 0x15f42c485b30036 0x1a2c34880ad072e 0x5400b868d003e) (w 0x144c2498364802b 0xf3457440178a2a 0x182430788bc8037 0x1061eb8a68803f)) (q (w 0x255a023c57d0b49 0x7ac5478b290e3a 0xdac1b684208097 0xdbc1b584c280cb) (w 0x16242c5862680cf 0x1b62fe862a80d7 0x1f94438852f02b5 0xdb402040779166))) (q (q (w 0x1ee049848c8083 0x21c203bc49100ed 0x1fe40287e50086 0x190a042c4e900cd) (w 0x11e4597408d824e 0x193204bc4e9133a 0x10a2051c49d0952 0x4b415540ad87ce)) (q (w 0x5e40938544815f 0x9441d40b18e16 0x133c0d78969098e 0x664058853f02ba) (w 0x21f2012c3ff0aca 0x2ee43880b18c16 0x1a2c0128051099d 0x9658e85650d2e)))))))) (q (q (q (q (q (q (q (w 0xee4340863f0985 0x181448b40bd8786 0x29ea063cbfb017f 0x257a012c02503be) (w 0x1f6c40a80cb8bce 0x33640488051026 0x1a2c0358b5d0695 0x23aa067c5650d26)) (q (w 0x206c48e88c51752 0x1c74067801481a7 0x190402540cf8d16 0x1a2c00a80751686) (w 0x31c03b404b819e 0x33418a86db134a 0x32c3e3407581a6 0x6ec02287d10f86))) (q (q (w 0x182c4624045819a 0x25c00a4077923a 0x1f9430587f0812f 0x25c03a804f008a) (w 0x131408280bb0246 0x1c74025870b093a 0x1a5c349868b0a46 0x5642894025804a)) (q (w 0x22e430588fe808b 0x7ac2b7404b94f2 0x92025c53f0096 0x2f400a404f83d6) (w 0x163400a407588c2 0x13c2b7807508a6 0x9402585430a7e 0x5bc1f540258d26)))) (q (q (q (w 0x58c156806c8097 0x151c41f8684809f 0x2d7442c849d0c7e 0x1a2c0358ab9004a) (w 0x9402580150d26 0x2ef4405406d8d16 0x2ed203acc5f0f92 0x1d4134892d091e)) (q (w 0x16bc00040758552 0x17f43158097853e 0x12c2a5806d02c6 0x12e349868b004a) (w 0x29c1ff80a31075 0x1c59b800d085a 0x100411d804f0022 0x79c50d8a770bfa))) (q (q (w 0x1a2c15682751776 0x152c025804f8d26 0x2025c68b004a 0x20ac0af86e70c1a) (w 0x2bc063806d917a 0x28e349808d03a6 0x131439584690089 0x3242ae81050e6e)) (q (w 0x3841ef8b8e817b 0x2f4358827503ce 0x31c45a88051166 0x152c34985230146) (w 0x2bc03640a38d16 0x62a036c693011a 0x9d45c780350616 0x7143e1879d04d2))))) (q (q (q (q (w 0x22d403688050386 0x6dc03440358372 0x7143e987ab04d2 0x1a60dc88150386) (w 0x1a4c05180c70069 0x12c03b868b0a96 0x2ec34580250d26 0x170a012c6970d26)) (q (w 0x2ae41d682a90116 0x13a4273856300d6 0x1a5c349868b0ac2 0x19fc2854035804a) (w 0x2ed4025cab504d2 0xffc55c83ad0552 0x23b40e9816306fa 0x1a2c01a854b0a8e))) (q (q (w 0xd601284a30d26 0x22d2036c4e90029 0xd403bc06d018e 0xeb201ac0250d26) (w 0x1a4c2b0808b812e 0x1c0c399408d804a 0x13c59281590f46 0x22d44788ba11016)) (q (w 0x148c046854b11b6 0x1dc01a86930d16 0xf2046c0250d26 0x1ac1d68157055a) (w 0xf62b084eb09ce 0x58c1ff80750759 0xf42a58547009e 0x1dc0dc84a30d16)))) (q (q (q (w 0x943498035011a 0x12c3098b8e806b 0x58c11b829f0002 0xdf43498ab9075a) (w 0x128c2a383ff070a 0x1a2c2a9854b03a6 0x12e5fd88bc807b 0xf4025860b017d)) (q (w 0xf601280350d26 0x151c1ff86930115 0x128c34580350aa6 0x2f9c40a404f804a) (w 0x1cdc395860111ca 0x1d629184cb0ab6 0x1ea414e81e70189 0x256c5a0800100e2))) (q (q (w 0x204c471815917e6 0x156c3a086e300ea 0x1a203ac4cb0a46 0x13c400a40698c02) (w 0x1a440981c30fa2 0xf4027804b00ea 0x152c2a383ff080e 0x1a4c34580350aa6)) (q (w 0x2c2012c0250946 0x9434b88710d26 0x19c0368546804b 0x1a2c012837b06f2) (w 0xd61548724804b 0x2be201ec3ff1085 0x1aea025c49d0946 0x8a4176404f8466)))))) (q (q (q (q (q (w 0x2be4025876a80cf 0x845144025804a 0x9652d80248097 0x112c1c9806b0081) (w 0x9e4315404189d2 0xd7c4bd856700d3 0x31b2035c3010546 0x19c326406d8576)) (q (w 0x16f4035806d00cf 0x1a5433983010d06 0x1d63308b4280d7 0x293a03bc2110d5d) (w 0x8e4032804114b6 0x2f1a020c2d70896 0x214a045c1a3155e 0x26fc11e408d89d2))) (q (q (w 0x8740998011066e 0x28045a282ed1652 0x461808b2104ba 0x25e17d88510d09) (w 0x1a1c34285bb129d 0x2be0a681a48147 0x2c6001800b0265 0x294205dca8f0029)) (q (w 0xf2401c40bd8016 0x2fe04a82028073 0x19dc006800715d9 0xc04a8a42800f) (w 0x1612006c25b04be 0x22c43a40c58b62 0xc056408b862a 0x2f42015c9830056)))) (q (q (q (w 0x282002c0050256 0x2b64fe821b10be 0x3062063c2d50211 0xeec23640cb8612) (w 0x92066c425084e 0xc6a012cafd09d2 0x1bcc4e189a50ba2 0x21fc19a895b0db6)) (q (w 0x33e3498697122e 0xc0420a808106bd 0x10e4c380428103 0x274565805707a5) (w 0x18ec129800c80af 0xc02b895d0152 0x83c04e82fb0242 0xf1c2e0400d8426))) (q (q (w 0x15e2278683041e 0x564559801b1789 0x13a427e81328037 0xb8c11b83a28153) (w 0x13e446440d3951e 0x236c3f5880b11ea 0x4cc18780010066 0x1a742568b3b12b2)) (q (w 0x2c4c5b98b5106ce 0x2940dc80510d22 0x14145b0838d013e 0x29c20b8b4f0672) (w 0xac45a1864f01a6 0x1c415b82bd057e 0xce1718a010042 0x1a6c25f804706cd))))) (q (q (q (q (w 0xe3409f81330d22 0x105c5a7850516c2 0xadc15e82bf014e 0xb8c500802105ce) (w 0x21c1d140338066 0xcc171869100a3 0xf1c1d74033857e 0xafc5c485c106fe)) (q (w 0x2f5c0f040a5856e 0x1a74348883116e6 0x1d1417181050562 0xaf4101837b057e) (w 0xb9c4f287430ae6 0xafc15e87450406 0x1a6c3af40d38aae 0x34e01982bd01a6))) (q (q (w 0x21634480850265 0x27ac042802d1069 0xa42042c2bd0406 0xb9c04280d78652) (w 0xc841ad408581a6 0x225406cc76d03be 0x34c10182e3005a 0x2160428b71057a)) (q (w 0x34c04282e701ad 0x18645c18288810b 0x35e17183a281a7 0x1a440438b230149) (w 0xb9c15f801101ae 0xa4098811f0256 0x2ff2008c2e3010a 0xafc1718a01056e)))) (q (q (q (w 0x2f940994085974e 0x276c25b40d797ba 0x159c50340db8c1e 0x94c14840e1884e) (w 0x21408540e38126 0x24c17180d881cb 0x1bc46440d98022 0xb435b88db11ea)) (q (w 0x6cc1e681d30002 0x1f7a037c1730126 0x1bc02e40e784e6 0x29c12780d901ce) (w 0x2bdc1c585890d22 0x38c07285a50b3e 0xb9c08282b70126 0x15f40088173025e))) (q (q (w 0x19b4052405d857e 0xc17382e30d22 0x1be008812f010a 0x15f403782e300a1) (w 0x1a6c02e8691057e 0x127c24440518d3a 0x1a1202ec0f70d0a 0x1a44040406f8152)) (q (w 0x34c0428b948103 0x3c50080510066 0xadc17182e70022 0x12fc4eb4011857a) (w 0x1461818b8a8067 0x1441778b8106c1 0xadc15f80a70606 0x26040d340518022))))))) (q (q (q (q (q (q (w 0x95c04a80710d62 0xc041168ba4810b 0x13c43040938ce6 0x194444404f8456) (w 0x19e33e806680cb 0x29e0f9829d06bd 0x254a054c0c5114d 0x2ec34185cd094a)) (q (w 0x280404e8445001a 0x5418081210006 0x4fc5b280e081a7 0xe9441c863a81b3) (w 0xa1c14e80d90176 0x38e00a80270446 0xbb45a7821b1689 0x19041b040e585de))) (q (q (w 0x86c1698c6d10ba 0xbbc1768a4d085e 0x39e00a83010ce6 0xc0414a81a11255) (w 0x24aa075c8bf002a 0x22d2076c8bf0446 0x6b451788050112 0x1a644cf804b1166)) (q (w 0x17042d2857d14a6 0x106434181b9078e 0x25c16984150996 0xa6c30c806d17e2) (w 0xc045008673053a 0x2ca406f8889020a 0x1a544594089802a 0x201445a86b10192)))) (q (q (q (w 0xd340f381d303d6 0x1a2c0dc8871118a 0xd7c1ac8bf118ca 0x21c407580ed0112) (w 0x39c08280150602 0x18dc10d81ce8113 0x3ae12c88068193 0x1fcc491852f019d)) (q (w 0x1a5440a88e5181e 0xc040d0801c819f 0xb6c227401d802a 0x746328a350d52) (w 0x5418081a106b2 0x34e09780d2803b 0xdb405d85cd12a5 0xc045008a250c76))) (q (q (w 0x81c21c40ed802a 0x2de406c80bb01c6 0x19a420a80d301da 0xa14143844f05b6) (w 0x9c1738223146a 0xa7400a83011402 0x77c58440d38536 0xe8410080d900b6)) (q (w 0x4fc14880e10052 0x16c01080be80b7 0x1a0c02b83c713ca 0x37c20a809705a6) (w 0x34c5948c6510c2 0x8614e80150602 0x16c014809d0265 0x17044f285a50966))))) (q (q (q (q (w 0x25c5fb813f078e 0x319443080df082a 0x15f400a83011652 0x199c57740578d1a) (w 0x8402b8a35050e 0xa7400a83011402 0x198c57740218536 0x1b45948a35050e)) (q (w 0x7414d82950042 0x280433980e70112 0x10a200ec0150602 0x109a010c36b06da) (w 0x38202bc42907ee 0xc045a186830b32 0x2db4074405b802a 0x21fc33889ca8113))) (q (q (w 0x269c47287f3123e 0x2cec50486990c0e 0x119c332849f03d6 0x166421380570712) (w 0x193c04480bb0b6e 0xa8420a8b4b00b6 0x8ac2c78b4d04e2 0x541808a010076)) (q (w 0x8417380270002 0x1a6433888e48113 0x247c43f89231396 0x2763038a090fe6) (w 0xe2424f86611676 0x16dc2cc864f00ae 0x450080bb1686 0xd0c1a2858f0042)))) (q (q (q (w 0x8600a830106b2 0x1eac3378079019d 0x7cc279881500b6 0x8401f88f303be) (w 0x87c5a683450686 0x9c000802d1402 0x2241af81b906b2 0x2e22010c0150602)) (q (w 0x8c4354834d00e6 0x8457f870d041a 0xc04044835f06b2 0xb9c000802d002a) (w 0x147402d838c8043 0xfe10780150602 0x113413280cd143d 0xfc30388f303e6))) (q (q (w 0x2804010820f044e 0x401680150602 0x1d9c59d4021804e 0x28bc03780b1131e) (w 0x2c02a80310d12 0xe340d6809f001e 0x9c1808a01043e 0xfe000802d125e)) (q (w 0x15e4bd80b50829 0xb402dc1f30061 0x11b42b6803080e7 0x1cc53b80b90842) (w 0x31c5a183c70b32 0x2804107822705b6 0x9c000802d0602 0x54010803f00ae)))))) (q (q (q (q (q (w 0xd7c1388b4c80f3 0x15c03c807307be 0x28040138021007e 0x8600080150602) (w 0xa8420a806d18c9 0x19cc16381dd054e 0x1b201fcb290602 0x10541af8c6504e2)) (q (w 0x2ca4180867307be 0x54016805b00af 0x10e0218ac080b7 0x24011802912a5) (w 0x27ec5a1806f09e6 0x30a45a588608013 0x16c00a830112f6 0x2202dc0010042))) (q (q (w 0x37c00a83011402 0x16c5a58c648013 0x8601080150602 0xe3202dc08d0029) (w 0x272039c35f0456 0x7ac2b38b430c9e 0x16c0008073139e 0x6142cc82250b1e)) (q (w 0x1a34176869306c2 0xc0401082ef1412 0x2cd44ec405b802a 0x16a03cc1f3089a) (w 0x166403c807303be 0x1a4c1b081850b6e 0xbbc5008a090d1a 0x54180802105da)))) (q (q (q (w 0x86000802d0062 0x2f4a018c69310c1 0x7600e80010042 0x28ba010c6a90e19) (w 0x414021405b83be 0xc0459482ef0562 0x2ca41e3895680e7 0x1e615d81370196)) (q (w 0x140d68033084d 0xbdc5f8835a800b 0xd7c1518c6c8113 0x1ac1a0408d8112) (w 0x2d0c16186930c92 0x1ae00a80df13f6 0x18940028009028d 0x1ac5f882bb12f6))) (q (q (w 0x2d0c34185bb011a 0xbbc06f89fb1576 0xb433983011652 0x352002c01d002a) (w 0xb4c11a8abb0c4a 0xc0417382b90576 0x4cc25f89ce8013 0x1ec224850280d7)) (q (w 0x2e8c03581ad025e 0x28042f4813f00b6 0x1764079406b8602 0x2c092809f084a) (w 0x19a42f48b3d00d6 0x9c05486531576 0x24176803b00c6 0xc045008617055a))))) (q (q (q (q (w 0xb6c55d8afe8013 0xc04004897b059e 0x9c2988b4c8013 0xaa031c2ed15fe) (w 0x8c34986950886 0x9e44c180770c56 0x18c6368bd50a62 0xc04500867312f6)) (q (w 0xac15183b48057 0xd7a015c3011402 0xac00484150132 0x400280150602) (w 0x1a4c3a44005803a 0x14154801504ba 0x2e9c00a4005803a 0x1600e80050013))) (q (q (w 0x2e3a004c0090039 0x10541af80990546 0x2bfa015c3010ec2 0x286415888bd01de) (w 0x2bc36d86f300fe 0xbc402815100fa 0x7cc0f581df0fca 0x54180802b0372)) (q (w 0x400e8009118a 0x1443888b91112 0x2401688b48013 0x2f8a002c001000a) (w 0x269418c80450c66 0x56436d86f31386 0xbb2004c52912b6 0x904158828d035a)))) (q (q (q (w 0x5a022c31b0632 0x2f8c02f806109ba 0x1cf43c081830baa 0x1bd437886d50e62) (w 0x1f0c3f28c11008a 0xb1c0ec81d30f3a 0x22cc29481b9116e 0xbb40828bc4802f)) (q (w 0x1c0f782cd0856 0x5640048071051a 0x22cc2948017100a 0x171c34986991182) (w 0xc0445a88891436 0xac0dc8ba7118a 0xa7c00a897b065e 0x68400f88ba800f))) (q (q (w 0x1c14f80150602 0x1e00e800510e2 0x1c10685bd06e5 0xa7c00a8301174e) (w 0x1e444801d000a 0x159c31585ef00a5 0x286c16d8b431382 0xc040d0897b1112)) (q (w 0x540158005053e 0x1a7a004c007003a 0x28c39785210cc2 0x159405e80551686) (w 0x28453c856708a2 0x9e41358a410c56 0x1cc11080090c6e 0x77c3f2802f100a))))))))) (q (q (q (q (q (q (q (w 0x29c46281b903d6 0x2e9c015897b0342 0xa7c50d80150602 0x21c4444801d000a) (w 0xc0400a4007800e 0x5e42e897e8013 0xcc58c8a7f03e9 0x16ec0068b43027e)) (q (w 0xb6c19f822105da 0x26fc5f882cd018e 0xa7c00481a106be 0x6fc3ad400d802a) (w 0x5dc40185211062 0x15441b78013112a 0x6a009c4f717ca 0x21bc44a8891020a))) (q (q (w 0x198432085e905da 0x6e34f86b70f76 0x12b431c80dd0289 0x19bc287852106f6) (w 0x2d0c00d869516a2 0x106c20e872f0026 0x314401b842b0886 0x23c04a809b0c56)) (q (w 0x290413c89a900e2 0x18dc0838bd504d6 0x286c00b8015001a 0xd7c0dc81a1137e) (w 0x4e2006c29f0012 0x83410d80c90d26 0x26fc50d800d041e 0x322006c29f0012)))) (q (q (q (w 0x286c107802f0bda 0xef44e64013853e 0x27042e1837f140a 0x18ac5c28a1b0bde) (w 0x19c34f401b8896 0xda40b580411686 0x18dc16682db0036 0x18ac13c8013002e)) (q (w 0x112c5c281eb00ca 0x26fc1af81a1001a 0xa7c50d80070012 0x1a44002c01d000a) (w 0x1b3404380a4800f 0x26180897b07ca 0x42a006c0d10001 0x2d3c02882eb0446))) (q (q (w 0xc04500800d0d36 0x1e0028007002a 0x174099893f0749 0xa1434e8b7700b6) (w 0x26cc03c86670cd2 0x8841118b4d066e 0x44175821b146a 0x1a245a780e503be)) (q (w 0x361808a010102 0x2e540038005002a 0x441774007800a 0x4e18080119652) (w 0x43a00bc6970009 0x2cc188805b027e 0x15f411e86531576 0x26cc34d89bf0076))))) (q (q (q (q (w 0x5c12e8b4d066e 0x2c84028821d05da 0x28040408ba70026 0x5400380050602) (w 0x1e1c082d6800b 0x15a00bc55701d5 0xdbc051401b8102 0x18a42cb85e2803b)) (q (w 0x17c40c780550e5e 0x7e14c824d0516 0x2b2015c2fb1369 0x16c41b9402f8536) (w 0x54180804e8067 0xc045014037841e 0x10619580148077 0xda022c0930029))) (q (q (w 0x255401d40378082 0x1064023403b802a 0x83c00c802b0576 0xbbc59480050816) (w 0x258200cc0150602 0x22416d80c7146a 0xd7c1388005008a 0x11e00a84150602)) (q (w 0x4027c6130009 0x11e023884900a3 0x156002840b02fd 0x88c02bc6130001) (w 0x248c40a807300bb 0x5400287f310fe 0x11c0f581df0372 0x11e002860500aa)))) (q (q (q (w 0x12c2d285e10321 0x11c02e80108097 0x17e00280150602 0x1f7c4bd83370089) (w 0x340044061802a 0x2602f8047002a 0x2419b869706ad 0xc04023801100be)) (q (w 0x8401d4009802a 0x24180897b067a 0x217409e400d802a 0x1aec01b802b008a) (w 0x1a44010c0150602 0x22006c009001a 0x1a3400c402b8d22 0x6642e8223008a))) (q (q (w 0xc04015803700a2 0xae0068009002a 0xcf41a280410089 0x34015897b12aa) (w 0x2600a83010012 0xd14022804102fd 0xc0419e895512f6 0x36002840b002a)) (q (w 0xdc00a83010031 0x1a44028800d0042 0x8c014804a801b 0x10bc00989e507d2) (w 0x54180822316f6 0x14205805102fe 0x299402187ea8033 0xfc158810503ce)))))) (q (q (q (q (q (w 0xc0459482ef0036 0x6e443b80ab002a 0x6e00a80130036 0xc0461480311419) (w 0x23e400d80150026 0x240068001005a 0x25ec3498c64801b 0x4016800d141a)) (q (w 0x5400980090602 0x4e30288f2801b 0x4c30280851029 0x35c02484090a46) (w 0x175c2ef858304ae 0x6e420c85a50afa 0x1b420a8463012e 0xa542f5829d0c32))) (q (q (w 0x41400681a100b2 0x142058b2905de 0x541808673045a 0x2c00780030012) (w 0x15402e80550032 0x2d644df4003800a 0xc339822d053e 0x2600a83010022)) (q (w 0x14c4019400d80a2 0xf8c22a83d88023 0x93400f862b0bc6 0x2e2402285bb0be2) (w 0x1a645d380050816 0x684349857b04ba 0x13c0008003053e 0x1bb2009c0150602)))) (q (q (q (w 0x660ff839d0582 0x684002840b0181 0xc0278001053e 0x14a00dc0150602) (w 0x1420582130026 0x13c000829f0342 0x7e00180150602 0x8645785d50eb5)) (q (w 0x2de446c85d50fcd 0x69c49887370042 0xd7c0dc8ba7002e 0xc0278001053e) (w 0x41401180710036 0x5e00a830105da 0x8606d87690d4d 0x206c3ec8403124d))) (q (q (w 0x1a4c34c86b70042 0x12c42818383143a 0x2dc31585e5002e 0x132c09f81f50106) (w 0xbb42dd8b43020a 0xd3416680c705b6 0xcbc0d08ba7000a 0xa7c1af81b9137e)) (q (w 0xc04006804f0002 0x1c400f8003002a 0xcfc0178044802f 0x102c01180171776) (w 0x13c00089bf000a 0x7c00a83010006 0x2f7422a80c2802f 0x8600780b1009a))))) (q (q (q (q (w 0x1d04371808b13d1 0x97c34c86b70ab6 0x4fc01c81f50042 0xbb45a181050996) (w 0xb3419f80c705b6 0xa344fe822115f6 0x102c00f8017051e 0x2e9c339822d000a)) (q (w 0xa7c1af81b9137e 0xc006804f0002 0x5e00d80150602 0x5bc0f78a1d0c55) (w 0x2d0c09785030706 0x31c16d82ed0b76 0xa345208afb059a 0x19cc11680050816))) (q (q (w 0x28cc0ec81dd137e 0xa7c1af801703a6 0x2e9c006804f0002 0x6e00180150602) (w 0x117c1bc803d0031 0x9e4315842d07b2 0xbbc16680450026 0x6b40d5809105da)) (q (w 0x74c519801b0046 0x26fc1af801703ba 0x340278001053e 0x2e9c18080050816) (w 0x29e2000c0150006 0x9e4315856700ea 0x8b416682c3008a 0x244df80010ce6)))) (q (q (q (w 0xc04001829f06be 0x114400e4009802a 0x16c0998025165e 0x3c005800905da) (w 0x6840ef802f0142 0xa7c053800706be 0x19cc11680050816 0x8c00086890006)) (q (w 0x112003c0150602 0xd41af82710132 0xc00a8301082a 0x1414f80568013) (w 0x1c0c740058006 0x144bd826b0006 0x1d4c001400d802a 0x1a41a6400f802a))) (q (q (w 0x2e9c16781eb001e 0x4004800512f6 0x2d0a009c0150006 0xb04009856713f6) (w 0x341808a33027a 0xb3c0f5800f069a 0x1400a897b174e 0x14c400180010012)) (q (w 0x2e9c167800f069a 0x400481eb0006 0x3e00a800512f6 0x18b2008c0c50021) (w 0x240018a8f0ace 0x4e00a80050002 0x159c00581ef04bd 0xb6c1468b4300de))))))) (q (q (w 0x260c0308045000e 0x77c00180130b7a 0x144bd80010012 0x3c17682eb004e) (w 0x2bfa000c0150602 0x44000820d001a 0x2e9c002897b001e 0xa83010006)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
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
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h55 h91 h96 h123 h125 h128
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u34 := Z1712
  have u98 := Z1713
  have u119 := (R u55 Z2806 55)
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u59 := (R u63 (R u55 Z3241 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u95 := (R u127 (R u125 Z3256 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1314897 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3965,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 (R u65 Z862 65) 82),(R u98 Z1943 98),(R u63 (R u55 Z2808 55) 63)⟩,⟨⟨Z328,Z4062,Z328,Z328⟩,(R u55 Z1133 55),Z2103,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R Z509 u66 66),Z4145,(R Z509 u66 66),(R Z509 u66 66)⟩,(R u96 (R u91 Z1427 91) 96),Z2270,Z3635⟩,⟨Z694,(R u98 Z1737 98),(R u34 (R u18 Z2557 18) 34),Z3873⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3986,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u91 Z960 91),(R (R Z2005 u111 111) u119 119),Z2898⟩,⟨⟨Z348,Z4093,Z348,Z348⟩,(R u96 Z1222 96),(R u98 Z2152 98),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z547,Z4163,Z547,Z547⟩,Z1479,(R Z2324 u111 111),Z3716⟩,⟨(R Z746 u47 47),Z1789,(R Z2643 u119 119),Z3908⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4007,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1023,Z2039,(R u125 Z2945 125)⟩,⟨⟨Z401,Z4111,Z401,Z401⟩,(R u91 Z1277 91),Z2211,Z3333⟩,⟨Z612,(R u96 Z1539 96),Z2369,Z3764⟩,⟨Z782,(R u98 Z1836 98),Z2696,Z3927⟩⟩,⟨⟨⟨Z262,Z4027,Z262,Z262⟩,Z1076,Z2060,Z2994⟩,⟨⟨(R u65 Z447 65),Z4127,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u91 Z1369 91),Z2250,Z3465⟩,⟨Z647,Z1659,Z2472,Z3830⟩,⟨Z814,Z1894,(R u125 Z2744 125),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3971,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u82 Z902 82),Z1955,(R u63 (R u55 Z2817 55) 63)⟩,⟨⟨Z333,Z4080,Z333,Z333⟩,(R Z1176 u95 95),Z2115,(R Z3123 u128 128)⟩,⟨⟨Z516,Z4150,Z516,Z516⟩,(R u96 Z1433 96),Z2274,Z3644⟩,⟨Z711,(R u98 (R Z1745 u66 66) 98),(R u98 (R u82 Z2583 82) 98),Z3878⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3993,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z985 18),(R (R Z2010 u111 111) u119 119),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z352,Z4098,Z352,Z352⟩,(R u96 Z1226 96),(R u98 Z2160 98),(R u125 Z3210 125)⟩,⟨⟨(R u91 Z554 91),Z4167,(R u91 Z554 91),(R u91 Z554 91)⟩,(R u125 Z1491 125),Z2332,Z3724⟩,⟨(R (R Z750 u31 31) u47 47),Z1794,Z2652,Z3913⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4012,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1051,Z2043,(R u125 Z2956 125)⟩,⟨⟨(R u1 Z408 1),Z4115,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u18 Z1306 18),(R (R Z2222 u111 111) u123 123),Z3375⟩,⟨Z617,Z1545,Z2377,Z3793⟩,⟨Z790,(R u98 Z1840 98),(R u55 Z2701 55),Z3931⟩⟩,⟨⟨⟨Z277,Z4031,Z277,Z277⟩,(R u82 Z1103 82),Z2064,Z3007⟩,⟨⟨Z455,Z4131,Z455,Z455⟩,(R (R u91 Z1388 91) u95 95),Z2255,Z3525⟩,⟨Z652,(R u34 (R u1 Z1669 1) 34),(R (R Z2482 u111 111) u128 128),Z3840⟩,⟨Z818,Z1905,Z2767,Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3975,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z909 82),(R u55 Z1968 55),(R u63 (R u55 Z2824 55) 63)⟩,⟨⟨Z340,Z4084,Z340,Z340⟩,(R (R Z1181 u95 95) u119 119),(R u34 Z2122 34),(R u127 (R u125 Z3154 125) 127)⟩,⟨⟨Z530,Z4155,Z530,Z530⟩,Z1440,(R (R Z2297 u47 47) u61 61),Z3665⟩,⟨Z720,Z1763,(R u55 Z2595 55),Z3896⟩⟩,⟨⟨⟨Z158,Z3998,Z158,Z158⟩,(R u82 Z1000 82),Z2019,Z2912⟩,⟨⟨Z385,Z4103,Z385,Z385⟩,Z1235,Z2170,Z3222⟩,⟨(R u91 Z558 91),Z1507,Z2341,Z3739⟩,⟨(R (R Z773 u95 95) u111 111),(R u34 Z1802 34),Z2678,Z3917⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4018,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1059,Z2051,Z2966⟩,⟨⟨(R u1 Z423 1),Z4119,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u82 Z1322 82),Z2229,Z3439⟩,⟨Z625,(R u96 Z1644 96),Z2381,Z3810⟩,⟨Z805,Z1866,Z2710,Z3935⟩⟩,⟨⟨⟨Z300,Z4053,Z300,Z300⟩,(R u82 Z1113 82),Z2076,Z3017⟩,⟨⟨Z486,Z4136,Z486,Z486⟩,(R (R (R u91 Z1393 91) u95 95) u123 123),Z2259,Z3589⟩,⟨Z657,(R u98 (R u65 Z1695 65) 98),Z2488,Z3858⟩,⟨(R u96 Z822 96),(R u34 Z1917 34),Z2783,Z3956⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3979,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 (R Z916 u66 66) 82),Z1985,(R u55 Z2860 55)⟩,⟨⟨Z344,Z4089,Z344,Z344⟩,Z1212,(R u34 Z2137 34),(R u127 (R u125 Z3164 125) 127)⟩,⟨⟨Z543,Z4159,Z543,Z543⟩,(R (R Z1470 u31 31) u61 61),(R u125 Z2308 125),Z3686⟩,⟨Z724,Z1778,Z2630,Z3902⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4003,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1010 82),Z2028,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z389,Z4107,Z389,Z389⟩,(R u91 Z1264 91),(R (R Z2195 u47 47) u59 59),Z3323⟩,⟨Z587,(R u96 Z1528 96),Z2357,Z3759⟩,⟨Z777,(R u98 Z1826 98),Z2682,Z3921⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4023,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1070,Z2055,Z2977⟩,⟨⟨(R u65 Z440 65),Z4123,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u82 Z1331 82),Z2236,Z3460⟩,⟨Z634,(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R Z2456 u47 47) u64 64),Z3817⟩,⟨(R u96 Z809 96),Z1881,(R u125 Z2734 125),Z3939⟩⟩,⟨⟨⟨Z308,Z4058,Z308,Z308⟩,(R u82 Z1120 82),Z2093,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z498,Z4140,Z498,Z498⟩,(R u91 Z1423 91),Z2266,Z3613⟩,⟨Z669,(R u98 Z1731 98),Z2537,Z3863⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1936 98),Z2795,Z3960⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3968,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 (R u65 Z864 65) 82),(R u98 Z1944 98),(R u63 (R u55 Z2811 55) 63)⟩,⟨⟨Z329,Z4063,Z329,Z329⟩,(R u55 Z1145 55),Z2106,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R Z510 u66 66),Z4146,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u91 Z1429 91),Z2271,Z3639⟩,⟨Z695,(R u98 Z1739 98),(R u34 (R u18 Z2560 18) 34),Z3874⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3990,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u91 Z961 91),(R Z2006 u111 111),Z2901⟩,⟨⟨Z349,Z4094,Z349,Z349⟩,(R u96 Z1223 96),(R u98 Z2154 98),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨(R u91 Z548 91),Z4164,(R u91 Z548 91),(R u91 Z548 91)⟩,(R u125 Z1480 125),Z2329,Z3718⟩,⟨(R (R Z747 u31 31) u47 47),Z1790,(R (R Z2645 u119 119) u123 123),Z3909⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4008,(R u1 Z201 1),(R u1 Z201 1)⟩,Z1025,Z2040,Z2946⟩,⟨⟨Z402,Z4112,Z402,Z402⟩,Z1286,(R (R Z2217 u111 111) u123 123),Z3337⟩,⟨Z614,(R u96 Z1540 96),Z2370,Z3767⟩,⟨Z784,(R u98 Z1837 98),Z2697,Z3928⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4028,(R Z270 u2 2),(R Z270 u2 2)⟩,(R u18 Z1082 18),Z2061,Z2995⟩,⟨⟨(R u65 Z449 65),Z4128,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u91 Z1370 91),Z2252,Z3467⟩,⟨Z648,(R u34 (R u1 Z1663 1) 34),Z2474,Z3833⟩,⟨(R u96 Z815 96),Z1900,(R Z2749 u119 119),Z3948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3972,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z903 82),Z1958,(R u63 (R u55 Z2820 55) 63)⟩,⟨⟨Z334,Z4081,Z334,Z334⟩,(R (R Z1177 u95 95) u119 119),Z2116,(R u127 (R u125 Z3151 125) 127)⟩,⟨⟨Z517,Z4152,Z517,Z517⟩,(R u96 Z1437 96),Z2275,Z3651⟩,⟨Z716,Z1746,(R u98 (R u82 Z2586 82) 98),Z3879⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3994,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z997 82),Z2011,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z353,Z4099,Z353,Z353⟩,Z1227,(R u98 Z2161 98),(R u125 Z3211 125)⟩,⟨(R u91 Z555 91),(R u125 Z1492 125),Z2333,Z3733⟩,⟨Z752,Z1795,Z2655,Z3914⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4013,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1052,Z2045,(R u125 Z2957 125)⟩,⟨⟨(R u1 Z414 1),Z4116,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u18 Z1308 18),Z2223,Z3399⟩,⟨Z618,Z1546,Z2378,Z3794⟩,⟨Z792,(R u98 Z1841 98),(R u55 Z2703 55),Z3932⟩⟩,⟨⟨⟨Z281,Z4032,Z281,Z281⟩,(R u82 Z1107 82),Z2065,Z3013⟩,⟨⟨Z459,Z4132,Z459,Z459⟩,(R (R (R u91 Z1389 91) u95 95) u123 123),Z2256,Z3559⟩,⟨Z653,(R u98 (R u65 Z1689 65) 98),(R (R Z2484 u111 111) u128 128),Z3848⟩,⟨(R u96 Z819 96),(R u34 Z1906 34),Z2776,Z3952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3976,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u82 Z910 82),(R u55 Z1970 55),(R u63 (R u55 Z2826 55) 63)⟩,⟨⟨Z341,Z4085,Z341,Z341⟩,Z1182,(R u34 Z2125 34),(R u127 (R u125 Z3161 125) 127)⟩,⟨⟨Z539,Z4156,Z539,Z539⟩,Z1447,(R (R Z2299 u47 47) u61 61),Z3670⟩,⟨Z721,Z1764,(R u55 Z2606 55),Z3897⟩⟩,⟨⟨⟨Z159,Z3999,Z159,Z159⟩,(R u82 Z1007 82),Z2020,Z2922⟩,⟨⟨Z386,Z4104,Z386,Z386⟩,(R Z1256 u27 27),(R (R Z2191 u47 47) u59 59),(R Z3229 u128 128)⟩,⟨Z560,Z1509,Z2343,Z3741⟩,⟨(R (R Z774 u95 95) u111 111),(R u34 Z1803 34),Z2679,Z3918⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4020,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1063,Z2052,Z2968⟩,⟨⟨(R u1 Z426 1),Z4120,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u82 Z1323 82),Z2230,Z3452⟩,⟨Z628,(R u96 Z1646 96),Z2435,Z3813⟩,⟨(R u96 Z806 96),Z1867,(R u55 Z2712 55),Z3936⟩⟩,⟨⟨⟨Z302,Z4054,Z302,Z302⟩,(R u82 Z1114 82),Z2083,Z3071⟩,⟨⟨Z491,Z4137,Z491,Z491⟩,Z1394,Z2261,Z3591⟩,⟨Z658,(R u34 Z1719 34),Z2499,Z3859⟩,⟨(R u96 Z823 96),(R u34 Z1918 34),Z2789,Z3957⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3980,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u91 Z948 91),Z1988,(R u55 Z2862 55)⟩,⟨⟨Z345,Z4090,Z345,Z345⟩,(R u96 Z1213 96),(R u98 Z2145 98),(R u127 (R u125 Z3165 125) 127)⟩,⟨⟨(R u91 Z544 91),Z4160,(R u91 Z544 91),(R u91 Z544 91)⟩,(R (R Z1471 u31 31) u61 61),(R u125 Z2310 125),Z3691⟩,⟨Z725,Z1779,Z2636,Z3905⟩⟩,⟨⟨⟨Z194,Z4004,Z194,Z194⟩,(R u82 Z1011 82),Z2029,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z398,Z4108,Z398,Z398⟩,(R u91 Z1265 91),(R (R Z2196 u47 47) u59 59),Z3325⟩,⟨Z588,(R u96 Z1529 96),Z2359,Z3760⟩,⟨Z778,(R u98 Z1827 98),Z2690,Z3922⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4024,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1071,Z2056,Z2978⟩,⟨⟨(R u65 Z441 65),Z4124,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u82 Z1332 82),Z2240,Z3462⟩,⟨Z637,(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R Z2458 u47 47) u64 64),Z3818⟩,⟨Z810,Z1882,(R u125 Z2735 125),Z3940⟩⟩,⟨⟨⟨Z309,Z4059,Z309,Z309⟩,(R u82 Z1121 82),Z2094,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z501,Z4142,Z501,Z501⟩,(R u91 Z1424 91),Z2267,Z3620⟩,⟨Z670,(R u98 Z1732 98),Z2538,Z3864⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1937 98),Z2801,Z3961⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3969,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 (R u65 Z866 65) 82),(R u98 Z1948 98),(R u63 (R u55 Z2814 55) 63)⟩,⟨⟨Z330,Z4064,Z330,Z330⟩,Z1156,Z2112,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z512,Z4148,Z512,Z512⟩,(R u91 Z1430 91),Z2272,Z3641⟩,⟨Z700,(R u98 Z1740 98),(R u34 (R u18 Z2561 18) 34),Z3875⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3991,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u91 Z963 91),(R (R Z2008 u111 111) u119 119),Z2904⟩,⟨⟨Z350,Z4095,Z350,Z350⟩,Z1224,(R u98 Z2157 98),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨(R u91 Z550 91),Z4165,(R u91 Z550 91),(R u91 Z550 91)⟩,(R u125 Z1482 125),Z2330,Z3719⟩,⟨(R (R Z748 u31 31) u47 47),Z1791,(R (R Z2646 u119 119) u123 123),Z3911⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4009,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1038,Z2041,Z2948⟩,⟨⟨Z403,Z4113,Z403,Z403⟩,(R u18 Z1297 18),(R (R Z2219 u111 111) u123 123),Z3339⟩,⟨Z615,(R u96 Z1541 96),Z2371,Z3769⟩,⟨Z786,(R u98 Z1838 98),Z2699,Z3929⟩⟩,⟨⟨⟨Z275,Z4029,Z275,Z275⟩,(R u18 Z1094 18),Z2062,Z3003⟩,⟨⟨(R u65 Z450 65),Z4129,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u91 Z1375 91),Z2253,Z3491⟩,⟨Z650,(R u34 (R u1 Z1666 1) 34),Z2476,Z3835⟩,⟨Z816,Z1901,Z2753,Z3949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3973,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z906 82),(R u55 Z1961 55),(R u63 (R u55 Z2821 55) 63)⟩,⟨⟨Z335,Z4082,Z335,Z335⟩,(R (R Z1179 u95 95) u119 119),Z2117,(R u127 (R u125 Z3152 125) 127)⟩,⟨⟨Z519,Z4153,Z519,Z519⟩,(R u96 Z1438 96),Z2276,Z3661⟩,⟨Z718,Z1751,(R u98 (R u82 Z2587 82) 98),Z3881⟩⟩,⟨⟨⟨Z141,Z3995,Z141,Z141⟩,(R u82 Z998 82),Z2013,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z377,Z4100,Z377,Z377⟩,(R u96 Z1228 96),(R u98 Z2163 98),(R u125 Z3212 125)⟩,⟨Z556,(R Z1494 u95 95),Z2337,Z3735⟩,⟨Z755,Z1796,Z2656,Z3915⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4014,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1053,Z2046,(R Z2962 u123 123)⟩,⟨⟨(R u1 Z417 1),Z4117,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u82 Z1316 82),Z2224,Z3417⟩,⟨Z621,Z1551,Z2379,Z3799⟩,⟨Z795,Z1852,(R u55 Z2704 55),Z3933⟩⟩,⟨⟨⟨Z287,Z4033,Z287,Z287⟩,(R u82 Z1108 82),Z2067,Z3015⟩,⟨⟨Z460,Z4134,Z460,Z460⟩,(R (R (R u91 Z1390 91) u95 95) u123 123),Z2257,Z3560⟩,⟨Z654,(R u98 (R u65 Z1692 65) 98),(R (R Z2485 u111 111) u128 128),Z3849⟩,⟨(R u96 Z820 96),(R u34 Z1911 34),Z2781,Z3954⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3977,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u82 Z912 82),(R u55 Z1974 55),(R u55 Z2829 55)⟩,⟨⟨Z342,Z4086,Z342,Z342⟩,(R u96 Z1210 96),(R u34 Z2126 34),(R u127 (R u125 Z3162 125) 127)⟩,⟨⟨(R u91 Z541 91),Z4157,(R u91 Z541 91),(R u91 Z541 91)⟩,Z1453,(R (R Z2300 u47 47) u61 61),Z3680⟩,⟨Z722,Z1769,Z2623,Z3899⟩⟩,⟨⟨⟨Z184,Z4000,Z184,Z184⟩,(R u82 Z1008 82),Z2025,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z387,Z4105,Z387,Z387⟩,(R Z1259 u27 27),(R Z2192 u47 47),Z3317⟩,⟨Z565,Z1510,Z2345,Z3756⟩,⟨(R (R Z775 u95 95) u111 111),(R u34 Z1810 34),Z2680,Z3919⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4021,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1064,Z2053,Z2971⟩,⟨⟨(R u65 Z434 65),Z4121,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u82 Z1325 82),Z2233,Z3456⟩,⟨Z630,(R u96 Z1649 96),Z2448,Z3814⟩,⟨Z807,Z1875,(R u55 Z2716 55),Z3937⟩⟩,⟨⟨⟨Z304,Z4055,Z304,Z304⟩,(R u82 Z1115 82),Z2088,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z492,Z4138,Z492,Z492⟩,Z1414,Z2262,Z3595⟩,⟨Z659,(R u34 (R Z1729 u2 2) 34),Z2511,Z3860⟩,⟨Z825,(R u34 Z1924 34),Z2793,Z3958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3981,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u91 Z951 91),Z1991,(R u55 Z2865 55)⟩,⟨⟨Z346,Z4091,Z346,Z346⟩,(R u96 Z1216 96),(R u98 Z2148 98),(R u127 (R u125 Z3166 125) 127)⟩,⟨⟨Z545,Z4161,Z545,Z545⟩,(R (R Z1473 u31 31) u61 61),(R u125 Z2319 125),Z3697⟩,⟨Z726,Z1780,(R (R Z2641 u119 119) u123 123),Z3906⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4005,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u82 Z1012 82),Z2031,(R u125 Z2943 125)⟩,⟨⟨Z399,Z4109,Z399,Z399⟩,(R u91 Z1273 91),Z2200,Z3327⟩,⟨Z590,(R u96 Z1530 96),Z2367,Z3762⟩,⟨Z779,(R u98 Z1828 98),Z2691,Z3924⟩⟩,⟨⟨⟨Z244,Z4025,Z244,Z244⟩,Z1072,Z2057,Z2989⟩,⟨⟨(R u65 Z443 65),Z4125,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u82 Z1334 82),Z2241,Z3463⟩,⟨Z645,(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R Z2459 u47 47) u64 64),Z3820⟩,⟨(R u96 Z811 96),Z1892,Z2736,Z3942⟩⟩,⟨⟨⟨Z310,Z4060,Z310,Z310⟩,Z1126,Z2100,Z3111⟩,⟨⟨Z504,Z4143,Z504,Z504⟩,(R u96 (R u91 Z1425 91) 96),Z2268,Z3632⟩,⟨Z671,(R u98 Z1735 98),Z2539,Z3866⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1938 98),Z2804,Z3962⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3970,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 (R Z900 u2 2) 18),(R u98 Z1949 98),(R u63 (R u55 Z2815 55) 63)⟩,⟨⟨Z331,Z4079,Z331,Z331⟩,Z1161,Z2114,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z513,Z4149,Z513,Z513⟩,(R u96 Z1432 96),Z2273,Z3642⟩,⟨Z703,(R u98 Z1742 98),(R u98 (R u82 Z2577 82) 98),Z3876⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3992,(R u65 Z128 65),(R u65 Z128 65)⟩,Z966,(R (R Z2009 u111 111) u119 119),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z351,Z4096,Z351,Z351⟩,(R u96 Z1225 96),(R u98 Z2158 98),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z551,Z4166,Z551,Z551⟩,(R u125 Z1483 125),Z2331,Z3722⟩,⟨(R (R Z749 u31 31) u47 47),Z1792,Z2647,Z3912⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4010,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1046,Z2042,(R u125 Z2955 125)⟩,⟨⟨Z405,Z4114,Z405,Z405⟩,(R u18 Z1299 18),(R (R Z2221 u111 111) u123 123),Z3341⟩,⟨Z616,(R u96 Z1542 96),Z2376,Z3773⟩,⟨Z788,(R u98 Z1839 98),Z2700,Z3930⟩⟩,⟨⟨⟨Z276,Z4030,Z276,Z276⟩,(R u18 Z1095 18),Z2063,Z3004⟩,⟨⟨(R u65 Z452 65),Z4130,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u91 Z1381 91),Z2254,Z3496⟩,⟨Z651,(R u34 (R u1 Z1668 1) 34),Z2479,Z3837⟩,⟨(R u96 Z817 96),Z1903,Z2755,Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3974,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u82 Z907 82),(R u55 Z1964 55),(R u63 (R u55 Z2823 55) 63)⟩,⟨⟨Z336,Z4083,Z336,Z336⟩,(R (R Z1180 u95 95) u119 119),(R u34 Z2119 34),(R u127 (R u125 Z3153 125) 127)⟩,⟨⟨Z521,Z4154,Z521,Z521⟩,(R u96 Z1439 96),Z2281,Z3663⟩,⟨Z719,Z1754,Z2594,Z3895⟩⟩,⟨⟨⟨Z146,Z3996,Z146,Z146⟩,(R u82 Z999 82),Z2016,(R Z2911 u128 128)⟩,⟨⟨Z378,Z4102,Z378,Z378⟩,Z1231,Z2166,(R u125 Z3213 125)⟩,⟨(R u91 Z557 91),Z1500,Z2339,Z3737⟩,⟨Z761,(R u34 Z1800 34),Z2670,Z3916⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4016,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1057,Z2047,Z2965⟩,⟨⟨(R u1 Z421 1),Z4118,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u82 Z1319 82),Z2228,Z3434⟩,⟨Z622,(R u96 Z1643 96),Z2380,Z3800⟩,⟨Z804,Z1854,Z2706,Z3934⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4052,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1109 82),Z2070,Z3016⟩,⟨⟨(R Z484 u2 2),Z4135,(R Z484 u2 2),(R Z484 u2 2)⟩,(R (R (R u91 Z1392 91) u95 95) u123 123),Z2258,Z3561⟩,⟨Z656,(R u98 (R u65 Z1694 65) 98),(R (R Z2486 u111 111) u128 128),Z3854⟩,⟨Z821,(R u34 Z1912 34),Z2782,Z3955⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3978,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z914 82),(R Z1980 u47 47),Z2859⟩,⟨⟨Z343,Z4088,Z343,Z343⟩,Z1211,(R u34 Z2131 34),(R u127 (R u125 Z3163 125) 127)⟩,⟨⟨Z542,Z4158,Z542,Z542⟩,(R (R Z1469 u31 31) u61 61),(R (R Z2302 u47 47) u61 61),Z3684⟩,⟨Z723,Z1777,Z2624,Z3900⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4002,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1009 82),Z2026,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z388,Z4106,Z388,Z388⟩,(R u91 Z1262 91),(R (R Z2193 u47 47) u59 59),Z3321⟩,⟨Z575,(R u96 Z1527 96),Z2356,Z3758⟩,⟨(R (R Z776 u95 95) u111 111),(R u34 Z1811 34),Z2681,Z3920⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4022,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1065,Z2054,Z2972⟩,⟨⟨(R u65 Z437 65),Z4122,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u82 Z1329 82),Z2235,Z3458⟩,⟨Z632,(R u96 (R Z1653 u95 95) 96),Z2453,Z3816⟩,⟨Z808,Z1880,(R u125 Z2731 125),Z3938⟩⟩,⟨⟨⟨Z307,Z4056,Z307,Z307⟩,(R u82 Z1119 82),Z2091,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z497,Z4139,Z497,Z497⟩,(R u96 (R u91 Z1421 91) 96),Z2265,Z3596⟩,⟨Z665,(R u98 Z1730 98),Z2525,Z3861⟩,⟨Z830,(R u98 Z1932 98),Z2794,Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3982,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u91 Z952 91),Z1997,Z2897⟩,⟨⟨Z347,Z4092,Z347,Z347⟩,(R u96 Z1217 96),(R u98 Z2151 98),(R u125 Z3175 125)⟩,⟨⟨(R u91 Z546 91),Z4162,(R u91 Z546 91),(R u91 Z546 91)⟩,Z1478,(R u125 Z2322 125),Z3704⟩,⟨Z735,Z1781,(R (R Z2642 u119 119) u123 123),Z3907⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4006,(R u1 Z199 1),(R u1 Z199 1)⟩,Z1021,Z2034,(R u125 Z2944 125)⟩,⟨⟨Z400,Z4110,Z400,Z400⟩,(R u91 Z1274 91),Z2205,Z3328⟩,⟨Z598,(R u96 Z1538 96),Z2368,Z3763⟩,⟨Z781,(R u98 Z1829 98),Z2692,Z3926⟩⟩,⟨⟨⟨Z249,Z4026,Z249,Z249⟩,Z1074,Z2059,Z2992⟩,⟨⟨(R u65 Z446 65),Z4126,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1337,Z2242,Z3464⟩,⟨Z646,(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R Z2460 u47 47) u64 64),Z3823⟩,⟨(R u96 Z813 96),Z1893,(R u125 Z2743 125),Z3943⟩⟩,⟨⟨⟨Z320,Z4061,Z320,Z320⟩,Z1129,Z2102,Z3117⟩,⟨⟨(R Z506 u66 66),Z4144,(R Z506 u66 66),(R Z506 u66 66)⟩,(R u96 (R u91 Z1426 91) 96),Z2269,Z3633⟩,⟨Z674,(R u98 Z1736 98),(R u34 (R u18 Z2551 18) 34),Z3868⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1942 98),Z2805,Z3963⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
