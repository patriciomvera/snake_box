import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s932943 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 13087752250) (lf 90119) (lf 90119)) (lf 7315365933) (lf 63228026183699) (lf 3547567)) (node (node (lf 927837190414786694) (lf 1015904) (lf 927837190414786694) (lf 927837190414786694)) (lf 16443187381) (lf 67626206978075) (lf 3359055)) (node (lf 119859250970779) (lf 1450145) (lf 1941733) (lf 3375485)) (node (lf 10773348927599370633250) (lf 58829979639883) (lf 2007157) (lf 15369207836))) (node (node (node (lf 10134610055) (lf 14630469699) (lf 10134610055) (lf 10134610055)) (lf 26941189316623) (lf 6241853525) (lf 3227941)) (node (node (lf 99516339658901) (lf 16241279088) (lf 99516339658901) (lf 99516339658901)) (lf 1515701) (lf 68725718605909) (lf 3473755)) (node (lf 18144022454287) (lf 1745091) (lf 7584161895) (lf 86871082516496)) (node (lf 11745435815) (lf 6241787981) (lf 7986913385) (lf 10604027934))) (node (node (node (lf 1812062219) (lf 119860592590926) (lf 1812062219) (lf 1812062219)) (lf 62125695688745) (lf 103367511432038939215151126) (lf 3506479)) (node (lf 14429659287) (lf 103916399648939) (lf 6510338127) (lf 3424615)) (node (lf 1318945) (lf 118211393167559) (lf 129758144512170) (lf 9664692240)) (node (lf 11879653543) (lf 12322848423588720590862) (lf 8255332443) (lf 14362001443))) (node (node (node (lf 43433863553039) (lf 133055269191766) (lf 43433863553039) (lf 43433863553039)) (lf 12550840499) (lf 5973401625) (lf 3326271)) (node (lf 32437673631771) (lf 12685107357) (lf 12986944727638820388896) (lf 3539313)) (node (lf 88521223381137) (lf 5973352521) (lf 1657386792527724592) (lf 128653061865496)) (node (lf 58827831861259) (lf 62127843385361) (lf 1007679) (lf 1335420)))) (node (node (node (node (lf 13020446854) (lf 12483035194) (lf 13020446854) (lf 13020446854)) (lf 15906218155) (lf 120410953392339) (lf 3326221)) (node (node (lf 97316510998665) (lf 917605) (lf 97316510998665) (lf 97316510998665)) (lf 12416606375) (lf 104576584825608357357961242) (lf 3490127)) (node (lf 51131384569869) (lf 614467) (lf 65427989127207) (lf 3473789)) (node (lf 1417385) (lf 99739700883462732043010058) (lf 8389566517) (lf 133051376877596))) (node (node (node (lf 13355901063) (lf 1597541) (lf 13355901063) (lf 13355901063)) (lf 11142112670088899674126) (lf 14832804051) (lf 3162407)) (node (lf 116560313417877) (lf 12416524441) (lf 68725987057693) (lf 3375457)) (node (lf 86441664369572614550798350) (lf 1026937276964864194) (lf 7584161833) (lf 102264245534736)) (node (lf 11745419399) (lf 15906480331) (lf 7852597337) (lf 10604118046))) (node (node (node (lf 5033385995) (lf 126457662455886) (lf 5033385995) (lf 5033385995)) (lf 11879702701) (lf 119311441748119) (lf 3162419)) (node (lf 14429642887) (lf 103366643826842) (lf 6376087583) (lf 3391851)) (node (lf 18144022437905) (lf 118210990497927) (lf 68727060930667) (lf 10939990040)) (node (lf 12416589993) (lf 114363102478478) (lf 8255135803) (lf 786467))) (node (node (node (lf 43433863667727) (lf 15369715802) (lf 43433863667727) (lf 43433863667727)) (lf 1089973376486105250) (lf 53332287234073) (lf 3195205)) (node (lf 50029859659795) (lf 851282596235411612) (lf 106994141352965631956762658) (lf 3473779)) (node (lf 725166411895472272) (lf 14564270279) (lf 64329148555347) (lf 86871887822876)) (node (lf 129204361732267) (lf 114912791199944) (lf 1720442135784439870) (lf 113261375242286)))) (node (node (node (node (lf 2617368583) (lf 128655343566906) (lf 2617368583) (lf 2617368583)) (lf 15906349229) (lf 981902380739748034) (lf 3359007)) (node (node (lf 7674638256168252850316) (lf 1876092) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12349489318) (lf 120410684874907) (lf 3359063)) (node (lf 6936696433977169445004) (lf 1663171) (lf 13208400238163494748198) (lf 3383707)) (node (lf 1876141) (lf 129207314784459) (lf 134706416615604) (lf 95668115193886))) (node (node (node (lf 84122371432583) (lf 15705071722) (lf 84122371432583) (lf 84122371432583)) (lf 97318524510351) (lf 16443449557) (lf 3424553)) (node (lf 47830836387863) (lf 34638710399027) (lf 121510733455517) (lf 3490145)) (node (lf 88521357615247) (lf 56630687899719) (lf 59930565173323) (lf 119856431841296)) (node (lf 8486285992611741450374) (lf 15906611405) (lf 1693418338862694456) (lf 11678277678))) (node (node (node (lf 95118293082253) (lf 13825441870) (lf 95118293082253) (lf 95118293082253)) (lf 11879686289) (lf 118761685827734) (lf 3309881)) (node (lf 6789122479188201341064) (lf 68723570860085) (lf 53332555800657) (lf 3539307)) (node (lf 53328528777241) (lf 127007486173319) (lf 130307833233612) (lf 13087473688)) (node (lf 15637749897) (lf 62127843434573) (lf 68727329366077) (lf 15435874339))) (node (node (node (lf 96217938927759) (lf 133055537627226) (lf 96217938927759) (lf 96217938927759)) (lf 7852171315) (lf 119311441666201) (lf 3342661)) (node (lf 85232590957988797898440714) (lf 1432179320012783646) (lf 8929260084949279064226) (lf 3375481)) (node (lf 417827) (lf 15638077641) (lf 111830139851395719213236274) (lf 102265050841116)) (node (lf 1053937981860438178) (lf 1728595) (lf 3227907) (lf 11677769774)))) (node (node (node (node (lf 9597689991) (lf 13825065027) (lf 9597689991) (lf 9597689991)) (lf 26941189349415) (lf 1744981) (lf 3490079)) (node (node (lf 5570224147) (lf 15436054630) (lf 5570224147) (lf 5570224147)) (lf 1515577) (lf 120410617757850) (lf 3490135)) (node (lf 8117414155484147122316) (lf 696397) (lf 1044962122311188646) (lf 3506559)) (node (lf 56628003282983) (lf 1053962173263995074) (lf 974935) (lf 113260301500446))) (node (node (node (lf 900803498022609030) (lf 16241942642) (lf 900803498022609030) (lf 900803498022609030)) (lf 96768768655502) (lf 16443416725) (lf 3359023)) (node (lf 10671562903) (lf 94905178124558541550665770) (lf 121510666272924) (lf 3309923)) (node (lf 87971601793174) (lf 56630687883271) (lf 13355992207350703931434) (lf 126453501706256)) (node (lf 3825606697) (lf 52232104534031) (lf 8389615723) (lf 1335363))) (node (node (node (lf 1171471) (lf 15369683030) (lf 1171471) (lf 1171471)) (lf 63225878454323) (lf 5973401685) (lf 3506491)) (node (lf 7969822190145161560200) (lf 68723570745373) (lf 12986944728738600517712) (lf 3441009)) (node (lf 10805829789) (lf 8486466154191170060422) (lf 62129722499121) (lf 10201333784)) (node (lf 58827026571307) (lf 62127843434513) (lf 14020088513050675216444) (lf 1335408))) (node (node (node (lf 113810124955783) (lf 15435874400) (lf 113810124955783) (lf 113810124955783)) (lf 12685058227) (lf 119311240331416) (lf 3424585)) (node (lf 120409073901723) (lf 1548449) (lf 893029) (lf 3473785)) (node (lf 1466531) (lf 15638012041) (lf 134156727894194) (lf 117658213859356)) (node (lf 3288703019) (lf 63227623530515) (lf 3416479) (lf 11677859886))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 113262180548666) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 11879686315) (lf 102157552558725185994768402) (lf 3383707)) (node (node (lf 927837191354310790) (lf 15435874405) (lf 927837191354310790) (lf 927837191354310790)) (lf 16443220149) (lf 67626072694811) (lf 3408207)) (node (lf 1286173) (lf 103366442483872) (lf 2007269) (lf 3391869)) (node (lf 1384611) (lf 50033081278475) (lf 8389566579) (lf 126454307012636))) (node (node (node (lf 11208351879) (lf 14631329882) (lf 11208351879) (lf 11208351879)) (lf 34637904994319) (lf 7852499029) (lf 3260709)) (node (node (lf 117108525703317) (lf 1015920) (lf 117108525703317) (lf 117108525703317)) (lf 12416622745) (lf 68725718605853) (lf 3490139)) (node (lf 34636831121435) (lf 1679561) (lf 62129454243913) (lf 9663963152)) (node (lf 127005338443943) (lf 5436448781) (lf 7986913337) (lf 15369224222))) (node (node (node (lf 2885804043) (lf 13825212494) (lf 2885804043) (lf 2885804043)) (lf 62125695688721) (lf 103367511432038939215052822) (lf 3522863)) (node (lf 10671546503) (lf 103916399648923) (lf 6510338079) (lf 3457383)) (node (lf 18144022470681) (lf 127007486189767) (lf 129758144315562) (lf 85772107743256)) (node (lf 12416524455) (lf 114912858300615) (lf 8255332411) (lf 14362632278))) (node (node (node (lf 25840603750411) (lf 14362312790) (lf 25840603750411) (lf 25840603750411)) (lf 16308936883) (lf 6510288981) (lf 3350935)) (node (lf 50029859676187) (lf 103916399599773) (lf 1859683) (lf 3359091)) (node (lf 10805813401) (lf 7047094345) (lf 1657386792259289136) (lf 10201464856)) (node (lf 90067113590792198824411146) (lf 62128917192721) (lf 974943) (lf 102266258800686)))) (node (node (node (node (lf 1105927) (lf 12483076154) (lf 1105927) (lf 1105927)) (lf 12685025453) (lf 133605092925651) (lf 3522833)) (node (node (lf 6493974569610265067656) (lf 1876080) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12416606359) (lf 104576584825608357357895706) (lf 3162451)) (node (lf 85837127663781805736280084) (lf 680003) (lf 13208400238713586335814) (lf 3506557)) (node (lf 1482921) (lf 99740291233316286277107722) (lf 112434676543674628493180980) (lf 10469998620))) (node (node (node (lf 13356032135) (lf 1876163) (lf 13356032135) (lf 13356032135)) (lf 11142112670088899641358) (lf 16443416787) (lf 3211559)) (node (lf 1237015) (lf 12416622745) (lf 68725718556701) (lf 3408225)) (node (lf 86441664369572614550765582) (lf 1630279) (lf 128108541542600) (lf 13087408144)) (node (lf 15503581351) (lf 13758980237) (lf 7852597305) (lf 133051511095326))) (node (node (node (lf 5033517067) (lf 128656685744206) (lf 5033517067) (lf 5033517067)) (lf 11879702697) (lf 118211661586583) (lf 3178809)) (node (lf 963857191877664902) (lf 103366643761306) (lf 6376054863) (lf 3441003)) (node (lf 53328528793625) (lf 127007083520135) (lf 68727060930637) (lf 95667712540696)) (node (lf 15637815465) (lf 114363102445710) (lf 68727732084845) (lf 1335392))) (node (node (node (lf 87420906365063) (lf 126458467762266) (lf 87420906365063) (lf 87420906365063)) (lf 1482805) (lf 6510288921) (lf 3227973)) (node (lf 32437673615371) (lf 4228341807) (lf 106994141370980030466244642) (lf 3506547)) (node (lf 1335331) (lf 15638012103) (lf 64329148424243) (lf 10469269532)) (node (lf 129205167038635) (lf 114912791199888) (lf 3162371) (lf 117659421818926)))) (node (node (node (node (lf 4764852231) (lf 12483166266) (lf 4764852231) (lf 4764852231)) (lf 15906218125) (lf 1089988771796639938) (lf 3408159)) (node (node (lf 7674638256168252850312) (lf 128658296356966) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12349489302) (lf 120960977617098) (lf 3408215)) (node (lf 8117288054694580748428) (lf 1728707) (lf 127008828350631) (lf 3408255)) (node (lf 1876149) (lf 129207314800843) (lf 134705476960436) (lf 102265185058846))) (node (node (node (lf 110510650499207) (lf 917571) (lf 110510650499207) (lf 110510650499207)) (lf 97318524477583) (lf 14564368533) (lf 3162411)) (node (lf 47830836371475) (lf 34638710399019) (lf 121510733389981) (lf 3514795)) (node (lf 88521357582479) (lf 56629748359175) (lf 13355992207901063921738) (lf 9664462864)) (node (lf 1384489) (lf 15906480269) (lf 1693418338057388088) (lf 12482723875))) (node (node (node (lf 112710479126669) (lf 119861129461846) (lf 112710479126669) (lf 112710479126669)) (lf 11879653521) (lf 118211594469526) (lf 3359035)) (node (lf 7969822190145161576596) (lf 68723570860077) (lf 53332555800609) (lf 3285391)) (node (lf 53328528777233) (lf 127008023044231) (lf 130307430383788) (lf 113259898847256)) (node (lf 8560118009301034123400) (lf 53331750412361) (lf 68727329235005) (lf 15436374118))) (node (node (node (lf 113810124972175) (lf 14630748250) (lf 113810124972175) (lf 113810124972175)) (lf 4094107701) (lf 119311374647496) (lf 3162439)) (node (lf 102815008792731) (lf 12685090977) (lf 8929278099347788546210) (lf 3408249)) (node (lf 811043) (lf 14027399305) (lf 111830139851395168316571698) (lf 10469531676)) (node (lf 1053944578930204834) (lf 50033618231379) (lf 3293443) (lf 15369355310)))) (node (node (node (node (lf 10134560903) (lf 13826023502) (lf 10134560903) (lf 10134560903)) (lf 34637904994347) (lf 5973385299) (lf 3522847)) (node (node (lf 3422773267) (lf 15704391786) (lf 3422773267) (lf 3422773267)) (lf 3825639449) (lf 1810525) (lf 3359067)) (node (lf 8117414157133615890572) (lf 11953940565911115726914) (lf 127558852591782) (lf 3539327)) (node (lf 56628003266567) (lf 1679437) (lf 7986896999) (lf 117658348077086))) (node (node (node (lf 900812294115631238) (lf 1015875) (lf 900812294115631238) (lf 900812294115631238)) (lf 96218677297294) (lf 9003002018649834406036) (lf 3408175)) (node (lf 118208171548823) (lf 94905178124558541550665754) (lf 121510263619740) (lf 3342691)) (node (lf 87971601793166) (lf 98530627489893313900199942) (lf 130307900334283) (lf 128652524994576)) (node (lf 7046832169) (lf 52232104501263) (lf 8389615707) (lf 1597603))) (node (node (node (lf 17043571204103) (lf 126458199326806) (lf 17043571204103) (lf 17043571204103)) (lf 63225878437907) (lf 6510288983) (lf 3522875)) (node (lf 1269787) (lf 11658617006051033448476) (lf 12986944728738600517664) (lf 3457393)) (node (lf 88521357598865) (lf 1646665) (lf 62129454063665) (lf 10201374744)) (node (lf 32438747488267) (lf 62128917192781) (lf 14020088513050138345532) (lf 16241279011))) (node (node (node (lf 113811198697607) (lf 15704342624) (lf 113811198697607) (lf 113811198697607)) (lf 12148170901) (lf 1794139) (lf 3162443)) (node (lf 102265185861787) (lf 12416589985) (lf 958565) (lf 3506553)) (node (lf 1859747) (lf 8560262142083443769480) (lf 134156727763122) (lf 119857237147676)) (node (lf 4094009387) (lf 63228026216531) (lf 3449251) (lf 133052584837166))))) (node (node (node (node (node (lf 1335431) (lf 117660227125306) (lf 1335431) (lf 1335431)) (lf 12684992683) (lf 102158438002440724053245970) (lf 3211529)) (node (node (lf 1187857) (lf 15436914790) (lf 1187857) (lf 1187857)) (lf 16443154581) (lf 104576584825608357357961290) (lf 3440975)) (node (lf 33537319477275) (lf 1597507) (lf 1892455) (lf 3416479)) (node (lf 1417379) (lf 58829174300683) (lf 7852679221) (lf 128653330300956))) (node (node (node (lf 13355835527) (lf 786499) (lf 13355835527) (lf 13355835527)) (lf 34637770743847) (lf 7852433429) (lf 3309861)) (node (node (lf 98966516727957) (lf 16241361010) (lf 98966516727957) (lf 98966516727957)) (lf 1515689) (lf 68725987057749) (lf 3244381)) (node (lf 17044242358287) (lf 1745097) (lf 62129454243881) (lf 10939924496)) (node (lf 11342766215) (lf 14027432139) (lf 7986815065) (lf 126454441230366))) (node (node (node (lf 5033287691) (lf 13825253454) (lf 5033287691) (lf 5033287691)) (lf 62125695672337) (lf 103367511432038389123694614) (lf 3211569)) (node (lf 118208171532423) (lf 102816351084699) (lf 6376087639) (lf 3506535)) (node (lf 18144022470673) (lf 113812943986823) (lf 129207784521898) (lf 86871619387416)) (node (lf 11342766217) (lf 114363102478534) (lf 8255266907) (lf 14630469667))) (node (node (node (lf 43432789794827) (lf 14630518874) (lf 43432789794827) (lf 43432789794827)) (lf 133603213615283) (lf 5973385241) (lf 3547567)) (node (lf 50031738724379) (lf 12685058205) (lf 63229100089443) (lf 3391859)) (node (lf 10805813393) (lf 99135754527527676485877768) (lf 13577312604388730732592) (lf 133051108442136)) (node (lf 90068884532266470469812234) (lf 114912858316945) (lf 974911) (lf 11677491246)))) (node (node (node (node (lf 1006706695) (lf 15369453626) (lf 1006706695) (lf 1006706695)) (lf 15906250925) (lf 133605361361107) (lf 3244315)) (node (node (lf 7674566190327676371080) (lf 16241279077) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12416508055) (lf 104576584825607806998102042) (lf 3277139)) (node (lf 85837127663781805736280076) (lf 811075) (lf 13208400238713586335782) (lf 3539325)) (node (lf 1876137) (lf 120410416455883) (lf 134706483601589) (lf 10603487262))) (node (node (node (lf 40133852274697) (lf 15435874371) (lf 40133852274697) (lf 40133852274697)) (lf 11142112669538808283150) (lf 14295916693) (lf 3309863)) (node (lf 17044108140563) (lf 12416524441) (lf 68725718491165) (lf 3440993)) (node (lf 86441664369572064459407374) (lf 47834058006599) (lf 128108407095464) (lf 113259361976336)) (node (lf 127005338427527) (lf 14832771277) (lf 1693418338862825560) (lf 10604216350))) (node (node (node (lf 80396297311661228071944203) (lf 13825343566) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 97318524493969) (lf 118761685926086) (lf 3211577)) (node (lf 1253401) (lf 102816283967642) (lf 6376054815) (lf 3457387)) (node (lf 53328528793617) (lf 127008023109831) (lf 68727060930605) (lf 102264782405656)) (node (lf 12416524425) (lf 113813011087502) (lf 68727732019293) (lf 1335397))) (node (node (node (lf 96216999387271) (lf 128657491050586) (lf 96216999387271) (lf 96216999387271)) (lf 3825639475) (lf 5973286937) (lf 3260741)) (node (lf 50029859659787) (lf 4228341791) (lf 133606435250403) (lf 3309941)) (node (lf 319523) (lf 13490512009) (lf 111830139851395719213367378) (lf 10940022812)) (node (lf 129205167055019) (lf 114912791167120) (lf 3187075) (lf 119858445107246)))) (node (node (node (node (lf 4764917767) (lf 133053390143546) (lf 4764917767) (lf 4764917767)) (lf 8707709976289488486540) (lf 1089990970819895490) (lf 3440927)) (node (node (lf 7674638256168252833928) (lf 15435956326) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12349390998) (lf 120960977617050) (lf 3424599)) (node (lf 8117414157133615939732) (lf 1859779) (lf 127558852821190) (lf 3441023)) (node (lf 1026919682631073954) (lf 981897982156300482) (lf 974963) (lf 10603749406))) (node (node (node (lf 92919001391241) (lf 1597552) (lf 92919001391241) (lf 92919001391241)) (lf 96768768688294) (lf 16443482325) (lf 3244331)) (node (lf 47830836371463) (lf 33539064422427) (lf 121510666338508) (lf 3539297)) (node (lf 87421577519247) (lf 56630687948871) (lf 13355992207901063921706) (lf 9664503824)) (node (lf 3288670247) (lf 1695823) (lf 1693417238545760312) (lf 12483584058))) (node (node (node (lf 112161729937549) (lf 14362083414) (lf 112161729937549) (lf 112161729937549)) (lf 797232803100295312) (lf 1777753) (lf 3391803)) (node (lf 7969822186296669536392) (lf 68723570860061) (lf 53332555735073) (lf 3375473)) (node (lf 53328528744465) (lf 7896134315035445444742) (lf 62129722695761) (lf 117657945423896)) (node (lf 1400875) (lf 62128917192783) (lf 14020088513050675347548) (lf 15704809578))) (node (node (node (lf 113811198713999) (lf 827488) (lf 113811198713999) (lf 113811198713999)) (lf 7852204085) (lf 119311374647448) (lf 3211591)) (node (lf 120407194837147) (lf 1548473) (lf 827491) (lf 3424633)) (node (lf 1368227) (lf 15638143177) (lf 133605898215603) (lf 13087506460)) (node (lf 1053944579064422562) (lf 63227757764691) (lf 3326211) (lf 126455514972206)))) (node (node (node (node (lf 11208302727) (lf 14362001475) (lf 11208302727) (lf 11208302727)) (lf 26941189349391) (lf 6241820755) (lf 3178789)) (node (node (lf 5570256915) (lf 133056611369066) (lf 5570256915) (lf 5570256915)) (lf 3825541145) (lf 68725987057755) (lf 3391835)) (node (lf 1302559) (lf 1646787) (lf 127008761233574) (lf 83572547584016)) (node (lf 10846892702916925472774) (lf 5436448843) (lf 7986896983) (lf 119857371365406))) (node (node (node (lf 900812294652502150) (lf 1597564) (lf 900812294652502150) (lf 900812294652502150)) (lf 1450033) (lf 1761367) (lf 3440943)) (node (lf 10268893319) (lf 94905178124558541550600218) (lf 6510338139) (lf 3359079)) (node (lf 87971601760398) (lf 98531217785703672605851654) (lf 129207851638955) (lf 9664593936)) (node (lf 7046897705) (lf 12322848423588720623686) (lf 8389615675) (lf 13825064995))) (node (node (node (lf 25840603766799) (lf 128657222615126) (lf 25840603766799) (lf 25840603766799)) (lf 11289668610479358230546) (lf 53332287348761) (lf 3244349)) (node (lf 17044376608787) (lf 12685107381) (lf 12986944728738600452128) (lf 3482023)) (node (lf 10805829785) (lf 5436416071) (lf 1657386792527921232) (lf 15369175064)) (node (lf 58827831894059) (lf 62128917192777) (lf 1007735) (lf 16241680498))) (node (node (node (lf 113811198828687) (lf 917600) (lf 113811198828687) (lf 113811198828687)) (lf 16443154611) (lf 67626206978131) (lf 3244363)) (node (lf 119857371906203) (lf 1515697) (lf 1876195) (lf 3187075)) (node (lf 434221) (lf 1663051) (lf 1099011914909499570) (lf 10469769244)) (node (lf 4094042157) (lf 50033618214931) (lf 3482023) (lf 11677958190))))) (node (node (node (node (node (lf 1597575) (lf 119859250413626) (lf 1597575) (lf 1597575)) (lf 11611234445) (lf 102158438020455122562727954) (lf 3490059)) (node (node (lf 82209907429036952849072140) (lf 15705350250) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 9002857885867424759956) (lf 104575551798932480008470554) (lf 3457359)) (node (lf 51131384569883) (lf 581699) (lf 57731273482311) (lf 3441021)) (node (lf 1482915) (lf 58829979607051) (lf 8389566549) (lf 10469900316))) (node (node (node (lf 11208417415) (lf 1597536) (lf 11208417415) (lf 11208417415)) (lf 11142112670088899674150) (lf 14564368595) (lf 3326245)) (node (lf 116560313385109) (lf 1515673) (lf 68725987057741) (lf 3318163)) (node (lf 86441664369572614550798358) (lf 1745101) (lf 7584161865) (lf 95667175669776)) (node (lf 15503532199) (lf 14832738507) (lf 7986815033) (lf 128653464518686))) (node (node (node (lf 2885902347) (lf 15369617486) (lf 2885902347) (lf 2885902347)) (lf 11215841098488869093392) (lf 119311441748167) (lf 3326257)) (node (lf 14429708439) (lf 103366643826858) (lf 6376087631) (lf 3359083)) (node (lf 53328528793629) (lf 127008023060679) (lf 1941613) (lf 10200834072)) (node (lf 15637749927) (lf 936862535504150670) (lf 8255266875) (lf 14631067738))) (node (node (node (lf 25840603750407) (lf 14630559834) (lf 25840603750407) (lf 25840603750407)) (lf 16308986035) (lf 6510288969) (lf 3178821)) (node (lf 32437673615379) (lf 12684992669) (lf 106993846205060452603936802) (lf 3424627)) (node (lf 10805780625) (lf 14027399367) (lf 1990771) (lf 10201563160)) (node (lf 102816082665643) (lf 114912858284177) (lf 778303) (lf 13087653934)))) (node (node (node (node (lf 1543626759) (lf 126456320278586) (lf 1543626759) (lf 1543626759)) (lf 12684992653) (lf 133605361377491) (lf 3490077)) (node (node (lf 7674638247921714299016) (lf 16242221170) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12013854871) (lf 121510733439179) (lf 3342675)) (node (lf 103914386186381) (lf 1630403) (lf 13208400238713586106406) (lf 3359103)) (node (lf 1482925) (lf 129206509478091) (lf 134706416615636) (lf 10940039198))) (node (node (node (lf 9740205143287027277830) (lf 15436636262) (lf 9740205143287027277830) (lf 9740205143287027277830)) (lf 97318524510375) (lf 14832836821) (lf 3326247)) (node (lf 17044108140551) (lf 1531963) (lf 105180088500219139439820828) (lf 3473761)) (node (lf 88521357615255) (lf 56630151028807) (lf 1925227) (lf 117657408552976)) (node (lf 15503515783) (lf 15906513101) (lf 1693418338862825528) (lf 11677319203))) (node (node (node (lf 9887797121271134814221) (lf 133054732320846) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 11879702673) (lf 118761685926038) (lf 3277113)) (node (lf 31338296188951) (lf 1548349) (lf 6375989279) (lf 3506539)) (node (lf 18143888220177) (lf 118211393151111) (lf 130307900154029) (lf 10201096216)) (node (lf 15637881001) (lf 1712209) (lf 68727329366109) (lf 1876131))) (node (node (node (lf 113809185431687) (lf 14630649946) (lf 113809185431687) (lf 113809185431687)) (lf 4094074931) (lf 119311441764505) (lf 3293509)) (node (lf 50031738740763) (lf 4228243487) (lf 8634112179769926238370) (lf 3252619)) (node (lf 352291) (lf 14564335817) (lf 111830139851395719213367346) (lf 95667980976156)) (node (lf 837765199746654370) (lf 114912656949392) (lf 3195139) (lf 11677728814)))) (node (node (node (node (lf 4765048839) (lf 12483264570) (lf 4765048839) (lf 4765048839)) (lf 1433647) (lf 1089990970954113218) (lf 3473695)) (node (node (lf 1543675923) (lf 133056342933606) (lf 1543675923) (lf 1543675923)) (lf 11946737814) (lf 120960977551514) (lf 3473751)) (node (lf 8117414157133615939724) (lf 696393) (lf 127558852821158) (lf 3473791)) (node (lf 1368103) (lf 1053955576194228418) (lf 974951) (lf 13087522846))) (node (node (node (lf 110511187435657) (lf 16241279043) (lf 110511187435657) (lf 110511187435657)) (lf 96768768688270) (lf 14832803989) (lf 3326251)) (node (lf 87421443301511) (lf 32439015923739) (lf 121510666338460) (lf 3162467)) (node (lf 720663361889681550) (lf 56630151012359) (lf 13355992207901063725098) (lf 15369109520)) (node (lf 3825541159) (lf 52232104534087) (lf 8389615731) (lf 1597475))) (node (node (node (lf 112161730035853) (lf 14362124374) (lf 112161730035853) (lf 112161730035853)) (lf 1466419) (lf 53332287348821) (lf 3473723)) (node (lf 7969822190145161576584) (lf 68723570810909) (lf 53332287299617) (lf 3408241)) (node (lf 88521357631633) (lf 8486430125394151096454) (lf 62129722695729) (lf 119856968712216)) (node (lf 32438747504683) (lf 53331750412305) (lf 14020088513050675347516) (lf 917539))) (node (node (node (lf 96217938911367) (lf 1876064) (lf 96217938911367) (lf 96217938911367)) (lf 12416622771) (lf 119311374549144) (lf 3342663)) (node (lf 120409073885339) (lf 1548465) (lf 860261) (lf 3449251)) (node (lf 1400995) (lf 14564270217) (lf 134156727894226) (lf 113260167282716)) (node (lf 1417261) (lf 47834460741651) (lf 3350935) (lf 128654538260526)))) (node (node (node (node (lf 13355786375) (lf 14362894422) (lf 13355786375) (lf 13355786375)) (lf 34637904994343) (lf 7852433491) (lf 3195173)) (node (node (lf 5570453523) (lf 15704490090) (lf 5570453523) (lf 5570453523)) (lf 1405154423310975000) (lf 53332555816989) (lf 3440987)) (node (lf 18144022454295) (lf 1679555) (lf 1908841) (lf 85771570872336)) (node (lf 10847144904496058220550) (lf 6241755211) (lf 7986798679) (lf 10603986974))) (node (node (node (lf 1006739467) (lf 117661569302606) (lf 1006739467) (lf 1006739467)) (lf 62125695688749) (lf 103367511432038939215151174) (lf 3457327)) (node (lf 118207768879239) (lf 94905178124557991190806554) (lf 6510338135) (lf 3408231)) (node (lf 87421510402190) (lf 98531217821732469624815622) (lf 129758144512202) (lf 133050571571216)) (node (lf 89464347826477860678582280) (lf 12322848423588720623630) (lf 8255332459) (lf 13825761358))) (node (node (node (lf 43432789811215) (lf 14362214486) (lf 43432789811215) (lf 43432789811215)) (lf 11289920812058490978322) (lf 5973401673) (lf 3211583)) (node (lf 17044376608779) (lf 12685107373) (lf 12986944728738332016672) (lf 3506545)) (node (lf 10805829777) (lf 7047028807) (lf 1657386792527921200) (lf 126454038577176)) (node (lf 58827026554891) (lf 53331750363153) (lf 1007711) (lf 1015843))) (node (node (node (lf 783713206245908614) (lf 16241279072) (lf 783713206245908614) (lf 783713206245908614)) (lf 12685090997) (lf 51133398278171) (lf 3342667)) (node (lf 119859250954395) (lf 1515681) (lf 1908965) (lf 3219847)) (node (lf 827437) (lf 50033081294923) (lf 133605831098546) (lf 10469810204)) (node (lf 7315267629) (lf 63227757748243) (lf 3514795) (lf 12482797626))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fba453c40f0899 0xef2454c7330486 0x142a455c3d50982 0x1432456c307061a) (w 0xca2457c16d02e6 0xd9c1e448b186de 0x165c28548b3879a 0x22de38886bc916b)) (q (w 0x21e2308c7110c21 0x11ac3af48b98a42 0x21f423587629177 0x22fe1f283c8917b) (w 0x1bd245dc8bb10f1 0x1bdc36c48c18dee 0xdbc23c48c38dea 0x231e2768514918b))) (q (q (w 0x18e2464c4710651 0x1bdc35646398e22 0x137c466c6f51197 0x16b2468c5b1119f) (w 0x1aa2469c5210b2e 0x235e09588d58c22 0x2366301870f0bd1 0x16c246dc7110de1)) (q (w 0x1aa246ec5fb0dea 0x1c4438748df8e22 0x238e2f486a911c3 0x22dc37848e589be) (w 0x1484469850b11cf 0x1c4432948e98b2e 0x1ce2475c6a90ca7 0x1c82476c89507c6)))) (q (q (q (w 0x17f436148ef87c6 0x1bc2479c51111e3 0x23d62f488e191c2 0x14b247bc3930925) (w 0x841e548f9838e 0x23f61d288b091f7 0x1c4436a48ff8796 0xca2481c70f1203)) (q (w 0x186a482c3e507ce 0x99c14949078c02 0x2f40d482949213 0x243631c86d49217) (w 0x17a2487c267058d 0x180438d47198e32 0x185a30dc61b0bd2 0xf3230bc63f0dba))) (q (q (w 0xcac1e549118656 0x245605582929227 0x245e1f1815509bd 0x216a48cc0bf08a1) (w 0x214a48dc5970b32 0x219248ec4bd097e 0x247648e8855098a 0x1faa48fc0ef0251)) (q (w 0x23fc1e649218b32 0x12f4261879c91ff 0x2194264879e9247 0x77411449239246) (w 0x249e3c88793124b 0x1922494c1790011 0x97c30e86498dfa 0x31c09f425f8302))))) (q (q (q (q (w 0x113c21885769257 0xa042c9492d8816 0x162416885d68503 0x904294855e925f) (w 0xd9c1b784509263 0x240648086bc9267 0xbfc09e49358aba 0x1ddc1c98784926f)) (q (w 0x1bbc33549398ef6 0x12be257831b0d4a 0x652352c1ab0a2d 0x1c1435542ab8556) (w 0x2ec09c493b8e06 0x4e249ec7910fd6 0x1f0c004493f8172 0x20f40044941903e))) (q (q (w 0x180c38049438fc2 0x251e35986b0928b 0x1a22343c6dd0d0d 0x235426e46898d66) (w 0x252e388869a9293 0x16ec40b494d8d52 0x17fc32c494f900e 0x254e382865492a3)) (q (w 0x254435149558c26 0x20043da800892a3 0x208c3e380088f6b 0x208e3da80f70f8f) (w 0x224abc94b0e01 0x19c24acc7cb104e 0x189c18d895b8bee 0x257e1a683c492bb)))) (q (q (q (w 0xaaa38ac7150bd1 0x11bc46442ab855a 0x11be0d58234855b 0x250231fc5fd0c7d) (w 0x2152464c959097e 0x1c024b0c4c10996 0x1f43f749638c72 0x12fc3f749659086)) (q (w 0x133441f49678fd6 0x132c3cd49698f32 0x224b4c969099e 0xc4c24947cf8f9e) (w 0x12f4434496b8622 0x95c15d496d90ee 0x25c637b869492df 0x25ce22186158c2a))) (q (q (w 0x1bc44bac7110d21 0x25e636e871692ef 0x25ee15380b901a1 0x1a12321c6010c85) (w 0x25f61e0844312e2 0x1c0a4bfc9750d51 0x17fc30c49818e0a 0x260e2cc88548c33)) (q (w 0x17fe2ff86b109b9 0x1f843fe82490329 0x16dc2ec49859122 0x261412587fc930f) (w 0x21643e18194930b 0x2626333831a8f87 0x1f8644887e10329 0x189a4c5c5990f35)))))) (q (q (q (q (q (w 0x1e7a2fbc1810bee 0x25ea313c4cd097e 0x12f43e3497b82ba 0x18e4354498d92b2) (w 0x12fc402498f8456 0x5e414b49919012 0x3e43e3499382ea 0xc3c1898452932b)) (q (w 0x26660f68542932f 0x15024cdc93b09c1 0x12fc26e499d89da 0x26863888680933f) (w 0x26961e089a38d52 0xf2a4d3c7050d39 0x25cc095407f80fe 0x1e4417687e29353))) (q (q (w 0xbbc17587929357 0x1bdc34249ab9356 0x26b60d5851a8d0b 0x21aa4d7c1ab0475) (w 0x1e4a4d8c89707f6 0x16dc2de87ab04ce 0xc5428e49b38f5a 0x148428749b5861e)) (q (w 0x26e63d287a9136f 0x14844dc89010ac5 0x224dcc7a50f52 0x26f63d889bb8fce) (w 0x264e4cb89930011 0x1efe40d87bf0011 0x189c42a84c30f35 0x21e426187a48c4f)))) (q (q (q (w 0x1eac27287a69037 0x21fc272887a937f 0x2a24e0c9bf0986 0x130c43b40a984f6) (w 0x130c3c749c38f46 0x165c4dc47cb8f96 0x1df407188649373 0x13f42818576938b)) (q (w 0x8ac30b812a938f 0x5d40d849c985de 0x186e30d812a8363 0x272e16e8261058d) (w 0xf341b783a507dd 0x17f436d49cd8796 0x273e22d87ea8bfb 0x1df444084a310c9))) (q (q (w 0x814108854293a3 0x14041d7855293a7 0xc9419383ee93ab 0x276638886c693af) (w 0x230c2d949db8de2 0x277e1a883ca93bb 0x278616a81dd0579 0x1b8a373c6f70dcd)) (q (w 0x279636a89e38e22 0x16ca4a2c9450dc5 0x17ec38349e78de2 0x1bca4f4c6f50bb2) (w 0x56409c49eb9302 0x210c263886493db 0x27c637e85ea93df 0x1bc2372c7050dc9))))) (q (q (q (q (w 0x27d62b789f393c6 0x1eb24fbc2cf0bad 0x17ac00149f98b06 0x237438345eb8bda) (w 0x237623584e08bdb 0x1b1e30186c70a69 0xf2a4fdc9810dad 0x80c0f949fd8052)) (q (w 0x1954382863a83e7 0x27fe21484ba8cab 0x280643f84c1109d 0x280e42884c11101) (w 0x27bc25e84c11081 0x281625485d893df 0x2322300c6010cb5 0x13f4278465b80f2))) (q (q (w 0x194c38044f182f6 0x282603c813c940f 0x1502505c4a90ba9 0xf32506c1d50a8e) (w 0x12fc41f4a0f8726 0x24741c98a119086 0x23342d94a1392c2 0x90c2b144e189c2)) (q (w 0x14842d94a1587c6 0x13042618798942f 0x210c267879e9433 0x248c1c98a199432) (w 0x28761f185629437 0x89a4eec9dd0ac5 0x25845084a1f8486 0x2564261879692c3)))) (q (q (q (w 0xdea3e5c7cb0012 0x1bf430e437b8a3e 0x1e42508c1810d16 0x1e9a510c7ef0986) (w 0x1b32511c87b0986 0x289632b86cd8dba 0x289e102820b046d 0x289629b8a250579)) (q (w 0x1efa514c7050d91 0xae2515c9590982 0x24341144a2d8c02 0x27bc03c898c945f) (w 0xc441898498931b 0x21e426088489463 0x1a2e37e868a9467 0x14842704a358cce))) (q (q (w 0x1bf433d44e187c6 0xc6c1c486670cf7 0x28e62c18850946f 0x28ee03c807d1379) (w 0x176a51ec23d0ac1 0x25d436a4a3f8a92 0x1e4013813e9483 0x14e41db85109487)) (q (w 0x17e42fd86c90d82 0x774116863b0c7a 0x179c2f185df09ca 0x17e62078498876f) (w 0x1b022fdc5490ac1 0xd341e646c98dee 0x9c0158452948b 0x29262178328948f))))))) (q (q (q (q (q (q (w 0x292e1d68933089e 0xf1e011802b078d 0x114a46dc8db0d01 0x95c14b4a4d869e) (w 0x16c44f98570949f 0x1b8c2b64a518b06 0x1c1434946038c06 0x294e23085b08dc7)) (q (w 0x152411489630bb5 0x258e2f385df03ba 0x6c252ac07d0799 0x295e14b82930386) (w 0x1d263a887490011 0xc6c00189f10ccd 0x2966141859293e3 0x4e20c1c1830011))) (q (q (w 0x99c14b4a5b818e 0x25764ae818094bb 0x297e3f484cb0fd5 0x29863f584c50fd9) (w 0x21ea277c4fd09dd 0x1fba531c84b0982 0x12e2532c7e90982 0x137a25bc4b7064e)) (q (w 0x1acc36f44b987c6 0x29a6156891894cf 0xf12535c4350aed 0x18542204a6d8726) (w 0x18562ef85dd024e 0x136a537c0c90011 0xe9c24a4a7191aa 0x2c409343a78932)))) (q (q (q (w 0x99c2bf4a73899a 0x29de28984f094eb 0x16c253cc7050c25 0x160c470c5e911c2) (w 0x238c26d4a7b8b2a 0x12144d3871294fb 0x12f424e8a7f8bd2 0xe5e1cb84929503)) (q (w 0x15dc28f85810b59 0x268c26c4a838a2a 0x14ca542c3d5077e 0xf2543c5b90a92) (w 0x734544c01f06da 0x110c4bf84de839b 0x3bc17681269517 0x2a3453c869c951b))) (q (q (w 0x27c253cc0ef0916 0xb1a547c3fd07e6 0x137a548c27d0506 0xf5c0948a9391aa) (w 0x3840934a9580be 0x16ca54cc2ed152f 0x148423588cf919e 0x2c422e89729537)) (q (w 0x6401e497394e6 0x114a54ec0950122 0x12742454a9f869a 0x8c03f4aa18b76) (w 0x253426d407f8796 0x56c09e4aa38912 0x299c3584aa580e6 0x2a9e1c688be94cf))))) (q (q (q (q (w 0x1572554c2670af1 0x4ea555c52307ba 0x103c3f64aad81ea 0x2abe2db85bb0ff6) (w 0x2ac626f89a30779 0x1a5634a88cb09b5 0x1572465ca93024d 0x11ac26d4ab387aa)) (q (w 0x1ae4275850a956b 0x2ae60a5874a956f 0x29f255dc7130bd1 0xaa414a4abd8952) (w 0x127453e42a9834a 0x17244d587fd157f 0x1c143894ac18fc6 0x2b162f48ac38e06))) (q (q (w 0x16ec24e8ac78baa 0xc6a564c5810ffa 0x34c3a546718ce2 0xa64565c0cf0282) (w 0x1a4c2d884db0886 0x1c0c38286f30d56 0x10e43fe849d0baa 0x110a349c5810862)) (q (w 0x175405587030dc6 0x1ff42f0849d0d26 0x145a349c5811592 0x62429685150056) (w 0x1b8e19384ed0aa6 0x1ff2564c46b0fdd 0x25e43614acd893a 0x1fe429088b50bd2)))) (q (q (q (w 0x2b3e060874a92f3 0x16ca55fc5bb157d 0x1fe429088b511ce 0x24d445a4ad18fea) (w 0x136449d85d4926b 0x16043fe85bb093a 0x1c3c46f84d895a7 0x1574480850a91bf)) (q (w 0x1a6256ac52107aa 0x2b0c2ed46998d66 0x2b543fc4ad78bd2 0x1a4c56cc57709c6) (w 0x151c263859f066a 0x2b76300871a95b7 0x1fba56fc5e9057e 0x230c2ae4ae1939e))) (q (q (w 0x1fd43fc852111a6 0x2b9609c879095c7 0x1fba573c0c9089d 0xcac21887e915b2) (w 0x324229844f149a 0x2b663fa85970a8e 0x1fa419583cf0789 0x151c56d869315a6)) (q (w 0x1a4e3fa87ef0b3e 0xc0c1e3816707dd 0x83410882a7052a 0xf1e05e82a9032a) (w 0x1e441458a3b126d 0x2b4e0a0814b0606 0x4f409f815901fd 0x2b4c56080c31476)))))) (q (q (q (q (q (w 0x1d2c2a9820d0422 0xc9c3f987b1078e 0x1fd43f5859f0fde 0x1fa21e3c7ed14c2) (w 0x1fd43f783c715b6 0x1a4c2bd826704c6 0x26f456c87eb14c2 0x941e243c78fda)) (q (w 0x2b644e746938792 0xf1e1e387ef137a 0x29341a780210799 0xf34195893494c3) (w 0x1a4c1e783ef00de 0x234c3fc49358a42 0x1c0c38286f31583 0x16ec2c0849d0baa))) (q (q (w 0x1fd43f78ad38ffa 0x17a456185d695b3 0x2b9c5708ad89587 0xf1c29d85770862) (w 0xf1e4de85470fda 0x1fa456cc33515a9 0x167c3f787f9126a 0xb5415d49358a8e)) (q (w 0x138c49a87f495b7 0x10d457385770fd6 0x26f41938493085e 0xf545714935878e) (w 0x151c2c089cf0ff2 0x1fa42188ae70fde 0x24d429d83930aee 0x13621e3c9bd078e)))) (q (q (q (w 0x2b8e2ae893594ce 0x145a574c2c503dd 0x1b8c4dd4aeb834e 0xf1e1e387b10fe6) (w 0x1b8e57383570899 0x15dc2bf827d0b25 0x1e424ddc7f304fb 0x11542264aed80e6)) (q (w 0x148456a8ae30656 0xf14349835895df 0x1ec4349800886b3 0xa414a4af18fce) (w 0x1fd42cb8aee95e7 0x2bbe3f483d5097a 0x2bbc3f5859f15b1 0x1fd43fc8af10fd2))) (q (q (w 0xa4a56cc4e3093a 0x2bbe3f387b114de 0x29be3f387b114dd 0xea42a38ad91375) (w 0xf1c19487fd075e 0x234a4ddc7f30fce 0x9c0d84ad991ea 0x62c57ac2910526)) (q (w 0x2be613389aa95ef 0x1fb24ddc9bb0fdd 0xec41d489bb0926 0x1fcc3f383c70652) (w 0x273c1ea8ae29377 0x13b413e4afb893a 0x1fcc1e389bb15fb 0xa540158356878f))))) (q (q (q (q (w 0x1d2c06082ab08a2 0x2bec571845508d6 0x127457887e907aa 0x1ec41d7854f0ffa) (w 0x12f42a387e70fe6 0x1fd43fc87ef0a42 0x1574520843e9377 0x2b2a520c3d5066a)) (q (w 0x110426f82990156 0x1be434b86af0b66 0x2b2e2ae86db0dba 0x29043f48359079e) (w 0x10b421387eb139e 0x14844dd83290816 0x1f9c3f987f90b2e 0x1fd41e383f10a8e))) (q (q (w 0x1dba4ddc7ef097a 0xb3c06d8105022a 0x57c04841058282 0x1c9c133806f1356) (w 0x83410983cf07c6 0x12742a98a8115c6 0x29043f487f30b76 0x12f43fc859f0a42)) (q (w 0x162a57dc5470fea 0x13ac4748ad104ea 0xf2c35c86ed0656 0x1c9c337806f0d4e) (w 0xf741f183db0636 0x1fc43d787e5079e 0x2bec56587f90fea 0x148452087e90012)))) (q (q (q (w 0x159c3d887f9139e 0x12f41f885470a5e 0x109c216841906fa 0x167c29d842b0af2) (w 0xea4194840b0fd6 0x1fd41e387f30fce 0x1c9c0a687908833 0x1fbc20c89ba8a77)) (q (w 0x29041ac87e88833 0xebc3fc89cf0a42 0xca42cf84bf0752 0x1fb4207840d0fd6) (w 0x1f9c3f987ef0832 0x1fd41e383f10a8e 0x240e48185e88833 0xc6c35b86fd0ccd))) (q (q (w 0x137409184888ccf 0x1c4c355869b0bd2 0x1c0c38087050e22 0x51c089876e8247) (w 0x148445a49bb8282 0x2b2e15282909483 0x153c2a28ae9092d 0x103419483a90762)) (q (w 0x19ac18d4ae989da 0x26ec57683c88cd7 0xf8c06d87e90e4e 0x136426d848907aa) (w 0x1c1438886ab0d36 0xa142ea87030e02 0x12f43f985810b26 0x1a6e3fe849d0b76)))))))) (q (q (q (q (q (q (q (w 0x147c28a83531251 0x257c3f483d515c6 0x1f9c34d85790822 0x13b425e847b07e2) (w 0x34a34dc7fd093a 0x1aac22584dd0282 0x1c0c29687050a2a 0x164c14285d50316)) (q (w 0x1752142c5810502 0x652381c55d13f6 0x13b457549bb84c6 0x1474225829495d7) (w 0x26ec1558aeb038e 0x1fa41ea82850af2 0x273c235895f0e96 0x16ec24e869b08aa))) (q (q (w 0xebc2a783b30ffa 0x1ec419483a90762 0xf1c2a387e70fe6 0x12f43fc841909da) (w 0x145c0158008850b 0xaae0c4852d0a2a 0xd5234dc6a909b1 0x2bb628a85170056)) (q (w 0xd440044afb8a3e 0x2bac0e3851d15ff 0x10fa4ddc9bb09da 0x1b6c19586dd0d2e) (w 0x14b40e3855d0a3a 0x1fa41ea8aed0a3e 0x273c2bc82ab1376 0x102c21587eb1242)))) (q (q (q (w 0x1f9c3f987b1050a 0x13b41e383f10a8e 0xa1625e87f90832 0xaae28a88f90a39) (w 0x242d6869315f5 0x103c57485790b02 0x103419483a9075e 0x1a4438886f109da)) (q (w 0x24844e784bf087e 0xa143f6840f0fd6 0xf1c1f887e70f62 0x106427682ab0656) (w 0x1e42142c7ef0fe6 0xdf42a143c79572 0xafa36dc1d50833 0x1a9c55b48f981de))) (q (q (w 0xc54785f30a46 0x110c1c183fd001e 0x1a4445583c1087e 0x1acc38886c50d02) (w 0x167c26c86b10d52 0xe0e1ea8335097e 0x1362291c0ef0915 0x11e2348c44312fe)) (q (w 0x25fe22684530182 0xe3c4ddca610011 0x1fcc3f383290f62 0x19be337831a956f) (w 0x189445a86a7065e 0x6e42bb818109c6 0x158c2c085870b12 0x1b1436f88d30b66))))) (q (q (q (q (w 0x153435886b30df6 0x14842cb8ae309b2 0xe442494ab987aa 0x2ae424d849d0fda) (w 0x1fa453286e308aa 0x1ebc3f287ef156e 0xca41cd87f50fe2 0x2ade3fc87f30fce)) (q (w 0x1604574c4e30aed 0xc6c4ad862e95d7 0xcc419c81b7033a 0x16cc45a850d0b0e) (w 0x1acc37d86c511a6 0xd641e784d90d62 0x127455c87e9071e 0x1fc43d787e5139e))) (q (q (w 0x14842cb839b0fce 0x1fbc3f584c50fea 0x138c3fc87e70652 0x1ac655b87f304fa) (w 0x1fa452f89cf1571 0x126c1d683590fde 0x1ac43f683910926 0x1fc43d787e5156e)) (q (w 0x1f9c194839b0fea 0x1ac63fe87f90fe6 0x136a4adc8cd0b59 0x173c26c4a5f828e) (w 0x237e46f85e8956f 0x2c061df89a309b9 0x137a51aca350635 0x1acc3514b03934a)))) (q (q (q (w 0x2b7656e85e88d47 0xb143f185bd15bd 0x150c24c81d501b6 0x2b9c0044b0584ae) (w 0x2b6656c87f8960f 0xe0e24e854b0705 0x25e63fa859712f1 0x2b663fa859715b1)) (q (w 0x236e45588db11a5 0x2a3a584c54b15c5 0x2a04550879101da 0xf2c393837d00e6) (w 0xf3c1f183db06b2 0x1c14354869d09b2 0xce438787130e22 0x25e42f4832b0662))) (q (q (w 0x1fc43d787e50ff2 0x1fac3fa85970fce 0x2b5234ec49d0b76 0x1ebc3f289cf0706) (w 0x1fac19a85970fe2 0x1fd42b387ef0ff2 0xf3403983ee8e0b 0x2a943a5470f86b2)) (q (w 0xf8c06780ab0e4e 0x1a5c26c84db0886 0x1b0c38886dd0d52 0x165c56888b50d7a) (w 0x33e3fa87f90a42 0x57c34bc0c30279 0x2451d83cb07de 0x1a7457c80cf0656)))))) (q (q (q (q (q (w 0x1ac419387e70f62 0x1fa43f789cf093a 0x15dc271852f0e0a 0xd6234ec7eb0af6) (w 0x1a743fe46bd879e 0x1b0e1ca853e8d3b 0x1f943f483830ff1 0xe0e29787f10f5e)) (q (w 0x136c55081050bb1 0x16ec356869f0e0e 0x1bd45604105893a 0xdf435e46dd8dee) (w 0x1f9c356810509b2 0x2b4c1c186dd093a 0x10d43fe87ef139e 0x159c34e85810872))) (q (q (w 0x4163f587f50d62 0x1fe21c1cadd0575 0x2c1a34ec7f51482 0x2c2235ec7e70f62) (w 0x1b762908ab907aa 0x1ec40638a4d0011 0x52c55f46f58fce 0x1fa437a879115f2)) (q (w 0x1ebc3f287f90dba 0x12743fa85970fe2 0x1154156874b0fde 0x1f9c3f9857b0d7a) (w 0x1bd608286b1064e 0x1ec437a8431160d 0x1ff408286b10fce 0x2b542e788e8820b)))) (q (q (q (w 0x1b762cb83350dba 0x2be4067832b0e1d 0x23dc1c9849b160a 0x1ebc3f286dd0fd2) (w 0xc9c14287e70fe2 0x138c2bd87f50b2e 0x1fac3f789cf0aee 0x1fe435881050fda)) (q (w 0x236c3fc40cf8ffa 0x1fa419a87ef139e 0x10d424988f706fa 0x1fd435880cf0b02) (w 0x33e3f581050fda 0x1a7445586850d81 0x23dc37146858ff2 0x2be40a588ca8d83))) (q (q (w 0x114c05580c50f22 0x36c34280090656 0x124c24a874b06fa 0xf5422a842f055a) (w 0x1fcc3d887e90dc6 0x1fb406787ef064e 0x15ec3f386b1020a 0x1a163fc857709c6)) (q (w 0x1a1436ec3931375 0x4143f687e70f62 0x10d43604685819e 0x1fb406786850862) (w 0x33e35887e7020a 0x1fbc25e86dd0fd9 0x29944b387e70f62 0xb8416440cf819e))))) (q (q (q (q (w 0x1a1629e83cc820b 0x1ac6160820503dd 0x2bb44e7851f0b59 0x2c1c360c7e71242) (w 0x22ac34087110de2 0xdf43f387b10fd2 0x1fcc155832b0ff2 0x1fcc3d882ab15fe)) (q (w 0xd3422646dd8fce 0x160421886dc8deb 0xa14276853f0aee 0x2236ec7ef019e) (w 0x1c4437886c106a6 0xaac19588ab0d02 0x1fe43f387f30f62 0xe3c2bb85810fd2))) (q (q (w 0x1fcc3f786dd0652 0x13b429f837d0fce 0xa5a067c285019e 0x65c28646818046) (w 0x1b764bb843e8d83 0x29da278c31509e1 0x5ec2774705861e 0x9a60bc826889df)) (q (w 0x10422c7c5030b1d 0x5ec27944118626 0xd56187835489e7 0x7ba20ac3130829) (w 0x5dc0f841ef82ee 0xe56188839483e3 0x105a209c3130825 0xc3c1ab44178626)))) (q (q (q (w 0x1646281859086af 0x164a140c5030501 0x5dc0fa45938a06 0xe66188839883eb) (w 0x14aa387c31111f9 0x13fc296452b89fe 0x154e28085528a5b 0x248a2a8c5010aa1)) (q (w 0x5dc0f94711931a 0x1c4e21a8a5883e7 0x162a0bcc1790d61 0x16f4497458b89f6) (w 0xcfe183833e8d63 0xe221c5c3090715 0x5bc0f243898612 0x9760b8825c83cb))) (q (q (w 0x101a0cec16d0339 0xc2c20144078616 0x101618584048807 0x67a0f1c16f03c5) (w 0xc1c19e419f82da 0xcee183833a867b 0x139a274c17309d1 0x5cc27544e782e6)) (q (w 0x13ae2648a8c82e7 0x2a82154c0bd0551 0x5c412f47b1897a 0x236e4cb8a4a84bf) (w 0x2a02474c5bd13c1 0x172453c48fd8b76 0x249e4d58926925f 0x2ac24bbc4bf1515))))))) (q (q (q (q (q (q (w 0x133c54a498d8982 0x278625e8abe9377 0x1a424b9c4c312e5 0x130c4654691897e) (w 0x292e25e8aa29197 0x13824dcc9b90f49 0x17cc00144e18b2e 0x17d62fa80028be7)) (q (w 0xa2f7c5ef0005 0x181c02640038be2 0x17c630e8180809b 0x602303c61f0301) (w 0x188c0c0461d8c42 0x60631281808c3f 0xbc20dfc631037d 0x197c17846218cc2))) (q (q (w 0x188e334831a85e3 0xd9218dc66d0635 0x1c6c2f443658cf2 0x17a638b85e88c4b) (w 0xd920dfc6f7037d 0x1acc30743658dee 0x136359804c8c1f 0x1ada305c6650c15)) (q (w 0x1bf433946318dfa 0x18a637e86288cbf 0x17ba319c6fd0c65 0x1bfc30345ef8dfe) (w 0x188e37f86228c0f 0x1872001c6ef0005 0x1bbc335461d8dde 0x187e369861e8cc3)))) (q (q (q (w 0x17ca18dc6d30635 0x1a9c33745f38d4e 0x182633186088ccb 0x18da317c6630c5d) (w 0x198c32346378cc6 0x17d633185f48c8f 0x22310c6630c41 0x61c004417582ea)) (q (w 0x5ee0bd8008830f 0x220b5c16b0011 0x614004417782ee 0x198e3dc8008830b) (w 0x22334c7cd0011 0x1f4c004466b8f1e 0x19be3ee80088cdb 0x22339c7d90011))) (q (q (w 0x1f5400446798eda 0x2639280088d4f 0x652002c0050329 0xc3427441958f76) (w 0x139e18684e689d3 0x13a20b9c30d02e5 0x13d4273430d89ea 0x5ce27a817289cf)) (q (w 0x13ba274c82b0f9d 0x13f427946b3862a 0x140e281871289e7 0x5aa0bdc31502f5) (w 0xc14331416b8f6e 0x19a641486688cc7 0x19aa0cac82b0329 0x20bc336466b8f2e))))) (q (q (q (q (w 0x19be41c866e8cdb 0x19e2339c8350ce5 0x20c435346798eea 0x2639580088d4f) (w 0x2a1235bc2eb11d1 0x132449746d38982 0x1bde0a689ba8ddf 0x2a6a37ec14b12e5)) (q (w 0xcac1e246ff8b2e 0x167c36e88d28e27 0x1c5e0d7851c8dbb 0x1c6e49483530821) (w 0x24a2392c0e515b5 0xd844ae472b800a 0xb1c0c781f08edb 0x1e3e48185608eeb))) (q (q (w 0xd6215ac2b50a6d 0x10a45354359871a 0x15e4215857e8f73 0x1f3609487908f77) (w 0x17a23e7c3990789 0x1fdc3fc8a870d9a 0x2d405985f48fa7 0x1f561a889bc8167)) (q (w 0x2a1a3ecc3f115d1 0x6bc14a47dd89c6 0x1f7636687dc9057 0x20be2b089fb0bad) (w 0xdf41c0895f0fd1 0x23a62c08aa8906b 0x15ea497c0051379 0x2ac09b497387e2)))) (q (q (q (w 0x1fe42a48ad6826f 0x15243c749bb8fee 0x14d402583888f1f 0x29661f8849493f7) (w 0x114a535c44101b6 0x18640934a7786a6 0x260435f4a798e32 0x2a162a385d49503)) (q (w 0x26aa4abc9570911 0x14c42ea4a8b818e 0x2a364c084850ada 0x1222547c94b0911) (w 0x15ae2ec87250ad6 0x154a54ac0c31379 0x2a862a28a9b8412 0x7f44ae4aa38a7e))) (q (q (w 0x175c35885270a52 0x1b54380855d0ac2 0x2ac60118174954b 0x16c248ac2571229) (w 0xe4c24b49e993d2 0x2afe035813c9573 0x139446989db150d 0x16448949db8b06)) (q (w 0x13943fa4ac18886 0x1fdc27987d30556 0x124c47b837d0786 0x16dc2ca87f30fce) (w 0x12445784ad18ff6 0x2b562a48ac295a7 0x2b5e2a6854b12b9 0x157256dc9030ab9)))))) (q (q (q (q (q (w 0x19dc19e4add8a92 0xe4c5514ae98bea 0x128c072856a9547 0x38c25184888ad7) (w 0x2be601284528947 0x1a3c19f83170809 0x10404e85f50cee 0x22ac242848b0026)) (q (w 0xc5e3f9892e8083 0x29fa202ca350809 0x4c19f492f8702 0xf541df88ab067f) (w 0x147c0cb8516946b 0x2bfe1ea88de94ff 0x1e42582c0bb089d 0xefc26e8b050242))) (q (q (w 0x1a244a383f10916 0x2aec38c892f134e 0xdf4242492f8702 0x33c27683f10a7e) (w 0x16542e08718960f 0x19dc04e85f49613 0x122c585c0470026 0x1b4c51a88ab090a)) (q (w 0x1fdc29383810a6e 0x1f942a3828515c6 0x2b1a51ac3d50f5e 0xa143fd85950b06) (w 0x6e42d74b0d8a8e 0x139a587c5290ac6 0x9cc2b785af0a42 0x1ae4587818104de)))) (q (q (q (w 0x261c2a6854b0cca 0x17f423384630baa 0x2bfc37388c11302 0x160c38a8abb0bd2) (w 0x672588c3d50b2a 0x143419b8b13836a 0x14840b9856312f2 0x19943fa862b0d72)) (q (w 0x118c1bf8b070c46 0x1b244d385fd08ce 0x2aec2f48aff11fa 0xfc458683d50e2a) (w 0x1fe458887fb019e 0x1f943d7849d0b76 0x17521bfc7f70fe2 0x160c5888b0d8a92))) (q (q (w 0x165455d8981093a 0x1dbc0b1874a962b 0x2c543fe4b1788d6 0x2c563d787e50fe2) (w 0x122258cc4e30add 0x24f458280db07e2 0x58c3b7493d8f22 0x2c6e273856e960b)) (q (w 0x145258acb150ff1 0x14843fa84ed068e 0x17f43fb855d0a3e 0x2c761ea85e9125e) (w 0xcdc2868b130ac5 0x1b243fa89790a42 0x1fe42f485fd0e2a 0x25e619186c2866f))))) (q (q (q (q (w 0x138c276862b066d 0x151c2a586c30c46 0x1fdc1bf8323163a 0x1f943f887e7125e) (w 0x1fe41ea847b076a 0xa4c205871a866f 0x3041538451089e 0x1ff419b85970fea)) (q (w 0x119c22a847b0fce 0x2c543fd89cf08c6 0xef219bc46b0e96 0x246219fc3bf067e) (w 0x2c2c19f437f86a6 0x1b4c242848b1156 0x231c3fb83810a6e 0x2b8c1ad83470a3e))) (q (q (w 0x1ebc3f28547146a 0x2c1a19fc7f507aa 0x11ec3f384ed12f2 0xe0402086d28d87) (w 0x276419f86c30fee 0x1aa43fa89a11296 0x13642cb89210b32 0x1ebc3f283d515fe)) (q (w 0xcdc58a87fb076a 0xcde2c385d48083 0x14fa020c0410ff1 0x9d42c5433f89da) (w 0x11422c5c5ad0b66 0x2b3402046c38182 0x11400785f48083 0x101a369c3c1077a)))) (q (q (q (w 0x246621f84430132 0x26420386d30d1d 0xc6a04cc43f0886 0xfc434680cf06b6) (w 0x1f943f8843f1232 0x103406744078ff6 0x1a363f987e70652 0x1a3e09d806b1379)) (q (w 0x15342b081fd0bad 0x139c2b7826d0302 0x16b429386650d72 0x1b9c2c18a7b161e) (w 0x2aec4c087151182 0x16b2369c5e90bfa 0x231a497c55d0b9e 0x1b4c3fd84070656))) (q (q (w 0x1ebc3f287f10a5e 0x25e63fa871512e2 0x2a9413981fd05b5 0xb6e2c18a7b0bae) (w 0x7e40c086b103c5 0xc343e98535070a 0x1fdc2a4856105b6 0x1ebc3f287f112f2)) (q (w 0x2aec4c08a2911b2 0x1ae43fc85e90bfa 0x199431a865d0a42 0x147c29485270cc2) (w 0x12a425384a5125e 0x1c5446087e50fe2 0x1fe41ea85e90bfa 0x1fac49089cf0ffa))))))))) (q (q (q (q (q (q (q (q (w 0x27c20143858082 0x1af231ac56f0ada 0x1f9c2498391055a 0x2fc229492f8fe6) (w 0xef4022838a92f3 0xeac0464a358782 0x7c3a58161055a 0x2ac2fa8453015a)) (q (w 0x4a4093805900ca 0xf3c1e984d50ce2 0x1f943f887f30fce 0x1dbc25284a70f5e) (w 0x1d2a032c00b0952 0xef40a5832b12f2 0x1bdc393806509be 0x3d43c889bd0d7a))) (q (q (w 0x124c24a837d01b6 0x12a43b7849b081e 0x5861ea87f880cb 0x152432e82db0ac1) (w 0x234c29386d30cc2 0x160c2d681610ff2 0x129c25280650ff6 0x1ebc3f287f10952)) (q (w 0x23641c280410fda 0x1c544608625120e 0x251c3448abb1302 0x1962f485fd0e32) (w 0x26f406280bf078d 0x19603287fc817f 0x26f416dc0c914ed 0x16543fa87fb081e)))) (q (q (q (w 0x1fb41c280650b2e 0xdfc4de40658082 0x1154235874b0fea 0x15c41f8892e86ff) (w 0x1fdc2a6818104da 0x1484272855d0b5e 0x18d43fc8b0f06fe 0x17a437388c10bfa)) (q (w 0x19944c4868b0e2a 0x1f943f884a70b06 0x10f424d87ed0f5e 0x1d2c268846308ce) (w 0x1041c287fd08d6 0x103c35e437f80ca 0x1fec2ca837e877b 0xe140328455077a))) (q (q (w 0x1fe2032c0410fda 0x194490837f95fe 0xdfe032837e870b 0x17641e3c93b09b5) (w 0x2bf419280ce8c6b 0x16842ea465d8fe6 0x19743fb85490aba 0x1abc35585fd1302)) (q (w 0x1943fc83d509b2 0x1fec20785970fea 0x1fb41c2837f0b2a 0x1ff21bfc7fd0082) (w 0x1f943f8852f1622 0x1fec3fc80650f5e 0x1af62c18b0c870b 0xe143fb86d38ffa))))) (q (q (q (q (w 0x19455d89810ff6 0x2fc22743858ff2 0x251c26e8385081e 0x1943fc83d50e32) (w 0x1043f689cf08aa 0x103c227406586fe 0x16543fd80c1070b 0x273c235874b00ca)) (q (w 0x1043f6837f08aa 0x19605480d48083 0x1ff21bfc0211379 0x1bde02087fb0b6e) (w 0xa1410483230aa5 0xa16276833f0a8a 0x1a344de834b0e2d 0x1bdc27682850722))) (q (q (w 0x24be2c085788e2f 0x25e628e836b0a2d 0x1c5c3fb85b90ff9 0x16f43fe47178082) (w 0x164a552c7e314ef 0x14f454880cf064a 0x99c53a857b09de 0x1c5c55284930fce)) (q (w 0x234a548c0410dee 0x230404c843f083e 0x1aa435689a112ea 0x107e19a83d509b2) (w 0x12ec28180f70591 0x99c19183250af6 0x16f43fb87e3019e 0x1fe2552c7fd0b72)))) (q (q (q (w 0x2a4420fc49b083e 0x1042ee87af0fca 0x1bdc2b3847b139e 0x2a463f587170fea) (w 0x14f42bc82830b25 0x99c24b82c9059a 0x1e442548a5e8507 0x297e07b80f90ede)) (q (w 0x1fdc37b840d0505 0x16f43f18a5f0b72 0x10fc4b886ad0ffa 0x1042ee8a9107e2) (w 0x1fac38b87f5066a 0x1c5c3fa841f139e 0x1f9423d86f70ace 0x1fac02085dd0f5e))) (q (q (w 0x16ec3fe4283939e 0x104141841f8fda 0xcac05584528507 0x1e440a3898d1196) (w 0x3dc07c837d0ede 0x1c5e24a849301b6 0x1c5a4c6c35308a1 0x103c1de845502c2)) (q (w 0x10437b8a770fc6 0x252409341618506 0x1bdc2078aa4877b 0x107c141804102c2) (w 0xcac28a40418082 0x25ba141c51f02c3 0x107e24a857b01b6 0x238215ac2b50915)))))) (q (q (q (q (q (w 0xcd421f46f78532 0x252627187d28e2f 0x151429f81eb0aa5 0xb7c0f582ca94ef) (w 0x2a962a5855c9523 0xfc42b843d187a2 0x139c2b64acd84ae 0x2c2e1338290960f)) (q (w 0x1fba497c4e3125d 0x12a426e40418082 0x2c462538670961b 0x12ce25984b10651) (w 0x14fc2a283b11535 0x1e4405f81388763 0x1c6254dc1410fd6 0x3d44f645ff8bfe))) (q (q (w 0x3d40ab868e93db 0x24ee49d85da8d1f 0x2c4e25482d509ba 0x3d44f6837f0275) (w 0xa5413b826893db 0x30c0d78b15852e 0x1c3e213870e963b 0x7ba58fc3f10925)) (q (w 0x2c8629f85450a9e 0x1362591c0c91319 0x22c222bc4a508ae 0x124a458c42f075a) (w 0x2c44bb44138826 0x17d433f4b258296 0x17c431981e2964f 0x1c54373856c83c7)))) (q (q (q (w 0x166c1fd87168c67 0xf542a48ae28e2f 0x2cae333830c9653 0xca2415c0bd1055) (w 0x6bc1484b2d875a 0x2b761ea8adc965f 0xe2a598c66702e5 0x3c18c83f7164e)) (q (w 0xf0404c843f008a 0x1aa44d089751156 0xc661ea84d90d22 0x12221fbc26715e9) (w 0x18c42f84691824a 0x1c4a599c173164f 0xb542b5471386fa 0x1cc0ab813a8ad7))) (q (q (w 0x10fc3898484966b 0x104a389c9751296 0x2cde55183b1064e 0x2ac08f80db15c9) (w 0x1a6435184410912 0xd3428a411f8282 0x1cc05f813c95cb 0x52c0aa87910e4e)) (q (w 0x1cc09d4b398282 0x1e443b7872701ea 0x5040a5815102aa 0x28de0258a369677) (w 0x29f259ec42711ed 0x1f3208fc719023e 0x47a3e6c0591476 0x7ba59fc5c107f6))))) (q (q (q (q (w 0x23ec2284b418412 0xd3436148fb869e 0x2d0e03789bc8d87 0x54c26e4b458792) (w 0x95c1484b4787c6 0x2d2e47d89bc9693 0x2d161f18b450e4d 0x1f3259bc393166d)) (q (w 0x299c2b04b4d81b6 0xfc41bf8452969f 0x136c354894b090a 0xe3c156874b1672) (w 0xd344af83cb06fa 0x1043f487f30fce 0x138c30142ad88aa 0x136415583f10d52))) (q (q (w 0xf3c1b788b115a2 0x115456c834d12be 0x1043f487f30fce 0x1fec2c185b70b2a) (w 0x180e2178b3c86ff 0x1043f482ad1695 0x22c62ca88de855b 0x237e2358acf08a1)) (q (w 0xf3c4588acf88aa 0x1043f4834d055a 0x1fec3f685c10fde 0x2b5c0db850e95a3) (w 0x118c56782730656 0x261c2d785d508ce 0x1f943f8858315b2 0x1fe43fa85210f5e)))) (q (q (q (w 0x1b2446c87010de2 0x17043fe85950e2a 0x1fbc56887fb0fda 0xdfc46f88b0959f) (w 0xf3c1a687fb0fde 0x1fa4567839312be 0x2d3424b437f8082 0x16dc1bf48df8726)) (q (w 0x2bc21bfc7fb0ffa 0x151410489d50726 0xe4c1bf84f10a7e 0xdfe02087e9159e) (w 0x22c2567c595167d 0x1fa43fd85b7168a 0x2b4c24b4ad18082 0x1fe2569c39311ee))) (q (q (w 0x1fb41c987fd15a2 0x1043f487fb159e 0x16dc4584acf8fd6 0x10fc3e689109163) (w 0x23dc24b83f101b6 0x22c43fe47cd8726 0x273c3fd8acf079e 0x26f21bfc7ef06fe)) (q (w 0x22c61a683cb0046 0x124a488c583130d 0xdc41554acf8786 0x236438086d295a3) (w 0x1fdc2df85950ff2 0x233646684da8da7 0xdfe3fd837f0da5 0x121405f83f108a5))))))) (q (q (q (q (q (q (w 0x19d205fc3c506fa 0xfec38946d38c46 0x97e136825e8e27 0x23f45a1837d0791) (w 0x2fc1a080cf07e2 0x33e1a080ce967b 0x121259fc3451379 0x1f662dc8a870fb2)) (q (w 0x120e2208483024d 0x47a5a6c0130679 0xf3c41a4b518b8a 0x168415a8b5395c6) (w 0x23644c085d50bb6 0x1aa4355894b13b2 0x1f7415542b58a92 0x20d405f84710d42))) (q (q (w 0x2ce41e7874b1696 0xd3415a84db09b2 0x1fe402087e90fe6 0x231c56882ac856b) (w 0x1fa41a687f309da 0x2d4c3ec42ad8082 0x26042ea85810b42 0x1aa4355894b13b2)) (q (w 0x2bba238c5490b76 0x136c59c874b054e 0x2fa238c26708e2 0x1aa435184d9079e) (w 0x11c44f088d90e32 0xab43fb82b50fc6 0xdfc3fe87f90b76 0x1043f4834d0fde)))) (q (q (q (w 0xad61e784d8817f 0x1fb42078a6f153d 0x1043f4837f017e 0x19741f8811e817f) (w 0x1ff42dd89210fd6 0x110c05a879088e3 0xf242fa832b00e6 0x1f641be8387078a)) (q (w 0xf742c087270ce2 0x17541e783e307b6 0x1a643518a2909b2 0xfcc1fe86a90e02) (w 0x2d4446c87191576 0x16ec23887f70a92 0x1fe43d787e50fe2 0x1fac02087e90ffa))) (q (q (w 0xe4c14240b59242 0xc344fd87d2850b 0x161c4c486310cf6 0x13642ea83db07ba) (w 0x2aec35487011452 0x1fdc2dc854911b2 0x248405a87ed050a 0x1f943f88505017e)) (q (w 0x1fe42b380410fd2 0x2d63f7837f0ffa 0x157c0fe81b9048d 0x191c3fb89bb0a92) (w 0xf743938671167a 0x16cc1e783e307b6 0x1b5437886a309b2 0x236438c85870d52))))) (q (q (q (q (w 0x1fc42dd89e115b2 0x165c02087e90fca 0x2fe3fc87f50a42 0x103c1c98a611379) (w 0x15dc2c08ad8870f 0xe1c3fb84ef0b72 0x1f9c05f87ed081e 0xdfc3fe80410fd2)) (q (w 0x157a05fc0b50fde 0x2b5c0c085db03fa 0xf742868665036e 0x13642d984e307b6) (w 0x1bc438086c90aee 0x16042c486a90daa 0x236438a83f107e6 0x1fc42dd811f15b2))) (q (q (w 0x14842cb87af0fca 0x101a08fc7f90fea 0xf3c1ed83c50656 0x1aa434c84d907e7) (w 0x2b6446c87190b0e 0xe4c3fa85970ff2 0xff602087e90fda 0x172c2c383f315c5)) (q (w 0x1ab44ba88c111a6 0xe4c29085970d52 0xf3c5a243f38fda 0xe4c1fe83f309b2) (w 0x1fe42b380410fd2 0x17da1f9c7ed0fea 0x157c2d981fd0372 0x1bc41ed83dd0ce2)))) (q (q (q (w 0x2b8c2c485870daa 0x152456c88d91376 0x47c1f987f70b72 0x165c29080bf0fd6) (w 0x1fc43fe80b50fea 0xdfc3f787af0fca 0xa143f640b58ff2 0x1ff42dc85bb0fee)) (q (w 0x47e1e78b4a817f 0x2cf2067c0cf0899 0x16ec3f987e7120a 0x1c9c0a68a9a87e7) (w 0x36c08f84dd07e6 0x33c1f8840b0912 0x1fb42dd87190d46 0x1043f487eb070e))) (q (q (w 0x2d422a837f0fde 0x2cfc1e5411f8ffa 0xfce5a1838787ce 0xfcc1e483e50d19) (w 0x1fd21fec3931686 0x1572203c5970d86 0x23642ea86d50b52 0xab43fb85490246)) (q (w 0xfc420387f9155e 0x1fb45a583cf0dea 0x114405d8791114e 0x115402087e9069a) (w 0x1ff44e7846b0e96 0x47c55788e28177 0x1d2c203845b019e 0x1fa422a89cf08d6)))))) (q (q (q (q (q (w 0x1fbc1bf80b50082 0x4ac49e40cf8ffa 0x229c00a80130fda 0x59c287832b0676) (w 0x188c0c08675036a 0x7f42c487270cca 0x175426b83e307b6 0x1a8c364855d0abe)) (q (w 0x26ec36a87010c32 0x152446c87190e2a 0x1ff406787f70b72 0x119c3d787e50fe2) (w 0x1d2c203846308b6 0x1fa422a89cf08d6 0x2ec3fa85210082 0x1fe43f7837f016a))) (q (q (w 0x2d61c788be802b 0x1f9c1f98b430652 0xd043e740bb8fe6 0x47e0558294819f) (w 0x1bb2091c1590edd 0x299c26f42ad8cca 0x22c41e7837f8aba 0xd34572851d0a3e)) (q (w 0x14d45558a3687e7 0x17a43e98a290bfa 0x1fc42cd84e51576 0x15242db80410fca) (w 0x186a203c7f70ff2 0x1c544b88443169a 0x14dc0228128889b 0x1132022c1e101d6)))) (q (q (q (w 0x19c44c4865f0166 0x129c25284d107ba 0x78622d84de8167 0x1ad41e6890711bd) (w 0xf3c4de84df069e 0x1fb424d8ad30726 0x1fa43f78015093a 0xfcc3fa444d8082)) (q (w 0x1fdc27984070a92 0x1043f487e7089a 0x5424e84a7094a 0xfce3fc87fb0fde) (w 0x13c4226cb211545 0xd3c1e68021131a 0xe4c24b89bd01ee 0x147401389bc88e3))) (q (q (w 0x101c3fa834d08a2 0xfcc22a847109e6 0x129c252849b0fce 0x12743f684a90ede) (w 0x1fa43f780150ffa 0xf321f9c7fb0082 0x275c4de8b4306a2 0xe4c59b841309e2)) (q (w 0x297c52c441395a6 0x197c19e87e3087e 0x2cc4c48001008a 0x1f943f884df07ba) (w 0x129c252849b0f5e 0x1fbc00a849d0fda 0x236435485490082 0x28a438c86990c32))))) (q (q (q (q (w 0x1fdc20389cf1576 0xfcc3f5859d0826 0x126c02087e90ff2 0x12743f684a7094a) (w 0x1fec2db87ef002a 0x25d43e640018ffa 0x137c35a86a9120e 0x126c56983cf0fde)) (q (w 0x11602087e9002a 0x2364354845b0971 0x2ce2ce85b70ff2 0x1cc0ab81370881) (w 0x2cc38c87270d32 0x3d42db80410fd2 0xfcc3f5859d0fda 0x126c07a849507e2))) (q (q (w 0x1fec00087910fda 0x5424e84a90ede 0xfcc4e787ef0ffa 0x32452640018fde) (w 0x1043f4840f137a 0x1ff424e87ed0002 0x1f4a059c7ef002a 0x14141868af106fa)) (q (w 0x1fdc2dc80410fd2 0x55e0598920826f 0xf3c1ee8667026d 0x1fe446c86a909be) (w 0x1fdc2dc87e50fe2 0x129c2528157008a 0x405987eb0ace 0x1fbc3fe849d0fda)))) (q (q (q (w 0x244c48c4137802a 0x1c9c4c48b430d16 0x1fc43fc84b907ba 0x159c25384a50fca) (w 0x1c6434c80410fd2 0x236435484df079e 0x402287f70b72 0x1ff400a849d0fda)) (q (w 0x1fac09b87f50b3e 0x2cc4e787ef0166 0x109c20a40018fde 0x14541ba82aa808b) (w 0x4de4ad84de8167 0x158a0abc3af0651 0xcf61f184b914ce 0x2d0c55383870651))) (q (q (w 0xe1e3f987e7081a 0x1e421f9c2cf0605 0x11c2277c14d155a 0x1452209c4130c06) (w 0x1b542ae851f0faa 0x16543fc854911b2 0x1fdc2db800109aa 0x12743f6849b15a6)) (q (w 0x1043f487ef002a 0x101e20387f488e3 0x1f9c56984f308e2 0x1fb425384a50936) (w 0x1fa43f78015093a 0x14ea238c7fb0082 0x104c24b80f50176 0x10fa05dc7ef0726)))))))) (q (q (q (q (q (q (q (w 0xcac1e187eb163e 0x157428f851515ca 0x1c6446c86990daa 0x1fdc27985490b2a) (w 0x126c3f387f90176 0x12a43b784d509a6 0x5424e87ed0002 0x16dc02087e90fde)) (q (w 0x101c3fe84710ff6 0x126c02087e90176 0x1fb425384a50002 0x1ff4254876f093a) (w 0x2ee3fd87ef002a 0x14ea203c7d50795 0x2482209cb431476 0x124c1e189bd14d2))) (q (q (w 0x1fcc3f38387154e 0x104c2038b3b0e96 0x23044a48a8288e3 0x124c38a837d0786) (w 0x534393838708e2 0xa1405f8aad0f22 0x104c20384d30282 0x12a43b780bb0002)) (q (w 0x1ff424e87ed0936 0x1043f487ef002a 0xa644608a16817f 0x28c2cf80d10e2a) (w 0xd3c01483290fd6 0x16e44de8345003e 0xf241e587f7071a 0x5043f987e715a6)))) (q (q (q (w 0x104c59d874b09a6 0x12743f684a90ede 0x400a849b0ffa 0x1fd402087e90fde) (w 0x1faa051c0bf0ff2 0x1fcc3f3859f14d2 0x7e43238246850b 0x2aac29b85250ce2)) (q (w 0x1b54514855d0ac2 0x26f414288d91576 0x1034249837d0786 0x1fdc19485b90a92) (w 0x1c9c1fe83e507ce 0x1f943f887f30fce 0x1d2c25384a509aa 0x1fa405d80011676))) (q (q (w 0x1ff424e87ed0082 0x2ee00a849b0fde 0x28a0fcc14109dd 0x104c0fc87f90176) (w 0x1fb4254876f0002 0x1fbc00a87fd093a 0x2fc3fa80410fd2 0x561fd84408003)) (q (w 0xaf2020c3fb087d 0x9a414940a38c02 0x2fe0b2876e8177 0x7e6254893b09b5) (w 0xbc2142c9350ac5 0x2d3c25c42f18c0e 0x12a431a434587c6 0x12a40a98634870f))))) (q (q (q (q (w 0xff62f0882e8787 0x15b42b783f904b9 0x17c435d864909ce 0x143212ecad70bee) (w 0x17b44c343f989c6 0x1362203c5e50b06 0x72c29644138ab2 0x2b34164447186ea)) (q (w 0x17942f080f7092a 0x16242c38ad689a7 0x14a4293825c89df 0x234c16c82d705aa) (w 0x261c35e85d50b5a 0x278c2f285e10b06 0x230435589810d52 0x9b458d425d8d5a))) (q (q (w 0x15244c48ad70c62 0x175c25284a70a4e 0x17642d885ad11a6 0x278c2f285e10b06) (w 0x230435589810d52 0xa742d945258d5a 0x158a29dc5e50a52 0x12222f6c3dd0a4e)) (q (w 0xa8418b460381ca 0x191e27682aa8c6b 0x602324c02702e9 0xcac581465d84e6) (w 0x1304227845308aa 0x19d64d083c08cbf 0x176a346c24f0471 0x12441e646a18952)))) (q (q (q (w 0x23fa361ca4d069e 0x29341a78451084e 0x149c2948ad68ddb 0x1f3e2dc8a3e8f9b) (w 0x1f4e07380eb0be9 0x8ea291c5c90a45 0x6b60d6851d0a7a 0x3a607480ed0be5)) (q (w 0x3b626e894d090d 0x15da243c0f70595 0x16b229ec431084e 0x7cc11d47d58b06) (w 0x2c44d441f38472 0x1f7646085ac8fb3 0x11da417c9a3077d 0x162a23ac475064a))) (q (q (w 0xd9435642ad855a 0xb6016815509be 0x143a1b2c5c10e25 0x2a7223bc5b311ce) (w 0x74604a81d106f2 0x1ab42e588c111a5 0x14842ef84d915c6 0xcfc2768aa08b17)) (q (w 0x16a62d485d48e27 0x27a241ac02508a1 0x8d2453c5e50bc2 0x83c02a48b18346) (w 0x5202ac113022a 0x132409440158b3a 0x99c43f411381c6 0x22fe2de85b71012)))))) (q (q (q (q (q (w 0x29b429f893302ad 0xa5415388c491bf 0x114434983cd0046 0x248c1a78a4d0812) (w 0x1da2471c6271432 0x293c2b948e782a6 0x177c2f186d513c6 0x114c46d8ace920b)) (q (w 0x244e06487ca91b7 0xca42048a1911b6 0x248c31387971386 0xf9650c83e507ce) (w 0x1f3a1f3c2d50ed1 0x236e16a86b7140e 0x24ee1a7806f0795 0x189a49ec1970455))) (q (q (w 0x189c22989139226 0x25361a787ca9293 0x11424adca190c4e 0x24ec3e549879226) (w 0xf961f28a190c4e 0x266e1f1899b0f9d 0x2864313894d1291 0x15b44f2855c9293)) (q (w 0x177c2f189f90a42 0x268e03d87ca929b 0x24f2471c02111c5 0x15244a6493d8c86) (w 0x1eac4e087a907c6 0x288c4a483f1081e 0x1c843cf89230c4e 0x29b21f2c7ad07ca)))) (q (q (q (w 0x1514104895b13aa 0x189c20784f10a7e 0x253650d89231432 0x286c4a68a610f95) (w 0x141450c862707ca 0x9c430e867c87cb 0x240428642718712 0x286c27980b28713)) (q (w 0x1e941a687971386 0x189c2078a1907ca 0x1924228461d9246 0x244e4898a9e9203) (w 0x13cc28e89010c3a 0xf943d2834d0f2e 0x187650c8a1b0c4e 0x248c30e840f1225))) (q (q (w 0x189c50c83e50f4a 0xf3447187ca8c3b 0x1e9450c834d11c7 0xf96313861d07ca) (w 0x125230ec0211251 0x27cc2b6442f885e 0x130c440491391a6 0x764138494d87ca)) (q (w 0x15cc2b6819903be 0x278c1158229150e 0x1b8436a864313b2 0x288c4e0894d0bf6) (w 0x179c28284f111be 0x11ec1da85df0bc6 0x21fc1f887c910ea 0xf3c02c8449081e))))) (q (q (q (q (w 0xf141b783290736 0x1bc4548a210922 0x102447f87cb00f6 0x111c41389c31246) (w 0x130c50c89490c4e 0x190c11441d987ca 0x150c37081df83aa 0x147428f84f30ac6)) (q (w 0x22a40ec88790a36 0x8c03783af1442 0xdbc3e5832900f6 0x23fc1e28059079e) (w 0x28644e185e70922 0x103c1f284c3104e 0x189c22389230812 0x286c24b41d99292))) (q (q (w 0x270c05942719246 0xdbe4a48627088e 0x28644e189a311fd 0x10241f284c3104e) (w 0x252431384471246 0x220448285fa8ae7 0x288c224887f07e2 0x13cc1b7881b1382)) (q (w 0x248c4a4840f104e 0x22a40ec82710c4e 0x11261f284c30ae6 0xf141be89db1101) (w 0x8c0378449079e 0x115443f8a190f96 0xdbc40d8a23088e 0xf94261882709e6)))) (q (q (q (w 0x189c4918949081e 0x270c47f81d904e2 0xf9426188271432 0x189c22389230812) (w 0xf94261887d1292 0x17ec0ee8a2e83b3 0xf3401087ca84e3 0x28640ec862708a2)) (q (w 0xd044c3436f92b6 0x7641b7838d0652 0x10244138a191386 0x130c31389231292) (w 0x22a443e41d987ca 0x286434987ca86df 0x248c4a481d9091e 0xca41a088e2871b))) (q (q (w 0x764247838d075a 0x130c41389490812 0x189c50c892307ca 0x10bc19441d99386) (w 0x1dc03e8a2a8683 0xc0411c438d83b2 0xf9609e83ad8352 0xe344b08a2b018a)) (q (w 0x31c0ec442f83b2 0x21dc37689588893 0x114228448f904e 0x247406289588ae7) (w 0x76409e813b01f2 0x112448e46279012 0x10bc1c6891d091e 0xb2452189288893))))))) (q (q (q (q (q (w 0x3e418082f90472 0x76440486270892 0x1126217838d104e 0x126424b84291659) (w 0x284c0f9436786ce 0x314014802714aa 0xe344ac81f383b2 0x10a622482af085e)) (q (w 0x10a409e83ad12b1 0x11421c6c38d03b2 0x29541d6c3cb0e1e 0x11e2214c34f149a) (w 0x314515444982ba 0x123e4b081d9027a 0x113c1abc36906ad 0x103c2bf462788a6))) (q (q (w 0xd061d383408e1f 0xa523e5c0771325 0x30c4a0481b8356 0x12fc471c0c711bf) (w 0x1f409f838d11ff 0x8ea482c1d9085e 0x2952491c17702ea 0xf924a4c30f0622)) (q (w 0x3e44a4892303e6 0x764217807d120a 0x1f4062842883e7 0x76443488530f8e) (w 0xe3425e81f3097e 0x1c4409e41f3885e 0xe3648e81d9018e 0x11421f2c1dd044d)))) (q (q (q (w 0x10a61a78a4d084e 0x7644ac80790d2d 0x8a432a82b8885f 0x76452d89608cab) (w 0x15145a0853e8d2f 0x114c2078b148e23 0x28ac09a8023004a 0x123c34b813581f2)) (q (w 0x10bc0ec838d12c2 0x123e4c988c8885f 0x20fc1c6813503b1 0x4d621784c1097e) (w 0x31c09a813903b1 0x130425f81d9107e 0x31c4644135885e 0xd3428e438d83b2))) (q (q (w 0x4d403c838c8d2f 0x1e4247438d83b2 0x4d61c681d9026a 0x4d609a813d03b1) (w 0xd9e1e683670791 0x10bc25f88df03b1 0x76409a80c7026a 0xe36063813c826b)) (q (w 0x6c40c581c30175 0x90c437442f962a 0xbfc14a448f8e62 0x7640af88a89193) (w 0x264a482c1f3026a 0x25360ec8135025e 0x25344cb896d0dd9 0x256e09a81d9025e))))) (q (q (q (q (w 0x256a4b6c4a911b5 0x764097894d0d86 0x1b4c19d46c3826a 0x190c11346d3860e) (w 0x13fc5728884929b 0x1b0c49544ff89fa 0xeb454f46c383b2 0x21da1d6c34d148a)) (q (w 0x11424adc8470982 0x1afa1b5c37506d6 0xee428885391452 0x28041db84e50776) (w 0x178c0cb8a47081e 0x7cc53289ef0bbe 0xee64648134876f 0x103c27881f30e21))) (q (q (w 0x27bc1dc81af148e 0x298c0ee83b68777 0x291c51984910776 0x202442183b9035e) (w 0x3e451581f314ca 0x1b0c4f781d9027e 0x298c4b68850876f 0x130442681f314ca)) (q (w 0x103c27881f30e22 0x200c1dc81af148e 0x291c24889ef0982 0x3e451580db0772) (w 0x3d41db84c10eee 0x76436189ef027e 0xee616a8786876f 0xeda1ddc5d10571)))) (q (q (w 0xd5a1dbc1d9018e 0xd5e229844f004a 0x4cc12b86811455 0x14461db813503b2) (w 0x115414a829914a1 0x28ac011802508a2 0x28041f885df0bc6 0x4cc1ab840f1406)) (w 0x27bc1db813503b2 0x5118a22 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,95663820357678),(1,14647012050793696149510),(2,1026919682631073927),(4,9664774160),(10,103367400751576146292432918),(22,2109610787560398836092710112403473),(32,846786654426053264943509856326),(34,133055538471123),(38,129660024460957366941220875),(42,66498447071048940483936400),(50,534854176828931903333271257224),(63,62871780463815627778539664),(76,255945292865768858280432829399615958363880511261655074),(81,130870721258093759498108954),(84,116560246309013),(89,1040456873416532166),(90,1058459725644046478),(93,1089973376754548886),(95,783714855579664412),(103,70730204196260227071967433),(116,122407096840658888262115334),(118,1967626492090249210511605442543642),(130,102816283861146),(137,86441553689108172293513230),(143,12349390871),(145,783714856519188508),(154,1310815),(155,292188911957478237300654211104),(171,8744783628215627874498),(176,127558852821063),(181,1097763),(185,194621209395299),(186,13020487814),(187,13020520582),(188,103915862737067),(189,1859718),(192,14905419600110310195234),(193,13020504198),(194,13020536966),(195,13020602502),(202,107214464712872),(206,1324083581899038726),(207,1324114368224616454),(214,71032915212461105579409543),(216,1035923583082487942),(223,127243279689435022388150280),(230,109413823348873),(232,70427603630808318149271692),(236,1294431),(239,15975650517456834125838),(240,12986944728738264907808),(241,2028384577127457100133599765872650),(242,10994736881380184383498),(247,102266259734699),(248,128654538801323),(249,1433695),(250,128655344124075),(252,2535603290470620657112516678385693),(302,480499473612556158816159750003381940535325),(303,34458075464564892649193490),(308,133053390684339),(312,2535581007247054731934273276076046),(318,1094500068944937170),(320,16443408569),(321,127008760471623),(322,279805884528897661733811388464),(340,11342651527),(341,1040456873416392902),(342,511805285276632730240560650473318637961282),(346,12987449133546267705432),(365,127008023134343),(376,2028396958341460053294926044348446),(390,194621209362531),(395,810743601982406702),(396,88308497380286212948836932716116134118856325104943138),(397,14794739153262386675778),(411,14020088513050138345557),(413,12027664488512367419398),(414,279805884528897659532103385105),(415,1094504467595583690),(416,68916852369334729025536154),(418,279807093454717274161278091281),(426,963883583378350214),(427,8486470663288824971407),(428,569518614656042153484305891522),(434,68625614536136685305107811785943744599),(435,68916852324294334302339214),(437,128107534688406),(439,95667176079409),(445,7969930299079226622057),(447,279807093712985205293313556512),(449,302093036365578560659641483290),(450,1094495120471548054),(451,2535603292888472296341775027798045),(452,13614228608335196471334),(453,12175328519691929477130),(454,118208238706830),(458,119860593524939),(459,70730278001252019864174786),(460,128657491853515),(467,120410617782426),(470,8523422700980246069390),(472,129207784677578),(475,14429569119),(476,702630268863225915),(477,6368986137433000385474047752159274),(478,1967626492089843292043600120201238),(481,2535603292888472296341775027773457),(483,14056855885013754511392),(488,13577366650333038239821),(498,91277847263391892245962790),(499,5829873757557658968094),(505,101166882226237),(507,8966153550553823953064),(508,13208891138769618264102),(510,309520072839564486373655674928),(513,12470404365078758055954),(514,2312442308819152052944432278290450),(515,37783175028473663364497464),(520,119861130461395),(521,871543943833138935718927335473),(522,133055538430163),(523,133055538446547),(524,129758144053323),(527,52177148344206597112451215731802472507),(532,968391031765778567),(535,8929260061855977750662),(548,977397680795033759),(550,71032730817082912136446126),(555,106390084249006641502658640),(567,127005405601962),(568,15638143153),(570,14564376728),(571,35667149065318037069430822),(577,3813816732415768103091356063246359810049040406),(579,986391685037899933),(583,981863889644167215),(593,856692290618775049775289196573),(599,2028478672963555933725056765018140),(601,8412710713539151020189),(603,14832844956),(604,106389641527148872540094481),(617,7505036313164029066113550463688767),(624,279805582297433748676091838481),(627,194620672491619),(628,1876102),(629,10551947470165694996502),(631,2535590912581827826698625258684450),(632,16242229475),(633,133056612294850),(639,125908511481958),(641,16443482301),(648,126458267287647),(657,104575551798932479471476767),(658,3936251687834060053023491829302223145078685730),(661,15638249672),(662,15638003880),(669,13872460498570215497753),(670,133605831155925),(680,15906717900),(681,15906472108),(693,517286693199630299508759023911346429714461),(697,8929206034605851328662),(709,309522188459726303324369780816),(711,16443654356),(712,16443654324),(713,16443408564),(724,114852565098906734199275609),(756,1909593320134000702),(757,14351864145614343323654),(758,1657386791789469744),(759,14499438098204019736582),(760,14315123789751604543522),(761,14942159955973048975366),(762,15089733908562725388294),(763,15089887040847405711394),(764,1094495120404332698),(765,13577366650333239574576),(766,3481969),(767,302093036476403157883570077728),(768,3547451),(769,856691382891383663476418764829),(771,14499591230488700059682),(772,3350797),(773,3547409),(775,3514653),(776,3383583),(778,2494954284993231810960938233970710),(779,2482463),(780,3514655),(781,302093036365578545264599416846),(782,106664641618063),(783,14794739135668052885538),(784,1842006886103498782),(785,14499591248083033849922),(786,1945622117152964670),(787,8486470663288824971398),(788,3186983),(791,3350823),(792,3187043),(793,302093037177474011576182390846),(794,833261600119259182),(795,3350827),(796,3383599),(799,3481903),(801,3547439),(803,8966176092744169619654),(804,13020487831),(809,3383611),(810,2474607494346439414102160298033166),(813,963884130382241887),(814,122105197404643204859756578),(815,532377691032703401500782886926),(816,14647165200672710262850),(817,1097795),(818,14942313105852063088706),(819,13097638698481107927106),(820,1097829),(821,10604298270),(822,15436136550),(823,16241442930),(824,15052993570294320398402),(825,1097840),(826,15237433987234829746190),(828,10470080540),(829,3187019),(834,8670992145571644792974),(835,3481935),(836,3514703),(837,3187027),(838,96218408689806),(839,8080457618041657761838),(840,7018015808646214971198820642381839),(841,114363102478471),(842,12654903335411828588576),(843,1040455773166624934),(844,3514711),(845,15200554017583746711632),(846,13208904680354423029806),(848,114852565098906733662142493),(849,3514715),(850,127558852821167),(851,15704572010),(856,1711436585125765173),(857,15705358563),(859,94905289007684416478355482),(862,114852565098910583026966620),(864,13208620922791976034402),(867,15237560103419438186538),(868,3449191),(870,3481963),(873,247614002861602096447494873094),(877,129758143275051),(878,287236245069065002984273494086),(881,69521204589670402503540930),(882,3416435),(883,3449203),(886,68916704750337343626526855),(887,27808651491856696322809878),(890,1040450275608510671),(891,55917320694219118473838654),(894,292183168932524154519998906393),(895,279805582297442751477300068377),(897,309521886338996906153726410832),(898,133056142303399),(903,1094498968963571890),(904,1058470170803519662),(905,1094503917571113162),(906,1891578921624518718),(907,846785747288966696202599587919),(908,1927607718643482686),(909,69823509818040105039315123),(914,777464128104497185438401183773),(917,8412589094907325808808),(932,10201645080),(950,16617155289764583561958767352223170594),(954,8633923006042501169326),(967,2535603293493525560509543353925680),(984,12765709902292852490266),(986,12483346490),(988,133605831188693),(989,133605831123122),(991,13825523790),(993,963869287847886934),(995,14630830170),(997,968370137823625359),(998,2535581007852440150095804284436514),(999,14020088508102268911676),(1001,123615100291544634567647238),(1002,13872514558261908537432),(1004,19608019702233996015977962838052511758),(1006,1896080322094497880),(1008,98967590600828),(1037,127005942472854),(1041,707150362641645626),(1045,127005942292615),(1047,13023824698389683585038),(1050,972895727079514247),(1107,37783211921961810783600696),(1108,783705507583754289),(1109,12322934001327489499206),(1110,1612353544764842051),(1111,1612353544764842019),(1112,1040428282691272873),(1113,113813011112078),(1114,1612345848116297798),(1115,3383655),(1116,126451421356128),(1117,126454038577241),(1118,10201464921),(1119,98414680301664),(1120,3449209),(1121,3088753),(1122,119311240405144),(1123,1094503917638443206),(1124,11141390486),(1125,240186966941153587736965496854),(1126,13909281932424078098464),(1127,292185284921751462283242307616),(1128,292188911699210306170766426144),(1129,1693417239149863000),(1130,2892063),(1131,106691171848117653227094030),(1132,1860053724232925246),(1133,309519165923766777377276010522),(1134,12986944727638283124761),(1135,117658415718486),(1136,36876591452316825010290744),(1137,10671546454),(1138,302093036476403155684546822176),(1139,5829873742162616893457),(1140,133605830910069),(1141,2892091),(1142,1035907085978312785),(1143,5829819707767476854814),(1144,3481959),(1145,15680263944040574664742),(1146,1697924137647587390),(1147,1058466873409683663),(1148,777463220266303735857462722591),(1149,972895730972352647),(1150,37783285731457754301284414),(1151,87421308641375),(1152,972895730301157543),(1153,1661895340628623422),(1154,62128850198577),(1155,3547423),(1156,133603213639830),(1157,101166815060103),(1158,3023151),(1159,133603280773290),(1160,1711436585595797564),(1161,2474746160557867170391029432647762),(1162,12348448791),(1163,106389641527148872540037137),(1164,56831352566439494956843066013801676870),(1165,15436791927),(1166,14631485535),(1167,708130115585585138057680773134),(1168,117659422089262),(1169,106664373108870),(1170,91277847263391892245962766),(1171,747772005199160331514836926478),(1172,13020586118),(1173,118208171557006),(1174,1094498968695120022),(1175,133602609111139),(1176,1657386792527454249),(1177,118211527385238),(1178,13614134027244725272656),(1179,101715497107598),(1180,7490080713748104462364),(1181,968388282986668167),(1182,15975632503058324643854),(1183,87971601793177),(1184,14362394710),(1185,1097852),(1186,3121523),(1187,3514721),(1188,113812541137055),(1189,3383643),(1190,15975159617400802197542),(1191,119859250683962),(1192,2842939),(1193,3416379),(1194,2580767),(1195,115154685747236362636640282),(1196,1097824),(1197,15369617503),(1198,2028448957264014187371642338213922),(1199,1040449725382910154),(1200,14362984543),(1201,20771479611372406942638275606601916430),(1202,716150962276384814),(1203,117659421892654),(1204,117661569892447),(1205,14765744323),(1206,309519165923789295375412863002),(1207,94907281323600021660590106),(1208,3449175),(1209,134156727500883),(1210,3383639),(1211,292183168969494213759305252886),(1212,127008761258150),(1213,87421443276936),(1214,2393557092557860886839529589358606),(1215,968390482211700934),(1216,3416445),(1217,14362271840),(1218,98967925784622),(1220,14315123807345938333762),(1221,117658348347422),(1222,1040450275608019079),(1223,13023680565607273906190),(1224,117660227199034),(1225,14429634694),(1226,842260551895662682),(1227,14430003350),(1228,1062978718233223343),(1229,2535581007247682056356711945732113),(1230,1094504467595583658),(1231,12986944727638753280032),(1232,3383631),(1234,13023824698389683552270),(1235,3416411),(1237,102266259619903),(1238,127558852591791),(1239,127005338452110),(1240,8929260079443331440723),(1241,98416894894110),(1242,15503745190),(1243,13208400243661388431398),(1244,69519064159294926082064414),(1246,11678040110),(1247,8929278060856559296542),(1250,981870487116439579),(1251,16309330130),(1252,232747236229651964539936358414),(1253,12550840490),(1254,977394931881607310),(1256,119857237196893),(1257,129206173802669),(1259,14295900304),(1260,3383659),(1261,37783175123059703584325706),(1262,35667481111214964139819056),(1263,1040445877024571527),(1264,37783285731457754703839264),(1265,3383667),(1266,3039601),(1267,1855547924642725944),(1269,3121529),(1270,8080457618591547891758),(1271,14631419999),(1272,2028448957264014187361744988487686),(1274,113945760035721320269103154),(1275,14020376745076497219692),(1276,86869271273502),(1278,936862532081139847),(1279,121510196510876),(1282,114852565098911131708653597),(1284,932333094467453063),(1285,114852565098911132447154205),(1286,129207783759915),(1287,1058466322848465038),(1288,12507342870528068485154),(1289,129206979223647),(1290,13577312602189237444625),(1294,13577312602189237452817),(1295,91278068624314179288088593),(1298,2474721399035485505931348510326810),(1299,103915594293390),(1300,3416427),(1301,13825523807),(1302,130870721258093759498174506),(1304,14698438810),(1306,6775141880085588885621298107613254),(1308,113257550340174),(1309,113810124955694),(1310,1657421977235587152),(1312,1612350795918622790),(1313,932336942758183047),(1315,118211594215559),(1316,8412710712439907877058),(1317,302086689431369227345535959066),(1318,968389382498336903),(1321,13872483031963125874713),(1323,1035925782508257414),(1326,133603213492374),(1328,968389382498762887),(1333,6937128844259199331200007646961686),(1334,1058466322915647686),(1335,118209178165294),(1336,10588867999156358807584),(1337,86441406115155582617075737),(1338,133605831098555),(1339,1058470170937868475),(1340,302093036365578545264599449622),(1341,37783433386476786940362808),(1342,302093036476403157884106948640),(1343,127008760471591),(1344,3121511),(1346,14020592917858611003484),(1347,13356005721448725102666),(1348,109412682498185),(1349,968376186144219199),(1350,38094512531769952951723853362240288182028896788562),(1351,124826092304153396034289690),(1352,129205167038618),(1353,10588867999156090306592),(1354,95668183162926),(1355,708130114515660456140170567702),(1356,86441664356061815668711446),(1358,515043509127709532471063355532),(1359,1040449725517127830),(1361,1058470171944542412),(1362,13577366650333038248013),(1364,134156727894203),(1365,13577312604388663763017),(1366,986376289995956366),(1368,13020487823),(1369,13577312604388730871887),(1370,12986944728738600058905),(1371,871547570905799729630734385232),(1372,1058466873409659034),(1373,1873564523115036734),(1374,2535603293492935206149089749368861),(1375,720663361621205127),(1376,6937099130071479023229522543820815),(1377,309521886412797393246775394364),(1378,1715938536157069374),(1379,309521886412797393246775640126),(1380,95663484682265),(1381,11946762406),(1384,8597223195222067519686),(1385,71032509456154577713086510),(1386,2535603293493636268002731140563004),(1387,20771479616325677961960456857401491490),(1389,302093037066762025235068354622),(1390,111225787599529900205940815),(1391,302093036365578560109281624090),(1392,117659421843502),(1393,279807093712985205293582057552),(1394,1044962122311327951),(1395,118761685926023),(1396,2068998919981883390543564107759622),(1397,133604756594787),(1398,70126220951341723301773506),(1401,109413756354695),(1402,1035929081311772840),(1403,1035929081513132206),(1404,968389378673074311),(1405,69823804974949734934921321),(1406,8966176092744169717970),(1407,2474746159650508637318963102605374),(1408,240188780772685958084458446862),(1409,240188780625112005494513598478),(1410,783714856116535324),(1411,7505368051775523558423482646446162),(1412,1927603868742148158),(1413,133603213639846),(1414,106390084249006641032462365),(1415,113652604378901927940456489),(1416,1010196854678518976518088622146),(1417,2535603290470620657108118564765725),(1418,133053390569622),(1419,6420192070523217625116),(1420,111834013685666696307564594),(1422,1089998115900219527),(1425,127008090284167),(1426,292183168969494213759305244697),(1427,13097638680886774136866),(1428,2535581007247940333295042699133007),(1429,282281160255261593010564563010),(1431,127005942497415),(1432,282282369181081207639739269186),(1433,282282369181081190045405478946),(1434,932332544577454225),(1435,8929282601847367581903),(1441,932340790109265966),(1443,106389641527148872808505361),(1444,12349390899)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s932943,get4 s932943 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s932943 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c5229cc2110aa5 0x14722f1c42f0046 0x16ba340c023004a 0xd1c1a046bf8b06) (w 0xd064cb8453089e 0x19562ef85e70ca9 0x102428d836b0891 0x28ac4c680250046)) (q (w 0x27bc098895b0682 0x7641db81330a22 0x4cc4644131826a 0xd060ec83b7026a) (w 0x33e1918933019d 0xd021b5c2ff0525 0x265c098807902ea 0x4d40ec83b70266))) (q (q (w 0x4c40f989668263 0x150c0ef86b483e7 0x22cc1f783af11ba 0x258c42e8a130792) (w 0x1de43aa82d50952 0x7642f3815902ba 0x4c44b081350282 0x7cc1218085097e)) (q (w 0x4c44c8886307c6 0x30c4944085897e 0x3e446f813e83bf 0x4c448e81d9010a) (w 0x25840ec865b097e 0x57c39740858262 0x4c409a81d9010a 0x12fc46f4085897e)))) (q (q (q (w 0x3e40428059027e 0xd06098891d03b2 0x21402c88ff027d 0x25b443143b783b2) (w 0xac14a43ef897e 0x284c1e682ff0813 0x4bc4a083ef10ba 0x5643bc83b701b6)) (q (w 0x2644042805912c2 0x4d40f984bf0682 0x2202042c13103b2 0x7640ac877d05aa) (w 0x25821a0c085026a 0xede0ec81310cb6 0xf2445989d702ad 0x209c43b813112c2))) (q (q (w 0x284c2a183b7010a 0x4c40ea81dd10f6 0x4d40ec815f03e6 0x4cc1b54157810a) (w 0x25621b5c1d9026a 0xdac09f83b78186 0x18ec4a982bd01b6 0x179c32a822904ae)) (q (w 0xd0448281f30bbe 0xdae0ab808503b2 0xbfc097840912b1 0x258409a8367079a) (w 0x209c43b8131123a 0xdac02c81d9010a 0xae40cb8b4886d7 0xf363218601044e))))) (q (q (q (q (w 0xbfc2a485370da2 0x4d42ef85e71102 0x55c1a0890503e6 0xdac1c9887b06fa) (w 0x2140988961123a 0xa540ef829082af 0x7ce4f585d683bf 0x25840ef8a4312b1)) (q (w 0x76407c8085104e 0x4c448e81571322 0xa2c32d813e810b 0x24740ec80f912c2) (w 0xbcc16443418262 0x3e409a80850682 0x24740ab899103b2 0x12fc43e40858262))) (q (q (w 0x216042813110be 0x277a098c197044d 0x15242eb413580f2 0x17bc315819e82af) (w 0xbce272856e83b3 0xd062a083a90a89 0xdae03080690e41 0xdac3cc805d0e59)) (q (w 0xea61ec856286d7 0x186a1bfc3d506fd 0x20bc26f43ef80d2 0x4ec3cd440987aa) (w 0x1e6407087768893 0x3843c345119006 0x136a2efc8130f52 0xf541df45ef8952)))) (q (q (q (w 0x150429c82ca8cab 0x28b431245398682 0x223c002866e8cb7 0x92c12480048d87) (w 0x92c124872a9167 0x203400287b49193 0x5dc0ba8234901b 0x292a46ec195000a)) (q (w 0x2ac411a48df88b6 0x23740f388ff846e 0x19aa482c7970f46 0x16ba48ec7a3000a) (w 0x26fc4fc893393ea 0x178412b82670f56 0x7cc2d7495b8bca 0x1eaa0f9c5e50bc2))) (q (q (w 0x7cc2c089f90af2 0x15244ad82c7059e 0x256e29087a70f5a 0x25862bc87bb0501) (w 0x2c02466c8cd0b61 0x258e2f383d70702 0x8d213fc27f058d 0x2afa0e1c1c90386)) (q (w 0x22dc286415b82b6 0x17841fd88de8393 0x9de13b827e91bf 0x9fe1eb83e31099) (w 0x259e24e849f0f15 0x3fa4b6c2db06ad 0x5443a54987881e 0x31c4c949918ede)))))) (q (q (q (q (q (w 0x26a623587429347 0x2c0a4ddc46b0ead 0x1bfa4e0c5e707ae 0x15d428e49c387c6) (w 0x6bc16d8353052e 0x270a4e7c0c7163a 0x1fbc3fc89c382aa 0x27563a587270fea)) (q (w 0x1ca440489c31025 0x2754175874d101e 0x1ac15382990bce 0x273c17f813d00ee) (w 0x24da4e7c0c71346 0x1aec18649378046 0x1c400449d78bee 0xac2b949e980ee))) (q (q (w 0x6a414b49eb948e 0x31c3e5813c93df 0x1ac4c947cb85fe 0x15cc4b6406b818e) (w 0x3e44c98079004a 0x1dec254887280f3 0x28e4427457392ce 0x27ce2c1889c92cf)) (q (w 0x27d63a085830e7d 0x23362f385e51199 0x11442138a5d0829 0x4f4011802508a6) (w 0xbfc062813901f2 0xb22062c9a3139e 0x25f230ec13b0c3a 0x179419a83d900c2)))) (q (q (q (w 0x1a5400a497d8bce 0x25ce2c089728d2b 0x23322b9c57313a1 0x1eac235815113f2) (w 0x5541a249cf8ed2 0x28a454349d188d6 0x84013823893f7 0x280e2cb88d89403)) (q (w 0x8340c4818f1209 0xb1c10588fe920b 0x1db2105c79704ce 0x7f40dc82730742) (w 0x157c2eb85d50aba 0xfac19183ec8edb 0xfb6037866a87d7 0x157a503c3d509b9))) (q (q (w 0x17243014a138a42 0x11be0ea846e8c07 0x14b250bc54915b5 0x28660e7837586ea) (w 0x1e7250dc1dd0a69 0xd443354a21893a 0x28ae0e782949447 0xe54193871b04f9)) (q (w 0x13b43cb8a230f46 0xae408c83e68e37 0x2aec56f895301b6 0x81c10281e91356) (w 0x1eb44d98a2b123a 0x10342bb858d0872 0x1c6c1c883290f72 0xa457689691316))))) (q (q (q (q (w 0x19ac1a9834b0056 0x13b43d187970f26 0x99c12b81d51446 0xf9e1a9866a8233) (w 0xe4619483910821 0xe441a5c34b0cd5 0x4642bf87bb07ce 0x46627687a30f2e)) (q (w 0x154c57681890a59 0x1504511866b06a6 0x1e5c08c83410696 0xc9c389411989da) (w 0x10e64b082928723 0xe44276841104f9 0xe4608c87a307ce 0x1982208c3270aa5))) (q (q (w 0x10fc33e845908be 0x1b544d08975146a 0x23c39083d90aba 0x14b413e81cb07e2) (w 0xe6c1d983af0f52 0x1a0400f84110652 0x262c57683550a3e 0x1e8c3cb879b12d2)) (q (w 0xcac29787a10f2a 0x8242a38a230f32 0x13b408c8545067e 0x7e1f3839108f6) (w 0x7a08cc5bd0bd1 0x10ac2c9401f8696 0xd2e0d7866a867f 0x7e00f84ed0a3a)))) (q (q (q (w 0x24a21aac3930791 0xe4611c829100da 0x16fc27288f30bd1 0xf9e15380d28737) (w 0x1d621b8c3710a59 0x1d52208c45b08c2 0x10ae208885508d6 0x157222cc9931281)) (q (w 0x25142eb458d8daa 0x1c4e540850c8d03 0xa4238dc7cb0855 0x11ac3cf47cb84d2) (w 0x6a40ba48f38e8a 0x31c4cb8295128b 0xbb4479871b0856 0x1c6c564874a8e37))) (q (q (w 0x8c040471b85d6 0xa545708a3b00d6 0xa9c0ae80b9027a 0x5d418e803a8103) (w 0xa9c06b813d00e2 0xa540d081a902ba 0x20415384550172 0x2c32040c2eb0e36)) (q (w 0x58c390876907c6 0xc0a4b4c14102ce 0x247446489b385ce 0xf9c216827b0152) (w 0x143c362894712d2 0x6840d587a50a42 0x114414a832b032e 0x1e6c060844f0526))))))) (q (q (q (q (q (q (w 0x1e7c3d687a908b6 0x2044d587970f46 0x179c176871b054e 0x20615784550bca) (w 0xec48e82511365 0x714015836d04f6 0x114414a80d701a6 0x116c3cd80c10526)) (q (w 0x24721f3c455054e 0x1e9a38dc2e705ca 0x249c11483bf0db6 0x1c843cc836b07ae) (w 0x1b6e4d580850f22 0x16543d2801f0f55 0x71c11c49278b2e 0x31c22c49b38396))) (q (q (w 0x1acc0d188dc9447 0x25243df41a389fa 0x12542b94a2b82ea 0x17342b04a2d8936) (w 0x1aa436a85e909b2 0x8a2517c9a10d0e 0x17a41c5863f0096 0x262424e85cd0cf6)) (q (w 0x19ee184845709b2 0xe2c0f286370cfd 0x8a42dd85bd0096 0x1ad4354864311b2) (w 0x13dc2a5854d0cf6 0x79233dc5630ac2 0x19fc330863702fe 0x12c253838b0cfa)))) (q (q (q (w 0x16ec2de845709b2 0x190c46c89470452 0x19ec37086d50dbe 0xefc1e08309065a) (w 0x5fe1ea84c1145e 0xac184c36d0075 0x1bc21b6c45101ae 0x3621c5c8d31406)) (q (w 0x18c2fa40d98142 0xc5427944578ce2 0x1986189864889e7 0xfb233dc0751685) (w 0x132429143ed80e6 0x5626280148a47 0x27ba05bc0b702b5 0x1324251415b8192))) (q (q (w 0x19f62dd87248947 0x1c5a33fc4c9123d 0x167402044c7898e 0x1bb600386ec8083) (w 0x286a1bfc4c106fd 0x178430a47178b8e 0xe5e4b583968c2b 0x101213ec9c704f9)) (q (w 0x16fc35e44058616 0x1c9622e8b248d7b 0xd6248fc02112d9 0x16f458943598646) (w 0x27be2608b2892db 0x3b2501c4f915ad 0x13dc3e640ed897a 0x13be27c84ee897b))))) (q (q (q (q (w 0x1f62016c3df0059 0x2144ea43df899a 0x15ae2e0856a899b 0x1caa1e6c2eb0799) (w 0x16ec251472b832a 0x19fe176867e8947 0x1952020c4c50081 0x130450346558982)) (q (w 0x102626084088f9b 0x2bfa3ecc5b714f5 0x11a401644c18982 0x11a62dc8a16805b) (w 0x25a21cdc59b0735 0x13141b2496982ba 0xf5c03083c086cb 0x1e2a25fc4bf066a))) (q (q (w 0x15e2262c881028e 0x2be22c9c7bb0b26 0x148428547bb8042 0x806100895c8a17) (w 0x7e62f385e103f1 0x1d0200bc0170339 0x1dda4aec85107ae 0x7e24eac71f07ae)) (q (w 0x2372503c08105aa 0x18d250bc2a50542 0xcd444c4635854a 0x9e41494a1b90a2) (w 0x179c2f08386945f 0x145c4bc852c870f 0x251c48b879e8a5b 0x1d1428f85b30df6)))) (q (q (q (w 0x1dc4d687210f52 0xa9c0bb802500da 0x179c2f282950532 0x8d44da808105da) (w 0x15243d649798472 0x28ce37889d90a6a 0x28d628f832b1359 0x8d44bc802102ed)) (q (w 0x1caa4bcc9b50472 0xe418181d3040a 0x1c405c81330a56 0x24a433584e9063a) (w 0xa54148802104c6 0x1e7a01cc2350472 0x1ea43a287a51386 0x179c03680770e42))) (q (q (w 0x19d437841d385da 0x25042d983d9066a 0x3144f485210f7e 0x19ac339866d1292) (w 0x179c2f281d302ee 0xa6402c808105da 0x8e41768039054e 0x16ca01cc979046a)) (q (w 0x26fc3d385211466 0x17942f087a90f4a 0x74e14c808105da 0x14ae15082af04d1) (w 0x238c22183350f7d 0x25d429582970156 0x179429085b30de2 0x19b414c80810bce)))))) (q (q (q (q (q (w 0x74c03b807d0ce6 0x75411c897903d2 0x21da0e9c039046a 0x221403887371386) (w 0x285c48e875d1116 0xa9c15282a103a6 0x25e417685e70532 0x4cc18141d38472)) (q (w 0x1f2c01082790cd6 0xe40e982950522 0xe611c82ed055e 0x852099c3d50f3d) (w 0x1c6c02887a703d2 0x5443d687690a92 0x1e7c48b84df0e42 0x179c099855d0a8e))) (q (q (w 0x251c37c85fd0102 0x1e943d485210df6 0x247415387450356 0xbb401c81a10542) (w 0x15240f487a683a7 0x1c8403a87ad046e 0x1ea404085e7122e 0x17f42ae879f05da)) (q (w 0x1d1437d89470df2 0x684150891d054e 0x14842d981d30f32 0xe40d587a50f52) (w 0x14ae17685e50102 0x1d411b82070121 0xf3c3cf89170e42 0x24740e987990a56)))) (q (q (q (w 0x179c15382a10e8a 0x16cc37d89470342 0x1ea429085e50102 0xbb401c81ab0f4a) (w 0x5cc1ae866683a7 0x101c26c87cf0b0e 0x12a42ed854b114e 0x1c6c3cf87ad0ed2)) (q (w 0x143c0e98303059e 0x22dc4c089470a1a 0x16cc37886f30df6 0x2042f385e50bc2) (w 0x1e843ca81a1032e 0x6ac3d287a90a42 0x15a0e9c2ed0072 0x289c1e480910756))) (q (q (w 0xf8c3cc872100ea 0x101e3cf83cf07aa 0x5cc0dc8275164d 0x260428685630bb2) (w 0x15242a688b70bfa 0x1aa435786ab04ba 0x12a420384d915c6 0x1c6c3cf87ad0ed2)) (q (w 0x74c14c8303059e 0x1e843d487a50a42 0x17942f087950f1a 0x65c04082ed0bce) (w 0x74e01c81ab0342 0x234c29282751665 0x22bc203c6ad1182 0x2042f2850d115a))))) (q (q (q (q (w 0x22dc1678039032e 0x6a42a4866d0d52 0x250c27c80390356 0x158c2ae81ff0372) (w 0x17f418180390352 0x148444c44f98d5e 0x16ac50287828a4b 0x13e429285e10a42)) (q (w 0xc0c16780390356 0x1a8227cc6ab1302 0x20b43e887831406 0x149429085870b12) (w 0x16cc2d885290a4e 0x1ab44c088c109f2 0x2042f285e10d56 0xc0c16780390356))) (q (q (w 0x15cc4b5817489f3 0x179c27c84d90936 0x13e601c81a90102 0xb9417384e911b9) (w 0x19cc27c89588a57 0x6a40d083030a56 0x270c3a444f98072 0x4f44f486730cda)) (q (w 0xa9c14689590bce 0x6ac0d484f90532 0x11da27cc1d30072 0xf5451544778bca) (w 0x13e40d489590ce6 0x5d20e9c03903a6 0xf6442184f99292 0x57c01c81a90e66)))) (q (q (q (w 0x13e4396452b83a6 0x6a429583d507c6 0x19cc0e9815f0072 0x19ca295c0390352) (w 0x13e2333c0390352 0x26da27cc0390352 0x160c1e146758bca 0x6e427788508d43)) (q (w 0x15742d98331066a 0x234c45688af0ac6 0x229e2f285210cea 0xb541e184ef140d) (w 0x2042f385e11132 0xb21e1c7d1105a 0x14ec1e18527065a 0x229c3af88490e72))) (q (q (w 0x1ab445b85fd1182 0x256426f86a90d5e 0x5040cb80810bce 0x5740af86670a56) (w 0x6a427c81ab03a6 0x288c4a0432d8072 0xcb601c81a9065a 0x19d419784ef0f15)) (q (w 0xdfc14e86a9116e 0x148437f84df026e 0x1d0c3c187770efa 0x13e419687730ed6) (w 0x5640ae852b0cce 0x65c04085e70bca 0x74c0a080390356 0x6e427787ac865b)))))))) (q (q (q (q (q (q (q (w 0x19d42b185b3065e 0x1ab445b85fd1182 0x4dc1bf86a90d5e 0x2042f385e509be) (w 0x1e343ca8141032e 0xe40d587a50a42 0xcb43d481d30266 0xcb43cc879f05da)) (q (w 0x1d41e5413385da 0x12e41e1c3cf0e42 0x1bec195894709be 0x179c2f285b308ee) (w 0x14840a0808105da 0x12e419583c288ef 0x22dc4a3867509be 0xbb42f386f10df6))) (q (q (w 0x101c0e443c38102 0x136c2a4854d0d52 0x179416a84a9140e 0x72629080810bce) (w 0x17f40b388ef0ac5 0x14ec0dc86af0e8a 0xf0c25481c909b6 0x1e540a080810bce)) (q (w 0x148417687a10f1a 0x174420343c388ee 0x158c2ae82450a92 0x1abc45b85fd0a1a) (w 0x245c14e81370d52 0x58c390874507c6 0x17941e1876902ca 0x1e540a080810bce)))) (q (q (q (w 0x148417687a10f1a 0x74c0cb87ad0f3e 0x1ea401c81ab0f4a 0x91609982ed065a) (w 0x4cc12284770f3d 0x74c19687a90f4a 0xbb401c81970356 0x1cc54a813c8073)) (q (w 0xf541f187e90e4e 0x136c26c81410267 0xabc4d580810bce 0x74e17580390ff2) (w 0x12743b7868f0fd9 0x3d449f42458952 0x1dbc3f684cd02b2 0x74c254849d048a))) (q (q (w 0x16cc37d89470fde 0x2042f285050a42 0xe43fc82af1356 0x5644f6432d85d6) (w 0x12a424e876f0fda 0xa240ac83028787 0xb5428b85790ede 0x1fec2ed84ed059e)) (q (w 0x149c2c0858309de 0x16cc2d8851f0a52 0x1aac35689811182 0x2042f285e103a6) (w 0x1fd43f287af0ff2 0x26ac3f783c3065a 0x11de1758039055e 0x230429a853b13ad))))) (q (q (q (q (w 0x178435486ad13b2 0x1fa40398090899b 0x1c9c1e783d500a2 0x1d2c266891709b2) (w 0xb4c18182a70c6a 0x1f3c35882cf0566 0x1ebc04085e70d7a 0xbac3fc85490fe2)) (q (w 0xabc01c89ab02b2 0x1fa409a89bc8567 0x1364266c3cf07aa 0x179c159870b128e) (w 0xf0c3fa87f90102 0xbac01c82af1356 0x1c9c05b89bc8567 0x1dbc50381531322))) (q (q (w 0x11dc3fb85490566 0x1fe415789ab0fde 0x1ff401c82eb065a 0x1502159c2eb0072) (w 0x18ac0ce432d83de 0x181c016819d8666 0xe1c2a684ef0392 0xb54503829d0536)) (q (w 0x57c3b7874b0e4e 0x179c0a0815902ba 0x1f943f887af0102 0x26ac15987ef0ffa) (w 0xe43fc8521055e 0x67428641c985d6 0x13bc20386070d3a 0x1fc43d780810bca)))) (q (q (q (w 0x22dc2a685210fca 0x26042ec82750d52 0x1fe42a481d30d56 0x1fd40e48303059e) (w 0xa643f783c30bc2 0xe415789ab0ffa 0x2cc20cec2b305d6 0x6dc0dc850d0bda)) (q (w 0x24442ec8587033a 0x1aac45b85fd1302 0x15240e986a90d5e 0x1fc42f285e10a96) (w 0x1ff43f783c30fca 0x1fe429082af1356 0x1fd40e48303059e 0xacc14c803905d6))) (q (q (w 0x43c1078056833b 0xf2409d80910756 0xf8c3f4872700e6 0x67457183cf07aa) (w 0x1fd429081c90606 0xf0c3fc80810bce 0x1ff415982990fde 0xbac01c82af1356)) (q (w 0x43e26687ee80af 0x91c14f832b0059 0xd6c322864d0c8e 0x160c27786070ff6) (w 0x158c2d681b904ea 0x2b8c2a4854d0fee 0x1fc43d787f30bca 0x230435785fd0fca)))))) (q (q (q (q (q (w 0x15c08784d90d5a 0x179c3fe83c30ff2 0xabc4d582b30fde 0xb6040803905d6) (w 0xb3c16a81230605 0x260401685ab0bb2 0x15c08784d90d56 0xa643fe87ef0786)) (q (w 0xe44d587f90566 0xbac15785e70bc2 0x80c0f7402d8102 0x15bc3fd8039933a) (w 0x9cc2f8863109ce 0x15342ec87f70562 0xabc2f285e10bf6 0x141417587f10f5e))) (q (q (w 0xb411e85610a8e 0x278c17585ab0ffa 0x17f435589810d52 0x2042f384d90d5e) (w 0x13bc3fe40578a52 0x14a429380570b62 0xbac3f287af0bca 0x17f42b086ad1182)) (q (w 0x2042f384d90d5e 0x1ff202bc02d047a 0xcac28d4123848a 0x1d2c0aa8977033b) (w 0x2ac54580b90fd6 0x18d412a81c1052a 0x26ac08780810bca 0xbac393802d055e)))) (q (q (q (w 0x63c1e189848393 0x43c02b81230392 0xbac15789ab005a 0x1fe417587ef0a3e) (w 0x43c2b1405785d6 0xabc4d5802d047a 0x43c49a805705d6 0x1fbc3fe87f90786)) (q (w 0xabc4d580810bce 0x179c142405785d6 0xf0c016823d0102 0xabc4d587fd0fde) (w 0x1fe402b87f50a42 0x1fbc3fc813305d6 0xbac15789ab0602 0x25140ef4057805a))) (q (q (w 0x4ce06189228247 0x1c8439689490245 0xbb402b802d049e 0xbec099813c8393) (w 0x1cb403e89490392 0xf8c1ea824f0e42 0x1f602b802d05da 0x4cc09e82fb0245)) (q (w 0xf644b288431292 0x15c01682eb0e66 0x15c016824f00fa 0x1ccc1ec88428393) (w 0x91603d866a83a7 0x27f2123c0291251 0x7243cf427580f6 0x19aa03ec2ed00fa))))) (q (q (q (q (w 0x72602b827505da 0xa540cb81ab1371 0x2474150807d047a 0xb402b824b0492) (w 0xf2c195827585da 0xbb402b82450392 0xcd44d687a48393 0xcd413a42858656)) (q (w 0x2474150881b0f4a 0xb402b824b0492 0x2f4335427585da 0x554159c7450563) (w 0x1c8404085e512ee 0xbb40168057049e 0x27e42b742eb8156 0x95c13189e30f56))) (q (q (w 0x158c14884e30daa 0x1e9428f81ab0a3a 0xbac1958335050a 0x8f42f285e104ea) (w 0x92448e82a100fa 0xbb401680570496 0xa540d4866a84eb 0x92c124891d0542)) (q (w 0xa16176802d00ae 0x1e6c14280c90cd5 0xa4213ac2ed04ea 0x9d43cf42eb84c6) (w 0x72617681c90f32 0x2042f389170565 0x93c176879f0e42 0x19aa13ac057005a)))) (q (q (q (w 0x1e944d682b38052 0x1abc2fe85630a42 0xdc403e823d04ea 0x15c0e4802d0496) (w 0x1b620e4c28505da 0xd042a942758fba 0x148444b42858a82 0x654459892285f7)) (q (w 0x158a199c2490496 0x8f404085e504ea 0x19b213ac07d005a 0x17944ee43ab9166) (w 0x1f4016823d0102 0x11de2a48344880f 0x1c4a088e3132d 0x219400a8854899b))) (q (q (w 0x8cc09e44f990fe 0xb417e8301052a 0x21fa295c1c900ae 0x15f43b2873f122e) (w 0x2e428684e30ad2 0xb40cb824f0392 0x251c45b828f00ae 0x25d422083f10dbe)) (q (w 0x14ac05585e50daa 0x9d42c080810bce 0x1d7c48b88788afb 0x72405c857d0e72) (w 0x15c01681ab049e 0x179c29586df128e 0x245c45c457d8102 0x15f429087390ebe))))))) (q (q (q (q (q (q (w 0x2042f386df128e 0x6ac12781c90172 0x15f62958057005a 0x15f42b185210cd9) (w 0x724061807d047a 0x14ac02b802d0356 0x251c48b88548afb 0x216c29085630dbe)) (q (w 0x6ac2be872f0eaa 0x1f411e80810bce 0x72429580c70172 0x1f60168057049e) (w 0x206430858310c5 0x30c33785831285 0x98c13a81c90a56 0x1f420382990522))) (q (q (w 0x9d40ca812284eb 0x15c12582490392 0x9d62038299005a 0x72429580c30cd9) (w 0x14b213ac2750a42 0x92c03e827502f6 0xb40e4852b0186 0x1dc339407d80ae)) (q (w 0x9d603e86728393 0xa8413a80070245 0x15c44581c90666 0x1f43d4807d005a) (w 0x11ac466402d85da 0xb7c16e88dc80af 0x72616e877480fb 0x258213ac0c10525)))) (q (q (q (w 0x69c35942ed84ce 0x99c58583338b26 0x14ae22d879e880f 0x175a2bec3cf0bf5) (w 0x17842a484e50e26 0xa406545ed8bca 0xf861f08a028c0f 0x18ae1fb81c11615)) (q (w 0x2242318c4fd142d 0x1b0a322c88f0b06 0x191400289430b06 0x13f4002817a8c8f) (w 0x199e130872a8c9b 0x19d645185831141 0x14842b789e50abd 0x1a3e2f285e109ca))) (q (q (w 0x122a0f1c1fb03c5 0x27e43d5469d86fa 0xc4418f8a768e27 0xac1e54775862a) (w 0x229e20785768fbb 0x17d246ec40f15cd 0x125a06ec0df01ba 0x90c17840df81ee)) (q (w 0xf8c2ae85610376 0x199c0e441bb805a 0x93c1298251123a 0x1c840b3830305e3) (w 0xb3c16b82d90376 0x1aac2fe89810f9e 0x1e8c01687930d5e 0x14bc15387a10f1a))))) (q (q (q (q (w 0x1e8c17841bb8a92 0xbc62f38b4685b3 0xd43cd80c101ad 0xb7c16e891d08b6) (w 0x23be16c84550606 0x179c26e84d90282 0x248e153802d0f26 0xb7404980351239)) (q (w 0xb6418183ed05be 0x25a447740358282 0xa9c01687930bce 0xf543cc803509b6) (w 0xbc43908923079e 0x1e4c2f3852f0376 0x1e6a01ac2a7005a 0xb6606081bb88b6))) (q (q (w 0x199c50780fd1521 0x19ac154802b0046 0x23be01687930f46 0xac228852b0f35) (w 0x14ae147866b08aa 0xa9c29582d90529 0x6ea16cc79f0e8a 0x1d1415382d904ea)) (q (w 0xac414941bb8f3e 0x1362158c745054e 0x23bc3cc83d504ba 0x179c33580bd052a) (w 0xa9c3d0878d0f2a 0x1d1401a87a70206 0x1e4c15882670f56 0x1ea43cf81bb005a)))) (q (q (q (w 0x6ee4d287cc806b 0xb3416582e30ccd 0xb6613088c88563 0x27343d389ef0f31) (w 0x1e9406b85410a42 0x944106820309e2 0xac01181af003a 0xa4c14a866704ce)) (q (w 0xf9c33580bd0552 0xb840b187a90606 0x1d1415380350ed2 0x1e7c3d1802d0f26) (w 0x1e7420c87b0803b 0x151c16580db01ee 0x17f42fd85610f4e 0x137435486af1296))) (q (q (w 0x179c12183e302aa 0x1e4c17087a90f22 0x94c3334035805a 0x59418182e384a2) (w 0x1e8c17080350e42 0x136a1f3c02d0f26 0x179c479841984ba 0x1ea43d0878d0f2a)) (q (w 0x1e4c13387ab019a 0x1e7c3b48151005a 0x743cf83e7003a 0x2604542821487cf) (w 0x1c8437982e300a2 0x199c01a846b0b62 0xa944e789f90e36 0x99c3d583e70532)))))) (q (q (q (q (q (w 0xb43c985e50bc2 0xd600e879f0f46 0x1415281a50521 0x1e4c16382dd05be) (w 0xd433587a3005a 0xf9e48787aa806b 0x179c23583c70d79 0x138c17687aa878f)) (q (w 0x27644c085350d7a 0x1e4c2f086a90d56 0x2a72295c549005a 0x13641e780950066) (w 0x81c33587a70a56 0x2474235820303d6 0x3342f382a1054a 0x1c840a081d50f52))) (q (q (w 0xce016879302aa 0x94c57a834b0521 0xb84019830305c6 0x5540a887210ed2) (w 0x1e8c01687930282 0x199c5978af48067 0x138c28e87a48697 0xa44fc856f11a6)) (q (w 0xa4414a87ab04ae 0x19ac1a581a51616 0x1e4c2f285e103d6 0x23be3d487a3005a) (w 0x17543d584e311d1 0x1e9c2a483c70a6a 0x278c4c088c111de 0x1aa435586ad13b2)))) (q (q (q (w 0x179c2f088f309b6 0x1ea4066802d0f26 0x146a474c03303aa 0x1e9428f81af15e6) (w 0x23be2f288d30b5a 0x99c58580270525 0x69433382929247 0x23a401a4935804e)) (q (w 0x1e9a474c79f003a 0x11ac0f584db0a56 0x23a415082a5123a 0x1ea401a81d50066) (w 0x1e7c01687930bce 0x14ac26d4033803a 0x1e7c2f381d508d6 0xb7c1f34035803a))) (q (q (w 0x1e4c13b891d078e 0x1e9c01a81c3005a 0x76019801d0f3e 0x1e641ea882f0f99) (w 0x13c44d78059048a 0x26642a0837d0416 0x9dc0e1891d120a 0x1e4c2f3801d03da)) (q (w 0x76019879f005a 0x206c4d780210cd5 0x24142a0820b09e2 0xd6016879303da) (w 0x7b401a89cb1239 0x70e019802d0f26 0x1e6419583e30375 0x164122851b0e42))))) (q (q (q (q (w 0x8ec27881cb049a 0x70c0d08b0b046a 0x179c0f68035050a 0xcc3cf802d0f26) (w 0x106c3b6401d803a 0x1c042d685af0ada 0x276446086e70daa 0x26fc29085350d96)) (q (w 0x17843d0878d0f2a 0x1eac3d385490bca 0xa54500866a806b 0x17942f089328377) (w 0x14b44ad87a48387 0x243c3d4829909e6 0x247416f82c70512 0x82e01687930542))) (q (q (w 0x1343ce84010bd5 0xb5c3b4804f01ee 0x262433886090bee 0x88c1d0850f06ba) (w 0x1074121821f0436 0x1754498855f0aba 0x278c4c085fd0ae2 0x1bcc37c86fb116e)) (q (w 0x7cc2d7800b0de2 0xdf43d689f90cd6 0x13c42a085450a8e 0x1e343ca85050a42) (w 0x1e4c2f285e10f42 0x36c3d581f7005a 0x15043d289050f22 0x278c2b784e30a5a)))) (q (q (q (w 0x27e447985b10de2 0xb2c12b82890416 0xa642f285e1058e 0x243c3d587a9054e) (w 0x1e4c150891d05be 0x17dc588404d805a 0x1eb42c385890066 0x16cc29d85270f3e)) (q (w 0x1e843c687950b62 0x1ea43a282990bca 0x1e4c0f388f303ee 0x1da2027c2a7005a) (w 0x12a41be879d01be 0xcc29b849b093a 0x17843cf87ad0a92 0x27643d4802d0f26))) (q (q (w 0x7ac3d3804f0de2 0x247402681d503ce 0x13601687930542 0x2922027c5e71569) (w 0x113c229899706d2 0x7ce254879e81bf 0x52105c1650ed2 0xa94026421b88c2)) (q (w 0x87e003866a809b 0x88e01180210529 0xa4414980270cd5 0x1524347423b809a) (w 0x9de29087a8848b 0x244216bc1a50cd5 0x15bc4f1870103e6 0x17942f0853909c6))))))))) (q (q (q (q (q (q (q (q (w 0x27e43d6802d0f26 0x14720f9c7690f56 0x1e9402682950566 0x1c044f1856f137e) (w 0x1e9c27985490bae 0x1ea433382d703e6 0xb8416f87ad13f2 0x95c13382c30f56)) (q (w 0x17942f087a30476 0x7ce167802d0f26 0xace2c185210bd9 0x152435e84210ed9) (w 0x1c0446987ad0bc2 0x1ba44f185fd0de2 0x1e9c4df856f0386 0x17843d0878d0f2a))) (q (q (w 0x7cc48787ab0bca 0x8ec12b802d0f26 0x15020e1c2770f52 0x1e7a1aec285041a) (w 0xd7418188f312d2 0x1b644a388c111a6 0x13c402685e70dbe 0x1e4c0f9890f0a0a)) (q (w 0x1eb40e187a9005a 0xf9e1218720878f 0x151c3c8820b0abe 0xc0c2a088ff0066) (w 0xd740f9821f009a 0x13c40e187ad078e 0x1e4c0f9890f0a0a 0xce13b87a9005a)))) (q (q (q (w 0x6bc14a80290a39 0x19ac01987a5009a 0x2f447988ee8387 0x6bc14a820b809a) (w 0x15bc4f186f10cd6 0xb1c12b81c309c6 0x178401987a50f52 0x243c3d5804d0bca)) (q (w 0x27e4016879303e6 0x1e4c0f9890f0f56 0xb5c48e4033805a 0x6bc29641c385ba) (w 0x27e401a87a503e7 0x199c54884f30f5a 0xb143d481d50f46 0x19ac13387ab0066))) (q (q (w 0xd601687930476 0x1343d188c90375 0xd40d2821f04c2 0xb43c9823b0cd6) (w 0x1bc44f184d28377 0x127410587690f3a 0xa543cf849b0952 0x1eb44fc8141003a)) (q (w 0xb043d4804d0606 0x19ac0d282670f56 0x7c401687930476 0xd40c480330376) (w 0x1bc44ba821a803b 0x27e459b820b0f3a 0x1d140c481f10f56 0x25f43cc826709e2))))) (q (q (q (q (w 0x1e6c154803311e6 0x1ea40dd87910192 0x1e943d182e30e42 0x740e580290a36) (w 0x69402682950156 0x1e4c11d866b006a 0x69c333401d805a 0x2442019c293052a)) (q (w 0x70a01ac5b7158a 0x25cc2ec404d85be 0xf3c1e041bb8912 0xa9402682908387) (w 0x13616f82dd123a 0x12a401ac5950069 0x99c3d580850f3e 0x1da4167801d009a))) (q (q (w 0x22c2026c7ad05c2 0xcd404c420b8496 0x87e2c481808133 0x16e43d5801f0f4d) (w 0x7b4105423b8b6e 0x12f422f85ac8417 0x1a042b742779406 0x91c14842d78b6e)) (q (w 0x26d40e78033048f 0xf1e0d385170a3a 0x1d22295c0c30e91 0x1a9a29cc75d000a) (w 0x5da2f6c887000a 0x19342c94609800a 0x143df4681854a 0xb43f146df908e)))) (q (q (q (w 0x3843bd47e38002 0xa42417c1290cfe 0x774512484782ea 0x213a458c02d0b8e) (w 0x16fc40848e980c2 0x144ac48ef8b86 0x19e40a98008920b 0x54c0a8871c9267)) (q (w 0x1e4c058880482a7 0x52c399493f8e9a 0x185c33f41498292 0x241230bc02d0452) (w 0x14336490590ee 0xdf429b4945910a 0x259612b8af492b7 0x189230bc05d0c2d))) (q (q (w 0x37c24a494d929a 0x235a06fc40f074e 0x4621d3c7cd00d2 0xb41c14119805a) (w 0x25ce2de88808707 0x1a044bbc1eb121d 0x248c4bcc2f50542 0x16e443d88bf12b2)) (q (w 0x202444085b710fe 0x8409c497392e6 0xbdc47f497d8276 0x88a4c8c1ed058e) (w 0x30c4be813f05fe 0xa4c49b8296827f 0x24d414a49378186 0xece1d98552926b)))))) (q (q (q (q (q (w 0x12d24bec0691391 0x266608a811100a6 0x724d2c69909f1 0x152438b49ab85de) (w 0xb1c1448234935f 0xc4c190827c9373 0x99c2bd4315862a 0xf661ec878e937f)) (q (w 0x4a24e6c1970a59 0x277607789cf80ba 0xfda30bc1dd0c2d 0xbb413381c9080e) (w 0x27a610b802d100a 0x141448d808511b1 0x20fc349894093db 0x157455983cf13df))) (q (q (w 0x164a4fec8550a42 0x217a502c96115ee 0x27a44f686d513fa 0xdf443185b90a5e) (w 0x1394430850509c6 0x14c429f885c93db 0x14c61be84e30a8e 0xf5441f83591545)) (q (w 0xd6642f881f079e 0x16dc47ac8f50b5d 0x2e405b845893fb 0x20141338a04816f) (w 0x218c2db85bd10c2 0x3d44718138940b 0x160c2c48b32940f 0x17642ed81ff1447)))) (q (q (q (w 0x2896011894083ff 0x20140f68235046e 0x1992513c8630b7a 0xe4c4294a2b894a) (w 0x7b41ae4a338a7e 0x289e2de8a27100a 0x158c2af83db0401 0x187630e81388403)) (q (w 0x2e414a8a250279 0x2504154834a944b 0xd2e42c854103d6 0xd42ec85870809) (w 0x93c11387ea880b 0x59c5018303036e 0xa64139842b08c6 0xb3c2e885af0716))) (q (q (w 0x1ec40ea809d080a 0x1cbc2a0849d11fa 0xf8c2a3853110a6 0x157c1ee83db06b2) (w 0x1f0442b881d0ac6 0x2154290885d09c6 0x17a431f85fd10c6 0x2aec4c087190d46)) (q (w 0x141448d87151182 0x2a9204ec85f010a 0x160c598440587b6 0x16cc2d7846308ce) (w 0xb8415c88048ba3 0x58c501830304da 0xe2c0ea842b08ce 0x15742a385cf0a82))))) (q (q (q (q (w 0x1294429877906b2 0x1f040ff849d0952 0x1894300885d09c6 0xa6411e8abb1302) (w 0x17f420285d10372 0x21438a88c10bd2 0x217c290885510c6 0x207442b85051236)) (q (w 0x119c3324359813a 0x604511838b08c6 0x6e41ac827303fa 0x230404e84050ba2) (w 0x20742f487150bfa 0x141448d87c110ae 0x2154042885f0a42 0x289c431409d90c6))) (q (q (w 0x138c04e8a0506b3 0x23fa04ec85d0a0a 0x4f247ec1ed06ba 0x1cc511c15f11c6) (w 0xf541f1883f0e5e 0x202039c8550ac6 0x2892513c5811552 0xa642158a3782ba)) (q (w 0x141448d85af11a6 0x281c3bc4a398a42 0x281e24e84a910a6 0x10ac50384130ba9) (w 0x90c397815f016e 0x26042fe894700e6 0x28e437986f90df6 0x1fac4d58855144e)))) (q (q (q (w 0x148440f886311fa 0xb440285e70bc2 0x138c42e885f013a 0x2de1338804813b) (w 0xb3c209c2a70605 0x10ac26881670f9e 0x11a41f1872f0b66 0x28ee11e8855010a)) (q (w 0x8dc1e481d512b5 0x1bc4a0495b80ea 0x864287832b0796 0x256c3f589ed0a6e) (w 0x20fc397855f047a 0xf8c2fe88f10d9a 0x11a42f483cf07aa 0x16e42a4808510aa))) (q (q (w 0x274282891b10c6 0x16ba29bc85f0a42 0x141448d89ed944e 0x1b64460802d100a) (w 0x218c2a485210abe 0x19844844a3f90be 0xa64521ca751616 0x2012522c02d100a)) (q (w 0x1cba4f6c02d13da 0xf8c523c83f12b6 0x17f42ae8ab3079e 0x27b437886f913b2) (w 0x14845228a3f047a 0x27a442f85490fd6 0x14dc2f0885510c6 0x27429784e510c2))))))) (q (q (q (q (q (q (w 0x27628284e31236 0x19c2021c04303c9 0xa120f2c4a7094a 0x8aa29bc1f703aa) (w 0x290a021c2270086 0x129c51549e985da 0x28fe13187c29457 0x1654521c9e910c1)) (q (w 0x8e40128940948b 0x216c27181ab0a3a 0x1ae41864a49813a 0x108c2c18b2a949f) (w 0x175c2af83630742 0x16e42a485fb0f9e 0x160c2c489d686c7 0x14b40c483c694a3))) (q (q (w 0x440cf4a558356 0x2caa008c2270452 0x28ac527419f87ba 0x440eb85f6949f) (w 0x296e53f822694b3 0x6ac296824b1491 0x297e04e885b09c6 0x298e2e883db0ac9)) (q (w 0x21443185bd11b1 0x298c2a585d094cb 0x16a62d484d894c7 0xb4c2fb4a679456) (w 0x1cbc127895a94d3 0x2b1a4adc3e3107e 0x75c2a08a510a8e 0x28ac317801103aa)))) (q (q (q (w 0x1ae435d85270a52 0x1f0442e84e714c6 0x1bc408c863f09c6 0x21542de8a650daa) (w 0x217c40e8857013a 0x297c3f58863010a 0x77452d855e94f7 0x297c3f58a7b0a92)) (q (w 0x216c27181190c7e 0x218c42f8085013a 0x159252dca650daa 0x175c51585ab07ba) (w 0x16f4169854d0bb6 0x206c123851c8acb 0x91c14a4a7b8356 0x24c42fb42478a3a))) (q (q (w 0x7542a085470d62 0x1fac1238197044e 0x159408c863f14f6 0x217427386b90d76) (w 0x207c3e08857103a 0x21404e885b09c6 0x1b5442f886310aa 0x296c14c8a650e02)) (q (w 0x6045158ac68acb 0xf7416985290b56 0x17ec1b186b10abe 0x1c0452d85650a92) (w 0x20742de8a650daa 0x21404e87c110ae 0xd8e42f886310aa 0x23642b2c5b71485))))) (q (q (q (q (w 0xd8c4028863010a 0x152c3324a5b89c6 0x16c42db8463158e 0x28ac4f48a2710c2) (w 0x149c40e885710c6 0x296c36a86f114c6 0x215c40e84e70d72 0x2154042809d09c6)) (q (w 0xd8c402885f10c6 0x14541a8894094b7 0x157c1ea851f107e 0x152446c86d50bf6) (w 0x27442d84e30b72 0x217c4318855010a 0x138c40f824694c7 0x29fe14c809d10b6))) (q (q (w 0x10e11385370085 0x10c31f85650bd1 0x1fac31b8a7f032e 0x139c52d88fd0d76) (w 0xd8c4028a6310ba 0x21404e84e3103e 0x443f5404390c6 0x72c1428a4903aa)) (q (w 0x145c29681890366 0x1aec317885b09c6 0x2740218595061a 0x164c147845886c7) (w 0x89c0ea8285031e 0x65c0d581af0fd6 0x27442d84e306c6 0xd8e021859510c2)))) (q (q (q (w 0x145c29681cf048d 0x118c2c385b4848f 0x158c20283dd0cca 0x13642aa85d48a6f) (w 0x149c2d285a11456 0x23044a386d50a6e 0x18f432086391302 0x215c40e83630c76)) (q (w 0x217c4318855010a 0x165418686b90bba 0x4229bc09d0086 0x292440287eb03ba) (w 0x6cc0e581cf080e 0x138c28b852d0316 0x1aec317886110b6 0x2740218595061a))) (q (q (w 0x272c19f456590ba 0x201419fcaa914ea 0x1fac11381d503ba 0x138c2b281970356) (w 0x1654430809d10b6 0x17522b2c85d0086 0xf742d085a59456 0x260436a85fb0abe)) (q (w 0x15242b2863b0c72 0x215442b881d10ba 0x1ae42ee885f10c6 0x2740218595061a) (w 0x20fc2918a328acb 0x1e6c2a385311456 0x1cc2af83dd07aa 0x169c4d386d50ac6)))))) (q (q (q (q (q (w 0x14dc402863b0c72 0x1ae42b28a4506c6 0x20740218595061a 0x215404e84e310ae) (w 0x2012021c85f10c6 0x236453285b71486 0xd8e431808509c6 0xa140c481f31281)) (q (w 0xae40ea81dd10ba 0x95c133880505a2 0x8fc2fb826b0b26 0x292435d87eb0482) (w 0x17742ca8861061a 0x216c27187c110ae 0x8f442f8863013a 0x7ce1b186530086))) (q (q (w 0x25021b1c4050ba1 0x147c28b85150056 0x215c40e83630a63 0x215404e885b09c6) (w 0x1bc436a885f10c6 0x28ec431436383e6 0x59c209453790be 0x23842eb842b059e)) (q (w 0x8fc1218a510e5e 0x14dc2948a5f0fd6 0x215c1b185b90a92 0x218c042809d0f82) (w 0x1bc4021823d10be 0x28aa1b1c1f30e02 0x155c2ec85b508ce 0x99c40286b105a2)))) (q (q (q (w 0x29442fb826b0b26 0x1aec3f58241047e 0x21841868a490d72 0x20741b185dd0b2a) (w 0x27427187c110ae 0x8f442f886310aa 0x7cc38086f10086 0x138c40f8a7a86c7)) (q (w 0x2741b1829910b6 0x28ac23385ac8827 0x1ac40ff85570a6f 0x16dc2eb41ff8b7a) (w 0x27a41a588610a8e 0xa6c3aa81ff100a 0x8fc52885f704e6 0x1ae435d84130fd6))) (q (q (w 0x215c40e885d09ce 0x215404e84e30f82 0x1c04378885f10c6 0xd8c0dc829903e6) (w 0xf3c4ad41ff8086 0x152442a846915ba 0x16e42f486cd10be 0x19721a5c08510c6)) (q (w 0x2b1c2eb8a2b03fa 0x7f60dc85270b56 0x294456384d10b59 0x11a41a587eb047e) (w 0x7fc2dc854903fa 0x2743e08857103a 0x217c4318855010a 0x7cc38086f10daa))))) (q (q (q (q (w 0x7f602183630372 0x217418181790a81 0x1d542a3854902ce 0x9cc14d85930bae) (w 0x90c2fb872f04d6 0x292435d87eb047e 0x16542d18861061a 0xa640dc81fd0bba)) (q (w 0x8f40f9870106c6 0x215c431885f0086 0x10e04e84e30f82 0x238c3e182a10065) (w 0x21642a081eb078e 0x201404e885b09c6 0x10c3f589ab005a 0x27b4461807282f3))) (q (q (w 0x1fac4d585e509c6 0x118c33241f38086 0x23042b085b107b6 0x175438487070bfa) (w 0x151c0f985271456 0x23f442a8a2702f2 0x138c40f8857103a 0xb440285e50bc2)) (q (w 0x139c35c885d0086 0xa9c51241f3813a 0x1c1c46085b10856 0x1cbc0af8a070baa) (w 0x17942f081f30486 0x5e42a389ab10c6 0x23f43f58a2710aa 0x207c016880510ba)))) (q (q (q (w 0x17520f9c4e30086 0x1b644c088c10a6e 0x215c40e80730dae 0x1ae443185e50bc2) (w 0x151c4d5809d09ce 0x1fac513885502f2 0xb4402885d11fa 0x1ce2718043103e)) (q (w 0x1ca0bcc1af1281 0x138c04e885b0a62 0x2e416f803280e7 0xa6c0af87550606) (w 0x8fc12185f70e5e 0xa64039823d0482 0x1aec3f589ab03e6 0x215c42e84e711fa))) (q (q (w 0x138c40f87c110b2 0xb4402809d10b6 0xa9c51b40738086 0x1de40798b3483e7) (w 0x136c1ea8151107e 0x1c2c2fe89470ac2 0x57c50385d50e12 0x1d5421589d10e5e)) (q (w 0x289c3f589ab03e6 0x216c271885914aa 0x20142f385e1013a 0x1cc2a48043005a) (w 0x16b20fec85510c6 0x251c46084d90ab6 0x281c2ea870b0e0e 0x7cc397842b02be)))))))) (q (q (q (q (q (w 0x289c3f589ab0486 0x152442a81fd14aa 0x216c271885900e6 0x179c2f285e1013a) (w 0x218c021802d100a 0x94494407390be 0x14b40e789b30522 0x73e35281ab0a3a)) (q (w 0x147c284851710b5 0x3dc55c41fd832e 0x20140ea833e83ff 0x16e403989af0a6a) (w 0x18a4008433f8a92 0x7fc3bc43638be2 0x126c24e84a910a6 0x104e03a872e83ff))) (q (q (w 0x13461e783e30796 0x20fc397807506a9 0x14261e783d507c6 0x5ea298c0f70ef1) (w 0x20fc397835500de 0xd561e783d507c6 0x246c2ca84ed10c1 0x8ac02c83ca8a6f)) (q (w 0x277a2b2c1970a26 0x144c34245a380de 0x142c00b850c8b4f 0x1b1c37840178a42) (w 0x16d60d583908b57 0x14d22e8c81f039d 0x134441f46378d9a 0x158c28583d50656)))) (q (q (q (w 0x148403985fd11e2 0x16e41ac885c89a3 0x13442f4435990c6 0x137231ec855010a) (w 0x174442d465d893a 0x8da1acc3590c7a 0x1d603a868d0b4e 0x16d411bc4630ded)) (q (w 0x1f0440e82591406 0x1b942b78855103e 0x16dc04080851576 0x169e039886110c6) (w 0x169a2dac1ed11fd 0x158c2b08b0f0a4e 0x17a438a85fd1182 0x21403a883f07aa))) (q (q (w 0x21842db808110aa 0x2014431835909da 0xa4203ac81f0b6a 0x96450181ab046e) (w 0x2c3c2b7852704ae 0x1b9446085630ac2 0x17a455d87150bfa 0x201403a872f07c6)) (q (w 0x218404085b70b6a 0x207c3e0881d09da 0x218c42a808500e6 0x1b34523407586b2) (w 0x17a41e783d507c6 0x21742dc85490f1e 0x218c42a808500ea 0x118c25284d880eb))))) (q (q (q (w 0x251c2b18561097a 0x16dc2f487190bfa 0x1f0440e84ed10c2 0xf8c1ac8863010a) (w 0x9ac42a824f0e5e 0x1d412582490f86 0x169e2dc878e846f 0x1cbc1f1823710ba)) (q (w 0x21540428075049e 0x9943e1407590c6 0xbdc1258249058e 0x22dc2868197046a) (w 0x7b428485630daa 0x4642dd880510a6 0x13c429084d10c7a 0xd6403a885b0d66))) (q (q (w 0x218c42a808500e6 0xf8c209883e80eb 0x276436a85fb07aa 0x8d411c81d50a6a) (w 0xa4211bc54900e6 0xbf41258249147e 0x218429b885d046e 0x246c2ca81ab039e)) (q (w 0x215440f80750bba 0x7a450b407590c6 0x95c0d58291046a 0x20455d86e50ade) (w 0x16f42e884ed10c2 0x207c42c85b5100a 0x8f4431808500e6 0x23780ea)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,95663820357678),(1,14647012050793696149510),(2,1026919682631073927),(4,9664774160),(8,747804643539526401888490962984),(10,12618090910408166268950),(11,886453928530014516856886771752),(14,10603716638),(15,1094503917570736158),(22,516155),(25,8523422685585539956886),(26,4612203984067756539964),(28,73450951463264431780536494),(32,12618090910408166268998),(33,117654388654142),(34,133055538471123),(38,103916399476766),(39,12986944727637142274073),(42,66498447071048940483936400),(43,35062427851540349812211737),(50,534854176828931903333271257224),(53,118208171483279),(57,14362107990),(58,7895994655610656768048),(60,73147945028897312072712335),(62,8412566580757278351528),(63,62871780463815627778539664),(64,133055269216342),(66,95),(76,255945292865768859775895459248123421357263391098945570),(78,117654657196118),(81,130870721258093759498108954),(84,116560246309013),(89,1040456873416532166),(90,1058459725644046478),(91,1094492369208393786),(93,1089973376754548886),(95,783714855579664412),(98,118209916428351),(103,8634058129426230091926),(108,65288783476248604570755208),(110,123615100178952994481725446),(111,8966144560948835467414),(116,122407096840658888262115334),(118,240188176272891670371462545434),(130,102816283861146),(135,8523179475807733686318),(137,86441553689108172293513230),(140,1909594969401442363),(143,12349390871),(145,106664977359007),(152,11142585555746422120490),(153,873794545648853134),(154,1040445877024710791),(155,292188911957478237300654211104),(159,10671571079),(164,79167052046361),(169,684626314707345437),(171,114852565098911132782780476),(173,118209446797447),(176,127558852821063),(181,1097763),(185,194621209395299),(186,13020487814),(187,13020520582),(188,127007955673174),(189,1859718),(191,1393957206962846245367628086171025980195725326),(192,14905419600110310195234),(193,13020504198),(194,13020536966),(195,13020602502),(202,107214464712872),(206,127558852329543),(207,18943791104790258640237320400450191426),(209,70730536080009972552138919),(214,71032915212461105579409543),(216,1035923583082487942),(221,517286691759710440200607293248786412306458),(223,127243279689435022388150280),(225,12323366345242449592334),(228,1053945129290055854),(230,109413823348873),(231,127008761200815),(232,70427603630808318149271692),(233,927820695659610193),(236,252559716766156402435941285894),(239,106664977285279),(240,12986944728738264907808),(241,2028392006581302911773276692037642),(242,123315045737123898500644930),(247,102266259734699),(248,128654538801323),(249,117658415734870),(250,128655344124075),(252,309517654397539365418002808861),(254,8338892157064963604519),(255,581896503633272400235494875222),(256,33615797792288566055551687413644021402669643268130),(261,1058472918575866025),(269,12618090910408098652182),(271,122106119994072108970082338),(273,12349202567),(283,581901641826206132398675640382),(285,1040418383730794526),(290,2535588437306359771240219344781360),(291,127008761200806),(302,480499473612556158816159750003381940535325),(303,34458075464564892649193490),(308,133053390684339),(312,2535581007247054731934273276076046),(314,118209849475225),(315,4192710258115683596989374758854188121261932578),(318,133605831114962),(319,113256207884305),(320,16443408569),(321,127008760471623),(322,129207784276138),(340,11342651527),(341,1040456873416392902),(342,511805285276632730240560650473318637961282),(344,8412557564211637756058),(345,309519770608105091761118347302),(346,12987449133546267705432),(363,309520677413186298723403530290),(364,8412589098755616546991),(365,127008023134343),(369,1026923531391606929),(373,133603012288678),(374,133605830910137),(376,106389641527147771350720529),(377,916112505662633731796509712434),(381,1089997561312190569),(388,896308694488260742),(390,194621209362531),(394,1990851),(395,810743601982406702),(396,88308497380286212948836932716116134118856325104943138),(397,14794739153262386675778),(406,8707921672960638042284),(409,8966171561103640043687),(411,14020088513050138345557),(413,12027664488512367419398),(414,279805884528897659532103385105),(415,7342833983693201965984685008535599),(416,129207784546474),(418,279807093454717274161278091281),(421,911188552902281174371827105854),(426,581900433085029596142211088465),(427,8486470663288824971407),(430,129207784317098),(433,411078048925834402188981232981037143097378),(434,8377150211930747717907568852140119),(435,68916852324294334302339214),(437,927828394320977935),(438,4381532844222440085561630317002896),(439,95667176079409),(440,15638077608),(442,15638143144),(445,7969930299079226622057),(447,34156139369260888915304480),(449,36876591353218939564212250),(450,1094495120471548054),(451,309520072249178594676352221213),(452,13614228608335196471334),(453,36876517651834679495163966),(454,118208238706830),(456,7158165459699510853777),(458,119860593524939),(459,8634067138824709456076),(460,128657491853515),(461,34760565381074805980643366),(467,18777313066954026511164838425565323286),(468,13577312602188029493265),(469,8486529193589360418918),(470,8523422700980246069390),(472,129207784677578),(473,15906209933),(475,10671546464),(476,702630268863225915),(477,6368986137433000385474047752159274),(478,1967626492089843292043600120201238),(481,6420183078717662928942),(483,8523422707026218025129),(486,1072111689110117393406265516074),(488,13577366650333038239821),(492,20771662180298961391694178605603356689),(495,2393542236974530736983432948293646),(496,20771479616320842147974504603294384145),(498,91277847263391892245962790),(499,5829819707764255350814),(501,14027440272),(502,113809185431582),(503,2474746153907446767222890132922390),(505,101166882226237),(507,8966153550553823953064),(508,13208891138769618264102),(510,309520072839564486373655674928),(513,12470404365078758055954),(514,13577366650333038387277),(515,8966171564952333484201),(516,34155733468823776722681870),(520,10201276503),(522,133055538430163),(523,133055538446547),(524,11419263988320841725134915083391716499481916866589),(527,52177148344206597112451215731802472507),(532,968391031765778567),(533,14362542169),(535,8929260061855977750662),(540,133605830836374),(548,7895927124159992872990),(550,71032730817082912136446126),(555,136126905203972540194209550650157849239558),(556,10067427414),(564,309520677302469803284835729470),(567,127005405601835),(568,15638143153),(570,14564376728),(571,2535581007247682065363910395166737),(577,3813816732415768103091356063246359810049040406),(579,986391685037899933),(583,981863889644167215),(593,12765709898993713274909),(599,2028478672963555933725056765018140),(601,8412710713539151020189),(603,14832844956),(604,106389641527148872540094481),(606,309519165997612314212440637474),(607,100949106403997718168330257),(608,302093037066712479041694851134),(610,85770228736031),(611,103367400792108542938767439),(614,13087531094),(617,7505036313164029066113550463688767),(624,279805582297433748676091838481),(627,194620672491619),(628,1876102),(629,10551947470165694996502),(631,309520375071023889232731373602),(632,16242229475),(633,16242262243),(636,103372086783084842814472214),(639,125908511481958),(641,16443482301),(645,13208400243661388660806),(648,7600896314770914394139),(657,12765561280205473407007),(658,126452159619177),(661,87421376192536),(662,127008760987814),(664,8080637777419780669468),(667,1058470721364090966),(668,810742502202212376),(669,13872460498570215497753),(670,133605831155925),(680,15906717900),(681,15906472108),(690,6125859697215169354720878369570863),(693,63145348290970495287153816260730904605),(697,14631010397),(702,13577744959299411337264),(709,309522188459726303324369780816),(710,1855545176132223056),(711,16443654356),(712,16443654324),(713,133605830852786),(721,1040445877024596103),(722,67299874911782640039490716139254251586),(723,309520677302469797786337919024),(724,63145469517485875394733030925138624592),(725,13909394530112350470186),(730,1058452577610760367),(751,837756402579406875),(753,8929260061855977750671),(756,1909593320134000702),(757,14351864145614343323654),(758,1053941280395296874),(759,106390084249006641569333277),(760,14315123789751604543522),(761,14942159955973048975366),(762,15089733908562725388294),(763,15089887040847405711394),(764,1094495120404332698),(765,13577366650333239574576),(766,3481969),(767,302093036476403157883570077728),(768,3547451),(769,104575551798932480008347677),(771,963879732268695703),(772,8412589094906856038568),(773,3547409),(775,3514653),(776,3383583),(778,304559849242337851056201089046),(779,264946673646399610962649014289),(780,3514655),(781,302093036365578545264599416846),(782,7158183480144327598234),(783,14794739135668052885538),(784,1842006886103498782),(785,14499591248083033849922),(786,1945622117152964670),(787,8486470663288824971398),(788,3186983),(789,8966153550553823977646),(791,3350823),(792,1022418832051265708),(793,302093037177474011576182390846),(794,101716503920686),(795,15680281961188467425322),(796,3383599),(799,3481903),(801,3547439),(802,16242221173),(803,1089970077414260853),(804,13020487831),(806,124806650757288),(809,3383611),(810,12322934001327489499150),(813,302093036365578560659641483306),(814,106390084249006641771053088),(815,532377691032703401500782886926),(816,14161338519),(817,1097795),(818,14942313105852063088706),(819,1026923531391565992),(820,1097829),(821,10604298270),(822,15436136550),(823,16241442930),(824,15052993570294320398402),(825,1097840),(826,16241303664),(828,10470080540),(829,113809185431598),(830,94905288935628472513347613),(831,10551947470165694996494),(832,1094476426357653676),(835,3481935),(836,3514703),(837,3187027),(839,2353044274388768789416092602089520),(840,7018015808646214971198820642381839),(841,114363102478471),(842,2332717293200714834256562932154390),(843,1040455773166624934),(844,3514711),(845,15200554017583746711632),(846,104579573324250187450507290),(848,2535603292586240841438117734096913),(849,3514715),(851,15704572010),(856,1711436585125765173),(857,15705358563),(859,94905289007684416478355482),(862,14020088509202183315548),(863,13872514558261908537400),(864,13208620922791976034402),(865,1089970077414260850),(868,3449191),(870,3481963),(873,247614002861602096447494873094),(877,454667425350373421740721181635997675683870),(878,287236245069065002984273494086),(879,927840490828922958),(881,69521204589670402503540930),(882,3416435),(883,3449203),(886,8412683685340961161351),(887,27808651491856696322809878),(890,1040450275608510671),(894,292183168932524154519998906393),(895,279805582297442751477300068377),(897,309521886338996906153726410832),(898,133056142303399),(903,1094498968963571890),(904,1058470170803519662),(905,133051511119902),(906,1891578921624518718),(907,13355929156955920621615),(908,1927607718643482686),(909,851272699154243614),(914,35666890738839013051064345),(917,1026919683100868776),(932,10201645080),(950,284383374490721734512147088713562060227569061898690594),(954,15772180667),(967,2535603293493525560509543353925680),(984,12765709902292852490266),(986,12483346490),(988,133605831188693),(989,118211594018951),(991,13825523790),(993,963869287847886934),(995,14630830170),(997,1089973376754548902),(998,12987016787981905813536),(999,14020088508102268911676),(1001,123615100291544634567647238),(1002,13872514558261908537432),(1004,4612203984067488104504),(1006,936862533154881671),(1008,98967590600828),(1009,102266259095598),(1030,837768498281513018),(1037,127005942472854),(1041,707150362641645626),(1045,127005942292615),(1047,5801308935653081399160779732934670),(1050,972895727079514247),(1059,106664977383558),(1107,1099011914909573335),(1108,783705507583754289),(1109,12322934001327489499206),(1110,1612353544764842051),(1111,1612353544764842019),(1112,32644945066126123295170586),(1113,1026919682966675591),(1114,1612345848116297798),(1115,3383655),(1116,126451421356128),(1117,126454038577241),(1118,10201464921),(1119,98414680301664),(1120,3449209),(1122,119311240405144),(1123,1094503917638443206),(1124,8412589094907325849775),(1125,240186966941153587736965496854),(1126,35062427851554094177517600),(1127,292185284921751462283242307616),(1128,292188911699210306170766426144),(1129,1693417239149863000),(1130,2892063),(1131,106691171848117653227094030),(1132,1860053724232925246),(1133,309519165923766777377276010522),(1134,1094495120471548039),(1135,284755528881373902945917337626),(1136,36876591452316825010290744),(1137,10671546454),(1138,302093036476403155684546822176),(1139,5829873742162616893457),(1140,8929151935873978343439),(1141,2892091),(1142,1035907085978312785),(1143,128655343706227),(1144,3481959),(1145,86871619870750),(1146,36876591452322322971082808),(1147,1058466873409683663),(1148,777463220266303735857462722591),(1149,972895730972352647),(1150,1058470170266656943),(1151,106664440488106),(1152,972895730301157543),(1153,1661895340628623422),(1154,98967590600800),(1155,3547423),(1156,133603213639830),(1157,101166815060103),(1158,3023151),(1159,133603280773290),(1160,1711436585595797564),(1161,2474746160557867170391029432647762),(1162,12348448791),(1163,106389641527148872540037137),(1164,56831352566439494956843066013801676870),(1165,15436791927),(1166,810742502202261534),(1167,968389382431170695),(1168,117659422089262),(1169,133603213639815),(1170,91277847263391892245962766),(1171,129203220439070),(1172,13020586118),(1173,118208171557006),(1174,1094498968695120022),(1175,133602609111139),(1176,1657386792527454249),(1177,702640715700379681),(1178,8412557571908487528583),(1179,11946680455),(1180,7490080713748104462364),(1181,968388282986668167),(1182,15975632503058324643854),(1183,7896044219949998620695),(1184,14362394710),(1185,1097852),(1186,1035926881885814886),(1187,3514721),(1188,113812541137055),(1189,3383643),(1190,302093036365578554061766344742),(1191,119859250683962),(1192,2842939),(1193,3416379),(1194,2580767),(1195,115154685747236362636640282),(1196,1097824),(1198,927820696397815889),(1199,1040449725382910154),(1200,133605830893746),(1201,2170458015767001613512579800506382),(1202,1035929081043288115),(1203,133054732345422),(1204,871558452566413900990726783006),(1205,14765744323),(1206,309517654397566396361548759069),(1207,94907281323600021660590106),(1208,3449175),(1209,1007712),(1210,3383639),(1211,1094503914685292717),(1212,1094503914618167474),(1213,87421443276936),(1214,232756605441688001758707834902),(1215,968390482211700934),(1216,3416445),(1217,14362271840),(1218,98967925784622),(1219,8966086009753686999195),(1220,14315123807345938333762),(1221,117658348347422),(1222,1040450275608019079),(1223,13023680565607273906190),(1224,1058452577610776751),(1225,14429634694),(1226,842260551895662682),(1227,14430003350),(1228,539805937133561809179447034001),(1229,2535581007247682056356711945732113),(1230,1094504467595583658),(1231,12986944727638753280032),(1232,3383631),(1233,14429708422),(1234,129666223359703027364331542),(1235,3416411),(1236,702645111263797276),(1237,10603716655),(1238,127558852591791),(1239,109412398870107956040917039),(1240,8929260079443331440723),(1242,15503745190),(1243,13208400243661388431398),(1244,6936818046561747853482),(1245,981868288160776281),(1246,11678040110),(1247,134156727763131),(1248,240186966904296145429062623246),(1249,34155954870293303012827153),(1250,981870487116439579),(1251,16309330130),(1252,232747236229651964539936358414),(1253,12550840490),(1254,127008760987687),(1255,708130114515606412944642097169),(1256,34156139337734039571472401),(1257,129206173802669),(1258,7600761199081552486428),(1259,282281160255261575416230772770),(1260,3383659),(1261,37783175123059703584325706),(1262,5801001906877113450976767297970193),(1263,1040445877024571527),(1264,37783285731457754703839264),(1265,3383667),(1266,3039601),(1267,1855547924642725944),(1268,16309305531),(1269,8929206034602898145415),(1271,963884683023269966),(1272,2028448957264014187361744988487686),(1273,1089999761073676394),(1274,133050571595792),(1275,14020376745076497219692),(1276,86869271273502),(1277,15385147569556775780426),(1278,309520677413186296524111855672),(1279,121510196510876),(1280,96768768532615),(1281,2535581007851665260734022372622370),(1282,8486520205081601597526),(1284,932333094467453063),(1285,114852565098911132447154205),(1286,129207783759915),(1287,1058466322848465038),(1288,12507342870528068485154),(1289,1657386792527913008),(1290,13577312602189237444625),(1291,1026922431678636204),(1292,15638143161),(1293,1035941172315086919),(1294,13577312602189237452817),(1295,91278068624314179288088593),(1296,8043492053604476100638),(1297,87420906356822),(1299,1017931176080220246),(1300,3416427),(1301,122408351372412926619615298),(1302,115459191160925),(1303,103916198338710),(1304,14698438810),(1306,127005337919559),(1308,113646922966374810120937558),(1310,1657421977235587152),(1312,1612350795918622790),(1314,1017931176080236630),(1317,302086689431369227345535959066),(1318,968389382498336903),(1319,2535583481616714064593564941746242),(1320,309520374665155002056405483554),(1321,13872483031963125874713),(1323,1035925782508257414),(1324,4560913503049950824589897327110615590722928674),(1326,133603213492374),(1328,968389382498762887),(1331,36998497815664545222264558413530270833520335716418),(1332,1012672734756927588787456114722),(1333,6937128844259199331200007646961686),(1334,1058466322915647686),(1335,118209178165294),(1336,10588867999156358807584),(1337,86441406115155582617075737),(1339,1058470170937868475),(1340,302093036365578545264599449622),(1342,302093036476403157884106948640),(1347,13356005721448725102666),(1348,109412682498185),(1350,38094512531769952951723853362240288182028896788562),(1351,124826092304153396034289690),(1352,129205167038618),(1353,10588867999156090306592),(1355,708130114515660456140170567702),(1356,86441664356061815668711446),(1358,515043509127709532471063355532),(1359,1040449725517127830),(1361,1058470171944542412),(1365,13577312604388663763017),(1366,986376289995956366),(1369,13577312604388730871887),(1371,871547570905799729630734385232),(1373,1873564523115036734),(1374,2535603293492935206149089749368861),(1375,720663361621205127),(1376,6937099130071479023229522543820815),(1377,309521886412797393246775394364),(1378,1715938536157069374),(1379,309521886412797393246775640126),(1381,11946762406),(1384,8597223195222067519686),(1385,71032509456154577713086510),(1386,2535603293493636268002731140563004),(1390,111225787599529900205940815),(1391,302093036365578560109281624090),(1392,117659421843502),(1394,1044962122311327951),(1396,2068998919981883390543564107759622),(1397,133604756594787),(1402,1035929081311772840),(1405,69823804974949734934921321),(1406,8966176092744169717970),(1409,240188780625112005494513598478),(1410,783714856116535324),(1411,7505368051775523558423482646446162),(1412,1927603868742148158),(1413,133603213639846),(1415,113652604378901927940456489),(1418,133053390569622),(1419,6420192070523217625116),(1420,111834013685666696307564594),(1422,1089998115900219527),(1425,127008090284167),(1427,13097638680886774136866),(1435,8929282601847367581903)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s932943 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14d2132c5f503c9 0x15242f486cd08de 0x1cc11b885d0b72 0x1d411e8863010a) (w 0xd6603d8940846f 0xf5456e8a350781 0x1a2436a8359107e 0x152429a86cf13b2)) (q (w 0x14dc0ea805910ba 0x6ac0e782350472 0x1cc40f82370bba 0x8f44318855010a) (w 0xd6411c423780ea 0x17a4478850d032e 0x246c0398521010a 0x1d411e823710b6))) (q (q (w 0x19c4317801686b3 0xcbc277838b08c6 0x6d41ac883f1566 0x23c4202850b0a1a) (w 0x215c40e85e90bfa 0x215404280730f82 0x246c03a821710c6 0x5e11b885b0a42)) (q (w 0x5c2de85b51009 0x1d411e8863103e 0x16e4481834a802f 0x246c290801710ba) (w 0x218c042823710b6 0x1d640f8246802f 0x23c04881671511 0xf8c28f872f0a2a)))) (q (q (q (w 0x84c2b0855f079e 0x150414285470312 0x89c11581d500b2 0x190c42a8075032e) (w 0x1fac2f485fd0c4a 0x16c2047c085002e 0xa4414c82a70856 0x280c23184d88427)) (q (w 0x158c2b08b0f0a4e 0x214c24e85d904de 0x20742b28a0f079e 0x17f443188550f82) (w 0x1c644a389810bd2 0x65c11580590a26 0x21842b782570426 0x2040398abb0dca))) (q (q (w 0x190c38a88c109da 0x5c3f580850c4a 0x1cbc511879a846f 0x8dc41f806100d2) (w 0x84c0cb822b00b2 0x2184040856f04ae 0x190c039808f09da 0x230455d86e50c4a)) (q (w 0x21400b87eb0e2a 0x21641e381ee811f 0x14b40c48285002e 0x5040908448848f) (w 0x1ec402c85ff01b6 0x754429822d093a 0x14fc2a0837d0726 0x1894321886310aa))))) (q (q (q (q (w 0x1fac0428abb134e 0x1ac42fb434b802e 0x16a40ff81e5100a 0xd2c2a3855d0a4e) (w 0x21543e08857103a 0x26042f485fd10c6 0x21438c89471576 0xd2e2d1894083ff)) (q (w 0x9040ff8359879e 0x1fac121872f047e 0xde404941ff802e 0x1454155815f15a2) (w 0x164034832b0f36 0x215442c86551156 0x15741918afa8557 0x14fc10485470aa6))) (q (q (w 0xf54155837d0a8a 0x91c0cb81ff107e 0x1a1c2fe8855103e 0x90c39780850bd2) (w 0x7fe00b87eb011e 0x9b423184671405 0x8262ab85af0b5a 0x12941378a110805)) (q (w 0x82456385d7093a 0x204319856f013e 0x8fc0ff84ed10c2 0x2604460808f0482) (w 0x207455d87150dca 0x21403987c110ae 0x5c3f5886310aa 0x13b44f48804811f)))) (q (q (q (w 0x7fe27689e8813f 0x16dc2de809f10c1 0xe2a047c863011e 0xf7427786d308c6) (w 0x148420285630abe 0x118c23386d2848f 0x95c1dd8aaa8557 0x289c2bc86d3100a)) (q (w 0xe2c2c080810b0e 0x207412382190556 0x101404287c110ae 0x66c42a88630a42) (w 0xde600b87eb0332 0x88429f837d0ca9 0xf5455985630a8e 0x23c4285850d06f2))) (q (q (w 0x17a430085fd0d0e 0x215404280730c4a 0x281429080170fd6 0x91a110c85b002e) (w 0x91e290856307aa 0x1b4c1ee8ab71555 0xde6155838b0b0e 0x280c40282730571)) (q (w 0x84c104846304ce 0xcbc277838b0b5e 0x91c10c83791566 0x14340cb819b0332) (w 0x23044a384050a16 0x1c6430085fd11e2 0x207431285e90e2a 0x21403987c110ae)))))) (q (q (q (q (q (w 0x5c3f5886310aa 0x22dc45a419b8a42 0x162c00586d50556 0xed41aa89410ac6) (w 0x216c290807310ae 0x17342a585bb10a6 0x65c14c8b0a8413 0x22dc460850d0b5e)) (q (w 0xf542b186d50db2 0x1cc2e58209107e 0x2014278885b0a42 0x25e458542098b7a) (w 0x157a123c19704ce 0x82642d85210412 0x1de40a38a390f35 0x50414c830305c2))) (q (q (w 0x17342e584dd0b5e 0x148442a80850ab2 0xaae43185bd100a 0x82415583550ab9) (w 0x22dc4a386d50de2 0x2014123850d0d8a 0x66c2dd85bd10a6 0x216c290822109e2)) (q (w 0x218c42a8073011e 0x1f3c2548778811f 0x27ba155c2cf05c2 0x214a197c3cf07aa) (w 0xd5624e84a90a62 0xb2c19784690b52 0x20141be81d50556 0x251c4d78a870a6a)))) (q (q (q (w 0x2aec38c86cd1302 0x1cc2dc85490bd2 0x1fac4318855010a 0xd2c397432f802e) (w 0xf3c1ea83e3107e 0x754098434b90aa 0x23c11e835d00ea 0x1894321832f10ba)) (q (w 0x1d604280170fd6 0x8ac03488e30f35 0x95c1098293032e 0x8dc430883f0ade) (w 0x149c277807509da 0xd2c2b185610a52 0x218c03987c1103a 0x217404782fd047a))) (q (q (w 0x17f43128643065e 0x230455d86e50bd2 0x21400b87eb0e2a 0x8840cd84f080eb) (w 0xcbc42e807510b6 0xcbc04f885c80eb 0x1d42de85b710c2 0xe24104409f90c6)) (q (w 0x216c1108521048e 0x16f44308805013e 0x23c11e80750b6e 0x2154039832f10ba) (w 0x7bc142407590c6 0x27e0d78458811f 0x6242c9852d051e 0x246c00b808f031e))))) (q (q (q (q (w 0x14dc522859510c2 0x243c402413180ea 0x89c16781d503ba 0x157c2d081fd0bae) (w 0x1b4432185490bba 0xcfc4ec87010daa 0x1654430813110ba 0x218c00b87eb00ea)) (q (w 0x199451583368337 0x1b542ae840507ba 0x149c53341fd8e02 0x7f638081fd0ab6) (w 0x9ac35880b70b25 0x66c11f81fd0302 0x251c36a87011262 0x207419f86cf13b2))) (q (q (w 0x215404287c110ae 0x21842ee80170fd6 0x21742a480750b2a 0x18b205bc8630262) (w 0x1c0400885d51456 0x77436889d90c86 0x2a720cdc549135e 0x1a041a1890f040e)) (q (w 0xbd415382ff05fa 0x99c585851b1596 0x18ec1be89fa840f 0x81c2898565078a) (w 0x66c40282670392 0x147c2d0883f0e5e 0xf3c1ee83d507c6 0x207449885fb0abe)))) (q (q (q (w 0x1fac42a807310ae 0x165c48d85dd002e 0x152403a859510c2 0x2dc431813110ba) (w 0x754155890e816f 0x26044d78535100a 0x1cc36a86d713b2 0x66e431854910aa)) (q (w 0x1c040fe86b10301 0x26bc36789d9128e 0x20fa0fec23f0a92 0x215456e855d06b2) (w 0x21740cd88630a92 0xa44a042078fd6 0x147c0bc8a5d0a36 0x1cbc0fe8805040e))) (q (q (w 0x66c49880b70486 0x2184098885d0a92 0x1d42ee891b0b2a 0x215443180170fd6) (w 0x1f0442b881d010a 0x1a4094401780e6 0x2de1e7869280eb 0x4c611181a90471)) (q (w 0x264200bc01710bd 0x924326417984ce 0x5e427885b50416 0x5e60f688fd1396) (w 0x99c4bc88e31211 0x81e0a883868337 0xb8407981590c39 0x20410382098ef2))))))) (q (q (q (q (q (q (w 0x7cc3aa842b0336 0x207c0bc87eb1356 0x215400b802d100a 0xb7c0d182348337) (w 0x272c487859305ee 0xd5416441a384ce 0x276438082ab0bb6 0x99c0d181d50a6a)) (q (w 0xb440285e100e6 0x66c42e854910aa 0x84a0d1c01710be 0x95c15988c1032e) (w 0x175c16b885b0e0e 0x21842798081039e 0x1784039881f0346 0x66c42e85490bca))) (q (q (w 0x7e20d1c01710be 0x1d54215820902a2 0x68c3f589ab03e6 0x217c0cd885d0a92) (w 0xb4402881f10aa 0xbf450b419b802e 0xa440d489408347 0x216416381e70346)) (q (w 0xb3c00b802d100a 0x18da0d1c8630336 0x15bc47f86e903aa 0x98443080811192) (w 0x15240d1825704ce 0x21640bc885f10ba 0x17942f08073103e 0x218c00b802d100a)))) (q (q (q (w 0x26ac49b894082f3 0x68e00b81790fd6 0xa64171815f0605 0x1bc448b85b10e5e) (w 0x15bc37589e3128e 0x95c13388610102 0x10ac42a885f0346 0x1fac4d581f30eaa)) (q (w 0x218c0cd82cf02f2 0x17842f285e7100a 0x21640398017005a 0x20607585ea80e7) (w 0x4620bcc0e10ef1 0x66e2de85490c6e 0x17fa051c0a30c49 0x68e3bc84a907ae))) (q (q (w 0x6ee4c089a70375 0x19720f9ca2b0301 0x12a42ff41f987c6 0x81e042885507c6) (w 0x25c007836113e1 0x17641d1803f084a 0x4a409384db09ba 0x251c380810d0216)) (q (w 0x1964329860f0c32 0xb5407084a90576 0x3e26185bd005a 0xb4077849d0779) (w 0x127c301403f8986 0x21421588e0812f 0x1c5c49785d68217 0x39c040410d8b7a))))) (q (q (q (q (w 0x5ce0b9850c8103 0x82601681dd0cb5 0x22a105c24109dd 0x95c104401b8036) (w 0x139c2c2856e8427 0x6ea110c6b90302 0x25bc2de849d01de 0x6ee2de802d01de)) (q (w 0x8de101820d0a85 0x97a123c1dd0571 0xb415e82b90136 0xa4450089288137) (w 0x218212fc1ab1036 0x126c53e42ab8b2a 0xae6034867e8567 0x47e0958197023d))) (q (q (w 0xa8c06c42d7845a 0x1e242c1878a81b3 0x16e42dd886c865f 0xcfe2db8870866f) (w 0x136a1a1c8d709bd 0x1834078434b88b6 0x16e453e40038006 0xc1c185844481e3)) (q (w 0xd5623e86148617 0x150a1acc3e31145 0x16ec19f43798a9e 0x16e42db889c867f) (w 0xde60f58378870f 0x7821c4c9d503c1 0xd2c1c484a912ba 0x1cb41ea873c83c3)))) (q (q (q (w 0xb740ca427f84fe 0x21cc2e088a48697 0x974178433f867e 0x17c30d42f18952) (w 0x12741eb88408713 0x1a521d1c4db09be 0x278442043b5893a 0xef6034812a8777)) (q (w 0x68411c43c78162 0x654304424d849a 0xe7403384568807 0x122c08984010836) (w 0x269c1b089070912 0x2aec2ff862514fa 0x38e2e080e3093e 0x29e434c847f0881))) (q (q (w 0x38a1cec71914fa 0x16fc42740e38b2a 0x1fd2200c3d51096 0x1fb43f487fb098e) (w 0x12741c080ec8827 0x3b644c886b1126 0x106e451849d10dd 0x10963a0849d0e61)) (q (w 0xa52224ca210f59 0x268425f446f927a 0x1894055846e88fb 0x16f4439446f8c36) (w 0x127e0d387ca88ff 0x130e27d84f70b59 0xd52263c25704e9 0x25d424143558902)))))) (q (q (q (q (q (w 0x120635a86a9120e 0xd56240835509b5 0x612240c45501ad 0x24a442344838446) (w 0x13de0e2829489a3 0x213a23fc5c908fd 0x98c13a45098b2a 0x7544a642a38546)) (q (w 0xaae2cc82aa8a63 0x2664d089750131 0x14de45185b91135 0xcdc43985c5113d) (w 0x213c22d87d4866f 0x212c2a4884c8a97 0x156600286788aaf 0x19ca2adc5970f49))) (q (q (w 0x107421f4565800a 0x158c36a89750132 0x116c1ea85210632 0x12744364099866a) (w 0x13dc06b4319913e 0x206040812c883b 0x227221fc1dd11f1 0x13de47788150b8e)) (q (w 0x218a2c2c5bf113d 0x23820d1c72f0346 0x277439d45b588b6 0x20ba2dfc8110f4e) (w 0x1e743bd8069028e 0x1c7a2e0c8071082 0x1ea22e5c147029a 0x16f440843e787ce)))) (q (q (q (w 0x44e08985c08b9b 0x17462e385b9102d 0x226a262c4c50f59 0x1eb22ecc81303ba) (w 0x9c22edc8170cfe 0x210c39981d300c2 0x30403282748bcf 0x62c0c7825480cb)) (q (w 0x172c47387208beb 0x200c03487928b97 0x1eb413887a88c13 0x11fc4a7460d8f26) (w 0xa14280840288ff 0x183e0a38a988807 0x20bc089c1130ee1 0x18de280832c8c2b))) (q (q (w 0x18ee2e185bd1149 0x205c31ec5b71029 0xdc1f446558c76 0xe96048808b074a) (w 0x1c7a32cc1450ef9 0x177c121872901c2 0x214400787768bbf 0x5e60bc88048cb7)) (q (w 0x196e40c88450cb5 0x21b232ec3110305 0x139438b45bf8b7e 0x10940a689dc8d0b) (w 0x148e35186190a46 0x1d5c3a682b90e89 0x11741aa468d8ea6 0xd5622e80b1073a))))) (q (q (q (q (w 0x2392002c0050f8d 0x94429c439d87c6 0x1a960a6814b0e3a 0x1b160a581470e85) (w 0x1b143a281510ed1 0x159644585648d8f 0x1b4e1e383d51525 0x1b4c1ef83351129)) (q (w 0x11ac3a946e980d2 0x18564d586148dd7 0x1bde39482b90e61 0x8ac294816d03b1) (w 0x21ba0b6c2430ac6 0x5b20ecc8130572 0x21a4002416d8dfe 0x1a36235868c800b))) (q (q (w 0x1c7208fc11f0455 0x137437583d708d6 0x55439743d789b6 0x55438f47098eaa) (w 0x15620a9c1530e86 0x1d9a385c53902a2 0x1824089478b88d6 0x11ac3a641138f26)) (q (w 0x1d9c1e387ac8f83 0x1e4c1e3874c8fab 0x16643ea88d90b7a 0x1f5635a89070d52) (w 0x1dde3bb84a910a1 0x137c26d849d12b9 0x16f405883ee8fd7 0x228c2548786903f)))) (q (q (q (w 0xf5c24e878a90af 0x273c3cd47eb8fd6 0x4a43ce48598e5e 0x21c242dc0db01ee) (w 0x3a410f48618fb2 0x19fc05787b30ffe 0x3a627d812b0252 0x137437583d51179)) (q (w 0x5543a2421f89b6 0x52c38e44dd829a 0x1cc227dc4dd0e42 0x8aa434c84100c2) (w 0x21bc39888690486 0x155e2ab88509157 0x1d9a45ac2890a59 0x10940aa8757093a))) (q (q (w 0x239e2cc88d89187 0x9fc46184d90d52 0x1b0a384c42b0e12 0x5443c048ef8fb2) (w 0xefa385c70b0a72 0x122e245884110d2 0x1f14437825d10e1 0x1dee410877b10e6)) (q (w 0x1cb442689c31091 0x10dc05348498ea6 0x13aa088c111022e 0x32a08bc49d14e2) (w 0x2bd41488293035e 0x19c0738264886f 0x29e4073c3dd00c6 0x1ef4422884d0c36)))))))) (q (q (q (q (q (q (q (w 0x2c4434c5bd1032 0x21c64d587991006 0x26ac3d4881f1025 0x137c2cc887107aa) (w 0x200c2de88e6903f 0x3344d587d51356 0x207e40f87d58d52 0x594438c2510605)) (q (w 0x29e44b88a6a91cf 0x17442e648f98e2a 0x23f605888f88b9b 0xe4c24b86931045) (w 0x240e23d85bd0b9a 0x1ea41f188e70e41 0x240c47e871b123a 0x26ac10b843704c6))) (q (q (w 0xf3c24d80cd087a 0x23e248bc81f0b32 0x1da43b880b10b7a 0x166424d89ab122e) (w 0x25c456049178952 0x2c4497c7150c36 0x18f631d863c927b 0x29624a7c1d70021)) (q (w 0x1f641c5826b053a 0x8f412889f9123a 0x1c8431681650606 0xf741f18a2b03ca) (w 0x1da438d87ab0f52 0x1e543c687a10f26 0x18f4312893d0c86 0x26ac1e78599122e)))) (q (q (q (w 0x29ca0f2c81f0952 0x1ad448380b114d6 0x245e26f86a912ea 0x245c3c985bd0e31) (w 0x79426f89470b32 0x1dc20f2c49b1356 0xf3c47e85bd1206 0x1664254849b122e)) (q (w 0x7ca40fc9ab103e 0xf742e785891262 0x46447285b50bfa 0x24742de81f70f52) (w 0x1e543c687a10f26 0xa641508599103e 0x15820f2c9ab03ca 0x17f40f9c563097a))) (q (q (w 0x262c48e811904d6 0xc0c11e82510f52 0x207e38d878d0f2a 0x174c053840d083d) (w 0x46c30087ab0b02 0x14431287d90b6a 0xa64150891d1316 0x129424d843d103e)) (q (w 0x1c843c985bd0e36 0x1b1c26e814b09aa 0x3344d581e50282 0x7943ea84da83cb) (w 0x283c2e68a7c881b 0x1aa44ba84430656 0x4ac02c859909b6 0x1ad448389ab0162))))) (q (q (q (q (w 0x103620681e509b6 0x1e4c2de859914f9 0x10360f289ab081a 0x7c0cb83e50f4d) (w 0x85c1318af50522 0x15542d643e59356 0x107e38a88c1158e 0x15243e7893114d1)) (q (w 0x24641958a6d0f4e 0x162433889890d16 0xf7420f89f90b0e 0x1aa426c83cf07b6) (w 0x1e642fe898112e2 0x46455d871511b2 0x16f44c587a90982 0x1e543c687a10f26))) (q (q (w 0x26ac0f2840d0296 0x228a0f2c47b087a 0x10360a588510da6 0x155647283cf125d) (w 0x227c1c986931285 0x245c1e7893d0ba2 0x1641b345b58296 0x29cc095839301b6)) (q (w 0x1ad42e88907113e 0x16d424d84db14fa 0x52c0588599081a 0x794448883d0f5a) (w 0x45c42041e59356 0x39c47241179006 0x219c4378a790c36 0x127440387c51042)))) (q (q (q (w 0x2c44d5847f0b32 0xd0a1b3c1e50296 0x16d64d5836b04fe 0x21bc23bc24308ed) (w 0xc6624e84250632 0x52c42786d31141 0x99c21b45d388ba 0xfbc2888a788d17)) (q (w 0x1b4c40945119356 0xd9c43947d59006 0x23f21b3c35514fa 0xd9a40fca7d0936) (w 0x11fc2cc814b1356 0x207a0f2c45d03ca 0x1ba21b3c45d0296 0xab2374c45d0296))) (q (q (w 0xb7c4bb42ad8846 0x1ba415086df0847 0x1ba610b81ff07ee 0x1ba442586d30a6d) (w 0x52c20683670b72 0x25e434546d388ba 0x8452e468b84ce 0x5ec1e781af13be)) (q (w 0xb7c16480db1196 0x7242c986b30c9a 0x52c4d586d30d16 0x99c2cc80b108ba) (w 0x85c066843d03ca 0xcdc1f788408d17 0x52c20686e913c2 0x2bd2369c0b108ba)))))) (q (q (q (q (q (w 0x1ba613381ff12f2 0x1b4c37483370aa9 0x52c4d582170d16 0x7942cc80b108ba) (w 0x11741dd840c866f 0x2c40a5833f07de 0x174c2db83668777 0x22922e9c45d081a)) (q (w 0xd9c2c2c3870b0a 0x13f433384368d17 0x5a41e785a28da7 0x3dc181817b1196) (w 0xb7c548823701b6 0x24a20b4c3930da6 0x36c16388cb016e 0xbd43268a9103d6))) (q (q (w 0x1dd427881690542 0x174c3458393166e 0x52c06689ab042e 0x1664058845d087a) (w 0x228205bc33703ca 0x5a6451886f076a 0x2dc19f85550775 0x11740a589ab066e)) (q (w 0x2bd205bc5990162 0x16f43ea41e585c6 0x11740a5840d06ce 0xa54303851c866f) (w 0x32a1dac1a709da 0xa945658293034a 0x12642ba83b0881b 0xf3c53645a3892e)))) (q (q (q (w 0x36c37e88cb0656 0x3341c9840d0b46 0x2c422e843d0296 0x17442e6889e881b) (w 0xcdc20683670b9b 0xcde05b85991356 0x208443380e710dd 0x239443988070f8a)) (q (w 0xd5453c8a7d0c36 0x11fc058845d0296 0xcde4d58599066e 0xd9e0c5849f09e1) (w 0x174c59b84f70aa9 0x117421e814b1356 0xcdc1b385990162 0x39a206c0b7054a))) (q (q (w 0x201c3e2882110ce 0x29f430d88e510e6 0x11fc0b4835514f2 0x52c4d58337081a) (w 0x39e2cc80b108ba 0x33448489230195 0x39c05b82a5087a 0xcde2e983ba82d3)) (q (w 0x32c1a88223141d 0x62459b84f10066 0x10f4066868b031a 0xcfc2aa4351854a) (w 0x26ac0b4833706a2 0x1664058845d0296 0x1c3a05bc0e7016e 0x14b457e892d051e))))) (q (q (q (q (w 0x39e20789c709da 0xa54229802b0c4d 0x49c46a821e82d3 0x49e24980db0936) (w 0x5a419bc0c91251 0x103c18a80e715ea 0x85c05b89ab002e 0x49e093849886a3)) (q (w 0x103c16d8315108d 0x103c16d892886ab 0x1b8a1aac31506aa 0x9f4192c3250862) (w 0xc541aa86b3114e 0x26ac1a88017081e 0x14f423c4351816e 0xc9619282808777))) (q (q (w 0xdac13f865f1091 0x12cc219811b00a2 0x189c07d834908f2 0xa2c1c280df08a6) (w 0xc942bb857b0c9a 0x103c4e383150532 0xc9c21a8396881b 0x24a42bd42818502)) (q (w 0x103416d80e70502 0x5c17f82f5081e 0x26ac1a882a1062a 0xa0605b814b019a) (w 0x1ca1a8c3d511c9 0x24a45654397816e 0x103620781a705b6 0x2ac064865d024d)))) (q (q (q (w 0xa9418a840d02d2 0x26ac1408397081e 0x9c2140c14b019a 0x9c602e83e30486) (w 0x2ca1cbc92915e9 0xb6c1a686f502f6 0x2374494870e881b 0x10c6359827d0a7a)) (q (w 0x23dc530817b0761 0x1034218840f0726 0x1cc20789c7062a 0x217a140c0b70502) (w 0xae430886a90f9a 0x218c402883f093a 0x13ac2e043b190a6 0x44e35a89070226))) (q (q (w 0x1bba1d3c49d074d 0x143f0880d093a 0x15cc089821e8863 0x90c0ec41139356) (w 0x190c483822b0dee 0x9fc42484df0d6a 0x1702219c9ab06d6 0x241c4a586150d22)) (q (w 0x44c10f86b50d52 0x10d623f89ab0ae6 0xdac13f8b031091 0x17b41c0843089d7) (w 0xe8a1c0c0050dbe 0x1fac21288731376 0x11ac52543a387ae 0x1f84406849d01de))))))) (q (q (q (q (q (q (w 0x14f623f814b000a 0x1a022bbc5db10e5 0x5d22e0c2a10e56 0x174e29685d1835e) (w 0x181e18a85db89da 0x26ac1b588d70745 0x214437581168c2b 0xb9c1728380822f)) (q (w 0x45c4be823d0606 0x2ac0cb861502ca 0x174a08bc2930522 0xc5430381170aea) (w 0x52c14083f1086a 0xdc40e84381819a 0x112c30a851b00a2 0xc542e882970156))) (q (q (w 0x7442ba88b483a3 0xa8417f82fd0a7a 0x3341f884350702 0x52c05b82810762) (w 0x13b408b811283a3 0x45e149857f0156 0x114a1c0c2e711cd 0x1852289c2950a26)) (q (w 0xeea089c1130702 0x114c2278513068e 0x98c39581130156 0x61208bc9c7022e) (w 0x45c2e082db062a 0xec406681d1138e 0x45e0a580b70502 0x203c40980e90715)))) (q (q (q (w 0x8ac21980ef0372 0x1a3409485771156 0xa543218907032e 0xdac1d180ab0d6a) (w 0x14f41c081f70226 0x52c06689ab086a 0x2ac08940e988fe 0xfc44e381690e56)) (q (w 0x85c57a826301d2 0x2dc14083b1019a 0x5b2074c1170296 0xf041df83070092) (w 0x17f409481d90dee 0x2bc32189071342 0x1ad435486af015a 0x9fc1d186151092))) (q (q (w 0x52c06689ab06d6 0x12408089988093 0xfc42058435014e 0x2dc14083b1019a) (w 0xa8414c81170296 0x12607482f505fe 0x13ac19383e90125 0x2a241a4845508f2)) (q (w 0xd5c229844f0656 0xc942bd828b0c4e 0xa6417f82fd0092 0x33418a811701d2) (w 0x52c05b82810762 0x15d4225851c8093 0x3a606481828127 0x6944c94113862a))))) (q (q (q (q (w 0x44e1528113052a 0x2dc0a583b10092 0xc641ac40498502 0x45e26f84db084a) (w 0x1cc4394843f0e75 0x241c300812b00ba 0x11ac23f81170d6a 0x165c476416d8296)) (q (w 0xdd437a41b989be 0x211c14780930a36 0xe5c0e8c0c9069a 0x1cc10b80c9062a) (w 0x11420ecc0b70092 0x13fc2ba83198166 0xc962828a9f069a 0x10a448088c50795))) (q (q (w 0xc940d8834f0446 0x7644cb8293052a 0x2dc066821700e6 0x123c11441d98092) (w 0x180415f812501de 0x11ac08b41258c86 0xc9e4d585be857f 0x203a092c1dd0249)) (q (w 0x236419381250b2e 0xafc35a86a9120e 0x26ac21c825702da 0x1acc140847f0296) (w 0x14f41f889c6824b 0xddc228416d8e56 0x1a020e6c03d039a 0xa8414580c9030a)))) (q (q (q (w 0x8c3764327862a 0x13f42768a570693 0x201a1abc2970872 0x241c4a5882f090a) (w 0x15cc26d86b50d52 0xdf41c784b500aa 0x29c02c871108aa 0x1bb41f8857508a2)) (q (w 0x29341a781010852 0xd5c0b681911326 0x15623f814b019a 0xd34205847908a1) (w 0x1540678125153e 0xc9c17f82a1019a 0x1240ec80b7002e 0x15610b89ab0502))) (q (q (w 0x6444c9806f0dd9 0x6bc4c9406f82da 0x10e41ab86b3014f 0xc9c02a806f052e) (w 0x85c0ec82a1002e 0x12414080b71356 0x26ac00b80e90093 0x5d202ac315016e)) (q (w 0xa9402a8295034a 0x2b2a024c3150092 0x1a0202ac18b0666 0x5ec4f4406f8542) (w 0x108c03780cf9246 0x3240bd410184ce 0x49404f8a5c824b 0x72400b85930d66)))))) (q (q (q (q (q (w 0x1240b6c2670202 0x12605b89ab042e 0x1f1c3df83a70ce5 0xf3c4af41d99286) (w 0x250c3e38311007e 0x236a01fc7b502ea 0x1f82140c4a901c2 0x165c44b433391de)) (q (w 0x16541f743758b2a 0x1aa40dc871886ef 0xcca0dcc6110c32 0xdd453e433388d6) (w 0x21ba1c7c47f0ae6 0xf8c02e88130cfe 0xe5e26d84df084a 0xe9e45187d91141))) (q (q (w 0x136c26f83d50eed 0x18240b7865a8763 0x26ac115822700d2 0xefe03484088777) (w 0xfa642787d910a1 0xc661a684ff0631 0x102619788d30f05 0x108e40b81dd113d)) (q (w 0x2284426863d06ed 0x165443443779146 0xf54427880310a2 0x614218437786ee) (w 0x29b41be8311030e 0xf3c1bb834d12be 0x2362218c4db09be 0x1824427863b0b2a)))) (q (q (q (w 0xfc28d44339356 0xd341e58a0f06e2 0x4ac02c80690866 0x26ac35a86a9120e) (w 0xfc2358430807f 0x137a01fc14b1356 0x10ca1bbc4db06ee 0x1aa4483812b00d2)) (q (w 0xdde4d583770d6a 0x13fc05986610de9 0x10c62968505069a 0x13cc218846b06ed) (w 0xfe055814b007e 0x1f1a219c3930899 0x10cc4a1843593c2 0x26ac235837506ee))) (q (q (w 0x10e610b84f10296 0x59404680530731 0x2a245168495057e 0x251c1e583c90896) (w 0xf3c24d805901b6 0x29f430d8a790e32 0x11ac1ba837711ca 0x32401f843909ee)) (q (w 0x1240a580cd0156 0xfe05b89ab002e 0x12942f583d31311 0x20cc3eb8889109a) (w 0x2142029c3a11146 0x21143de881904ca 0x14e02983d507ba 0xfc046c09f1629))))) (q (q (q (q (w 0x105204fc0b70092 0x99621388c514da 0x11e11680470251 0x11a116c5050631) (w 0x1c6431286190c86 0xa643ec404780c6 0x3ac14a8817102a 0x18c0238129032e)) (q (w 0x2b4057861900a6 0xddc38c88e514fa 0x19540a589ab06ea 0x178c3ee842e81d7) (w 0x23941e782bf962a 0x19540a580eb06ea 0x27c01f89ab0092 0xac2174319842e))) (q (q (w 0x11542288b150733 0x5c01f809f0632 0x12405b89ab042e 0x27e0c5849e807f) (w 0x1d0439485490d09 0xc6639d873d0e7e 0x52c07580ab06ed 0xf2c187818281d7)) (q (w 0x26ac055812b00b2 0x1864217803f0296 0xdd44728719079e 0x26ac3e581a501d6) (w 0x27c0c586550296 0x85c024803f054a 0x16dc1f7403f88d6 0xfbc4b388e081d7)))) (q (q (q (w 0x1a41ea834286ef 0x7221a1c85f107e 0x286428c41c984c2 0xa2422c8353131a) (w 0x5d429643d38592 0x10be0648775024a 0x1f8436f859501d5 0xc4409344398d86)) (q (w 0xb24330817501fa 0xa3c21c82df0702 0x10bc27981c90a5a 0x16d406489ab042e) (w 0x49429641278156 0xa52093c127051a 0x16dc47240a7814e 0x1f8436f83d50b2a))) (q (q (w 0xf4a217c5650d86 0x4a406d8a9109e6 0xf5426f86b5120e 0xccc1f48069074e) (w 0x29c14c82a105ea 0xfc4d58017024e 0x3340a580b70092 0x5c0928430824f)) (q (w 0x114413284f287a7 0x5c1a6822d153e 0x3344d5812707a6 0x612093c049016e) (w 0x28c40ec42658eea 0x14da0ecc0ab1252 0x36c4658a790802 0x984217826503b2))))))))) (q (q (q (q (q (q (q (q (w 0xe1c4a141d98156 0xa84199837704ca 0xdd40ec8af50532 0x26ac05583430192) (w 0x12401f80b70296 0x29da0ecc217024e 0x1dda1a1ca910922 0x14c1c080ad07de)) (q (w 0x239453e804704fe 0x105419183430b0a 0xac228842708f2 0x65c0d8842f0016) (w 0x2bd414a816904c2 0x85c278814b019a 0xde453b404786ea 0xf541be88e50b0a))) (q (q (w 0xfa419983a7077e 0xdd402382990542 0x52c4d581d9002e 0x124278803f016e) (w 0x234c4424047824e 0x9842b286670c8e 0x1cf44fa88d280a7 0x16dc1c541d991da)) (q (w 0x1b0c3f08647110a 0xdde13085650cce 0xf2c165830f02ed 0x29e41e7805901b6) (w 0x9942c288e50c36 0xde616f80ab0192 0xde414a83490361 0xdd457a83770322)))) (q (q (q (w 0x15141c984148693 0x9940f58429149a 0x76449d8992870f 0x23641e783e30de2) (w 0xde41c3858511ca 0xa641508333074e 0x11c00b83750692 0x26ac10b812709e2)) (q (w 0xfc02480b70296 0x49e2ca88a0808f 0x1ad428489070779 0x2132199c1270762) (w 0x3ae45188a101d6 0xd2617081650605 0x1a442785b710a1 0x1aa448388d90256))) (q (q (w 0xccc07583b10d6a 0x26ac2da82530692 0xcc4da80e881d7 0xa940c68189034e) (w 0xcce49a845881d3 0x6340c480eb0156 0xfc02380b7054a 0x28b2075c0490296)) (q (w 0x76422582530692 0x36c02c805d0796 0x29e430d83cf0de2 0xdd44728a7d11b2) (w 0x1dd40c143798156 0xa9406483790b0a 0x5c07480eb0666 0x11c0c4818d054a))))) (q (q (q (q (w 0x12405b814b1356 0x279a01fc46b007e 0x126290804791b2 0x203c40989c30e51) (w 0x3a611e8562816f 0x159440685c306a1 0x792075c6df0d86 0x8fc593418d84a6)) (q (w 0x17ec3588931061a 0x249c3d38549135e 0x17f44c085970b2a 0x1aa435786ab13b2) (w 0x1ea41ea84df11ca 0x16f43d0878d1356 0xfc3cc87930f5a 0x66c2938a4e83cb))) (q (q (w 0xf542de84690982 0xf9448685fa8667 0x1c6c48e8303047a 0x2b742d085d686a3) (w 0x195c32985fd0e02 0xc0c12b82cf048e 0xccc1a8825300aa 0x7c3d3854903ba)) (q (w 0x1e843ca89ab0a0a 0x1ea41ea87ad0b7a 0x16321a8c3810ace 0xe2c26088d90b9e) (w 0xde61ea85970a42 0x1ea41bc83510f49 0x26ac3d687930b7a 0x22d44b04351807e)))) (q (q (q (w 0x17ec49881fc870f 0x138c38b89d90daa 0x15241a882a5070e 0x1e343ca801f0f4e) (w 0xde43d283d50f42 0x1eb43c985bd0f52 0xc0a1a8c03f1356 0x16b438d84bd147a)) (q (w 0x129436a86f1013e 0x130446c82990536 0x1eac4fc85950fb2 0xf541bc87a506a2) (w 0x1b1c26e87210f52 0x3344d581e50282 0x1eb42de878d0f2a 0x11ac01f87990f26))) (q (q (w 0x17541698a5083cb 0x26044d789310f9e 0x1abc35589d90bfa 0x15242de84db0d52) (w 0xef6207840c86a3 0x262c472819f0335 0x112425384a5077a 0x7c3d381dd06a2)) (q (w 0x1e543d189ab0ace 0x1eb42de87a10f1a 0x6020cfc5050f52 0x28ac50185d705a6) (w 0xa6c1ee84a50e02 0x239453e88d9053a 0x1e544fc85950fb2 0x1eb42de87a10f1a)))))) (q (q (q (q (q (w 0x8fc0c042d388d6 0x1b5414e8a131456 0x11c2c485cf07ba 0xe2c4728a7d11b2) (w 0x67c3d285970a42 0x1e544d582d30f56 0x1eb42de87a10f1a 0xa4a0cfc7a908d6)) (q (w 0x802169c1d1064a 0xf740fe85870b42 0x24c43e785d50d62 0x251c36a870109b2) (w 0x16f438b86cf13b2 0xa340e842018a92 0x138c34b822d034e 0x262c1de84490402))) (q (q (w 0x1e343cb87950f46 0x1e9c3d487ad0f42 0x8fc00841d1803e 0x1ac435d862f0bee) (w 0x1b54380830d1262 0x189446c819b0c86 0x1e9c2a481dd03a2 0x1e344d58567003e)) (q (w 0x1ea43d685bd0f42 0x107c26c41d18a0a 0x1582100c719128e 0x80425284d51406) (w 0x1c6c2938303047a 0x1b54378809f0b5a 0x236414c829d0536 0x1eac4fc85950fb2)))) (q (q (q (w 0x1e343ca89ab03a2 0x1ea423587ad0b7a 0x7940cf81410d8e 0xa36066803f0f26) (w 0xc3657a82631239 0x283c1e584490569 0xcb4271850b0656 0x165c3d480b50aa6)) (q (w 0x1e9c1098054816b 0x94c18182cf016a 0x1eac1c083ed061a 0x27e44a386c90532) (w 0xe2c38c8715008e 0xa343d285970a42 0x50436384dd0e42 0x79423587a9033e))) (q (q (w 0x26ac10b87ad0b7a 0x2d601f8793019a 0x1bc41ed83dd0559 0x23644728a7d0716) (w 0xb1a0cfc5210b2e 0x99c491804d02ee 0x7ec00841e58f2e 0x6042eb862d047e)) (q (w 0xf742528a2b1406 0xa7414d86430e02 0x189446c88e514fa 0x1ea44fc85950fb2) (w 0x1e5406689ab11e6 0x1eac2db87a10f1a 0xfc3d680b503ca 0x6bc0bb40118a0a))))) (q (q (q (q (w 0xc0c1718291058e 0x1b1c26e82e10e42 0x1e8c06680110282 0x4605a803f0f2e) (w 0x16dc3d489f90715 0x443d2846b0f5a 0x2d44d581e50f56 0x4944c54011807e)) (q (w 0x6bc5148a5d1576 0x7542a4866b0a6a 0x7fc48784e30f4e 0x1ea43ec87ab05da) (w 0xa643d689ab0476 0xa94150891d05be 0xfc008846b016a 0x25dc35982ec819b))) (q (q (w 0x3343ec87ab03f7 0xa9448e82df08d6 0x1eb400882990542 0x4605a803f1356) (w 0xfe29c82e50d8d 0x17425c8243131d 0x336276808e816b 0x1d0c109c257001d)) (q (w 0x3340c783810b26 0x14b40cb80b50e3a 0x1d6c4d5821709da 0x1d9c3a6874f0e8e) (w 0xd5421b423b8ec6 0xe043ab853904c6 0xd4438e8743093a 0x8ec3b082710502)))) (q (q (q (w 0x1d6c28289ab042e 0x1d8c3b3874d0e8e 0x44c1da423b8022 0x16641aa87548227) (w 0x1d5c18182cf0412 0x1c7424e825302ca 0x44c3b0827106a2 0xa4412b800f0e86)) (q (w 0x14144d5823b034e 0x1d8c3a787470eb6 0x443a687670b7a 0xb4c1ea87528227) (w 0x166436a87550bf6 0x65c113894d0c72 0x1d8411e829103ba 0x14e4066830304c6))) (q (q (w 0xc544d58217007e 0x1d8c3a687670b7a 0x1b1c1c081410022 0x175c0498aea807f) (w 0x1b343808755135e 0x82432b86530b32 0x3343b08549048e 0xa441818257059e)) (q (w 0xfc0d38253052a 0x534363871d0702 0x1d8c2de81130282 0x26ac10b874d0ece) (w 0x83412a403f8022 0x1cac13887368127 0x20343f085930bda 0x1ca066c64d0aca))))))) (q (q (q (q (q (q (w 0x2ac060861b0b32 0x222400787868227 0x228c40988330fae 0x95c0cb80b50477) (w 0x1740898293052a 0x26ac2aa8510851b 0x253427189cc855b 0x43215ac1dd0336)) (q (w 0x8243808a2904ae 0xc0a086c8d91576 0x20ac26842d385d2 0xfe18a803f06a3) (w 0x5e64d5817910b1 0x1e221aac5950401 0x1f6c44688150426 0xaac2ca8275106e))) (q (q (w 0x9642a482208427 0x194414f817d0d62 0x16b429385291456 0x80437887010dca) (w 0x160c3ec88d91576 0x1d9c3b187650b2a 0x1d6c3a3874f0e9a 0x2d439f417d8caa)) (q (w 0xe5a1dfc595024e 0x18641e7827f14da 0x236438c88e50d52 0xd740cb8705077e) (w 0x9542fa82030f96 0x19ba1e9c655042e 0x2ac53c43dd8b2a 0x45404480db01a2)))) (q (q (q (w 0x6540ba41158236 0x126c08a80a10f96 0xf4c1c083dd14fa 0x20ac04f86550606) (w 0x100c19643d382c6 0xf9617282e70c9a 0x5f410b809f07a6 0x26ac0088505007e)) (q (w 0x8ac1c9836a87a7 0x65c100863f084a 0x1f2c2ca85830232 0x1cfc3a08729046e) (w 0x85c12a85f50e7a 0xfa611e86551356 0x193c314894f0c3d 0x16b40de829f0c96))) (q (q (w 0x204c3eb83a70cea 0x1bc426186250c86 0xcb20dec65511b2 0x19ba1d9c3b302f6) (w 0x61a1f6c2010b06 0x46c24d83ed107a 0x2841ee81bd0766 0x8f4415865504d6)) (q (w 0xf4c0a683e90702 0x58c10b83e50606 0x26ac008850502fa 0xd720dec03f013e) (w 0x19340cb85950a62 0xe040de87cb0d86 0xc0c11e865507d2 0x58c10b809f07ca))))) (q (q (q (q (w 0x44282803f02fa 0x6f61e9814d1356 0x1d044fa84a906a9 0xa3438f873d0e7e) (w 0xd564d585cb0caa 0x84e2ca82131149 0x61c075864d0865 0x29f424d857312d6)) (q (w 0x27c32a82170426 0x59c18182511056 0x14140be81bd06aa 0x3ae01f89ab0022) (w 0x135425286d503e5 0x1654100826b11b2 0x1dac3b9832f0ab2 0x13143c387810f12))) (q (q (w 0x8f412880eb028e 0x59c04f86550606 0xfc0be81bd06aa 0x3ae4d580110a0a) (w 0x2ac03982ab0559 0x80613c8a2f04ea 0xf3c1c980830121 0x84c53e88e50ae6)) (q (w 0x80417489d3041e 0x59c32a89ab042e 0x882041c2f706aa 0x12f4515826b84b2) (w 0x2c3c2eb85270a9a 0x1bc438086e50b5a 0x129446c8abb0daa 0xcbc01a859509aa)))) (q (q (q (w 0x1dc43b5877f0ee6 0x51c26287870f12 0x195407582cf0106 0x141401f817d1056) (w 0x6f429789ab0022 0x1fc18781848107 0x95447283cf04fe 0x85c32a89ab077e)) (q (w 0x111c059407f832e 0x1a41ea865f01a6 0x10bc28481930142 0xaac09380c1045a) (w 0x17b40ee880c8167 0x253424d81150142 0x1fc1c080b314fa 0x20ac32a8303047a))) (q (q (w 0x20c279852d032e 0xfc0be8163013e 0x1fe4d580110a0a 0x191c3f080b315a9) (w 0xb9417385ed0aca 0x27c32a807f059e 0x5f40b1808309e6 0x26ac0088505007e)) (q (w 0xf04141856280ff 0x190431c86890daa 0x142403483d50456 0xaac09380c1045a) (w 0x1a9c2a489428167 0x1b541f684d50ac2 0x25342ec842311b2 0x1954181823d0166)))))) (q (q (q (q (q (w 0x27c279852d032e 0x165456140b382c6 0x159432387e10a92 0xb9417385ed0d86) (w 0x195403f80b3059e 0xfc0be882b013e 0x20c4d580110a0a 0x1e1415a877080ff)) (q (w 0x25342ec84230952 0x16408980ba8167 0x804174820f0122 0xf3c059823d0606) (w 0x19541098a7d11ca 0x27c279852d032e 0x20c03f835502ce 0x44282803f02fa))) (q (q (w 0x27dc18140b39356 0xad446c823d0e02 0x1dc419785950a92 0x13143c387850f12) (w 0xd540b380b3028e 0x27c0be808300fe 0x444d5803f0caa 0x17416b403f8a0a)) (q (w 0x254c35b407f829a 0x443a440838c26 0xfc22a842b1646 0x2ee59187488167) (w 0x1342075c0c10529 0x64e4158127862a 0x9a20dec45b00e5 0x30413a80d30142)))) (q (q (q (w 0x11540b18193037a 0x84e0c980b28403 0x9a401d827b01a9 0x30413a8451068e) (w 0x1154415845b002e 0x27c4d5803f0166 0x10b405442138426 0x30413a844f01a6)) (q (w 0x84c0b381bd0153 0xfc22a80b30402 0x1d84138871c807f 0x2ce3a687670ec6) (w 0xeea100c23d0605 0x4a412b81970bbe 0x190c4838293052a 0x137c2da86b50156))) (q (q (w 0xa0e2908a148427 0x236436a82ad8ec6 0x1c743af85bd0b2e 0x444d5874d0ece) (w 0x11441cc829485af 0xd3c0d843478182 0x3040b48453052a 0x1aa41c98396869f)) (q (w 0x6e447288d904fe 0x214404c8898872f 0x16f43ef883b1146 0x26440743998b92) (w 0x1ecc3ff88131006 0x11fc1c9839908f6 0xd3c48d8073072e 0x80c1ae82370aea))))) (q (q (q (q (w 0xf94181823d04aa 0x159c10b852f15ea 0x2d439c409982c6 0xa540cb8597112a) (w 0x60a05ac91b0182 0xc5404c81838552 0xe4c29187308133 0x8dc395439786fa)) (q (w 0x2bd41f282630606 0xde439683970306 0x1ca42cb85bd0e32 0x1ce439e87370e82) (w 0x85c4d58099029a 0xfc16b8163062a 0x15d41a781bc8133 0xc0c12a820306ba))) (q (q (w 0x58c10b8af507ca 0xfc16b80990306 0x9fc1094099862a 0x84e2e589ab06d6) (w 0x29f43a084a90e3d 0x3ec2d1428d851a 0x2bd4146847f0726 0x84c4d585cb016a)) (q (w 0xfc16b82170132 0xc5401f82d70306 0xa5401581b08427 0x5c06081b188a2) (w 0x1921cbc45508b6 0x113c14a840b038a 0xe5c0de83998182 0x85c04c821308aa)))) (q (q (q (w 0x26601f82d71356 0xc0c12a820306b9 0x624047421387ca 0xd540b183b38426) (w 0xfc04c84f105ae 0x116c0bc4355842e 0xd1c0de41798b96 0x2641aa81bd88aa)) (q (w 0x26601f82d7042e 0xb5e57a82630a71 0x187c18d854d1555 0x161c2c4829f0c9e) (w 0x101437888d3008e 0x165c46c86d50a42 0x10ac46e87488637 0x6ec18d875708aa))) (q (q (w 0x6cc1298303059e 0x1d6c1c0816505ae 0x180455d874f0e8e 0x16f43af85970c4a) (w 0x245430743478ec6 0x1d6c3628743001e 0xcb21aac74f0e8e 0x16bc231876d0a8e)) (q (w 0x1d9429085830716 0xe041a3876309e2 0x1bc4380861906aa 0x165c46c87190daa) (w 0x1d343b3875f0b7a 0x85c3ad87470e9e 0x26401f80111356 0x193431b872a868f)))))))) (q (q (q (q (q (w 0x13421ddcaf504c6 0xe041dd83bf8552 0xfa618a821707a7 0x26ac53e80fb1459) (w 0xde40dd893887db 0x13143c187870ee2 0x2aec30083ed028e 0x15d41a7891b0c4a)) (q (w 0x8144e982110a82 0xeec1288303059e 0x26ac1f4852f15ea 0x85c01f809902ce) (w 0x94c16941bb868e 0xe92169c18b0312 0x83c4e983930906 0x1cc22d81ba86f3))) (q (q (w 0x15d41bc834f08fe 0xc0c10282110a82 0xb4c57a83bb04a2 0xfc10b831507d2) (w 0x6ee04c834702ce 0x23a1d2c26915e9 0xd72047c4f10702 0x63c13c830303de)) (q (w 0x23c1698af5074a 0xd1c0b381bb09e2 0x26604c803f042e 0x4404c89ab0165) (w 0x94c1f9810c8167 0xb5c2cb81bb8a92 0x2cc1c081650ec6 0x1d342e689ab042e)))) (q (q (q (w 0x1d7c04c87610ece 0x20a059c03f0022 0x20e3a1835501c2 0x166c272819b0ec5) (w 0x77404180b30eca 0x1d343b387610ebe 0x20e01f80990022 0x226444982710e71)) (q (w 0x284a059c895101e 0x1d0439d873d0a92 0xa0c2ec807e83df 0x186432181ef04e3) (w 0x236438c86250daa 0xc0c11e80b30b2e 0x2bd413180cd05ce 0x3360b185cd042e))) (q (q (w 0xb5e39482090e75 0xa540a6805d0225 0x1b5411e81c103de 0xb5a089c59711b2) (w 0x44c18182cf04e2 0x189436a86190c86 0x95c2cb88d90e32 0x173406680b300aa)) (q (w 0x80450940cd82c6 0x236410486d5059e 0x1f8444285490b2e 0x1cac2b285ed101a) (w 0x85c57a825704c6 0xc540c182d78b9a 0x26ac0b180cd0702 0x3360418099007e))))) (q (q (q (w 0x20b4441800f0f05 0x3e40788990fa2 0x85c1cb80b50519 0xfc04c85cd1356) (w 0x2d606685cb0106 0x186422a839902f1 0x2cc2cb8719051a 0x17344d585cb016a)) (q (w 0x334041803f0132 0x224c1408782816b 0x5e644a880f1132 0x67c18d85cf1261) (w 0x29f426188af115a 0x8ec1cb852111a6 0x2bd412b85670022 0x236437886d5042e))) (w 0x5e42cb87150d92 0x20c05a816705a6 0x2642e689ab019a 0x183807e)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,95663820357678),(1,1825580289944514897476308764278790),(2,981883686357368922),(4,9664774160),(7,569508638877730578199262527519),(8,711622073747103769),(10,12618090910408166268950),(11,14362001470),(13,53198639701270538600153223),(14,10603716638),(15,1094503917570736158),(22,516155),(25,8523422685585539956886),(26,4612203984067756539964),(28,73450951463264431780536494),(31,571984519989571208458881327135),(32,12618090910408166268998),(33,117654388654142),(34,133055538471123),(35,36876591398273629481844792),(36,302093037066739501738970562616),(38,103916399476766),(39,12986944727637142274073),(41,931004058041037197243757953112),(42,133606367707305),(43,35062427851540349812211737),(50,65289927314005957083865224),(53,118208171483279),(55,133603079372972),(57,1753174),(58,708130115142863273691581767706),(60,73147945028897312072712335),(62,8412566580757278351528),(63,50184158065618472956272696235449901073),(64,529526884736539489460436963280445837000710),(65,460569311031719462972711886879),(66,95),(70,1089998115900145750),(71,599234011892366457119022751889),(73,1067450430144184464),(75,104575662488404121520398365),(76,581888040303854250658074320927),(77,52174673570810147831698249649223974952),(78,117654657196118),(79,1089998115900424361),(81,302093036365578560659641417754),(83,127008022921366),(84,7969961814928219406489),(89,4746653355892925887924087839645727),(90,4929086102998387596453357755424799),(91,569508638434986200783366062105),(93,1040450275608035352),(95,783714855579664412),(98,118209916428351),(102,4929086102998387655000152911241247),(103,16308986040),(108,7969808679346547925128),(110,123615100178952994481725446),(111,8966144560948835467414),(113,1282428977981075426743574080069569570738003997),(115,8966176092743565762728),(116,1657421977235554384),(117,118209849376921),(118,38884584370690317482497526735833399322),(120,2535593386648074919168861094264864),(128,16309379259),(130,102816283861146),(133,64683139709085102060847160),(134,330775232309332483936634538074651853545519),(135,8523179475807733686318),(136,56826155070416369027842188),(137,21376513355470718821058533410498766606886332915743),(138,1348736771072827781808897549662970536389245990920125677599),(139,7139987602315543815389450422575136),(140,1909594969401442363),(143,50184158065617565081253314150703292430),(145,106664977359007),(146,15235473559),(147,16308961414),(152,101166882349191),(153,873794545648853134),(154,1040445877024710791),(155,292188911957478237300654211104),(159,10671571079),(164,79167052046361),(169,702645114417979425),(171,114852565098911132782780476),(173,118209446797447),(176,127558852821063),(180,8486470663288825249942),(181,1097763),(182,1094477525465874494),(185,886472062417313241543805296678),(186,13020487814),(187,13020520582),(188,579425458483077222873761701919),(189,1859718),(190,4908803683721263122105289480323096),(191,1393957206962846245367628086171025980195725326),(192,14905419600110310195234),(193,4929086102998387384782522847330335),(194,13020536966),(195,13020602502),(198,69521647185413086368874641),(201,133606166429849),(202,107214464712872),(205,309520677302469799986300674090),(206,127558852329543),(209,291307628951210206546487232402258208997408),(214,71032915212461105579409543),(216,69521204589656106704634006),(220,5821621052191931635180796943777824),(221,181850996863621696940249077494283781157793935129010223),(222,599232499111769447647891169369),(223,127243279689435022388150280),(225,12323366345242449592334),(228,128655411290286),(230,64986588856281901023961222),(231,127008761200815),(232,40379986121140195588435019978798129182),(233,927820695659610193),(236,931004058040843497374166425616),(239,106664977285279),(240,871572053092650589607825170464),(241,2028392006581302911773276692037642),(242,1094477526137552926),(247,13577857559734784491536),(248,128654538801323),(249,7464236253308889878523228207841314),(250,128655344124075),(252,871547570758171732196060299281),(253,8966153551103781183661),(254,93547249999300196087147365191208070012427030149529634),(255,133606435250363),(256,103366442352689),(259,35559384490539993125642755218270822417),(260,302093036845338021764165681199),(261,2535590912581827700594536016633890),(265,4766925861977739339129945073098896),(269,12618090910408098652182),(271,106393072869246211692658720),(272,4505254168279349408327588177830480876245680162),(273,12349202567),(278,1040455773166624918),(283,129206173704365),(285,56220806500687741939089439),(290,2535588437306359771240219344781360),(291,777463220856599546766528233519),(294,96218610016398),(302,480499473612556158816159750003381940535325),(303,1040438178899951791),(306,129205167038598),(308,133053390684339),(309,36907042146544430353019602352787339875549329031202),(312,33617905460457656692193213384403332207935391784977),(314,118209849475225),(315,4192710258115683596989374758854188121261932578),(318,133605831114962),(319,113259362132049),(321,13577312601639481630737),(322,129207784276138),(337,133605092663449),(340,11342651527),(341,16242098295),(342,111226783678668382864080913),(344,8412557564211637756058),(345,547206373955504829937503158304),(346,2575964760952520023793784239921249161732030511),(348,86441553765684210439553055),(351,73148498525821505893679254),(361,6863017550670860615825),(363,330793345231443673427115052677324931055663),(364,8412589098755616546991),(365,127008023134343),(369,1026923531391606929),(373,133603012288678),(374,133605830910137),(376,170160293405068542437554179787337528221713),(377,916112505662633731796509712434),(381,1089997561312190569),(388,896308694488260742),(389,12618104422856248549398),(390,601708379116508194808073011230),(394,1990851),(395,810743601982406702),(396,896341737088615979290546528272),(397,11419342040929535103668986857511643056651175739416),(402,8966158069548157657238),(403,133605092696215),(406,8707921672960638042284),(407,133051376902172),(409,766336078930324716754082707395828365446211651673946284074),(411,118210520572055),(413,12027664488512367419398),(414,279805884528897659532103385105),(415,16242131067),(416,129207784546474),(417,71032730817085111293927597),(418,279807093454717274161278091281),(420,842274297200484497),(421,878305843736838312),(423,69521167673649961148678297),(424,127006613635225),(427,73450914479691097137594518),(428,68176231145489),(430,129207784317098),(433,411078048925834402188981232981037143097378),(434,8377150211930747717907568852140119),(435,1089995916877168809),(437,927828394320977935),(438,4381532844222440085561630317002896),(439,95667176079409),(440,15638077608),(442,16242229367),(443,4908912633025662293595491538763838),(444,39050514704262967259271062511158501521),(445,7969930299079226622057),(447,34156139369260888915304480),(448,101166680875153),(449,36876591353218939564212250),(450,1094495120471548054),(451,1094501718212157608),(452,2474746153907446767214643728531473),(453,36876517651834679495163966),(454,118208238706830),(455,40213812366500622974396603398105841696),(456,7158165459699510853777),(458,119860593524939),(459,569508035079200825903105646654),(461,34760565381074805980643366),(462,2474746159650508637316762334134289),(465,871575681714819895502048051232),(466,73148498426729669305155752),(467,8928728586516641071160),(468,13577312602188029493265),(469,8486529193589360418918),(470,8523422700980246069390),(472,871572053092510978019376693280),(473,581900129635954509170598977680),(474,601709892007956806605470941336),(475,10671546464),(476,702630268863225915),(477,601709891970937217668821123240),(478,8966158076695788839119),(479,106664977309849),(481,6420183078717662928942),(483,5801001905668814834171443130130457),(486,1072111689110117393406265516074),(488,13577366650333038239821),(489,40380067307734735618546556448076406929),(491,871572052945076637018148798496),(492,20771662180298961391694178605603356689),(494,16241442935),(495,2393542236974530736983432948293646),(496,20771479616320842147974504603294384145),(498,8670820997239321985181),(499,711647909250457630),(500,4929207435025917687133635517489199),(501,14027440272),(503,2474746153907446767222890132922390),(507,8966153550553823953064),(508,13208891138769618264102),(510,309520072839564486373655674928),(514,13577366650333038387277),(515,8966171564952333484201),(516,113647956303820501631565852),(520,10201276503),(521,6937183316949163745137512682283054),(523,133055538446547),(524,11419263988320841725134915083391716499481916866589),(525,119854284415069),(526,7969822195093433688214),(529,1053944575707963435),(530,981863890114289680),(533,14362542169),(536,8523413693780991475863),(537,8670987648569691291822),(538,539782360755600386449008476192),(543,6368978705258333407274873697722399),(555,136126905203972540194209550650157849239558),(556,10067427414),(564,309520677302469803284835729470),(567,30574718649206971896302436375672905742),(568,15638143153),(570,14564376728),(571,2535581007247682065363910328057873),(574,124825391341386644368777233),(575,14631256187),(576,6789122479188201242713),(579,986391685037899933),(581,3858483572813645595353783130469797278591082522),(593,12765709898993713274909),(599,2028478672963555933725056765018140),(601,8412710713539151020189),(603,14832844956),(604,106389641527148872540094481),(606,309519165997612314212440637474),(607,100949106403997718168330257),(609,206716105695320),(610,86871888592929),(611,118209849270323),(614,13087531094),(616,13020627078),(617,7505036313164029066113550463688767),(622,711652310518079505),(624,279805582297433748676091838481),(627,194620672491619),(628,1876102),(631,309520375071023889232731373602),(632,16242229475),(633,16242262243),(636,103372086783084842814472214),(637,711652313672720417),(641,16443482301),(658,126452159619177),(661,87421376192536),(662,127008760987814),(667,15704481904),(668,810742502202212376),(669,13872460498570215497753),(677,7626785236216334131110984689573966),(680,15906717900),(682,281774072931037289726258211558292512301078),(683,128656685768782),(684,8412526040113757782044),(685,126454441369630),(690,98967590600816),(693,63145348290970495287153816260730904605),(697,14631010397),(702,13577744959299411337264),(706,16242262139),(709,309522188459726303324369780816),(711,16443654356),(712,16443654324),(713,133605830852786),(721,8966176086145354850458),(722,67299874911782640039490716139254251586),(723,309520677302469797786337919024),(724,63145469517485875394733030925138624592),(725,13909394530112350470186),(736,1094500066193146024),(741,711654512695975969),(742,15704998011),(744,15503736999),(749,1094503917571031208),(753,8929260061855977750671),(755,34230541867963675491598873632262455343),(756,1909593320134000702),(758,1053941280395296874),(759,106390084249006641569333277),(760,14315123789751604543522),(761,14942159955973048975366),(762,99517682008208),(763,15089887040847405711394),(764,1094495120404332698),(765,13577366650333239574576),(766,3481969),(767,302093036476403157883570077728),(768,3547451),(769,104575551798932480008347677),(773,3547409),(774,3772919407673342312013749144502286),(779,264946673646399610962649014289),(780,3514655),(781,302093036365578545264599416846),(782,7158183480144327598234),(784,1842006886103498782),(785,14499591248083033849922),(786,1945622117152964670),(789,8966153550553823977646),(792,1022418832051265708),(793,302093037177474011576182390846),(794,101716503920686),(799,3481903),(801,3547439),(802,16242221173),(803,1089970077414260853),(804,13020487831),(810,16241868923),(812,702614320642777105),(814,13624483974),(817,1097795),(818,14942313105852063088706),(819,1026923531391565992),(820,1097829),(821,10604298270),(822,15436136550),(823,16241442930),(824,15052993570294320398402),(825,1097840),(826,16241303664),(828,10470080540),(829,113809185431598),(830,94905288935628472513347613),(831,10551947470165694996494),(835,3481935),(839,2353044274388768789416092602089520),(841,114363102478471),(842,2332717293200714834256562932154390),(843,1040455773166624934),(844,3514711),(845,15200554017583746711632),(846,104579573324250187450507290),(848,2535603292586240841438117734096913),(849,3514715),(850,54408192786748712834834463),(851,15704572010),(856,1711436585125765173),(857,15705358563),(862,14020088509202183315548),(863,13872514558261908537400),(864,13208620922791976034402),(865,1089970077414260850),(866,702645111263338527),(868,3449191),(870,3481963),(877,454667425350373421740721181635997675683870),(878,287236245069065002984273494086),(882,3416435),(883,3449203),(895,279805582297442751477300068377),(897,309521886338996906153726410832),(900,36225803830871379674033281987005366305),(901,54408008319310178454085665),(903,1094498968963571890),(904,1058470170803519662),(905,133051511119902),(906,1891578921624518718),(908,1927607718643482686),(909,851272699154243614),(914,35666890738839013051064345),(917,1026919683100868776),(932,10201645080),(950,284383374490721734512147088713562060227569061898690594),(954,15772180667),(957,7160289818960266787265264594124863),(965,83571206004825),(967,2535603293493525560509543353925680),(984,12765709902292852490266),(986,12483346490),(988,133605831188693),(989,118211594018951),(991,13825523790),(992,837753100084912186),(993,963869287847886934),(995,14630830170),(997,1089973376754548902),(999,14020088508102268911676),(1001,123615100291544634567647238),(1004,4612203984067488104504),(1008,98967590600828),(1009,102266259095598),(1030,837768498281513018),(1037,127005942472854),(1041,707150362641645626),(1045,127005942292615),(1050,972895727079514247),(1059,106664977383558),(1060,569514683359443849942762373176),(1067,85769423954013),(1069,47523694051143133790194472301361365006),(1072,599228870083402456617487679544),(1080,846777896626552977),(1107,1099011914909573335),(1108,783705507583754289),(1110,1612353544764842051),(1111,1612353544764842019),(1112,32644945066126123295170586),(1113,1026919682966675591),(1115,3383655),(1116,126451421356128),(1117,126454038577241),(1118,10201464921),(1119,98414680301664),(1120,3449209),(1121,8043465042452072341537),(1122,119311240405144),(1123,1094503917638443206),(1124,8412589094907325849775),(1126,35062427851554094177517600),(1127,292185284921751462283242307616),(1128,292188911699210306170766426144),(1129,1693417239149863000),(1132,1860053724232925246),(1133,309519165923766777377276010522),(1135,284755528881373902945917337626),(1136,36876591452316825010290744),(1137,10671546454),(1138,302093036476403155684546822176),(1140,8929151935873978343439),(1141,2892091),(1142,1035907085978312785),(1144,3481959),(1145,86871619870750),(1146,36876591452322322971082808),(1148,299484872981556613827569317472685126836246),(1149,972895730972352647),(1151,106664440488106),(1154,98967590600800),(1155,3547423),(1156,133603213639830),(1157,101166815060103),(1159,133603280773290),(1160,1711436585595797564),(1161,2474746160557867170391029432647762),(1162,12348448791),(1165,15436791927),(1166,810742502202261534),(1167,968389382431170695),(1168,117659422089262),(1169,133603213639815),(1170,91277847263391892245962766),(1172,13020586118),(1173,118208171557006),(1174,1094498968695120022),(1176,1657386792527454249),(1177,702640715700379681),(1178,8412557571908487528583),(1179,11946680455),(1181,968388282986668167),(1183,7896044219949998620695),(1184,14362394710),(1185,1097852),(1186,1035926881885814886),(1187,3514721),(1188,113812541137055),(1189,3383643),(1190,302093036365578554061766344742),(1192,2842939),(1193,3416379),(1194,2580767),(1195,115154685747236362636640282),(1196,1097824),(1198,927820696397815889),(1199,1040449725382910154),(1200,133605830893746),(1201,2170458015767001613512579800506382),(1202,1035929081043288115),(1204,871558452566413900990726783006),(1206,309517654397566396361548759069),(1208,3449175),(1209,1007712),(1210,3383639),(1212,1094503914618167474),(1213,87421443276936),(1215,968390482211700934),(1216,3416445),(1217,14362271840),(1218,98967925784622),(1219,8966086009753686999195),(1221,117658348347422),(1222,1040450275608019079),(1225,14429634694),(1226,842260551895662682),(1227,14430003350),(1229,2535581007247682056356711945732113),(1230,1094504467595583658),(1231,12986944727638753280032),(1232,3383631),(1233,14429708422),(1234,129666223359703027364331542),(1235,3416411),(1236,702645111263797276),(1237,10603716655),(1238,127558852591791),(1239,109412398870107956040917039),(1240,8929260079443331440723),(1242,15503745190),(1243,13208400243661388431398),(1244,6936818046561747853482),(1245,981868288160776281),(1246,11678040110),(1247,134156727763131),(1248,240186966904296145429062623246),(1250,981870487116439579),(1252,232747236229651964539936358414),(1253,12550840490),(1256,34156139337734039571472401),(1257,129206173802669),(1258,7600761199081552486428),(1259,282281160255261575416230772770),(1260,3383659),(1261,37783175123059703584325706),(1262,5801001906877113450976767297970193),(1264,37783285731457754703839264),(1265,3383667),(1266,3039601),(1268,16309305531),(1269,8929206034602898145415),(1273,1089999761073676394),(1274,133050571595792),(1276,86869271273502),(1278,309520677413186296524111855672),(1279,121510196510876),(1280,96768768532615),(1281,2535581007851665260734022372622370),(1284,932333094467453063),(1285,114852565098911132447154205),(1286,129207783759915),(1289,1657386792527913008),(1292,15638143161),(1293,1035941172315086919),(1294,13577312602189237452817),(1295,91278068624314179288088593),(1300,3416427),(1301,122408351372412926619615298),(1304,14698438810),(1312,1612350795918622790),(1317,302086689431369227345535959066),(1318,968389382498336903),(1321,13872483031963125874713),(1326,133603213492374),(1334,1058466322915647686),(1335,118209178165294),(1340,302093036365578545264599449622),(1342,302093036476403157884106948640),(1350,38094512531769952951723853362240288182028896788562),(1351,124826092304153396034289690),(1352,129205167038618),(1355,708130114515660456140170567702),(1356,86441664356061815668711446),(1358,515043509127709532471063355532),(1361,1058470171944542412),(1366,986376289995956366),(1373,1873564523115036734),(1374,2535603293492935206149089749368861),(1375,720663361621205127),(1378,1715938536157069374),(1379,309521886412797393246775640126),(1381,11946762406),(1385,71032509456154577713086510),(1386,2535603293493636268002731140563004),(1391,302093036365578560109281624090),(1392,117659421843502),(1394,1044962122311327951),(1396,2068998919981883390543564107759622),(1402,1035929081311772840),(1410,783714856116535324),(1411,7505368051775523558423482646446162),(1412,1927603868742148158),(1413,133603213639846),(1418,133053390569622),(1419,6420192070523217625116),(1420,111834013685666696307564594),(1422,1089998115900219527),(1425,127008090284167),(1435,8929282601847367581903)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s932943 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x51c3c282090ee1 0xb3c0bc85970306 0x95c16b82510606 0x2d40b382d315ea) (w 0xfc4d58217019a 0x2d604180990b9a 0x17ec24d84d50229 0x226444b88930d7a)) (q (w 0x236438086d5112a 0xacc08a40cd847a 0x226c33a82f2822b 0x15244f941839142) (w 0x24940908ade833f 0x108c40b86250c86 0x284c469819f113e 0x3340de81150306))) (q (q (w 0x284181823d04aa 0xe9412b818f05ca 0x1b540b1821715ea 0x2aec37288d90de2) (w 0xc62066c5cd06ea 0x55a059c0b304e2 0x225c44981158b06 0x2292090c8951132)) (q (w 0x22bc286831b0ad2 0x1c54364852111a6 0x55e46c86f10986 0x28ac1368651053d) (w 0x22841d381831222 0x110c19881571146 0x2ac039830b0882 0x1a64380829304ea)))) (q (q (q (w 0x130c55d86e50e32 0x48413488d90de2 0x70418182cf037a 0x62c0d987cb032e) (w 0xdd446c8701019a 0x444d5821702c6 0x20c01f80990b9a 0x28a405940cd816a)) (q (w 0x2aec36a86190c86 0xdd446c87190c4a 0xfc04c85cd1356 0x23e443140b3816a) (w 0x126c25480ab0182 0xe3c53e8409057e 0x1bc435483970762 0x1022090c37511b2))) (q (q (w 0xf3c090814709ae 0x1b940c185210ac6 0x236455d86d50de2 0xc0c1ba8179047a) (w 0x2bd41d2825704f2 0x334059816705a6 0x26ac10b8083016a 0xfe01f80990b9a)) (q (w 0xdac4c580c10759 0xf8c306878f00b2 0x1e8c4d583e70e42 0x1ea43c987ad0b7a) (w 0xa540d3872a8107 0x26606082750546 0x116c19981d10f31 0xe0404c879b1316))))) (q (q (q (q (w 0x1e8c4d587a90106 0x1e8400887450f2a 0x7742b385050f5a 0xfc3c9801f0f4e) (w 0x91c263898a8107 0x1c34380860111b2 0x12a416a87a90f9e 0x7c3d380830ed2)) (q (w 0x16f400887451356 0x7e01f87930f5a 0x25343ce82b70f61 0x15bc0cb837d0726) (w 0x1b6c27187cb046e 0x84c2fa809304aa 0x1a1c31f89f9042e 0x1b9438c86a30232))) (q (q (w 0x165415a87a71576 0x1eb42de87a90f56 0x58c181823d0f26 0x443a2809f0e36) (w 0x20e01f89ab003e 0x20c1c081871239 0x1e5c00887451056 0x20e00f809f007e)) (q (w 0x1da425482d50069 0x26ac00f87ab0106 0x7e01f87930f5a 0xfa418681bb0f4d) (w 0x1ea414187210702 0x58c2cb88d90daa 0x443a289ab042e 0x1e943c987ad0b7a)))) (q (q (q (w 0x1e72041c03f003e 0x95c181867d06f2 0xb4c1868af504a2 0xa0c3e787210f4e) (w 0x1b54380860112d2 0x165c46c86250d52 0x1da425482d50f52 0x1d144d582170106)) (q (w 0x1eb42de87970022 0xfc00f87a50f26 0x1ea40de838a8107 0x443a2821713f2) (w 0x20c3d587ad0b7a 0x1e4c00f87a51356 0x7f41b1401f807e 0x1b5438089310d62))) (q (q (w 0x26bc36889d90c86 0x13b43b081dd0a92 0x26ac282838709c6 0x7dc3a787470eb6) (w 0x16f415282a10a72 0xa9c3b1874d0ece 0xba01fc011003e 0x9040df822b001a)) (q (w 0x162430281810332 0x10142d786230cca 0x190c23184670506 0x1c5402386d50de2) (w 0x165c29088d90c4a 0x26ac3b1803f0ebe 0x1d3c3a3875b0532 0xa94150853903ee)))))) (q (q (q (q (q (w 0xa9c3a687670b7a 0x280a006c011003e 0xd42eb8a2b04d6 0x1b9446c87010b06) (w 0xbe2de85951576 0xfe0c08a030b49 0xb443588549005d 0x16bc2908529007e)) (q (w 0x118c23386f10e02 0x160c3b187d911b2 0x26ac00687650b2a 0x1d3c3a3875b0532) (w 0xa94150853903ee 0xa9c3a687670b7a 0xcf2006c011003e 0x215c53e401f8486))) (q (q (w 0xbe46c86a90762 0xd2201fc549158d 0x248c3a44083831a 0x216c0ea82b08127) (w 0x26ac02e81f900fe 0xa44013818680ff 0xe0417180330a72 0x1d4403f871d0692)) (q (w 0xffc00140278eba 0x324031804307f6 0x29e42b785710016 0x2ac12b89290c36) (w 0x6240d380330522 0x1d443a382af004e 0x1aa4081874f0eba 0x190c38c861911b2)))) (q (q (q (w 0x16dc55d86e50c4a 0x26ac00680930eca 0x160c2ca80110ec6 0x4400680930eca) (w 0x16640b687648007 0x1044078400b8b2a 0x85c0ff876102da 0x443b3800d1356)) (q (w 0x87c1c9895e804f 0x1aa41e7842b0ec2 0x17fc53e803f0eae 0x16dc2c180e311b2) (w 0x12a400580270eca 0x85c3b180030e86 0x1d1c3ad800d1356 0xe00887670e9e))) (q (q (w 0x1b5414180830e39 0x24c3b285b711b2 0x1d7400689ab042e 0x443b1875f0b2e) (w 0xfdc08080548017 0xe4c29f404384ce 0x1aa42a38761043e 0x2364563803f0eae)) (q (w 0x13c42db858301c6 0x1d0c25480430eca 0x1d7c2cb87630016 0x344d582170006) (w 0x1d9c3a787470eb6 0x166401340038022 0x344d5821702da 0x1d5c07b8742804f))))) (q (q (q (q (w 0x9c164849d0952 0x14e416f876704ce 0x4400182a1054a 0x208c1644027801a) (w 0x42c22a80ba8087 0x160c2ca807f8fb2 0x26ac01387650b6e 0x4400182990ece)) (q (w 0x16dc2c188f4804f 0x1484041c1fb0eca 0x1d8c013875f0b2e 0xa84152853905be) (w 0x344d580030532 0x6a001c0110ece 0x1440d78a5d0042 0x15435285390e92))) (q (q (w 0x50413381ff0392 0x6e362814d0e3a 0xb8c01986490521 0x9e17083030702) (w 0x1654013829900fd 0x6c3b285b70b06 0x1c743b3875d0ea2 0x6e3628141029a)) (q (w 0xa8415280830a71 0x165c290800b0532 0xb843b1801b0ebe 0x85c3b380030d8a) (w 0xe00680111356 0x2c2c005c31502e9 0x1fe3ba84d08037 0x145a041c19509a1)))) (q (q (q (w 0x22049c1a70396 0x20c1c0822b00ba 0xc0c11e86250c86 0x161410b81c905c2) (w 0x13cc049852d032e 0x58c18183dd00fe 0xf72049c2a705c2 0x266153882b0036)) (q (w 0xc153882b00fd 0x12a43c040b3801a 0x1a9c25486bc816b 0x250c339866f0cf2) (w 0x161446c87010177 0x6c04980990166 0x3400182a71056 0x2d435e401b9356))) (q (q (w 0x1f842b285ed0e56 0x7bc39c40998d86 0x36c094805d0167 0x7840d1883e816b) (w 0x1f82066c8d90d52 0x1562071c6c30b6e 0xf8c42b40f18f02 0x1bc453e88e503b2)) (q (w 0x218a081c37511b2 0x1cbc42f8779040e 0x4861ba810308b6 0xe4c24b89ff0931) (w 0x4a425f80db109e 0x1ad435489071342 0x1cfc254805d09b6 0xcfc2db8789112e))))))) (q (q (q (q (q (q (w 0x11f435441578b0a 0x22643a081e110a2 0x33a0abc45b02ae 0x7ac12a416d854e) (w 0x58c181417986ba 0x11540d8418f85c2 0x65609081030182 0x13c41538179031e)) (q (w 0x67e1538775077e 0x64410180b50561 0xa9c0c7823d04aa 0x1b541538195042e) (w 0xdd438c861911b2 0xc00d816d033e 0x2d610b89ab001a 0x19b20cac8ed0bf5))) (q (q (w 0x67c153818f0226 0x26ac006801b02da 0xc05a82a9042e 0x19421680d48227) (w 0x115414a844f038a 0x44c09081030182 0x6c0b682a7016a 0x1964d5800d0006)) (q (w 0x14c05e80310901 0x59c153838100fe 0x116c054809c8063 0x14c442856f08aa) (w 0x94417186c30c8e 0x95c0b38375054e 0xb04142405384c2 0xc4029830305be)))) (q (q (q (w 0xc60b384f1054e 0x191c2f682f31109 0xd241c082e30d86 0x276130825706ea) (w 0x26402982df0605 0x2bd41308031013a 0x2ea018c167054e 0xaa4129818f00fe)) (q (w 0x1c0437280650062 0xa9c46c8abb0de2 0x34001816d06ea 0xc600d82171356) (w 0xd0c0ab834f002d 0x38c0f583411546 0x2bd40bc8261031e 0x161419f84f1054e))) (q (q (w 0xc00d816d0062 0x5e10b89ab001a 0x21c2029c2a900fd 0x59c071806585be) (w 0x14c57a801704c2 0x6c0b680310b0a 0xc153800d042e 0xa9c4158092802f)) (q (w 0x7bc02981788063 0x1b5401884f10e72 0x16542db823d11b2 0x172c3a0873f031e) (w 0x5b40a682a71356 0x85c0068003002e 0xd2436a80e88127 0x1e0426b88d90a42))))) (q (q (q (q (w 0xddc0718565110a 0x26ac57a82610cce 0xdd4006814100ca 0xb3c56a4099842e) (w 0x1e14262832f0f0e 0x14c0c783030b0a 0x6c1ba809904a6 0x5040a3816d0126)) (q (w 0x26ac00182a7002e 0x20ac3354003801a 0x236436a82830f4a 0x26ac39087a90b2a) (w 0x7943d587ad0b6e 0x340088745054e 0x20ac0c340178006 0x94c171891d15ea))) (q (q (w 0x59c032804d0606 0x5c15387970f46 0x4400680030e8a 0x167c42e4003842e) (w 0xc44268400d9126 0xf1418784d08023 0x12a44ea40178022 0x30c00b401b92ba)) (q (w 0x6c472404d857e 0x12a44d4401b94fa 0x54c00d83d70f16 0x2742029c8d90d52) (w 0x17ec1dc40938a92 0x1e1a04cc1dd079a 0x9fa04ec71f07c6 0x239205ac3cf0796)))) (q (q (q (w 0x217a06ac27f0e12 0x1de2071c8950b3e 0x1cba074c7830b3e 0x34071859f1336) (w 0x27425482d514fa 0x15244b6411391da 0x239400680e301d2 0x167c1ce400d8226)) (q (w 0x1d0443188991146 0x204423b881281c7 0x1734071800d0e52 0x29f2006c1530856) (w 0x23b404e84a90b2e 0x1e1c121809881d3 0x224a04cc71f0f0a 0x26416a82470b2e))) (q (q (w 0x1ad435786010bfa 0x3a607484df11ca 0x228c12185971299 0x17343a084231132) (w 0x204c12180928227 0x24e3a687291022 0x26ec04b89510cf9 0x55e0498816812f)) (q (w 0xa0c38e416d805a 0x1f04178417988d6 0xb43ff880b0f66 0x1d0400f88a2833f) (w 0x2394254809c8347 0x26604e80988363 0x5a04ec1590765 0x9fc43783930d26)))))) (q (q (q (q (q (w 0x165c47289e1079e 0x88c26841bb912a 0x166447241bd827a 0x6f406184d0837f) (w 0xc540018159038b 0x29f4219857283a3 0x6bc268401b8036 0x6a0f2c0c7052a)) (q (w 0x6e27682170b32 0x200c121806102fd 0x17742de87291026 0x1840b083c082ff) (w 0x1d040d188510a3e 0x78435489a102fe 0x6c23f843304fe 0x10ac276852f042e))) (q (q (w 0xc5400181e500e6 0x29f200dc1d102a6 0x12a42c541618362 0x1dc4409880f07c6) (w 0x5fe0b085bd0e52 0x68e45185250345 0x31c0b48a4d09a1 0xd1450682268363)) (q (w 0x180c39841e18486 0x252c0f087290e3e 0x136c35a86a90c86 0xfc420785750ae6) (w 0xa4c14a81970362 0x177448d81bb018e 0xc5400181a302fe 0x6ee00d81d102a6)))) (q (q (q (w 0xe141f88257012d 0x10ac06381b10526 0x11543c589a90f82 0xc54001801b0376) (w 0x4d400b401b83a2 0x1cc0df83cf04fe 0x25e2e681530006 0x21b406d888701bd)) (q (w 0xb5433e82bb048e 0xa4c12b80930132 0x287c45140998c02 0x17f404c87410846) (w 0x137c35a86af0c86 0xa54192819704fe 0xc04b80c70526 0x6c2e681d102a6))) (q (q (w 0xe8c475867c812f 0xe1412b83251376 0x1f0421580c70526 0x25c22a878b1352) (w 0x25e0e881530006 0x26ec33e89510c05 0x15cc04980e91352 0x65c1f8840f0226)) (q (w 0xa4c14a827d04ae 0x3435980c7125a 0x54c00d85cd012e 0x1342006c00303a2) (w 0x13b446385170056 0x7c28f8521101e 0x204c3e0809302aa 0xb43a688170e52))))) (q (q (q (q (w 0x272006c315001a 0x5c13f401b82f6 0x195403981bf079e 0x31c4cb81bc802f) (w 0x2661ac8740812f 0x10ac0be8155002d 0x14140ac80970012 0x5e0068003163a)) (q (w 0x2660b0809911c9 0x31c04640df8caa 0x37c1558599011b 0x268c21540df8006) (w 0xc0068b1d01be 0x9fa00bc01702a6 0xc26f83cf009a 0xab40be404d842e))) (q (q (w 0xc6439c40df82aa 0x25c215804d01be 0x13c40018159013a 0x1aa42f486cd0bfa) (w 0x85c00b837511b2 0x22f2026c00d0caa 0x54c08188bb02f2 0xdd42f485fd009a)) (q (w 0x5e0068655002e 0x14844078b1d0035 0x5540cf801f0ee2 0x205440987c10126) (w 0xb43a688170e52 0xc10b800d002e 0x57c18a81c4801b 0x13440d781de802f)))) (q (q (q (w 0x1360618abe803f 0x24e00180170019 0x16b4336851f0a29 0x1c5446085830716) (w 0x1cc187859d08ba 0x5ec337809709a2 0x1343da802d0ce6 0x160c1c5409d82be)) (q (w 0x250c04e874881bf 0xc006815f009a 0xe32006c0930caa 0x107401d406b80d6) (w 0xc74190847301ae 0x4f411184d11326 0x34a049c15d0172 0x9ec18e832108e6))) (q (q (w 0x88c268809704d2 0x57405c813d0526 0x27c01d897a813b 0x178c134827b063a) (w 0x4f4149822309a2 0x124a01dc15d0172 0xc84188831f0976 0x5c04e40d38626)) (q (w 0x36001800d0126 0x2760bd828b12c1 0x116407a85990869 0x554016809d0272) (w 0x243da894308d6 0x56400682a70e92 0x1c240df409d8006 0x11fc0b6842b04fe)))))))) (q (q (q (q (q (q (q (w 0x44e276838681d3 0xb405bc0b70e99 0x3a4089891b01aa 0x11fc14c842b00e6) (w 0x3b62cb80ec81d3 0x252c244859710d5 0x3b446184d90d52 0x2364461869a81db)) (q (w 0xe5438880ed11ca 0x145423c88490646 0x28641f8840b0aea 0x31422887bb08aa) (w 0x11fc14b827f01d2 0x36c07a8023004a 0x30c5048139027a 0xc10b8159013a))) (q (q (w 0x3415282a70532 0x246c0bf81a28047 0x146204ec1530856 0x1bfc3c140e98aea) (w 0x32076c7430f0e 0x166404c413585fe 0x44c2e68157005a 0x54c152842b00e6)) (q (w 0x55600682a70046 0x4e44c9898705b5 0x8c0018155018e 0x103c3dd4155826a) (w 0x4e409e80ff1326 0x2dc016809d018e 0xc011813502aa 0x8e00682a70532)))) (q (q (q (w 0xa9418a81850b81 0x57c02680ff89d2 0x8e00680030046 0x22c04883730079) (w 0x250c01687d8807b 0x10ac045c66f0f6a 0xa640018b1d1346 0x246011800d054e)) (q (w 0x55606385e30279 0x282409c80f501a9 0xb404e808b0186 0xdd40aa842b016e) (w 0xc10b81350122 0x195400682a70532 0x1ac21540918046 0x2440af804d0116))) (q (q (w 0xa6415380230006 0x1a543e3400d801a 0x8e055866f11c6 0x15a035c8e90e7d) (w 0x14aa045c5390c8e 0xb415d40918172 0x3d601682bc813b 0x19f209ac02d0c41)) (q (w 0xb44924155805a 0x5b644283aa82af 0x78a0bcc59914a5 0x99c4bc416f82de) (w 0x5fe17789dc82fb 0xf1a0c2c5c70411 0x171421f419f8996 0x6f626783ee8377))))) (q (q (q (q (w 0x15aa051c02d0145 0x16741b241bf805a 0x7460c58406838b 0x60a0efc02d0bcd) (w 0x219c3bd41838b2e 0x78e2cc827683c3 0x5fa0f2c5950441 0xbbc0cf417f8992)) (q (w 0x6ee01681ba833f 0xf620dec2ef0379 0x14dc0c141f98b72 0x250c2db86a08307) (w 0x7f633786790012 0x1caa103c54b10a1 0x272c2a082c70a02 0x4e403c813c8413))) (q (q (w 0x4bc17c82c880f3 0x87e17f82670526 0x191c07885491415 0x16142f685650fc2) (w 0x19a4178894281e3 0x19e4004816b0cc6 0x161404c866f0ce6 0x5640a0813f00fe)) (q (w 0xaac0ae842b02be 0x4fe001800d043e 0x2252110c0c302ed 0xf8c0ec42278306) (w 0x158c290889283b3 0x2272123c1d90bf6 0x229439f88a108ee 0x136c0f08a4b07f6)))) (q (q (q (w 0x1cc21582ab0132 0x36c0ae815f0282 0x3e42b9821f067e 0xc0ac800d027e) (w 0x252c34e81e084ab 0x13c435481610a8a 0xb1400f84db0346 0xa4c3ba842b0556)) (q (w 0x3e419f857304aa 0x50409f80db025e 0x87c0ae815f02b2 0x155a097c003001a) (w 0x147c28a832b0782 0x213209fc5630ac2 0x4fc39e889b12c6 0x1c8c12e413f84fe))) (q (q (w 0x90c076873f0e6a 0x1abc2fe81d9048e 0x3b60d186ad1182 0x2072097c2ff025d) (w 0x68e18388370082 0x1d0439f86bd0e75 0x19d40bc42438486 0x8a123c76310be)) (q (w 0x8412ac0b90856 0x9a62b9813b0272 0xfec39f82831141 0x2640f080731362) (w 0x17f42b985850556 0x9ae21581170d5e 0x9ac00f80070175 0x1aac0f089811496)))))) (q (q (q (q (q (w 0xc2158099022e 0x9ae2b982ab0b0a 0x1aac4c082230175 0x9b6001813d022e) (w 0x35c00c845b1281 0x2e409e826d08aa 0xc13480db04d6 0x80c0f8426b825e)) (q (w 0x3cc17083030596 0x4e401084d084db 0x9c607c8a310276 0x2e409e82231265) (w 0x9c4135827782a6 0x34001821704da 0x95409c426b825e 0x237c5634255809a))) (q (q (w 0x250c33785490b06 0x265435386731282 0x1342c2825501b6 0x54433c42798556) (w 0x9ee02681390122 0x19bc05d83fb12ad 0x9ec06d89951282 0x9b4138857304f2)) (q (w 0x85c135804d0b0a 0x2ee097800d0006 0x250c33788df02c1 0x36c15589951282) (w 0x30c111813c82c3 0x15cc19f842b02c2 0x34001812f04d2 0x250422d816084d7)))) (q (q (q (w 0x2e409e822302c3 0xc2b9826904d6 0x9ae19f812f001a 0x3cc17087750c39) (w 0x88449482cc84e3 0x28c409d81390042 0x9dc135402181f2 0x4bc05d802104e2)) (q (w 0x29f2135c003001a 0x2504337845b11be 0x13412a80db132a 0x234c33642558556) (w 0x24434f80331182 0x160c1fd81510912 0x19bc33c84e908b6 0x265433989411286))) (q (q (w 0xcfc12a827b01b6 0x9ac032804d0ae6 0xc05d82710042 0x34067812f001a) (w 0xfec035813e8123 0x292c0618a0900e6 0x13cc13480db02c2 0x90c35785fd1342)) (q (w 0x68c07686ab1302 0x15cc0f086a912ea 0x91c15585850132 0x10ac08b86ad1182) (w 0xb22035c29902a6 0x3cc17081390516 0x244153806b0177 0xc006812f0042))))) (q (q (q (q (w 0x19e40a8874880d7 0x134010857304f2 0xc03580bb01db 0x244153812f001a) (w 0x15741bd832880d7 0x7ac2a185470a9e 0x122c045837d0322 0x14c1238019004a)) (q (w 0x10ec09e827f07d6 0x26844a585fd1182 0x29400380c31412 0x1aa435786ad082e) (w 0x9a426d80db02c2 0x2ec0a98573096e 0x10ac23a82a50532 0xaac1508591054e))) (q (q (w 0x4bc010833f0122 0x66006806b0006 0x15cc12a82650e15 0x24415382a1054a) (w 0x34010833f00d6 0xc0978019009a 0x4bc00680030176 0x24dc0bb40198122)) (q (w 0x1bc18a82df121e 0xc048801904ce 0x88c0ba4019801a 0x10f426680c7052a) (w 0x27ac4d140539256 0xa5402980c701f2 0x1ae17f8053818e 0x1e400c800d0006)))) (q (q (q (w 0xc00c80c7001a 0x7ec0d780fe80f3 0x2974149806f05be 0x64063807904ce) (w 0xcf2001c003001a 0xc1db400d8a42 0x16b425e85d68033 0xa6c46089810956)) (q (w 0x1f6438a8abb006a 0x160c2db802d05aa 0x21c08486bc80f3 0x1b8436b860b1302) (w 0x7e4030856107fa 0x22a4399884303a6 0x1862a48583042e 0xf3c43d8a6d10c9))) (q (q (w 0xcac27283fb1086 0x14342b883a90ac6 0x22dc4f185fd0a1e 0x21e42d686f10df2) (w 0x95c0cb801f1172 0x6417f8293052a 0x57c45488270e66 0x21fc2c185b7042e)) (q (w 0x260c42a84111102 0xc43e800302ba 0x161c14e83e08033 0x16cc2af85630b12) (w 0x152408640878b5a 0x22e2de802d05aa 0x231c28b802b12b1 0x22e4045887b09da))))))) (q (q (q (q (q (q (w 0x17f446080870a3e 0xb408c85bd0e2a 0x22a400c821f1012 0x5643be821710fa) (w 0x1d64412815f0e66 0x57420889830f92 0x66001888110aa 0x16dc4d386e51519)) (q (w 0x16b4283856c8057 0x25d44f188c10082 0x1061fd87010e0e 0x1ccc454805d023d) (w 0xa9c0b3808b842e 0xffc57440918282 0x1104221806700c6 0x2c40cf85270256))) (q (q (w 0x10443ac838b0b5a 0x236437887c9104a 0x1c544b88625120e 0x18fc483809100c7) (w 0x16dc0a085e90c4a 0x21fc43e80030b06 0xc42a879f1102 0x19e15580191356)) (q (w 0x152435e81070bad 0x202407b8104814b 0x16ec2de88bf10ca 0x26fc28182c8820b) (w 0x23e440483f104ce 0x36c4e280e10882 0x1df438c8a790d32 0x1740b28732820f)))) (q (q (q (w 0x2c44b9861b020e 0x26ac0a0842b0eb2 0x643cf898310aa 0x2022083c00300ce) (w 0xa4c094826701c2 0x186c38c80ab0c32 0x21f445489c88213 0xa4c14880ab032e)) (q (w 0x1df402e8109117e 0xa9c0b381630e66 0x260c3cf8881020e 0x26ac0a08003042e) (w 0x125200cc0670032 0x894286406781f6 0x22a07dc4e50a6a 0x17a438c863f0c32))) (q (q (w 0x2a62083c9ab0f3e 0x3ec46c41178162 0x284c36a88b713b2 0x256207dc5b70a92) (w 0x210c27c80ab1412 0x1b74378833512ea 0x215443283fb11a6 0x88c4ac411f90fe)) (q (w 0x10ac05c82a7027a 0x47e43e8021023e 0xe2c21582a70125 0x16dc08f8809005a) (w 0x21f443f88810b06 0x1b5c2be81c4823f 0x18435e802b0e02 0x160c3be8573029e))))) (q (q (q (q (w 0x85c45487331102 0x9b2030c86507f6 0x85c43d80610176 0x2a3a030c00310fa) (w 0x5e430e86f101b6 0x209c00f829905ea 0x4ac13885728257 0x64215875900c2)) (q (w 0xfec44085830b6e 0x186001885510ca 0x8403082a7003d 0x21e443f88270556) (w 0x1860018019023e 0x27c00d82b510f5 0x42c03c82990efa 0x2094155842b0eb2))) (q (q (w 0x22042c185b70f92 0x2c7443e88a910fe 0x85c00c811f10f2 0xc0308809005a) (w 0x6c153803a8037 0x256200dc21700c2 0x6fc432403b809a 0xc01d801a809b)) (q (w 0xf3c0e2401b8032 0x2c44d28b088077 0x1e7c432842b0eb2 0x1864d5885510fe) (w 0x47e02387d90a49 0x18600d800300c1 0xc414881c115e9 0x128c2b8877d04ae)))) (q (q (q (w 0x2c2438a86a30dce 0x1e7c43283fb0b06 0xc0c039887f1102 0x26ac1558003042e) (w 0xd2095c2a7067e 0xb8443f88810ae6 0xc030812b059e 0x4ae00d89ab0032)) (q (w 0x4b422f801308ad 0xa4c05584f9088a 0x95c12d839f0942 0xfec2b8848d0912) (w 0x2194404858301de 0x21d443f88810f3e 0x186403988250f92 0x1c644b886e7134e))) (q (q (w 0xaac00187151576 0x4ac19f801b1356 0x1df2009c061054e 0x5240a188b9004e) (w 0x42c03185ad0532 0x209c43b842b0eb2 0x2364378800310aa 0x754170848680c3)) (q (w 0x1740a282290efa 0x85c39988a9020e 0x17a431f80030f3e 0x6bc0c3412b9356) (w 0xb8c482829115ea 0x4be413887704a6 0xb7448282a912b1 0x4ac032812f0606)))))) (q (q (q (q (q (w 0x160c2db8061054e 0x21fc440879f10fa 0xaac00c8003042e 0x186009801b1356) (w 0x7ca095c1431531 0xc0c257823d0742 0x24140f182e5158e 0x11041c0809f07ea)) (q (w 0xa743be88b90a4e 0x2c40a482990536 0x18c08580790b5a 0x1bc436a842b0eb2) (w 0xaac38a897111b2 0x202443a87c9104a 0x18e001887f0b06 0x1f2c2fa82e50605))) (q (q (w 0x514115877d032e 0x1ccc454808b00ba 0x2bd2045c87d042e 0x3841c1825706a2) (w 0x209c10b82d50217 0x134405e80d0825f 0x146a044c11b0112 0x23c1b48471051e)) (q (w 0x21ec14380d901a2 0x12cc35e858f006e 0x284044849b0962 0x94c482812f0efa) (w 0x195410b830304a2 0x202443e882710ee 0xa9c001887f1102 0x6241b3832c806f)))) (q (q (q (w 0xf94085877c8113 0x151c2a4887b0112 0x22c01b82cf0bae 0x20242c18063054e) (w 0x21fc440879f10fa 0x18fc30c8073104e 0x23642f487190e02 0xaac00c8003042e)) (q (w 0x4c23d801b1356 0x22e2009c0610caa 0x1d640438443033a 0x260c3e488250856) (w 0x219432e85a28037 0x55c06d80ef10f6 0xaa43cf805d025a 0x25c430c801b0126))) (q (q (w 0x1c642fe863f0de2 0xb408c88d90e2a 0xa5440488bf0156 0x21f43998b0b1596) (w 0x72c0e089831102 0xc0c039823d04a6 0x4c00c8003054a 0x1ac427a89d68037)) (q (w 0xde2a489af1262 0x80c31581ff03e1 0x24dc4ac406185fa 0x28a455d82ef003a) (w 0x21ec2dc85490a6a 0xc0c176817d09c6 0x99c48781d500c2 0x1860018881042e))))) (q (q (q (q (w 0x152415a8a1310f1 0x4642fe85bd005a 0x176c1dd406390fa 0xf2a044c2fd062a) (w 0x210c1e780110446 0x29041d485630656 0xd7443c88b909c6 0x80c11b87330072)) (q (w 0x21ec0448251041a 0x85c11e82fd00c6 0x202408c88f10bfa 0x260c43e80131102) (w 0xdc43d40398006 0x11c45c85210226 0xa9c2e0842b03ee 0x1c0401c83030532))) (q (q (w 0x46446c85fd0d9a 0x184404802d0b7a 0x1f244c1888110fa 0x159c00c800310ee) (w 0x11a00dc01b0026 0xde48d842b1172 0xe60c084ad0cc9 0xb7c16e81d11209)) (q (w 0xb4086406185ea 0x16e42a480611012 0xc44082cf10f6 0x44154842a80c3) (w 0xcc42a184ef0716 0x21e45098a410a8e 0x75414284e309da 0xb43e48825079a)))) (q (q (q (w 0x46447885fd0b7a 0x6244c1888110fa 0x2042f840118366 0x26c14d8339043a) (w 0x2c443c80370886 0x159c2158759076a 0x25c443a87c9104a 0x186455d89530e2a)) (q (w 0x6cc4c1802d0e32 0xf4a031c79f047e 0x22a400b80630326 0x62c0c482e90022) (w 0xc5403982cf042e 0xb444085bd0c4a 0x21f403080cf1012 0x260c009801b05ea))) (q (q (w 0xd6c54e40118006 0xa7427783cf0e66 0x284c1c58563010e 0x21e445c8037041e) (w 0x17f43e488250776 0x16f446c86f10232 0x10ac4c18809005a 0x84414240178eb2)) (q (w 0x74a031c4ed133a 0x554432839306f2 0x5c12b89d30ac6 0x18c57a83bb1172) (w 0xb3c10b83cd03aa 0x4642fe8625062a 0x16f455d895310fa 0x260c404802d1102))))))))) (q (q (q (q (q (q (q (q (w 0x150410c83f8802f 0xdc10282110136 0x85c1dd88791172 0x254c43a82cf0ace) (w 0x260c404802d1576 0xc542ed823f0482 0x202408c88f10b7a 0x18e43e89831102)) (q (w 0xde4040c15510c9 0x64c57a83bb04ae 0x1df400b88a900c6 0x2aec4a9801107ca) (w 0x33c404802d0b7a 0x260c440887d00c2 0x85c17a82f7062a 0x6c00980190006))) (q (q (w 0x25d410d87ec8023 0x5e22d81fc8027 0x14078845b0081 0x5b43e186470d86) (w 0x21dc12485850556 0x16124866704c2 0x223c44582451109 0x95c33386451122)) (q (w 0x22642c188968033 0x23344fa867509c2 0x14942c182fa8037 0x1ab446888c10b66) (w 0x109420d84b907c6 0x1394489401b8036 0x21e4432858307f6 0x215443f887d10f6)))) (q (q (q (w 0x2182020c5851102 0x10400d80e313c2 0x221a00dc5850556 0x14b200cc6670032) (w 0x7b410440418356 0x1ca4006880880c7 0x360168813101e 0x1bc424e81d910dd)) (q (w 0x236453e80e311ca 0x37c43c40878556 0x226440887f10fa 0x23e402845b1011) (w 0x10aa006c02d001a 0x9fc06688e502c6 0x1dd447f40938282 0x3f4164409b83da))) (q (q (w 0x152427285aa8143 0x11c08f82fa819b 0x18c124809a808f 0xcd459b880280c7) (w 0x25d400a8443100e 0x11842c188d30de2 0x2054409880f127e 0xaac3a68805102e)) (q (w 0xbc43b8401589e2 0x1ffc3d988090e52 0x205c40a88131016 0x7b414240d1805a) (w 0x1e43ac40d985be 0x2af441287c910fe 0x1eb408b876680f3 0x1bc430c840900f2))))) (q (q (q (q (w 0xc5a03cc8d90e32 0x38e3f182dd05be 0x214450d805f07bd 0x218c3d687410ece) (w 0x202430c8a9681e3 0x48438c879f0efa 0x1e7a07ec655001a 0x42e2e587330cb2)) (q (w 0x3f608582ab01f9 0x1e0a023c047074d 0x239455e88ed02ca 0x202455e8770821b) (w 0x43443c4117902e 0x3ea086c1411132 0x21e4440887b1172 0x3ee1ba887f10fa))) (q (q (w 0x3ea08dc05d08dd 0x1b0414840fb8006 0x47e36a8257116e 0x6dc025827302dd) (w 0x14cc29a85d70b5e 0x27644c088c10a1a 0x1b5436b86d9116e 0x152427285830abe)) (q (w 0x1fd43fd87f70a42 0xdd43fc87f10ffa 0x57c1b7412f8b0a 0x220408a887a827f) (w 0x4562c2887f10fa 0x26ac46c87010006 0x26aa0a2c3750b0a 0x27942b8414f818a)))) (q (q (q (w 0x16dc12b83f10752 0xa4c0b485831172 0x21fc43e88811086 0x57c063813f0e66) (w 0x22e44fe413f86ea 0x21fc43e88810b06 0x7242c9415586ea 0x25fa0b0c2670d66)) (q (w 0x25120b4c30f0642 0x159432385af0a42 0x47c509417986ea 0x139429085490d1e) (w 0x204c408880f0b06 0x47e0168817102a 0x14341af86770675 0xe6c1c4805b0fa6))) (q (q (w 0x225439e881309ca 0x1b2445088331136 0x16e53c861b0e2a 0x5460a8846b1579) (w 0x13643f804d0ef9 0x16bc2b1820b0ab9 0x62629088ad115e 0x17dc35c819902e5)) (q (w 0x16bc2c486710cca 0x17f447886f107a2 0x46446c846d08ca 0x1f242cb804903ee) (w 0x1d6445c8843104a 0x16f443c8875120a 0x62e1f1813682e7 0x1ca42c1852108d6)))))) (q (q (q (q (q (w 0x2054407874d1012 0x1194501876c8323 0x66614e829b08da 0x1ccc3cf85970235) (w 0x21f443c88a9020a 0xc0a0816502b2 0x8b40e38430820b 0x45208dcae50d2e)) (q (w 0x202416a8595158a 0x1954440877d10fe 0x27e152809e822b 0x67621e84cd003d) (w 0x15cc1be840f0925 0x152446d88b10936 0x1e7c43d82d501c2 0x2720cfc77d1012))) (q (q (w 0x46a04ec2d501c2 0x1144c641a3824a 0x4f407c8993123e 0x21f2022c0c70272) (w 0x79207cc881033e 0x75c15b85290be6 0x8a409485af03b6 0xa6405780ad02ae)) (q (w 0x190c48386f10dca 0x236455d846f0c36 0x16f42ca85830c4a 0x185c1de8864815b) (w 0x23621e808c82af 0x21fc45481490159 0x21d441287c90eb2 0xa5a056c7e31012)))) (q (q (q (w 0x6bc1a98a1901d2 0x4f422c87bb131a 0x3a621e80c7012e 0x67e40481df10f5) (w 0x6ce152824b04bd 0x6de3fe80031101 0x21920dfc4551069 0x28c12b80e50e1e)) (q (w 0x165c16a81dd030a 0x6dc43c877d10f6 0xc2e686b31012 0x1ee413e40a38fc6) (w 0xe2a033c40f00ce 0x763d487a5003a 0x25643df852106fd 0x6ea072c6730cda))) (q (q (w 0x229c2bc886504ae 0x180446085af0b02 0x165c2e386250e2a 0x21e443d879f1172) (w 0x616359880910fa 0x6ee3e1845b1209 0xa541958197136d 0x70606082a708a2)) (q (w 0x251c39385ef017d 0x16b409b86fb07c6 0x1fec3f785210b06 0x4457087f50ff2) (w 0x2fe1ba8141036e 0xd8401c406b80d6 0xfc3be82730842 0x22e42c1814508d2))))) (q (q (q (q (w 0x5540448241047e 0x20943e4887b020a 0x3ec43e887f10ea 0xdd40db80031356) (w 0x12a458b40398b0a 0xfe0a08703026e 0x12a4235825d009d 0x5940b3876f0e96)) (q (w 0x152401f83e30e4e 0x1fbc3fb85210b06 0x1f943fa87f90ff6 0xe400087f10f5e) (w 0xdd40a081b70b0a 0x13e0cc87588073 0x41c4c085fd02ce 0x160c0448abb0bd2))) (q (q (w 0x1f240aa88b912e6 0x21f443f8875104a 0xbfc0a080031356 0x7ac49a40fb86ea) (w 0x1d2c2a080c100fe 0x4dc01f846b0a8e 0x1fe43f982ff0282 0x51600085e10fde)) (q (w 0x1fa4393893b1379 0x5141e783d507c6 0x1fec3f785210b06 0xe407d87f50ff2) (w 0x13c41ba80bf00d6 0x267a01cc2ff036e 0xf0c087876f04ba 0x1ebc3f8814102b2)))) (q (q (q (w 0x1ae3f787f90fca 0x14543a5832b0e49 0x4dc3b7851f02c6 0x40a083e305e2) (w 0x160c3f287af0fe2 0x5162548418817f 0x86c12b81af0085 0x25d44f1856f0a36)) (q (w 0x1aa4271851f0656 0x2fc05881370e4a 0x1c9c3a583e30972 0x5143b7816502c6) (w 0x17842c1806b0f22 0x1f943fc87fb0fde 0x2b8400087f10f5e 0x6dc03980110556))) (q (q (w 0xe417c8141055e 0x209c17f801e80d7 0x1d4421401f8006 0x13cc43d811b014a) (w 0x260438c86190b06 0x16dc43e85951576 0xb6c03f407590fe 0x372052c63307e2)) (q (w 0x1a40de8129015e 0x139c08d86bb1086 0x1d429780a509c6 0x59c30c877d0eb2) (w 0x1e7c083871902ca 0x16542c1801f1356 0x21fc41287c90b6e 0x5040db800310fa))))))) (q (q (q (q (q (q (w 0x1ac01c850505fe 0x1d2c5058b04803f 0x2704341846b1302 0x147c28a832b0782) (w 0x15243f4803f00be 0x50427987f70236 0x160c00085e50bc2 0xfe3fc83e30ff6)) (q (w 0xfc05380c900fd 0x1e443f782ff0e4e 0x1d2c2358144807f 0xfc0b281670ede) (w 0x1fe43fd87ef00a6 0x43f887af0fca 0x6dc01c806b003e 0x5da00fc2ff0282))) (q (q (w 0x7c18a890f1246 0x1fb200fc2f905fe 0x8426c84130076 0xe64ba87fb0786) (w 0x51201dc14d0971 0x6d40b7403f828e 0x143429a804b04de 0x13944ed85d70ade)) (q (w 0x1fc409787f70a92 0x278c4ec88b70a42 0x234c37989810de2 0x1fe43fd85830fea) (w 0x1fa456987ec8097 0xf3c1ea849b093a 0x63a029c13709b6 0x52c3a582a7031a)))) (q (q (q (w 0x1dbc025805300bf 0x1e4401d8727007e 0x1bc437d89470072 0xabc3fa852111a6) (w 0x2b841558073003e 0x1f943d787f30fe2 0x42f087ef0ff2 0x6dc00887fb0b06)) (q (w 0x278c0158b068073 0x1aec35486ab07f6 0x8409a84d90fda 0x6dc08e83c3021e) (w 0x1fbc3fd87f900e6 0xae28280010bc2 0x23441a282990401 0x10a035c14d07c6))) (q (q (w 0x6bc14489750436 0x1d2c29686f10162 0xa6415382a50b62 0x15240358727004e) (w 0x1f9c15784f30fee 0x1dbc17085830fe6 0x1f943fc87fb007e 0x10e00087f10f5e)) (q (w 0xa6c22083f50979 0xd443a540758162 0x1aa414c897500ea 0xec03588d1026e) (w 0x1ebc3f3814d07c6 0x160c3f787f90fca 0x2c407b801280d7 0x16c43a58a910de2))))) (q (q (q (q (w 0x9c14c82a70c6a 0xb84021806b0e4e 0xac3c8803f0ede 0x1fec3f785830072) (w 0x1fcc3d787e50ff2 0x2b8400087f10fce 0x6dc03980110556 0x53c0aa4013803e)) (q (w 0x704027402b8532 0x260436485fd0073 0x2aec38a85e908aa 0x25c4d581550112) (w 0x22e44b985830056 0x21fc43a88250f92 0xdd4001887d10f2 0x13e06280968087))) (q (q (w 0xec029805f0e4d 0xfc37d876f128e 0xdd415785ad0096 0x1f943d787f30fe2) (w 0x1fec2c180010bc2 0x12e3fc87f50a42 0x107414a82e306d9 0xa9c0548275031e)) (q (w 0x1154235874b0182 0x1fbc02787910096 0x6dc02180010fe6 0x5ea025c013003e) (w 0x31c022811b1412 0x14e0858106808b 0x50c0de81a31085 0xcc05580c10eb2)))) (q (q (q (w 0x21f43be805300ca 0x21fc2ca85b710ee 0x41a019c0030f3e 0xc401387590292) (w 0x209c43b887d0066 0x21fc2ca81b70b6e 0xc6001879f1356 0x16c422a8b2312b1)) (q (w 0x1c5446080310532 0x16542c180451356 0x6dc001887f0b6e 0xc60258013003e) (w 0x1fb2019ca6f014d 0x278c24d849d09a6 0x1d2c378814b00ae 0xcc14c82a70b62))) (q (q (w 0x1fc401f876f05c2 0x1fbc3fc87e50f5e 0x6dc3fd85830bca 0xce000804f0f22) (w 0x35c22880270611 0x30415380a9083a 0x11542358b230e96 0x1f9c3f987ef0066)) (q (w 0x7c009804b0062 0x9e08081608027 0x28ac33283db0b51 0x161c2c485270302) (w 0x1d2c29d85b10b66 0xa9c46089470e02 0x1b2c36789d90532 0x75410185350606)))))) (q (q (q (q (q (w 0x152448784e303ee 0x1fdc0718593062e 0x9c0ff80550392 0x1f943fc87ef0bc2) (w 0x2b8400087f10f5e 0x7c0db80111242 0x2422000c01304ce 0x5840be89e9024a)) (q (w 0x297200fc0010026 0x7242c981250ba2 0xc54000801f03fe 0x4fa000c01304ce) (w 0x3ec02681150866 0x13c40158043020a 0x180438c86a30022 0x165455d89810c4a))) (q (q (w 0x20242de802d10fe 0x6dc00087e30006 0x2c740ba82948027 0x1f8c0018827018e) (w 0x4ac48a809c803f 0x2440b287590efa 0xbfc00f879f020e 0x186408c863f0282)) (q (w 0xb431286010e32 0xc40485bd10fa 0xa4a00fc1b70fc6 0x15042d78299024a) (w 0x12ac2a381d5097a 0x175c07a825704b2 0xb54070809d006a 0x209443e877d022a)))) (q (q (q (w 0x189430085830f92 0x1c544608abb1302 0x16f4016887f0b2a 0x2c6429640279012) (w 0x4b41148197056e 0x68c42180690456 0x21fc2ca802d0156 0x1a41d688428057)) (q (w 0xa540cb822b00b2 0xb94181823d0056 0x21dc0458381120a 0x186408c863f0b06) (w 0x165455d86e50e32 0x20242de802d10fe 0x2b2015c09f0006 0xb43f1873300ba))) (q (q (w 0x36c08840319012 0x210a019c0ab025a 0xcac1a680950386 0x1640198451039a) (w 0x2c8c0188051007a 0xbd4470890508aa 0xa6415082fd054e 0x2343cf80270056)) (q (w 0x4c282809f003e 0x46438c86870c32 0x4443f85950b06 0x20242de802d10fa) (w 0x6dc00087e30006 0x95c20780808027 0x209c06382930362 0xd5c421401f85fe))))) (q (q (q (q (w 0x2a6403482570156 0x7c3cf8109013a 0xbfc08280a30efa 0x186400980110282) (w 0x165c31286010e32 0x20242de802d10f2 0x6dc00087e30006 0x1240df8992803f)) (q (w 0x31c04b813d0532 0xb4c4b240278b2e 0x18043be8053013a 0x20242de802d0c4a) (w 0x1f8c001879f036e 0x65c07587588057 0x41c02e822b0292 0xc63cf87331152))) (q (q (w 0x18416b82530605 0x165c404802d10fa 0x17e2019c00310f2 0x36c07788650cba) (w 0x10e06484d0807b 0xf41c14045904e 0xa5414981a504ae 0x94c18182cf008a)) (q (w 0xc41c080330776 0x165c08c863f0056 0x16f443e802d10f2 0xc3cf81b71012) (w 0x23ec07f402b8fc6 0x14bc0c48173079e 0x6143ac845508da 0xa8415382a50092)))) (q (q (q (w 0x7c013802b0532 0x1c542fe88f11182 0x4443c85970232 0x20242de802d10fa) (w 0x6dc00087e30006 0x67200fc0130ace 0x255415c402785fe 0x8b412b8843013a)) (q (w 0x2194015c0430526 0x3e43be84ed00ce 0x6dc40485bd104e 0x9c3cf82ff0282) (w 0xc0088013003e 0x67a018c0010fc6 0x21dc43e887b02ae 0x5fa019c7331012))) (q (q (w 0x39c32088650c32 0xa540cb81a70456 0x22a402e80330086 0x1e7c01881650e66) (w 0x6dc0a082ff004e 0xb443e88270022 0x43f180031012 0xaa013c01f0026)) (q (w 0x19c3ac88650286 0x3e43be84ed0326 0x6dc40485bd104e 0x4c01380e90f3e) (w 0x1f8c0018011003e 0x524019402b8002 0x77a018c87d1152 0x98c39583811152)))))))) (w 0xa5414981a7064a 0x21f43f1887b008a 0x19c80910ee 0x0)))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,12550783070),(1,6510329903),(2,329432215763839156803272917566068685602972),(4,9664774160),(5,16308822150),(6,569517102465461674562013233184),(7,569508638877730578199262527519),(8,14362066991),(9,16241770590),(10,4908925025423299043385564944121914),(11,599210132434354852500031070268),(12,4908922549542224316927535093375024),(13,40213893525859272070518324550881968160),(14,69519064348471402286481438),(15,15436464222),(16,120409073909919),(17,40213568831497875606098276344763449376),(19,11678261342),(21,101166747975774),(22,516155),(23,4178562652521092512727334381928480),(24,2709859084302728267018910628537904175702597657),(25,330793345251797884157950933842250525573214),(26,4612203984067756539964),(27,4665484093120381000134959150121016),(28,1280748871087872548390842888831080831705333205374163135311906362302498),(29,106389641527148872540086289),(31,1393953123574321499650258041217556960310976541),(32,127008761045160),(34,118209849253984),(35,599232496750288924652834635832),(36,302093037066739501738970562616),(45,12153903547658288805198342827884583230401375663458641703591958),(49,8670987631525918793896),(50,842274296999182481),(55,133603079372972),(57,1753174),(60,181106909719856059045243103337923500232278520055160864),(62,8412566580757278351528),(65,828761299026772102),(66,95),(67,329431550906442424422601848206574521663520),(68,73148498138450908869754942),(71,117660227149882),(73,4340945735142220498684055082745918),(75,118209849327775),(76,3164412461777566142403374238646304),(77,129205167063215),(80,8043627195683594027164),(89,13577857607016535949328),(90,891791900586811473),(91,569508638730345776796888678456),(93,842274845882572957),(102,933444573054563214507515895850),(103,16308986040),(104,8929061886977685258303),(105,14698438812),(106,296761784982498342289680740614791550926910),(108,1058470169931112623),(111,309521886302103415256857116734),(114,8486430089104159604768),(116,1094501717473755295),(118,329432215439243834540878811143709987184734),(120,313095338594718246235057469336459017699360),(124,601709589186079977505381154863),(126,40213812356597102734166277359959146518),(127,16308969606),(129,40213812212983363127524898692030513184),(133,86871888756769),(134,569501081837051450100441350206),(137,1094503917570957480),(139,3772914460448059090734290194350112),(140,1909594969401442363),(143,599233709660911553457970208816),(144,40213812356588035273857185351427670048),(145,106664977359007),(146,15235473559),(147,16308961414),(152,101166882349191),(153,873794545648853134),(155,292188911957478237300654211104),(162,1393953123574321499650258041217556960310984733),(168,309521886412711817155126206489),(169,702645114417979425),(170,8929260012372585070648),(173,118209446797447),(180,118211594485955),(181,1097763),(182,1035926882221416550),(188,113647956303833699731177528),(193,13651680614305269342258),(195,13020602502),(197,2393611569476003082031004828041233),(200,329431550257251812540987782536655184281632),(202,7464496230087827692049708358574128),(205,309520677302469799986300674090),(214,71032915212461105579409543),(217,127006613561513),(219,11677958238),(220,5821621052191931635180796943777824),(221,963869287847886937),(230,64986588856281901023961222),(231,127008761200815),(236,931004058040843506170863485009),(247,13577857559734784491536),(250,128655344124075),(253,8966153551103781183661),(259,931004057155282692094691041358),(265,4766925861977739339129945073098896),(272,106664104812695),(273,12349202567),(275,13651680614313188261938),(285,56220806500687741939089439),(294,96218610016398),(303,1040438178899951791),(314,118209849475225),(319,113259362132049),(322,129207784276138),(341,16242098295),(364,8412589098755616546991),(365,127008023134343),(373,133603012288678),(394,1990851),(403,133605092696215),(411,118210520572055),(421,878305843736838312),(430,129207784317098),(440,15638077608),(442,16242229367),(443,4908912633025662293595491538763838),(448,101166680875153),(456,7158165459699510853777),(468,13577312602188029493265),(533,14362542169),(575,14631256187),(616,13020627078),(622,711652310518079505),(632,16242229475),(633,16242262243),(637,711652313672720417),(680,15906717900),(682,281774072931037289726258211558292512301078),(685,126454441369630),(690,98967590600816),(697,14631010397),(706,16242262139),(723,309520677302469797786337919024),(736,1094500066193146024),(756,1909593320134000702),(758,1053941280395296874),(766,3481969),(792,1022418832051265708),(810,16241868923),(817,1097795),(819,1026923531391565992),(820,1097829),(822,15436136550),(823,16241442930),(825,1097840),(826,16241303664),(828,10470080540),(829,113809185431598),(831,10551947470165694996494),(844,3514711),(863,13872514558261908537400),(865,1089970077414260850),(868,3449191),(882,3416435),(905,133051511119902),(906,1891578921624518718),(908,1927607718643482686),(917,1026919683100868776),(932,10201645080),(965,83571206004825),(986,12483346490),(992,837753100084912186),(997,1089973376754548902),(1008,98967590600828),(1009,102266259095598),(1030,837768498281513018),(1037,127005942472854),(1045,127005942292615),(1050,972895727079514247),(1059,106664977383558),(1113,1026919682966675591),(1116,126451421356128),(1117,126454038577241),(1118,10201464921),(1120,3449209),(1122,119311240405144),(1124,8412589094907325849775),(1127,292185284921751462283242307616),(1132,1860053724232925246),(1138,302093036476403155684546822176),(1145,86871619870750),(1154,98967590600800),(1157,101166815060103),(1165,15436791927),(1167,968389382431170695),(1172,13020586118),(1185,1097852),(1186,1035926881885814886),(1187,3514721),(1188,113812541137055),(1196,1097824),(1217,14362271840),(1218,98967925784622),(1238,127558852591791),(1242,15503745190),(1244,6936818046561747853482),(1274,133050571595792),(1276,86869271273502),(1280,96768768532615),(1292,15638143161),(1294,13577312602189237452817),(1366,986376289995956366),(1373,1873564523115036734),(1418,133053390569622),(1422,1089998115900219527),(1425,127008090284167),(1435,8929282601847367581903)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s932943 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x84a01ec0030089 0x69c131872b0702 0x13b401e82950526 0x21dc0db802b0066) (w 0x4400f8013004e 0xae00087e30006 0x7d410a83af0aa1 0x146a019c1cd012a)) (q (w 0x2c8c0d783531432 0xc402883270066 0x44c17a875901f2 0xbf415382a50b82) (w 0x9c074879f0056 0x4443b8013003e 0x6dc00087e30006 0x19cc2a480e48003))) (q (q (w 0x10ac4a4883d1062 0xe0a0815d0246 0x1eac4fc845b0039 0x4e09884d08023) (w 0x19ca00fc30105fe 0x19e422d8121028a 0xc143db88291072 0x16140a08073003e)) (q (w 0xbfc18081310136 0x19e401f8150804f 0x5ac33186690ce6 0x59c21587490cde) (w 0xc008891b004e 0x26c2c282ff0262 0x62a001c0730602 0x19b400485830a42)))) (q (q (q (w 0x10ac00f88390ce6 0x246c001816502c6 0xbfc18081310282 0xc41e801e8007) (w 0x30c01080228007 0x48c126834a8013 0x93c03880650606 0x10ac0a980088047)) (q (w 0x15cc00080230172 0xb0c18140098042 0xa54149813d0466 0x8c409d40238272) (w 0xb8407983030596 0x2600080230012 0x8407681530035 0x18c153842b0532))) (q (q (w 0xc00482f5054a 0x2405d84f10002 0xa42004c0010006 0x8f4124824b0032) (w 0x2640658a010352 0xc0a00dc91b0b0a 0x8606c81ed06ba 0x6e085842b0035)) (q (w 0x8e06980bd09a1 0x92c01180050141 0xb3c00b40058606 0x1cc00d80bd000a) (w 0x13c400180210012 0xfc01a40058002 0x19cc4a184a908b6 0x19bc0b586630cd2))))) (q (q (q (q (w 0xc0c09882cf0cf2 0x16140088005049e 0x427880030042 0x20a002c0730012) (w 0x20a004c2610492 0x984004830305be 0xa5414981a10352 0x160008003000a)) (q (w 0x26148822f058d 0x98400c81bb06ed 0x8f4124824b0012 0x8400282e10606) (w 0xe000800309e2 0x25143f080cd02f1 0x79c36185650bda 0x26c2c289b903aa))) (q (q (w 0xa8417e82a505ea 0x400180058532 0xbd40fd806e8007 0x169a00bc267019e) (w 0x2244445888707c6 0x8433387370032 0x924127824b0012 0xdd4278823d0602)) (q (w 0xc4c0b44019802e 0x64181401b863a 0x8617b80128033 0xc00d801f0032) (w 0x12001c001002e 0x199c0044005802e 0xc0a004c2490496 0xa42004c009003e)))) (q (q (q (w 0x1f409881a11252 0x21dc413800905ee 0xe00080050006 0x6ac14882d904bd) (w 0x18c40f389b8800b 0x13f400282fd05ea 0xc0d589b5039e 0x3408140038002)) (q (w 0x3f405c842b02a6 0x47a002c0ab0caa 0xec059400986ea 0x48c008400d88b6) (w 0x1b942fe8227001a 0x1c6455d85e9128e 0x4127823d0012 0x1cc1ba80030caa))) (q (q (w 0x52c26e871c802f 0x2d401688e50033 0x2f401480150856 0x8c411081870022) (w 0xa3c3e5801706ba 0xc32a8001049e 0x95c039837509e2 0x17f40068226802b)) (q (w 0x2aec2f489470dca 0xa1400880090e32 0xa54119822f027a 0x93c1248301047a) (w 0x13c400186550002 0x116c06f401786ea 0x20e43368673005a 0x540038801107a)))))) (q (q (q (q (q (w 0xc32a8257002e 0x2d4472400780e6 0x110c39e832b029a 0x251c34c845b001a) (w 0x362f485fd0e32 0x2ab4099894901a9 0x116c00680110172 0x8bc14280050012)) (q (w 0xa4c14880ab0466 0xc0411e8073000e 0x1954000824f0492 0x161ba84f10006) (w 0x1e47987130039 0x362908a1d03dd 0x3444c81951125 0x1b942fe8227001b))) (q (q (w 0x19540048abb0bd2 0xcdc14a401186ea 0x95c008835d045e 0x16a00ac4f1047a) (w 0x17a40b885fd001a 0x8bc14280090022 0x2ac0038019032e 0x5414982750522)) (q (w 0x1421e801b012e 0xc32a84f106ea 0x93c1248301047a 0x17f450e40058002) (w 0x1cac29081190e6e 0x20344c2816d0aca 0x92411e821704c6 0x2a004c24b049e)))) (q (q (q (w 0x246c00482910352 0x2e0008003000a 0x98c004859702d9 0x240ad88468013) (w 0x400283150016 0x58c06840058006 0x205c409808f0322 0x261ba8141005a)) (q (w 0x4340ec8b370305 0x116c04988e5010e 0x2aec37284f10282 0x241ba87151182) (w 0x2392005c65500e6 0xdd438a88c103b2 0x2c00d8012801b 0x4002830304ae))) (q (q (w 0xfc3b8400b8006 0x202c3ff87b3102a 0x45a008c02d102e 0x1cc215801100f2) (w 0x4200ac3750caa 0xf2a008c02d0f82 0x109c01788c50cf6 0xcac228845308aa)) (q (w 0x4438a86c90a1e 0x6c1c88197051e 0x3c11d8521002a 0x5940af8167000e) (w 0x410b82570016 0x195400283030282 0x1ea2003c3750006 0x24c00681590aaa))))) (q (q (q (q (w 0x116c1ba81410242 0x2603980090caa 0x24005c01b108d 0x1418180010262) (w 0x1c14980ab0006 0x59c00580ca8013 0x1c149800902be 0x1418180010262)) (q (w 0xc540098000800f 0x82002c005000e 0x8400240078036 0xb406f40098002) (w 0x20f441c866d0ce6 0x4c422d80091002 0x1cc000800505ee 0x4c409380030caa))) (q (q (w 0x1c000800505ee 0x2562002c001000a 0xb4044842b1216 0x1e44088090b7a) (w 0x4c40d482eb1165 0x21dc000800712b2 0xe2003c0050006 0x2240aa858308aa)) (q (w 0x1f24412887510fe 0x236438086d51172 0x21f401687150d92 0x20242de88790b2e) (w 0x22ca004c8810006 0x25640ad813104c6 0x1443b80070012 0x26d426840058002)))) (q (q (q (w 0x1e00280010356 0x4dc4fa83a90ce9 0x81c26f86af0bfa 0xdc41e486ad1182) (w 0x6b405a84df0a3e 0x10ac03982ab135a 0x88c064802909f6 0xc0038b1d1056)) (q (w 0x13cc127823d0366 0x206c27e88c904c6 0x26d40e7829104be 0x1e00280010356) (w 0x160c2b786e51575 0x202443f802d0b2a 0x98c32a80071102 0x95c27184fd1192))) (q (q (w 0x26d414881cf04be 0xc00080050356 0x1e01687b4800b 0x1bc43b285210d7d) (w 0x11ac45d878b117a 0x1c1ba804711b2 0xa9c14c80030caa 0x3fc0024007800a)) (q (w 0x16f44724007800e 0x13ec48d842b01e2 0x19fc4354009805a 0x6e447285970ab6) (w 0x1144207845508fe 0x280458a8009123e 0x1dc27d802500b2 0x2dc016807b04fe))))))) (q (q (q (w 0xbf40d4823900da 0xa6400180070002 0x233a003c005054e 0xb6c039842b0b32) (w 0x9fc4d685750a3e 0x1ec012829709f6 0x3fc500806d00ee 0x13cc11c82a70532)) (q (w 0x6ac11a863103d2 0x4003804105fa 0x8e2003c005054a 0x25640d48a01106a) (w 0x165c024803708aa 0xbf414c800110f2 0x16f443e8005054e 0x1c404802d1102))) (q (q (w 0x15d416d40098006 0x260c09280ff052e 0x7a4279887b0336 0x10411a84e303aa) (w 0x202448280090356 0xa94003888110fa 0xc00282a105fa 0x850002)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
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
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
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
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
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
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h55 h60 h69 h73 h91 h96 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u124 := (R u60 Z3071 60)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u95 := (R u128 (R u127 Z3252 127) 128)
  have u64 := (R u128 Z3264 128)
  have u126 := (R u128 (R u127 (R u96 Z3294 96) 127) 128)
  have u120 := (R u128 (R u127 (R u96 Z3299 96) 127) 128)
  have u112 := (R u128 (R u127 (R u96 Z3300 96) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s932943 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4052,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u18 Z1094 18),Z2083,Z3339⟩,⟨⟨(R Z349 u69 69),(R (R Z4140 u112 112) u126 126),(R Z349 u69 69),(R Z349 u69 69)⟩,(R u82 Z1329 82),Z2286,Z3680⟩,⟨(R (R Z670 u69 69) u73 73),(R u128 (R u96 Z1652 96) 128),(R u98 (R u82 Z2586 82) 98),Z3873⟩,⟨(R u18 (R Z900 u2 2) 18),Z1866,Z2965,Z3954⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4083,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1135,(R u34 Z2128 34),Z3491⟩,⟨⟨Z497,(R Z4162 u120 120),Z497,Z497⟩,(R u96 (R u91 Z1421 91) 96),Z2335,Z3738⟩,⟨Z726,(R u98 Z1732 98),(R u60 Z2652 60),Z3897⟩,⟨(R u91 Z948 91),(R u34 Z1916 34),(R u60 Z3073 60),Z3973⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4104,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1189,Z2193,Z3542⟩,⟨(R u91 Z548 91),Z1478,(R u63 Z2390 63),Z3787⟩,⟨Z777,Z1777,(R (R Z2748 u119 119) u125 125),(R Z3917 u126 126)⟩,⟨(R u82 Z997 82),(R Z1983 u55 55),(R u63 Z3136 63),Z3995⟩⟩,⟨⟨⟨Z310,Z4121,Z310,Z310⟩,(R u91 Z1262 91),(R u60 Z2233 60),Z3612⟩,⟨Z621,(R u96 Z1529 96),(R Z2461 u64 64),Z3832⟩,⟨Z814,(R u34 Z1810 34),(R (R Z2883 u55 55) u64 64),Z3935⟩,⟨Z1043,Z2030,(R u63 Z3240 63),(R Z4016 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73),(R Z4056 u112 112),(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73),(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73)⟩,(R u82 Z1109 82),Z2091,Z3380⟩,⟨⟨Z391,(R Z4145 u120 120),Z391,Z391⟩,(R u91 Z1369 91),Z2299,Z3686⟩,⟨Z691,(R u34 (R u1 Z1666 1) 34),Z2603,Z3877⟩,⟨(R u82 Z906 82),Z1874,(R u60 Z2978 60),Z3958⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4089,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1153 u55 55),(R u98 Z2148 98),Z3498⟩,⟨(R (R Z510 u66 66) u73 73),(R u91 Z1428 91),Z2345,Z3758⟩,⟨Z748,(R u98 (R Z1745 u66 66) 98),(R u60 Z2665 60),Z3902⟩,⟨(R u91 Z960 91),(R u98 Z1937 98),(R u60 Z3085 60),(R Z3977 u120 120)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4108,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u96 Z1210 96),Z2200,Z3553⟩,⟨(R u91 Z558 91),(R (R Z1496 u95 95) u125 125),(R u63 Z2398 63),Z3803⟩,⟨Z782,Z1781,Z2755,Z3921⟩,⟨(R u82 Z1007 82),(R (R Z2008 u111 111) u119 119),(R u63 Z3140 63),(R Z3999 u112 112)⟩⟩,⟨⟨⟨Z320,Z4126,Z320,Z320⟩,(R Z1286 u73 73),Z2241,Z3633⟩,⟨Z631,(R Z1551 u126 126),Z2512,Z3839⟩,⟨(R Z825 u112 112),(R u98 Z1827 98),Z2920,Z3940⟩,⟨Z1053,(R (R Z2058 u112 112) u120 120),(R (R u63 (R Z3247 u55 55) 63) u64 64),Z4022⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4060,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1120 82),(R Z2112 u73 73),Z3460⟩,⟨⟨Z403,(R Z4152 u126 126),Z403,Z403⟩,(R (R (R u91 Z1389 91) u95 95) u123 123),Z2320,Z3716⟩,⟨Z718,(R u98 (R u65 Z1692 65) 98),(R Z2620 u55 55),Z3881⟩,⟨(R u82 Z912 82),Z1886,(R (R Z3013 u124 124) u126 126),Z3963⟩⟩,⟨⟨⟨Z172,Z4094,Z172,Z172⟩,Z1158,(R u98 Z2157 98),Z3510⟩,⟨Z519,Z1448,Z2362,Z3762⟩,⟨Z752,Z1754,Z2706,Z3908⟩,⟨Z966,(R u98 Z1948 98),(R (R u60 Z3094 60) u64 64),Z3982⟩⟩,⟨⟨⟨Z287,(R Z4113 u126 126),Z287,Z287⟩,(R u96 Z1222 96),(R (R Z2221 u111 111) u123 123),Z3586⟩,⟨Z612,Z1507,Z2446,Z3809⟩,⟨Z790,Z1791,(R (R Z2800 u120 120) u126 126),Z3927⟩,⟨(R u82 Z1012 82),Z2014,Z3195,Z4005⟩⟩,⟨⟨⟨Z334,Z4130,Z334,Z334⟩,(R u18 Z1297 18),Z2258,Z3641⟩,⟨Z643,(R (R Z1574 u27 27) u32 32),Z2538,Z3858⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1837 98),Z2935,Z3945⟩,⟨(R Z1072 u69 69),Z2064,Z3321,Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4079,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1130,Z2117,Z3465⟩,⟨⟨(R u1 Z421 1),(R Z4157 u126 126),(R u1 Z421 1),(R u1 Z421 1)⟩,Z1394,(R (R Z2328 u111 111) u125 125),Z3722⟩,⟨Z722,(R u34 Z1723 34),(R Z2644 u123 123),Z3885⟩,⟨Z924,(R Z1903 u69 69),(R u63 (R u60 Z3024 60) 63),Z3969⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4098,(R Z189 u66 66),(R Z189 u66 66)⟩,(R (R Z1180 u95 95) u119 119),(R u98 Z2163 98),Z3536⟩,⟨(R u91 Z544 91),Z1469,(R (R Z2379 u112 112) u126 126),Z3773⟩,⟨(R (R Z773 u95 95) u111 111),Z1766,(R Z2726 u55 55),Z3912⟩,⟨(R u18 Z981 18),Z1973,(R u63 Z3126 63),Z3991⟩⟩,⟨⟨⟨Z300,Z4117,Z300,Z300⟩,Z1242,(R u60 Z2226 60),Z3595⟩,⟨Z617,Z1520,(R Z2456 u64 64),Z3828⟩,⟨(R u96 Z806 96),Z1796,Z2875,(R Z3931 u112 112)⟩,⟨Z1027,Z2021,(R Z3200 u64 64),(R Z4010 u120 120)⟩⟩,⟨⟨⟨Z344,(R Z4135 u112 112),Z344,Z344⟩,(R u82 Z1319 82),(R (R Z2275 u112 112) u124 124),Z3654⟩,⟨Z660,(R u128 (R u96 Z1648 96) 128),(R u34 (R u18 Z2560 18) 34),Z3862⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1841 98),(R (R Z2960 u123 123) u125 125),Z3950⟩,⟨(R u18 Z1077 18),Z2074,Z3331,(R Z4030 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4053,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1103 82),Z2086,Z3341⟩,⟨⟨(R Z352 u69 69),Z4141,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u82 Z1332 82),Z2295,Z3682⟩,⟨Z671,(R u96 (R Z1653 u95 95) 96),(R u98 (R u82 Z2587 82) 98),Z3874⟩,⟨(R u82 Z901 82),Z1867,(R u60 Z2966 60),Z3955⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4084,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1137,(R u34 Z2134 34),Z3493⟩,⟨⟨Z498,(R (R Z4164 u120 120) u126 126),Z498,Z498⟩,(R u91 Z1423 91),Z2339,Z3739⟩,⟨Z727,(R u98 Z1735 98),Z2653,Z3898⟩,⟨Z950,(R u34 Z1918 34),(R u60 Z3075 60),Z3974⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4105 u112 112),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1192,Z2195,Z3543⟩,⟨(R u91 Z555 91),Z1479,(R u63 Z2392 63),Z3789⟩,⟨Z778,Z1778,(R (R Z2750 u119 119) u125 125),Z3918⟩,⟨(R u82 Z998 82),Z1985,(R u63 Z3137 63),Z3996⟩⟩,⟨⟨⟨Z314,(R Z4123 u126 126),Z314,Z314⟩,(R u91 Z1265 91),(R u60 Z2235 60),Z3613⟩,⟨Z622,Z1534,Z2488,Z3833⟩,⟨(R u96 Z815 96),(R u34 Z1811 34),(R (R Z2884 u55 55) u64 64),(R Z3936 u120 120)⟩,⟨Z1044,Z2031,(R u63 Z3242 63),Z4018⟩⟩⟩,⟨⟨⟨⟨Z88,Z4057,Z88,Z88⟩,(R u82 Z1113 82),Z2093,Z3399⟩,⟨⟨Z400,(R Z4146 u120 120),Z400,Z400⟩,(R u91 Z1370 91),Z2300,Z3697⟩,⟨Z694,(R u34 (R u1 Z1668 1) 34),(R Z2615 u55 55),Z3878⟩,⟨(R u82 Z907 82),Z1877,Z2990,(R Z3960 u126 126)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4090,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1154 u55 55),(R u98 Z2151 98),Z3500⟩,⟨Z512,(R u96 Z1432 96),Z2348,Z3759⟩,⟨Z749,Z1746,(R (R Z2694 u120 120) u124 124),Z3905⟩,⟨(R u91 Z961 91),(R u98 Z1938 98),(R u60 Z3086 60),Z3978⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4109,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u96 Z1213 96),Z2211,Z3581⟩,⟨(R Z560 u73 73),(R (R Z1497 u95 95) u125 125),(R u63 Z2399 63),Z3805⟩,⟨Z784,Z1782,Z2767,Z3922⟩,⟨(R u82 Z1009 82),(R (R Z2009 u111 111) u119 119),Z3182,(R Z4000 u112 112)⟩⟩,⟨⟨⟨Z331,Z4127,Z331,Z331⟩,Z1288,(R u60 Z2242 60),Z3635⟩,⟨Z632,(R u63 Z1568 63),Z2513,Z3840⟩,⟨Z830,(R u98 Z1828 98),Z2922,Z3941⟩,⟨Z1058,(R (R Z2061 u112 112) u120 120),Z3317,Z4023⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z4061 u120 120),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1121 82),(R Z2114 u73 73),Z3462⟩,⟨⟨Z404,Z4153,Z404,Z404⟩,(R (R (R u91 Z1390 91) u95 95) u123 123),(R (R Z2323 u111 111) u125 125),Z3718⟩,⟨Z719,(R u98 (R u65 Z1694 65) 98),Z2636,Z3882⟩,⟨(R u82 Z914 82),Z1892,(R (R Z3017 u124 124) u126 126),Z3965⟩⟩,⟨⟨⟨Z174,(R Z4095 u120 120),Z174,Z174⟩,Z1161,(R u98 Z2158 98),Z3517⟩,⟨Z525,Z1449,Z2364,Z3763⟩,⟨Z755,Z1756,(R Z2721 u55 55),(R Z3909 u112 112)⟩,⟨Z970,(R u98 Z1950 98),(R (R u60 Z3096 60) u64 64),Z3985⟩⟩,⟨⟨⟨Z288,Z4114,Z288,Z288⟩,(R u96 Z1225 96),(R (R Z2222 u111 111) u123 123),Z3589⟩,⟨Z614,Z1509,Z2448,Z3823⟩,⟨Z792,Z1792,(R (R Z2805 u120 120) u126 126),Z3928⟩,⟨Z1021,Z2016,Z3196,Z4006⟩⟩,⟨⟨⟨Z335,(R Z4132 u126 126),Z335,Z335⟩,(R u18 Z1299 18),(R (R Z2270 u112 112) u124 124),Z3642⟩,⟨Z647,(R u96 Z1644 96),Z2539,Z3859⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1838 98),Z2938,Z3947⟩,⟨(R Z1074 u69 69),Z2065,Z3325,Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4080,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1131,(R u34 Z2119 34),Z3467⟩,⟨⟨(R u1 Z423 1),(R Z4158 u120 120),(R u1 Z423 1),(R u1 Z423 1)⟩,(R u60 Z1410 60),Z2329,Z3733⟩,⟨Z723,(R u34 (R Z1729 u2 2) 34),(R (R Z2645 u119 119) u123 123),Z3886⟩,⟨Z936,Z1905,(R u63 Z3029 63),Z3970⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4101 u126 126),(R Z190 u66 66),(R Z190 u66 66)⟩,(R (R Z1181 u95 95) u119 119),Z2166,Z3538⟩,⟨Z545,Z1470,(R (R Z2381 u112 112) u126 126),Z3774⟩,⟨(R (R Z774 u95 95) u111 111),Z1768,Z2732,Z3913⟩,⟨(R u18 Z983 18),Z1976,(R u63 Z3127 63),Z3992⟩⟩,⟨⟨⟨Z305,Z4118,Z305,Z305⟩,Z1254,(R u60 Z2229 60),Z3596⟩,⟨Z618,(R Z1521 u32 32),(R Z2458 u64 64),Z3829⟩,⟨Z808,Z1799,Z2878,Z3932⟩,⟨Z1037,Z2025,(R Z3201 u64 64),Z4011⟩⟩,⟨⟨⟨Z345,(R Z4136 u112 112),Z345,Z345⟩,(R u82 Z1322 82),Z2276,Z3661⟩,⟨(R (R Z665 u69 69) u73 73),(R u96 Z1649 96),(R u34 (R u18 Z2561 18) 34),Z3863⟩,⟨(R u82 (R u65 Z866 65) 82),Z1850,(R (R Z2961 u123 123) u125 125),Z3951⟩,⟨(R u18 Z1081 18),Z2076,Z3333,Z4031⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4054,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1107 82),Z2088,Z3352⟩,⟨⟨Z353,Z4142,Z353,Z353⟩,(R u82 Z1334 82),Z2297,Z3683⟩,⟨Z674,Z1659,Z2594,Z3875⟩,⟨(R u82 Z902 82),Z1868,(R u60 Z2969 60),Z3956⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4085 u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1140,(R u34 Z2137 34),Z3495⟩,⟨⟨(R (R Z506 u66 66) u73 73),(R Z4166 u126 126),(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,(R u96 (R u91 Z1425 91) 96),Z2341,Z3745⟩,⟨Z735,(R u98 Z1736 98),Z2654,Z3899⟩,⟨(R u91 Z951 91),(R u98 Z1932 98),(R u60 Z3079 60),Z3975⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4106,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1198,Z2196,Z3546⟩,⟨Z556,Z1490,(R u63 Z2394 63),Z3791⟩,⟨Z779,Z1779,(R (R Z2752 u119 119) u125 125),Z3919⟩,⟨(R u82 Z999 82),(R (R Z2005 u111 111) u119 119),(R u63 Z3138 63),Z3997⟩⟩,⟨⟨⟨Z315,(R Z4124 u112 112),Z315,Z315⟩,Z1268,(R u60 Z2239 60),Z3620⟩,⟨Z628,(R u96 Z1538 96),Z2499,Z3835⟩,⟨(R u96 Z817 96),Z1824,(R Z2885 u64 64),Z3937⟩,⟨Z1048,Z2041,(R u63 Z3243 63),Z4020⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4058,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z1115 82),Z2096,Z3445⟩,⟨⟨Z401,Z4147,Z401,Z401⟩,(R u91 Z1375 91),Z2302,Z3703⟩,⟨Z695,(R u34 (R u1 Z1669 1) 34),(R Z2616 u55 55),Z3879⟩,⟨(R u82 Z909 82),Z1880,Z3001,Z3961⟩⟩,⟨⟨⟨Z159,Z4091,Z159,Z159⟩,(R Z1155 u55 55),(R u98 Z2152 98),Z3505⟩,⟨Z513,(R u96 Z1437 96),Z2349,Z3760⟩,⟨Z750,Z1751,(R (R Z2699 u120 120) u124 124),Z3906⟩,⟨Z962,(R u98 Z1942 98),(R (R u60 Z3092 60) u64 64),(R Z3980 u126 126)⟩⟩,⟨⟨⟨Z218,(R Z4110 u120 120),Z218,Z218⟩,Z1214,(R (R Z2217 u111 111) u123 123),Z3582⟩,⟨Z565,(R (R Z1499 u95 95) u125 125),(R u63 Z2401 63),Z3806⟩,⟨Z786,Z1789,Z2768,Z3924⟩,⟨(R u82 Z1010 82),(R (R Z2010 u111 111) u119 119),Z3185,Z4003⟩⟩,⟨⟨⟨Z332,Z4128,Z332,Z332⟩,(R u18 Z1290 18),(R u60 Z2243 60),Z3637⟩,⟨Z633,(R u63 Z1569 63),Z2525,Z3848⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1829 98),Z2933,Z3942⟩,⟨Z1064,(R (R Z2062 u112 112) u120 120),Z3318,Z4024⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4062,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1126,(R Z2115 u73 73),Z3463⟩,⟨⟨Z405,(R Z4154 u120 120),Z405,Z405⟩,(R (R (R u91 Z1392 91) u95 95) u123 123),(R (R Z2325 u111 111) u125 125),Z3719⟩,⟨Z720,(R u98 (R u65 Z1695 65) 98),(R (R Z2641 u119 119) u123 123),Z3883⟩,⟨(R u82 (R Z916 u66 66) 82),(R Z1900 u69 69),(R u63 (R u60 Z3019 60) 63),Z3967⟩⟩,⟨⟨⟨Z184,(R Z4096 u120 120),Z184,Z184⟩,(R (R Z1177 u95 95) u119 119),(R u98 Z2160 98),Z3521⟩,⟨Z530,Z1455,(R (R Z2376 u112 112) u126 126),Z3764⟩,⟨Z761,Z1763,(R Z2722 u55 55),Z3910⟩,⟨(R u18 Z971 18),Z1958,(R (R u60 Z3097 60) u64 64),Z3986⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R Z4115 u112 112),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R Z1231 u120 120),Z2223,Z3591⟩,⟨Z615,Z1510,Z2450,Z3826⟩,⟨Z795,Z1794,Z2871,Z3929⟩,⟨Z1023,Z2019,(R Z3198 u64 64),Z4008⟩⟩,⟨⟨⟨Z336,(R Z4133 u112 112),Z336,Z336⟩,(R u18 Z1303 18),(R (R Z2272 u112 112) u124 124),Z3644⟩,⟨Z648,(R u128 (R u96 Z1645 96) 128),(R u34 (R u18 Z2551 18) 34),Z3860⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1839 98),Z2958,Z3948⟩,⟨(R Z1075 u69 69),Z2067,Z3327,Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4081,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1132,(R u34 Z2122 34),Z3488⟩,⟨⟨(R u1 Z424 1),Z4159,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u60 Z1414 60),Z2332,Z3735⟩,⟨Z724,(R u98 Z1730 98),(R (R Z2646 u119 119) u123 123),Z3895⟩,⟨(R Z938 u27 27),(R u34 Z1906 34),(R u63 Z3030 63),Z3971⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z4102 u126 126),(R Z191 u66 66),(R Z191 u66 66)⟩,Z1182,Z2170,Z3539⟩,⟨(R u91 Z546 91),Z1471,(R u63 Z2385 63),Z3784⟩,⟨(R (R Z775 u95 95) u111 111),Z1769,Z2745,(R Z3914 u120 120)⟩,⟨(R u18 Z985 18),(R Z1979 u55 55),(R u63 Z3128 63),Z3993⟩⟩,⟨⟨⟨Z308,Z4119,Z308,Z308⟩,(R Z1256 u27 27),Z2230,Z3601⟩,⟨Z619,(R u96 Z1527 96),(R Z2459 u64 64),Z3830⟩,⟨(R u96 Z809 96),(R u34 Z1800 34),(R (R Z2880 u55 55) u64 64),Z3933⟩,⟨Z1038,Z2028,(R u63 Z3237 63),Z4012⟩⟩,⟨⟨⟨Z346,(R (R Z4137 u112 112) u120 120),Z346,Z346⟩,(R u82 Z1323 82),Z2282,Z3665⟩,⟨(R (R Z666 u69 69) u73 73),(R u128 (R u96 Z1650 96) 128),(R u98 (R u82 Z2577 82) 98),Z3866⟩,⟨(R u18 Z894 18),Z1852,(R Z2962 u123 123),(R Z3952 u112 112)⟩,⟨(R u18 Z1087 18),Z2077,Z3335,(R Z4033 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z4055,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u82 Z1108 82),Z2089,Z3368⟩,⟨⟨Z377,Z4144,Z377,Z377⟩,Z1337,Z2298,Z3684⟩,⟨Z681,(R u34 (R u1 Z1663 1) 34),Z2597,Z3876⟩,⟨(R u82 Z903 82),Z1872,(R u60 Z2977 60),(R Z3957 u120 120)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4086 u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1151 u55 55),(R u98 Z2145 98),Z3496⟩,⟨(R (R Z509 u66 66) u73 73),(R u96 (R u91 Z1426 91) 96),Z2343,Z3756⟩,⟨Z747,(R u98 Z1739 98),(R u60 Z2664 60),Z3900⟩,⟨(R u91 Z952 91),(R u98 Z1936 98),(R u60 Z3080 60),Z3976⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4107,(R u1 Z211 1),(R u1 Z211 1)⟩,(R Z1203 u32 32),Z2198,Z3551⟩,⟨(R u91 Z557 91),(R (R Z1495 u95 95) u125 125),(R u63 Z2396 63),Z3801⟩,⟨Z781,Z1780,Z2753,Z3920⟩,⟨(R u82 Z1000 82),(R Z2006 u111 111),(R u63 Z3139 63),Z3998⟩⟩,⟨⟨⟨Z317,Z4125,Z317,Z317⟩,(R u91 Z1274 91),(R u60 Z2240 60),Z3632⟩,⟨Z630,(R u96 Z1540 96),Z2511,Z3837⟩,⟨(R u96 Z820 96),(R u98 Z1826 98),Z2912,(R Z3939 u126 126)⟩,⟨Z1051,Z2044,(R u63 Z3246 63),Z4021⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4059,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1119 82),Z2102,Z3456⟩,⟨⟨Z402,Z4148,Z402,Z402⟩,(R u91 Z1381 91),Z2307,Z3706⟩,⟨Z705,(R u98 (R u65 Z1689 65) 98),(R Z2619 u55 55),Z3880⟩,⟨(R u82 Z910 82),Z1881,(R (R Z3012 u124 124) u126 126),Z3962⟩⟩,⟨⟨⟨(R Z163 u2 2),Z4092,(R Z163 u2 2),(R Z163 u2 2)⟩,Z1156,(R u98 Z2154 98),Z3506⟩,⟨Z517,Z1447,Z2351,Z3761⟩,⟨Z751,Z1752,Z2700,Z3907⟩,⟨(R u91 Z963 91),(R u98 Z1943 98),(R (R u60 Z3093 60) u64 64),Z3981⟩⟩,⟨⟨⟨(R Z273 u2 2),Z4111,(R Z273 u2 2),(R Z273 u2 2)⟩,(R u96 Z1216 96),(R (R Z2219 u111 111) u123 123),Z3585⟩,⟨Z571,Z1500,(R u63 Z2402 63),Z3808⟩,⟨Z788,Z1790,Z2789,Z3926⟩,⟨(R u82 Z1011 82),Z2011,Z3194,Z4004⟩⟩,⟨⟨⟨Z333,(R Z4129 u120 120),Z333,Z333⟩,(R u18 Z1293 18),Z2253,Z3639⟩,⟨Z634,(R u63 Z1573 63),Z2537,Z3854⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1836 98),Z2934,Z3943⟩,⟨(R Z1070 u69 69),(R (R Z2063 u112 112) u120 120),Z3319,(R Z4025 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R Z4064 u126 126),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1129,(R Z2116 u73 73),Z3464⟩,⟨⟨(R u1 Z408 1),Z4155,(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R (R u91 Z1393 91) u95 95) u123 123),(R (R Z2326 u111 111) u125 125),Z3721⟩,⟨Z721,(R u34 Z1720 34),(R (R Z2642 u119 119) u123 123),Z3884⟩,⟨Z917,(R Z1901 u69 69),(R u63 (R u60 Z3023 60) 63),Z3968⟩⟩,⟨⟨⟨Z185,Z4097,Z185,Z185⟩,(R (R Z1179 u95 95) u119 119),(R u98 Z2161 98),Z3525⟩,⟨Z543,Z1464,(R (R Z2378 u112 112) u126 126),Z3765⟩,⟨(R Z772 u111 111),Z1765,(R Z2724 u55 55),Z3911⟩,⟨(R u18 Z972 18),Z1969,(R u63 Z3125 63),Z3990⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4116,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,Z1235,Z2224,Z3594⟩,⟨Z616,Z1519,Z2453,Z3827⟩,⟨Z805,Z1795,Z2872,Z3930⟩,⟨Z1025,Z2020,(R Z3199 u64 64),(R Z4009 u120 120)⟩⟩,⟨⟨⟨Z343,(R Z4134 u112 112),Z343,Z343⟩,(R u82 Z1316 82),(R (R Z2274 u112 112) u124 124),Z3651⟩,⟨Z654,(R u128 (R u96 Z1647 96) 128),(R u34 (R u18 Z2557 18) 34),Z3861⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1840 98),(R (R Z2959 u123 123) u125 125),Z3949⟩,⟨Z1076,Z2068,Z3328,Z4029⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4082,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1134,(R u34 Z2125 34),Z3489⟩,⟨⟨(R u1 Z426 1),(R Z4161 u126 126),(R u1 Z426 1),(R u1 Z426 1)⟩,(R (R Z1415 u27 27) u32 32),Z2333,Z3737⟩,⟨Z725,(R u98 Z1731 98),Z2647,Z3896⟩,⟨(R Z941 u27 27),(R u34 Z1910 34),(R u63 Z3035 63),(R Z3972 u112 112)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4103,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1186,Z2191,Z3540⟩,⟨Z547,Z1473,(R u63 Z2388 63),Z3786⟩,⟨(R (R Z776 u95 95) u111 111),Z1770,(R (R Z2747 u119 119) u125 125),Z3915⟩,⟨Z995,(R Z1982 u55 55),(R u63 Z3135 63),Z3994⟩⟩,⟨⟨⟨Z309,(R Z4120 u120 120),Z309,Z309⟩,(R Z1259 u27 27),(R u60 Z2231 60),Z3608⟩,⟨Z620,(R u96 Z1528 96),(R Z2460 u64 64),Z3831⟩,⟨(R u96 Z811 96),(R u34 Z1802 34),(R (R Z2881 u55 55) u64 64),Z3934⟩,⟨Z1039,Z2029,(R u63 Z3239 63),(R Z4015 u126 126)⟩⟩,⟨⟨⟨(R Z347 u69 69),(R Z4138 u112 112),(R Z347 u69 69),(R Z347 u69 69)⟩,(R u82 Z1325 82),Z2283,Z3670⟩,⟨(R (R Z669 u69 69) u73 73),(R u128 (R u96 Z1651 96) 128),(R u98 (R u82 Z2583 82) 98),Z3868⟩,⟨(R u18 Z896 18),Z1854,(R (R Z2964 u123 123) u125 125),Z3953⟩,⟨(R u18 Z1089 18),Z2080,Z3337,Z4051⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
