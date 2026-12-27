import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s2404126 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3375473) (lf 90119) (lf 90119)) (lf 88521357598865) (lf 12953559225) (lf 1612345848116297798)) (node (node (lf 918828892453707914) (lf 10469531676) (lf 918828892453707914) (lf 918828892453707914)) (lf 8560118009301034123400) (lf 129206375243915) (lf 1974385)) (node (node (lf 954862087250813074) (lf 16107552880) (lf 954862087250813074) (lf 954862087250813074)) (lf 92487031319405306755432466) (lf 50033618231379) (lf 1024059)) (node (node (lf 120409073901723) (lf 14362124374) (lf 120409073901723) (lf 120409073901723)) (lf 9150449853405433594024) (lf 123709622509769) (lf 3359031))) (node (node (node (lf 4764917767) (lf 3187075) (lf 4764917767) (lf 4764917767)) (lf 8265006124671624741008) (lf 14228750536) (lf 62129454243881)) (node (node (lf 113810124955787) (lf 10603749406) (lf 113810124955787) (lf 113810124955787)) (lf 12684992683) (lf 15906513101) (lf 7852679251)) (node (node (lf 87421443301511) (lf 136351656640566) (lf 87421443301511) (lf 87421443301511)) (lf 7852236853) (lf 133605361344659) (lf 139104664527037)) (node (node (lf 103914654638235) (lf 128657893703776) (lf 103914654638235) (lf 103914654638235)) (lf 12550824091) (lf 9150593986187708924056) (lf 3227973))) (node (node (node (lf 92918464454791) (lf 117657408552976) (lf 92918464454791) (lf 92918464454791)) (lf 1482925) (lf 118211393151111) (lf 1117020816129196200)) (node (node (lf 97317584773261) (lf 12482723875) (lf 97317584773261) (lf 97317584773261)) (lf 11745452175) (lf 1712209) (lf 68727597867093)) (node (node (lf 48929945346057) (lf 113262583201856) (lf 48929945346057) (lf 48929945346057)) (lf 1396146124410372118) (lf 16443449557) (lf 3482023)) (node (node (lf 1288047087694594062) (lf 136355146301546) (lf 1288047087694594062) (lf 1288047087694594062)) (lf 106115557187741) (lf 68725987057755) (lf 3277139))) (node (node (node (lf 9597722763) (lf 113259898847256) (lf 9597722763) (lf 9597722763)) (lf 8486322021408760414342) (lf 13490512009) (lf 68727060930667)) (node (node (lf 10403094675) (lf 16241279011) (lf 10403094675) (lf 10403094675)) (lf 106114751766673) (lf 114912858284177) (lf 1693419988130267224)) (node (node (lf 50029859676187) (lf 15704342595) (lf 50029859676187) (lf 50029859676187)) (lf 66524816023605) (lf 118761685827734) (lf 3440927)) (node (lf 35736342749209) (lf 1581215) (lf 123709555343520) (lf 3539297)))) (node (node (node (node (lf 1204359) (lf 3506545) (lf 1204359) (lf 1204359)) (lf 123708011454623) (lf 12953526433) (lf 128108608643271)) (node (node (lf 43432789811215) (lf 123155772080156) (lf 43432789811215) (lf 43432789811215)) (lf 129205167038635) (lf 129207314768011) (lf 1657386792527724592)) (node (node (lf 30238650343447) (lf 102266795671606) (lf 30238650343447) (lf 30238650343447)) (lf 133603213631667) (lf 50033618214931) (lf 876635)) (node (node (lf 8043618172539944263826) (lf 133055269191766) (lf 8043618172539944263826) (lf 8043618172539944263826)) (lf 33539064487963) (lf 119311441666201) (lf 3522871))) (node (node (node (lf 11208302727) (lf 3416479) (lf 11208302727) (lf 11208302727)) (lf 811043) (lf 47834057990151) (lf 108807751488355205353373736)) (node (node (lf 113811198697607) (lf 123155906297886) (lf 113811198697607) (lf 113811198697607)) (lf 15906250925) (lf 1695823) (lf 134706483716307)) (node (node (lf 118209782161559) (lf 113262180548666) (lf 118209782161559) (lf 118209782161559)) (lf 16443154611) (lf 1744981) (lf 16980476092)) (node (node (lf 103914654638229) (lf 138553498501216) (lf 103914654638229) (lf 103914654638229)) (lf 1548349) (lf 51133398212635) (lf 3162439))) (node (node (node (lf 110512261111943) (lf 128652524994576) (lf 110512261111943) (lf 110512261111943)) (lf 56628540137479) (lf 963883583378350214) (lf 7315742795)) (node (node (lf 7674638247921714299016) (lf 1335363) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 35737416605713) (lf 62127843434569) (lf 136905641320629)) (node (node (lf 101715631349897) (lf 12885729344) (lf 101715631349897) (lf 101715631349897)) (lf 12416639143) (lf 1761367) (lf 3293455)) (node (node (lf 88521357615247) (lf 138554572243056) (lf 88521357615247) (lf 88521357615247)) (lf 139100906021021) (lf 68725987057741) (lf 3473751))) (node (node (node (lf 10403045515) (lf 126454038577176) (lf 10403045515) (lf 10403045515)) (lf 3825606697) (lf 15638143177) (lf 139104396091627)) (node (node (lf 12013723795) (lf 16912769148) (lf 12013723795) (lf 12013723795)) (lf 132504104607913) (lf 132506252353741) (lf 13872496542763149099064)) (node (node (lf 32437673615371) (lf 16912449603) (lf 32437673615371) (lf 32437673615371)) (lf 136901614297269) (lf 66526426882133) (lf 3178789)) (node (lf 53330676293663) (lf 1499311) (lf 1859683) (lf 3342691)))) (node (node (node (node (lf 1335443) (lf 3342709) (lf 1335443) (lf 1335443)) (lf 106113677893777) (lf 614467) (lf 127558852821190)) (node (node (lf 87420906365067) (lf 136349911810076) (lf 87420906365067) (lf 87420906365067)) (lf 129205167022219) (lf 1679437) (lf 132507057660081)) (node (node (lf 30238650327059) (lf 117659958689846) (lf 30238650327059) (lf 30238650327059)) (lf 8929061901273753084066) (lf 133605092925651) (lf 2072701)) (node (node (lf 33537051025429) (lf 14630559834) (lf 33537051025429) (lf 33537051025429)) (lf 11584825526706189451290) (lf 136903762026649) (lf 3375425))) (node (node (node (lf 13355835527) (lf 86871082516496) (lf 13355835527) (lf 13355835527)) (lf 1859747) (lf 98531217821732469624815622) (lf 136904835915977)) (node (node (lf 26940249612303) (lf 131951999451166) (lf 26940249612303) (lf 26940249612303)) (lf 97318524510375) (lf 1504246261309030414) (lf 134156727894226)) (node (node (lf 118209782210711) (lf 12483076154) (lf 118209782210711) (lf 118209782210711)) (lf 12685058197) (lf 6241853525) (lf 3187075)) (node (node (lf 846764701413228684) (lf 16912449637) (lf 846764701413228684) (lf 846764701413228684)) (lf 68723839311931) (lf 120410684874907) (lf 3293515))) (node (node (node (lf 110512261243017) (lf 138548129792016) (lf 110512261243017) (lf 110512261243017)) (lf 96218610196615) (lf 5436416071) (lf 130307900137643)) (node (node (lf 1204243) (lf 14630469667) (lf 1204243) (lf 1204243)) (lf 62126769446929) (lf 62128917192781) (lf 139104933028053)) (node (node (lf 7969822190145161576596) (lf 133053792796736) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 100617327796375) (lf 1540279456911474710) (lf 3375385)) (node (lf 10671546511) (lf 139101174472861) (lf 1843297) (lf 3244381))) (node (node (node (lf 13624369291) (lf 136349643374616) (lf 13624369291) (lf 13624369291)) (lf 12416524455) (lf 50033081294923) (lf 139104127639725)) (node (node (lf 14161436819) (lf 1425475) (lf 14161436819) (lf 14161436819)) (lf 8855301943827497320616) (lf 123709085524113) (lf 136905574121688)) (node (node (lf 120407194837147) (lf 13825253454) (lf 120407194837147) (lf 120407194837147)) (lf 106115288703129) (lf 66526426882121) (lf 3326245)) (node (lf 53328528777233) (lf 1581121) (lf 133056343859362) (lf 3506535)))) (node (node (node (node (lf 1543626759) (lf 3449251) (lf 1543626759) (lf 1543626759)) (lf 123705863905425) (lf 11953940565911115726914) (lf 127008761233574)) (node (node (lf 96216999387271) (lf 11678236702) (lf 96216999387271) (lf 96216999387271)) (lf 3020251149) (lf 6241787981) (lf 132506990543024)) (node (node (lf 47832447049751) (lf 126456051843126) (lf 47832447049751) (lf 47832447049751)) (lf 4094074931) (lf 133604958691475) (lf 8389501021)) (node (node (lf 85835946946058649289785356) (lf 133055537627226) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 103916399648939) (lf 136903761928345) (lf 3506497))) (node (node (node (lf 7305658333200028598407) (lf 102264245534736) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1417379) (lf 127008023060679) (lf 136905372803241)) (node (node (lf 114908697059469) (lf 1425443) (lf 114908697059469) (lf 114908697059469)) (lf 97318524477583) (lf 114363102478534) (lf 2007157)) (node (node (lf 7896026205551489900678) (lf 133053390143546) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 31339772698647) (lf 7852433429) (lf 3293443)) (node (node (lf 18144022454295) (lf 136354877866086) (lf 18144022454295) (lf 18144022454295)) (lf 35738221912093) (lf 120410617757850) (lf 3457359))) (node (node (node (lf 1812062219) (lf 100065759117336) (lf 1812062219) (lf 1812062219)) (lf 127005875364007) (lf 7047159881) (lf 129758144315562)) (node (node (lf 3422773267) (lf 15435874339) (lf 3422773267) (lf 3422773267)) (lf 97318524493969) (lf 132505178595533) (lf 1117027414004367540)) (node (node (lf 1269787) (lf 14362001475) (lf 1269787) (lf 1269787)) (lf 35737953558569) (lf 119311441748119) (lf 3244315)) (node (lf 18144022470673) (lf 9298023808194401697964) (lf 1585320401323098144) (lf 3440993))) (node (node (node (lf 95118293082253) (lf 11678220316) (lf 95118293082253) (lf 95118293082253)) (lf 11879653513) (lf 120410416455883) (lf 132507057627309)) (node (node (lf 99516071190675) (lf 15033811040) (lf 99516071190675) (lf 99516071190675)) (lf 63225610018867) (lf 8265082710607389065360) (lf 136904768684216)) (node (node (lf 120407060603019) (lf 136353267253326) (lf 120407060603019) (lf 120407060603019)) (lf 136902151184553) (lf 66526963769369) (lf 3326247)) (node (lf 53330676293657) (lf 1441187618913452080) (lf 893029) (lf 3244397))))) (node (node (node (node (node (lf 155655) (lf 3441009) (lf 155655) (lf 155655)) (lf 123705863954585) (lf 12953559217) (lf 1612345848116297766)) (node (node (lf 1171471) (lf 113260167282716) (lf 1171471) (lf 1171471)) (lf 1400875) (lf 129207314800843) (lf 62129454063665)) (node (node (lf 954862087519248530) (lf 16241770610) (lf 954862087519248530) (lf 954862087519248530)) (lf 133602945179827) (lf 63227757764691) (lf 942187)) (node (node (lf 120409073868947) (lf 126458199326806) (lf 120409073868947) (lf 120409073868947)) (lf 9150449853405433594008) (lf 136904298930391) (lf 3424567))) (node (node (node (lf 4765048839) (lf 3219847) (lf 4765048839) (lf 4765048839)) (lf 319523) (lf 1630279) (lf 66527500755017)) (node (node (lf 113811198697611) (lf 113260301500446) (lf 113811198697611) (lf 113811198697611)) (lf 11611234445) (lf 14027432077) (lf 7852679219)) (node (node (lf 118208171548823) (lf 138550679928886) (lf 118208171548823) (lf 118208171548823)) (lf 12416622771) (lf 981902380739747986) (lf 16980541676)) (node (node (lf 86322065875085) (lf 131956428636256) (lf 86322065875085) (lf 86322065875085)) (lf 12550758555) (lf 1794139) (lf 3260741))) (node (node (node (lf 110510650499207) (lf 119856431841296) (lf 110510650499207) (lf 110510650499207)) (lf 98967590600866) (lf 127007486173319) (lf 1117024664621220008)) (node (node (lf 114910844690577) (lf 12483584058) (lf 114910844690577) (lf 114910844690577)) (lf 11745419407) (lf 53331750412365) (lf 112434676543674628493180980)) (node (node (lf 84628054252200188107210772) (lf 117660629778496) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 12416639155) (lf 14564368533) (lf 3514795)) (node (node (lf 1288047087694561294) (lf 138554169589866) (lf 1288047087694561294) (lf 1288047087694561294)) (lf 139101174472891) (lf 53332555816989) (lf 3342675))) (node (node (node (lf 10403029131) (lf 117657945423896) (lf 10403029131) (lf 10403029131)) (lf 1384489) (lf 14564335817) (lf 62129722712109)) (node (node (lf 12013707411) (lf 16241680498) (lf 12013707411) (lf 12013707411)) (lf 132504104607917) (lf 132506252353743) (lf 1693419988130267192)) (node (node (lf 50031738724379) (lf 16107044931) (lf 50031738724379) (lf 50031738724379)) (lf 66524816023593) (lf 118211594469526) (lf 3473695)) (node (lf 53328528793625) (lf 1532087) (lf 15101264032) (lf 3162467)))) (node (node (node (node (lf 1335431) (lf 3539313) (lf 1335431) (lf 1335431)) (lf 88521223381137) (lf 12953460897) (lf 128108608643239)) (node (node (lf 43432789794827) (lf 128653330300956) (lf 43432789794827) (lf 43432789794827)) (lf 129204227498123) (lf 981897982156300426) (lf 1657386792259289136)) (node (node (lf 47830836387863) (lf 105565330604086) (lf 47830836387863) (lf 47830836387863)) (lf 133602945163411) (lf 63227757748243) (lf 876603)) (node (node (lf 8043618172539944263818) (lf 136353804124246) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 4094124083) (lf 136903762043033) (lf 3359035))) (node (node (node (lf 13355786375) (lf 3383707) (lf 13355786375) (lf 13355786375)) (lf 1368227) (lf 56630687883271) (lf 136905372803303)) (node (node (lf 113811198828687) (lf 10604027934) (lf 113811198828687) (lf 113811198828687)) (lf 12684992653) (lf 1504246261309063238) (lf 134706483716275)) (node (node (lf 118208171532435) (lf 117660227125306) (lf 118208171532435) (lf 118208171532435)) (lf 12685090997) (lf 5973385299) (lf 139104597409980)) (node (node (lf 103914654638221) (lf 15704342629) (lf 103914654638221) (lf 103914654638221)) (lf 35738222026805) (lf 6241869851) (lf 3342663))) (node (node (node (lf 92919001391241) (lf 131951059927056) (lf 92919001391241) (lf 92919001391241)) (lf 10846928731713944436742) (lf 1035941177416278150) (lf 7181459531)) (node (node (lf 7674638256168252850316) (lf 13825761358) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 62126769446957) (lf 62128917192783) (lf 139104664576213)) (node (node (lf 119307817394313) (lf 126456722931776) (lf 119307817394313) (lf 119307817394313)) (lf 12416639127) (lf 48934106488855) (lf 3522833)) (node (node (lf 10805829787) (lf 136355683172466) (lf 10805829787) (lf 10805829787)) (lf 139101174472885) (lf 53332555702301) (lf 3490135))) (node (node (node (lf 11476787339) (lf 128653061865496) (lf 11476787339) (lf 11476787339)) (lf 7046832169) (lf 15638012041) (lf 132507057873101)) (node (node (lf 14161207443) (lf 12215238710) (lf 14161207443) (lf 14161207443)) (lf 132503030800529) (lf 123709085556881) (lf 136905641238745)) (node (node (lf 50029859659787) (lf 117661569302606) (lf 50029859659787) (lf 50029859659787)) (lf 101717107875993) (lf 53332287348809) (lf 3195173)) (node (lf 35736342732825) (lf 1499295) (lf 106994141370980030466244642) (lf 3359079)))) (node (node (node (node (lf 89070240874630) (lf 3252619) (lf 89070240874630) (lf 89070240874630)) (lf 123705863938193) (lf 680003) (lf 127558852821158)) (node (node (lf 96216999387275) (lf 138548935098396) (lf 96216999387275) (lf 96216999387275)) (lf 6862972516324592599178) (lf 5436448843) (lf 132506990739664)) (node (node (lf 47830836371475) (lf 119858981978166) (lf 47830836371475) (lf 47830836371475)) (lf 8929043885775664726162) (lf 118211795902611) (lf 8389566573)) (node (node (lf 33537051025421) (lf 126458467762266) (lf 33537051025421) (lf 33537051025421)) (lf 12685107379) (lf 136904298930377) (lf 3408193))) (node (node (node (lf 11208417415) (lf 10939924496) (lf 11208417415) (lf 11208417415)) (lf 434221) (lf 118211393167559) (lf 136904835915945)) (node (node (lf 44533509398537) (lf 133051511095326) (lf 44533509398537) (lf 44533509398537)) (lf 11879702699) (lf 1504245711217672206) (lf 134156727894194)) (node (node (lf 118209782145159) (lf 126456320278586) (lf 118209782145159) (lf 118209782145159)) (lf 16443220149) (lf 7852466261) (lf 3195139)) (node (node (lf 846763051944411276) (lf 128658296356966) (lf 846763051944411276) (lf 846763051944411276)) (lf 68723570860061) (lf 14698561738) (lf 3342667))) (node (node (node (lf 900812294115631238) (lf 85772107743256) (lf 900812294115631238) (lf 900812294115631238)) (lf 127005338443943) (lf 5973286983) (lf 129207851638955)) (node (node (lf 1812111379) (lf 14631067738) (lf 1812111379) (lf 1812111379)) (lf 106114751783085) (lf 62128917192777) (lf 139104933028021)) (node (node (lf 7969822186296669536392) (lf 136352327729216) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 828762948696850582) (lf 1540279456911376406) (lf 3424537)) (node (lf 720663361889681550) (lf 139100905971869) (lf 53332555800657) (lf 3318163))) (node (node (node (lf 13624500363) (lf 138548666662936) (lf 13624500363) (lf 13624500363)) (lf 11342766217) (lf 43435877294091) (lf 130307900154029)) (node (node (lf 10182981059645284720658) (lf 13825851470) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 8855301943827363070096) (lf 132505178546321) (lf 136905574121656)) (node (node (lf 102814874558611) (lf 128656685744206) (lf 102814874558611) (lf 102814874558611)) (lf 136902151184565) (lf 66526426882073) (lf 3162407)) (node (lf 53330676293661) (lf 35738222010417) (lf 133056612294818) (lf 3211625)))) (node (node (node (node (lf 2617368583) (lf 3473785) (lf 2617368583) (lf 2617368583)) (lf 123708011454617) (lf 1679561) (lf 1908841)) (node (node (lf 113809185431687) (lf 100066161770526) (lf 113809185431687) (lf 113809185431687)) (lf 4094042157) (lf 7315628109) (lf 132506722107568)) (node (node (lf 47832446984199) (lf 128655075131446) (lf 47832446984199) (lf 47832446984199)) (lf 7852171315) (lf 133605361377491) (lf 8389369917)) (node (node (lf 85837127663781805736280076) (lf 136354072559706) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 103916399648923) (lf 9150593986187843240136) (lf 3522881))) (node (node (node (lf 9740205152083120300038) (lf 105562780467216) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 1482915) (lf 118210990497927) (lf 132506789159081)) (node (node (lf 114908697059465) (lf 1425571) (lf 114908697059465) (lf 114908697059465)) (lf 11879702671) (lf 114363102478478) (lf 68727597867123)) (node (node (lf 7896026205551422750854) (lf 136351925076026) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1396146674501828646) (lf 14564368595) (lf 3326211)) (node (node (lf 18144022454287) (lf 138553901154406) (lf 18144022454287) (lf 18144022454287)) (lf 68723839311917) (lf 120410617757850) (lf 3490127))) (node (node (node (lf 2885804043) (lf 102264782405656) (lf 2885804043) (lf 2885804043)) (lf 127005338427527) (lf 14027399367) (lf 1062978719843958954)) (node (node (lf 5570256915) (lf 15704342563) (lf 5570256915) (lf 5570256915)) (lf 132503030849705) (lf 114912858316945) (lf 1135041812513849524)) (node (node (lf 17044376608787) (lf 14630469699) (lf 17044376608787) (lf 17044376608787)) (lf 35737953558553) (lf 118211661586583) (lf 3391773)) (node (lf 35736342749213) (lf 1581243) (lf 1585320401323032608) (lf 3473761))) (node (node (node (lf 112710479126669) (lf 100066027552796) (lf 112710479126669) (lf 112710479126669)) (lf 15637815465) (lf 129206509478091) (lf 1080994218401956012)) (node (node (lf 99516339658901) (lf 1425509) (lf 99516339658901) (lf 99516339658901)) (lf 32439284424723) (lf 8855378520966094717072) (lf 1024115)) (node (node (lf 120409073885339) (lf 138552290541646) (lf 120409073885339) (lf 120409073885339)) (lf 136902151184537) (lf 123709622509781) (lf 3309867)) (node (lf 53330676293649) (lf 1441187618913452064) (lf 958565) (lf 3309933))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 3457393) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 106113677910161) (lf 12953559201) (lf 1612345848116068390)) (node (node (lf 17043571204107) (lf 117658213859356) (lf 17043571204107) (lf 17043571204107)) (lf 10994736873683535806474) (lf 120410416439435) (lf 1657386792527921232)) (node (node (lf 1237015) (lf 16644423800) (lf 1237015) (lf 1237015)) (lf 133603213615283) (lf 47834460741651) (lf 942171)) (node (node (lf 120409073868939) (lf 128657222615126) (lf 120409073868939) (lf 120409073868939)) (lf 9150449853405433495704) (lf 123709622509721) (lf 3473719))) (node (node (node (lf 9597689991) (lf 3342715) (lf 9597689991) (lf 9597689991)) (lf 352291) (lf 47834058006599) (lf 108807456308923179341512744)) (node (node (lf 96217938911367) (lf 117658348077086) (lf 96217938911367) (lf 96217938911367)) (lf 15906218155) (lf 15906480269) (lf 64329148424243)) (node (node (lf 100615582834823) (lf 105565599039546) (lf 100615582834823) (lf 100615582834823)) (lf 12685058227) (lf 1089988771796639890) (lf 139104597409980)) (node (node (lf 103914386186389) (lf 133055940280416) (lf 103914386186389) (lf 103914386186389)) (lf 102816351084699) (lf 6241869907) (lf 3293509))) (node (node (node (lf 92919001325703) (lf 123154966773776) (lf 92919001325703) (lf 92919001325703)) (lf 1368103) (lf 127008023044231) (lf 1925227)) (node (node (lf 6493974569610265067656) (lf 12885426211) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 792729753094504590) (lf 62127843434573) (lf 139104933028083)) (node (node (lf 84628054252200188107210760) (lf 119859653066816) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 101717107957927) (lf 16443416725) (lf 3547567)) (node (node (lf 1288046537603203086) (lf 133057014022256) (lf 1288046537603203086) (lf 1288046537603203086)) (lf 139100906021045) (lf 68725987057749) (lf 3359063))) (node (node (node (lf 11476770955) (lf 119856968712216) (lf 11476770955) (lf 11476770955)) (lf 3288670247) (lf 15638077641) (lf 68727060930637)) (node (node (lf 14161191059) (lf 16643981347) (lf 14161191059) (lf 14161191059)) (lf 132503030833297) (lf 123709085573265) (lf 1693419988130136120)) (node (node (lf 32437673615379) (lf 16241279043) (lf 32437673615379) (lf 32437673615379)) (lf 66524816023577) (lf 1777753) (lf 3490079)) (node (lf 35736342749201) (lf 1532079) (lf 15101198496) (lf 3228003)))) (node (node (node (node (lf 1204363) (lf 3178869) (lf 1204363) (lf 1204363)) (lf 106113677893785) (lf 869298094524989600) (lf 128108608413863)) (node (node (lf 43432789794823) (lf 131951865233436) (lf 43432789794823) (lf 43432789794823)) (lf 129205167055019) (lf 1053955576194228362) (lf 132507057856721)) (node (node (lf 47830433718279) (lf 12214362166) (lf 47830433718279) (lf 47830433718279)) (lf 133603213598867) (lf 102158438020455122562727954) (lf 745531)) (node (node (lf 8043618172539877081226) (lf 138552827412566) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 4094124059) (lf 136904298930389) (lf 3277117))) (node (node (node (lf 10134610055) (lf 83572547584016) (lf 10134610055) (lf 10134610055)) (lf 1400995) (lf 98530627489893313900199942) (lf 132506789404873)) (node (node (lf 6420178585566483398790) (lf 126454441230366) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 15906349229) (lf 12322785372643846045710) (lf 134706483585203)) (node (node (lf 118209782145171) (lf 119859250413626) (lf 118209782145171) (lf 118209782145171)) (lf 12416622741) (lf 6241820755) (lf 139104597409980)) (node (node (lf 720662262378037388) (lf 16241279077) (lf 720662262378037388) (lf 720662262378037388)) (lf 35738222026797) (lf 6107586587) (lf 3162443))) (node (node (node (lf 110511187435657) (lf 133050571571216) (lf 110511187435657) (lf 110511187435657)) (lf 10847144904496058220550) (lf 1035945575462789254) (lf 130307900334283)) (node (node (lf 7674638256168252850312) (lf 14362001443) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 35737416572945) (lf 53331750412305) (lf 139104664576181)) (node (node (lf 6789122479188201341064) (lf 128655746220096) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12282388647) (lf 47834326425623) (lf 3178773)) (node (node (lf 10671579287) (lf 138554706460786) (lf 10671579287) (lf 10671579287)) (lf 106115557073053) (lf 68725987057693) (lf 3539287))) (node (node (node (lf 13624270987) (lf 131951596797976) (lf 13624270987) (lf 13624270987)) (lf 7046897705) (lf 8560262142083443769480) (lf 132507057873069)) (node (node (lf 12013756563) (lf 12483674170) (lf 12013756563) (lf 12013756563)) (lf 132504104607889) (lf 132505178579089) (lf 136905641238713)) (node (node (lf 50031738740763) (lf 119860592590926) (lf 50031738740763) (lf 50031738740763)) (lf 136901614297257) (lf 66526963769431) (lf 3260709)) (node (lf 53328528777241) (lf 1433759) (lf 133606435250403) (lf 3424615)))) (node (node (node (node (lf 1105927) (lf 3375481) (lf 1105927) (lf 1105927)) (lf 123708011454621) (lf 811075) (lf 1044962122311188646)) (node (node (lf 113809185431691) (lf 10603487262) (lf 113809185431691) (lf 113809185431691)) (lf 8633859947400709554314) (lf 6241755211) (lf 132506990739632)) (node (node (lf 30238650327047) (lf 123157516910646) (lf 30238650327047) (lf 30238650327047)) (lf 8929061900174174208146) (lf 133605361361107) (lf 8389566557)) (node (node (lf 51131384569883) (lf 128657491050586) (lf 51131384569883) (lf 51131384569883)) (lf 12685107371) (lf 123709622395033) (lf 3440961))) (node (node (node (lf 13355901063) (lf 11678122000) (lf 13355901063) (lf 13355901063)) (lf 10773348927599370633250) (lf 127007486189767) (lf 128108608430249)) (node (node (lf 82209907429036952849072140) (lf 136350046027806) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 97318524510351) (lf 114912858300615) (lf 134156727763122)) (node (node (lf 6715326495144419672198) (lf 128655343566906) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 16443154581) (lf 7852499029) (lf 3227907)) (node (node (lf 846764701413179532) (lf 131956831289446) (lf 846764701413179532) (lf 846764701413179532)) (lf 35738221977629) (lf 14698561690) (lf 3359055))) (node (node (node (lf 900812294652502150) (lf 86871619387416) (lf 900812294652502150) (lf 900812294652502150)) (lf 127005875314855) (lf 7047094345) (lf 129758144512202)) (node (node (lf 3422724115) (lf 15033172003) (lf 3422724115) (lf 3422724115)) (lf 97318524526737) (lf 62128917192721) (lf 139104664330421)) (node (node (lf 7969822190145161576584) (lf 138551351017536) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1515577) (lf 1540278906820018198) (lf 3490073)) (node (lf 1318945) (lf 139100905906333) (lf 53332555800609) (lf 3375457))) (node (node (node (lf 86321394720907) (lf 86871887822876) (lf 86321394720907) (lf 86321394720907)) (lf 15637749927) (lf 50033081278475) (lf 139104396091597)) (node (node (lf 10182981059645553156114) (lf 14362722390) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 1466419) (lf 132506252353681) (lf 136905573990584)) (node (node (lf 120407060603027) (lf 131955220676686) (lf 120407060603027) (lf 120407060603027)) (lf 136901614280857) (lf 66526963769429) (lf 3211559)) (node (lf 35736342700049) (lf 35737953509409) (lf 827491) (lf 3342697)))) (node (node (node (node (lf 4764852231) (lf 3506553) (lf 4764852231) (lf 4764852231)) (lf 123708011454609) (lf 1745097) (lf 66528037642343)) (node (node (lf 113810124972175) (lf 102265185058846) (lf 113810124972175) (lf 113810124972175)) (lf 7315267629) (lf 14027432139) (lf 1990771)) (node (node (lf 87421443301523) (lf 131953610063926) (lf 87421443301523) (lf 87421443301523)) (lf 4094107701) (lf 120410953375891) (lf 68727329235005)) (node (node (lf 88521223397525) (lf 138553095848026) (lf 88521223397525) (lf 88521223397525)) (lf 103916399583387) (lf 8265118743802991411352) (lf 3547567))) (node (node (node (lf 9740205152083657170950) (lf 9664225296) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 1417385) (lf 127007083520135) (lf 136904835670185)) (node (node (lf 114909770817679) (lf 12214255651) (lf 114909770817679) (lf 114909770817679)) (lf 11745452199) (lf 114363102445710) (lf 66528306159701)) (node (node (lf 1253401) (lf 138550948364346) (lf 1253401) (lf 1253401)) (lf 1396146674501828630) (lf 16443416787) (lf 3350935)) (node (node (lf 17044242358287) (lf 131957099724906) (lf 17044242358287) (lf 17044242358287)) (lf 68723839311901) (lf 53332555817045) (lf 3539279))) (node (node (node (lf 5033287691) (lf 105563317338136) (lf 5033287691) (lf 5033287691)) (lf 127005875298439) (lf 14564270279) (lf 129207784521898)) (node (node (lf 5570453523) (lf 15704809578) (lf 5570453523) (lf 5570453523)) (lf 132504104607919) (lf 123709085573321) (lf 1135043461982617780)) (node (node (lf 17044376608779) (lf 15033172035) (lf 17044376608779) (lf 17044376608779)) (lf 66524816023607) (lf 118761685926086) (lf 3359007)) (node (lf 53328528793629) (lf 1581239) (lf 1585320401054597152) (lf 3490145))) (node (node (node (lf 112711552966797) (lf 102265050841116) (lf 112711552966797) (lf 112711552966797)) (lf 15637881001) (lf 129207314784459) (lf 1135037413930401964)) (node (node (lf 117108525703317) (lf 15436464230) (lf 117108525703317) (lf 117108525703317)) (lf 63225878470707) (lf 8855446076609772716176) (lf 1024107)) (node (node (lf 120407194820755) (lf 119861129461846) (lf 120407194820755) (lf 120407194820755)) (lf 136901614182553) (lf 136903762043093) (lf 3277107)) (node (lf 88521357631633) (lf 1441187618913386528) (lf 1892455) (lf 3342701))))) (node (node (node (node (node (lf 1138823) (lf 3482023) (lf 1138823) (lf 1138823)) (lf 123705863954577) (lf 12953526449) (lf 1612345298024710182)) (node (node (lf 43431850270731) (lf 119857237147676) (lf 43431850270731) (lf 43431850270731)) (lf 129204361732267) (lf 129206509461643) (lf 1657386792527921200)) (node (node (lf 17044108140563) (lf 16912859260) (lf 17044108140563) (lf 17044108140563)) (lf 133602810945683) (lf 63228026216531) (lf 942139)) (node (node (lf 6862900449933387776138) (lf 131955757547606) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 1531963) (lf 136903762043081) (lf 3506487))) (node (node (node (lf 10134560903) (lf 3391869) (lf 10134560903) (lf 10134560903)) (lf 417827) (lf 56630687948871) (lf 108807751456828358694338600)) (node (node (lf 113810124955783) (lf 119857371365406) (lf 113810124955783) (lf 113810124955783)) (lf 12685025453) (lf 1062963875027697804) (lf 7718199347)) (node (node (lf 118207768879239) (lf 12482797626) (lf 118207768879239) (lf 118207768879239)) (lf 12148170901) (lf 1089990970954113170) (lf 16980541628)) (node (node (lf 103914386186381) (lf 136354475212896) (lf 103914386186381) (lf 103914386186381)) (lf 846779546229620890) (lf 6241869899) (lf 3342661))) (node (node (node (lf 110511187370119) (lf 126453501706256) (lf 110511187370119) (lf 110511187370119)) (lf 56628540153895) (lf 1035945575865450695) (lf 7315742819)) (node (node (lf 7674566190327676371080) (lf 12886237248) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1450033) (lf 53331750412361) (lf 136905641320661)) (node (node (lf 101715094446217) (lf 123158187999296) (lf 101715094446217) (lf 101715094446217)) (lf 101717107957911) (lf 1098997070630109332) (lf 3326217)) (node (node (lf 88521357615255) (lf 136355548954736) (lf 88521357615255) (lf 88521357615255)) (lf 139100906021037) (lf 53332555767837) (lf 3424599))) (node (node (node (lf 13624254603) (lf 123155503644696) (lf 13624254603) (lf 13624254603)) (lf 7046766631) (lf 14027399305) (lf 110016824868412175078228012)) (node (node (lf 10403111059) (lf 16644333688) (lf 10403111059) (lf 10403111059)) (lf 106114751733905) (lf 132505178595473) (lf 1693419987324829752)) (node (node (lf 50029859659795) (lf 16643981379) (lf 50029859659795) (lf 50029859659795)) (lf 101717107974297) (lf 53332287348821) (lf 3522847)) (node (lf 53328528793617) (lf 1532063) (lf 123709555343520) (lf 3309923)))) (node (node (node (node (lf 1335435) (lf 3309941) (lf 1335435) (lf 1335435)) (lf 123705863938201) (lf 581699) (lf 127008828350631)) (node (node (lf 9961376916589078724614) (lf 133051376877596) (lf 9961376916589078724614) (lf 9961376916589078724614)) (lf 129204361715851) (lf 1053962173263995018) (lf 132507057856689)) (node (node (lf 47832447000599) (lf 113261912113206) (lf 47832447000599) (lf 47832447000599)) (lf 6863008549520194945170) (lf 120410953392339) (lf 13946297028757492023354)) (node (node (lf 1286173) (lf 123159932829786) (lf 1286173) (lf 1286173)) (lf 3959840795) (lf 123709622493337) (lf 3350935))) (node (node (node (lf 11208351879) (lf 85771570872336) (lf 11208351879) (lf 11208351879)) (lf 1466531) (lf 98531217785703672605851654) (lf 132506789404841)) (node (node (lf 7600842271574514024582) (lf 128653464518686) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 15906218125) (lf 1504246261309063182) (lf 133605898215603)) (node (node (lf 118208171532423) (lf 123157785346106) (lf 118208171532423) (lf 118208171532423)) (lf 16443187381) (lf 7852433491) (lf 3162371)) (node (node (lf 846764701413228692) (lf 16643981413) (lf 846764701413228692) (lf 846764701413228692)) (lf 35738222026781) (lf 12765561280206010400794) (lf 3244363))) (node (node (node (lf 110512261177481) (lf 136349106503696) (lf 110512261177481) (lf 110512261177481)) (lf 100617059377319) (lf 1646665) (lf 130307900334251)) (node (node (lf 7674638256168252833928) (lf 14362632278) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 62126769446953) (lf 62127843434513) (lf 134706483601589)) (node (node (lf 7969714099905612644488) (lf 131954281152576) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12282388631) (lf 1540279456911474758) (lf 3293461)) (node (node (lf 10671579279) (lf 138555109113976) (lf 10671579279) (lf 10671579279)) (lf 139101174472877) (lf 105181121517887267174711324) (lf 3391835))) (node (node (node (lf 11476885643) (lf 133051108442136) (lf 11476885643) (lf 11476885643)) (lf 11879653543) (lf 1663051) (lf 139104127639757)) (node (node (lf 14161240211) (lf 12886327360) (lf 14161240211) (lf 14161240211)) (lf 7084346957107568115856) (lf 132506252353737) (lf 136904835801273)) (node (node (lf 85232590957988797898440714) (lf 123159127523406) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 136901614297241) (lf 53332287348761) (lf 3309861)) (node (lf 35736342732817) (lf 864793395251757214) (lf 128658297348258) (lf 3457383)))) (node (node (node (node (lf 1006706695) (lf 3424633) (lf 1006706695) (lf 1006706695)) (lf 106113677861009) (lf 696397) (lf 127558852591782)) (node (node (lf 87420906365063) (lf 10940039198) (lf 87420906365063) (lf 87420906365063)) (lf 8633913990596238000266) (lf 7315497035) (lf 1085497268139327664)) (node (node (lf 47830836371463) (lf 12214640694) (lf 47830836371463) (lf 47830836371463)) (lf 8929061901273685835922) (lf 120410819158163) (lf 8389566525)) (node (node (lf 51131384569877) (lf 131956025983066) (lf 51131384569877) (lf 51131384569877)) (lf 12685107355) (lf 136904298930329) (lf 3473729))) (node (node (node (lf 13356032135) (lf 100065222246416) (lf 13356032135) (lf 13356032135)) (lf 1384611) (lf 113812943986823) (lf 136905372803273)) (node (node (lf 82209907429036952849072136) (lf 138549069316126) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 11879702695) (lf 114912858300559) (lf 133605831098546)) (node (node (lf 7896026205551489900690) (lf 131953878499386) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 1499191) (lf 6241820693) (lf 3285391)) (node (node (lf 1302559) (lf 133056342933606) (lf 1302559) (lf 1302559)) (lf 68723839311925) (lf 14698496154) (lf 3440975))) (node (node (node (lf 1138699) (lf 11678187544) (lf 1138699) (lf 1138699)) (lf 127004935774343) (lf 5436416009) (lf 129758144512170)) (node (node (lf 5570224147) (lf 15033720928) (lf 5570224147) (lf 5570224147)) (lf 132503030849709) (lf 123709085573325) (lf 1135043461982863540)) (node (node (lf 7969822190145161560200) (lf 13825065027) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 35737953558581) (lf 119311441748167) (lf 3522841)) (node (lf 18144022470681) (lf 7084401006900703232156) (lf 1585320401323098192) (lf 3408225))) (node (node (node (lf 112711552835723) (lf 10940022812) (lf 112711552835723) (lf 112711552835723)) (lf 12416589993) (lf 99740291233316286277107722) (lf 139104396091565)) (node (node (lf 86321931657363) (lf 14631157850) (lf 86321931657363) (lf 86321931657363)) (lf 32439284441139) (lf 8855446076609906966728) (lf 1121530463204868280)) (node (node (lf 102814874558603) (lf 133054732320846) (lf 102814874558603) (lf 102814874558603)) (lf 106115288604825) (lf 66526963769417) (lf 3309863)) (node (lf 53328528744465) (lf 11806208974138999439392) (lf 860261) (lf 3178861)))) (node (node (node (node (lf 2617434119) (lf 3539321) (lf 2617434119) (lf 2617434119)) (lf 7084274890716363292816) (lf 1745101) (lf 62129454243913)) (node (node (lf 113811198713999) (lf 105563719991326) (lf 113811198713999) (lf 113811198713999)) (lf 11879686315) (lf 15906480331) (lf 7852679267)) (node (node (lf 118207768879251) (lf 133053121708086) (lf 118207768879251) (lf 118207768879251)) (lf 7852204085) (lf 133605092909203) (lf 14020088509751603462204)) (node (node (lf 88521223397517) (lf 126458870415456) (lf 88521223397517) (lf 88521223397517)) (lf 12550824107) (lf 9150562459341049888920) (lf 3178821))) (node (node (node (lf 84122371432583) (lf 113259361976336) (lf 84122371432583) (lf 84122371432583)) (lf 1482921) (lf 127008023109831) (lf 1080992019110232232)) (node (node (lf 97316510998665) (lf 12215148598) (lf 97316510998665) (lf 97316510998665)) (lf 96218744414351) (lf 113813011087502) (lf 66528306159669)) (node (node (lf 31338296188951) (lf 12885450816) (lf 31338296188951) (lf 31338296188951)) (lf 1396146674501730326) (lf 14295916693) (lf 3449251)) (node (node (lf 1288047087694594070) (lf 133056611369066) (lf 1288047087694594070) (lf 1288047087694594070)) (lf 95509714816837451367415836) (lf 53332555817037) (lf 3162451))) (node (node (node (lf 5033385995) (lf 10201096216) (lf 5033385995) (lf 5033385995)) (lf 6715398561535624495238) (lf 15638012103) (lf 1941613)) (node (node (lf 10134659219) (lf 16107044899) (lf 10134659219) (lf 10134659219)) (lf 132503030849681) (lf 132505178595529) (lf 2039929)) (node (node (lf 32437673631771) (lf 15435874371) (lf 32437673631771) (lf 32437673631771)) (lf 66524279136281) (lf 118761685926038) (lf 3408159)) (node (lf 18144022437905) (lf 1581231) (lf 15101264080) (lf 3514795))) (node (node (node (lf 918828891648401546) (lf 105563585773596) (lf 918828891648401546) (lf 918828891648401546)) (lf 15637749897) (lf 120410282221707) (lf 1135039063399170220)) (node (node (lf 117110136348821) (lf 15704899690) (lf 117110136348821) (lf 117110136348821)) (lf 63225610002451) (lf 1728595) (lf 1024091)) (node (node (lf 120407194820747) (lf 123159664394326) (lf 120407194820747) (lf 120407194820747)) (lf 7084382990303170461848) (lf 119311441764505) (lf 3309875)) (node (lf 123705863954589) (lf 1441187618644951072) (lf 57731273252903) (lf 3285391))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x199a4e8c51b0ab9 0xb4447749d38bf2 0x12aa4ebc83513ab 0x118c21049d98996) (w 0x12fc22d84ba93b7 0x277e4eb868a93bb 0x1d724f0c82b0fd5 0x278e3c8875d9056)) (q (w 0x18744d349e5837e 0x20ac3c849e7933e 0x27ae0b681be93d3 0x12ea4f6c06b0159) (w 0x27c604f89ef89b6 0xffc3cdc7450f35 0xffc3a1879893e7 0x206440b49f58eca))) (q (q (w 0x1b8c4fcc79513ef 0x205c40c880293f7 0x27fe23185a093fb 0x1082500c5ed0c21) (w 0x1d7440a4a038b12 0x205c40c87d8940b 0x1b94504c5dd140f 0x28360f485dc9417)) (q (w 0x1f52507c61d0dc1 0x284e0e18a118eba 0x1b9250ac82b1029 0x205250bc73f102e) (w 0x283c3008a1993c2 0x20ac3c54a1b8c3a 0x22c426a88308f17 0x1fbe3a087ee943b)))) (q (q (q (w 0x16ca50fca150f01 0x9d43214a218906 0x289601684bc9447 0x12f44edc49d13b5) (w 0x28a64158800944f 0x28ae26d84e10841 0x1fe23a2c7450ecd 0x106433387a11026)) (q (w 0x28b635486548ff3 0x12f2517c423097d 0x108c2a74a318846 0x2264146889c9467) (w 0x13540fb85dc851b 0x28de0938560946b 0x28e6384870b1259 0x12fa51dc16d0381))) (q (q (w 0x18744ef4a27944e 0x7a40f2884493bf 0x8bc1868012947b 0x29061ae833a947f) (w 0x1582521c32f0db9 0x1faa522c45b08c6 0x1082523c6851452 0x292622d844b09b2)) (q (w 0x292e0f181090385 0x1c92526c323061d 0x1a4a527c2a1054a 0x14ec4ed4a518cd2) (w 0x16d42f185e514a7 0x162c37c4a558b6e 0x296636286b494af 0x70a52dc6690ca9))))) (q (q (q (q (w 0x24f252ec3fd13c6 0x24921e0c9550782 0xf061e083d10792 0x226252fc6370de1) (w 0x55a530c3e107be 0xdac0a64a6386aa 0x299e3ef87dc94cb 0x201c3dc4a698f32)) (q (w 0x1eee3ef87ba94d7 0x176a39fc73f0f05 0x5e400947839422 0x1bfc49e4a6d82ea) (w 0x29b44964a6f925a 0x234c0094a719186 0x5ec0b9817711a7 0x23a40094a7194e2))) (q (q (w 0x231e463801294e7 0x4a46bc8d70025 0x10fc25c48c39186 0x108426b85e494eb) (w 0x29de2f185950b1e 0x280a53cc4790b6d 0x29dc4b54a038afe 0x62c006818894f7)) (q (w 0x62e26b84208313 0x20ac3c04a7d9282 0x29fe4fc86e48f03 0x1e1a540c7810f21) (w 0x1d9419f8a838e86 0x17944ed85b2950b 0x2a2640c87c6950f 0x2a362a98a8b8ec2)))) (q (q (q (w 0x2054547c82b0f89 0x2a4e39f87609523 0x4a54ac0e70275 0x2a243db48bf917e) (w 0x24441ae898a952f 0x15b44904a999286 0x1f5254dc9151222 0x20a44134a9d951e)) (q (w 0x1d0e3a18764904f 0x269a3b2c9e90f89 0x27a648a894706ba 0x1db418087370ef9) (w 0x1df646782428e6f 0x90a467c79f0831 0x1cf43b848e991d2 0x3ac2da473d846a))) (q (q (w 0x2a7e36286f48ee3 0x1aca550ca6907f9 0x1bc0094aa38d8a 0x2a9e2f68656954b) (w 0x1f54554c82b0f69 0x1f3e41487ce9557 0x1bc2556c4330979 0x29ac3b14aaf8d8a)) (q (w 0x185a559c4b11563 0x2ade1298ab58c5e 0x70a55cc7ef0f91 0x2aee44c88f31566) (w 0x265255eca8d0385 0x2afe51c89350e1a 0x2b0644c8abd11e9 0x185a561c4850b65)))))) (q (q (q (q (q (w 0xebc4494ac584b2 0xebc49c4ac78762 0xef44834ac9911e 0x27d40e14acb90f2) (w 0x2b3e45d8012959b 0x1a6a465c8cb0025 0x144c2af4a499492 0x9d434d45138afe)) (q (w 0x11943204ad184de 0x1a6a569c6990d2a 0x201256ac46308d2 0x19642f94ad78e82) (w 0x15b44824ad980e2 0x18b42364adb91ea 0x196256fc4df15bb 0x19fa570c2a1055a))) (q (q (w 0x107c27e4ae38942 0x110c25e4ae5883a 0xe1411f838295cf 0xe1622084bc8707) (w 0x2ba611e82410701 0x4a575c27d08d9 0x12f2576c12f0256 0x20843974aef8982)) (q (w 0x8d4002876915e3 0x2bd630d86e295e7 0x1b9235ec6bd0dc9 0x150c0814af78af2) (w 0x1cc439780048a87 0x1cc622d844c8e5f 0x12ea57cc0350979 0x21c2398c4bf0e62)))) (q (q (q (w 0x23ba57dc35b06ba 0xa4a57ec8eb06ba 0x1ac0bd8a6d0152 0x2bfe26f842094db) (w 0x17c257bc35f15ed 0x1c432e45f18462 0x120c25f4b0180de 0x1a6423284f89607)) (q (w 0x1b432e4b058d2a 0x18743734b0780d6 0x2c2e33486569613 0x1e5a514ca290f69) (w 0x1ae439147418e82 0x1d063a08804961b 0x1c9a587c68907fe 0x2c4e35c8b118752))) (q (q (w 0x1c8a58ac4d50d15 0xd7444f4b178cd2 0x2c6e540833c9633 0x197c5864b1d87f6) (w 0x2c7e35c8726961b 0x1c8a590c1830b69 0x16ca591c7290666 0x14f42924b258a2a)) (q (w 0x18561298614964f 0x19ea594c2d90191 0x197c3944b2b8d22 0x1efe41087be965b) (w 0x1eb2597c6b90dc9 0x138c2ef47ad9042 0x29c0558ace9663 0x2cce24185ba8157))))) (q (q (q (q (w 0x1bc259ac9d71201 0x2a3c4004b378c36 0x2cee1af89529673 0x16ea59ec3ed11dd) (w 0x20643f64b3f8a36 0x2d0e21f84be9683 0x29f64a084dd14f9 0x21fa5a2c0690975)) (q (w 0xdc2b143b38766 0x39c2af4b478066 0x2d2e22e855e9693 0x28543da4b4d8896) (w 0x2d3e23285de942b 0x15825a8c24105e5 0x9ec3204a5394a6 0x1082320c6930d32))) (q (q (w 0x16042104b538a82 0xa9c1eb4b558af6 0x2d66220856296af 0x158424e845b0841) (w 0x164c2104b5b8bbe 0x1be419786da96bb 0xc941eb46db8de2 0x2d862b986e496bf)) (q (w 0x1bc437a827d0c7d 0x62e26e818a96c7 0xcf226ec4e30971 0x200c3454b658e7e) (w 0x14578879e96cf 0xbec5794af18832 0x8dc00942fb85ee 0x2da62778420846f)))) (q (q (q (w 0x178a5b5c61b0de5 0x1c8a5b6c5e508c6 0x13c2104b6f8a82 0x2a8655085d8809f) (w 0x20225b8c4d50bb9 0x146c2af4b738fbe 0x2dde23e85b696eb 0x16d251bca03146d)) (q (w 0x120c25c4b798a2a 0x18f42c386f096f7 0x1bc413e86f496fb 0x2d2e5a5856296ff) (w 0x8d25c0c727120d 0xc6c35187378e6e 0x271428d89969707 0x15425c2c7070e1a))) (q (q (w 0x19ea5c3c1bf1516 0x1ac424f82ad0c9a 0x17625c4c7270e46 0x2e360df8b8b9422) (w 0x6fa5c7c51b0b65 0x183c2f84b918216 0x87427585e49727 0x11c423a8af0972b)) (q (w 0x119422d861688eb 0x2e662f686b0972f 0x12325cdc2ad0e45 0x2e762da85b300e2) (w 0x2e7e19e8a930385 0x1c8c19582ad0485 0xfea5d0c6f516fe 0x84c27d4a7f94fe))))))) (q (q (q (q (q (q (w 0x10742ef8ba38bc6 0x1ae43704ba5883e 0x18443588ba78c36 0x2eae17486949753) (w 0x156015846100a9 0x17725d6c62b0d35 0x2ec62a98baf953a 0x181c30086210495)) (q (w 0x16542c784208c43 0xb1c30d869a9767 0x2ed61b283ff0dce 0x2da25aec58d16b9) (w 0x28442ee4b6989d2 0x13345dcc1c1176f 0x57c0df4bbb8112 0x15e450486e6977b))) (q (q (w 0x15bc5464a098c3a 0x122a5dfcb910216 0x158a5e0c4210a1e 0x1c45a24bc3887e) (w 0x2f164eb83fe968b 0x1f725e3c66f0ca9 0x134c3424b7396e6 0x146c47b461f8c3e)) (q (w 0x2f2637d86ff1206 0x12aa5e5c2f50d69 0x1f2a5e6c5dd1556 0x2f2a541c33d1506) (w 0x2f2e372833d0d72 0x6fc549ca930679 0x6fc2d68550979f 0x20ac3b387c517a3)))) (q (q (q (w 0x2f4e3f087d50f3a 0x15445eaca8b0385 0x2ede5db81be97af 0x6fa5ecc4cb0d09) (w 0x2f6e08c8a8d951a 0x17725eec62f0c25 0x77443c4bdf898e 0x2f8e0f1885697c3)) (q (w 0x21e25f2c70d11d9 0x170c4838be78792 0x17045c08be98b82 0x2fae37f89069703) (w 0x1e9c20c4bed8d96 0x2fbe0a888568f4f 0x6fa5f8c13f03aa 0x2f860ac817b17c2))) (q (q (w 0x90c33f825717b9 0x2fce01b861297bb 0x177a5fac36511dd 0x28643734bf78982) (w 0x23f4480861d0c02 0x2fe653088ee9433 0x29da5fdc66917d5 0x291c3004bfd8436)) (q (w 0x2ffe1f38be4948f 0x23b2600c68d0de1 0xf9c601c8ef0762 0x23b2602c89914c2) (w 0x7e45d84c0787b6 0x132c5234c09821e 0x1f7c3e54c0b8c3a 0x303e1488a3e981b))))) (q (q (q (q (w 0x2aea608c2190bcd 0x20d444c80890232 0x75410c82030982 0x304e47985e30bbe) (w 0x226260ac70111d9 0x1bfc47b4c1787ce 0x1a1260dc9071833 0x240430e8a0f13fa)) (q (w 0x1e743c44c1d91fa 0x307e5da88ee8f13 0x157a610cc1310ad 0x12e2611c55d006a) (w 0xc425c4c258982 0xb425f4c278976 0x300a614cb590882 0x2f92601c3e307ba))) (q (q (w 0x30b63938c2b8726 0x306448386cb0d6a 0xe8460a4c2f91ee 0x2262619c9071863) (w 0x16cc6174c358232 0x24042658c1c986f 0x2de43658c329873 0x30dc32686b10d6e)) (q (w 0x2dcc2eb4c2f985e 0xe941494c338d0a 0x15942b98c20986f 0x308c225855c9843) (w 0xb1c06588349877 0x2c604180b103aa 0x30f641a809d1131 0x30fe25c8c270899)))) (q (q (q (w 0x79c2ed8a110381 0x226441a816d09aa 0x20c00980a1012a 0x23b445d84bb184e) (w 0x31061ee88ee9423 0x2faa621c36d0df1 0x311e2108c458cde 0x303c1494c49985e)) (q (w 0x160c2ef4c4b80d6 0x313e57e86e2989b 0x23da61bc06f186d 0x108424f8c490b66) (w 0x7a444c4c2f985e 0x314629e8b629893 0x31142108c538a76 0x2ce42a74c55985e))) (q (q (w 0x2ce626584270d0a 0x2fc209fc13f17dd 0x15442ee8355020a 0x206c3e487db0dce) (w 0x2fbe3428805100e 0x2ce44798c3f0982 0x14fc29d88f515b6 0x187462284210a22)) (q (w 0x197c4808c55120a 0x23e447e8c2f09fe 0x314c6174bf197f6 0x286418f86c2988b) (w 0x203c21185eb1436 0x26c3e984bd0fce 0x134420c88350f4a 0x23c426084d309aa)))))) (q (q (q (q (q (w 0x240447e88fb1172 0x121c00986ff17de 0x2b6c30e8b3911e6 0x22ec4808c45120a) (w 0x13fc32f86450d3a 0x14ec29f85190a52 0x127c210851111ea 0x2fc45fd88fd185e)) (q (w 0x2c42584bef91f2 0x20043db85dd0d12 0x1f1c41588190faa 0x2c6265854f0f8a) (w 0x18845f8c119037d 0x1f7c3ce87f10ece 0x7742ed87dd0fc2 0x226443c80150b9a))) (q (q (w 0x6140c0817b0026 0x1ddc2f5870111da 0x10643d287d30fce 0x109c058856b0ace) (w 0x23c461f88f30996 0x1a7447d88bb1172 0x148427f865f0c8a 0x124428d88f511fa)) (q (w 0x19ac48084a50942 0x241c24f85b702b2 0x23dc28a84210cde 0x2c647c8c2f17de) (w 0x188621084a10bbd 0x31423b3c5110b06 0x22625f7c42116ba 0x16dc0c081591722)))) (q (q (q (w 0x1bfc38088f711da 0x153c3e388190ec2 0x215c61f88f3084e 0x177c0ea85650b2e) (w 0x19bc25089070bca 0x23d427f8bef093e 0x23f461780b10ece 0x14f460085de8ecf)) (q (w 0x1d9c335842116ba 0x215a3b3c0b1185e 0x20843cf47c78432 0x17ac3cfc4190fc6) (w 0x283c30084c90d82 0x200440a87f10d0a 0x1f143e5882b0fbe 0x1f2e213861d0a9e))) (q (q (w 0x133c3f385eb148d 0x8643d288350fa6 0x15cc2f0841910ae 0x1f2c2b285710ad2) (w 0x23d461f88f3084e 0x19bc25089071792 0x22e44788491093e 0x197c322869d11f6)) (q (w 0x18740588c2f09fe 0x23f43b389051202 0x108429d85de8f97 0x2fbe61780b10f96) (w 0x1c9c1f1840515f9 0x1c3448388ed0bc6 0xff25fdc6e70dfe 0x86c1d488ef13ae))))) (q (q (q (q (w 0x241c2f1872703aa 0x2fec2b988570dfe 0x201c40d879709ca 0x18742608685100a) (w 0x1e7a5fdc65f1202 0x153c23885eb0ae2 0x23cc21384ab148e 0x20ac3e487b517f6)) (q (w 0x1a144028801100e 0x23dc47a8bef0982 0x1454288853b0a7a 0x18743e584210a52) (w 0x23ec45c88f11202 0x13fc32f86450d3a 0x1d9c48280b1185e 0x145460c40b191fa))) (q (q (w 0x19a433589070842 0x2c661780b10ecf 0x1b0c3d287d3101d 0x187430047cb8832) (w 0x184c13886f897df 0x19cc1214bfb8c66 0x311629e86c90842 0x184a628c3430d65)) (q (w 0x1aca629c63304aa 0x1c9a62ac6c90606 0x1b14210853b1742 0x2a942db4ba18cde) (w 0x95c37f88f70a42 0x18cc24f86130cba 0x1b146228421120e 0x17b461788bb0a7a)))) (q (q (q (w 0x30dc2db4aa58162 0x108424f86730cba 0x23dc61bc5ed0a2a 0x17b455286ff0d66) (w 0x30bc5d089070162 0x1e8420c4aa59176 0x954607830e8f43 0x4c24384489743)) (q (w 0x19743088613006e 0x311611e82a50c86 0x184c181844304bd 0x315e32182430c22) (w 0x184430984431741 0x175a5d0c23f0bda 0x284441584c10faa 0x110c2a78c0f0f8a))) (q (q (w 0x2e8413a86190846 0x197448088bb18ae 0xdc2244a118bda 0x316e3088c598c26) (w 0x132c6198c5d8c36 0x110c30c4c5f91e6 0x121c009825718c3 0x317c62b8a1118c7)) (q (w 0x23d448084ff0cbe 0x311429e86b315b6 0x30bc62385190a22 0x22ec05885ed154a) (w 0x1f540ea85dc9423 0x19441584c1035a 0x4c3e284bb00de 0x108c221854f1896)))))))) (q (q (q (q (q (q (q (w 0x19745d082750c32 0x17b462b8c630bda 0x201c3e4854e80cb 0x1a1430c88050846) (w 0x316c30d864304ea 0x21e403288f30996 0x1acc6228a110b86 0x14fc29e88f515b6)) (q (w 0x22ec62385190a22 0x17b461784ff0cbe 0x19655289010162 0x20163088a230c31) (w 0x4c3708c2718b9 0x16dc359806f0d72 0x1284290851b186e 0x1454210849f0cba))) (q (q (w 0x1f1441588150bda 0x146c47a8adb0a9e 0x13fc45d806511ee 0x20142118905185e) (w 0x19605885ed154a 0x30bc28885570c41 0x1acc616867e8c43 0x107c28c853d188a)) (q (w 0x188461788bb188e 0x17b4402806511f2 0x2fca032caa50162 0x1bc11f80130c86) (w 0x1acc32e85b70dba 0x108461b849f0cde 0x19447b85150a42 0x30bc45d8aa5100a)))) (q (q (q (w 0x1bc2032c0b10bda 0xbc25e40b18c56 0x30bc3b380648c43 0xd7c10d885680cb) (w 0xfea3b3c8eb15fa 0x1b143914a119596 0x19641488be49447 0x2e865f18898954b)) (q (w 0x22ec0098aed023e 0x79c0fd8bf895db 0x19625f9c83517c7 0x30ac35a4c2d88de) (w 0x1bfc48386c50e4a 0xe8c60a4c2f80ca 0x311623e85b2986f 0x10846178c4791ee))) (q (q (w 0x312e01f80c6985f 0x62c62bc47b187d 0xf9c4764c5d8842 0x318e37f8c4698bf) (w 0x319636483030d69 0x154c633c10b10ad 0x154c54e85d698d3 0x1e963d2841898d7)) (q (w 0x1ac435b83290db9 0x318e631842098db 0xf8c35c83db189d 0x20545f28c0f0d6a) (w 0x2b2627c7eb1056 0x168426d806b0246 0x15742b184b9097e 0x17a462786010846))))) (q (q (q (q (w 0x11ec61486590caa 0x313e482842100ca 0x1edc2eb85a713b1 0x1fb441588190faa) (w 0x2d9a3f5c4cb0fd6 0x199c40c87ed853a 0x1b8461c87f7102e 0x1ac43f186b91042)) (q (w 0x22e447885e90bd6 0x1874322869d11f6 0x199e48084cb11fa 0x23f430e87eb0c01) (w 0x120455247f79202 0x158c093811f0026 0x168433387f70846 0x313c4798c3b0aca))) (q (q (w 0x124403288bb11f2 0x30bc482861d0842 0x2a9663188fd1202 0x12ec1ca80610525) (w 0x135c32c8ae1094e 0x7ac1fd406188f6 0x21e44778b6786ca 0x1c3447683c90786)) (q (w 0x215c40b88190f2a 0x30ec2b285850dc2 0x1ca435c83a900c2 0x19445d8aa50e46) (w 0x30bc482861d0842 0x318c48388fd1202 0x1ca41ca8be480c3 0x2a9623d88178cb2)))) (q (q (q (w 0x23cc21386670fed 0x23f40328adb154a 0x23d447b89050922 0x195a333c907188a) (w 0x286c2f486b70732 0x286e3a083fc8fef 0x13ac0ea89d713be 0x15942ef85e30982)) (q (w 0x23b41e188ef0fee 0x109c35c83a90e1a 0x317447987230e52 0x18447a866711f2) (w 0x318c4838c4511ee 0x241421088fd00ca 0x1fe2030c901185e 0x281c3704667853a))) (q (q (w 0x2a9657e83fa8fef 0x2fe2617c1dd0bb1 0x18a2627c1e303f2 0x99e300860704ce) (w 0x18a60f481fb1879 0x288c320849d102d 0x108403286ff120e 0x2f9c476406180c2)) (q (w 0x11d240bc16d02c2 0x188c00f85090a02 0x180430384ab0a9e 0x20ac3f887b50f8a) (w 0x31ac3ee87d50fbe 0x311a00fc4270bae 0x23aa030c42100c2 0x23ba23ac8ed07c6)))))) (q (q (q (q (q (w 0xbb441a450987fa 0x188e0f481e711de 0x2fac3638c2b0e49 0x18436386b500ca) (w 0x1f7661885b48f8b 0x241a1d2c3a51829 0x1f1447b8a230fba 0x18436386b500ca)) (q (w 0x30ae08c833c8f8b 0x283a5f6cbed00c1 0x4fa50ac9d9142a 0x1b942a98355020a) (w 0x20ac40388150f92 0x2f343da87b903aa 0x240432084c10956 0x23d456d8427142a))) (q (q (w 0x11bc24188f31876 0x1945f688f70b66 0x1ae447e87c5120a 0x4fe03085450a82) (w 0x30ec25a85b31831 0x23da3dac5df0aba 0x29fa3dcc6ff1442 0x23bc2b983651596)) (q (w 0x13ec10c821d10ae 0x7542ef841f174a 0x304c47548078bc6 0xf8c1f3817b043e) (w 0x23dc47685b507b6 0x201c27a86ff0e02 0x23d43dc88f3084e 0x23e42ef85e30f6a)))) (q (q (q (w 0x23f43e28905027e 0x1b2c48385410d72 0x2a94477406180c2 0x1bfc3ee88f6827f) (w 0x18439189070d6a 0x3f42a3406180ca 0x1ee639189068f6b 0x195c32a80730915)) (q (w 0x23f45f789008f8b 0x201e36587228fbb 0x23c400f85c10f71 0x23aa3dcc8fb1172) (w 0x186c34a482b8232 0x304e21389d897db 0xe661cc82a10525 0x241c35b83a516f1))) (q (q (w 0x1cc24586b10d96 0x10fc2ae43a5883e 0x30f62418c189863 0x2a9c3658907074a) (w 0x1942f686550d62 0x1ca45f543a580c2 0xe94210847d11ee 0x1adc32a80730732)) (q (w 0x1940308aa70bda 0x18ac34940619176 0x22ee548854e874b 0x702623c36514fd) (w 0x2acc0e04c5d8112 0x22441a4ab38112 0x14f43918c1a98c7 0x31be03080650842))))) (q (q (q (q (w 0xc522f7c2310bdd 0x8ac12f4315845e 0x17ce11885f284bf 0xa4a189c22f0625) (w 0x8b414b4293845a 0xa561168294852f 0xc5a130c22b04c1 0x8bc1884317845e)) (q (w 0xc3e117830e8623 0x2cd2526c22f1499 0x2840554b3587e2 0x2ae11783988143) (w 0x1892112c2250509 0x17ec36142858bee 0x10c620784308733 0x189a23bc41108ed))) (q (q (w 0x89c18046258bee 0x92e111824a8603 0x932286c4130a19 0x103c217424d8446) (w 0x10b6207842c885f 0x144a2f5c2290bd5 0x10d456f4513823e 0x1b0e1168a6c8c4f)) (q (w 0x2b62536c5fb1705 0x15bc6044ad98462 0x2e0e0058bdc95bf 0x1200fc56d003d) (w 0x1cec00247398e72 0x1cce39980048e77 0x8d2002c7350009 0x1dac11a47358ed2)))) (q (q (q (w 0x1dae3b682348ed3 0x106211ac76f0469 0x209438744198f46 0x1d6e414875a8e1f) (w 0x1d523a9c8190ea5 0x1e743a547558fbe 0x1d5e3ce87568e97 0x1ea23b6c8210fc5)) (q (w 0x20843b9476f9042 0x1cce41187328ee7 0x1f923b4c8230ed1 0x204c002479d9026) (w 0x1e8640987a0800b 0x10623b5c7ff0ed5 0x1f4c3a444198ffe 0x1d3e3e9874e8e93))) (q (q (w 0x1ce23d1c7d30f61 0x1f4c3d247398fa6 0x1d1e3c787468f4b 0x1cea3bcc78f0ef1) (w 0x8ac009473b8f1e 0x8ee11d80128457 0x4a118c2310025 0x8bc009422d845a)) (q (w 0x8e611c8012845f 0x4a3c7c8c90025 0x238c00947a9912e 0x1f4e43b80128f63) (w 0x4a3efc8e70025 0x20cc00947e391ba 0x2e00582428027 0x90a007c00f0485))))))) (q (q (q (q (q (q (w 0x10542f540118022 0x128459542438bea 0x17d61138a6c8bd7 0x2eea3f2c06f15b1) (w 0x78c5df47ff83ce 0x206655c86009027 0x184210851518dd 0x1943918bea9043)) (q (w 0x241c1ca87289047 0x195c38686ff11da 0x18403288230d52 0x1ac567482391ee) (w 0x22ec50748258976 0x196461b85b69053 0x1aa4391890708fa 0x194411847d0caa))) (q (q (w 0x148a410c82100c2 0x208e078822f088a 0x1ac21a3c3471499 0x1c2447b48338bde) (w 0x208444bc8ff10ef 0xfce1f986e29177 0x1b2c464c6fd120d 0x22ec28a86b111bb)) (q (w 0x208447f85ef0842 0x3c005822e91c7 0x29b638488fe91cf 0x3c43594ad99042) (w 0xd941ff4b2b8a46 0x2efe33a86409777 0x22625eec79b07f9 0xfac4754c0987d6)))) (q (q (q (w 0x30de085810f1132 0x1dfa637c0891581 0x311c42b4c718e72 0x61c104820311de) (w 0x1ca41d4839b0342 0x1adc076890518da 0x311e0ea86b10d72 0x159462386c51191)) (q (w 0x127c24e85e50bbe 0x16d435885b308fe 0x311e20f88ff0bde 0x31ce24e83a10b6d) (w 0x226408c8a830aa1 0x1d9c2b2859f0406 0x23ac63985e50bbe 0x238c20f82f50612))) (q (q (w 0x22ec28d88f509fe 0x30844144a83920a 0x23cc1f1842711d6 0x23f427484d71202) (w 0x1b94548855098e7 0x23ac3b3811918eb 0x167c101889907c6 0x31cc2f285df0aca)) (q (w 0x17bc54186b30d72 0x146c47a84ff083e 0x22ec41088e3188e 0x11e461f4a83920a) (w 0x31de38588ec98e7 0x2a0e41088ff1506 0x72c63ccab31131 0x16dc4798159084e))))) (q (q (q (q (w 0x13ac24e84d7106a 0x178c2ef81d50982 0xf0c3934c7b91fa 0x1bf41ad890711de) (w 0x15443e68789067a 0xbd418488eb021e 0x241c36286b318fb 0x215c38586fd11da)) (q (w 0x2a0c63d85650b2e 0x311c27f851b11ea 0x22ec41085ef11fe 0x1e2419e48bb91c6) (w 0x2a0e0b08bf091c7 0x311e359853d0d6d 0x12cc63dcab10381 0x32061ee88ea98ff))) (q (q (w 0x123a641c1c11131 0x12f425c8c8580da 0x19f2644c609190f 0x19f6349869b0552) (w 0x31dc47f4c899912 0x2b6447b85b50742 0x23fc46e88210d6a 0x19ea46ec8210842)) (q (w 0x322e3918727055a 0x108446e8515112d 0x275c34448979042 0xff246ec4c109ca) (w 0x286a646c9d71596 0x14446184a1b8762 0x13d463184ae991f 0x2b5c3444c638982)))) (q (q (q (w 0x324e10985e49923 0x13fc5194c9589d6 0x325e4fc86e69467 0x1a4c163861b07fe) (w 0x102c34c4c998d32 0x440058ace9937 0x13fc35a4c9d801e 0x91430b4c9f85ea)) (q (w 0x12ba651c61b1943 0x2242678c7b98f6 0x2e9e5d38692994b 0x1ca2653c1df1949) (w 0x32a637e89070786 0x20ae53083dd1055 0x208447f8ca918ed 0x22408c8acc9953))) (q (q (w 0x21e44758afd03b6 0x6040bd83e31132 0x32a44eb8c7711de 0x2b6447b882111fe) (w 0x23cc28d88f5106a 0x135c2d985b71202 0x13ac24e84a109d2 0x241444b8ad911ee)) (q (w 0x329c64d89009953 0x11bc23c849f11e6 0x146c2da85b302b2 0x20d444c88570b3e) (w 0x107c5ca82090436 0x23fa5cac5df0bca 0xa9c17748c99192 0x1a4c34c87290c5e)))))) (q (q (q (q (q (w 0x192434442ef8cea 0x2aa404484cf095e 0x19263cb8ad70f22 0x12ec61381850159) (w 0x2bf264dc47914f2 0x19241ff8ca787c6 0x1c2c4768c9b11e6 0x23241778901166a)) (q (w 0x80c10c8899106a 0x22ec41088ff0b3e 0x17940ea8905083e 0x32a45ca88ef0bbe) (w 0xbbe44b8ad911ee 0x2b3a45dc6fd11fd 0x2b3a59ac12d0266 0xea453f4c9b888a))) (q (q (w 0x232439187290d72 0x215c2d98365093e 0x23bc17785850a36 0x177c0ea8565172a) (w 0x2b6447b88210bca 0xbbe6548905112e 0x78443c81711131 0x13fc2da4b9583d6)) (q (w 0x1544655c1591953 0x32be1f188ec995b 0x313428d849d0b65 0x32ce0858b869963) (w 0x32cc44c818118ed 0x215c0ea815911fe 0x177c27f85650b2e 0x12842d985b70bca)))) (q (q (q (w 0x23d44648a23093e 0x2b6447b82ef1962 0x282177c8971042 0x1e6c50848218a42) (w 0x232638288f6912f 0x240a508c10f18e9 0x31d647b8ad98e0a 0x3272658c2ef15b1)) (q (w 0x12f265ac37306f2 0x11360368007089a 0x12aa65bc9e307f5 0x1c9a65cc6851452) (w 0x6fc44c4cbb8a7a 0x32fe1e48726997b 0x330632e82a50cfd 0x1a12661c1050ac1))) (q (q (w 0x2842662c7230cbe 0x77c5eb4a1186be 0x1f125ebc5730216 0x2c4c3724cc78cd2) (w 0x1e6c40a8cc987f6 0xa12665c7cd151e 0x2b3a142c7690fe6 0x6042db4ccd80da)) (q (w 0x20c5184ccf9132 0x1c0c47f4a318aa6 0x2372669ca2119a3 0x197c1fe879715ae) (w 0x241c39387230752 0x13ec669853d0df6 0x86c10c88ef13ae 0x240c210857310ae))))) (q (q (q (q (w 0x23760ea890105de 0x157c61180e7159d 0x16cc2da807119ab 0x108466cc50f19af) (w 0x1d843508a1699b7 0x225a50bcb911966 0x13fc2a887cd1996 0xd9450b81590b6a)) (q (w 0x226447788570216 0x2e94103821d0432 0xbbc481842109f6 0x336c47a88dd03aa) (w 0x12fa44bc5e30bbe 0x56421181c10106 0x1d7454785b70a9e 0xff433d87910906))) (q (q (w 0x1c9c39183a9055a 0x275c44c86fb120e 0x75410d820311de 0x240466984ff09ca) (w 0x16dc2418cd099bb 0x1f343a28b9102b2 0x2c0a66fc10b0aa2 0x153c33d8ce18846)) (q (w 0x1c9c3918ccb055a 0x23bc1b286fb120e 0x337c44c82090142 0x14f428b8cdd10ae) (w 0x237444b8cd309fe 0x177c0ea8cdb11ea 0xbbc48184210bc6 0x2d146138ace912f)))) (q (q (q (w 0x225c48248dd8b62 0x1b9244bccb111ee 0x318a352c33d0d4a 0x2240e0876314d6) (w 0x2cc447981cb1132 0x13d441a85e303aa 0x16d423781590bbe 0x2245eb41cb8b66)) (q (w 0x86c10488571132 0x1c8c3348cd098c7 0x11d266ec6fb120e 0x1bec48144758232) (w 0x72c29e8cdc99bf 0x225c17789030842 0x23b20e5ccb111ee 0x1c9c1e188978e0e))) (q (q (w 0x225a66ec6fb120e 0x2e5450b88990302 0x23ba5cac15906ca 0x2e562da8b9519ba) (w 0x2e5266ec1df1721 0x2b9c5674b958aca 0x23d45ca885699c7 0x15ec29d858f0a82)) (q (w 0x108465888f70396 0x72e1778903120a 0x2b3a5cac3d1035d 0x3272658c17f02fa) (w 0x1c9c3388ce58656 0x1b445bf86f50e46 0x33a63688c8a99cf 0x16da675c1590b69))))))))) (q (q (q (q (q (q (q (q (w 0x241a676c46f02b2 0x16346738cef8df6 0xbbc48184210396 0x72e177890319a2) (w 0x16ca678c6d10e45 0x33d627f8cf388de 0x33de1ff87410d15 0x23bc4eb8bbb10ad)) (q (w 0x2eee0ea8215041e 0x1b6267cc3330e51 0x84c5dd4cfb8666 0x33f601885629777) (w 0x33fe1f381c51131 0x33ee3918cfb0e51 0x23f432084c10f71 0x24142f485ed0d52))) (q (q (w 0x1c8a3dcc06100ca 0xa9c64e4d018cea 0x34165f487289a07 0x17b41488c9b1009) (w 0x18428f8065154e 0x18bc3668c9c9937 0xa243208693162e 0x1f1432a8657093a)) (q (w 0x742184d0780ca 0x342e0468af09a13 0x157a686c3fb11dd 0xf443944d0f8246) (w 0x7740f4887911de 0x205e40b87289a23 0x1ed636585110f69 0x3272689cc4f0bb1)))) (q (q (q (w 0x2dbc67d4d1585ca 0x34660fc88569a2f 0x184268dc1f907f5 0x10e43084d1d8c5a) (w 0x348621c85609a3f 0x1a4a691c41b0f89 0x1a52692c45f08b6 0x12aa693c69908ca)) (q (w 0x1a6a684c4af1a12 0x17b46364d2985da 0x154c00c84b29a57 0x17b432a44298852) (w 0x1b9c18f83989a5b 0x1b2c28886b09a5f 0x34be69786e09a63 0xc0c699c6cd0d65))) (q (q (w 0x126424a84aa9a6b 0x17400c873a9a6f 0x280269cc4b10956 0x18b433e8d2b1466) (w 0x1432519c41b083a 0x34ee2a7855301ae 0x2fe60ee81f317f1 0x35c2868d390f85)) (q (w 0x280269ec54f0aa6 0x123269fc0650c5a 0x34945004d41893e 0x11f464e84210c5e) (w 0x34b415083330d96 0x19a43948723154e 0x351624485b69a87 0x113c20c4d4782f2))))) (q (q (q (q (w 0x34ec27f87c100c2 0x240c47888fb0a9e 0x108428a80608833 0x352621e8ace8f83) (w 0x23ba6a5ca010a42 0x1f442e74c819902 0x280c66a45cf8f42 0x16cc2da848908fa)) (q (w 0x19ac23e86548fa3 0x33ec2a08cd89a9b 0x158a6a7c669162e 0x354e2228d51824e) (w 0x12c4255805d08ed 0x4bc0938ba09aab 0x48c65e4aed95da 0x126c3334ba1820a))) (q (q (w 0x1874333c6850d16 0x335e28d8cd69aaf 0x1fd26accbf910f1 0x11f43e04d5b8e7a) (w 0x34fc3168d2d1abb 0x302457e4d3f9402 0xfec53485d89813 0x34ac20e80609abf)) (q (w 0x2804234855c9ac3 0xa4a6b1c0610872 0x5e459f4d658542 0xcf435385509acf) (w 0x1f843ea8789151e 0x7a464c84c10bba 0x2bf447588990232 0xf6c1f183e711de)))) (q (q (q (w 0x23b437d89070cd2 0x35a638188ff0e0e 0x1e9c0e0808b0e75 0x1f8408984250e8a) (w 0x542ee8bb7179a 0x2b3c2e385cb03ba 0x6040c188791132 0x11bc244815902f6)) (q (w 0x23c447d85b30b6a 0x1c1c6574d6b9172 0x186c6508a40995f 0x2bf437286e70d46) (w 0x23bc6578ca191d6 0x27dc3f0878907b6 0x23b46b585d70fb2 0x35a448084cb0e0e))) (q (q (w 0x2762657c70311fe 0x2aa4657842319e6 0x23b46b585d70faa 0x35a448084cb0e0e) (w 0x2262657c70311fe 0x35b653383e7141a 0x6146a24d6f903a 0x328665088ee9a8b)) (q (w 0x23b41ed890507c6 0x333a6b8c9030e0e 0x1f644ec8a0d08de 0x153c3e48a8914d6) (w 0x35b43c38d710846 0x132c65784ff1ade 0x23d456d8d691202 0x23b41ed88ef120a)))))) (q (q (q (q (q (w 0x283a657c9030e0e 0x2a3c4fb854f0d42 0x1f72350c7d50fb2 0x20a43e4869f0fde) (w 0x175c6b584ff0a9e 0x35a448084cb0d42 0x241465788fd084e 0x1c1c4768adb11ea)) (q (w 0x1a7e481870311fe 0x1eca350c04b0501 0xa446a44caf9a72 0x17b4696865d00ca) (w 0x12246a487c0999f 0x14844768ccf08fa 0x350c4838d610e02 0x1c5c1fd4ccf9a7e))) (q (q (w 0x35b40f486e50f32 0x23bc57e88991ade 0x23b41f183db07ce 0x106c33f4d438e02) (w 0x34b432e8065054a 0x350c4834d498bda 0x24042658adb120a 0x18626a1c69f199e)) (q (w 0xc3c567834d087a 0x1ac407683290912 0x18435b85b50b66 0x1ae43594d6b8bda) (w 0x186430d834d0dc2 0x27dc2a784231402 0x28343ea87d9151e 0xfac1ee889911de)))) (q (q (q (w 0x25c0e9434d8bda 0x21e441a812102e2 0x313c0f981fb10ae 0x2984477889903aa) (w 0x35be30d8a009adb 0x153c4fb84230dce 0x35b42ee8ccb0fb2 0xd3453088ef15fa)) (q (w 0x1a1421e8d6e9ae3 0xf44394865f00ca 0x1f642ee81dd10f2 0x15443e48a8915ae) (w 0x35c40db811907de 0x35ac27f834d11d6 0x16dc037865c869b 0xd3456784891adf))) (q (q (w 0x132c2f68d6b0a42 0x108c27f8ba8869b 0x1f642a9855113ee 0x7a45068ccb0232) (w 0xf9c4778afd1132 0x17b41f183db11d6 0x350c265834d1753 0x23d44828ccf1202)) (q (w 0x184a1a6c69f15b6 0x1ca2667c61908be 0x2e7424f8d43872e 0x241c25485b50b66) (w 0x23fc38588ed0dfa 0x7a46654d6b869a 0xf6c6b8c8ef15fa 0xf9c44c81190aa2))))) (q (q (q (q (w 0x23d448283e311d6 0x23b437e890715b6 0xd3427f88ff0e16 0x18ec68a434d9ad6) (w 0x2c5c5288d270d9a 0x130426589010cd2 0x7a43ff8bcd106a 0xfac1ee889911de)) (q (w 0x2e2435c8a149a2b 0x34540304a159202 0x5c41f74b8988de 0x1b3420182a707ae) (w 0x19a458b87291a4e 0x16d42378061142a 0x16cc0ac8b890b66 0x340a50ac8fd0b6a))) (q (q (w 0x1ca469386cd0c76 0x24043348b1714a2 0x23fa5c4c4c10996 0x1c043858907142a) (w 0x285647e842711da 0x7741f18bdb11d5 0x5ec0c088791132 0x23f421385b502b2)) (q (w 0x2b6c34f834d142a 0xa5250ac90511ea 0x283a681c2a500e6 0x27dc69e854f0a5e) (w 0x1f543ec8aa9151e 0x345621384cb0bae 0x21e444c85cd185d 0x332617c17b0302)))) (q (q (q (w 0xfec1fc81d5058e 0x23bc57e86e50e2e 0x2a3c40a87cd0f36 0x19b410880809ad7) (w 0xbb469380cd0192 0x133441a80431ad6 0x1f0448080830982 0x11f460984b30956)) (q (w 0x2b3c2db83e308de 0x1a7c29089051a8a 0x1bf447f87c914d6 0x241c38088ed185e) (w 0x13fc2a78a890fb2 0xd3447e8427142a 0x12aa021cadb11ea 0x2ddc23787c11712))) (q (q (w 0x2c5a6b5c4270b6e 0x35526b9c669145a 0x34dc3d1c7e70f46 0x1f742658d150486) (w 0x35ac2d88d731202 0x168c45c88f111fe 0x1f243f78a6b0d3a 0x23f421384ff0a9e)) (q (w 0xf9c6b888989a2b 0x2bc269bc3e307b6 0x34dc4764d6b8116 0x13fc2a78d150e16) (w 0x241402188fd084e 0xd3456d8a150d3e 0x7c47e404391ea 0x2e243e28ba90bd2))))))) (q (q (q (q (q (q (w 0x23c447d86691a0a 0x106c47b84a91172 0x175c5038d2e803f 0x1bfc38285a50a02) (w 0x1cac5f485d6869b 0x2a2435c865f0fb2 0xd342a788291672 0x1804121876d101a)) (q (w 0x23f4213861d0fd6 0x7c48084cb1752 0x240c38688ed00c2 0x23fc37f89070e0a) (w 0x341a1a6c8f70e12 0x2414254801f0f72 0x1c344768adb11ea 0x1bfc48387051206))) (q (q (w 0x10c47b870911fe 0x12ac2d385d6803f 0x1f245448a6b0fb2 0x2ea447645a78a9e) (w 0x241c38289030e1a 0x132c38488ff0dfe 0x23dc482801f1202 0x1a7e47a8adb0086)) (q (w 0x169c34f842711f9 0x13fc00f89010996 0x2b6c47a8905069a 0x341a00fc04311ee) (w 0x19a458b86a91a46 0x108c08285628087 0x22640ee8bcd176e 0x5ec0c0846f10f2)))) (q (q (q (w 0xd362da85b302b2 0x1f643c489f71941 0xf9c44c8a0d0fc2 0x23bc38388ed07c6) (w 0x1c1c476844507b6 0xf246ac85dc8b4f 0x1ae4404872714ce 0x33ec32f8c390d0a)) (q (w 0x240447e861d0996 0x1dcc125469f920a 0x2b3c2d3869e8ee7 0x24141a6851d0a1e) (w 0x35146a789010996 0x1c0c47f870711da 0x7c48186fb120e 0x1a7e22285608b4f))) (q (q (w 0x19bc210843b0ac1 0x2b3c2b286fb120e 0x23fc38388ed1a8a 0x49c67d89030e06) (w 0x1f4428e850f159e 0x35142d3857910ae 0x1c0c48388ed11fe 0x241448186fb0e0e)) (q (w 0x2edc44c45a7803e 0x240456784cb025e 0x294408280e715da 0x117423184690ac6) (w 0x1c2c48388ff00c2 0x1ee60ac85650e02 0x241c3ae87d5185d 0x24040828a51037e))))) (q (q (q (q (w 0x118c23484cb0ac6 0x1594030834d08ba 0x21e40ee815919ae 0x16d40c0889902f6) (w 0xe6c394434d8a36 0x158c22285ef0d6e 0x127c48385a1024e 0x2e7437e841b083e)) (q (w 0x60c567834d11fe 0x16cc03887b911da 0x169c28d8cd70b6a 0xd3600f85d10952) (w 0x34ba1cdcd250ab9 0x1ff440889d3082e 0xa74134831f0e7a 0x27dc3458a0f0dce))) (q (q (w 0x30cc3ed87d915ae 0x6fa14ec61d0bae 0x11a452845a78f06 0xf6c477478388c6) (w 0x19a43c1839a8f73 0x23ac1af833c8737 0x203c4fb8d2e8fa3 0x16f46ab87a51006)) (q (w 0x1fae30e829d0b7e 0x32e412184710f3d 0x11c6265861d1816 0x7743fec9fb07f5) (w 0xf0c43c88ef15fa 0x1ca435c83a90792 0x11c432f880d8e46 0x108c68781291132)))) (q (q (q (w 0x15e42ae855f10ae 0x132c3f585650aea 0xe6c47e89010c3a 0x23ec0308d63089e) (w 0x241c47b88b911e2 0xa724fdc90311fe 0x1c1445c88fb1a0a 0x241c38688ed0e12)) (q (w 0x226250ac4cb0dfe 0x2e260918129101a 0x1f744e98b410fd9 0x2e242b0842308e2) (w 0x215c3f387fb0486 0x15dc2ba85790f4a 0x124430e8a150aca 0x326c032842111fa))) (q (q (w 0x132c28888f111f6 0x7c4fd80431202 0x241c38488ff120a 0x23b438289030dfe) (w 0x12a41a688f70e1a 0x1fee18286b28fdb 0x18d43388c9d0d9a 0x17b421c8a010f8a)) (q (w 0x17545d046358836 0xf240d849d38b56 0x21e441a817700ea 0x176c0ea8bf903ce) (w 0x20243a28a6713a6 0x23b432f86851016 0x226437f89070e1a 0x2b3c44c880d0246)))))) (q (q (q (q (q (w 0x158451b81230252 0x1bfc483870d11da 0x23dc38289030a3e 0x4a62bc88570aca) (w 0x197c39186a90f89 0x15d4094842308e2 0x18d447e861d0fd6 0x132c3f6841b089e)) (q (w 0x23ec4fd80431202 0x241425488b911e2 0x240c38688ed003e 0x23fc37f89070e0a) (w 0x7e1a688f70e12 0x10e093811f159d 0x4a62db80ef0a49 0xd3620f847d188a))) (q (q (w 0x31a2238cb690bc9 0x148a31ac5650b2a 0x32023f5c48b001a 0x97a3f6c35f06ca) (w 0x34fc667843d15a2 0x13fc2a7480d8bda 0x27ee64688ee93a7 0x285643c8acb16cd)) (q (w 0x21e447781ef13f5 0x2d9e1ed89fb906a 0x23bc4fd8a150f8d 0x198633088fe8f8f) (w 0x19824fdca0111f9 0x275c47e86891402 0x13c4232845b13be 0x1f1a330c2ef0982)))) (q (q (q (w 0x107423847c79776 0x1d942a94b8985de 0x215c163810f07fe 0x177c610859515aa) (w 0x23ac17784a909de 0xf8c482876703aa 0x1d9600f88f91206 0x20d408c857318dd)) (q (w 0x86c10e889910ae 0x7543b288ef0412 0x203447e84271712 0x241427783e311d6) (w 0x23b437e88ff11ea 0xbbc37f88f70e02 0x23e448386fb1206 0x1e6c50a4765803e))) (q (q (w 0x16543738857103e 0x2db4177480d8aca 0x10746a58d2a942b 0x16d454789d29713) (w 0x2034373817b102a 0x15942ca885706ca 0x1bec50a8902901b 0x274e00f88f9120e)) (q (w 0x2e2433084690bbd 0x19861778907120a 0x177c26084f113bd 0x23f4213861d101a) (w 0x240c17788f50cc2 0x1e5c56b88ef0df6 0x1d9448089d30f8e 0x7c47c8d45120a))))) (q (q (q (q (w 0x1bf447f870111da 0x198648386ff11ee 0x1f1e26286650d09 0x13fc2138d6111f9) (w 0x2242678c631576 0x226442b88350216 0x1984104821b043a 0x1d9448089d303aa)) (q (w 0x1bec37e890311fe 0x23e448284a911ea 0x178a330c907003e 0x72a3b2c4710af6) (w 0x20362ef84ef09d2 0x30624e9ccdf120d 0xbbc2c0890719ae 0x7c47c866113a6))) (q (q (w 0x106c316867c8cc3 0x2e2623785b693a7 0x72c250841f19f5 0x23e43308b6d0bca) (w 0x19bc6684ba1803e 0x107c481866119f6 0x2eee33a8cfa9753 0x7c47c8ba90395)) (q (w 0xffc1f187669753 0x1a24405879b17d3 0x23e448288ef13ae 0xf6c605c1d5003e) (w 0x1304278870711da 0x240c40685df1202 0x198467d865f1742 0x2ea420e801f11f2)))) (q (q (q (w 0x3bc24685b69843 0x30e65ce8525001a 0x285e0858cad142d 0x81c41a84cf1815) (w 0xd946658a171132 0x33ec32f81d511de 0x1c1c476841d0cc2 0x23e45d4859510ae)) (q (w 0x2e846108565003e 0x23b41ed8903120a 0x30e433489010e0e 0x240c33084a919f6) (w 0x23d45d4841d0836 0x225a464c9031192 0x301a44bc9031816 0x33ec32f88970e0e))) (q (q (w 0x130420e8ba11206 0x177c278880d1202 0x2ea433088c90b02 0x154244bc01f11f2) (w 0x23262b2859518ce 0x7c47c8a15112d 0x43c086824a942b 0x154c3028779059e)) (q (w 0x2a3c4f087e907fe 0x207c40a82430f36 0x7ac1b286e71432 0x43648088fd0c3a) (w 0x40a125c62d14a1 0x37e0aa815701be 0x3272086c5730219 0x2c4c1fd4779878e)))))))) (q (q (q (q (q (q (q (w 0x13fc3568c7c942f 0xe9c1e18c1e9433 0x1e6c40a848d00e6 0x5643e68a8f0b6e) (w 0xf9c44c8cb31192 0x23b45ce84ff1432 0x23fc384870b11ee 0x16543c188f510ae)) (q (w 0x13bc40685650b02 0x106c33089050952 0x7c47c889705de 0x23ba277ca1503aa) (w 0x82443c8857021a 0x277a086c1ff0406 0x2aa442b88010436 0x22455d84b10216))) (q (q (w 0x23f4213810d1132 0x241425486451402 0x240450a81d50d3a 0x116c23284c109de) (w 0x225c17784f1106a 0x2fa2086c01f11f2 0x275c1f388990c92 0x13fc4768c6311de)) (q (w 0x43447f8b9d0e16 0x12a42ef84f1106a 0x225c177841b120a 0x28540ea801f11f2) (w 0x177a324c4ef1202 0x23dc38488ff021a 0x43600f88f90c92 0x277c34283c31659)))) (q (q (q (w 0x2240e1876315ae 0x23f430e8bff1132 0x41447f88ed1402 0x2914384870d106a) (w 0x130423284f108b6 0x23d466b85df11ee 0x23e41778905021a 0x7543308897003e)) (q (w 0x4362778901142a 0x2b5c3728b0d0d11 0xffc3ca879713ee 0x23bc4eb84cf06ca) (w 0x7541038209106a 0x1b9c10e8bf4840f 0x2a3c0448815106a 0x187421386351582))) (q (q (w 0x81c44c810b03aa 0x285427789010aca 0x160447a89050cc2 0xbbc086859510ae) (w 0x18d600f88f9112e 0xf0c3b38ccb11dd 0x123403983a707c6 0x32cc50c81590b6e)) (q (w 0x106c5ce84ff1192 0x160447a856503aa 0x23fc177859510ae 0x23fc38588ed10ee) (w 0x226431a88fd1402 0x11742348857040e 0x240408685650b2a 0x198448284a909de))))) (q (q (q (q (w 0x7c47c889705de 0x19a464c401f942a 0x10ec0978560821b 0x81e2448bc1159e) (w 0x349c5d582c70a11 0xa842108c9d0c6e 0x1b4436983a908fa 0x2c5c39486550cae)) (q (w 0x1eb446744ef8cd2 0x125431acd550a13 0x132c609856b084e 0x147410346498a62) (w 0x81e2da85b716ee 0xa845fc8be70525 0x1ca432a86570912 0x18dc52846618cd2))) (q (q (w 0x225e26084cb1202 0x184c308803704bd 0x28562b285dc9193 0x240c44c870718bd) (w 0x1be41a488c89433 0x1bca1a4c61317f6 0x155255dc3ff06aa 0x1952285c50b0226)) (q (w 0x18dc2104ac18cd6 0x131c2618d6a9627 0x153c25584b30a06 0x10a621384290a16) (w 0x140e2c3857d0841 0x19cc5d0c06f0525 0x18425d4c6550cba 0x18c468f4bc18c62)))) (q (q (q (w 0x10e428e855c97cf 0x11f42448421159e 0x17142b385d697d3 0x184422e8c5a97eb) (w 0x301e2c8842097ff 0x33ac5f84c0b8b32 0x22c6854c1f89fe 0x142c21484b30ace)) (q (w 0x10a626184c7084e 0x1a4a285c3a31741 0x9dc64e4ba18cd6 0x1b4c37c82a71843) (w 0x2c5c31587290d2a 0x4a42d94c398cd2 0x18c401986168253 0x2fa4210869f088a))) (q (q (w 0x2b843944be988fa 0xdf464e4ae18ce2 0x186c37886f90da6 0x15bc2b588570cce) (w 0x23ec2ed85dd0a62 0x1082333c71111e2 0x318e3948c5f8cde 0x2eac3f08bdd11dd)) (q (w 0xa9c2608c9d0bba 0x1b4c68883a9058e 0x18ac39486950d26 0x2eae2b28669162e) (w 0x1972277c66109dd 0x142e2db8ae10a16 0xfea330c37b0df1 0x5d42da4bdd8762)))))) (q (q (q (q (q (w 0x31a61d883fc98cf 0x30343dd84290955 0x1bac6624429884e 0x1ce43bb4c6f8c36) (w 0x2f1e23e8bc68eef 0x31f633883c70e51 0x1b4c1e2c3c50e4d 0x32360c18ace9903)) (q (w 0x2fa42228d450b6e 0x23bc2118adf11ea 0x32d442b88eb0c2e 0x1be41be836d04e2) (w 0x31f46408c9d0c66 0x339c61c89010996 0x30e63ba824c97d3 0x10a25f4cbe9003d))) (q (q (w 0x13bc32a879908de 0x22e447888fb0cd2 0x1f6c33344ef803e 0x304c2148a6b1012) (w 0x132c45c88f111f6 0x215c56f88ea8853 0x32d41be836d11de 0x2b7e23781288ccf)) (q (w 0x23fc4818ce70852 0x17c4277890111ea 0x23d45f488fd1206 0x7c47c88ff18fa) (w 0x10a40f487b88853 0x10a648388ed11f2 0x19bc394839d0cb5 0xc4a1cec47d16ee)))) (q (q (q (w 0x196e2da83a70a3a 0x194432d85b119a9 0x23b438188ff1a8a 0x241c39089030e0e) (w 0x195a32dc9030df6 0x142c32d8729072a 0x1c1c47686fb120e 0xdb4481870311fe)) (q (w 0xe74210863d0df2 0x32742148cd916fe 0x17c400f8c7d1902 0x23b438188ff17d2) (w 0x240c37d89070e0e 0x1a14480439d91f2 0x3272214c61b0c6e 0xe7447b465b8cce))) (q (q (w 0x2a3c656439d9432 0x283408c87d5176e 0xf8c47788eb03d2 0x2eac48084cb07b6) (w 0x199e47a801f0aca 0x2eae0f1810b1761 0x215c2cc8bc7180d 0x13bc48084cb1756)) (q (w 0x199c47e85f1084e 0x159400f890311ea 0x2ddc3378d4289df 0x7c27785030ccf) (w 0x241c47688ff073a 0x286437d87070e06 0xe7647b890311f2 0x13be20e84650db5))))) (q (q (q (q (w 0x72c255841d15bd 0x1b6e47a834d084e 0x81a50cc73b0f65 0x21c3bb41c7838e) (w 0x12bc011824d05fe 0xcfc19e86db0956 0x43c3c887811552 0x275c475885707fe)) (q (w 0x32d41b6837d11de 0x75445c88f106aa 0x130440689010bc6 0x320463e8c9d04c6) (w 0x20d447a870711da 0x11bc00f85df09e2 0xd340e5841d0252 0x1bec483870311fe))) (q (q (w 0x1be447b839d1206 0x23fc1a681cb08ca 0x7c48185df0e06 0x2b32043c39d11ee) (w 0x23bc4eb82078112 0x71c1aa8cb51132 0x291437c8835020a 0x199c0e5846509e2)) (q (w 0x177c0ea8901010e 0x23fc63e85e3101a 0x1c1c381890711da 0x7c48184a90df6) (w 0x3342043c8f7073a 0x21c5ae8583069a 0x240c00f88f7073a 0x19c41ea8728810f)))) (q (q (q (w 0xe763698c9c838f 0x72a333cd1911dd 0x1a2a0e5c41d083e 0x43c47546db9436) (w 0x1dde1b6837d10ae 0x23ba406cb6914a1 0xf5464e4a1b978a 0x205c44c4a4587a6)) (q (w 0x4140988cbc902f 0x21e452287268263 0x71c43c4adf8b86 0x2da45d04bc58b86) (w 0x240c38280869743 0x2ffc2ab8060810f 0x2fa650085ed08ba 0x301e030845f0ab9))) (q (q (w 0x301a63ecbfb1191 0x35746a44c078a36 0x148435b4c818c62 0xd262f683489937) (w 0x18c4650c0651445 0x274e23189d2995b 0x23ba65ecb730bb5 0x327443c83cf03e6)) (q (w 0x6fa662c32b148a 0x127c2d94cd58212 0x342e28d85031a0f 0x20245fc8a670bb9) (w 0x29142658c6f10f2 0x159431586331202 0x161c03088ba98df 0x1bfc47b801f0a36))))))) (q (q (q (q (w 0x17a432a4d0f810e 0x153c3e487ef0c02 0x11f469688fd084e 0x18403287c109fe) (w 0x11a445d8d1591ee 0x21c37f85650c36 0x16d268ccd0f11ea 0x215c5d588990302)) (q (w 0x6062b280610b32 0x1c646aa861f0a11 0x304c2eb8bf5092a 0x2a245358ad70fb2) (w 0x60427f854f0f92 0x23ec265870111da 0x23dc2b288f911e2 0x23f421386450dfe))) (q (q (w 0x21c00f8d1917d2 0x60668788f50952 0x1842cc8c3710ad 0x15942a7855309fe) (w 0x2e265c484aa8a13 0x215c36481f91575 0xbac2cc88ef193a 0x19433682c71a52)) (q (w 0x1334349869b106a 0x23b46178b890982 0x1e6c53587d90e02 0x14243e687c91512) (w 0x23f421381811202 0x23e400f84a917d2 0x21c37f88f70aca 0x60668c8d0f11ea)))) (q (q (q (w 0x22ea284cbf51a79 0x288a0c0c9070302 0x60400f85030cde 0xcac32d4abb810e) (w 0x109c51187270ce2 0x225c3798be911fa 0x2aec47a8ca108d2 0x7c36288f90952)) (q (w 0x29b432dc0870302 0x2aee6858a22912f 0x23ac19e8119182d 0x2fa61aa82f50612) (w 0x15425fac3751939 0x1e04547833d193e 0x23ac0fc83fb0f22 0xdf43bb836d10ae))) (q (w 0xcac65a8c9d11de 0xab463786f306aa 0x23e451187270752 0x2aec47a86c50aca) (w 0x21c0c0889711ee 0xc37803e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14647012050793696149510),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,657604719695413264),(15,16644423759),(33,968369587665166474),(39,954875282531164297),(42,109412682498185),(48,1094503916161794222),(50,1094505017351143598),(67,16241770575),(80,113810124980367),(85,851278747542053002),(88,1121530463808970968),(111,534854176828936409132123234440),(134,5132046387854874463429220926685216),(148,1089991520709935306),(152,86446129026652080552804378),(159,96721149938645436258025504),(192,1135030265963724879),(196,981886983952629915),(197,123709286916303),(227,139103992914077),(229,15101239470),(259,195614173317910347790000766993),(274,1342130966025822218),(277,91819019944070),(278,94018043199622),(279,98416089710726),(280,124804368777350),(282,14905419600110310195234),(283,92918531571846),(284,95117554827398),(285,99515601338502),(289,194621209395299),(293,9335137998015349522633),(294,1324114368224616454),(303,819750800968704134),(304,1035927981128999046),(307,7302553858654636807934968194465862),(322,2271889873848535090615370251567138),(326,1058439931279917086),(329,837765199746654346),(330,1053937981860438154),(331,1053944578930204810),(334,1382810917918279483686216491992761506644754466),(375,133605763907758),(381,16616688732438838669006218255830958086),(384,11289920815357093109778),(391,837769598330101906),(392,1089973376620331187),(393,1089971177462849682),(394,1089973376486105234),(395,1089973376620322962),(419,837771247530205330),(420,75264598447103960252350638),(422,1090000317138518221),(449,1116998273120780440),(450,968388282986643591),(460,13724936101522781667380),(461,9335137998014275797193),(462,9335174032306101125288),(466,1121528814205984976),(473,7084252354570109820987),(480,851266649557827642),(482,139104597008565),(505,113643491678315715876069425),(524,56829263616899603087169029896732770374),(532,111230362932543817203417168),(534,12027664488512367419398),(535,12027736546106405347334),(536,12027736550504451858438),(550,69521130771167260804972683),(568,132506252378272),(570,783674167810842647),(571,12175328519691929477130),(622,1085491219147604166),(631,9298280542512233455817),(641,136903762043084),(644,263428914408217203861758589445367390724153234902499362),(645,9335110971468977619118),(646,12470512453668838203410),(649,118211795427475),(673,977380085656101010),(723,29319845686869884500394006),(743,2515266406971510306941989988876316),(757,1067481768574460076),(759,15705358563),(760,16242229475),(761,16242262243),(762,4316799350066922192914),(778,8560329705973257461929),(783,13577312604388663763017),(784,936862535235461255),(785,8892127876326069903391),(786,13282196222757367775272),(787,8892371093803075444872),(788,7637735751472508313633),(794,454634856505781752285016908601761049657410),(800,9150670557827942711496),(804,3724378273398822608778589574585425994185302082),(813,1058469072298426447),(816,1121523865061171353),(819,864786796168093729),(830,9298244509318241714380),(847,1040450275608019079),(848,70124486732194071539032209),(850,7626953570371634206016490371997718),(862,13872496542212319518776),(865,66196326350660617758793871),(877,309519165813032273038830600224),(903,15053101673180065120314),(919,14351864145614343323654),(920,8486466158039661658246),(921,14499438098204019736582),(922,14315123789751604543522),(923,2312442300355490579888528234397714),(924,14942159955973048975366),(925,15089733908562725388294),(926,15089887040847405711394),(927,3449143),(928,3023169),(929,3514655),(930,3547423),(931,3350793),(932,3318031),(933,3547409),(935,3318037),(937,3449113),(938,3514649),(939,3547417),(941,3416349),(942,3383583),(946,132506252402848),(947,8301854583969796792377),(948,14499591230488700059682),(949,14794739135668052885538),(950,3187043),(951,3187015),(952,120406859243667),(953,1751929944545746950),(955,9187311810307273973783),(956,9334903784443024359592),(958,963869287847886934),(960,3383607),(961,1139543212648243401),(964,3547447),(965,3383611),(967,80273610948675),(973,3547457),(974,3252579),(975,13097638698481107927106),(976,14647165200672710262850),(977,879038377109672928293121785926),(978,14942313105852063088706),(979,15052993570294320398402),(980,711649014735487006),(982,3187019),(984,1089951383434608754),(986,76473524181140849449738393),(988,12550783040),(989,3514703),(991,3187027),(992,8966176086145489240238),(994,8707921672962785788108),(995,13577366650333038239821),(997,2515308503280075497729613917339700),(999,3416411),(1000,93698466418669450288111638),(1001,702641815480746012),(1006,108207716328588271648784454),(1007,1116972981198831736),(1009,1053922586415644778),(1010,1090000867430719627),(1013,65894353330339971014951115),(1014,95665632256025),(1015,3481959),(1019,1589837196700745816),(1020,2515288693821595292415957181939756),(1021,1099011914909311157),(1022,36574286156377732552261664),(1023,3579064710499651502097),(1026,9150666051479267770566),(1027,139104530301141),(1030,9335137998015416770772),(1033,3579060201952221806617),(1035,9335115446477208117275),(1036,1544791853705740358),(1040,8966104024153605791887),(1041,69823509818040105039192202),(1042,62871780481830026556358790),(1043,3416445),(1044,299616552525258930575983132742),(1045,106114549735447),(1049,1099011915446534354),(1083,14631157867),(1099,1008925625220292687),(1117,15704899709),(1119,819735405792378934),(1121,837749804301860922),(1123,864771402066083904),(1124,8560329705972183711912),(1125,927821796849270862),(1127,14315123807345938333762),(1129,981864992377716826),(1131,1008886590141939808),(1134,66196474086762586370695314),(1137,1950089428668399638),(1139,810746350761476242),(1140,1135006073687965820),(1256,1094495120471548102),(1257,9298244509318174679241),(1258,864786793550454801),(1259,864786795631353905),(1260,12322934001327489499206),(1261,119311240405195),(1262,113813011112078),(1263,911181903773496907051444265040),(1264,3383655),(1265,2629919),(1266,1445673074652561430),(1267,9150621011627119288416),(1268,9150593972441799458873),(1269,10551947470165694996502),(1270,6420237140058287759494),(1271,932357836364718222),(1272,932357836364963985),(1273,1950094376537817120),(1274,1292568830941724704),(1275,3449209),(1276,3088705),(1277,8966176093291911954534),(1278,3088753),(1279,9150593986187708997784),(1280,1094503917638443206),(1281,119311441690777),(1282,3088671),(1283,3088737),(1284,299615645461932312132019552281),(1285,36574286124865180886564896),(1286,12986944725439260139551),(1287,13872496542763753201752),(1288,36574286084332234618626073),(1289,1589788262728384526),(1290,1585386372356243488),(1291,11807055682205630529568),(1292,12212041833064035336198),(1293,96721149902600146027741216),(1294,8855148803293056737310),(1295,3088695),(1296,129207314825423),(1297,139104933011692),(1298,936862535235330183),(1299,977397681265098894),(1300,3023183),(1301,116562259992721),(1302,9039999100585275711690),(1303,113813010628679),(1304,103370832354878964826816527),(1305,56829608601116984409045881011263176791),(1306,12987016787981636935697),(1307,968386083359498375),(1308,14631256171),(1309,10551947470165694996494),(1310,1008885485730537503),(1311,1094477525801844870),(1312,11437526296992653131814),(1313,1135043461982617785),(1314,1139514621251879069),(1315,34156139369264188121284678),(1316,72846340956976084891861126),(1317,10551974489564368805902),(1318,837771247731761298),(1319,139104596893867),(1320,1139543212648366288),(1321,7933050326129072193686),(1322,123709756276890),(1323,1121523864993988761),(1324,1139547611231568050),(1325,1139543212648317130),(1326,19647258394216945615552526),(1327,1121530463808848073),(1328,1581086),(1329,7969714099905478328377),(1330,55314591967526261657600136),(1331,3514721),(1332,2892097),(1333,3481935),(1334,15704899675),(1335,138553096355898),(1336,707150362641645626),(1337,1134987379708313724),(1338,1040449725382910154),(1339,123708950970521),(1340,120410416455834),(1341,8301998691460754096206),(1342,8301989711202151415872),(1343,36574286084320138514333728),(1344,2629943),(1345,86441553801710807428620317),(1346,1292563883072208918),(1347,8302021240798932779168),(1348,3449175),(1349,2810143),(1350,26599578080260235488083990),(1351,3383639),(1352,3088727),(1353,1292563883072307222),(1354,7896026205551691227270),(1355,2810191),(1356,9150548936445525671993),(1357,9150593984536427307062),(1358,2892119),(1359,1139547611231617208),(1360,29319845722916825407553568),(1361,1139547611231699122),(1362,792339660297383413826080702496),(1363,1094504467595583658),(1364,3383631),(1365,2892111),(1366,968388282987126926),(1367,1139547611231748312),(1368,2744607),(1369,24181431293125797785845777),(1370,1085494517078237350),(1371,1085494517078286505),(1372,2941271),(1373,9335174031209609765079),(1374,26599578080260235488051214),(1375,15705260218),(1376,1085496717980836042),(1377,120410617798795),(1378,1044962120432017583),(1379,1134992872366907451),(1380,8929061886975671803965),(1381,1135002774078496829),(1382,19647110820264355939139598),(1383,95667310641286),(1384,132505111175335),(1385,9150670557827942449320),(1386,132505715417264),(1387,3481969),(1388,16241770587),(1389,1117010367009792089),(1390,72846304000435343800713352),(1391,76473560885451966210875483),(1392,139103993151661),(1393,1135039063399211180),(1394,1080987070167130256),(1395,1040445877024571527),(1396,1116998273120780461),(1397,65289669010057027776749704),(1398,7932883661052659376161),(1399,113812742193233),(1400,2028448957264014187361744988487686),(1401,2028404384168011861222355525255174),(1402,1693481561117065272),(1403,13872496542762679066649),(1404,936862532081139847),(1405,1116976274834137143),(1406,864791195691196473),(1407,1085484072456282316),(1408,129207784136843),(1409,1058466322848465038),(1410,72846488503903778604712080),(1411,129207784038539),(1412,13872496541113814548536),(1413,1139543212648317098),(1414,16979501165),(1415,34156139261156903524630560),(1416,16980541501),(1417,1121528814004502732),(1418,13577312602189237452817),(1419,139104597450987),(1420,7084261359569871495198),(1421,1445686270402904086),(1422,19647258430258388293386262),(1423,16980082805),(1424,120410617634963),(1425,16980476085),(1426,133605361361098),(1427,1103514963975757970),(1428,62870599741574576577020040),(1429,73753441132045579415355603),(1430,16980082797),(1431,1693488158186602552),(1432,132506252411087),(1433,1058466323049865370),(1434,968374536876777610),(1435,136905573990505),(1436,2292179711696996176202508521848911),(1437,9150449786876590481433),(1438,12886204480),(1439,1094495120404332698),(1440,3449191),(1441,1040449725315760270),(1442,114363102093451),(1443,118211594215559),(1444,972895731106144403),(1445,118211594494102),(1446,69521167673662057454157958),(1447,128108205899977),(1448,8855301946026721869968),(1449,134704738697416),(1450,123709622509772),(1451,7084401006900703273116),(1452,968389382498336903),(1453,8302007728900538982550),(1454,136904298930380),(1455,7084401006900636123292),(1456,13872496542762007986201),(1457,9187577558973267247304),(1458,1896046233139953686),(1459,96723363570452281890570353),(1460,132506252378321),(1461,136905573728361),(1462,15101141152),(1463,139104060383445),(1464,12987016787981636993041),(1465,3023201),(1466,1094495120471548054),(1467,129207314784410),(1468,133605361361050),(1469,1058466322915647686),(1470,1121530462063894697),(1471,136905573990569),(1472,9002853376764601409627),(1473,623993417178057513059625566343),(1474,1080982122229792827),(1475,26599578134303431016529942),(1476,12323411414224139313222),(1477,1292586425544015904),(1478,29319845722898681519357974),(1479,133605361377482),(1480,10551929440923711389721),(1481,133056142303399),(1482,9334921783996583198868),(1483,127007620407462),(1484,1099011915513651410),(1485,139104597024941),(1486,1053962723422486732),(1487,16926990841650492131688462),(1488,8892389116998885998797),(1489,594279228904270660270693089437),(1490,8855450584058294812829),(1491,113648067033868526630674520),(1492,71032730754029767500349595),(1493,29319698144468883111927833),(1494,1121528813870252208),(1495,1544788004408262688),(1496,29319698144468883111936022),(1497,123709622419609),(1498,7626978365443625745080110658355225),(1499,29319698112917294823981078),(1500,29319698112917294823981070),(1501,9335169527061702934733),(1502,10551803340134145040406),(1503,76473708761179823231574216),(1504,1121523315976511686),(1505,1040449725517127830),(1506,76473228844061388218015835),(1507,1139539913509396685),(1508,118211661381757),(1509,7626953607247376734258221497638934),(1510,29319698112943136233275424),(1511,16926990841650492131721238),(1512,846837428425006340030243004438),(1513,106691061284777037918363670),(1514,1544752266454679566),(1515,36573216146123571549315086),(1516,13577312604388730871887),(1517,26599578080272879938953242),(1518,11806479192865622130720),(1519,12986944725439193096224),(1520,708167898059727413310809956374),(1521,95664021446673),(1522,12483674203),(1523,1121523315976626377),(1524,93700716980028431039578199),(1525,16912859227),(1526,132506990280809),(1527,13208413754460270772294),(1528,10551929453568162258970),(1529,95667176087585),(1530,9187311810307475964057),(1531,15101263953),(1532,95664021446685),(1533,1121523315976634537),(1534,123708951240857),(1535,8560329705974532849870),(1536,9187577559523492823249),(1537,100616991907901),(1538,95665900724254),(1539,73450914560762490050502830),(1540,864786794087391262),(1541,136903761952921),(1542,3514711),(1543,8966176068551625236614),(1544,1013428677374058641),(1545,100949475365906288218857546),(1546,12483674237),(1547,12550783006),(1548,14631157885),(1549,16913219758),(1550,594280738511622310113883914320),(1551,86446276168209071780134943),(1552,833264898989736108),(1553,118761685926023),(1554,113813011087441),(1555,114363102478471),(1556,968389382498762887),(1557,11437373169657520209951),(1558,129758144053323),(1559,871575983245397609599373942872),(1560,1040450275608510671),(1561,34156139369260889183813712),(1562,783713202419982359),(1563,1040454673788944463),(1564,1765467131706925062),(1565,8486475169637500305608),(1566,1058459725510066301),(1567,8486466158589753508040),(1568,12282347584),(1569,1121523865061089449),(1570,129207314825421),(1571,133605831123122),(1572,783713203091152929),(1573,62870046267194771252543623),(1574,136904298914000),(1575,95664021446681),(1576,1099011914909294775),(1577,1121523315976364201),(1578,1121529913046130869),(1579,71032878368518053767520456),(1580,70126220951341723301773511),(1581,8560329705974331457736),(1582,10551893412126692425745),(1583,1139541013624946888),(1584,1040455772629418119),(1585,1139539912569716924),(1586,1121529911972389045),(1587,120410617389203),(1588,11806479192865622065184),(1589,29319845722928921377816598),(1590,9298276039463033012434),(1592,11326598117525976858630),(1593,69521315265630145689002184),(1594,16242131118),(1595,12483674219),(1596,430850889193021988166441320465),(1597,24181431311140196295327758),(1598,75264192600716640590938286),(1599,23879015370781403396653070),(1600,5111783787710884103429731076759726),(1601,10552321323360592281614),(1602,1053962173263995023),(1603,8634058125577939419334),(1604,5111763977949840365782045375979724),(1605,1139544862251368652),(1606,8080516173083016511622),(1607,8966158070098450620623),(1608,1914091971287842864),(1609,123709018054801),(1610,123708816728209),(1611,1445722007819452472),(1612,596758433233301074223644999712),(1613,1094498968963268755),(1614,98967724851368),(1616,9335174031210683367598),(1617,127006881423399),(1618,34155069322960886986653713),(1619,864793944470265913),(1620,14698102867),(1621,14697521179),(1622,76473745663677920362422446),(1623,6775144348107096136484854834585618),(1624,986383986577334406),(1625,26599578134303431016529945),(1626,1121502422503899308),(1627,1292568831210225696),(1628,34156139369251542462447686),(1629,139102516830396),(1630,1661881594988331040),(1631,139104597008541),(1632,76171182140359338062610634),(1633,118761685827607),(1634,76471531793146757360918561),(1635,76473450479738995181469900),(1636,931027632942772622292937015328),(1637,103674723629439686550159392),(1638,914326391666892934),(1639,127008761258150),(1640,15704899699),(1641,986403781008015475),(1642,10551785325735635533849),(1643,1094495120471548078),(1644,986407080080089262),(1645,8080646800015487467694),(1646,10551929440373620023313),(1647,16241770621),(1648,1058466322848006215),(1649,69823140860620288189120650),(1650,851282046076944552),(1651,9335174026811361894574),(1652,9335174029561348923596),(1653,14698561563),(1654,14697455643),(1655,16912859251),(1656,139104932954325),(1657,14698561611),(1658,14697521227),(1659,34155991687204313848217632),(1660,139104664518837),(1661,1139547061408858324),(1662,968389378673074311),(1663,10552379878951438434318),(1664,139104597450957),(1665,1067481768171782315),(1666,76473265796096880548749403),(1667,130306826453197),(1668,827042477460455760500823244872),(1670,11806780993964106776608),(1672,9335115446473114001439),(1673,12987291507559175487513),(1674,4929207425958530957841339486232655),(1675,1139547061408858329),(1677,11806353092076122865689),(1678,1085494518957547718),(1680,1040450275608436886),(1682,132506990485703),(1683,132506990485680),(1684,1085495067505336465),(1685,76171477315286115515269330),(1686,1094504467595583690),(1687,931043344219167655751412547668),(1688,1139544311555875029),(1689,1139544311555596466),(1690,1139544311555612853),(1692,8296332496021207130562548075782162),(1693,846853145309220565352855535686),(1694,3813882065134267505692918882532686877061300258),(1696,1067481768373346442),(1697,139104060137627),(1699,129207314391179),(1700,76171292834334579537559726),(1702,1085496717980950733),(1704,968389381894381703),(1705,1040449725516685447),(1706,827043686533867342118183862342),(1707,4103505916690493054526937070523963172245274690),(1709,13318999609771288756258),(1711,29319845722916825407619104),(1712,76171477315286115515252910),(1713,8966176092743297286318),(1714,851282595832750218),(1715,8966104026352293486731),(1716,72844200643717842040717399),(1718,8080457604843490779166),(1719,1058470171944501387)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404126,get4 s2404126 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404126 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x288c33a89d91201 0x11a430084210c96 0x23b45f486f30c36 0x1e2453587ef0e16) (w 0x14ec2a787cd0f92 0x109c35886b309fe 0x23d461b88fd0bde 0x23fc44b88f71576)) (q (w 0x15940c086c50cb6 0x60647c801f010e 0x327465a83750ccd 0x108c21389fa8c97) (w 0x153c2828cae8cb7 0x2aa454784191aaa 0x31ac61987d50cca 0x23fc45c88f10bae))) (q (q (w 0x7a404746678996 0x176c3a4801b03f6 0x278453387e70c0a 0x291c40088090486) (w 0x17431a86650f8e 0x23c447d8c130962 0x199c2b3856b0996 0x1e7c121408f884e)) (q (w 0x2d0440086010f8e 0x1ee23a4c7b71552 0x15ac2b38749011e 0x320447e84270cce) (w 0x1a7447888fb0d02 0x301c47a861b120e 0x1bd2047c8ff11ee 0x1aa442b828917ea)))) (q (q (q (w 0x353423e856f0cb2 0x1f0468a806100ca 0x23d430d86390c6e 0x1422333c8f7180e) (w 0x2aa45478a670c92 0x109c34288011012 0x132c04788fd0e32 0x23d433389011902)) (q (w 0x23c447d861b180e 0x23fc47b869d1172 0x241c38088ed0dfa 0x141450c8476811f) (w 0x153c02e8019082e 0x2a3c4ec84b11a7a 0x175c63587d51552 0x1e406240198996))) (q (q (w 0x2b2c026820b0a13 0xdf447789d7193a 0x1c7c37c82c706f6 0x1a2437886b90d92) (w 0x1f6c3eb8ad7104e 0x7a460b4649920e 0x1f0432485da8ccf 0x20c24886650cce)) (q (w 0x132c47d84b10c6a 0x198447785670ad6 0x196c00c856f10ae 0x23d447888b90d3a) (w 0x23fc38088ed19ae 0x23c47b89070dfa 0x21c0c088f917d6 0x199c2ed4649803e))))) (q (q (q (q (w 0x23bc3248a6b0fb6 0x642b788570cc2 0x1a7445c88f10996 0x23b466b88f50cb6) (w 0x1bf447f88f70e02 0x6045f5808f120e 0x66043801f11f2 0x12ac33682891859)) (q (w 0x1f543bb8aa9193a 0x3082324c5d718d6 0x1996349869b0cda 0xf9c0ac81fb18f1) (w 0xa9c17283a7106a 0xa2432b86950d56 0xdf44778c9d0cda 0x19242b788570cc2))) (q (q (w 0x1be436486650982 0x196c00c89010de2 0x23fc47b8cd711ea 0x241c38088ed0dfa) (w 0x23e40c08beb011e 0x23f200cc01f010e 0x18d4237861f1a92 0x23ec5358ad713b2)) (q (w 0x132c34088ff11e2 0xfec1aa86f88513 0x175442b866111de 0x1e5c3e484190ade) (w 0x1c6438d869d0512 0x23d432d85c90b8a 0x23fc47b801919ae 0x2fac04789070dfa)))) (q (q (q (w 0x21c00f88f90302 0x1f245358b888513 0x343230fc8f70832 0x215c3de86610f36) (w 0x15ac2b785d50c6a 0xd5433284c10c3e 0x240437886f90d92 0x23d40bd865b0512)) (q (w 0x17142e48cd710f2 0x23c00c871b0b9a 0x1bf438088ff11da 0x23ec4838beb11ee) (w 0x7c043869d11e2 0x1c9200cc18111f2 0xcac3bc408f8cee 0x108433a8a228513))) (q (q (w 0x339230fc5150bab 0x1bd45118727055a 0x60400c86c516fe 0x1ac200cc01f010e) (w 0x164c5a741819656 0x7c00c808705de 0x1c662f68be68c93 0x1c7e177859319ad)) (q (w 0x6417785930bbd 0x305a3a4c087003e 0x1d2427888350112 0x23d432d8aa90962) (w 0x23dc38088ed0e3e 0x7c00c82ef0dfe 0x192448386fd11fe 0x85450d465b810e)))))) (q (q (q (q (q (w 0x13c45b385e303aa 0xd5432d87910bbe 0xbbc2c986490df2 0x1c04476801f010e) (w 0x164c5fb8019120e 0x7c00c808705de 0x1b24332867c8c93 0x2da431b86f10df2)) (q (w 0x106c0e586491202 0x6404382ef0b26 0x2d3c3784649803e 0xbbc2c986490d8a) (w 0x6600f80870032 0x16ec0ac81cf1905 0x1d14547854f09fe 0x20c2ec87e10faa))) (q (q (w 0x215c2c88128803f 0x12ec211801f189e 0x159400c88f30972 0x10fc308408791ea) (w 0x12e422e8c3e8c93 0x1c7e29d8a208cb7 0x320a3a4c3950525 0x289c3bbc0830142)) (q (w 0x155c2ec87e10e8a 0x16cc0ac8c4f0a3a 0x15f423c8a7910ae 0x6447985030b16) (w 0x120c04347798aca 0x4a2043c01911e6 0x1644210879f88f2 0x21c66847c78b32)))) (q (q (q (w 0x14ec66940879206 0x1f1c04384630b3a 0x23cc56c88f70ef2 0x21e48188f90032) (w 0x16ec0ac8cb11905 0x108c041854f09fe 0x1de625c84bb184e 0x15823e3c2a50525)) (q (w 0x10823ebc441144a 0x25456747e78a7a 0x1b4421048278136 0x27ee2b78d12912f) (w 0x331450cc6710e49 0x18a44774a1b8c96 0x79c50985da944b 0x209c0e888351132))) (q (q (w 0x12e425f84c10106 0x41400c88f30906 0x14742b08cd11427 0x240c47a8c31087e) (w 0x4a2523c01911e6 0x14f45104acb99ce 0x1bec56589069657 0x28ba565c5491206)) (q (w 0x2b2a5b3c5550106 0x644798a470906 0x21c56c88f711f2 0x16cc28b8826948f) (w 0x1082565c4bb0252 0x291c6684b8999d2 0xe8c2dd4a479206 0x1ac56782930a3a))))) (q (q (q (q (w 0x336a1d1c7d70976 0xe8c28584a109de 0x120c32a865d054a 0x6447988f519a2) (w 0x4a21d1c90311ee 0x2f9e2418c3f083a 0x2b8c2108b2b1801 0x2f9c28584a109de)) (q (w 0x120c32a865d054a 0x33c421044ef8be2 0x15242778cd095c7 0x23dc52385f10746) (w 0x240c00c88f315b2 0x333425e4087810e 0xe8e21f8a750fae 0x1dda277c1c31131))) (q (q (w 0x2dcc3444a4782b2 0x153c010842e95b3 0x3ac2b04be78aa2 0xe8e618843f0746) (w 0x20c08281d109dd 0x10843378cfa83a3 0x2bb6576856089df 0x1974035c06b0975)) (q (w 0x14745094be9890e 0x23cc21f8c310ac2 0x14ec2774a138032 0x142a5fac4631442) (w 0x120c53a8c178be2 0x2fd45098c169843 0x120c66f89071842 0x20d25fac01911e6)))) (q (q (q (w 0x108c00f8be31596 0x6447984b90976 0x209c5174acb91ea 0x13fc0778ae50a9e) (w 0x120c51085b709de 0x70c0e7889895cb 0x20c27f854d0b76 0xd941b1803c8a9b)) (q (w 0x1eac1ff80b70e8e 0x20ac21788ef13aa 0x7c2a685510042 0x12fc41a808317c6) (w 0x2b94227843509c2 0x1e6c3a2874b151e 0x13042eb87e10faa 0x23d448085fd1596))) (q (q (w 0x120c56d8cdf120e 0x21c482801911e6 0x337c4838c1711f2 0x120c04388f917ea) (w 0x7e00c88f318ea 0x136438f8a0313fd 0x120c47c8a751426 0x33ba010c01911e6)) (q (w 0x842f886550cd2 0x31d42418903010e 0x8600f801911e6 0x8447a8adb1ad1) (w 0x21c48288f9003e 0x10c42b401f9206 0x862b285790ac2 0x2b3a01ec47b1581))))))) (q (q (q (q (q (q (w 0x291a021cbe90fae 0x120c51085b70a3a 0x10be07788dc810f 0x15362418a210b6e) (w 0x3bc2a78777145d 0x28842db84ff02b2 0x4b45e147ab8906 0x1084567825f0a1e)) (q (w 0x11a423c8485005e 0x10fc1d18a75097a 0x310412f412d84ea 0x12f413a802f0c52) (w 0x334246ec6190c22 0x176200fc903003e 0x280c57649d5940e 0x215c25c8479090a))) (q (q (w 0x334448149ff989e 0xf3c1e58c9c940f 0xb2c167873c9427 0x2b0608c81c2945f) (w 0x2b2e43c83d10e4d 0x30a40c18185159d 0x1c044768bc9167e 0x23ca572c6ff11ee)) (q (w 0x1ee2576c0190f56 0x23d457687b98cce 0x23b447b848315ca 0x1d1454787010dfe) (w 0x241c47c87e10faa 0x2b9600f801911e6 0x1082576c43300c1 0x305e0308bf58a32)))) (q (q (q (w 0x30862218435159e 0x12f43188c17104d 0x2fa423d8c211402 0x23ba60bc5ed1a92) (w 0x30a61ee83eb1892 0x21e407b88270979 0x19840ee815708be 0x16640ea8a6106f6)) (q (w 0x30fc42b8661809a 0x120c6278b3f11de 0x23b447b8c2f0cce 0x20d460b87010dfe) (w 0x17642eb84c109aa 0x23e400c88f315ca 0x2b964838901003e 0x313c1d1858b10ad))) (q (q (w 0x241c57288ba982f 0x11ec6964ae5920a 0x1c6469880650842 0x301c37847198bda) (w 0x1bc2603c6c51576 0x197c03285870852 0x15840e884bc8853 0x10a42c384330982)) (q (w 0x22640f48a2300ca 0x23b41ed83e711de 0x1b1460388f70e1a 0x2f42214c01911e6) (w 0x23ac44c811903d2 0xf6c1f183e711de 0x12ea5e8c70d11da 0x215c2708661144a))))) (q (q (q (q (w 0x1eac5f18c4f106a 0x2f4447b8ca10906 0x2a3c56b842911ea 0x1f843ea87db0e8a) (w 0x286a214c01911e6 0x3282330c6f516fe 0x313c42b86610b32 0x10a636284290bb2)) (q (w 0x15f4330c1d1144d 0x15f621f8c311786 0x13842c58c8f0841 0x305c41a885709b6) (w 0x21da50dcbe3189e 0x286c2be8a258a36 0x15f63f0874511f2 0x15f42f78a250d61))) (q (q (w 0x23fc362801911e6 0x7c4828ae50852 0xabc063457d91f2 0x11ac28f8725104e) (w 0x2d8c358864b198a 0x17bc37a86f116fe 0x215c60b88350b16 0x75462784c109aa)) (q (w 0x23cc2be85d90bae 0x10a436289010032 0x23e400f890515ca 0x192e250842e8afb) (w 0x4642a88be11951 0xf8c1f388eb1132 0x1c2438588f711da 0x1f843a2842911fe)))) (q (q (q (w 0x23b250dc7d5151e 0xfba512c70b0f72 0x2b2e0db81dd1596 0x23d450d8a250bb1) (w 0x2b9421488ff0afa 0x10a600f88f9120a 0x23cc59a8485171d 0x13042eb457d8032)) (q (w 0x120c6a449ff93fe 0x23cc5f588f71176 0x286e00f89070032 0x22ec572c51b1441) (w 0x6447986ff11ee 0x106259ac01f120e 0x130426884b90846 0x283c38986c11866))) (q (q (w 0x1f543ec8a8f13ee 0x106647b84830c3a 0x20d4389c521104d 0x130426a85bb0976) (w 0x23b420c85d7185e 0x6447984830e02 0x23dc47e89010d3a 0x2cd447a86ff1176)) (q (w 0x7c47c89071436 0x11a402144198852 0x2804402851f08ca 0x10e21f85ed1ac6) (w 0x23b41ed8afd1795 0x1f643c489f70e16 0x176250dc8eb0fc2 0x4142be8a1b13fe)))))) (q (q (q (q (q (w 0x1c2447b851b1786 0x23e421f804311fe 0x23cc00f84290dbe 0x2a3c5e849ff8032) (w 0x2f2e3f087d50e8a 0x11ec32a4beb91ea 0x237421a8c2100ca 0x17642eb84c117d2)) (q (w 0x6447985ed17d6 0x119425c48dd94da 0x2f1c3e084351402 0x1dda5f5c5ed0906) (w 0x286a603c1590306 0xc2405388eb186a 0x286e00c88f3147e 0xf8c35c8afd0dc9))) (q (q (w 0x27dc50d8c178d6a 0x1c2c47683db0fb2 0x185c30d8b14985b 0x209c017883513ae) (w 0x12146168521159e 0x1f843a28779097a 0x199c3ed8ad7151e 0x1c2c47683db11de)) (q (w 0x23cc5f588ff0faa 0x328c37347798032 0xc244758afd1482 0x16da58ac8ef05ea) (w 0x23bc33384bf180e 0x275c57e83fe980f 0x2b3c5cb84e104ba 0x301c24e84850842)))) (q (q (q (w 0x2c5460b85210a2a 0x1e243a2879b0ef2 0x199c3ec89f70fc2 0x1c2c47683db11de) (w 0x644798beb11fe 0x2b0c64685b4980f 0x108c221854f09fe 0x2a3c38588ed180e)) (q (w 0x23cc5f588ff0faa 0x319c43c4c078032 0x274290889903ba 0x3b42da4c17904e) (w 0x1b2c28a86b5185b 0x121423c8421159e 0x12f425d8443086a 0x130426a8835182e))) (q (q (w 0x23dc60385d90bae 0x23cc4ff88f511ba 0x10a448088f90032 0x329a46ec01f0832) (w 0x1b9c4ffc8ed07b6 0x301e3ec89f70e1a 0x17645f2c7b917c9 0x23f430e8c07185f)) (q (w 0x309414e4c079202 0x1f7432284830846 0x1ae435885e90bde 0x1f644f089f7141e) (w 0x1a7445c88fb0faa 0x280a3eec8fd1202 0x305c25d8cd708f2 0x130426a8857106a))))) (q (q (q (q (w 0x1f742ec85d7189e 0x23dc28d87111202 0x301e00c88f3180e 0x301c47a8bcb185d) (w 0x1cd419c87729797 0x191c33182690c06 0x23ec14e86850d16 0x20d2134c61d1172)) (q (w 0x130426a84bd104e 0xc7c211842b04d2 0x283c37385510a9e 0x2b5c4fb84ff0a42) (w 0x1f643ee8a8f13c2 0x6447987d50fb6 0x240447e861d0d3a 0xa7638588fe84d3))) (q (q (w 0x1ee425d88ed0906 0x130426a8835182e 0x23cc13485d90bae 0x23d438889010032) (w 0x23745e588f7180e 0x7c47c84290832 0x70c27f8b6684d3 0x4645f086670b76)) (q (w 0xf6c475889911de 0x120c47a83e307ce 0x23fc47688f715ca 0x2a3c37e87010dfe) (w 0x23cc3f087d50e8a 0x23e400f89070032 0xce624384ba863f 0x20d420cc827159e)))) (q (q (q (w 0x10a626084d50fae 0x1572215c6c70d61 0x10dc20c464795da 0x198e41384e1097a) (w 0x1f02333c11d029d 0x209c33184bb09b6 0x60c2dd47738906 0x2f8c2ed47db8a42)) (q (w 0x1f6c3b9883509aa 0x1bfc47688f70906 0x241c18f89010e02 0x6447988f9003e) (w 0x327218fc9071176 0x288c338864d0ff6 0x120c47b870d11da 0x2d8c22f84650972))) (q (q (w 0x2dfc00c88f3195a 0x7c18f86c50de2 0x1f7648282690aca 0x1c2c47682890e4d) (w 0x9a42b28b7f0dea 0x241400f831f0d8a 0x29b218fc7dd11fe 0x10fc4e888f70086)) (q (w 0x23cc2b286df15b6 0x11ec4f747dd8032 0x1fee33188270842 0x20d44ef81fb1979) (w 0x23b41ed88ef0ff6 0x147c47b84290e1a 0x23cc32385110a36 0x8c21644298032)))))))) (q (q (q (q (q (q (q (w 0x335c43b442d8c06 0x23f4214860391fe 0xc7c36f8adb0fba 0x23e448082690aca) (w 0x127c3494269803e 0xc7e26c862b14ea 0x11ec03085570971 0x140c2c384d91176)) (q (w 0x182214c01911e6 0x10d421087dd8a76 0x1fee2f68a01007a 0x23cc31586fd11fe) (w 0x241c134801f0032 0x237623d84b890ef 0x196c4efc4d915fd 0x23fc47b84830e3e))) (q (q (w 0x10a443b86fd0dfe 0x644798269003e 0x1f5c4124429920e 0x194210865909b2) (w 0x2096323851f0a22 0x22ec4838bc90c8d 0x241c00c88f3003e 0x18ac1a448778852)) (q (w 0x27be20d8c568693 0x1bc437c86c90cc9 0x1f063e08c188ccb 0xd244f786650c6e) (w 0x136426f87c08693 0x22ec00c88f30692 0x9a400f842910ee 0x121c4124349920e)))) (q (q (q (w 0x1f5c3328acf0c6e 0x14444ef86470a3e 0xd2448244298c8e 0x100c55088ee8693) (w 0x1a6439282c70752 0x215c26c8675189e 0x100e2b2858b0a06 0x19a43c18b6f0841)) (q (w 0x21de4f987e08ccb 0x101c62789fb11de 0x1bcc163885706aa 0x27be31b8ad50b32) (w 0x18ac37982770d35 0x19dc19285ef193a 0x2dbc39386b50d62 0x340433284210a76))) (q (q (w 0x100468649f38d8a 0xea43cd86f306aa 0x1c9c3f08be30d1a 0x139c2eb88351446) (w 0x23d44f789f30982 0x23cc36285650806 0x10a430144018032 0x1ac2201c01911e6)) (q (w 0x2c5c2f7848f0c3e 0x1b146808c3f089a 0x1b146008a228853 0x2c42018428889b) (w 0x113436286f10c6e 0xd2400c88f30802 0x9a400f88f9120a 0x2b3c01786188693))))) (q (q (q (q (w 0x29d464284bc8803 0x14440304403887e 0x107c2cd44298842 0x4644f5444d8836) (w 0x1ccc1328c388c07 0x15c08d8a4107fe 0xf8c51f88eb15fa 0x23bc17a88b911e2)) (q (w 0x23cc2d18c8880af 0x1ddc671411b8032 0x2b0c2da815901da 0x1ad46b0811b11ee) (w 0x23cc2a0853b0d62 0x166a08dc6df0032 0x9a400f811b1466 0x1b7c59a844d11ea))) (q (q (w 0x2a3c3f087450692 0x159447c85d90faa 0x6461e88f28237 0x46c32d88bb120e) (w 0x2cd4483801911e6 0x14ec234859a8237 0x209a30fcd610ff6 0x182425e8c87185a)) (q (w 0x150429d86b50d62 0x196c4e9859a8cb7 0x187c33e8be3106a 0x166a226c44d11f2) (w 0x34a45f9461f8fba 0x11a425e862911de 0x14ec419465b88ba 0x196c2cd861f0a82)))) (q (q (q (w 0x64479811b089a 0x1b7c134801f11f2 0x2c5208dcb350692 0x187c45d444d87b6) (w 0x7c59a811b09be 0x1b7c00c88f304d2 0x277a08dc9070692 0xe8e61883a30a22)) (q (w 0x187e20d8433190d 0x196e412847b0851 0x1f5c25e8ccd0971 0x147c32d84df0866) (w 0x6447988bb0c8e 0x100425e465b920e 0x2fa42108c210a32 0x190403085ed007a))) (q (q (w 0x1f02399c0650803 0x64479873309b2 0xc9418747338dbe 0x241c39988ba8f83) (w 0x56465488f68e67 0x2fc447686030aa2 0x23ac1ed8a611056 0x2cbc35a47dd87ba)) (q (w 0x11361f1844d15fa 0x2a923fdc6b90d69 0x23bc44c8c0507d6 0x20ac51881c2904b) (w 0x5b423a482b94c2 0x120c0e081c311ee 0x11d625e84b90106 0xb1c4758c0307f9)))))) (q (q (q (q (q (w 0x10dc2a98a490232 0x64479842308be 0x11d445d4833883a 0x20ac47788251066) (w 0x23cc26f89071466 0x1f843a2879b0032 0x1b7c2ec87d5151e 0x1ccc36f8adb11ea)) (q (w 0x30f425c465b8cb6 0x226407c8666904b 0x19b431182eb193a 0x209422f8d251492) (w 0x137c20e86630012 0x215c026862703aa 0x3e65f18835189e 0x31b425e8713190d))) (q (q (w 0x3e433e85ef08be 0x20d442b804d0c4e 0x106c4838be3189e 0x1ccc32d84df083a) (w 0x9a400f88f90236 0xd2436f801911e6 0x1ddc33a881681f3 0x147c21088f70142)) (q (w 0x7442b185110a36 0x842ec87e10e8a 0x23cc25e84b900da 0x34c4210411b8032) (w 0x190403286750bde 0x64479811b087e 0x1f4442b411b8dbe 0x2f0c5018105069e)))) (q (q (q (w 0x1ad42f782f51862 0x1b2c2888d310f12 0x176c21084290fc2 0x23cc08d84c109b2) (w 0x19a4200411b8032 0x19d45d38d008803 0x1dda214c6df15b6 0x16d435a815901da)) (q (w 0x1b2c25e8c870a2a 0x2c441fe46238842 0x17bc304869b058e 0x108c2a784ff0d62) (w 0x10a421086cb0c46 0x23cc41588ef0802 0x1d143cd88f50032 0x27dc3ea8a8f0fc2))) (q (q (w 0x46c56d85d90fb2 0x113463b44298dbe 0x14545e888f6889b 0x1d1447a87dd089a) (w 0x1f5454787e10f12 0x2b6c2ec87d913ee 0x2c5c47f86df0236 0x10a426c84210d96)) (q (w 0x28e2226c01911e6 0x1ac439383930a2a 0x23fc36585ef188e 0x1ad402b8c768c47) (w 0x153c2a984ff01ae 0x1f7422684230886 0x2c5c47f86230bfa 0x10a426c84210d96))))) (q (q (q (q (w 0x1e6c3a28789151e 0x2b6c2ec87e10faa 0x23cc36f811b11ea 0x100414e40578032) (w 0x2f8c476883509ce 0x23cc36f80570f72 0x146c64340578032 0x7442b08b4b0cca)) (q (w 0x842ec87e10e8a 0x10cc25e84b900da 0x23cc02b84df0836 0x11d460440218032) (w 0x23bc00c88f3021a 0x1b3418386b481af 0x2b440178c9d159e 0x18b434986170cee))) (q (q (w 0x1adc50d8c76821b 0x12e4036810d0bde 0x6447984df097a 0xf8c63b411b91fe) (w 0x226408c88eb03a3 0x13fc29085510142 0x35c47f8c870236 0x2a3c415841b097a)) (q (w 0x17643f087450faa 0x1b7c56d805709be 0x64479802111ea 0xffc0e88afc81af) (w 0x294452488ff058e 0x35c21a845f086e 0x1d14547882b11de 0x17643f087d50f36)))) (q (q (q (w 0x1b7c01088f515b6 0x23cc02b84df083a 0x19a469340218032 0x23bc64382ed01af) (w 0x106c25e8629182e 0x289447f411b89be 0x20d408d845f14a2 0x15c26f802117c6)) (q (w 0x23cc134834901f2 0x7e00f88f90032 0x861d483c3027d 0x177202bc7a5101d) (w 0x2bba07cc68516e6 0x154c2ee80830846 0x1d145478a670386 0x46e40f8815103a))) (q (q (w 0x1eaa09fc443097d 0x1f843ea8745151e 0x153426088f90bba 0x2eda134c01911e6) (w 0x148463342ed95de 0x18b431086168693 0x2b3c210844309be 0x16d424284790a2a)) (q (w 0x5ec60a44018b6e 0x113624188ba8853 0x6447989070b6e 0x173447b88790852) (w 0x7c47c89070b82 0x15840758c308853 0x15046184475887e 0x39c5e146218a7a))))))) (q (q (q (q (q (q (w 0x209c1c2462381de 0x121c14943858832 0x2f1468286550cae 0x15dc6ab44198cd2) (w 0x11a440245d38ba6 0x1fdc2ee46278c22 0x198e20f8bba8cb7 0x18cc333c37d0df1)) (q (w 0x1f5450a869e8cfb 0x21c567875d005a 0x14742db84bf00d2 0x153451084830982) (w 0x64479843f11f2 0x564098825e810f 0x4c62da8bc3168e 0x11e453c8a47097d))) (q (q (w 0x4c4287851d0842 0x1a425f4131887e 0xcc23c8a79159e 0x336423a85610842) (w 0x1d743ea85dd0aca 0x9d426084650262 0x17cc3248619025a 0x31d447c843f010e)) (q (w 0x2b6a043c01911e6 0x9a4094856519ce 0x6447988f90906 0x21c47a842918ea) (w 0x4b621a8bc0810f 0x21e481808719a1 0x1ddc0e0817d1131 0x142a098c08302b2)))) (q (q (q (w 0x31d400c88f30906 0x21e04385f10852 0x334223ac4a10841 0x10a043c903010e) (w 0x4645c340438e32 0xf8c1f388eb1132 0x16942d5870d11da 0x288c09680648a17)) (q (w 0x142c47a412d8bda 0x23cc2f684190086 0x23e447b801f0032 0x2d2a389c429010e) (w 0x191c20e84330cc2 0x1aa458b464780c2 0x20d426a89010832 0x1304323851f070a))) (q (q (w 0x191e07281ac870b 0x307440f87450709 0x19a44828901141e 0x341435c86c50cbe) (w 0x142c47688f51702 0x23e400c88f30e1a 0x23f42148087003e 0x18ec26f8a50870b)) (q (w 0x1ca43548a4500c2 0x21e420c8669162e 0x1c4c1c240618b86 0x288c320438591ee) (w 0x34c430f84210cea 0xe1453644198bde 0x10c56d438591ee 0x21c1c28a6d025a))))) (q (q (q (q (w 0x6447988f90852 0x2dfc56f404391ee 0xe8c021412d8d8a 0x23dc2b2812d15b6) (w 0xe1400f8429010e 0x10e00c88f311f2 0x20044f0842d0c01 0x15dc2b685d30486)) (q (w 0x6448087090c3a 0x10a4043869d0e22 0x233c3b7876d11fa 0x16f447d88f10aee) (w 0xe8e00f88f90b7e 0xe8c03089df0831 0x15e402188570f6a 0x23cc096890515b6))) (q (q (w 0x21e404384290032 0x23e400f88f70b86 0x226200fc3850aca 0x2b3c097802d05da) (w 0x10fc5e18623020a 0x281457b404382b2 0x15f444c88eb037e 0x2b3c2b1812f020a)) (q (w 0x168435c80ed0866 0x17bc69886b10d6e 0x56450188570086 0x16d4510890508f2) (w 0x159455d85b31586 0x21c47c8cd70a36 0x64479801f0852 0x29e43258d068087)))) (q (q (q (w 0x18639382ad0cf6 0x4b65f586c51446 0x1865f580610e45 0x11e453c842f0b65) (w 0x16d40c18c7685db 0x2dc441a88270a42 0x108421a84bd0ef2 0x10c47a88f905da)) (q (w 0x21c2148beb11fe 0xe1600c88f3003e 0x27dc38589ff0dc9 0xe1426085dd0fb2) (w 0x241403086b90d96 0x23fc47c8901025a 0x7c043842917d6 0x2ad2030c01911e6))) (q (q (w 0xc3c64e844304ba 0xe5c0768325159e 0xe1656185b50d6a 0x108420084df085d) (w 0x19d41c285150a42 0xe1639187270cee 0x184424286a90219 0x10d431684b9097a)) (q (w 0x277c36582ed0842 0x10a403083850d96 0x21c00c88f3003e 0x1b14058812c80c3) (w 0x23cc030856515b6 0x21c21488f90032 0x31da030c043003e 0x1c9c47f86b30726)))))) (q (q (q (q (q (w 0x10a404382690bde 0x18400f804311ea 0x43608c811a80c3 0x23d413481d111fd) (w 0x1b9208dc01f0086 0xf9c57e8899021a 0x23ac38588ed07b6 0x6447988f90236)) (q (w 0x10c47a826911fe 0x1b1448286b9003e 0x7e214808700c2 0x12f2030cb730d15) (w 0xab41eb410d886e 0x29141ba837b0512 0x2dfc37a88570e4e 0x2b6c2b786c51446))) (q (q (w 0x10c00f88f50aca 0x7e47c8429010e 0x1a2a021c5070aa1 0x2f9400f40878c3a) (w 0x334208dc8f711f2 0x46c00c88f30a9a 0x2cac157867a825b 0xf446888acb036a)) (q (w 0x3f461481d514c2 0x74662788570842 0x16dc08e8485159d 0x7a40b881d31ada) (w 0x13840e888ef07de 0x30a40ea812d09b6 0x23cc62788570f72 0x7c214811b0032)))) (q (q (q (w 0x3dc5ca411d91f2 0x18a441388ef02ea 0x215c21481d5023a 0x23e408d801f189e) (w 0xa7208ec01911e6 0x240c47683490ee6 0x64479811d0f72 0x7c08d8bf910f2)) (q (w 0x153414e411d91f2 0x4743dc84e711da 0x7c08d801911e6 0x7c47c8bf311f2) (w 0x46e35d8a7e803f 0x62c22e844d0971 0x241c00c88f30396 0x7c677890305de))) (q (q (w 0x2a242aa411d9836 0x2b042dd876109fe 0x22645a288f50232 0x2b3c21184330106) (w 0x12e425d88eb0142 0x120c1f187db184e 0x1bf438088ff11da 0x306c08e85e703aa)) (q (w 0x6447981cb0316 0x33bc48182ef120e 0x1e0c64340a1803e 0x241208ec41b08ba) (w 0x165442b85930fda 0x16b467f412d85de 0xf8c475810f0aa2 0x1d14547870d11da))))) (q (q (q (q (w 0x4b4373881f102a 0x20c50088fd0c3a 0x72c0c584bd190e 0x106c47b801911e6) (w 0x117423485651202 0x164c2c088f5120a 0x31d4177859510ae 0x72c0c585df003e)) (q (w 0x4b600f801911e6 0xbbc096811d0bbd 0x23cc0e5818b18ea 0x4b600f80a10032) (w 0x62c096854d140d 0x64479801f0396 0x1b940108b1e83a3 0x1d843ae89f70f22))) (q (q (w 0x16d441088988043 0x43c01081310386 0x15941f188eb0ece 0x23d448285e503aa) (w 0x165442b85930b02 0xbbc22e84bd0106 0x28409685df03a2 0x23cc00f81cb0316)) (q (w 0x153447f8c770032 0x7c0e5818b025a 0x1bd200cc01911e6 0x19d444b401f8da6) (w 0x18e450987290e4e 0x1bac39140218c6e 0x4b60848b9e8143 0x1c92098c6cd0e4d)))) (q (q (q (w 0x28434941d18d9a 0x2b645b840a18cea 0x17b435941d389aa 0x4042c4852484d3) (w 0x17b440242898842 0xcc075822a853b 0xe16384891a85db 0x19721cbc3651241)) (q (w 0x1c0448443a38bda 0x15e41b28d5e8803 0x5940b4873a8833 0x10b623d89f08853) (w 0x2c008800f117d 0x150429d86b0885f 0x136e1f688ea889b 0x12fa26fc5ed0899))) (q (q (w 0x14ec29144e18146 0x142e25086588a0f 0x28322a6c2b30d31 0x136c44d457d953a) (w 0x16ee34e8b928b13 0x174e2db80ef0b65 0x226a30fc3d30e4d 0x2af2311c90b07c2)) (q (w 0x94c30946298216 0x198624e848e8c97 0x34ba389caab095d 0x13942f2405780ae) (w 0x6c407081b48e33 0xa9c15487288e67 0x1db613a82608ecf 0x33023b9c9f7141d))))))))) (q (q (q (q (q (q (q (q (w 0x10823bbcd2d0bda 0x137c5ff877988d2 0x1b2435947ab8bda 0xa9c34c47b9860a) (w 0x6bc155807e8fa3 0x1c041cc42ab835a 0xc6c3bf880f0602 0x110404d84bc8eff)) (q (w 0x1f6e2508be88883 0x1582189c3290625 0x13e23eec55d05da 0x3a411747ed893a) (w 0x203e194830e8fef 0x12f240bc6b70d62 0x294c25e46618cc2 0x112e22e844a9043))) (q (q (w 0x1ada412cb4d0ac5 0xca435b482b8a36 0x1ada419c51b0d62 0x20ce28d8833061e) (w 0x184430c827504bd 0xebc0f783fc84bf 0x19743e38654906b 0x21e623486168f8f)) (q (w 0x108244bc43f0c31 0xbf419d48b98872 0x2d0c4108bc29177 0x155c5134821887e) (w 0x10fc30b48ed8a76 0x157c018844a91e7 0xc430c444b8ac6 0x5c42db48f7805e)))) (q (q (q (w 0x23ee260868891f3 0x184a47ecb790841 0x19c447348ff8c56 0x2934191839f0cae) (w 0x1c9a480c6f516fe 0x241636286b30726 0x1de652687790de5 0x1ac40788901120a)) (q (w 0x1c8a480c6c50d66 0xf1c39249058cde 0x293419188e70ce2 0x2402191c6f516fe) (w 0x3c44828323089a 0xc8e36286b30d62 0x8f413b869b0cfd 0x276c23486f306fe))) (q (q (w 0x195c32e8c0b0842 0x1de41cf87b907b6 0x1acc35880f10646 0x127c32e4779889a) (w 0x1c044e447b98cae 0x1b6c45b4901926e 0x1b6e26782d11566 0x20c44208cb31059)) (q (w 0x1c044bd49078db6 0x2aca483c90713a7 0x20e444e89ef899e 0x1c044aa49f39252) (w 0x24044f9890713f7 0x3242f2815903aa 0x208c02a859d0b6e 0xfb430c8423088a))))) (q (q (q (q (w 0xa4c61388f704b6 0x8fc2b284ff045a 0x3c41cf830f0482 0x97c2ab844880ab) (w 0x241e003828f17d2 0x1b6c4ffc70110a1 0x24044f989fb13a6 0x293402a814d03aa)) (q (w 0x309c01a8423064e 0x23dc159802b0192 0x186441185b702b2 0xa4c1f6822d04b6) (w 0x3c41cf830f0482 0x18fc483829307be 0x128424f84a50cd6 0xc3c120823f0836))) (q (q (w 0x186c07887b9073e 0x1a6430c863e80ab 0xa4c2ab82b3057a 0x11f4240849d0302) (w 0x90437980550caa 0xe7c1878a4d047e 0xc8c3bc841b0f72 0x113435986b101e2)) (q (w 0x1b6e267868a80ab 0x177207cc4cb01f1 0x1542389c4cb0e26 0x79c41d47798232) (w 0x1762483c947113e 0x19b432b45cd8b9a 0x281e1f28018940b 0x1acc35880f1149a)))) (q (q (q (w 0x12ba02ac0550dea 0x107c0c04a138996 0x1bc32a85b70cfe 0x2c3d84a1580e6) (w 0x2c4614a1b801e 0x1ea2512c011001e 0x28c6008800b001e 0x2c0078011118d)) (q (w 0x27564ea86e49467 0x1862522cccf0891 0x109c4a14a478bda 0x17b43094a499296) (w 0xa1c338865694a7 0x1b5e39486d694db 0x2a7626684d512e9 0x2a864cd857910c9))) (q (q (w 0x1a52552cb690d35 0x128c0da4ab38cd2 0x147c4124ab58bca 0x2af63628724904b) (w 0x532565c427121d 0x48402281550a86 0x15e40fb81d28a87 0x13ac278842083a7)) (q (w 0x119434684f689d7 0xa945184acf8942 0xb6c16b8a3095a3 0x2b6e1438a0495b3) (w 0x2b7e04a809b0f51 0x177a572c4cb0bb5 0x18743434aed889a 0xb941758a308d0f)))))) (q (q (q (q (q (w 0x153c54b84aa95df 0x188631089de95fb 0xc1457fcc470841 0x22cc44e88a71a9a) (w 0x1bec38086ff115e 0x33e458b4b118dfa 0x1b341e24b158cd2 0x1c0c38588b3113a)) (q (w 0x2c4445b8b15115e 0x349c16b8898878b 0x18ac34a4b118cee 0x1f4633b87d0965f) (w 0x1b2c59ac7071165 0xf1c44e8b690e46 0x22ba5a6c6770e52 0x2d343f68ae10e16))) (q (q (w 0x2c4439483c7113a 0x15b432d4b4d8cee 0x2b4c35c8621114a 0x13045718723116a) (w 0x186c27188a909b2 0x1c3445346218d2a 0x7bc3108b4c96cf 0x21d4153823d1062)) (q (w 0x1ca41e7889f07aa 0x61a310c6771622 0x2d362d985b500e2 0x229442a8b738a26) (w 0x186c32d856d0af2 0x14f435c88b50d2a 0x1c344538ae30e46 0x13b4454842103e6)))) (q (q (q (w 0x21d444f862109ea 0xf5415383cf113a 0x13045888729078e 0x1c2445746218cee) (w 0x2da42ef4b11914e 0x2e4e33487249703 0x10825cacad91131 0x5ec2da4b9f89e6)) (q (w 0x1bd42818506974f 0x15435980f10686 0x1525ddc64d093e 0x190a5e0c5ed18a2) (w 0x1bbe377827d08d2 0x2f0e234845d1401 0x94c187800d0f8d 0x303c5188bc584aa))) (q (q (w 0x17b435886b70d92 0x1ab450a87a89793 0x94c44c4a1581e2 0x1acc3648bcb9462) (w 0x17b43dc8bc9142a 0x11ec696866f0ce6 0x1aca5e8c4df0842 0x184a50ac6b1142a)) (q (w 0x19bc50a86eb17a2 0x108401e847b1a5a 0x110c21f85ed09be 0x2fec5184a15886a) (w 0x2f862f686c917a3 0x121c69685ed0fb5 0xc0c6298a308fb7 0x121c3ed87770646))))) (q (q (q (q (w 0x1acc05880f10f52 0x110c2f68a1517c2 0x1ea423d8bf48fb7 0x1f6c152828b1a5a) (w 0x1ea23edc4350886 0x1ee424384210a32 0x110c2f687db0cba 0x18cc30947db886a)) (q (w 0x19cc5e48a31142b 0x10843dc847b1a5a 0x1f6c35886c70d92 0x1f6e21a84430bda) (w 0x14845f0c6ff114d 0x2f8c5f487a897c7 0x128433788b718da 0x17b420f847b1a5a))) (q (q (w 0x2f96147889897c7 0x1ea42438be98cba 0x184a5f5c5ed0a32 0x303c518862f178a) (w 0x34b432e8777054a 0x1bfc45b4bc58bda 0xa1c32188c897e7 0x2fcc4534bf5847a)) (q (w 0x1ac451086cb17f3 0x1f6c5f1842117d6 0x1f6e2f68443086a 0x227438685b5114d) (w 0x28c25f1c0f101da 0x18bc3948699054e 0x8f41f4829297d7 0xc3c5f5864317ff)))) (q (q (q (w 0x208c63681810d9a 0x1944245841f093a 0x1ea421e844518b6 0x17b43ed807317c6) (w 0x28c414388989047 0x1b3c1878bff17d7 0x11f421085150d62 0x2f8c3d4843d1046)) (q (w 0x208e1cf80730bda 0x2f8e22480090a45 0x2ffe222851f0f51 0x3006210847d17c5) (w 0x10f43e285210f51 0x311c5ff8c010836 0x194403988230d6e 0x1ea2411c7db0bda))) (q (q (w 0x1fac601c5210912 0xca43388bca8fd7 0x1fac35886b718da 0x107421c843d199e) (w 0x208c3dc86570fb6 0x28143214bcb8bda 0x11145c18c5b047a 0x1b3c3658c2d0f52)) (q (w 0x1f6c24485150d62 0x2f2c2108c470cae 0x30162f688230f72 0x1c2248d3117e5) (w 0x108460288a70916 0x17b441187b91796 0x1b3c5e248238fb6 0x311c2888d310d62))))))) (q (q (q (q (q (q (w 0x2fa25e2c5ed083e 0x31b25e5c5ed1046 0x11145ff8bc518be 0x2f164118d2d0bda) (w 0x10845f1866f18d9 0x1c0444e4be98bda 0x22dc5c1830517e7 0x107c32e8d2d054a)) (q (w 0x15a602c5ed188e 0x205434284c9098a 0x153c3e48a8f15ae 0x14fc0a988550ae6) (w 0x190c358827d09fe 0x1c4433486cb1162 0x2fa429484df180a 0x112430d802b006a))) (q (q (w 0x2f2c5e288a518b6 0x17b434e88ab1142 0x22d43ed88a30846 0x13164118d2d0cbe) (w 0x1ac436786cb1705 0x1e82264c41f0a2a 0x153c3d785690ae2 0x20045548a8f1aaa)) (q (w 0x32441884cf0d0a 0x190c636827b09fe 0x1294250866f1162 0x132421084911a9a) (w 0x112430d88f70056 0x22ac45088a518b6 0x1f6c45184230c8a 0x34b4152865f116a)))) (q (q (q (w 0x168c2f688230cba 0x1bc5e244c9898a 0x197426284c9167e 0x16e2262c5ed1046) (w 0x132629086b701da 0x21542b4c5731421 0x13fc17680e502a6 0x226c3e3830d0d6e)) (q (w 0x28c4138825504a6 0x197469682a50d9a 0x1f1a2b8c6b90bda 0x284444d825907c6) (w 0x3940a988550ae6 0x31b452184ff05da 0x13240c086b90ae2 0x333c4528bcb0f52))) (q (q (w 0x117421c843d08c2 0x22d441184c5083a 0xa945e844618bda 0x10f43f58d2d0cba) (w 0x1f6c2f6841b08ba 0x131623086c90d8e 0x1ee4696863315a1 0x13142108c0118b6)) (q (w 0x1b1c3ed85ed17fe 0x2f22262c4610d92 0x28c43198613006e 0x11842f68d2d054a) (w 0x132423e8be08993 0x1b2436384210f72 0x2fca264c5ed08c2 0x1adc264843d147e))))) (q (q (q (q (w 0x131645b85ed098a 0x1326359830300a9 0x137c60045718bda 0xd0c1f486f50f8e) (w 0x1ac435980f1061e 0xc2402a43438bda 0x1ea421e85710686 0x1ac43598bff01e2)) (q (w 0x11843ed85ed098a 0x19c45278aa68613 0x1acc1818c531462 0xd0e2f686c50646) (w 0x19742448bbb0d61 0xd0c184828b0cae 0x2262262c5ed08c2 0x1b1c2108ccf04b2))) (q (q (w 0x28c414587b9098a 0xd0c184830318a6 0x31f2262c5ed08c2 0x108422e863107ca) (w 0x1b241878c0f0f72 0x3400385ed0d8e 0x131423083430612 0x11842f684c500aa)) (q (w 0x108421c87ea898b 0x1c3ed865d0f72 0x1adc23083430612 0x2f942f684c5188e) (w 0xc2623083430612 0xd0e335862d0841 0xd0c321841b0eed 0x1acc62386c90d9a)))) (q (q (q (w 0x34b412f8a310606 0x1c039828f0516 0x28042f6861904ea 0x96c149428b8612) (w 0x1acc07883050f52 0x1c0414643038d62 0x90418186cd116e 0xa2c18485ed0c32)) (q (w 0xa3631086988517 0x186413a828b17d5 0xa2e1848a010bda 0x226412d8c0316cd) (w 0x1ac43598305113a 0x9d43388a310d9a 0x19741848a010c32 0xc0e2f6828b0cae))) (q (q (w 0x90412c83e5061d 0x1b7435982599132 0x186413a8643083a 0x19fc12083091402) (w 0xa2c32b83030f72 0x96462343058bda 0x19fc18286310842 0x195c18486191402)) (q (w 0xc0c2f6828b0f72 0x28141e28a3084b3 0x186413a82590c5a 0x17b414583091402) (w 0x28c41838c4684b3 0x186413a8a050686 0xa2c32b83091402 0xa72181c2590bda)))))) (q (q (q (q (q (w 0x1082182c41d0d8e 0x19c41828c6d0c62 0x3c418386b11462 0xc24500861904ea) (w 0x17b414587b90cae 0x1b7212cc30304b2 0x19fa182ca310ce2 0x18c418282410d9a)) (q (w 0x9643598c470842 0xa2c32b87b90606 0xc24500861904ea 0x120c25d42598bda) (w 0x139404f84ba8517 0x227438088b68607 0x24ec2b9885a860b 0x24842b988588613))) (q (q (w 0x11862328642878b 0x13162b6857310cd 0x1314438856f134d 0x1ab40788314898b) (w 0x107c27d43158652 0x117c61d4571883a 0x15b44a945b98aba 0x1b3e252807e8c43)) (q (w 0x6bc0da872900c6 0x3a41a7880e8f43 0x1134288855f0d62 0x964459434f988e) (w 0x1f6e0eb8cd484b3 0x28f441881fb1151 0x203e33787288fd7 0x208e48e84cb121d)))) (q (q (q (w 0x142a040c0670101 0x2d542f3450b893a 0x284607d81569133 0x23aa51ec6d50c3d) (w 0x12845a94a3f87be 0x290e23187290e4e 0x17aa568c1710361 0xf7451f45eb8552)) (q (w 0x209e04f882696a7 0x2b7a3f5c7eb120d 0x444734907813a 0x1dfe351877e91cf) (w 0x4723dac57f0f69 0x15bc5d5411d88c6 0x150e11f854295bf 0x4e25c1c41b18e5))) (q (q (w 0x150a09bc1370012 0x7e420c41398012 0x81410b81368833 0x26a40ee8892840b) (w 0x311c36e86b28a87 0x2eee0168cfc9757 0x2f160038009030d 0x2f2650085ed18b1)) (q (w 0x1db25e5c4830b6d 0x2142306c0370c1a 0xa5a3b6c97b099a 0x2f463288073054a) (w 0x2f864bd84271375 0x2f963098ccf0c85 0x2fa64dd861d139d 0x195c32a80730525))))) (q (q (q (q (w 0x2fce6ad862497d7 0x19fa5ffc3330de5 0x272a600c6570f72 0x2702601c9b70c3a) (w 0x1f7a4d9c9b30c3a 0x3016005800f0022 0x1cc2522ca450c31 0xa32603c007090e)) (q (w 0x39c09a428d8cee 0x19dc36b808e9813 0x3c00882308daf 0x441154c0f8016) (w 0x21342678976982b 0x1dae3b5878c982f 0x1b8a1e2c3c51221 0x2a409f478d8c3a))) (q (q (w 0x306628d86b0827f 0x1cea60dc51b1845 0x16da60ec15d02b6 0x118c37c4c2182f6) (w 0x9545224c2588ca 0x30b621388a29853 0x30fa617c4271a79 0xbf419e4c338906)) (q (w 0xda41b68c0e986b 0x1bc0398b3e86d3 0x2e6e5cd8726967f 0x44007800b0fc5) (w 0x44005822c8fc7 0x3c00588ca986f 0x1c8434a48cb8022 0x290c34d4c398de6)))) (q (q (q (w 0xba431c8c3d8df2 0x19d633a8728987f 0x861ef80211879 0x1a3e392868f0de5) (w 0x82392c15f110d 0x30fc1ef839d0d1e 0x3272010c02105c6 0xf2c1e7839d87be)) (q (w 0x1b14379468f8042 0x1c960b68724987b 0x1a3c17486391871 0x19dc1ce40218042) (w 0xba6010837906e6 0x841bc83730739 0x1a54376808e873b 0xe741e782e30042))) (q (q (w 0x1c0c49a402185d2 0x42443142e38e0e 0x2c46b42e98232 0x21d21cec00f0022) (w 0x21f20b1c16302da 0x42c495468f82c2 0x2442376c85b113a 0x30e617488590216)) (q (w 0x30fe0ef81e31089 0x286a009c00f0025 0x139c34d4a1b8022 0x312628d85b49883) (w 0x313e22d846313a1 0xfea628c119067d 0x14a629c35b03c2 0x167a029c4670176)))))))) (q (q (q (q (q (q (w 0x109c25840bb8a82 0x31663cd8d1a98af 0x176a62fc3651a35 0x28bc4084c6b9aae) (w 0x1972639c39918df 0x15dc5ef4c758912 0x318612d8c6097bf 0x25ac420809f0515)) (q (w 0x31de26084cb09aa 0xa2c04d80950461 0x132c26a896b1082 0x174c1184c798982) (w 0x32062908b2098fb 0x1fe204dc09b15cd 0x120c2e947f98936 0x32162418c269907))) (q (q (w 0x322604a84850975 0x1bca646c1690e5d 0x165c37a4c8f8c56 0x28561298a14993b) (w 0x13d434c4c9f8bda 0x19ac23d86589943 0x329e63b897c9947 0x32b6335847d0cb1)) (q (w 0x3254658cbb30bc5 0x32f64208885196b 0x25fa660c7011255 0x7a40f281db197a) (w 0x32f60f0886303aa 0x331635b8c470a45 0x2e0a666c2450681 0x107c3cf4cd189ae)))) (q (q (q (w 0xd6c58d8c528f3f 0x2c6e48888631872 0xb12669c1150e5d 0xa0e04182450506) (w 0x33561e983d50ef9 0xb4461e8639130d 0xfec1fe83551532 0x18bc5594cd79286)) (q (w 0x336e33b872899b3 0x15dc24d870d0b9d 0x176c5b886890a62 0x2b5c53384d51316) (w 0x1e5c3cc8987187a 0xff416d827b04ee 0x26044ac83a919aa 0x337e163818f131a))) (q (q (w 0xb6c098c1310ef9 0x2cb43444ce385ae 0x1c9a672c79715ae 0xffc54c8ce78d8a) (w 0x338c4c384d519ca 0x263449582c719be 0x2bd2674c9431982 0x262c54c8af58d72)) (q (w 0x33be51187230d2a 0x19a4678c70b1309 0x31744b54cf98e52 0x185c01a813a99fb) (w 0x260c0aa815701ee 0x1b8c53f861d0aca 0x133c53d897e99ff 0x197c3914a7b89aa))))) (q (q (q (q (w 0x33fc35c8a7b0d12 0x1e543cb89f715ae 0x21044c58a9919ae 0x9bc13c8987187a) (w 0xb6c13d827705b2 0xb1c4a183a919aa 0x3304671898c84f3 0x2b5c53d868899af)) (q (w 0xffc16c87971082 0x197c1548a990efa 0x1c9c39486c50d9a 0x29ee4c38943058e) (w 0x33044c6827919ae 0x1874134898299af 0x26144be8c770d0a 0x1e5c385870d15ae))) (q (q (w 0x250c4c58a9907f6 0x26143378cb084d3 0x17b46674ce38e16 0x1a1267fc98304a6) (w 0x206c56b870d194e 0x108467f861d0dc6 0x206e4bf865f0cde 0x260a653cb1519e1)) (q (w 0x299c5538c7718d6 0x1e644c2897d15ae 0x1c342bb85750f2e 0x29fc1fd82a10e16) (w 0x1c844c58a9907ae 0x256435c86c50d9a 0xebc660898d1302 0x25fc4a1892b110a)))) (q (q (q (w 0x206c338877c9303 0x262c54c870b130a 0x1ae436286cb0d9a 0x2102635c7270e52) (w 0x263466a82d919be 0xe2c4714c7792fe 0x1b144c58af7103e 0x25fc43189110d72)) (q (w 0x1d741c781be91c7 0x1d841c58b6499bf 0xe3467fc1bf16cb 0x25fc67488409a03) (w 0x335e66b820f0416 0x25f2674c64d19e1 0x34160ac816d0b6e 0x69402882710299))) (q (q (w 0x145421082c50342 0x25f4337864f0b6e 0x20c385870d130a 0x34140df81c1020a) (w 0xfec3c8875d19d2 0x1acc3918cd50752 0x17b46784d058d6a 0x18744c182530c26)) (q (w 0x33bc37189870c36 0x262c1fd879513ee 0x341435c86c50e42 0x33541d488a51286) (w 0x302c33785ee9307 0x30f437a8a230c66 0xd5454c86c51546 0x261a4c1ccd51306)))))) (q (q (q (w 0x1df2635cc6b19f2 0x19a40e389871036 0x338a40dc70b130a 0x262c54c881b041e) (w 0x1ae436286cb0d9a 0x335c4c187270e52 0x206e660898d1256 0xcf2098ccd50261)) (q (w 0x33a4391498399be 0x62c2ef4cd58d66 0x1e4466f8b1a99af 0xd6c61c8d0118a6) (w 0x24ac452891110c6 0x1a2240dc9431036 0x2c54290898718f2 0x1c2c386898512fa))) (q (w 0x1e5c35a865f15ae 0xff43668d331646 0x26344bf8c6b07ae 0x22144a183af1982) (w 0xb1b9256 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,14647012050793696149510),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,54408008319304680359378960),(12,174),(15,1139547609419415733),(16,139104932995265),(30,1085496717980852429),(33,12618090910408166268950),(39,954875282531164297),(41,941344690694856838),(42,9187577560622870315190),(43,511805285337479959051515661745160391819330),(48,1589832797848731696),(50,1094505017351143598),(53,936862535503929483),(64,918845935957803149),(67,13577348635934461657136),(71,1139544862318100653),(77,1040445877024596103),(80,9335174030109963845837),(85,851278747542053002),(88,1121530463808970968),(93,9150688561780017922200),(107,1139543212648112304),(111,534854176828936409132123234440),(124,34156139369260888915304480),(134,936862535436583047),(141,309521584070535900715876286496),(142,9335137988668561154249),(148,1089991520709935306),(150,16926990841650492131713038),(152,76473524172110007675101270),(155,963870386419859607),(156,55616823422433217888854151),(159,1040445326933483655),(177,711654509138894875),(192,9003105606939157643476),(196,981886983952629915),(197,123709286916303),(227,139103992914077),(229,15101239470),(232,1139544312226742453),(233,36574175493945280184918033),(258,7896075758342134489233),(259,195614173317910347790000766993),(274,1342130966025822218),(277,91819019944070),(278,94018043199622),(279,98416089710726),(280,124804368777350),(282,14905419600110310195234),(283,92918531571846),(284,95117554827398),(285,99515601338502),(289,194621209395299),(293,9335137998015349522633),(294,1324114368224616454),(300,1058472916629209118),(303,8523413684433464967302),(304,1035927981128999046),(307,7302553858654636807934968194465862),(308,1520418181214452780597677790653565404555406927939594838048),(316,189339275035853908007777931088567459326510371141500960),(321,792729744570638351),(322,2271889873848535090615370251567138),(324,599228571062208005620395843730),(325,1058466322915647630),(326,9335137965575863779358),(329,837765199746654346),(330,1053937981860438154),(331,1053944578930204810),(334,74962367014719950362837190),(341,61661120465599488792330378),(369,15704998003),(372,963853886832238615),(374,116009685147786),(375,133605763907758),(381,16616688732438838669006218255830958086),(384,11289920815357093109778),(385,1013423729169260689),(386,138550948642846),(388,9150422813659485626426),(391,837769598330101906),(392,1089973376620331187),(393,1103514961828012178),(394,134704335896755),(395,1089973376620322962),(399,9187564043225576104141),(401,9335174031210683580598),(412,1058460275534053515),(417,8892398125847945208020),(419,837771247530205330),(420,133605360902291),(422,1090000317138518221),(423,1094498968695120058),(436,1121521114201645228),(449,1116998273120780440),(450,128655075008566),(459,9150404751430072582169),(460,13724936101522781667380),(461,9335137998014275797193),(462,1008905284121591904),(465,1094503917571096746),(466,1121528814205984976),(473,7084252354570109820987),(480,851266649557827642),(482,9150548930945954291766),(505,113643491678315715876069425),(512,102266796220470),(513,70730683825120790760251596),(524,4464548965583463874585),(532,123615100291544634567647238),(533,1121529913046376658),(534,1058459725644292241),(535,819754099772031030),(536,12027736550504451858438),(544,968388282986668167),(549,8486470663288824971407),(550,133605831155925),(560,1117024664621293736),(568,132506252378272),(570,130306356682952),(571,12175328519691929477130),(610,1117015863091470423),(612,9187577560622870315189),(621,12215115830),(622,1085491219147604166),(623,1094503917571219669),(624,932356186829086859),(629,123709286916241),(631,9335169527061300281544),(641,136903762043084),(643,981904030141407378),(644,53199119357155448965939336),(645,129206643695786),(646,12470512453668838203410),(649,118211795427475),(673,9298167905236373741599),(678,1085497266528444587),(692,4464634531228745654297),(696,1080981022584717456),(702,12654903332112488210463),(708,12214255646),(723,29319845686869884500394006),(732,8597218685024632193230),(733,124807925784691),(742,12987070831177165439005),(743,2515266406971510306941989988876316),(745,14698496147),(746,9335174031211086119112),(757,130307833077937),(759,15705358563),(760,16242229475),(761,16242262243),(762,4316799350066922192914),(769,86441553801713007995387935),(774,128106460790951),(778,8560329705973257461929),(783,139104596959389),(784,9150449805020680085568),(785,100059853537310),(786,13282196222757367775272),(787,9150666051479267909830),(788,26599578080260235488075790),(794,454634856505781752285016908601761049657410),(800,9150670557827942711496),(803,7785246661367808811148),(804,1044962122311327951),(805,1044962122311000233),(813,36574286156395326617550880),(816,70730204160228680669446282),(817,1139547061408899277),(818,1139543212648243404),(819,1121523865060974745),(826,139104395829436),(830,1121523315305160857),(835,13577348635934797389872),(839,6862891406993494630427),(847,1040450275608019079),(848,70124486732194071539032209),(850,7626953570371634206016490371997718),(862,13872496542212319518776),(865,66196326350660617758793871),(871,1067447679351627914),(875,76473708765689468830515373),(877,13577312602188029493265),(886,7896044219949998620695),(887,131957033476281),(903,15053101673180065120314),(905,34155733468823776722681870),(908,123708950970513),(911,1058466323519676623),(914,981870484633411611),(919,14351864145614343323654),(920,8486466158039661658246),(921,846764701413171340),(922,14315123789751604543522),(923,2312442300355490579888528234397714),(924,14942159955973048975366),(925,15089733908562725388294),(926,15089887040847405711394),(927,3449143),(928,3023169),(929,3514655),(930,3547423),(931,3350793),(932,851275998628765834),(933,3547409),(935,3318037),(937,3449113),(938,3514649),(939,3547417),(941,3416349),(942,3383583),(946,132506252402848),(947,16979992749),(948,14499591230488700059682),(949,11695686131284848214050),(950,9298086833846011830353),(951,3187015),(952,120406859243667),(953,15532703509397612847192),(955,76171292834334579537576138),(956,12617969311018801094687),(958,963869287847886934),(959,1819518576525467666),(960,3383607),(961,1139543212648243401),(964,3547447),(965,3383611),(966,13872496542763753201720),(967,80273610948675),(973,3547457),(974,3252579),(975,1089991520709894349),(976,76471494841104117466824848),(977,879038377109672928293121785926),(978,14942313105852063088706),(979,15052993570294320398402),(980,711649014735487006),(981,73450914551754191149842636),(982,3187019),(984,1089951383434608754),(986,9335146994218279608473),(988,129207784546474),(989,3514703),(991,3187027),(992,851282596369686674),(994,8707921672962785788108),(995,8670987639222433071242),(997,2515308503280075497729613917339700),(999,3416411),(1000,1139543210836074669),(1001,702641815480746012),(1003,972895730972352647),(1005,10551785325185745502233),(1006,972895730300936330),(1007,1116972981198831736),(1009,1053941280395296874),(1010,1090000867430719627),(1011,134704336044232),(1013,1008911880251637793),(1014,8265082710607321956496),(1015,3481959),(1019,98416425255046),(1020,2515288693821595332952751874785324),(1021,133604757094517),(1022,36574286156377732552261664),(1023,3579064710499651502097),(1026,9150666051479267770566),(1027,139104530301141),(1030,9335137998015416770772),(1031,139103993176252),(1033,3579060201952221806617),(1035,8966135548799832473746),(1036,1544791853705740358),(1037,330790021390722645594427799695350716612640),(1040,1040449725315334286),(1041,8855364996965891448886),(1042,73450730012249808406995078),(1043,113809252556943),(1044,299616552525258930575983132742),(1045,1094498968963571890),(1049,73450582456316567458594962),(1050,11806208973588706598929),(1083,1589806406348177440),(1084,1040450824424702118),(1099,1040455773166624934),(1100,1013428127618662560),(1116,1040449725651321031),(1117,11437499272096421175334),(1119,819735405792378934),(1121,837749804301860922),(1123,864771402066083904),(1124,8560329705972183711912),(1125,927840490828922958),(1127,14315123807345938333762),(1129,981864992377716826),(1131,1008886590141939808),(1134,1058460275534569670),(1137,2821377784713550508709848629366169302653665302),(1139,98968060395688),(1140,1135006073687965820),(1142,977399330801049742),(1145,1044962121573064870),(1147,127008760782983),(1148,120410080534685),(1149,1657439569421631536),(1150,1094495119666118810),(1151,1121528813870399654),(1152,138554572750960),(1154,139104597401805),(1155,932325396946477086),(1216,22381953667099633910444371811258645892706557673504),(1217,1022632166377712273343293677590),(1241,9150639029324163661929),(1256,1094495120471548102),(1257,138552290164795),(1258,36574286124867380446691360),(1259,864786795631353905),(1260,12322934001327489499206),(1261,119311240405195),(1262,113813011112078),(1263,132505379938511),(1264,3383655),(1265,2629919),(1266,1445673074652561430),(1267,9150621011627119288416),(1268,9150593972441799458873),(1269,10551947470165694996502),(1270,6420237140058287759494),(1271,34155069304946488477171729),(1272,932357836364963985),(1273,4178636939804741314811721683304474),(1274,1292568830941724704),(1275,3449209),(1276,3088705),(1277,138551350526011),(1278,3088753),(1279,138548129259536),(1280,1094503917638443206),(1281,119311441690777),(1282,1085496717980573866),(1283,187),(1284,299615645461932312132019552281),(1285,36574286124865180886564896),(1286,12986944725439260139551),(1287,13872496542763753201752),(1288,65288783476248604570755208),(1289,12322934001327489499150),(1290,1121523315976298665),(1291,11807055682205630529568),(1292,1139544861915447469),(1293,1089970077414260850),(1294,8855148803293056737310),(1295,3088695),(1296,129207314825423),(1297,139104933011692),(1298,837768498281513018),(1299,977397681265098894),(1300,3023183),(1301,116562259992721),(1302,9039999100585275711690),(1303,123616834470152191827386402),(1304,810742502202261534),(1305,864790096045736000),(1306,12987016787981636935697),(1307,968386083359498375),(1308,14631256171),(1309,10551947470165694996494),(1310,139102516584605),(1311,12953501750),(1312,11437526296992653131814),(1313,139102785249468),(1314,8523413693231168536710),(1315,1094503917571063974),(1316,8486466149785069477952),(1317,10551974489564368805902),(1318,837771247731761298),(1319,139104596893867),(1320,1139543212648366288),(1321,1094503917638443174),(1322,123709756276890),(1323,1121523864993988761),(1324,1139547611231568050),(1325,1139543212648317130),(1326,19647258394216945615552526),(1327,1121530463808848073),(1328,1581086),(1329,7969714099905478328377),(1330,55314591967526261657600136),(1331,3514721),(1332,2892097),(1333,3481935),(1334,1139539913509036205),(1335,138553096355898),(1336,707150362641645626),(1337,1134987379708313724),(1338,1040449725382910154),(1339,123708950970521),(1340,120410416455834),(1341,23112704507543156852483798800083904464453328617504),(1342,8301989711202151415872),(1343,36574286084320138514333728),(1344,2629943),(1345,86441553801710807428620317),(1346,1292563883072208918),(1347,8302021240798932779168),(1348,3449175),(1349,2810143),(1350,26599578080260235488083990),(1351,3383639),(1352,3088727),(1353,1292563883072307222),(1354,7896026205551691227270),(1355,2810191),(1356,9150548936445525671993),(1357,9150593984536427307062),(1358,1080977166776803345),(1359,1139547611231617208),(1360,9150566928848098377817),(1361,1139547611231699122),(1362,1085495068646342832),(1363,1094504467595583658),(1364,3383631),(1365,2892111),(1366,968388282987126926),(1367,1139547611231748312),(1368,2744607),(1369,1139543212648366256),(1370,8301958174457740894356),(1371,1085494517078286505),(1372,2941271),(1373,9335174031209609765079),(1374,1139547611231781052),(1375,15705260218),(1376,10551929453568162258958),(1377,120410617798795),(1378,1044962120432017583),(1379,1134992872366907451),(1380,8929061886975671803965),(1381,7600878270131204579382),(1382,19647110820264355939139598),(1383,1067481219825541326),(1384,8080520668986331078796),(1385,9150670557827942449320),(1386,132505715417264),(1387,3481969),(1388,8892141388779454971934),(1389,1085496717980590253),(1390,72846304000435343800713352),(1391,3579060207452397232153),(1392,139103993151661),(1393,1139547610761756872),(1394,12987016787981905813536),(1395,1040445877024571527),(1396,1116998273120780461),(1397,65289669010057027776749704),(1398,1094498969366208720),(1399,8892141388778314014750),(1400,2028448957264014187361744988487686),(1401,2028404384168011861222355525255174),(1402,1693488165703065656),(1403,13872496542762679066649),(1404,936862532081139847),(1405,1116976274834137143),(1406,26599578134329822517215302),(1407,1094498967956816050),(1408,129207784136843),(1409,1058466322848465038),(1410,72846488503903778604712080),(1411,129207784038539),(1412,13872496541113814548536),(1413,1139543212648317098),(1414,16979501165),(1415,34156139261156903524630560),(1416,128657491476510),(1417,1121528814004502732),(1418,139104396075189),(1419,139104597450987),(1420,7084261359569871495198),(1421,22199054091738934829211328360090125564505686933536),(1422,19647258430258388293386262),(1423,16980082805),(1424,120410617634963),(1425,16980476085),(1426,133605361361098),(1427,1103514963975757970),(1428,62870599741574576577020040),(1429,1103511116020621519),(1430,16980082797),(1431,1121528814205984944),(1432,132506252411087),(1433,1058466323049865370),(1434,133051510644766),(1435,136905573990505),(1436,2292179711696996176202508521848911),(1437,9150449786876590481433),(1438,12886204480),(1439,1094495120404078731),(1440,3449191),(1441,1040449725315760270),(1442,114363102093451),(1443,118211594215559),(1444,972895731106144403),(1445,118211594494102),(1446,8080619762471717273746),(1447,128108205899977),(1448,8855301946026721869968),(1449,1581110),(1450,123709622509772),(1451,7084401006900703273116),(1452,968389382498336903),(1453,8302007728900538982550),(1454,136904298930380),(1455,7084401006900636123292),(1456,13872496542762007986201),(1457,9187577558973267247304),(1458,10588705850325903794198),(1459,119857371111454),(1460,132506252378321),(1461,136905573728361),(1462,15101141152),(1463,139104060383445),(1464,12987016787981636993041),(1465,542282724829059680311159521433),(1466,1094495120471548054),(1467,129207314784410),(1468,133605361361050),(1469,1058466322915647686),(1470,1121530462063894697),(1471,136905573990569),(1472,132506252411092),(1473,8486488679886492393677),(1474,1080982122229792827),(1475,26599578134303431016529942),(1476,9335174029561348849864),(1477,1292586425544015904),(1478,29319845722898681519357974),(1479,133605361377482),(1480,10551929440923711389721),(1481,1139544862318485692),(1482,1085466478122352670),(1483,127007620407462),(1484,1099011915513651410),(1485,16980541613),(1486,1053962723422486732),(1487,1085484072456257681),(1488,8892389116998885998797),(1489,594279228904270660270693089437),(1490,8855450584058294812829),(1491,120410617634973),(1492,71032730754029767500349595),(1493,9298276039463032750258),(1494,1121528813870252208),(1495,1544788004408262688),(1496,29319698144468883111936022),(1497,123709622419609),(1498,7626978365443625745080110658355225),(1499,29319698112917294823981078),(1500,29319698112917294823981070),(1501,118211594018951),(1502,10551803340134145040406),(1503,76473708761179823231574216),(1504,9187577560622870356153),(1505,1094503917571219657),(1506,837756402579759239),(1507,1139539913509396685),(1508,73450914556265487358607560),(1509,129207314800794),(1510,29319698112943136233275424),(1511,16926990841650492131721238),(1512,130305752514731),(1513,106691061284777037918363670),(1514,1544752266454679566),(1515,36573216146123571549315086),(1516,13577312604388730871887),(1517,26599578080272879938953242),(1518,11806479192865622130720),(1519,12987052816778052313120),(1520,9298194954321929101383),(1521,65894353330339971014918343),(1522,9150666051479267508390),(1523,846849518089030855946956030024),(1524,9298276032309361516649),(1525,8707921672960638042284),(1526,132506990280809),(1527,13208413754460270772294),(1528,10551929453568162258970),(1529,2434149150677748454006948261855266),(1530,5030631863957386563715866889134251),(1531,15101263953),(1532,138553096126494),(1533,1121523315976634537),(1534,123708951240857),(1535,1121523863249158325),(1536,9298240006267967209642),(1537,9150675058121249792105),(1538,1116991675178483832),(1539,8671005660219421343883),(1540,6715326496793754263686),(1541,136903761952921),(1542,3514711),(1543,124806650757288),(1544,1013428677374058641),(1545,100949475365906288218857546),(1546,6641602578041531351174),(1547,8929151952371149840465),(1548,1099011914909573335),(1549,1094495120471548039),(1550,123615100178952994481725446),(1551,86446276168209071780134943),(1552,120410080764061),(1553,118761685926023),(1554,136903225057464),(1555,114363102478471),(1556,69823804974949733793865862),(1557,11437373169657520209951),(1558,7600770183740147687454),(1559,3813882065134531181969828853543102339344777250),(1560,1040450275608510671),(1561,71032878391039350506381512),(1562,11437499272096421175318),(1563,810742502403670154),(1564,963870386016215063),(1565,8486475169637500305608),(1566,1139547611231748280),(1567,1008885483583037465),(1568,1085495067438088337),(1569,1121523865061089449),(1570,129207314825421),(1571,133605831123122),(1572,133605361377434),(1573,62870046267194771252543623),(1574,136904298914000),(1575,1094495120404390089),(1576,11437373169657520111647),(1577,11806208974138932191257),(1578,1121529913046130869),(1579,12322888959833724805134),(1580,15975317252734481530905),(1581,8560329705974331457736),(1582,10551893412126692425745),(1583,11806461196059701379097),(1584,1040455772629491847),(1585,1139539912569716924),(1586,1121529911972389045),(1587,120410617389203),(1588,11806479192865622065184),(1589,42041764546893474052092164380799189051),(1590,9298276039463033012434),(1591,112736502093620529255030818),(1592,11326598117525976858630),(1593,20605407258874308076646580062158987298),(1594,1058470171944239243),(1595,2709845470182914573505112924130889802925432864),(1597,24181431311140196295327758),(1598,1022437525493465222),(1599,23879015370781403396653070),(1600,133605361148051),(1601,129207314800787),(1602,1058466322915647623),(1603,8634058125577939419334),(1604,986402681496150155),(1605,1139544862251368652),(1606,963137300016918435382201303046),(1607,1121530463808970936),(1608,1914091971287842864),(1609,123709018054801),(1610,123708816728209),(1611,1445722007819452472),(1612,596758433233301074223644999712),(1613,1094498968963268755),(1614,1121530462734844057),(1615,9187573052624927580329),(1616,1085497267669303441),(1617,1085496716705767594),(1618,34155069322960886986653713),(1619,9335137986467120988219),(1620,14698102867),(1621,14697521179),(1622,1085496717511073962),(1623,6775144348107096136484854834585618),(1624,123708749643929),(1625,26599578134303431016529945),(1626,1013397887625928849),(1627,1292568831210225696),(1628,34156139369251542462447686),(1629,139102516830396),(1630,963817603619627039),(1631,139104597008541),(1632,117660227444822),(1633,118761685827607),(1634,8966135553199758000274),(1635,76473450479738995181469900),(1636,931027632942772622292937015328),(1637,103674723629439686550159392),(1638,1396207697397170198),(1639,127008761258150),(1640,8486515704233438339277),(1641,963137299869344482792256454666),(1642,626471413319480413234089607227),(1643,123709555376335),(1644,9335137998015349260457),(1645,139104395690157),(1646,10551929440373620023313),(1647,15237276345301798739990),(1648,1058466322848006215),(1649,626469297035213277338312294459),(1650,11843949209388933840944),(1651,139104933011644),(1653,14698561563),(1654,14697455643),(1655,62478847853232475480249864172999147606),(1656,128657222451259),(1657,14698561611),(1658,14697521227),(1659,34155991687204313848217632),(1660,9335137986467590750267),(1661,1139547061408858324),(1662,708166387603032785433701597201),(1663,151046518514938761147261861910),(1665,1067481768171782315),(1667,130306826453197),(1668,827042477460455760500823244872),(1675,1139547061408858329),(1678,1085494518957547718),(1680,1040450275608436886),(1682,132506990485703),(1683,132506990485680),(1685,76171477315286115515269330),(1686,1094504467595583690),(1688,1139544311555875029),(1689,1139544311555596466),(1690,1139544311555612853),(1692,8296332496021207130562548075782162),(1693,846853145309220565352855535686),(1696,1067481768373346442),(1697,139104060137627),(1699,129207314391179),(1702,1085496717980950733),(1704,968389381894381703),(1705,1040449725516685447),(1706,827043686533867342118183862342),(1707,4103505916690493054526937070523963172245274690),(1712,76171477315286115515252910),(1714,851282595832750218),(1715,8966104026352293486731),(1719,1058470171944501387)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404126 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x329c179821919c5 0x24ac1eb823f1646 0x2b5c47d42f38ece 0x15943cb89870bbe) (w 0x1df453f83f705b6 0x1b14366898b1532 0x1ca4393865f0d72 0xb1c3b38b1b05e6)) (q (w 0x22141d78cc1131a 0xbce4a1892b1036 0x25aa1fbcb1719e1 0x302c07c849f13e2) (w 0x1bd4420861b0aca 0x261c13482d1187a 0xf5c58d832b07ee 0x25fc391865f055a))) (q (q (w 0x22144a183af18d6 0x9a64958cc1131a 0x261c1fd89f919dd 0x1b144c087211532) (w 0x250c1d78c6b04d2 0x24ac660898d110a 0xb145e2826084d3 0x25f42f6864f0b6e)) (q (w 0x1c2c3868083130a 0x2294442815f0382 0x1e4466a875d1256 0x22141d78a9907f6) (w 0x8fc35989431256 0x206c39182ad07ae 0x3274660898d0e4e 0x1c8c15683d70656)))) (q (q (q (w 0x9a4660898d0e4e 0x21021fbc81b05e6 0x1d7410c818b19fa 0x15943c885e30bbe) (w 0x262c54c8a7f07f6 0xfdc35c86c50d96 0x33044c682f304d2 0x22140af8943075e)) (q (w 0x9a649588a51036 0xbce2f18a430bc9 0xfde0af875d0fb5 0xebc1fb879118a5) (w 0x250c452888510c6 0x2444495881b04d2 0xfde383898884d3 0x9a41fb47679256))) (q (q (w 0x31dc635477d9256 0x29ea420c943131a 0x2104107827919f2 0x3ca13cc98d07ee) (w 0xa640cd81990a6e 0x1d343bd82250466 0x45402d872f0e72 0x1c2c5de81c10222)) (q (w 0x9e4442815f0722 0x1e4c3ae878b0eb6 0x23344ac83fd0f22 0x4f445289431222) (w 0xca4393405b858e 0xbd402d40f3864a 0x8fc1a4830e80b7 0x26144be81c70262))))) (q (q (q (q (w 0x2634495870b0e1a 0x4c63be87671982 0x70452082830721 0x1e443ae87810f16) (w 0x24444c58a9907f6 0x2d7a09ec15f1286 0x1b145118727055a 0x4c444283f7027a)) (q (w 0x16c17a88a5131a 0x16e4958cc10efa 0x6cc396820b0d9d 0x38c1208329035e) (w 0xc5c188800d01da 0x4f615786ce8263 0x38c0d781b30416 0xc5440b800d01da))) (q (q (w 0x4c439387290d56 0x16c1d483af110a 0x33044c6892b0efa 0x9a44c4405b9286) (w 0x244449582f505fa 0x229461c8b1c8263 0x666488886306b6 0x6cc47182130279)) (q (w 0x3407680e3035e 0x1ca43558315102e 0x30e44c6881b0e4e 0x2444431835b114a) (w 0x6641d788850752 0x3304098805b1286 0x96c162405b9256 0x24ac02d83f68263)))) (q (q (q (w 0x16e4a188a5197a 0x13aa09ec6b9162d 0x6662f185e50b1e 0x16a0cdcb1507ad) (w 0x323202dc3df07da 0x444669423382ca 0x16e02d88f484d3 0x1c9a13cc5ed0645)) (q (w 0x19a434c42838d96 0xc4627a85e48533 0x1cd218bcc391149 0x138c34d46cf84d2) (w 0x1ac4290830e8e9b 0x23d41f4805a8eb7 0xa7c15486588efb 0x1a6c33c8b128f27))) (q (q (w 0x13b45cf46798d32 0x2b8a33cc67909db 0x17b469a481b9a9a 0x181612286049083) (w 0x1b8c37385330731 0x18c42cc86f88733 0x18ec210486386de 0x22161858c9a8c77)) (q (w 0x1a1a466cc250bbd 0x178a1f9c61d07e6 0x8640cc48e396ba 0x22941f688f48333) (w 0xd9c50848f5997a 0x24461ae887a86cf 0xc024b5c6fb1331 0x1c74372430198e2)))))) (q (q (q (q (q (w 0x5ba38ec81507f6 0x15520b7c0050eb2 0xc023acc40f0826 0xffa06cc22701b2) (w 0x2a4c5f84301859a 0x1dac1df497f8232 0x16962d28b86877f 0x25aa3b5c6730cb1)) (q (w 0x1bec4df496b8dfe 0x2340b749818dfa 0x2a3c3bc49858116 0x1ab435780549317) (w 0x15ac2638bb080ab 0x132c4254425884a 0x2732263ca9d107e 0x1abe4b5899d0e0a))) (q (q (w 0x185a41fc1611719 0x1bf4491496b8c66 0xd6c0878b1c94f7 0x2a66175869a9527) (w 0xe5e57d839710b1 0x2a7657d8b3b10b9 0x152461c810f10a9 0x2c4e0078c3695f7)) (q (w 0x2a0e54185c31715 0x26fa58dc37d02a5 0x239a59dc7050e12 0x20fa5afc2e505d6) (w 0xd7441b45c38b86 0x194414a483f909e 0x2e2e6488762852b 0x2e3603986511a81)))) (q (q (q (w 0x2b925cfc4890cb1 0x1e9a030c4cb00c2 0x17d22e3c5cb0b8e 0x1c044ce40dd81ba) (w 0x17ec2fb86e08beb 0x30de13786948bf7 0x244a635c62b0df1 0x16924bec97d0232)) (q (w 0x1c5453f45a58b56 0x16942ec47158e36 0x1c0c4cc45a597a6 0x6c238dcb3b132a) (w 0x44009499580f2 0xca447340138016 0x2f4e0b689089677 0x25da0d6c07b0359))) (q (q (w 0xf544ca4c718e0e 0x3ec1e981ae932b 0x17d638685f481f7 0x31fa63bc62f0d35) (w 0x151a63cc40f0822 0x7ec4174c8d8aca 0x1b2437a4c9183e6 0x2a3c6174c9b86ea)) (q (w 0x15b43734ca79552 0x109c3034cbd86ba 0x272437f89969983 0x2446488889099a7) (w 0x3356487835d12f1 0x338e1ea83d31449 0x1bca674c38102a9 0x77443f4cef8d92))))) (q (q (q (q (w 0x33f6383892499f3 0x340613d829f1625 0x1f8e512870b0fc5 0xb8c49c870b137d) (w 0x34161e786d6937f 0x3312381c7031385 0x25ca685c8e70022 0x24ea4b9c9290e16)) (q (w 0x343649989370f1a 0xf2e1e783cb0fc5 0x270649d870b1381 0x343e457870b1139) (w 0x24f249ac7011269 0x22da37ec70b0dfa 0x1c2c48d45438a86 0x17d45374d119212))) (q (q (w 0x29be5b3889c8beb 0x23a6512870111d1 0x1c1c5b3c7011399 0x24f437d89389a27) (w 0x7745414d159a26 0x1c1438689389507 0x7a40f1885c8e0b 0x24b438389989a33)) (q (w 0x7e442a4d1b8e0a 0x1c3442d4d1f83d2 0x1c344844d2390ca 0x15bc2d24d299226) (w 0x2c46945a58216 0x26d2697c011001e 0x15e449d4d35884e 0x34f621186169a6f)))) (q (q (q (w 0x34fe1d182a51a59 0x215269bcd3710b5 0x20b20fbc1e703ee 0x7de0fb883103c6) (w 0x350610882e10819 0x1f1a49ac6fd1269 0x239c5514d458906 0x113431e859c9a93)) (q (w 0x24da6a5cc3d153e 0x34126a7c9bd0e16 0x19a45f54d058482 0x10c54589ea9ab3) (w 0x260438189cc9ab7 0x1bf449a89c28e07 0xf361e68d409303 0x1a62307c60f0ac5))) (q (q (w 0x270e2018a75093e 0x15822d0c41f0b41 0x33c44954d41887e 0x3c0058c1499e3) (w 0x28661e78a18982b 0x3576494870d12d9 0x24b25c2cb85126d 0x8b432e4d5f82c2)) (q (w 0x130425e84c69ac7 0x35a60bf8c48898f 0x24d2029c02500a5 0xcdc57d49358e22) (w 0x338e1e48ce295f7 0x34121e1c3c30795 0x17dc5f943cb8042 0x1b5e12086d697e7))))))) (q (q (q (q (q (q (w 0x32d22fcc5f90ff1 0x89c17d47f98416 0x15e2fd805685f7 0x19e265ac6cb1915) (w 0x7742e1467985ca 0x34161ea8cda8b87 0x2c4a6b5c4cd095d 0x30b44564d6d854a)) (q (w 0x24cc2138928985b 0x213438388389ae3 0x21bc383885a9ae7 0x21ac385885a9aeb) (w 0x20e4386884290d7 0x22dc0eb88929aef 0x22c40eb888c9af3 0x178c2c784709af7))) (q (q (w 0x35fe68b85e29afb 0x315a6c0c6111265 0x1d644ac4d83899e 0x1a1c4fe8a0e9b0b) (w 0x24ac2b6892e941f 0x362604486289b0f 0x301a3b9c56d0ee5 0x15b44c64c078146)) (q (w 0x35ec436498d9352 0x196415a84ba9af7 0x31145aa8c3a856b 0x57c4f74c3b8a36) (w 0x24cc38689929b17 0x2cd659a889c9b1b 0x363e51287071435 0x26926c8c7071265)))) (q (q (q (w 0x24da6c9c92f0e0e 0x365e4e28d958e0e 0x272c6ccc7071275 0x15b41fb8d869b37) (w 0x24ea1fbcd931b36 0x1c2c4d04d9d9b0e 0x2fba6d0c92f1b3f 0x8b46004da38846)) (q (w 0x346468f889e9803 0x3340d580c89a3f 0x24940fc885a8357 0x369e1f480189b4b) (w 0xce26d4c7091289 0x31c44944095812a 0x230c38688d28673 0x36ae105814c98e3))) (q (q (w 0x31d267cccf9113d 0x144435a4c75851e 0x249438689449b5b 0x7cc0f488749b5f) (w 0x228a67cccf91b63 0x22b26d9c94103d2 0x1ea26dac94b03d2 0x36ba6dbc8c703d2)) (q (w 0x1c344cb4db983d2 0x1cc0354dbb926e 0x36f602580c880d7 0x1082180c3630601) (w 0x20c0634363977e 0x2c2c15086d6977f 0x2c2c5d54dbf9ab2 0x8c4116823b045e))))) (q (q (q (q (w 0x106c24f86409b83 0x35626e1cc870972 0x21ba6e2cb0b0542 0x25026dec84d1b7a) (w 0x277c25c4a499492 0x2f843808d708973 0x35c61f6801897c3 0x371e03880690e61)) (q (w 0x372607680ef0d6d 0x10826dccdb914dd 0x7c441d4dcb8a76 0x32220f8cc9110fe) (w 0xf5c3934c8989ce 0x2cb43434c919736 0x2cb60d087268d0f 0x36b26e6c1e110c1))) (q (q (w 0x147c35b4dad8d96 0x11fc2d9430b8616 0x11fc0c285b69b9f 0x12145a285b69ba3) (w 0x2c8628e8b20968b 0x16ca6e7cdcf1739 0x62a6e9cb9d0912 0xf7c00c4dd58a1e)) (q (w 0x376623c8b549baf 0xc5a6edc49f1a2d 0x146c622431795f6 0x2bee2bd84ef16aa) (w 0x377620f85151739 0x300611882391801 0x178a45cc8b913a1 0x80c2f14ddf8b0a)))) (q (q (q (w 0xfe63a083f88407 0x8b23a0c0e50201 0x110c5814de18522 0x216c0f5887c9bc7) (w 0x379e54e890a9bcb 0x37a6018802d0ac1 0x20be0f281db105d 0xb44084835b040d)) (q (w 0x84c492885b1072 0x81e0ea8215041e 0x7dc4338c3f1151 0x30fe6d9896e83ef) (w 0x26864d081e91299 0x229e45381e91289 0x227a457c9a1115d 0x36ce43f885d03ae))) (q (q (w 0x2552429c1e110a5 0x4244f24deb9bae 0x1b2405849e598a6 0x229e453898e9bdb) (w 0x312a074c0e9068d 0x76c42943479bd2 0x25b4265899690a7 0x37be2788c109897)) (q (w 0x22a251bc43b146d 0x33e44a3888903b6 0x2a1654281be9be3 0x47e07b811f029d) (w 0x22c2408c8110731 0x1cd26f9c8a30996 0x369c526436186c2 0xebc65b8bbc9beb)))))) (q (q (q (q (q (w 0x37e6386898e9bef 0x37ee1878a4d1421 0x21d26fec39707fd 0x36cc429885503d6) (w 0xbbe15982ee90a7 0x2892516ca2d16c5 0x25aa172c2e505d6 0x96c30c496b84a6)) (q (w 0xf942fa4db3888a 0x1cf44084dff8032 0xee41da89f7048e 0xefa39ec761150a) (w 0x2b32190cd0d0642 0x23aa408c08905a2 0x7bc4184e0187ca 0x7a445a4e0390ea))) (q (q (w 0x7a444d4e05934e 0xe144894e07922a 0x38263348728870b 0x32da6a4cc0f1a91) (w 0x20bc7014e0b86ca 0x20c12282c4905f 0xffc0e1833f058e 0x380e3cd87450f12)) (q (w 0x240a050c0a116b9 0x383e4a88e0d87be 0xc5e61c83171135 0x6240cc8190a9d) (w 0x1b2468542dd85ba 0x297c2ea4c398302 0x1e4c34c4a5f8d8a 0xb5c00c466d8cda)))) (q (q (q (w 0x384654585549a17 0x96018802508d9 0x1a36274868d0f89 0x1a3e0df89eb0d1d) (w 0x70a4f5c3dd00b5 0x11e453a4e138112 0x38561f688b288f3 0x385e04482d114b9)) (q (w 0x22cc70cc3ed1205 0xdfe197837e9c37 0x247a70eca690bb9 0x278c0e04e1f9b4e) (w 0x108241ac15f106a 0x11ac37c4e21893e 0x1bd431b87e69c47 0xf8c18a47e78df2))) (q (q (w 0x284a18ac6f506a6 0x33941ff43539562 0x339616f884c9427 0x389629680db15e1) (w 0x14de29b80d315e1 0x954317836b0d41 0xe941548bac84ab 0x9b61368bf28553)) (q (w 0x41c0a180d3037d 0x383c0f48e1a81a7 0x103405f814c820f 0x1aba1b5c1a70346) (w 0x386a350cd15174e 0x26943fc888f03b6 0x41e7068951020e 0xd36381834d0d5d))))) (q (q (q (q (w 0x41c42681e51c35 0x3852083ce0d12a2 0x2544083886f03c2 0x2542083c9031c1a) (w 0xea41e88b911c16 0x1c9c43789cb1312 0x15042c7858d0af6 0x2e442b1898895e3)) (q (w 0x26da5f9c105020e 0x262401c8c1304b6 0x2fcc4378a03007e 0x41421187451552) (w 0x2edc5e687e10faa 0x132c04180190bba 0x213457889a50e26 0x120c4e28977194a))) (q (q (w 0x26fc3d888b3162e 0x5d4237815902e2 0x41c2d985b5174e 0x1a842a0841f0aca) (w 0x26c6014af18a76 0x134c268897700ae 0x177442684c10996 0x1d744fb87d516e2)) (q (w 0x272c08389650ec2 0x26e60180f880af 0x15045788cbf1a35 0x1fa268c53b0d42) (w 0x7f60d981af03fa 0x3872144c0e50511 0x26944e58c5f0996 0x280c5aa850310de)))) (q (q (q (w 0x307c3bc44d38aca 0x2a3c4db8ac5123e 0x1f843ea84270e8a 0x132c00c85dd179a) (w 0x199422e8469138a 0x120c23e89770842 0x15940838d1b137e 0xca41d34ac588de)) (q (w 0x345c39386510db2 0x14042de85ae95e3 0x1ec43af80570f9e 0x2bc40ac81730382) (w 0x21bc4e280831816 0x122c2d28665097a 0x159408389990e36 0xf2438889db08de))) (q (q (w 0x117470c88b3158a 0x1ca202bc4d10842 0x6cc1f282a3052a 0x149407880e5074e) (w 0x5ce1e48ba702f6 0x5cc38d880f00ad 0x22cc2688ac50792 0x15e4d289891c32)) (q (w 0x34540b9c3e51205 0x70a02bc057052b 0x26145ea42a38e8a 0x21bc0858cb30aa2) (w 0x120c5d980d112ee 0xd3437f84ff0a4a 0x1a8438186af1a26 0x41c4708965139a)))))))) (q (q (q (q (q (q (q (w 0x22cc2688565031e 0xd3602b89891c32 0x27145da80a11395 0x29ac3c884af182e) (w 0x1d843b1875d13ee 0x15944bb80891c26 0x1c6a050c10b109a 0x2d82280c47b0f3e)) (q (w 0x1d744fb8791142e 0x26622d2c3650ec2 0x5642d684ff0b6a 0x16946658cdd0aa2) (w 0x14045ae89cb06ca 0x2544437810b0142 0x84c10a820f109a 0x262402b834d0bca))) (q (q (w 0x38644598565020e 0x15e26889db08de 0x2865aa85831bb5 0x1ec44e28db30135) (w 0x1474332864d0032 0x25dc245848d0b6a 0x6fc0418159097a 0x276c2b281070386)) (q (w 0x117432f80a1134a 0x332204dc49f0842 0x1d843ae89f70f22 0x26c0848e1e869b) (w 0x15940838365069a 0x13444e58e191166 0x345c24f8a0310de 0x16429b409b80ae)))) (q (q (q (w 0x6fc0a18145002e 0x12643a287571496 0x1b9450589d5103e 0x247c35c835f0212) (w 0x25441e883dd0e4e 0x280c227886f0136 0x272c68b849f0842 0x41c4708965135a)) (q (w 0x386445984d10aca 0x26e02b80a1134a 0xf2468d847d137d 0x26c281849f0e52) (w 0x1354505405780ae 0x15e02b82948137 0x28668a8c210d5d 0x132c1d48b1f1415))) (q (q (w 0x2dec1b2897709a6 0x271443789a51396 0x280c5aa850308c6 0xa562b284210cca) (w 0xf4c50d896b09dd 0x106c5e385f1101e 0x25440e38903052a 0x16cc09485571c1a)) (q (w 0x2840b98d1b137e 0x28608384d100ae 0xe9c1f183130e4d 0x5dc35783c90522) (w 0x5ce0068d471a36 0x6cc1d383270511 0x308429d806700e6 0x5dc1e48dd1174e))))) (q (q (q (q (w 0x5cc38189bf0e36 0x2f1c21040678142 0x2692050c5b30a1e 0x5de26084cb0bbe) (w 0x132c2ee8aab0961 0x118c22e8b7a8513 0x13fc54785508523 0xc4e0218944852b)) (q (w 0x12ca268c1df10b9 0x198425f44d3952e 0x16be51484ae8a03 0xd8a330ce110389) (w 0x107c2748ba10c5e 0x18ec40646a18836 0x12ac67a85548c77 0x1e143c38a6b181a))) (q (q (w 0x12ac5588bf08d5f 0x16cc2da846f02b2 0xdf41ba8b128e07 0xe5e1cb8de68e37) (w 0x178a3afc1a107ad 0xcac39347858426 0x11bc0ac8c7a8f3f 0x12ca3e7c5b30b6a)) (q (w 0x2a24535855519ea 0x2b0408c87610ec6 0x203e334881a901b 0xcc411d85170a8d) (w 0x263c386892e8663 0x195424e87c49037 0x2c2c15087289333 0x7844f249cd8cee)))) (q (q (q (w 0x316c22d861093cb 0x28a666a8940942f 0x220a54bc1e11721 0x139c34c488383b6) (w 0x250c1ed89ea9557 0x49453248f591ea 0x17042ec49eb808a 0x68c016814e8b83)) (q (w 0x68e01f80cf019a 0x1b9c1ff86830bb9 0x1d744fb87910faa 0xcac5ff46838ec2) (w 0x16e503805a94cb 0x33ba558c4430459 0xdfc37c437386e6 0x302c54f437f8de2))) (q (q (w 0x2bc626a85da958b 0x177258fc5951bdd 0x1b440c54b718996 0xfca5eac5df0e4e) (w 0x2e0a1f9c6b90cbe 0x2fce3918c8b0942 0x35f2135c26b0509 0xe842da4285841e)) (q (w 0x2fbc4a543a18d5a 0x159c2b587a697ff 0x24845848918983f 0x1e4440a8bb49613) (w 0x14146578d54976b 0x2a3c653854f082e 0x1f54386870b1552 0x6d2282c4270bba)))))) (q (q (q (q (q (w 0xb341b040bf817e 0xb261fe83fb0592 0x2492166c58115f5 0xbc21b0c93b06ba) (w 0x2b02178c239046e 0x2bee48f88b3020e 0x5b64cb816d126d 0x2b4a652cd19128d)) (q (w 0x2f72569c23d0cee 0x21ba540cc351502 0xa2c4df4a099412 0x194414b4c359a36) (w 0xa5e162806b054a 0x154c2aa852b0a19 0x20864108988995f 0x13fc2118e11037d))) (q (q (w 0x16dc2d984bf02b2 0x1cd41ab8c2a9993 0x22c046823305f6 0x26b44b28afb17e2) (w 0x35c4459810711c2 0xeac11a4233923e 0x12f4306829695f7 0x27c6208aab0976)) (q (w 0xa5e27383e905be 0x17c43048a5116cd 0x139c49c8d4516f6 0x2082306cc89052e) (w 0x3392410c1050232 0x186c0ac8ab318ba 0x1ae429e86e30b6a 0x35c44598107162e)))) (q (q (q (w 0x1e544fb87910eba 0x17c440789989167 0xa6406b8669165e 0x164c20488cc901f) (w 0x2cac58b440996da 0xb044f648cd93be 0x18344668c35184e 0x346c6b884830cb2)) (q (w 0x183668a89bf0cd2 0x240c16b8b231435 0x294414c827b0cd2 0x8da4f6c9bf1a2a) (w 0x120c5a280310ba6 0x240a555cb7b0516 0xa843e78083058a 0x2c5467d8a1b0a7a))) (q (q (w 0x33643058729162e 0x19a4083880f0d2a 0x363a5b3c4c112ee 0x240c16d82d7162a) (w 0x30d64df89391a26 0x36fc56d8b151625 0x203c66c8b671616 0x2cd449c8d13186a)) (q (w 0x18344df8d1b1ae2 0x22cc1fd49ed93da 0xfa41d4891f06ba 0x272c6df87290842) (w 0x2544083880f01ae 0x18344bb86691c1a 0x346c4f685f1178e 0x183649c8d13137e))))) (q (q (q (q (w 0x183414f82b31ab1 0x344c4f685f11616 0x6fa14fc9bf1272 0xd64306c08b0d9e) (w 0x12bc1c683ad0756 0x1d1455483fd07fe 0x1a2440588010f36 0x272c1a68bbc8d9f)) (q (w 0x2d74084835b111e 0x5dc43782130aca 0x305c4d281990bca 0x1b3c260834d8996) (w 0x11bc241865f12ee 0xfa432e8657123e 0x238416389030566 0x2cd408389ad12ca))) (q (q (w 0x271470689511ae2 0x26fc68d8bc7053e 0xd32407c9391a26 0xd364bb8d13020e) (w 0x262419f85871985 0x109c2ff8ae30846 0x2aa44db8c030956 0x186c3c886130f02)) (q (w 0x17fe0838cf707fe 0x7c37c863d1b1d 0x21bc4e58c0b15c6 0x17fc1aa835b06ba) (w 0x197c32b8287057a 0x26b44b288e10d9e 0x346c5e3829f138a 0xfa448f8d13137e)))) (q (q (q (w 0x2cd470689511206 0x17fe49c81071ae2 0xeac1ac860d0381 0xff41ff838d075a) (w 0x1a24405879b0e8a 0x17fc23786550cbe 0x240c1f4891f069a 0x41c4d6896511c2)) (q (w 0x38344a88d71166a 0x346c5e3829f138a 0x25dc49c8d13137e 0x8dc29e8c6686b3) (w 0x363c0d58041009e 0x1ca4591872307ae 0x2f1c70686570582 0x29b468d8c75101e))) (q (q (w 0x183649c8d13137e 0x104064819f0199 0x16dc2e981870f62 0x67e4078d1b1ae2) (w 0x28dc1ae8a09136d 0x2c9c4e58be50842 0x187c4d286d30daa 0x61c3d880670f0a)) (q (w 0x286c2db85b30ba6 0x194415e82c1033e 0x38344a881071ae2 0x31d45e3829f138a) (w 0x29b41f4891f1a36 0x183449c8d13137e 0xe3c1c68b1c833f 0x1836084835b150a))))))) (q (q (q (q (q (q (w 0x13450d8a3d0841 0x21bc10580cd04e6 0x41c16282450c1a 0x9ce1f4891f1a26) (w 0x16d4119851d1311 0x1ef40ba87450f12 0x20c04c84af0f62 0x316a139c3e904e6)) (q (w 0x98421086430a26 0x13450d801f0456 0x36f40a581490052 0x20c16280cb0192) (w 0x57c4f2886f18f6 0x41c4478ac90102 0x29b463a8977101e 0xd340cf865d08de))) (q (q (w 0x344c5e383e9123e 0x24e46b88b351a36 0x240c4df82d1109a 0x254414f89c506b2) (w 0x197423782731c1a 0x247c1a68a6d033e 0x213448183e918ea 0xd6416882cb059e)) (q (w 0x38344a88d71166a 0x346c5e3829f138a 0x203c49c8d13137e 0x191c2da402992ee) (w 0x26463d87b102b2 0x41c04180b9017a 0x1d14119404d8982 0x304c08c86af0f7a)))) (q (q (q (w 0xb143ee8989084e 0x116c30889b7009a 0x1e144d284f7159e 0x13044bb89c500ae) (w 0xd02026c46f066e 0x262421381190d5e 0x118c30887dd136e 0x13dc567824508b6)) (q (w 0x2340cc82c505f6 0x31ec43780830116 0x223c564815f13ca 0x41c4d68965009a) (w 0x24e46898bc7166a 0xb3c1658c75101e 0x11bc2ff82d1109a 0x27144bb80290982))) (q (q (w 0x26fc32b8951053e 0x35c4706833707de 0x337c58e404d9a36 0xfec43787910212) (w 0x33ec14083550e36 0x13dc20e846508ce 0x363c1eb80570f0a 0xaf43948b230752)) (q (w 0xb44426804d0ca2 0x2cd4083846f0bfe 0x2f1c14f89c512a2 0xa42608977101e) (w 0xfbc5368d1b18ea 0x26fc6b88e0d066e 0x2792026c9391a26 0x21bc0df835b16ca))))) (q (q (q (q (w 0x4a401c8a37020a 0x41c20e845b08ce 0x13da02bc5b702b2 0x1ec403380571746) (w 0x24e42db85d3030e 0x254468d8d71166a 0xaf4160829f1c1a 0xfbc63a804d0cba)) (q (w 0x2f1c7068d71066e 0x24e468989bf1a36 0x35ba014ce1f0052 0x464664404d8906) (w 0x247c4ee80a11312 0x1343e383e90582 0x41c01484830cba 0x35c459a89391a26))) (q (q (w 0x2622014c9bf1a36 0x41c4108b431992 0x2a40518c7c80af 0x2cd41f4891f00ae) (w 0x120c01485f11ae2 0x15e4818d1b137e 0x1ce41c8877b0449 0x22c046811105f6)) (q (w 0x1d743c581c1037e 0x182c14382c48103 0x7c33e86f91436 0xd541ae85651396) (w 0x1e443ea83fb0bba 0x6644d284cb0102 0x259447089e510de 0x240c2f88107135a)))) (q (q (q (w 0x213416782cb058e 0x4c43d8408185a2 0x1ca46a381750c9e 0x56404083a91592) (w 0x26fc68d8d130e16 0xfa448f80290be2 0x271402b89771206 0x2cd47068951053e)) (q (w 0x28616389391ae2 0xea4394864d0b6d 0x26fc68d89391a26 0x94c6c740b98052) (w 0x194c32682c51646 0x57c44781c70b6e 0x1c2c05080b90102 0x17c44df8d1b1a26))) (q (q (w 0x240c1f4891f0052 0xa7c4e2805712ee 0x35c459a8e0d12a2 0x34f2040c2c71272) (w 0x108467d880d0c62 0x193428e85171312 0x17c408385b70b6a 0x26fc68d8d1316ee)) (q (w 0xb0c04183e9123e 0x20404980990462 0x25dc48182d1109a 0x254414f89c500ae) (w 0x24e46b88b351c1a 0x114c2e340a18052 0x132c2ed85dd0962 0x6641ab89a5145e)))))) (q (q (q (q (q (w 0x1e443ea886f07f6 0x1d8c3ae89e514d6 0x5d40e0888f1592 0x26411880a102b2) (w 0x213404080830126 0x26b44b288e105a2 0xfa448f80291a36 0x271402b89771206)) (q (w 0x2cd47068951053e 0x280a040c1071ae2 0x26242af80a1988a 0x1e44437875d17e2) (w 0x3bc56483fd13ca 0x26fc68d817501ce 0x254448183e9123e 0x41c6b88b351c1a))) (q (q (w 0x1e9a05ec1590102 0x2834298849b08b2 0x132c2ed86890d16 0x213439d8199134a) (w 0x3174045808d0222 0x2b5c53381c1037e 0x1e5c3cc886f0eba 0x23841fe89e50f22)) (q (w 0x32608389ad12ca 0x1a7c3a28105037d 0x16cc3448b271016 0x197c32687b102ee) (w 0x1c9c394817900ce 0x2f406483a91592 0x26fc68d8d1302b2 0xfa448f80290be2)))) (q (q (q (w 0x271402b89771206 0x2cd47068951053e 0x20449c81071ae2 0x363c1298616817b) (w 0x12ac591861b0846 0x5dc237864d0d16 0x223c0e380670b6e 0x1e5c0af8aa915ae)) (q (w 0x2e41fe80c90f22 0xfa448f8081017a 0x17c402b89771206 0x254414f89c50052) (w 0x2cd468d89bf1c1a 0x24e46b881071a26 0x15e2d786888053 0x1542033c0e70ee1))) (q (q (w 0x120c5d24081975e 0x346c4df85b7162e 0x2e629e87270792 0x2a5a05ec04702a5) (w 0x13da064c1e10b4a 0x9ec52840cb974a 0xd9450541318532 0x32320a4cd751a6e)) (q (w 0x363c50686d501fe 0x641ef82d9124a 0x20240448a671ae6 0x24a4265868900ae) (w 0x346c2d98a2108de 0x24dc338865f058e 0x32ec02bc9bf0cd2 0x3fe68d8171166a))))) (q (q (q (q (w 0x6cc0d780c100fd 0x19c407f85b50a7e 0xa43838d1b137e 0x177a060c729083e) (w 0x2cac2a086690196 0x3046c987270e52 0x30668d89bf083e 0x3fe04c82510589)) (q (w 0xfdc3ff8d730032 0x19446c98c23166a 0x2e940ac8a7102e2 0x16d42d989291b1e) (w 0x2cac36886d50a82 0x19c468d87050a7a 0x1ca439389bf0cd2 0x1c1c4df8c630182))) (q (q (w 0x201449940c18052 0x132c57e8423084e 0x1d9c1fb8d931252 0x11bc241864d16fe) (w 0x13fc29d850f0172 0x24dc68d85b50b6e 0x33a05cc9bf0cd2 0x1ffc27b8d730082)) (q (w 0x19a420f85d100ae 0x35d202bc929137e 0x2ecc3b38d9b0192 0x15c6c98b5516ba) (w 0x120c2d885470aca 0x29c40ac841f137e 0x2e40b88b350e0a 0x1140a740579a36)))) (q (q (q (w 0x32cc5c38d75020a 0x1d9c1fb8d9303d2 0x14ec28785e316fe 0x2cd402b85b309fe) (w 0x5c40d281a1034e 0x1c8405c815914e2 0x1c441e08d1b0e0a 0x14f4391405799c6)) (q (w 0xd940ab8d748173 0x151c35c8a7f06aa 0x13dc5df87128193 0x1040648665126e) (w 0x24a420f87ff1ae6 0x17444df8d1b1442 0x308c1fb404183d2 0x366c2e880410aca))) (q (q (w 0x10668d85b308de 0x2e40208d7f1b25 0x6940d081a7166a 0x1c140ac8a7102e2) (w 0x338c38883c10752 0x107c68d805715c6 0x10405c85b48083 0x1c1c0608d1b00ae)) (q (w 0x49c0a640418052 0x185c6ba827f04fa 0x24242f889e5088a 0xa4c1f48251178e) (w 0x6840948659166a 0x5645388171034a 0x10843378b7708fa 0xf541e08ce30082))))))))) (q (q (q (q (q (q (q (q (w 0x1c1438880c10752 0xa43838d1b137e 0xa4c2d886588083 0x242409983e90ac6) (w 0x28dc21d8d7513ca 0x56420d89bf1a36 0x35c06284c680af 0x109c15982c10e06)) (q (w 0x17c449989090cae 0x33ec00c896b07d2 0x12420e89bf1a36 0x2cd45b68d9303d2) (w 0x53c6ba40b99252 0xd422e88130183 0x149424180b90846 0x346c02b87670252))) (q (q (w 0x1240ac841d137e 0x1265b68d93166a 0x15e48489e51ae9 0x6940d081a70091) (w 0x1c14538817102ea 0x346c4df8041038e 0x338c38883c10752 0x2422024c0290e0e)) (q (w 0xfa402b40b993ca 0x106c0048525146e 0x27940604057883a 0xfa40d5890908c6) (w 0x24dc2658c7b0106 0xaac02782d901ae 0x15c11b80eb01ca 0xea420e841b0032)))) (q (q (q (w 0x24a423785b519c6 0x26fc02485b70906 0x1045b68d9303d2 0x1c1c38883c11a36) (w 0xfa405c404f8052 0x93c1b683148173 0x279465989090aca 0x302c58d40c189fe)) (q (w 0x1d9c0608d7500a2 0x15c11b851d01d6 0x7540d48cfb0032 0x10420e841b009e) (w 0x338c38883c10752 0x1c1c68d80490b6a 0x3940a9404f8052 0xdf452b852501d6))) (q (q (w 0x107420d80511816 0x26140e140518c7a 0x1e4458e875d05fe 0x1c1c629810906b6) (w 0x2614389405783c2 0x364c292893701a2 0x15942c985870f06 0x78402b89091886)) (q (w 0x33ec31e80511aea 0x230449389bf0e0a 0x2832060c41d0e0e 0x35d469b8c5f14d2) (w 0x28dc29240c99b36 0x39620e841b1186 0x1040c780c1009d 0x338c38883c10752))))) (q (q (q (q (w 0x120c494846f0b6a 0x346c4df80490b6e 0x2cd2024c0290e0e 0x126024804f9ae2) (w 0x522060c17103f9 0x1fc494820b0996 0x16dc0d981af0906 0x2cd40f48d9b137e)) (q (w 0x366a099cd1b0182 0x12439441498292 0x35cc0828daa8093 0x54a0a5c7ff176e) (w 0x5de2b283f7024e 0x2f42418463184d 0x2edc0a581051252 0x52e02389bf1a36))) (q (q (w 0x13042658c851251 0x29c402381770296 0x17440f4813302b2 0x30459a89bf0e0a) (w 0x2db20a5cd1b0836 0x185c499419f841e 0xd40198a0f08d2 0x29c41b581771422)) (q (w 0x1e840da82c7017e 0x2494106840d035e 0x1c140cf8d930296 0x19a449b865f038e) (w 0x1ae40148707137e 0xcbc6cd80490e42 0x10420e86d9066a 0x20c24189dc817f)))) (q (q (q (w 0x1a0c26581c11252 0x24941b281490297 0x26fc0d781591bae 0x78c69b8d9b1a36) (w 0x5640a541779aea 0x26fc09983650292 0x35d40f18d371b36 0x346c20d80c1166a)) (q (w 0x35cc1af809a8267 0x24941ee82111212 0x34dc0f181770266 0xa43838669126e) (w 0x30459a8d9b0d72 0x12439086d9066a 0x106c4df841d038e 0x2fc6ba8d1b0082))) (q (q (w 0x4142b28d408137 0x1b9468689291256 0x27dc62e8b91037e 0x5643c887950eba) (w 0xb440d9836507fe 0x8546b9807f124a 0x364c5b6821303aa 0x2cd405f8d750136)) (q (w 0x366c36c83350182 0x10420e81c70836 0x26fc33489371a36 0x1c8435c80290e0e) (w 0x81c484407f8092 0x7fc6218929166a 0x106c5b68b5d17aa 0xbe419e409b8c7a)))))) (q (q (q (q (q (w 0x27943b083bf0e7e 0x2fe0848707037e 0x147432880ff1185 0x2fc0ac85b50b6e) (w 0x88450982cb0032 0xd541bc8277124a 0x24c4388818f0df2 0x98c33489371182)) (q (w 0x310c48481e3036e 0x2fec49941338e0e 0x4a456f864d084e 0x18f409981498ece) (w 0x26c6c984cb1aea 0x10740e386d31b1e 0x104390807f1a36 0x26fc0248669126e))) (q (q (w 0x3602099c0290e0e 0x4a456f864d084e 0x52e2c3845d0ece 0x364c31e84cb0266) (w 0x71c3698d8f0136 0x1c8403f8d1b083a 0x26fc0248669126e 0x35d401487070082)) (q (w 0x29c42818de88267 0x120c2db812913ba 0x4020bbc41d0836 0x5642da81af0a3a) (w 0x249450982cb017e 0x63c37c835506f2 0x98c46089310e22 0x1c1c621890903c6)))) (q (q (q (w 0x346c0e38d8f0292 0x26fc33489370996 0x4cc0a58d750e0e 0x5dc49484cb0c7a) (w 0x363c04d8d930e0a 0x346c20e81c70da6 0x24dc020872100fe 0x1c1c4df80490cd2)) (q (w 0x16d204dcd750052 0x2cd40b880c10e82 0x10740e3841b0136 0x1c8468d89bf0082) (w 0x26e03f86d30092 0x18f404d8c0b0ccd 0x106c03f86d31b1e 0x1fe4df8041038e))) (q (q (w 0x106c51b409b8e4e 0xd741ab826c817f 0x2f641fe83fb0596 0x2b5c53587911826) (w 0x120c3b1875d1252 0x1d9c0948bf108de 0x6844f58909017e 0x1c140ac8a71034a)) (q (w 0x113c20e88c1137e 0x364c0f48ce30752 0x1c441e08d1b033e 0x108c30a89328183) (w 0x3e45e6861b0c3a 0x147407241338996 0x24a400c813307ee 0x11bc241864d1b36))))) (q (q (q (q (w 0x3042da85b700a2 0x338c0cf8d9303d2 0x346c388809b0782 0x19a449b865f0082) (w 0xa438389bf0092 0x1af424c85ce80a3 0x1c1469b84190192 0x27dc38389271262)) (q (w 0x366c1b283fb0f2a 0x23ea04dcd7503c2 0x16046b985df05a2 0x26c6c98b6d0426) (w 0xd941fd879715ae 0x113c0c78b7d1b36 0x242204dcd7503c2 0x1d741f48b9100ae))) (q (q (w 0x249c1fe87910032 0x1c1c49481e11182 0x249c4c280b880af 0x310c48440b99182) (w 0x1544629863d0aca 0x169454487911b36 0x2e40e187610eba 0x29c406885b509fe)) (q (w 0xb1c00c80ff046e 0x24a470b8d7300ae 0x4a437684830ca2 0x338c0f0809b0ece) (w 0x1c440c783a90782 0x10420e8d1b0e0a 0x12433489370cbe 0x1fc0148707137e)))) (q (q (q (w 0x1c9c0288d75036e 0x2b32020c04f00fe 0x1792024c35b0212 0xf9468d404f841e) (w 0x2acc4cb40518032 0x1a8c353856880af 0x186c30e805680ff 0x26e10b80ce80af)) (q (w 0x2e608c8e111581 0x3292060c1e51c2d 0x347c43388a903c2 0x39637d886e8193) (w 0x84c471413390e6 0xc4c4a14149992a 0x75406287ea8297 0x24cc38089ba82ef))) (q (q (w 0x69614380188343 0x24220d4c4cf0961 0x43c2a941ab9b4e 0x8b20fec56f0367) (w 0x1c6e3420d81da 0x12fc24e84bc8423 0x88627185e4842f 0x2172112cdcd1145)) (q (w 0x1e441fd895316c2 0x8ce3b0875d13ee 0x227c42e8cb31285 0xdbc60580bc849f) (w 0x641f289be817b 0x9ee12d8cce84e7 0x1c9a143ce2302a5 0x15b42ec429f8da2))))))) (q (q (q (q (q (q (w 0xbe616f869a8557 0x1de217dc50f0b69 0x2032189cc2b0d4e 0x18e434d4335884e) (w 0xb445c58c5c8683 0x26604c8018869b 0x340a1acc0a90031 0x25321b5c3a707ca)) (q (w 0x36721c8c9250e16 0x1b7c3be856d1b3e 0x146c30785ee874f 0x249c0b743bf9056) (w 0x16400b81911182 0x34c0a28143071a 0x1d143ab83fb0386 0x2e1c2a887cd0f36))) (q (q (w 0x1ad2069c10b03c2 0x177a0b7c6cb0a2a 0x24ba0c8c4650b2a 0xe444d081e90e16) (w 0x20e4385884887ef 0x113e0c58b9c8833 0x70424dcced0965 0x1f343e4874514d6)) (q (w 0xe9c04044c78a9e 0x712040ccf11b42 0x1de408c87cd0e8a 0x13fc20c805b0112) (w 0x2a1c2758973171e 0x3444139818b13b6 0x29540ac85e30aca 0x5bc1394517957e)))) (q (q (q (w 0x8da292cabf1302 0xe441e181398272 0x14c64c0835506ba 0x145c2cacd711a1d) (w 0x297a28bcda70a4a 0x17ac33d842115aa 0x288c0b78b9b0942 0x2afc4c082730d8a)) (q (w 0x16be1f08d0e82df 0x7ec0f385cf8722 0x183627685ff8832 0x183e25089811916) (w 0x2ba40fc80df10d5 0x75456883e10722 0x13fc4c54611957e 0x28ac3728b9d102a))) (q (q (w 0x79c206841906aa 0xabc3088d0f07ee 0x1b34390860d0cf6 0x16c2b6860f0d72) (w 0x10842318467189e 0x75413984a10bd6 0x27046d08d11157e 0xddc06f45eb9302)) (q (w 0x78c1e183d110d6 0x36844c081d507ee 0x118c233859501bf 0x26043948b230842) (w 0x12c1e183808c1b 0x1544082814f02a2 0x14c43728815151e 0x260447c817f0206))))) (q (q (q (q (w 0x34442b4886b157e 0x12c1e145319382 0x14c468783f701be 0x36842b6898103aa) (w 0x2704688856910d6 0xddc0bf813881bf 0xe4468783c307a2 0x37c20c81fb03ce)) (q (w 0x166c27f856910d6 0x16cc2e985b700b6 0x183420d849d171e 0x2c8c39487230d72) (w 0x26040ea82730bd6 0x27046d08d11157e 0x145c6d3816f0a4a 0x1c2c44540df83aa))) (q (q (w 0x7742d7413990fa 0x10320b7c1f30722 0x6d20f9c2e706ee 0xabc1e6809b028e) (w 0x1b340f987e305c2 0x9cc1e887290e4e 0x274086409b9302 0x1d4210848d046e)) (q (w 0x244178407580f6 0x31c16c82eb012e 0x1f8c0258075019e 0x16d44ca851501f6) (w 0xfdc687817111f2 0xd242e881d50136 0x26040b7813904e6 0x173a03ac5ff157e)))) (q (q (q (w 0x1d443581f903c6 0x2442f28da08123 0x16da048c1d501be 0xf240bd872906d6) (w 0x227c0ec883a812f 0x24204dc82f10fe 0x107c5d04091940e 0x33e20f8cb4813b)) (q (w 0x3fa06fc2eb04a9 0x2b0c6e740ff85b2 0x51e5618dd2821b 0x20d2024c1e10091) (w 0x17dc135416f83b6 0x68e10581a283e7 0x389212ac3330661 0x1074065426b8826))) (q (q (w 0xabe267834c8197 0xb32170c1e51021 0x138c34642cd8b06 0x32e20f80ca85cf) (w 0xaba05ec1250179 0x11142f742af83ca 0x41428d882b0ac6 0x9cc5f881bf00b6)) (q (w 0x2602175c0911b4e 0x37437242f1940e 0xdc400540dd8aa2 0x29ec48d433186ee) (w 0x109c04480b8869b 0xdc66d4894c86d7 0x115411a89270f49 0xe2c18c84990a6a)))))) (q (q (q (q (q (w 0x1b94373822304ca 0xcfc19e85d90bf6 0x2a3c3c487d5102a 0x152404085510f9a) (w 0x20614d856d0ba2 0x8d64d5870b1261 0x1e6c1fd808107fd 0x15b41ae85510f9a)) (q (w 0x258438589268103 0xf0e665855086ef 0x34a1e4c5170bc9 0xb844b940d38ae6) (w 0x2e042ef8d4f0316 0x86420c83c30aca 0x36841e480d310d6 0x9cc27f85150102))) (q (q (w 0x2afc2d182f10122 0xd746b88d0f0232 0x375c1c88da71a22 0x177c24e844e8103) (w 0x2afc2b283a70b66 0x152404086b50d96 0x2bca1e4c27305e2 0x16400e82230632)) (q (w 0x154c14d826501b6 0x2b0419f833d0ef2 0x1e2454783ff17e2 0x207c40a879b0e8a) (w 0x1ae41e48a7f0dca 0x9cc1ae80810d6a 0xe441bb82350122 0x35c468781191bae)))) (q (q (q (w 0x25ca040cda71a22 0x36846a78a7916e2 0x21ac64e8c8f158a 0xea41fd8c5306aa) (w 0x2a3c3cd87d50e4e 0x2e1c2a881590f9a 0x9cc3628119157e 0xcac15687e281b7)) (q (w 0x2a7c5bf87271446 0x17bc27f80db0aca 0x270455186c50d6a 0x344468783910102) (w 0xbc40488da704e6 0x2065038dd71ae2 0x16d206dc19d0205 0x289a14dc7211a86))) (q (q (w 0x32045ce822b005e 0x185c22e841b021a 0x11a413986b70bde 0xd4c0e143c988ba) (w 0xfde58c889a86a7 0xed402c801b01b1 0x2b045f88c511856 0x1e6c3a2878907f6)) (q (w 0x113e5038abe881b 0x1b9435c86b50a36 0x20402d8815091b 0x2afa28bc2731b4e) (w 0x17bc415852587ca 0xcec00c824d0bfa 0x1a743b487370eea 0x9cc6d3808100b6))))) (q (q (q (q (w 0x1b346b687288677 0x146c1df86b5058a 0xcec13180190a4a 0x41408881150106) (w 0x1d743c081bf0382 0xed41dc82c70a2e 0x2441fd83ff0752 0x369c040805b05e2)) (q (w 0x27dc246411184e6 0x20402d81110f2a 0x8c2088c2731b4e 0xbac62481850306) (w 0x26443a2882b0677 0x24c42fd8709103e 0x20402d81111356 0x1fea088c2731b4e))) (q (q (w 0xebc55f8a7f0a36 0x20402d8091070e 0x8c21dfc2731b4e 0x6140c1848d888a) (w 0x6fc0828c490ac6 0x1ae4372881f0e8a 0x146c41586b50bde 0xefc0888909070a)) (q (w 0x369c040805b0122 0x39c118411184e6 0x22e42da85b308fe 0x20ac60d855f0bde) (w 0x16c1788dad0a36 0x11fe1398da70102 0x1cdc3ba80030499 0x11fc22740038ed2)))) (q (q (q (w 0x8c2088c1110aca 0x20ac0c2818305d6 0x23444608c490e86 0x2904384870b0f0e) (w 0x89c11188bd11b6 0x369c040805b0222 0x354c118411184e6 0x17bc5018dd11642)) (q (w 0xe1428d882b08fe 0x16c1cb835d1a22 0x1b7c1398da70102 0x11143d4422787e2) (w 0x146c6248563030a 0xcf41328002849b 0x22ac44a8789067e 0x31240c1824c8007))) (q (q (w 0xf9c44d8003020a 0x1232001c5fd0d3a 0x35a4624856302fa 0x35439b424d8a36) (w 0xcf443582650286 0x9340828123067e 0x344411a8d0f1182 0x1d5c3c483ff0006)) (q (w 0x207c1da83b90f36 0x1ae41df86e514fe 0x11fc35a85ef0aca 0x24434e851b1056) (w 0x9cc6d3808100b6 0x2c42001c2270222 0x4440018abf07ce 0xf9c55f4003844e)))))))) (q (q (q (q (q (q (w 0x8c40bf85b48123 0x17bc126812f0256 0x16c048851b1056 0x2461398da70102) (w 0xbac1a4810d0461 0x146c6888d0f0272 0x369c040805b1056 0xcec43d410d84e6)) (q (w 0x1d14086809710ea 0x159435c86e5103e 0x146c415847f0d6a 0x369c040805b05e2) (w 0xc048822704e6 0x2460ce81528007 0x1102001c003089d 0xf6c1b840979456))) (q (q (w 0x1ca2086c003157e 0x36b45c783c91c42 0x20402d851b08fe 0xa6c17882731b4e) (w 0x43428d86b505e2 0x9cc6d3808100b6 0x4346eb8390821b 0x281c4e040038006)) (q (w 0x20402d851b14b2 0x113c13982f11b4e 0x11d425d40038006 0x33ac001410d93ba) (w 0x20402d844f0a36 0x2e72001c2731b4e 0x11c4274853b0cca 0x22451840818bca)))) (q (q (q (w 0x1c946af40138026 0x26a4380892e8223 0x29cc2e687d28247 0x4e62b78bcc8257) (w 0x1a4a0cecda5125d 0x19ac4cc86991a02 0x42448942278f72 0x18c0da423590ca)) (q (w 0x24ea031c18d0312 0x184a0c4c85b06ca 0x1ada0dac62f186e 0x254a126c51f061a) (w 0xfdc45a42659c0a 0xbae1b089088537 0x24744a7835d138d 0x89e1138cc68677))) (q (q (w 0xd8667382ad1445 0x20c21b2c35d17b9 0x227c1b8c8b105a2 0x47e501811e870b) (w 0x24f21dfc2d11425 0xf26563887d077a 0x6ba1edc6cd0c3d 0x109c2a7406380c6)) (q (w 0xfc61ae8b1c835f 0x2dec2418b250315 0x19546b6865c87ef 0x11d669a89748883) (w 0x11fe48c81191159 0xcac6c7837907ad 0x2424383891e891b 0xa8402083d689d3))))) (q (q (q (q (w 0x19643948b2300de 0x14423e866f16ee 0x2cd228bcd1504e6 0x2a3c00c831307da) (w 0xd6c3f087d50f12 0x24dc6ba819d16e2 0x199460587671b26 0x249428b850316ba)) (q (w 0x1c1c2b28d1504e6 0xc4e6d384e90052 0x345413981730081 0x196433785028083) (w 0x16dc29d806f0252 0x1962094c4890b66 0x11f433787291aca 0xc4e6eb831282e7))) (q (q (w 0x145c1ef812902e5 0xce438f82910842 0x345413980510626 0x1bc1ef81728253) (w 0x19bc32c8b770a2e 0x9cc028847d1a2a 0x4a43cf801e82e7 0x1bd200fcd150da6)) (q (w 0x1b4414f8671091a 0x3454139842115c6 0xc4e02081730252 0x363c28bca6d0031) (w 0xc4c318863d0be2 0xc4e00f8d1504e6 0x9cc00f81a51b1d 0x364c0ca8ae48a4b)))) (q (q (q (w 0x35cc3c8819907f6 0xb8454287810fc2 0x1d9c08c8c511c06 0x76c30b82450fba) (w 0x27640cc8d928a63 0x380c17087bd1ae6 0x108c21c87670232 0xdfc49281db0a62)) (q (w 0x641f683df166a 0x4a4014870710fa 0x2b8c1898d970082 0xce4244846f02e6) (w 0x19c429286590906 0x9cc68a801f1b1e 0x145a1bfc4e900a2 0x7c6c7837f0be2))) (q (q (w 0xdfe1aa82731a2a 0x1496492870712a1 0x4a437c8da706fd 0x13541df437f8626) (w 0x61c1f68292877f 0x19442e985b700de 0x174c23783528a63 0x27c08482370672)) (q (w 0x3fc59a80830126 0x6402883ed058a 0x24e68a83bf1ae6 0x13046b982d1161d) (w 0x24c6c985df09e2 0x41c3838de48127 0x14c404940ff8082 0x365c13987290cbe)))))) (q (q (q (q (q (w 0xc4c0948c4309d2 0x35d413b827106aa 0x8f4246829f0842 0x5cc68a80510082) (w 0xdf41bc852501fe 0x4a418986f906fe 0x349c5ab87288127 0x24c010866915c6)) (q (w 0x34540b98041003e 0x1004491401f84e6 0x9dc68588e88043 0x641f683048127) (w 0x1be2083c08901ff 0x2a6447440938126 0x18dc20e867909e6 0x6845f088188253))) (q (q (w 0x18fc4208278853f 0x1d6a189c23f14ca 0xce600f80030bde 0x22244a381ef1089) (w 0x4643be41ef83e2 0xd4e2348a9e83e3 0xdfe439870110b5 0xefe4d887011261)) (q (w 0x17a42f686010341 0x7e44fd448d9302 0x2502279c37f033a 0x2742292c94f0996) (w 0x28045f0877d0b0e 0x26042fa801f0846 0x15a62448d668a6b 0x24022c3c9d31251)))) (q (q (q (w 0xfac182459b8996 0x181c5f0877c8b5f 0x173e0d08245168e 0xdfa2f5c3e10609) (w 0x78c2f545f786f6 0x3fa2f5c37b06fe 0x48c2f5895503d2 0x17ee1b7837e8bd7)) (q (w 0x108c5f089d10ef9 0x369c01045ff8bea 0x78c2fb89248c1b 0x1b2437845f783d2) (w 0x183e00f86370252 0x18462f68bfb0881 0x2e1c2fb81e913f5 0xdec1b780210232))) (q (q (w 0x150c1e688508c2b 0xf3441c454392aa 0x150c380892510fa 0x48c0ee81e903ce) (w 0x2c0c5f043cd836e 0x1f54547854f0846 0x17d45dc85dd0106 0x1dc0c345439302)) (q (w 0x150c26084a700fa 0x48c0db8615079a 0x174c339801f1a7e 0x16dc0ac85b309fe) (w 0x3fc2fa898108fa 0x165c2c5877d0aca 0xf7c3f540779816 0x33e4265854280fb))))) (q (w 0x32b418283df1202 0x301c147817f0b0e 0x16cc27f877d1a8e 0x17d423e85b702b2) (w 0x23a44c0801f193e 0x79b 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1917106),(2,14647012050793696149510),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,54408008319311277428695055),(12,174),(15,16712089786),(16,138550948839478),(18,8560262142083443318919),(20,16241868914),(30,1085496717980852429),(32,16241868957),(33,12618090910408166268950),(36,2398324453952106733582),(38,1058470171944542347),(39,123709018054809),(40,1982682),(41,114910240563337),(42,9187573052623585460403),(43,626468692313877894762253312090),(45,14362787926),(48,34155991763780352463994912),(49,539798683504857145659517730962),(50,1094505017351143598),(51,14698078355),(53,114363102224523),(58,8634013077483413053473),(59,9298280528766324547737),(62,1008902534402801697),(63,4464630027627306311705),(64,76473450434699150549958816),(67,13577348635934461657136),(71,1139544862318100653),(72,534845713499545293796850974856),(73,623997044324478266616577425585),(74,1058460275534078091),(75,968390482009923719),(76,9731956871),(77,864778000343892001),(78,1085496718383653069),(80,8670956122273325138073),(85,851278747542053002),(88,1121530463808970968),(92,26297162157928485549760526),(93,9150688561780017922200),(94,75263159447916880306798727),(95,118210990121095),(96,34155069282443883503075345),(100,1008911880251703329),(101,8855410050012112601245),(103,1139544312495554773),(105,3772827794972758805009603550765081),(107,1139543212648112304),(108,282270278373146871828672757766),(109,7822230223706865705106),(110,511841506800300719987525046715560516452374),(111,8892371075658583056529),(114,133051108532248),(116,102266997989527),(121,16980025523),(124,34156139369260888915304480),(125,9334867740801054752921),(127,16912957470),(131,1135009365980487695),(134,1067469673812541582),(136,8043618171432042995739),(141,309521584070535900715876286496),(142,9335137988668561154249),(143,64987289796530653948436616),(145,138553499009120),(148,76171514199748368961798289),(149,7140032149418681856698464980369440),(150,16926990841650492131713038),(152,1139543212648169641),(153,138554706690072),(155,963870386419859607),(156,240186664709775268365698596889),(158,139104396075125),(159,1040445326933483655),(163,120410617774219),(164,136904298438801),(165,846816881224440323224990384150),(177,711654509138894875),(182,8855419042361449373723),(183,19647221500728248306376718),(185,16242024634),(187,554655172533157426116802183201),(192,9003105606939157643476),(196,9150422813657874776121),(197,123709286916303),(200,128108205777049),(204,15100747921),(205,626470506329868710195009781916),(206,8265006138415116664865),(207,123708548292761),(208,138553901662310),(209,534852967607865303783185719431),(210,15772000427),(212,12322933991431280402446),(213,12482723894),(214,7563885732483294199953),(215,12618036865563303231567),(217,12617969311017995788313),(218,1085497268072366249),(227,139103992914077),(229,15101239470),(232,1139544312226742453),(233,36574175493945280184918033),(247,1008911880117420065),(248,963872578529910807),(249,277330306866150144393750085666),(251,1008893188151312417),(254,12618009843414642122777),(257,123709554942105),(258,7896075758342134489233),(259,4564002723181297032928555589623839),(262,806238351946498182),(264,1035945575932190859),(267,113813212414094),(272,132506252337312),(274,7600770210677578539041),(275,76473450479738995181469876),(277,91819019944070),(278,94018043199622),(279,98416089710726),(280,124804368777350),(281,5821665632541562634455208732065824),(282,8043600154838469697559),(283,92918531571846),(284,95117554827398),(285,99515601338502),(289,194621209395299),(293,9335137998015349522633),(294,1094498968694907027),(295,4340911071914721138088384624066586),(298,66196658576711426468036742),(300,1058472916629209118),(303,8523413684433464967302),(304,1035927981128999046),(306,9150593972440189042721),(307,7302553858654636807934968194465862),(308,117570471175457090184601610),(309,2028471242300489109506482273075206),(310,297137347494716231541116469282),(313,1982698),(316,9335174031210683621558),(317,1040455772226838663),(321,139104530112700),(322,132506251927705),(323,75263602169775199091867796),(324,34155733468823776454246414),(325,1058466322915647630),(326,9335137965575863779358),(328,1058466323519627465),(329,837765199746654346),(330,1860102650487037974),(331,1085481322133446801),(332,1139543212648169648),(333,9150449851754554531870),(334,74962367014719950362837190),(335,5111736734804834589138226594373714),(337,1950076232918024206),(340,1121528813870252205),(341,12987052816778924843040),(343,34156139256653302219358225),(346,71335294263840300300902575),(356,7870367244415686452791706793541649),(358,9335110970919221928151),(366,16174817457),(368,34155069282441684479819793),(369,15704998003),(370,8892168412026620747834),(371,72846451650959024357851345),(372,963853886832238615),(373,9150449853955188408377),(374,116009685147786),(375,1094498417932378283),(376,2064618),(377,139103321948320),(380,1085495067505189009),(381,120410953392282),(384,11806461178465904492561),(385,1013423729169260689),(386,138550948642846),(388,9150422813659485626426),(389,1094498968694874259),(391,837769598330101906),(392,132506251952273),(393,626472924476872042704532906165),(394,75263602214811197378969750),(395,963870386419859479),(399,9187564043225576104141),(400,281379259157627926092768140398049644469248166937772060),(401,9335174031210683580598),(408,869296444452053127),(410,542248870256940920541806845966),(412,616567892673228044098793291956),(413,9150666030035837517881),(416,1121528812326486185),(417,8892398125847945208020),(419,534855084408654759800486330503),(420,133605360902291),(422,138554170064950),(423,1094498968695120058),(425,9335174031210549158072),(428,13892706439),(432,139104933011629),(433,76473708761179823500034248),(434,96718677800160054364004384),(435,65288746582760457151651976),(436,1121521114201645228),(437,255041945254986797511415685137),(440,8855148803290908991518),(441,1121529913448865973),(443,15704997955),(447,138550948593688),(449,1116998273120780440),(450,8855301933380122583070),(456,128655746875456),(459,1116998272919207993),(460,931043344219167655751412285492),(461,9335137998014275797193),(462,1008905284121591904),(464,1103515514066919603),(465,1094503917571096746),(466,1121528814205984976),(467,8634085150472828559449),(473,7084252354570109820987),(479,16912957541),(480,851266649557827642),(481,5131749237812957813606754799583254),(482,9150548930945954291766),(484,1135009371148263485),(485,1139543762806513837),(486,343046002418618043496882440094688180183128),(493,139104529850525),(504,36572404390318332344270870),(505,7627097208897392872371151748735037),(507,8966176089445030813894),(508,1661864000654606384),(512,102266796220470),(513,70730683825120790760251596),(516,136904298799297),(518,589388002770738417019819339684221330645021),(524,128655343878160),(530,3579060206902842753046),(532,123615100291544634567647238),(533,1121529913046376658),(534,1058459725644292241),(535,819754099772031030),(536,12027736550504451858438),(544,1058470170803470504),(549,8486470663288824971407),(550,133605831155925),(551,1917146),(560,1117024664621293736),(568,132506252378272),(570,8855473096552094556231),(571,12175328519691929477130),(572,8523382168583667310797),(575,8486322015906839584791),(582,108208159109021977254101062),(589,12323411372991781756942),(604,1085484072322023622),(610,1117015863091470423),(611,4442065606943792248241958810804238),(612,9187577560622870315189),(616,7084234306634415071249),(617,1544778107864006670),(621,12215115830),(622,1085491219147604166),(623,1094503917571219669),(624,932356186829086859),(628,133053390700598),(629,123709286916241),(630,132505379938449),(631,9335169527061300281544),(633,76170591641860053123473441),(640,8634058125027579117706),(641,136903762043084),(642,1271282688770091462077457424766480533688680471),(643,981904030141407378),(644,53199119357155448965939336),(645,129206643695786),(646,12470512453668838203410),(649,118211795427475),(651,139103993348269),(658,8855365002463449587776),(664,71637525768272006610247836),(666,76171514159218722101215303),(667,16617236399593237087901235419493253126),(678,1085497266528444587),(692,8966176086146227085451),(696,1080981022584717456),(702,12654903332112488210463),(707,138552291049550),(708,12214255646),(714,15704997918),(717,9298239979321274540111),(720,9150593986187239162008),(722,86749762154834328348262425),(723,29319845686869884500394006),(727,138550948847646),(732,8597218685024632193230),(733,124807925784691),(736,12987070831177367224352),(737,3579078226246335963158),(739,123314123386407213708361757),(742,12987070831177165439005),(743,7261726629408081031627589704278114),(745,14698496147),(746,9335174031211086119112),(757,76171514123178928891723809),(759,15705358563),(760,16242229475),(761,16242262243),(762,16913219770),(763,623997042295124683896507342879),(764,307042076882487431396084695084),(765,9298280511723827290136),(767,76171292789288136225538119),(769,86441553801713007995387935),(770,1612380482799722566),(774,16912957494),(775,76171514199756616305688721),(776,75264598447103409489789108),(784,9150449805020680085568),(785,100059853537310),(786,13282196222757367775272),(787,9150666051479267909830),(788,26599578080260235488075790),(794,454634856505781752285016908601761049657410),(797,76473450479738445022986409),(800,9150670557827942711496),(804,1044962122311327951),(805,1044962122311000233),(813,36574286156395326617550880),(816,26297162157915291007500302),(817,1139547061408899277),(818,1139543212648243404),(822,1085496716772851885),(826,139104395829436),(833,710614156725252678529719926816),(835,111230510303790439089365040),(839,86445058993852977741291542),(847,1040450275608019079),(848,76473708761182573151494313),(850,7626953570371634206016490371997718),(862,13872496542212319518776),(865,66196326350660617758793871),(875,9335169527061702738093),(877,13577312602188029493265),(887,131957033476281),(894,16912957547),(903,15053101673180065120314),(906,37783396393906147640672288),(908,123708950970513),(909,1121498023584948377),(910,8357145076113027251948350610014240),(911,1058466323519676623),(914,981870484633411611),(919,14351864145614343323654),(920,8486466158039661658246),(921,846764701413171340),(922,14315123789751604543522),(923,2312442300355490579888528234397714),(924,14942159955973048975366),(925,15089733908562725388294),(926,118071179614531193319503968690908673177191760875039581545097805846),(927,3449143),(929,3514655),(930,3547423),(931,3350793),(932,851275998628765834),(933,3547409),(934,1085495068646301872),(935,3318037),(937,3449113),(938,3514649),(939,3547417),(940,188022327369750),(942,3383583),(943,58035413048530560877863067),(946,132506252402848),(948,14499591230488700059682),(949,1058458625931321514),(950,9298086833846011830353),(951,3187015),(953,127243907148985244444270679),(955,76171292834334579537576138),(956,12617969311018801094687),(958,14362820694),(959,1819518576525467666),(960,3383607),(962,123709554925713),(964,3547447),(966,13872496542763753201720),(967,80273610948675),(969,129206173704365),(973,3547457),(974,3252579),(977,879038377109672928293121785926),(979,15052993570294320398402),(981,73450914551754191149842636),(982,3187019),(986,9335146994218279608473),(988,129207784546474),(989,3514703),(991,3187027),(992,851282596369686674),(994,8707921672962785788108),(995,8670987639222433071242),(997,2515308503280075497729613917339700),(999,66196436616743308373516302),(1000,1139543210836074669),(1003,972895730972352647),(1005,10551785325185745502233),(1007,1116972981198831736),(1010,1090000867430719627),(1011,9187564034978970435768),(1013,1008911880251637793),(1014,8265082710607321956496),(1015,3481959),(1019,98416425255046),(1020,123705595469969),(1022,36574286156377732552261664),(1027,139104530301141),(1033,3579060201952221806617),(1035,8966135548799832473746),(1037,123159933567072),(1041,8855364996965891448886),(1042,73450730012249808406995078),(1043,113809252556943),(1044,299616552525258930575983132742),(1045,1094498968963571890),(1049,73450582456316567458594962),(1055,9150404794861318774800),(1065,864778000343957537),(1073,1121523314298642585),(1077,128655343943704),(1083,1589806406348177440),(1084,1040450824424702118),(1089,7600761162795520892959),(1090,1094498968963309715),(1099,1040455773166624934),(1100,1013428127618662560),(1107,8265123235304366096417),(1111,8634085138376321482785),(1117,11437499272096421175334),(1119,819735405792378934),(1121,837749804301860922),(1123,864771402066083904),(1124,8560329705972183711912),(1125,927840490828922958),(1126,9335137998014544224463),(1127,14315123807345938333762),(1129,981864992377716826),(1131,1008886590141939808),(1134,1058460275534569670),(1139,98968060395688),(1140,1135009372759752872),(1142,977399330801049742),(1145,1044962121573064870),(1146,14362001441),(1147,127008760782983),(1148,120410080534685),(1150,1094495119666118810),(1151,1121528813870399654),(1152,138554572750960),(1154,139104597401805),(1155,932325396946477086),(1160,9150404801458388541468),(1178,15704998013),(1209,128656686399566),(1214,8043744286519219970071),(1215,26296202859679909463449626),(1216,16913350842),(1217,1022632166377712273343293677590),(1222,9298167937122211668057),(1226,9334831712004035788945),(1228,8707921672962785812686),(1241,9150639029324163661929),(1248,136355146842232),(1249,596757829619378413292138127536),(1254,1139543212648317101),(1256,1094495120471548102),(1258,36574286124867380446691360),(1259,864786795631353905),(1260,12322934001327489499206),(1261,119311240405195),(1263,132505379938511),(1264,3383655),(1265,2629919),(1266,2398346975798534291481),(1267,9150621011627119288416),(1268,9150593972441799458873),(1271,34155069304946488477171729),(1272,932357836364963985),(1273,4178636939804741314811721683304474),(1274,1292568830941724704),(1275,3449209),(1276,3088705),(1277,138551350526011),(1278,3088753),(1279,138548129259536),(1280,1094503917638443206),(1281,119311441690777),(1282,1085496717980573866),(1283,187),(1285,36574286124865180886564896),(1290,1121523315976298665),(1291,8560329705974331482318),(1292,1139544861915488429),(1294,8855148803293056737310),(1295,3088695),(1296,129207314825423),(1297,139104933011692),(1298,837768498281513018),(1300,9150512907648506642489),(1301,116562259992721),(1302,41377150588621748051389470325377417416),(1303,123616834470152191827386402),(1305,864790096045736000),(1306,12987016787981636935697),(1308,14631256171),(1309,10551947470165694996494),(1311,12953501750),(1313,139102785249468),(1314,8523413693231168536710),(1315,1094503917571063974),(1316,8486466157489234174016),(1317,10551974489564368805902),(1318,837771247731761298),(1319,139104596893867),(1320,1139543212648366288),(1321,1094503917638443174),(1322,123709756276890),(1324,1139547611231568050),(1325,1139543212648317130),(1326,19647258394216945615552526),(1328,1581086),(1329,7969714099905478328377),(1330,136904768463029),(1331,3514721),(1332,2892097),(1333,3481935),(1334,1139539913509036205),(1335,119859250970654),(1338,1040449725382910154),(1339,123708950970521),(1342,8301989711202151415872),(1343,36574286084320138514333728),(1344,309519768837001462063827255318),(1345,29319808829440772280672285),(1346,16926990787607296603275286),(1347,8302021240798932779168),(1348,3449175),(1349,2810143),(1350,26599578080260235488083990),(1351,3383639),(1352,3088727),(1353,26296534923593984359268377),(1354,7896026205551691227270),(1355,10551929459065653248025),(1357,9150593984536427307062),(1358,1116998270905163831),(1359,1139547611231617208),(1360,9150566928848098377817),(1362,1085495068646342832),(1363,1094504467595583658),(1364,3383631),(1365,1058466322915647657),(1366,968388282987126926),(1367,1139547611231748312),(1368,8523328116589562314890),(1369,1139543212648366256),(1370,8301958174457740894356),(1371,1085494517078286505),(1372,2941271),(1373,9335174031209609765079),(1374,1139547611231781052),(1375,15705260218),(1376,10551929453568162258958),(1381,7600878270131204579382),(1385,9335169526511208628397),(1387,3481969),(1388,8892141388779454971934),(1389,1085496717980590253),(1390,72846304000435343800713352),(1391,3579060207452397232153),(1392,139103993151661),(1394,12987016787981905813536),(1395,1040445877024571527),(1397,65289669010057027776749704),(1398,1094498969366208720),(1399,8892141388778314014750),(1400,12987016787981905428497),(1402,1693488165703065656),(1403,13872496542762679066649),(1404,936862532081139847),(1405,1000285777286429109445917474850),(1406,26599578134329822517215302),(1407,1094498967956816050),(1408,129207784136843),(1409,1058466322848465038),(1410,72846488503903778604712080),(1411,129207784038539),(1412,931005871429744064899861381174),(1413,1139543212648317098),(1414,16979501165),(1417,98967590625448),(1418,139104396075189),(1419,139104597450987),(1422,19647258430258388293386262),(1423,123708548259985),(1425,16980476085),(1428,62870599741574576577020040),(1429,1103511116020621519),(1430,1139544856949137563),(1431,1121528814205984944),(1432,132506252411087),(1433,1058466323049865370),(1435,136905573990505),(1436,2292179711696996176202508521848911),(1437,134702188298408),(1438,12886204480),(1439,1094495120404078731),(1440,3449191),(1441,1040449725315760270),(1442,120410483581067),(1444,972895731106144403),(1445,118211594494102),(1446,8080619762471717273746),(1447,128108205899977),(1448,8855301946026721869968),(1449,1581110),(1450,123709622509772),(1451,7084401006900703273116),(1452,968389382498336903),(1453,8302007728900538982550),(1454,136904298930380),(1455,1085466478256726161),(1457,9187577558973267247304),(1460,132506252378321),(1461,136905573728361),(1462,15101141152),(1463,139104060383445),(1464,12987016787981637378080),(1465,542282724829059680311159521433),(1466,1094495120471548054),(1467,129207314784410),(1468,133605361361050),(1469,1058466322915647686),(1471,136905573990569),(1472,132506252411092),(1473,8486488679886492393677),(1474,1080982122230399088),(1475,26599578134303431016529942),(1476,9335174029561348849864),(1478,130305953980587),(1479,133605361377482),(1480,10551929440923711389721),(1481,1139544862318485692),(1482,1085466478122352670),(1483,127007620407462),(1484,1099011915513651410),(1485,16980541613),(1486,1053962723422486732),(1487,1062978719373934731),(1490,8855450584058294812829),(1491,120410617634973),(1492,71032730754029767500349595),(1493,9298276039463032750258),(1494,1121528813870252208),(1495,1544788004408262688),(1496,29319698144468883111936022),(1497,123709622419609),(1498,1020135437826175646525613670425),(1499,29319698112917294823981078),(1500,29319698112917294823981070),(1501,118211594018951),(1502,10551803340134145040406),(1504,9187577560622870356153),(1505,1094503917571219657),(1506,837756402579759239),(1507,1139539913509396685),(1508,73450914556265487358607560),(1509,129207314800794),(1510,29319698112943136233275424),(1511,16926990841650492131721238),(1512,130305752514731),(1513,6863008500583537827867),(1515,36573216146123571549315086),(1516,13577312604388730871887),(1517,26599578080272879938953242),(1518,11806479192865622130720),(1519,12987052816778052313120),(1520,9298194954326089850951),(1521,65894353330339971014918343),(1522,9150666051479267508390),(1523,846849518089030855946956030024),(1524,9298276032309361516649),(1525,8707921672960638042284),(1526,132506990280809),(1527,13208413754460270772294),(1528,10551929453568162258970),(1529,626471413208890035630539194575),(1530,5030631863957386563715866889134251),(1531,15101263953),(1532,138553096126494),(1534,123708951240857),(1535,886434588447054839993682411584),(1536,9298240006262598221958),(1538,1116991675178483832),(1540,6715326496793754263686),(1541,136903761952921),(1542,3514711),(1543,124806650757288),(1544,1013428677374058641),(1545,100949475365906288218857546),(1546,98967590600871),(1548,1099011914909573335),(1549,1094495120471548039),(1550,123615100178952994481725446),(1551,123314123386405015691821122),(1552,120410080764061),(1553,118761685926023),(1554,136903225057464),(1555,114363102478471),(1556,69823804974949733793865862),(1557,11437373169657520209951),(1558,8486430102296889712670),(1559,3813882065134531181969828853543102339344777250),(1560,1040450275608510671),(1561,71032878391039350506381512),(1564,616567590146571189319584022696),(1565,601709891971112877298493800648),(1566,1139547611231748280),(1567,8265069192108837552161),(1570,129207314825421),(1571,133605831123122),(1572,133605361377434),(1573,8855419053355559501905),(1574,136904298914000),(1575,1094495120404390089),(1576,11437373169657520111647),(1577,11806208974138932191257),(1578,1121529913046130869),(1579,12322888959833724805134),(1580,15975317252734481530905),(1582,10551893412126692425745),(1584,1040455772629491847),(1586,1121529911972389045),(1587,120410617389203),(1588,11806479192865622065184),(1589,1121528813870317752),(1590,9298276039463033012434),(1591,112736502093620529255030818),(1592,981886983147176070),(1593,20605407258874308076646580062158987298),(1594,1058470171944280203),(1595,1085494517749383337),(1596,2914887322415409610766),(1597,24181431311140196295327758),(1599,23879015370781403396653070),(1600,133605361148051),(1601,129207314800787),(1602,1058466322915647623),(1603,8634058125577939419334),(1605,1139544862251368652),(1608,9335151485171711508636),(1609,123709018054801),(1610,123708816728209),(1611,1445722007819452472),(1612,596758433233301074223644999712),(1613,1121529912375025817),(1615,9187573052624927580329),(1616,1085497267669303441),(1617,1085496716705767594),(1619,562165413741641321675455296180960576946210),(1620,14698102867),(1621,14697521179),(1622,1085496717511073962),(1623,846853145309220564801958363154),(1624,123708749643929),(1627,1292568831210225696),(1628,34156139369251542462447686),(1630,113643491624268673533354039),(1631,139104597008541),(1632,13208332681419566997542),(1634,8966135553199758000274),(1638,1396207697397170198),(1639,127008761258150),(1640,8486515704233438339277),(1641,138554573013104),(1643,123709555376335),(1644,9335137998015349260457),(1645,139104395690157),(1648,1058466322848006215),(1651,139104933011644),(1652,41210449345230768672792641907717226632),(1657,14698561611),(1659,34155991687204313848217632),(1662,105565599457344),(1663,151046518514938761147261861910),(1666,139104395567261),(1667,130306826453197),(1668,827042477460455760500823244872),(1669,16174686381),(1670,931005871798895159290219675704),(1672,128655344189494),(1674,16913416378),(1675,1139547061408858329),(1678,1085494518957547718),(1680,1040450275608436886),(1681,119859250921496),(1682,132506990485703),(1683,132506990485680),(1684,119859251167286),(1685,76171477315286115515269330),(1686,1094504467595583690),(1687,981883686357368922),(1688,1139544311555875029),(1689,1139544311555596466),(1691,9150422813660022513722),(1692,8296332496021207130562548075782162),(1693,846853145309220565352855535686),(1695,1094503917571096749),(1696,1040450275608486038),(1698,71032730817082911062605962),(1699,129207314391179),(1700,9335174031206992150696),(1701,5132066197314019215469570044534936),(1702,1085496717980950733),(1703,131957100331120),(1704,968389381894381703),(1706,827043686533867342118183862342),(1707,4103505916690493054526937070523963172245274690),(1709,284753715345052498618726211606),(1710,119860593377358),(1712,76171477315286115515252910),(1713,8670987639219748421766),(1717,12322861933837510909966),(1720,159),(1722,133053390454808),(1723,119859250855952),(1724,9297870667660967288857),(1725,8855148809893817745441),(1726,132506251952281),(1729,100949475365900790123339790),(1730,188030850195478),(1731,8265105217604838694970),(1732,217903743965704379781087436817),(1733,279798327746243231345021263889),(1734,126458468450406),(1736,126456320385126),(1737,133055940870240),(1738,131953878524016),(1740,136351925076083),(1742,9150593984536695742522),(1744,128657894359136),(1745,13208765039629923311714),(1747,183),(1750,1139544310817661106),(1751,119859653853248),(1752,711654509541597217),(1753,1040455773166362759),(1754,8486367051903113371681),(1755,58034269170230913495998497),(1756,8043645209531005018145),(1757,131956026589296),(1759,626472622208528154501192302766),(1760,74962367019223544285446278),(1761,614091105900292572028834799814),(1762,76473450479738993235148974),(1764,133605830647955),(1765,119311173255368),(1770,8302021239699354034383),(1771,193),(1772,8302021240799134081227),(1774,1094503367010066638),(1775,123709487841433),(1776,1058448728246075526),(1777,8671010166567827783815),(1780,118761685377159),(1781,16912449600),(1782,9187573055923462799541),(1784,1008911880251736097),(1785,8855364983771751915550),(1786,102266997989522),(1787,19647221536757595215470614),(1788,123159932829755),(1789,4381461043096104420541146531512456),(1790,96723215973969593341706272),(1791,2064602),(1792,12550848566),(1793,8782716688776668839248514517295126),(1795,8264961087019841667105),(1796,139104396075196),(1800,1292580927314640918),(1801,10551893412126692392977)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2404126 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x129e1ef82d90fd5 0x90c14f861b0502 0x17743d7879d07da 0x2a3c53587d51aaa) (w 0x161c5f081af0f92 0x48c2fa85a30dfa 0x150e02282510342 0x1f542ee83ed00f9)) (q (w 0x12fc211854f151e 0x1a742a180a913e2 0x13fc1be84910246 0x327c2fa847d0b66) (w 0xd0203ec981003e 0x132c480834185b6 0x1f42608aab0b0e 0x48c3be83cd046e))) (q (q (w 0x260423e85d311d2 0x2dac14f407d8bea 0x1dc03e8018879b 0x302c2cb858b0aca) (w 0x7c36483cc80ef 0x18fc379407d86ea 0x16cc27f807d13be 0x7c69686c9047e)) (q (w 0xdd425086550bd2 0x1f64c085f508fa 0x186c31f848d1a99 0x1fbc37989810bea) (w 0x6845f081af0f92 0x13fc00f86c9047e 0x17d44c0847d0b66 0x315402a45438b0e)))) (q (q (q (w 0x16642a185ed0d66 0xdd42d9801f0d92 0x15942c5877d00ee 0x17d44c08c0b08fa) (w 0x309c5a2823a8a87 0x1dc03e85d30a86 0x1644605877d08fa 0x26042fa858b0b32)) (q (w 0x1b0c29840778aca 0x2e0c1458d2d0746 0x16dc210859d09ae 0x1f624182910e3e) (w 0x214a264c6c90991 0xc145ed81d5156a 0x8400c83ed09af 0x29941b98369065a))) (q (q (w 0xa7c5f0861b0de6 0x13fc26485e90bda 0x16742db8c4502b2 0x159420d841f08fa) (w 0x1524120807d0d92 0x7c2fa898100ee 0x99c3a387f48a63 0x51421284cd0076)) (q (w 0xd542798b710bba 0x91c12486f306e6 0x1f5424686070c36 0x1f2454787570fde) (w 0x1b7c08781fd0f9a 0x1b241bf8565077e 0x1eac5f081a10b0e 0x1dc2a4824100fa))))) (q (q (q (q (w 0x14c45ae81230bea 0x7c4c084c90bd2 0xda427f83cc8077 0x17a401d802118ca) (w 0x1eac36485650992 0x1dc120807d0a62 0x152400f85f51302 0x108469f8cd08077)) (q (w 0xa4438f807d0b3a 0x6943b5407d8906 0x2d744c085f508fa 0xfb41ec84d684cf) (w 0x4040ac801907be 0x31142c68b7701de 0x260403b856516ba 0x99c306803b0bea))) (q (q (w 0x1dc2a4807d17c2 0x4062fa8981003e 0x17b45d48a150881 0x2d745bb847d0202) (w 0xec4c085f5003e 0x3b41f4830e8203 0x145435a803b0b6a 0x1524080859d0a82)) (q (w 0x6400f85f500ee 0x99e4ff88388203 0xfb41b4cadf0609 0x48c2c3837f0996) (w 0x1f423485350b26 0x17d44c080770a92 0x1de00c8101003e 0xd0434d82d711d1)))) (q (q (q (w 0x118c00c80771202 0xee01d810108d2 0x1df45c7847d0a05 0x26042fa801f0076) (w 0x39c11886b68077 0x12242af85b50fee 0x1de5c7851b1846 0x8418287eb0669)) (q (w 0xd2c0e68407020e 0x349c5c086f904ce 0x1dc3be86370252 0x7c2fa89810076) (w 0x48c38085f680fb 0x4dc5f8819f0bd6 0x7340108305169a 0x1dc3be86f90696))) (q (q (w 0x56400f89810076 0x1ef43a285f50b6a 0x11bc23684c10956 0x9c01a803b0bfe) (w 0x11f421084890462 0x7c2f686b50d8e 0x17d44c084830b0e 0x48c3dd8c128203)) (q (w 0x119424685df0fe2 0x240408081298c36 0x11bc03b877d00fa 0x68432685b50b0e) (w 0xec24185ed0bfe 0x1ad436384210d92 0x17d44c0847d003e 0x1dc094877c80fb)))))) (q (q (q (q (q (w 0x17fc0d0858708de 0x108401d84830bda 0x260423e801f0d8e 0xb543f541018bea) (w 0xdf418288e917e2 0xdfc1ef83ed058a 0x1dc3be81fd0032 0x7c2fa89810076)) (q (w 0xda41bf41298246 0x4a4010836f07d6 0x1d145448b410b9e 0x132c60987bd0f6e) (w 0x1df42ef80250246 0x5642c3846f00ee 0x120c2ff81a10b6a 0x11f436384210d92))) (q (q (w 0x7c37c85f51302 0x17ec01041cd8076 0xc140e281190216 0x173c01c8083039e) (w 0x1ef43db87451682 0x1304233845b0956 0x1dc3be86f9039a 0x16d40ac858708de)) (q (w 0x108401d84830bfe 0x260423e801f0d8e 0x36c0aa41cd8bea 0x4040e64047808e) (w 0x122411886530bd2 0x260400f86b50bda 0x349a03ec07d0bea 0x1f448086370126)))) (q (q (q (w 0x1ad436386c90842 0x17d44c0864d08fa 0x4e203ec01f0076 0x1bd2049c37f09e6) (w 0x7c03e86ab1bea 0x183c2cd407d8076 0x41c2ef82670246 0xec25584b30982)) (q (w 0x2604241858708de 0x11bc04940db8bea 0x17d44c084830b0e 0xdbc02340938246) (w 0x2402023c0bd024a 0x133426582670c1e 0x1dc3be81230126 0x120c2c3801f0076))) (q (q (w 0xc12049c5f51302 0xd145c880390392 0x116c61281d501d2 0x24c2ef85e308ce) (w 0x1df406d87bd0e8a 0x17d44c0803b00ee 0xdfc1ee8159003e 0x2f8431885348127)) (q (w 0x260401d80770efa 0x24c05ec01f0bea 0x1084364822f008e 0x10ac35886b7102e) (w 0x11f400f803b00fa 0x16d44c084830912 0x13ac13340478bea 0x31fc09180890bbe))))) (q (q (q (q (w 0x1df41bf88531026 0x5642c3846f00ee 0x1b1c0be83050692 0x17b42ff80ed0d6a) (w 0x120c2da80471b92 0x7c01d85f51302 0x1f41b7828680fb 0x384073803b07ba)) (q (w 0x3b435a86c70842 0x11f400f85b5008e 0x542049c5f51302 0x20c12285e30252) (w 0x2fc40e2860703aa 0x1edc3a28a891682 0x39c0ac80db0f7a 0x1b2432985e901c2))) (q (q (w 0x37242f685ff0342 0x1ad436384210906 0x8408c847d01da 0x11c0be83050126) (w 0xec03b877d0b6a 0x38600f85f51302 0x1f6c40984091111 0x1ef41bf807d0e8a)) (q (w 0x24c01080db01c2 0x17b436385ff0842 0x5f46e486b5060a 0x564023834901da) (w 0xec03b877d0b6a 0x2604241847d003e 0x16bc01040478bea 0x2a242aa810f0216)))) (q (q (q (w 0x1dc3be80db0f6e 0x108405e84ff0076 0x11f400f80470a2a 0xdfc2fa89810906) (w 0x68430d860480fb 0xdbc43186f9062a 0x46407f40938076 0x155408280930042)) (q (w 0x36c3db8a891682 0x145421080bd00fa 0x1dc3be804709fe 0x120c23e801f0076) (w 0x2ea4023c5f51302 0x7c28a84211302 0x13cc5b8407d8bea 0x1f44f88a610b0e))) (q (q (w 0x35344808a3504ce 0x2a3c3f787d5091a 0x204c2a784210f92 0x16cc0ac84ff0a2a) (w 0x48c2b780470b6e 0x260401d80770efa 0x186c1bf801f0bea 0x125c53587a280fb)) (q (w 0x2ce457e87c90486 0x16cc27f854f053e 0x24045bd85870996 0x18dc22f84650342) (w 0x1a7430d807d0c62 0x15bc02385a30dfa 0xec03b877d0246 0xdfc00f85f51302))))))) (q (q (q (q (q (q (w 0x21f4380889280fb 0x1db430789c88127 0x177401d858716e2 0x2f4012828a817b) (w 0x17342ee812b0982 0x5fc3ea809303da 0x153c1828a8f02e2 0x174c0ac84ff1026)) (q (w 0x15bc02385b70b66 0x260401d80770efa 0x1082012c01f0bea 0x1a4c378866b0d8e) (w 0x7c26084cb1202 0x2eba05ec03b1302 0x13fc049854f03da 0xc142db85b302e2))) (q (q (w 0x24e2b785f515be 0x174c613822d0745 0x2f42c38c33168a 0x1f401280930982) (w 0xec03b877d0246 0x11c00f85f51302 0x5042aa402586fe 0x2a244eb80b70a9e)) (q (w 0x1edc1f682090e96 0x27bc0d483050f7a 0x24041338587020e 0x14545c084eb0316) (w 0x13040ea815909fe 0x177c2f185b70b66 0xec03b877d004a 0x11c00f85f51302)))) (q (q (q (w 0x1324308402586fe 0x1df41fb8be10bda 0x17d44c0803b00ee 0x1f62118047003e) (w 0x2ea430c825b0459 0x18ac1d187771602 0xc12049c5ed1402 0x20c05381f71772)) (q (w 0x277c60084c11456 0x17fc1088b7b097e 0x174c0ac85150126 0x108c02385b70b66) (w 0x9403e81230ade 0x260401d80770efa 0x961bf801f0bea 0x277c03ec3591801))) (q (q (w 0x17fc1088b7b097e 0x16cc2e985150126 0xec03b84230b6e 0x11c00f85f51302) (w 0x12fc25c807c814f 0x434516407d9302 0x1f460084370062 0x260401d80770422)) (q (w 0x174c2db85b30a2a 0x1f600f80470bea 0x2aac05bc23b11d1 0x1f44ef866d184e) (w 0x16dc01d80770422 0x11c2d985150ba6 0x1f64c085f5003e 0xe8c049804d1561))))) (q (q (q (q (w 0x260400f807d0bda 0x11c2fa85d30b6e 0x1b2419386b280fb 0xac01a815311d2) (w 0x1f1c116871b142a 0x34fc1d180931602 0xec4c0801f0bda 0x17d42e985b7004a)) (q (w 0x1f9c33f402b808e 0x1954049c2a50e36 0xec03b84470836 0x11c2d980251302) (w 0xac03e85f5003e 0x18fc36486f6817b 0x36e01d801f11d2 0xe609080a50071))) (q (q (w 0x20c0448b2904cd 0x414048815481c3 0xc140c380e10cc2 0x36c12880450072) (w 0x106c2508d4d094a 0x1f1c15280930e36 0x1dc3be80bd0caa 0x9400f89810076)) (q (w 0x16dc0ac85d3014e 0x17d402385b309fe 0xe6015807d0b0e 0x16cc354803b0de9) (w 0x11600f85f5008e 0xe402281a50e35 0x53a01cc0251302 0x18d2048c03f0402)))) (q (q (q (w 0x24e25584950822 0x15ac2b384cd0bb6 0x99c101812303de 0xc140b881030122) (w 0x153c2aa81050232 0x1bf43dd8c0d14ce 0x1dc3be85a3077e 0x16dc05389810076)) (q (w 0x16cc28a84ff0ba6 0x161c2fa801f008e 0x841bd837500fa 0x123203ec02506de) (w 0x11403e87f1166e 0x16cc35480a70076 0x197400f85f5008e 0xe602389810072))) (q (q (w 0xe411b8239016d 0xe602385f50ba6 0x9401d8c9b003d 0x1bc32e898080fb) (w 0x17d402385b70072 0x643c982c48123 0x244022836f04c2 0x944c0807d001e)) (q (w 0x1a403780070056 0x11c2fa85b70072 0x19743548b7e804b 0x16cc01c806f004a) (w 0x17d44c0803b0b6e 0x25ca012c047003e 0x186c31980f917e6 0x128461e8d4f00ea)))))) (q (q (q (q (q (w 0x302c1be85d51b42 0x197c2cc85910b2e 0x2dfc55d85651446 0xd8400180f311ce) (w 0x7c01286c5157e 0x16dc3af85e48057 0x127c2508d4b07ba 0x18cc5c485ef0672)) (q (w 0x288c61e84690c72 0x239c5bf8abb19ce 0x2afc1b0800301e6 0xac00f80250d8a) (w 0x29341a483d68057 0x239c015837906da 0xd8455f800301e6 0xae012801f19ce))) (q (q (w 0x1f3442a8c591151 0x13fc2a88b87049e 0x16cc064831702b2 0x67201cc8f90b6e) (w 0x36bc69181f91bf2 0x1e4414a8a588077 0xec54983fb05ea 0x348c6948daf021e)) (q (w 0xf5c191864d0072 0xd841aa837906da 0x159411f8ce70752 0x140c3be8b5d1816) (w 0x288c015866f16fe 0xe6012801f0d8a 0x36bc01d835b1639 0x34a400c810f07be)))) (q (q (q (w 0xbd43be8ce70752 0x14ec2d98d2314b2 0x193461e84690842 0x140c5ae80391a96) (w 0xac3378b7f1816 0x9400f86c51446 0xd4c18940399b4e 0xe46a4832b14ca)) (q (w 0x288c673802b0cd2 0x7e00f802506c2 0x1b340798dcb0d69 0x239c6078afe804b) (w 0x2b2c23f4025804a 0x30b42a8854f0ef2 0x1c344cd402b8a9e 0xee00f893b0073))) (q (q (w 0x3c005801118e1 0x460bd8a54801f 0x2d5427584f50195 0x2262022cc951132) (w 0x1160228c9509ca 0x254a023c7071139 0x1d64a7894b010e 0x1f60aa832d029d)) (q (w 0x21f2009c0131195 0x1c94496816102c6 0x2463628b7e810f 0x21c2053c5731769) (w 0x18ea05bc95318a6 0x2fba05ec669100e 0x79441b40cb9682 0x79442140db9216))))) (q (q (q (q (w 0x2f4c48940e1928a 0x3fe16d8cd881d3 0x40645881db1119 0x2d52081c3f90d11) (w 0x8944a04107813a 0x4860048824821f 0x2a7c048832b1a91 0x17b46e4409199ce)) (q (w 0x14442bf855e824b 0x4ae33186648253 0x4e638f82910841 0x24920a0c4570a6d) (w 0x29400c4161940e 0x641f28dae814b 0x15944e8894282c7 0x1d8c5358bb918ae))) (q (q (w 0x146c5dd417b8382 0x133404c883a833b 0x29444f808302f6 0x291c0b189411296) (w 0x5ee1ac802f0062 0x307c23b84d3035d 0x7c31041a18f66 0x315c3db8a89035e)) (q (w 0x10a40b481a10986 0x2e448583e3124a 0x32a4462893f1292 0x1914041817b02b2) (w 0x168c052889f002a 0x29244a0894b1286 0xc45238163033a 0x31fa0bdc359005e)))) (q (q (q (w 0x6862da815919e6 0x20c26381a589fe 0x6a60ce8943113e 0x292444f80830349) (w 0x58c1ac8941033a 0xbc0188a47014a 0x227c04181a0834b 0x83c26085e48343)) (q (w 0x16dc42e8c57178a 0x1d8c237810b14d6 0x227c0e08c7f0cc2 0x1edc06589528393) (w 0x11bc12184b3003e 0x56421485b70fd2 0x24fc5c0894f0392 0x227c4a58015118a))) (q (q (w 0x68428a89251286 0x69405c890b07c6 0x5ec4a381a90aca 0x20c1ac89411492) (w 0x29444f86450d3a 0x291c0b1819d1286 0x71205cc02f0062 0x1f243a28a6b0936)) (q (w 0x27ea065c5530f9a 0x13fc41486b9120a 0x31144a98925129e 0x2ecc2cb83e308e2) (w 0x46442e890b0b1e 0x178c2b280cb0216 0x227c1fb89411492 0x754523894b1286)))))))) (q (q (q (q (q (q (q (w 0x32c04c87ea8197 0x2940b1819d0172 0xbe041802f0062 0x16d40348175118d) (w 0x351c4634031805e 0xc601780310a42 0x16d2036c06d0b6d 0xbc03688c70a42)) (q (w 0x31fc23785d280db 0x214c6228cb0814b 0x292405281d51be2 0x152444f80831282) (w 0x148451088c70bfa 0x1b40ac8069118e 0xc659e802f0062 0x2a9c519867113f5))) (q (q (w 0xc3415f8253124a 0x1adc52280af0652 0x14840928b331732 0x252c2f68b07118e) (w 0x2cf401785490062 0x231c0928c488063 0x250c01785ed160e 0x2884225406d8062)) (q (w 0xbc03488c701ce 0x1b401889430a36 0xbe01889431892 0x22c2018c3610121) (w 0x1a64a7884b03ca 0x1342036c0db1135 0x20b2048c83b050a 0x2440f081e5050a)))) (q (q (q (w 0x29624384e08123 0x2be26f8bc30841 0x313c28d87ed0b65 0x32e28a8a208173) (w 0x36e43881e11169 0x370a0b1c02d15f1 0x2a3c2a7417b93be 0x121c03586588343)) (q (w 0x69611f8b5080d7 0x190a0d4c2d119ed 0x58a0e4c46b04fe 0x1e6c38e41cd89ce) (w 0x22d20e7c7cd151e 0x303c47f41ed9ae2 0xad414941f7982a 0x11ec335866d0d32))) (q (q (w 0x1120fec4d91946 0xf9401440458426 0x8062b685cc8053 0x512104c04d1a89) (w 0xf1c66d40b38166 0x109c2b685528423 0xa60148902844b 0x285a0d9c5730365)) (q (w 0x11da11bc2a90c56 0x1eb42188d090002 0x355c46786350ede 0x176c5ef85750b96) (w 0x2aa456b8a670bba 0x132c3c887970f32 0x8e63e18cae8003 0x8ee1ee83e911dd))))) (q (q (q (q (w 0x1d22127c1df1c25 0x2b8432c806b0582 0x1bfc439866f0e52 0x12ec2ab8c4510ca) (w 0x21845aa847b11ba 0x113c6ec8b8e84a3 0x62c128827310c2 0x348a128c57b10c2)) (q (w 0x160461d801907ca 0x4ca129c2510952 0x15ec2c0825309de 0xbbc55341338b06) (w 0x37f442e42538cd6 0x75416383e30816 0x31a416e885c84c3 0x207c3cd826110b6))) (q (q (w 0x13bc43986bb0dc2 0x1d940ea82530052 0x160c43885810aca 0x1a64163809d0c36) (w 0x15ec5b48b550cd6 0x155c695409d8266 0x160c38880e5053a 0x274099857b0b02)) (q (w 0x21741cb8a7e813b 0x17941f483df03aa 0x145c24083950526 0x195455383a91332) (w 0x1ca416685ed0d72 0x21cc27789050cde 0x4cc2bd8565013a 0x160c43882510952)))) (q (q (q (w 0x215a04ec58116aa 0x27604e886b07ca 0x39637183f50d15 0x27443580771a45) (w 0x1eaa04eca071aea 0xa2099c5ed1a9a 0x16fc4674251948e 0xc8c01442538b7a)) (q (w 0xa1e415802884c3 0x243a148c0af00ed 0x25e214ac8370112 0x16d214fc84f0112) (w 0x3cc18780ed01e2 0x178a078cabf0006 0x272040c2210102 0x1adc014409d8212))) (q (q (w 0xad61e882f28553 0x360a04ec09d05d1 0x85400842c18112 0x486090802885bb) (w 0xba642981990135 0x9f40ab42ef9be2 0x25020e4c1c90c86 0x13ac2f2427d9106)) (q (w 0x20c40f0882c85e7 0x7d40f28854861b 0xb9c5e441f5861a 0x26cc4de430d8bda) (w 0xc565ff894e8627 0xa2191caa70051 0xc1c01443298a36 0xcb63668028860f)))))) (q (q (q (q (q (w 0xa219cc6b30051 0x1ad401443418d62 0xd2e2f68028868b 0x17ca1a9c69d0db1) (w 0x1aa401443598d3a 0xdb6365802886d3 0xa21b7c5110051 0x146401443738a2a)) (q (w 0xde634e852686eb 0xa21bdc5210051 0x1ab4014437d8a3e 0xf363638028877f) (w 0x17c21ecc69d0fc9 0x2de401443dd8d3a 0xfd6636802887d7 0xa2032c0650051))) (q (q (w 0x201c01443f79446 0x33e067802887f3 0xa2203cd2b0051 0x280401444099a62) (w 0x10c63da80288817 0xa221bcd610051 0x34b40144441988e 0x6060c08028888f)) (q (w 0x345a225c69d09dd 0xa7401444678d3a 0x11362268028853b 0xa2234c4df0051) (w 0x20cc01443498692 0x11b63bb802888d7 0xa2238c8fd0051 0x2bb4014447f9782)))) (q (q (q (w 0x12365d580288903 0xa224bcbc90051 0x3064014449b9836 0x12e634e86d6894b) (w 0xa2261cabd0051 0x34cc014434f869e 0x132640b8028898f 0xa2268cb3f0051)) (q (w 0x313c01444d39892 0x137e662802889af 0xa213cc2790051 0x320401443a38746) (w 0x13be5cc802889cf 0xa2279c69d1a29 0x1a741e545119876 0x145634e8d928797))) (q (q (w 0xa2185c30b0051 0x36b40144519910a 0x147e34e8dbe8a37 0xa2290c69d0cc5) (w 0x372401445279b82 0x14d66ee80288a63 0xa22a1cb8f0051 0x154014456b9bda)) (q (w 0x15be61c802880ab 0xa22c0caaf0051 0xe84014458394a6 0x14634e80508743) (w 0xa2139c69d04e5 0x1a740b9442b8856 0xd861b0802882e7 0xa203bc0770051))))) (q (q (q (q (w 0xf6c01440bd817a 0x13a634e84e887b7 0xa2020c69d0081 0x93401445698ad2) (w 0x960128028849b 0xa2141c2830051 0x2bc0144125824a 0xbe0178028815f)) (q (w 0xa2018c0310051 0x4a4014458796ea 0x2e605c80288253 0x4aa065c0cb0051) (w 0x674014412b8d3a 0x4ce0998028833b 0xa2148c2910051 0xc3401441d183a2))) (q (q (w 0xc3641f883a8053 0x1636694835d0075 0x163e4c7856d1335 0x636399818d0361) (w 0x13a20d8c4cb1799 0x28fc4854591940e 0x165e20d85a08b27 0x29522ccca071211)) (q (w 0x13da0b8c1ff02e2 0x108403b857b0cca 0x135c194849d173a 0x381c2c9449d8a86) (w 0x78c0fc862289af 0x7ac0eb862289ef 0x66426b41d790f6 0x75c42c41eb89b6)))) (q (q (q (w 0x5c469441d783d6 0x242c0fc891507ce 0x75c0f5885907c2 0x245415a890a83f3) (w 0x7e444d81e303c2 0x7540f5885903ae 0x75c5a9806c83af 0x76c2c441d789b6)) (q (w 0x7e643d8b531216 0x28fc0f584db00d9 0x242c0f0858880db 0x244a0f5c06d10b2) (w 0x7ac01086ff05ba 0x75e0fc81d71246 0x21640eb84f71229 0x1bfc491406d80da))) (q (q (w 0x2ec5d38cbf1226 0x1140a487f908c6 0x75e3c284eb0a76 0xe5c1fd89f91611) (w 0xea41e884691216 0x75c0108283019e 0x1b427a84eb123a 0x1140a487f9078a)) (q (w 0x84c2f287850b22 0x178c5b680ba819f 0x52638685988177 0x8541e880bb0e4d) (w 0x13fc069889a8177 0x3c42418a2111f2 0x248405d890b072e 0x524489805b10b2))))))) (q (q (q (q (q (q (w 0xf0c1a640bb8042 0xe5c00881ff062e 0xb7427f84831216 0x244c05d8ba71842) (w 0x1b402d83c50292 0x376466b40119242 0x2ee5d38c210a1e 0x13a407882cd00ed)) (q (w 0x4600880bb0042 0x4405dce011a51 0x1b4314889a8023 0x2242c4414980b6) (w 0x246462280ae83af 0x5245eb842709fe 0x226c2c8856500b6 0x7ae23e85428293))) (q (q (w 0x5262c8814916aa 0x16441948ba71a21 0x106c27f8b9c83f3 0x7e402d859f17ae) (w 0x248442c81490a6a 0x5c444d8591121e 0x4406788370176 0x243c067883703ae)) (q (w 0x83c53b40bb8022 0x4600f80110293 0x34420b8c2150569 0x1c8c3e78369178e) (w 0x130438684a11226 0x178c2f280bb1766 0x1644487890900da 0x100449180cf052a)))) (q (q (q (w 0x7c26d889b0022 0xc5c2d28e1283af 0x15240eb820f10b2 0x20dc487892100da) (w 0x136c44d8011019e 0x100449181711216 0x382448e41d7803e 0xfec6fe83a905a2)) (q (w 0x1c243ae891b0f22 0x177c24e89131476 0x242403680bb072e 0x440678295106e) (w 0x5c448584db1136 0x7c20089230b22 0x377a008c1d700b6 0x75c02d8011041e))) (q (q (w 0x2ee1f288c88023 0x2afa067ce010021 0x1ca410882a11616 0xaa419681b511ce) (w 0x6d61538ad282e3 0x196a0ebc6770e52 0x150c4e08da1074e 0x2da43f6861b03de)) (q (w 0x1a5426089df09da 0x75c1918d270fa2 0xf3c15382a10d72 0x1ca468282111736) (w 0x75e1b0867707f2 0x12e20f7c211003d 0x6d60eb81ef036a 0x75404083ed1be1))))) (q (q (q (q (w 0x7fe13981d683f3 0x2b040a983970465 0x14c5e28a9500b6 0x16d42ae828d0106) (w 0xe040fc83ed058a 0xf2c11e83370482 0x1f441ea83c70752 0x195c30586090256)) (q (w 0x151435c86950542 0x349c29084210a7a 0x7fc0da8677162e 0x75c0f784b9054e) (w 0x54e02880538032 0xf541e78d7105dd 0x349468e41b599b6 0x7be1e78cda83af))) (q (q (w 0x24bc6c38a831139 0xcdc02d887d125a 0x7fe1ae87fc83f3 0x2afc6d78ab30c36) (w 0x7bc0da80530076 0x2fb2108cd0b070e 0x281c49d81ff1a16 0x58410881b50cee)) (q (w 0x7a0b0c21103de 0x19dc0b084c3078e 0xc8c55f416182a6 0xa9c56983c7149e) (w 0x1ae40298677011e 0xf1c00f815302c2 0x23e0b086b9011e 0x19dc04783a90e51)))) (q (q (q (w 0xcc401f8156811f 0x58622e887882a7 0x2a41628bd1097d 0x329c29781ae836b) (w 0x134a0f7ca8f0996 0x1292108c46b0a62 0x85610882870742 0x2e7457384c1176d)) (q (w 0x8ce2da81590696 0x130426586411239 0x193448a8503179a 0x243c2f7851108fa) (w 0x2d64211843b088a 0x854194806d0ac6 0x126c2b2854308de 0x247433280208483))) (q (q (w 0x120c23e890f16e2 0x245424d85650a86 0x1f540048b4d019e 0x4bc44d81bf0eba) (w 0x904082806d1c02 0xa0e19485b502b2 0x243c1d28b711239 0x8cc5738d070b2e)) (q (w 0x2edc26082830bde 0x33c3ae89150faa 0x4bc44d8b4d037e 0x38041208105024e) (w 0x240ce849b0aca 0x16d40ac821500da 0x11f4688412f8652 0xd1422e85410842)))))) (q (q (q (q (q (w 0x39c07685630b0e 0x1c409788bf09ce 0x4be19485430b6a 0x66443d8d8b106d) (w 0x2a6a0cec06d019e 0x22f42828215803e 0x4bc02d806d121a 0x8ce26585d11212)) (q (w 0x9843ea8a9b0341 0x1254236850d15ca 0x1f0c23b8491082e 0x34e4237805d0f66) (w 0x243445e89d90962 0x4bc02d85a300da 0x132c34085d10c8a 0x8545b8405d8696))) (q (q (w 0x246402e8aa90faa 0x1744097806d0466 0x31ac138842e80bb 0x6862b588ff046e) (w 0x22c69d8a8b0381 0x233c214873b0f7e 0x85608981170f4e 0x1714210824b1245)) (q (w 0x126426082150a52 0x245c1558bdf0bba 0x168c036890d117a 0xd2c6a6812f00b6) (w 0xfe40eb8420842b 0x75e1a58d4d0cd2 0xfd430d841d092d 0x13bc35c81d70dc2)))) (q (q (q (w 0x2a3c4fb854f09fe 0x2a6c10a87d50fb2 0xd2c09981a11242 0x1744254812f00b6) (w 0x6be29681ae8343 0x23aa10ac66907ed 0x133414c883705be 0x85454d85050982)) (q (w 0x24740d089190042 0x243445e85d100ba 0x16c089890900da 0x2b4c0cd405d825e) (w 0x19a439481d7042a 0x66c38089228337 0xa54485816f058e 0x35f40cc821b106e))) (q (q (w 0x4bc0db83170952 0x5be48480cf10f6 0x24540b7819d1239 0x6dc18b890900ba) (w 0x1f04396405d825e 0x1ae4277833906f6 0x132c07c865b0cbe 0x248414e8191122a)) (q (w 0x1b448e802104f2 0xd2c2a581b7062e 0x109c48c840b0c36 0x174211812f00b6) (w 0x2456d825e80db 0x110427784c91676 0x3534316842106e6 0x944205827500da))))) (q (q (q (q (w 0x108c21389190696 0x26097805b00ba 0x31ac058832f03ed 0xfea02ec2db05ae) (w 0xecc4aa406d86ba 0x29a415540b18792 0x130434240f980da 0x6466db88d682df)) (q (w 0x66e2a88a910dcd 0x30420cec48f097d 0x26344e741a189ca 0xc1df8c8a83ef) (w 0x85c1b989df05e2 0xb401a8b0302c6 0x8566d380eb0276 0x2c605883c91249))) (q (q (w 0xd458182730429 0x369c075813b005a 0xea414d8102842b 0x1c8c3938b630cbe) (w 0x22c444f838517f2 0x83c503868e8207 0x1d1408285e303aa 0xffc503858c8437)) (q (w 0x1e6c10d894501c2 0x192070c6891016 0x334c6dd872307ca 0x197c3918dfe80cb) (w 0x17d2032c06501c2 0x641f281b50e46 0xd40198065058e 0x40c0b184c117fa)))) (q (q (q (w 0x9445fe81630982 0x12fc20f848f0066 0x4ec01a802d000e 0xde4291841d0a7a) (w 0x4dc10a80eb0a0e 0x13f40b140659b4e 0x10746d3813b00ca 0x3ac10a8523083e)) (q (w 0x14f458b8dfe80cb 0x3ac10a80650a46 0xd4003819c80cb 0x369c09d8065005a) (w 0x3ac10a8523083e 0x3865038a6e80cb 0x15b4081c57d0aa1 0x82c1e08062833b))) (q (q (w 0x34a46ce81f90206 0x4143868a070076 0x148c29f805b09fe 0x130409b80650342) (w 0xde401887111b4e 0x38407582150a0e 0x8546d3813b02c6 0x28640a9406381d6)) (q (w 0x6744a24153840a 0x206a0cec99b131e 0x54c0ce8063140e 0x14f429f81050062) (w 0x148c20f848f01c2 0xb401a84bf000e 0x1940d081630982 0x8542838379026e))))))))) (q (q (q (q (q (q (q (q (w 0x369c075813b00b6 0x1bfc4d4403189fe 0x82c0ab4063931e 0x66c2e183551126) (w 0x1bfc5f489cf03ee 0x814531819a82a7 0x266c0ce856d0c3a 0x16c08281531326)) (q (w 0xc45b1806319a6 0x1304247825101c2 0x1c27f8163097e 0xb401380350066) (w 0x14fc20f841d06f2 0x6840e685230a7a 0x4dc10a80650a0e 0xc66d380eb0276))) (q (q (w 0x3ac51588270979 0xd6018836f0ab6 0x234c1f2870d1185 0x49c00c80eb0146) (w 0x281c46140638062 0x12fc24388d30e1a 0x156c075812700c6 0x193439140638062)) (q (w 0x74c5c2406586d2 0xb1c6918d770076 0x38632b82c50cbe 0x2c4c263832503a1) (w 0x3845e882b30502 0xf7c1c1806514da 0xdbc3eb89df0b02 0x9c01a881b0bea)))) (q (q (q (w 0x108423284bf0066 0xdbc2ad802d042e 0xf9401885590fae 0x369c03181350032) (w 0x29400c402781d6 0x9e02880268067 0xcc11682310cb9 0x9c5818483005a)) (q (w 0x9e018855b01d6 0xca2019c3e5124d 0x113c013803104e6 0x1fdc0014027804e) (w 0x375425e4035805a 0x156c01a850100c7 0x230a01ac0270062 0x86438680ad07ca))) (q (q (w 0x2dec46e88d31132 0x369c09a80310ab6 0x3ac0138035005a 0x19425b865c80cb) (w 0x3ac016822d0462 0x1441b7402d806a 0x2c0c01384bd0316 0xd4018855b005a)) (q (w 0x28c031844e805b 0x9c0168019014a 0x9e6b880310ab6 0xc4c080f3061d) (w 0x76c08c8df6805b 0x50c0a081448063 0x2b6414c40358932 0x22dc2608a1d162a))))) (q (q (q (q (w 0x18e2b682010bba 0x1964ac81191b09 0x9e61880271a81 0x1914052c3e506ed) (w 0xfb445040ad8032 0x2a5c1c48c2a81c3 0xfea075c35b18a6 0x25740f48bf10712)) (q (w 0xc46158881050a 0x3ae49f80eb10be 0x11e409ac70d12b5 0x4de0138a0309b2) (w 0x1f343a28bbd0065 0x324a0a0c1190eb2 0x1594059415389ea 0x24fc2ef804906b6))) (q (q (w 0x29ac25684c107be 0x93c3b087630ea6 0x54c41e808903be 0x103c142885f013a) (w 0x57c63c40498822 0x2240ec83e5124e 0x25640ac82fa8167 0x1bfc0a089e512b6)) (q (w 0x25a449f885f077a 0x75410e82190686 0x1794650869b0532 0x2cc41e84f505be) (w 0x2b44b080491102 0x1ae435d84ee8093 0xd0c4b481ff0a1e 0x1a6414c89670c36)))) (q (q (q (w 0x2b44b08bad0d36 0x13b42878b7282a7 0xebc4f2885f02a6 0x7740db83df127e) (w 0xf94493815f05be 0xf9449381351102 0x2cc41e804912ba 0x7740a089591102)) (q (w 0x2ce024895d1102 0x249a0a0c3df127d 0x13e20a9c3e50e02 0xadc02e850b02c2) (w 0x2cbc1d282df0566 0xea4704405d8cd2 0x4f40ff415780da 0x1a54704861b0752))) (q (q (w 0x104191413d8cd2 0x1744b3813d0566 0x25a433483df127e 0x2b44b083e502a6) (w 0x17605980490952 0x257402e81e90281 0x31ac4b340498092 0x1e24075835506ba)) (q (w 0x1d643e6879b0e8a 0x24fc01389590232 0xd2c01e80ae80bb 0xe1c02e80410167) (w 0x1244ab80ad12c2 0x4dc4ac40ad8066 0x27942b2885f17b6 0x249c0af805d075e)))))) (q (q (q (q (q (w 0x2b444081db07ca 0x1244ab840f127e 0x3534148404987be 0x124478405d8696) (w 0x2b61f688f08093 0x119a024c0491142 0x9c3348665063e 0x4de1948a2081d7)) (q (w 0x2f2c493860312b5 0x4640df815907ca 0xa2c06589de82c3 0xf94493870d12b6) (w 0x79c110895c82c7 0x7540b1809f107a 0x36143e6874502c2 0x25641f688a10232))) (q (q (w 0x186c17c883c82c3 0x12ac30080890982 0x1f2453587ef0966 0x104420781191b0a) (w 0x1244af8959082a 0x2acc0a9896882c7 0x255c0b180e082a7 0x277c05c40e182c2)) (q (w 0xfe452882df16d2 0x25a44ad81530cd2 0xf9449387010e1a 0x58630d815381c2) (w 0x259a0b1c70d124d 0x2054373819d803e 0x18042dc89e10aca 0x256c194813702a6)))) (q (q (q (w 0x3841f2816102c6 0x1244af8415081e 0x249a019c0330e0e 0xcc47840498e0e) (w 0x3861f288f08067 0xcc0a0835d0339 0x23c405288f101c2 0x217c101895c8067)) (q (w 0x6cc2b2856d1142 0x104c207854f00ca 0x4dc09a414192b2 0x4d647883e5124e) (w 0x4d609a80e106ed 0x259c5f78ab90281 0x258c20a840f003e 0xf9400f41538066))) (q (q (w 0x1f243f78bef12ce 0x4d405688a100ca 0x257c4788415081e 0x122032c03312c6) (w 0x196032804981c2 0x2b66228b5500ed 0xca43dd89d912ba 0x256c5f781530fe2)) (q (w 0xddc00f870d12ce 0x104420789270e0e 0xcc4b1895f082a 0x23c41f2806512ae) (w 0x12ac5fb895c80cb 0x386208840f13b2 0x1e3c092837b1665 0x29ac070895718c2))))) (q (q (q (q (w 0x2f1c0a080af0f92 0x256c4b4821118ea 0x7c386870112ce 0xcdc1a583e5124e) (w 0x294478803312c6 0xce47880650092 0x1261a583e50421 0x23c401983e91219)) (q (w 0x19605981328067 0x120402a82e70539 0x102c1a5841d0882 0x94412d801880ab) (w 0x38658a8c14814b 0x1ee40578b4f0841 0x9441f282bd069e 0x2941a5825f0816))) (q (q (w 0x11841ba842a8267 0x122c25e818b05ce 0x148a09ac2750456 0x4d400684c900aa) (w 0xaf416183a30f72 0x97c205825107ca 0x369c09980a50696 0x108422d85de80ab)) (q (w 0xd2c3dc80af014b 0x11fc37a413380aa 0x4cc3dc80af079a 0x121c24b41358696) (w 0x2f9432180370456 0xde1a5867f047a 0x2cc424580070891 0xc8c1ba836f006e)))) (q (q (q (w 0x1543dc80af0746 0x4d41a58133083a 0x18bc32584368283 0x4cc2208a051676) (w 0x4d40a0834b0682 0xd4405d84c882a7 0x8f42af8be50c86 0xc8c0a9867f006e)) (q (w 0x1543dc80af0746 0xd2c0998441083a 0x120205dc141026a 0x2ec006848b096a) (w 0x4cc02a87b90746 0x2e941eb40bb8696 0x178c2028393096a 0xdb439380f30bbe))) (q (q (w 0x110405d8b0b0ce2 0xe8c3dc80af0266 0x2ee02a834b0646 0x1e1410e836d1921) (w 0x3cc22d84fb0842 0x72a079c5df0bc6 0x13bc1ba822d051e 0x110c21a842106da)) (q (w 0x19a405d839f01e6 0x3ce02a866f015e 0x2bc07984410149 0x29602a834b0cde) (w 0x2f8a079c18b1331 0x106c2ef81338aae 0x2941fc80f30f8a 0x108209ac34b00aa))))))) (q (q (q (q (q (q (w 0x36ba0a0c43508f6 0x54e0e1829f14fe 0x27dc3c886e9016d 0x2740a987610eba) (w 0x84c1cb861b04b2 0x192c1f68011009e 0x15940ea83d707d2 0xea41ca84050156)) (q (w 0x179415486b91676 0xfdc2ef85171646 0x1f1409a89050e52 0x111c03980f30282) (w 0x1541a580a507f2 0x1bac24b40118176 0x4cc1a08407189a 0x177c00880550696))) (q (q (w 0x5043e2841b009f 0x111c02a834b01e6 0x1f1425a85de814b 0x111c052841f089a) (w 0x1202052c0550696 0xe7c1a740ab8696 0x11b459880ab0052 0x107420f844d0882)) (q (w 0x29432880110696 0x128402740298176 0x13e01480a50842 0x137c1f1800d0525) (w 0x9bc1588b3b1192 0x10e42368aa50302 0xd2c20d8ccf08be 0xa94328801100aa)))) (q (q (q (w 0x2ae01480bb014a 0x13c08682bf0031 0x2ec05286510156 0x18cc36e40b78052) (w 0x15bc5f240f3847e 0x2dc0c0861301e6 0x1084027803d087e 0x29415280290156)) (q (w 0xd2c02a80bb0022 0xa639d82388023 0xf6045816b0381 0x1caa027c4ed0d31) (w 0x32dc0df40558a82 0x2ae4fa81c0814b 0x1b9c37286bf03e5 0x16dc2e98186816f))) (q (q (w 0x2d3428784ea8177 0x3ce00682cd0bbe 0x227a099c37d0459 0x7d442e883b03be) (w 0x7ec43b8af0826b 0x16fc2de87ca8283 0xd2c24641538066 0x26a4022885082c3)) (q (w 0x22dc6bc81e303be 0x2b619480ac82c7 0xd2c2c18af50671 0xcfc17a82450006) (w 0x60639f89f7067a 0x111411780710b65 0xca4269856301da 0x2ba038c44f0006))))) (q (q (q (q (w 0x6761a58587178e 0x68621080af1a41 0x4ce2af869f0265 0x192c13f86ef0299) (w 0x6c45f588e703aa 0x108c0b88dbb17ea 0x206c6ae830701c6 0xc2c154856309de)) (q (w 0x11bc20d837d049a 0x1cc09985970aca 0x111c23d83f70f72 0x6840ce80110cde) (w 0x38e038834b0812 0x94431789cd01c1 0x8b4222840b053a 0x111c03983f701c6))) (q (q (w 0x68420d866f0f72 0x1c6038834b0812 0x1ce1a58db30031 0x684070c36f0abd) (w 0x83414340e3815e 0x3782099c4d109a6 0x4cc03885f5049a 0xd2c03980e30f72)) (q (w 0x38e2d585d880e3 0x88c1148cc111b1 0x5362b685dc8267 0x2520b8cb15044d) (w 0x10fc31340959456 0x60e0c18d94833b 0xa1c0908a210bdd 0x68607780ed01ce)))) (q (q (q (w 0x11d4045808d0051 0xc5448a2112ea 0x261c08c8bf10ec2 0x168c46f80d10342) (w 0x22c407780ed02b2 0x60c6d3891d02fa 0xcd44ba40298066 0x288409041a19442)) (q (w 0xa400181a1130e 0x22c407780ed01ce 0x369c48e89b502fa 0x66442540298306) (w 0x35ec0ee81d91346 0x5f4014888d1162 0x494001402982ea 0x16d401480ed0306))) (q (q (w 0x641f28d9506f6 0x1b44f18ac08053 0x170418d815281cf 0x27dc3ea86e50bb2) (w 0x25fc3b0875d08a2 0x4645f88bdb176e 0xc6c22a815281db 0x1b9437385d90b82)) (q (w 0x1d843ae89f70faa 0x3be0df8bb7179e 0x1ce2002c0330009 0xcc6ab41218066) (w 0x5d601988ce82a7 0x1cba0bec0330f4d 0xcc21441838066 0x6c60198c1c8343)))))) (q (q (q (q (q (w 0x9a20d9c033185d 0xcc2fc41b58066 0x72e01985c68387 0x329a06cc03301b1) (w 0xcc29b41cd8066 0x74e019850483a3 0x20ecc0330819 0xcc12940018066)) (q (w 0x77e01981ee83bb 0x1762019c0330069 0x1d4c3ea8143032e 0x27943ed87610eba) (w 0xd60f4835b0212 0xa5a0cbc3870ef9 0x63c08841e787ca 0x21e0db80868223))) (q (q (w 0x2463f580910135 0xf941ee804d05c5 0x150c05184851686 0x38445f8409b890a) (w 0x2a34454418f8232 0x340c2802c83df 0x2ec40f741f39b4e 0x30c0a88317098a)) (q (w 0x14fc19581a50606 0x19fc2d987271922 0x2cac34887930de2 0x128408682c50272) (w 0x19641d186090b76 0xf7c17781f3009a 0x12ec26084e10846 0x1214051873100b6)))) (q (q (q (w 0x6140bc806f02b2 0x1c006817f0276 0x12142db809b1b4e 0x320c6b1400d8032) (w 0x174c0068231001a 0xbfc0c18174809b 0x37aa037c33d0d7a 0x377c439409b83d2)) (q (w 0x26a2051c1d502c6 0x26e05188b70136 0x1364335806b03f9 0x28e1ae86a480d7) (w 0x7844d187f910d9 0x22c4080806903d2 0x32a42a84069929e 0x742061c791151e))) (q (q (w 0x177422b80170b7e 0x299c0a281430bb2 0x2f3c02c87870eaa 0x4240f1812d067a) (w 0x5c0b5803280b3 0x6fc52585d90bba 0x1d543a18a67028a 0x1dfa00bc10903c6)) (q (w 0x35429c80f50e9e 0xce18d81e30286 0x16fc22a806f01b1 0x17642ee816b0036) (w 0x1d743f081bf1496 0xc6c01987510eae 0x1e1c57b86e7067e 0x42402c8017103a))))) (q (q (q (q (w 0x13200bc57903c6 0x1322019cc850906 0x7a444e40598696 0x7a44aa406f924a) (w 0x200434240d5916e 0x3d61478b9e81b3 0x2dc418e845904d9 0x1e443ea83fd07fe)) (q (w 0xd7c0848bce8203 0x4b63b78174821b 0xb2c31281c317b1 0x60c0ee413b859e) (w 0x12ac257801d08a6 0x7601e81670b52 0xf616a82d30fd5 0x1f6093803f00f9))) (q (q (w 0x620a1c0fd0841 0x128c062403d807a 0x26406340c5819a 0x10ec575409980f6) (w 0x1ec03c84210016 0x1ee0ea834680f3 0x75403d85e70fd5 0x32203dcd711bae)) (q (w 0x75403d80c78bce 0x31a03dcd711bae 0x31e6b88dd703aa 0x5540a780fd00f1) (w 0x17843f5803f00fa 0x75403d80c7024e 0x37c203ccd711bae 0x375c0ea80790bce)))) (q (q (q (w 0x36d44cf40799ae2 0x1be037892e80f7 0x37c43f5803f0131 0x375c0ea85851406) (w 0x4d203cc0791ae2 0x32404cc853008a 0x1e66b88dd700f2 0x75409a8ddf0fd5)) (q (w 0x214a063cd711bae 0x31c01f80c9008a 0x262063cd711bae 0x7546ef8d711bae) (w 0x9dc01e800a8133 0x1084062807d02aa 0x53c07e8de9017e 0x37c406480c7024e))) (q (q (w 0x2640ea8dd70fd6 0x16cc2fa400b9ae2 0x12844ed85570e46 0x324005857f1406) (w 0x375c6b880790132 0x2646a880c8807b 0x17d203ecdd71ae2 0x2c50181730652)) (q (w 0x375c6b880990192 0x128401e807d0e46 0x1e4064800b1406 0xf66b880991bae) (w 0x150c03ecdb91035 0x162c01e833306a6 0x324005857f13b6 0x375c6b880790132)))))))) (q (q (q (q (q (w 0x1bfc453403d940e 0x276c3948c210136 0x280c01e857f0942 0x3240058df100f2) (w 0x26e6eb8d710132 0x26c0c680410a85 0x280c4ed84a3007a 0x3246f8800b0afe)) (q (w 0x1c6b880790132 0x319a003cdd703aa 0x2e6eb8df10a3a 0x9a01ec0d51351) (w 0x2d2c21040798aca 0x21f40ed889c8137 0x3160f38018817f 0x33f2063c0db12a5))) (q (q (w 0x2fe0208707017e 0x2c45785690321 0x264037807d0e16 0x375c6b880bf05de) (w 0x1082003ca07000e 0x23b42b1400b8866 0x1ebc23b406f8ac2 0x54c5724005800a)) (q (w 0x1c9c1d4806c8133 0x282c3f086b90f36 0x15cc01c40d58bba 0x10e021899a8073) (w 0x1f6206dc3ad07f9 0x1e244c140fd8302 0x51640f8815024f 0x1f520a7c34b02e1)))) (q (q (q (w 0x1542093c7e1024e 0x27dc39f8a890146 0x2a240a58a890086 0xd940ab899c8087) (w 0x10c4cd89450f2a 0x10e0cb81191ab6 0x186c3738a1f1175 0x266c1ae80308147)) (q (w 0xaaa018c913110e 0x8c135414b8fb2 0x1de419f85dd08a2 0x5a43c08a670aa6) (w 0x1e443cc81cf0b92 0xec41b280f9014a 0xf4c5c9402386ba 0xb7c0274151865a))) (q (q (w 0x464004890e82a7 0xfec168830c82ab 0xaac4bc416387fa 0x15b4011416795ca) (w 0x2afc0a785f48047 0x5f20a7c0510952 0x4455f41698aea 0x5d6142886482d7)) (q (w 0x1e4441c875d1c25 0x464038877c82f3 0x55c487417d820a 0x2bea0bfc94112f2) (w 0x4841648301075a 0xd744bf41218306 0x6360a78d5c830b 0x65e68283db1449))))) (q (q (q (q (w 0x14401380b3157d 0x130406a41a5831a 0x1d3434d892f1b3a 0x24ec0cb862f05b6) (w 0x19d45d940d59212 0x8842ef83a9043e 0x21c0fc80a509c6 0xbac0f3811901aa)) (q (w 0x1df46d383ef1212 0x6dc492893b034a 0x2dba06ac18d00a2 0x277c5218025055a) (w 0xaec4e1402589b2 0x2cc55b8025097a 0x96013843f023a 0x3562fa870d01a9))) (q (q (w 0x2cc424f85651931 0x47627184dd190e 0x163c2b981750061 0x25b407580430efa) (w 0x266c4a2892d029e 0x10e06a8da71226 0x19242b282450145 0x2da051c027112e)) (q (w 0x163c65e814d08aa 0x266c1ae88d1131e 0xa140538864816f 0xffc1d680b709c6) (w 0x299c3c8881500da 0xc461587870f02 0x10c1ac80a30efa 0x53c4b686810bfa)))) (q (q (q (w 0xbf44a2899b06ba 0x3544968da71226 0x46c03c897c8087 0x10c4ce83b11502) (w 0xd74496814f12da 0x25144cd8da71226 0x163c5d8404381aa 0x1d3421184c1131e)) (q (w 0x18bc55b82db18ee 0x25f401883db1a5e 0x23c1f780250efa 0x24b40a7896d036e) (w 0x3546d38913128a 0xae434b40258086 0x100c53a84bd093e 0x642ee88f30982))) (q (q (w 0x474373898f0c36 0x9c21f85650166 0x1f0c2118cae8063 0x263c0d08011023a) (w 0x314401181650036 0x1df44be80e717e2 0x2a3c4fb8a670062 0x1e543cc875d0f02)) (q (w 0x26741d883650f22 0x244c1ae8043004a 0x24b44a2899b1b4e 0x354468899112da) (w 0x1b829e 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,3579438404525023410699940886058041563278475293),(1,1917106),(2,262470491963684835303855570950),(3,1761313),(4,4766908530817115286564888622915607),(5,968390482010407111),(6,14698537099),(7,981886985429156008),(8,1058472921126355058),(9,62266321312731443424788495),(11,164713282907300581937537245383196120678425),(12,174),(13,614091105789558050095920054303),(14,30512035821975053840924863109280808301809214152731),(15,2039994),(16,138550948839478),(19,127008090284239),(20,131956093378672),(21,846820507706706249576388157522),(22,128655344189586),(23,8670956108524597166144),(25,129207314809039),(26,240186966387719739778397323289),(27,23021416407076794149391889443272594995096633622642),(28,9150566894212810760217),(29,14631256184),(30,9298167925029865488417),(32,12483534963),(34,123709487816849),(35,102265185525790),(36,71032915284528045936205938),(38,1058466322848497798),(39,1085497266796888209),(40,1785971),(41,1139543211574140983),(42,1139540462661181628),(43,626468692313877894762253312090),(44,71032915243979706371031154),(45,14362787926),(46,8892389116448727556210),(48,34155991763780352463994912),(49,479156622246870451677448556043445234548765),(50,72846451641947976275509362),(51,14698078355),(52,1080969474289303585),(53,1085496716705767610),(54,11806461178467179749408),(55,968387732626915470),(56,1058472920454709362),(57,1058472920454586482),(58,911198831170329078187952701488),(59,1058466323452584050),(61,8486511185786645037089),(62,8265123235306245701665),(63,4464630027627306311705),(64,1139543211977171104),(67,981886983817388059),(71,139104395567159),(72,8892195421527541555231),(73,55497419007054343473973257905663180870),(74,1058462474557333643),(75,968390482009923719),(76,275402446918171601852449962424720345028732153521307680),(77,968390482211733654),(78,1013393482733314071),(80,8670956122273325138073),(82,19647258430245742634549270),(85,19647110820264355939172366),(86,1058469622188793970),(87,1058472920589369458),(88,1135012671697158205),(92,67707926540712351242518642),(93,8080583733674698309770),(94,76473450479738444485828722),(95,864793393640661025),(96,34155069282443883503075345),(97,11843796068308227907606),(98,16174932113),(99,9150449838560012861473),(100,1008911880251703329),(101,1058466323251191922),(103,123707273224246),(105,3772827794972758805009603550765081),(107,1139543212648112304),(108,1855545176132223056),(109,11806208973588706730016),(110,511841506800300719987525046715560516452374),(111,8892371075658583056529),(112,972895731307430002),(113,12986944727089064181787),(114,7627097171416228316218063256559649),(116,8043618185727237677083),(118,1349350269887736214376939605601358411091664922),(119,1349350269887736214376938461898709597021224982),(120,139103925911734),(121,42041602290094036923115258635026047115),(122,1062978719373975691),(124,299610809352780439751368302624),(125,9334867740801054752921),(126,106696226521751309313826838),(127,9335137998015349252265),(128,4594116865210905763658227894359473756846702624),(129,240186967199498103152007438358),(131,8892389116998886039767),(134,36572035410388216220696601),(135,7600923336368410181665),(136,981886975428763675),(143,64987289796530653948436616),(144,435581536260639390488881671462789463490566),(145,138553499009120),(146,1058472916428152946),(147,106689880549023540245159958),(148,968391028141899890),(149,9335169526511544508531),(150,1472732059369308232),(151,986406528108871734),(152,1139543212648169641),(153,1612415116274950179),(154,864778000075456545),(155,1058466323385409650),(156,1058466323519627468),(157,275403177668988906174441378036495929162387592833409073),(158,626470506329796615209455378464),(159,1040445326933483655),(160,34155733486830477442940945),(161,918844285683703957),(162,113943435466711315293397014),(163,120410617774219),(164,123708950945945),(165,15495810010803423862816),(166,12987052816778589241376),(167,1085494518420553807),(168,9335137998011993661554),(169,1085497266796880017),(170,4766908536861892264854642502131735),(171,792358098593123057195991621664),(176,76171477279255116050219122),(177,6490985149463174689204974150713376),(179,871584748658291338996532043808),(180,123314898163171308555829320),(181,1040455223611965554),(182,8855419042361449373723),(183,1657439569421631592),(184,9335137998015014060238),(185,13758840947),(187,554655172533157426116802183201),(188,794813725584844326228759666710),(189,614091105900292572029103235270),(190,71032915135853724371771415),(191,53174251895117464725847500555589107744),(192,127247965455200005283831830),(193,1751918947952836614),(194,299607786041963099761823440922),(196,9150422813657874776121),(197,123709286916303),(199,26297162157928485549760538),(200,67706930159792552986853409),(204,15100747921),(205,36573843362474465589395478),(206,74962256293718162717466831),(207,123708548292761),(208,15089702383366206349318),(209,534852967607865303783185719431),(212,34155991687204313848086545),(213,12482723894),(214,7563885732483294199953),(215,103366958025213128301256783),(216,15089589791726120427526),(217,465561775529117575924051373723523234783266),(218,14351814606019314769930),(227,139103992914077),(228,614090803631881119930512515220),(229,15052993577442286829597),(230,68623707732133950399835851584589914146),(233,155185875094005305429377127042839549837335),(235,9335137998015349612658),(236,71946777681974601931646337049015083037),(239,562165912425303196434723922727003249827874),(245,1058466323385393266),(246,16643981342),(248,963872578529910807),(259,4564002723181297032928555589623839),(260,8670987648569691291822),(264,8338914727845095194738),(274,103367622153040725921095702),(282,8043600154838469697559),(285,1499200),(289,194621209395299),(296,1058472919313989746),(298,66196658576711426468036742),(300,1058472916629209118),(306,9150593972440189042721),(307,138550948528144),(313,1917043),(317,1040455772226838663),(318,7600923335263932129311),(322,132506251927705),(323,1017933926738837618),(324,34155733468823776454246414),(325,1058466322915647630),(332,1139543212648169648),(333,9150449851754554531870),(335,9150512881256066441231),(337,1950076232918024206),(341,12987052816778924843040),(343,34156139256653302219358225),(352,100949475365900790123454481),(358,9335110970919221928151),(368,34155069282441684479819793),(370,8892168412026620747834),(372,1013415479879106593),(373,9150449853955188408377),(374,116009685147786),(375,105563720744993),(377,123709286514833),(381,120410953392282),(386,138550948642846),(388,9150422813659485626426),(391,837769598330101906),(392,132506251952273),(393,9150666053128802877545),(394,886437612163876186140134916160),(400,281379259157627926092768140398049644469248166937772060),(404,120410953375858),(410,542248870256940920541806845966),(413,9150666030035837517881),(417,8892398125847945208020),(420,120407060537458),(421,129208120270962),(433,76473708761179823500034248),(435,65288746582760457151651976),(436,134705409843314),(437,255041945254986797511415685137),(438,139104664330354),(439,118211795902578),(440,8855148803290908991518),(441,120410819158130),(447,138550948593688),(456,128655746875456),(460,931043344219167655751412285492),(461,9335137998014275797193),(462,1008905284121591904),(479,134704335839346),(481,5131749237812957813606754799583254),(492,1062974317032202355),(493,139100368904306),(494,15436898419),(501,120410818691186),(504,36572404390318332344270870),(505,7627097208897392872371151748735037),(508,139104060350578),(516,1139534964968824946),(524,128655343878160),(530,3579060206902842753046),(534,1058459725644292241),(536,9335020892325443477618),(549,9335169523211465982067),(560,1117024664621293736),(568,986400482003206258),(589,986407080079450226),(590,9335038907826954682482),(595,8264938578374533824545),(611,1139534962686836850),(617,120410952908914),(628,102266796138550),(629,123709286916241),(630,132505379938449),(631,1099007517198532722),(633,16912957555),(644,53199119357155448965939336),(649,118211795427475),(650,123157785501792),(652,1017933924591100018),(653,1139528917520367730),(655,626472622171607639805522198643),(656,1139547061341495411),(658,8855365002463449587776),(659,74962293205176722878677106),(673,120410953302130),(678,1085497266528444587),(692,8670956121169920614514),(696,1080981022584717456),(705,1058473471284396146),(707,986407080079573106),(710,981886985562497081),(711,9150593986729276547159),(714,15704997918),(722,86749762154834328348262425),(723,29319845686869884500394006),(745,14698496147),(759,15705358563),(762,16913219770),(800,9150670557827942711496),(816,26297162157915291007500302),(818,1139543212648243404),(833,710614156725252678529719926816),(835,111230510303790439089365040),(848,76473708761182573151494313),(877,13577312602188029493265),(903,15053101673180065120314),(906,37783396393906147640672288),(908,123708950970513),(922,14315123789751604543522),(923,2312442300355490579888528234397714),(926,118071179614531193319503968690908673177191760875039581545097805846),(930,3547423),(933,3547409),(942,3383583),(948,14499591230488700059682),(953,127243907148985244444270679),(956,12617969311018801094687),(958,14362820694),(960,3383607),(962,123709554925713),(964,3547447),(966,13872496542763753201720),(973,3547457),(995,8670987639222433071242),(999,66196436616743308373516302),(1005,10551785325185745502233),(1007,1116972981198831736),(1013,1008911880251637793),(1019,98416425255046),(1020,123705595469969),(1037,123159933567072),(1041,8855364996965891448886),(1044,299616552525258930575983132742),(1055,9150404794861318774800),(1121,837749804301860922),(1123,864771402066083904),(1126,9335137998014544224463),(1131,1008886590141939808),(1146,14362001441),(1147,127008760782983),(1152,138554572750960),(1154,139104597401805),(1155,932325396946477086),(1160,9150404801458388541468),(1178,15704998013),(1214,8043744286519219970071),(1215,26296202859679909463449626),(1216,16913350842),(1226,9334831712004035788945),(1248,136355146842232),(1258,36574286124867380446691360),(1263,132505379938511),(1264,3383655),(1266,2398346975798534291481),(1267,9150621011627119288416),(1268,9150593972441799458873),(1271,34155069304946488477171729),(1273,4178636939804741314811721683304474),(1275,3449209),(1277,138551350526011),(1278,3088753),(1281,119311441690777),(1283,187),(1291,8560329705974331482318),(1296,129207314825423),(1298,837768498281513018),(1300,9150512907648506642489),(1301,116562259992721),(1303,123616834470152191827386402),(1305,864790096045736000),(1308,14631256171),(1316,8486466157489234174016),(1320,1139543212648366288),(1322,123709756276890),(1325,1139543212648317130),(1326,19647258394216945615552526),(1331,3514721),(1333,3481935),(1335,119859250970654),(1342,8301989711202151415872),(1343,36574286084320138514333728),(1346,16926990787607296603275286),(1347,8302021240798932779168),(1348,3449175),(1350,26599578080260235488083990),(1351,3383639),(1353,26296534923593984359268377),(1358,1116998270905163831),(1360,9150566928848098377817),(1364,3383631),(1366,968388282987126926),(1375,15705260218),(1385,9335169526511208628397),(1387,3481969),(1390,72846304000435343800713352),(1394,12987016787981905813536),(1399,8892141388778314014750),(1408,129207784136843),(1409,1058466322848465038),(1410,72846488503903778604712080),(1414,16979501165),(1418,139104396075189),(1419,139104597450987),(1422,19647258430258388293386262),(1423,123708548259985),(1429,1103511116020621519),(1430,1139544856949137563),(1440,3449191),(1444,972895731106144403),(1445,118211594494102),(1450,123709622509772),(1451,7084401006900703273116),(1453,8302007728900538982550),(1455,1085466478256726161),(1460,132506252378321),(1462,15101141152),(1464,12987016787981637378080),(1467,129207314784410),(1469,1058466322915647686),(1472,132506252411092),(1478,130305953980587),(1482,1085466478122352670),(1483,127007620407462),(1496,29319698144468883111936022),(1499,29319698112917294823981078),(1500,29319698112917294823981070),(1506,837756402579759239),(1507,1139539913509396685),(1509,129207314800794),(1511,16926990841650492131721238),(1516,13577312604388730871887),(1517,26599578080272879938953242),(1518,11806479192865622130720),(1520,9298194954326089850951),(1522,9150666051479267508390),(1523,846849518089030855946956030024),(1525,8707921672960638042284),(1528,10551929453568162258970),(1531,15101263953),(1536,9298240006262598221958),(1538,1116991675178483832),(1540,6715326496793754263686),(1545,100949475365906288218857546),(1553,118761685926023),(1556,69823804974949733793865862),(1567,8265069192108837552161),(1570,129207314825421),(1573,8855419053355559501905),(1576,11437373169657520111647),(1579,12322888959833724805134),(1582,10551893412126692425745),(1591,112736502093620529255030818),(1593,20605407258874308076646580062158987298),(1594,1058470171944280203),(1597,24181431311140196295327758),(1609,123709018054801),(1611,1445722007819452472),(1620,14698102867),(1621,14697521179),(1622,1085496717511073962),(1623,846853145309220564801958363154),(1628,34156139369251542462447686),(1630,113643491624268673533354039),(1638,1396207697397170198),(1639,127008761258150),(1640,8486515704233438339277),(1643,123709555376335),(1644,9335137998015349260457),(1648,1058466322848006215),(1652,41210449345230768672792641907717226632),(1659,34155991687204313848217632),(1662,105565599457344),(1663,151046518514938761147261861910),(1666,139104395567261),(1670,931005871798895159290219675704),(1672,128655344189494),(1681,119859250921496),(1684,119859251167286),(1691,9150422813660022513722),(1699,129207314391179),(1702,1085496717980950733),(1710,119860593377358),(1717,12322861933837510909966),(1720,159),(1723,119859250855952),(1732,217903743965704379781087436817),(1734,126458468450406),(1736,126456320385126),(1738,131953878524016),(1740,136351925076083),(1742,9150593984536695742522),(1744,128657894359136),(1745,13208765039629923311714),(1747,183),(1751,119859653853248),(1752,711654509541597217),(1755,58034269170230913495998497),(1757,131956026589296),(1762,76473450479738993235148974),(1771,193),(1777,8671010166567827783815),(1784,1008911880251736097),(1785,8855364983771751915550),(1789,4381461043096104420541146531512456),(1793,8782716688776668839248514517295126),(1796,139104396075196)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2404126 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x43c61f828504f9 0x34145194023836e 0x53c0628022804b 0x6e00d81b70122) (w 0x3672011c1b50e69 0x36ea018c565004e 0x40434540438036 0x745b840798996)) (q (w 0x1f643db81bf15ca 0x2afc0be81810ec2 0x2424175892f0996 0x14449888c11276) (w 0x35740218da70e1a 0x1b41c681be803b 0x5f40c087950ec2 0x266c489835d157e))) (q (q (w 0x1446d3801d125a 0x9a00ec05102d6 0x1f640714027833a 0xc40be818101de) (w 0x24ec48482eb125e 0x446d3801d1262 0xc655f870d00a2 0x6fc3ca838d00d9)) (q (w 0x163c021c6830302 0x5f44c780270efa 0x265c49680110696 0x244c55f899b06ba) (w 0x6c00e8da70062 0x1f200dcdaf00a2 0x6c02881b70022 0x50c0e44011957e)))) (q (q (q (w 0x2bc1a58583199e 0x2c5c29e85b48037 0x7629080d70842 0x3fc0298b151449) (w 0x4448484f30032 0x2892013c7071b4e 0x14c58a82e519b2 0x28e07f8c048063)) (q (w 0x1e640008a670299 0x23415140018996 0x2b940da81830fc2 0x2360ca815d02b6) (w 0x169c5db85770395 0x11cc2bb8168814f 0x6d40458c7b1772 0x28bc39a808d014e))) (q (q (w 0xffc1dc83b5059e 0x10443e800100da 0x66d3890905d6 0x191400885a30e22) (w 0x132c49d88c11262 0x9c49b8929125e 0x200403c402789e6 0x9e383802680f3)) (q (w 0x55438a81810295 0x24f46d3890905d6 0x1740eb877d1b3a 0x24bc49d80270022) (w 0x5f407e814c811b 0x12448482eb0efa 0x24dc265801907d2 0x4449d892f011a))))) (q (q (q (q (w 0x1c044e74049804e 0x1b41c68bf0811b 0x604053c7950ec2 0x23401080b386ba) (w 0x1743be8da702aa 0x124013801103ae 0x9ec1a487de816f 0x5640af84711122)) (q (w 0x1e4406d8078818b 0xbdc1ab8b1c80f3 0xb3c3f987690756 0x2b5c03c813b0596) (w 0x169c3b1875d0ace 0x31d40628bf1176e 0x132c3888bc70032 0x239449089c7011a))) (q (q (w 0xd2c32285fd135e 0x13fc1e14079884a 0x15b4014833b00b2 0x441a582110efa) (w 0x40c6558bb68053 0x1e42b680290996 0x441a582110efa 0xd740938b708053)) (q (w 0x15b401480211202 0x8443be815500f2 0xd2c00880b71b4e 0x1df2014c049004e) (w 0x8440be8181014e 0x269c6d3891513d2 0xd2c00880490052 0x4b45f34029804e)))) (q (q (q (w 0xaac27f84550932 0x299c27786e7029a 0x1ae43608a8f13ee 0x29fc3c887950f32) (w 0x15b41d885fd17ba 0x1246d38a288093 0x75c02e897b0efa 0x25e449489710022)) (q (w 0x1fdc58084d28093 0xd2c0388073050e 0x1df42b6804280bb 0x243c514821102fa) (w 0x25bc02489751b4e 0xd2c014892912f2 0xca013c011004e 0x4fc00c4029919a))) (q (q (w 0x126241804d0087 0x33f4013c011004e 0x1ce0eb89fa80e3 0x9c492801100e2) (w 0x29e013823a80f3 0xe3c3c48ccd04a1 0x2ec45db87e10846 0x5f43be856d029a)) (q (w 0xd2c053890b0422 0x4403c852500e2 0x9c4a38953124a 0x4fc09288c680f3) (w 0x1c41a582090b6e 0x9c03c8483001a 0x153465640278022 0x2da40838b550686)))))) (q (q (q (q (q (w 0xa140c340719702 0x157c0a380671812 0x15ec28785b51846 0x19e1f78071083e) (w 0x2340298b150145 0x14e49d89210032 0x13cc0ab803102f1 0x1df449489090232)) (q (w 0x6dc6d3806700a6 0xc63838011004e 0x112c24482ed172d 0xbec2db85b516b6) (w 0x20e2029c2cd0bbe 0xf64079865f055e 0x19e0ac81b71602 0x2ec0c385b11691))) (q (q (w 0x178c103805300ce 0x242427981b7059a 0x440138929126e 0x14e3838da70062) (w 0xf0c03f8cab0219 0x4640cc830910b6 0x464170883909e6 0x24a449b890905d6)) (q (w 0x3664029877d0e0e 0x9c0088da70062 0x30a43c28bc48063 0x1194230847109f6) (w 0x2f1c05785df142e 0x2faa029c05d0696 0x333c5f28037047a 0x300423e825d04a2)))) (q (q (q (w 0xd2c28c805d0f8e 0x49402c403787d2 0x2e0202ec3eb06e6 0x1741a5821100ca) (w 0x177c2328a1680cf 0xd2c5e380af0842 0x1b40c0879480e3 0x1e464980b080f3)) (q (w 0xbac170883909d6 0x24a449d89371212 0x841ae807880ff 0x33a03cc08d0162) (w 0x1fc04680790166 0x55402e806700e2 0x369c1a582110efa 0xc601380110062))) (q (q (w 0x16dc05d8b2b1659 0x3424185e319ae 0x44024803080cf 0x8ea024ccfd0063) (w 0x1c44fd40798062 0x1e4108807f80ba 0x4401380490696 0x231a013c031124a)) (q (w 0x120c00685d30086 0x9e0088031004e 0xc601381b7017d 0x5841ce8b5f0a11) (w 0x23dc01f80df06ce 0x10f456e40438696 0x10c02e842109da 0xd2c0eb80651a9a))))) (q (q (q (q (w 0x2f1c00d4043807e 0x1261a5803704ba 0xbb412b84c719d1 0x2f1c057801b1bf6) (w 0x6e02480590696 0x235c01f80430246 0x7540088d470692 0x6dc3f58df10192)) (q (w 0xc4013800703d2 0x6dc18880908087 0x104174404983aa 0x1660db80270086) (w 0x99a01bc053006d 0x1c02e807103ca 0xba46a38049006e 0x440db80270086))) (q (q (w 0xdc02e82f300b2 0xba40248d4703aa 0x440db80270086 0xdcc0c5405380b2) (w 0x1640298a210066 0x2492021c0110086 0x44018804300e6 0x14c00d89fa80a7)) (q (w 0x351c1a48db7007e 0xbbc49281d50022 0x251c0db87eb0192 0x6e0188043004e) (w 0x1c492803700fd 0x6c01880491a8e 0x6dc013804305de 0xd244638de30022)))) (q (q (q (w 0xbbc6a38031005e 0x440db80270086 0xaac0b389c68023 0x9e269877c8037) (w 0xc62a38327061d 0x26040088da701e1 0x1c6409a40378022 0x6aa021c1d50292)) (q (w 0x9541eb40538e0e 0x382458284ed178a 0x4ac3348299003a 0x20e40448d6a803b) (w 0x2aa4020801d05be 0x24ec49781570f22 0x23c5e381b71252 0x5c428f80f500a6))) (q (q (w 0xf74334865508de 0x761398707006e 0xf7452d848300a1 0x76139801d006e) (w 0x1c4449484cb0001 0x1446cc85a30c8a 0x7449b88c11262 0x7616881408003)) (q (w 0x3424180410175 0x1c1c02881b70002 0x627982730a2a 0x178a006cda705d5) (w 0x197c0b74053841e 0x17609c806680b3 0x38245ab8ad307ad 0x2e347014065962a))))))) (q (q (q (q (q (q (w 0x31d427480bb013a 0x343440f801907d2 0x10438383dd0312 0x144139817300ba) (w 0x1c9c35c8729036e 0x1d2c05a406789e6 0xabc044880b0326 0x20e426782d10db6)) (q (w 0x1ca432f80670332 0x24a4020887d0752 0x9cc279817300ba 0x187438381b700a2) (w 0x177a028cd911b2a 0x1ae42b2872300b2 0x27dc56b878d0dce 0x18741fd87950f2e))) (q (q (w 0x3654028800d00b3 0x1046c884f300ca 0xdc6cc82730e0e 0xb6c51940018002) (w 0x60008cfc801b 0x1c9a020c6a10179 0x1461d4872907e6 0x17ba033c21305e5)) (q (w 0x1c6097821102ae 0x23c09e82db001d 0x369c484807387de 0x2afc0a8803b036e) (w 0x1b203cc0010bea 0xb2c3cd89f70642 0x2b9403087e10fb2 0x47a030c8c11262)))) (q (q (q (w 0x25446180f7035a 0x12c0308929012e 0x3ec4ca800f04c6 0x216c6bb84310416) (w 0x24241758017003a 0x2afc0ac80011b4e 0x230449881110bea 0x16ac03c816d0c3a)) (q (w 0x363401d8087125a 0x1de4484400f806e 0xaac3ea8a8f1b4e 0x1744007877d1b3a) (w 0x24b42d585ad0076 0xea456b8686801f 0xbac1ff80590f2e 0x11441c82d11b4e))) (q (q (w 0x17d401b8d8d0076 0x15940298308803b 0x242417581190786 0x24bc00e877d1b4e) (w 0x16b403c816d001e 0xec04385f5125a 0x369c03980e8801f 0x17d455f81b702a2)) (q (w 0x1582022c03b010e 0x1fa42b282431b46 0x27844fb81a10dce 0x1e443ca8105022a) (w 0x3a42c6806d163a 0x1144cb861d1b4e 0x363401d8a390002 0x23441c6838f006e))))) (q (q (q (q (w 0x163458e40458e1a 0x1146d380e912fa 0x3c386838f071a 0x1160ac84d2801f) (w 0x132c14481bd1761 0xefc2da404b8ada 0x1b400183a90e4e 0x4642b680c302ae)) (q (w 0x2ddc3328b8080a7 0x24bc2da80f106e6 0x24243be893b00a6 0x15b4654819a80a7) (w 0xdac41c40618232 0x11c4494885b163e 0x16dc5bb848301a6 0x24bc2da80f109fe))) (q (q (w 0x14c49b861d00c2 0x1df46d3890905d6 0x24ec49e8933008a 0x3c2d18001006e) (w 0x35c238404582b2 0xda46e2405396ee 0x1863348b170e52 0x9a039cc9707f5)) (q (w 0x21ec013cb1d0232 0x4c52e40799222 0x55416382db05be 0xb4241805300c2) (w 0x134c68283490efa 0x6dc2da83db0b6e 0x841ae80268027 0x29ac6094021939e)))) (q (q (q (w 0x15540cc87c9134e 0x21c40608427109e 0x120c549811912f2 0x26e44e089c71242) (w 0x208c0a6402788de 0x2a3c3cd87d500da 0xae2b6802b0f9a 0x246c189835d00e5)) (q (w 0xae2b6802b0906 0x5541f880cf1229 0x9c015802d0906 0x134c1a484ff0efa) (w 0x842da80130b6e 0xe3c1c68da700f2 0x3c022870b02be 0x401b81b702b2))) (q (q (w 0x1ac005806e801f 0x54c41c8c5d1252 0x1df442d812907de 0x2fc408281090106) (w 0x1e443ae81bf0382 0x24240db866902ae 0x34344fe8bd88017 0x1c9c39486b90cbe)) (q (w 0x24cc49d89370c3a 0x2b5c53380988027 0x1e5c3cc85750aee 0x132c30e806d00e6) (w 0x4e00989288043 0x9e3be8d9d01d9 0x24c401083a90025 0x369c4848a39127a)))))) (q (q (q (q (q (w 0x24a4499893b126e 0x35dc27885de8027 0xdb41578b550842 0x1ca4393865f0cde) (w 0xae55f80590752 0x2a344f981990611 0xac3be8119084e 0x6dc4948013125e)) (q (w 0x2424499893d1276 0x5a009c9371b4e 0x24c442d8d37006a 0x6a200bc93b1182) (w 0x2ab4210402d89aa 0x144c01840359456 0xd41b7836d0a36 0x2afc216809f1406))) (q (q (w 0x18740168d770032 0x174400b8027005b 0x2424496893b1262 0x279439e87da802f) (w 0x2304498885b013a 0xb445fb8cf6804f 0x9c0cc85851072 0x1874484801d10fa)) (q (w 0x24dc0098017125e 0xbac49d8abf0016 0x400789331b4e 0xffa009c037127a) (w 0x1e4418c839918de 0x1d843ae80a513ee 0x1df45f8897f0232 0x2c49b861d0026)))) (q (q (q (w 0x2afc6d3890905d6 0x230449d893d1266 0x3c00080371262 0x5ec21983628017) (w 0x4e2f7840913be 0x267c4348199108d 0x7622f8640802f 0x10cc33280e10841)) (q (w 0x4e009806f00d6 0x2942013c0850241 0x36ea00ec669003a 0x1b8c29983ab18e6) (w 0x15c373806d02ae 0x1d7416389f70f22 0x2afc0e080ab0ec2 0x2644468803b0bea))) (q (q (w 0xb7c09e40318e1a 0xb3c0118bce806b 0x33dc1c583ab075a 0x26444688c4b0042) (w 0x2f6a010c61d0e1a 0x348c3be8039084e 0x8440d81990056 0x646bb80351b76)) (q (w 0x2afc6ae80890116 0xc401d8a390bea 0x36346d38d290b1a 0x4007800b006e) (w 0x414009897c8043 0x55c3c8875d037e 0x2a840a286e68027 0x1c342fa802d046a))))) (q (q (q (q (w 0xec30e858d1a52 0xae67f80a48047 0x206c094858519ad 0x8d40828d8d0046) (w 0x1c34694858d0056 0x36ec015897d1b4e 0xc404180210026 0x1c346d38d290b1a)) (q (w 0x2afc2fa803b1b1a 0x3c00080370016 0x19a41cd86408017 0x4c26087ce8027) (w 0x193402a809a8043 0x17bc2d983a908fa 0x4bc108858700da 0xca401040238652))) (q (q (w 0x8419a877c8043 0xdc4dc80010016 0x866d389211382 0x8414f81530031) (w 0x44e0866907f2 0x33c03240218952 0x55448c8225122a 0x1d8454484a902ae)) (q (w 0x1d743c880710efa 0xb607880370002 0x2b4018c0b90025 0x243be80350652) (w 0x12a4000803702aa 0x344410881f08013 0x6400480398bde 0xdc010802d037e)))) (q (q (q (w 0x369c005800f0002 0x233400e8b7a8013 0x864e08979003b 0x61200ec01d02fd) (w 0x740018d1105ea 0x401080710efa 0xa424e401d806e 0xa2a009c3290026)) (q (w 0x4c3be8155119a 0x70404180390027 0x743c8875d037e 0x3c00080370012) (w 0x1da004cda70016 0x21c200ecb710aca 0x41408485870142 0x743f08745037e))) (q (q (w 0x2b419489c7134e 0x24bc00e89368043 0x1f5401181050056 0x4bc1ae80ad0f22) (w 0x19341fc84208047 0x4145a585b308fa 0x84011875d037e 0x86194812f0422)) (q (w 0x6c21284cb0125 0x20fc2958199134e 0xb040c78bdb153a 0x271c49084270056) (w 0xdc4d789b91276 0x246d3800b0b46 0x1f543b18a6b0952 0x6e00781bf0eba)))))))) (q (q (q (q (q (q (q (w 0x15b41128b711369 0x24544f4802a8047 0x6640b1402d925e 0x246448e885900a2) (w 0x1c3c18c8a2e8073 0x25fc1ff8931126e 0xe41ae806d0056 0x6c011802d0b4a)) (q (w 0x2b5c3c887d50266 0x1d744fb8a891682 0x5540df87610ec6 0xdc25480210efa) (w 0x2c6d385a3001e 0x2632280090002 0x640548ce10cc1 0x288427f8483009a))) (q (q (w 0x15540418ce08037 0x2a2451084ff0036 0x4645f8801b8ec2 0x24844bc81370efa) (w 0x161c05088608043 0x24a401581050212 0xca4097813706ba 0x28a40aa802a8047)) (q (w 0xb6000890f1252 0xca00dc01b037d 0x17201cc14d0982 0x32c515403b99a2) (w 0x20c013828b106e 0x1f843cd87450382 0x22f401d89150072 0x4640898909122e)))) (q (q (q (w 0x1df4016801b022e 0xdc00480210046 0x40058da7001e 0x25fc3be4009836e) (w 0x344410882f506ba 0xe2f789c10006 0x161c00dc1eb1405 0x464084877d10e6)) (q (w 0x248c1ae802b020a 0xc004893d139e 0xdc007800b1b4e 0x1c442fa40038002) (w 0x17c00240098006 0x1662b84b30926 0x56400084d30011 0x275438b80f88017))) (q (q (w 0x24ec4978d9d0e2a 0x67c1bf400f8efa 0x13fc1b980d30842 0x865bb85a30b6a) (w 0x92465781b10f85 0x1e045e58c5117c2 0x56c0ec87910f9a 0x84058887d00da)) (q (w 0x1df408c800f126a 0xc38881590016 0x230400080090b46 0x242401b89331276) (w 0x149a005cda705d6 0x343406885650936 0x27dc2b487370dca 0xedc1dd8717048e))))) (q (q (q (q (w 0x2a145e787610162 0xc38881bf014a 0x24cc49d88c11262 0x17bc00582eb1212) (w 0x246d380010422 0x6c42d4021806e 0x8408281090b0e 0x401b82110bde)) (q (w 0x266d389090012 0x37468682850611 0x1c5c12389f71512 0x2a143b080b10776) (w 0x4645f8897f014a 0x2c004877d001e 0x24ec499890905d6 0xdc6d380030e22))) (q (q (w 0xc2001c0030e02 0xc6d740098652 0x184682800c8017 0x21fc0a880530b6a) (w 0x36492815902be 0x1df4004815307dd 0x6fc3b08a89044a 0xfe40068da70026)) (q (w 0x6dc38089550cd2 0xdc4a58953124a 0x251c0058001005e 0x12a006c0031282) (w 0x134c4a0877d1492 0x108c18a400f82b2 0x41410885630bd2 0x278400c81bf07d2)))) (q (q (q (w 0x743f087d50e8a 0x4005800f0652 0x254c01b8941129e 0x74c5db40138006) (w 0x4c3be401b8ada 0x253c292800f0036 0x23140008941001a 0xdc4a58953124a)) (q (w 0x3600189470016 0x369c27f818f1215 0x108c2a18a210efa 0x120c5e58b0302b2) (w 0xc000800d005e 0x94032400d8016 0x24944fd8041162a 0x340008003006e))) (q (q (w 0x20ec2b98d88801f 0x21fc107821310ba 0x4e0ac815f14aa 0x2a3200dcda702a9) (w 0x66442e810b0ae6 0x292400989ef1076 0x250449280ad0efa 0x2c01b89530002)) (q (w 0xc007894f001a 0xa2c0658a7c801f 0x34007802f0952 0xe4400580030002) (w 0x6dc03e40018006 0x1fe469140038002 0x6dc17780031aee 0xe00081e103ca)))))) (q (q (q (q (q (w 0x19a409883f909d9 0x1edc5448cae8017 0x5940d080050f86 0x23d421381b90376) (w 0xb6400c4005800e 0x159427f85b50346 0x1fac06485530aaa 0x23d40db807b084e)) (q (w 0x129c066400d800e 0x1d140e280830032 0xfc0ea800d0f9a 0x360db87eb0192) (w 0x3e003801b11e9 0x200439186b901c9 0x1edc554865f13ee 0x392009c4ab1972))) (q (q (w 0x2b5c40a8685161a 0x13fc2aa87c9151e 0x1304009846f0b66 0x109c002800f001a) (w 0x168c00388f512de 0x1c2c46a826500f6 0x351c0c88015125e 0x2c4d189e70692)) (q (w 0xbbc1ed81c7073a 0x2fc0918da10fd6 0x40f48003036e 0xdcc5154005806e) (w 0x1fac0028a210066 0x2fc00181e91b42 0x2f1a002c001036e 0x2a1c006c90506d2)))) (q (q (q (w 0x2db42f185710842 0x75420c82670bca 0x11bc009400f817e 0xdcc30e84270b66) (w 0x1a426080c7021e 0x7542f2819900ce 0x4e177800711ea 0x3c00987f906fd)) (q (w 0x5c05f82ef0092 0x7a40db8003000a 0xdc00081e503c2 0x6dc17780050086) (w 0x166d780038002 0x34141ed800b1465 0x200c0ef87728017 0x20a2007c56d1002))) (q (q (w 0x1ca435c81a71952 0x5dc00388f50e46 0x1d434282c70cbe 0x253c292861d001e) (w 0x351c463803f0016 0x1c04017803d0692 0x250452480bf0722 0x252c1778925118a)) (q (w 0x6dc3f580c9006e 0xc4a989470ada 0x168c000800711ea 0x28ac145400b800a) (w 0xe44017800f8196 0x1fac002800b017e 0x2e0018001036e 0x362006c00d1889))))) (q (q (q (q (w 0x14a41fc81cd0cbe 0x13042b2800d0842 0x25542f28b6d0bc6 0x187405f83910e02) (w 0x142d18049129e 0x1c47a81d51282 0x252c4a98925118a 0x6dc0008003006e)) (q (w 0xbbc00580430016 0x62000c1b70002 0xd400c400380c6 0x2e00388f4800b) (w 0x1fac1a48907001d 0x207453380391b62 0xcdc09b805b197a 0x18746eb889f1152))) (q (q (w 0x22c40238a6f115a 0x3e6eb8001116a 0x175c00581af0365 0x2aa45478a6716e2) (w 0x18743738815103a 0x15b403b88a48017 0x29bc386800b0aca 0x11c00788a31be6)) (q (w 0x22a444a889d1162 0x414d88ad116a 0x11a005c3371bae 0x4f2007cdd70002) (w 0x29ba00ac151172a 0x2bbc02740178052 0x22a46d887eb02a2 0x16a00cc669113e)))) (q (q (q (w 0x22a400280090006 0x21d40ab879914ce 0x19a41fc8019002a 0xcdc005800f002e) (w 0x375c00088b5113e 0xc146eb800114de 0xe6b88dd70002 0x20c41b884cf19ed)) (q (w 0x1c9c43a836d00ce 0x187402c83a9075e 0x5403240059162 0x2b401d88a3000a) (w 0xc182804714de 0xa6c44f88ad113a 0x1619b8dd70002 0x2db4009800d09f5))) (q (q (w 0x29bc04085e50076 0x75400380bf060a 0x227c4568003000a 0xe6b88dd70002) (w 0xc6eb800103d9 0x35c444e4003803e 0xc3838dd70022 0x446b88258800b)) (q (w 0x7c00280031bae 0x375c00085948007 0x226a001c01f0006 0x375c00080031b4e) (w 0x503801f1ae2 0x0 0x0 0x0))))))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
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
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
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
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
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
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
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
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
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
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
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
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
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
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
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
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h23 h59 h61 h95 h97 h110 h114
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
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
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2404126 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3826,(R u1 Z8 1),(R u1 Z8 1)⟩,Z808,(R u95 Z1633 95),(R (R Z2615 u55 55) u59 59)⟩,⟨⟨(R Z298 u66 66),Z3947,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1021,Z1888,Z2859⟩,⟨⟨(R Z509 u66 66),(R Z4030 u23 23),(R Z509 u66 66),(R Z509 u66 66)⟩,Z1260,Z2065,(R u63 (R u61 Z3128 61) 63)⟩,⟨⟨Z660,Z4116,Z660,Z660⟩,Z1442,Z2254,Z3572⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3866,(R u1 Z103 1),(R u1 Z103 1)⟩,Z828,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2654⟩,⟨⟨Z341,Z3967,Z341,Z341⟩,(R u82 Z1107 82),(R u98 Z1943 98),(R u61 Z2918 61)⟩,⟨⟨Z543,Z4048,Z543,Z543⟩,(R u18 Z1306 18),Z2109,Z3221⟩,⟨⟨Z700,Z4136,Z700,Z700⟩,(R u95 Z1485 95),Z2275,Z3635⟩⟩,⟨⟨⟨Z173,Z3907,Z173,Z173⟩,(R u82 Z910 82),Z1790,(R Z2697 u114 114)⟩,⟨⟨Z393,Z3985,Z393,Z393⟩,(R u95 Z1169 95),Z2011,Z2977⟩,⟨⟨Z574,Z4067,Z574,Z574⟩,(R (R Z1367 u31 31) u59 59),(R u98 Z2157 98),Z3335⟩,⟨⟨(R (R Z748 u31 31) u47 47),Z4160,(R (R Z748 u31 31) u47 47),(R (R Z748 u31 31) u47 47)⟩,Z1529,Z2332,Z3703⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3928,(R u65 Z221 65),(R u65 Z221 65)⟩,Z967,(R u98 Z1829 98),Z2755⟩,⟨⟨(R u65 Z437 65),Z4011,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1222,Z2044,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z622,Z4093,Z622,Z622⟩,Z1407,(R (R Z2221 u111 111) u123 123),Z3463⟩,⟨Z783,(R u127 (R u95 Z1589 95) 127),(R (R Z2483 u110 110) u111 111),Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3831,(R u65 Z25 65),(R u65 Z25 65)⟩,Z813,(R u95 Z1638 95),Z2623⟩,⟨⟨Z309,Z3952,Z309,Z309⟩,Z1058,Z1898,(R (R Z2883 u55 55) u64 64)⟩,⟨⟨Z518,Z4034,Z518,Z518⟩,Z1274,Z2077,(R u63 (R u61 Z3138 61) 63)⟩,⟨⟨Z667,Z4121,Z667,Z667⟩,Z1453,Z2258,Z3579⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3875,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 (R u1 Z840 1) 18),Z1764,Z2673⟩,⟨⟨Z345,Z3972,Z345,Z345⟩,(R u82 Z1115 82),Z1958,Z2946⟩,⟨⟨Z548,Z4053,Z548,Z548⟩,(R u82 Z1323 82),Z2117,(R (R (R Z3227 u110 110) u125 125) u128 128)⟩,⟨⟨Z709,Z4140,Z709,Z709⟩,Z1500,Z2285,Z3642⟩⟩,⟨⟨⟨Z177,Z3913,Z177,Z177⟩,Z937,(R Z1794 u97 97),(R u61 Z2708 61)⟩,⟨⟨Z402,Z3991,Z402,Z402⟩,Z1196,Z2017,Z2995⟩,⟨⟨Z608,Z4071,Z608,Z608⟩,(R u95 Z1372 95),Z2170,Z3388⟩,⟨⟨Z752,Z4164,Z752,Z752⟩,Z1536,Z2343,Z3721⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3934,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z981 18),(R u98 Z1839 98),Z2781⟩,⟨⟨(R u65 Z446 65),Z4016,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1226,Z2051,(R Z3097 u64 64)⟩,⟨⟨Z632,Z4101,Z632,Z632⟩,Z1424,Z2226,Z3488⟩,⟨Z787,(R u127 (R u95 Z1597 95) 127),Z2488,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3849,(R u65 Z31 65),(R u65 Z31 65)⟩,Z817,(R u34 (R u1 Z1666 1) 34),(R (R Z2641 u119 119) u123 123)⟩,⟨⟨Z328,Z3959,Z328,Z328⟩,Z1069,Z1905,Z2901⟩,⟨⟨Z524,Z4039,Z524,Z524⟩,Z1283,Z2093,Z3177⟩,⟨⟨Z677,Z4125,Z677,Z677⟩,(R Z1468 u31 31),Z2265,Z3614⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3897,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 (R u65 Z866 65) 82),Z1770,Z2681⟩,⟨⟨Z361,Z3977,Z361,Z361⟩,Z1156,(R (R Z1983 u47 47) u55 55),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z557,Z4057,Z557,Z557⟩,(R u82 Z1331 82),(R u34 Z2128 34),Z3318⟩,⟨⟨(R Z721 u110 110),Z4151,(R Z721 u110 110),(R Z721 u110 110)⟩,Z1504,Z2320,Z3668⟩⟩,⟨⟨⟨Z187,Z3917,Z187,Z187⟩,Z949,(R u34 Z1800 34),Z2736⟩,⟨⟨Z406,Z3997,Z406,Z406⟩,Z1202,Z2025,Z3003⟩,⟨⟨Z614,Z4076,Z614,Z614⟩,Z1381,(R (R Z2193 u47 47) u59 59),Z3432⟩,⟨(R u95 Z767 95),Z1542,Z2435,Z3745⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3938,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z998 82),Z1854,Z2788⟩,⟨⟨(R u65 Z452 65),(R Z4020 u23 23),(R u65 Z452 65),(R u65 Z452 65)⟩,Z1230,Z2055,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z648,Z4106,Z648,Z648⟩,Z1432,Z2231,Z3496⟩,⟨Z792,Z1606,(R (R Z2538 u97 97) u114 114),Z3791⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3861,(R u1 Z99 1),(R u1 Z99 1)⟩,Z821,(R u34 (R Z1729 u2 2) 34),(R (R Z2646 u119 119) u123 123)⟩,⟨⟨Z332,(R Z3963 u23 23),Z332,Z332⟩,(R u18 Z1082 18),(R u34 Z1916 34),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z531,Z4044,Z531,Z531⟩,(R u18 Z1293 18),Z2100,(R u61 Z3185 61)⟩,⟨⟨Z692,Z4130,Z692,Z692⟩,Z1478,Z2269,Z3618⟩⟩,⟨⟨⟨Z139,Z3902,Z139,Z139⟩,(R u82 Z902 82),Z1780,Z2691⟩,⟨⟨Z383,(R Z3981 u23 23),Z383,Z383⟩,Z1161,(R (R Z2005 u111 111) u119 119),Z2965⟩,⟨⟨Z563,Z4062,Z563,Z563⟩,Z1349,(R u34 Z2137 34),Z3325⟩,⟨⟨Z725,Z4156,Z725,Z725⟩,Z1514,(R (R Z2327 u110 110) u125 125),Z3684⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3923,(R u1 Z205 1),(R u1 Z205 1)⟩,Z961,(R u34 Z1813 34),(R (R Z2750 u119 119) u125 125)⟩,⟨⟨(R u1 Z423 1),Z4005,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1214,Z2040,(R Z3015 u114 114)⟩,⟨⟨Z618,Z4081,Z618,Z618⟩,Z1399,Z2200,Z3445⟩,⟨Z779,Z1548,(R (R Z2458 u47 47) u64 64),Z3760⟩⟩,⟨⟨⟨Z287,(R Z3943 u23 23),Z287,Z287⟩,(R u82 Z1008 82),Z1880,Z2795⟩,⟨⟨Z488,(R Z4025 u23 23),Z488,Z488⟩,Z1239,Z2059,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z653,Z4112,Z653,Z653⟩,Z1438,Z2242,Z3506⟩,⟨Z796,(R (R Z1628 u31 31) u64 64),(R u34 (R u18 Z2560 18) 34),Z3813⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3828,(R u1 Z9 1),(R u1 Z9 1)⟩,Z810,(R u95 Z1634 95),(R (R Z2616 u55 55) u59 59)⟩,⟨⟨Z300,Z3949,Z300,Z300⟩,Z1023,Z1892,Z2878⟩,⟨⟨(R Z510 u66 66),(R Z4031 u23 23),(R Z510 u66 66),(R Z510 u66 66)⟩,Z1265,Z2067,(R u63 (R u61 Z3135 61) 63)⟩,⟨⟨Z663,Z4118,Z663,Z663⟩,Z1443,Z2255,Z3575⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3868,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 (R u1 Z833 1) 18),Z1746,Z2655⟩,⟨⟨Z342,Z3969,Z342,Z342⟩,(R u82 Z1108 82),(R u98 Z1944 98),(R u61 Z2919 61)⟩,⟨⟨Z545,Z4049,Z545,Z545⟩,(R u82 Z1316 82),(R Z2112 u97 97),(R (R (R Z3224 u110 110) u125 125) u128 128)⟩,⟨⟨Z702,Z4137,Z702,Z702⟩,(R u95 Z1487 95),Z2276,Z3637⟩⟩,⟨⟨⟨Z174,Z3908,Z174,Z174⟩,(R (R u82 (R Z916 u66 66) 82) u114 114),Z1791,(R Z2699 u114 114)⟩,⟨⟨Z399,Z3986,Z399,Z399⟩,(R u95 Z1172 95),Z2013,Z2990⟩,⟨⟨Z588,Z4068,Z588,Z588⟩,(R u95 Z1368 95),(R u98 Z2158 98),Z3337⟩,⟨⟨(R (R Z749 u31 31) u47 47),Z4161,(R (R Z749 u31 31) u47 47),(R (R Z749 u31 31) u47 47)⟩,Z1530,Z2333,Z3706⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3929,(R u65 Z225 65),(R u65 Z225 65)⟩,Z970,(R u98 Z1836 98),Z2757⟩,⟨⟨(R u65 Z440 65),Z4012,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1223,Z2045,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z628,Z4095,Z628,Z628⟩,Z1412,(R (R Z2222 u111 111) u123 123),Z3464⟩,⟨Z784,(R u127 (R u95 Z1592 95) 127),(R (R (R Z2484 u110 110) u111 111) u128 128),Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3832,(R u65 Z26 65),(R u65 Z26 65)⟩,Z814,(R u95 Z1640 95),Z2624⟩,⟨⟨Z315,Z3956,Z315,Z315⟩,Z1059,(R Z1900 u97 97),(R (R Z2884 u55 55) u64 64)⟩,⟨⟨Z519,Z4035,Z519,Z519⟩,Z1277,Z2080,(R u63 (R u61 Z3139 61) 63)⟩,⟨⟨Z668,Z4122,Z668,Z668⟩,(R u61 Z1454 61),Z2259,Z3589⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3881,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 (R u65 Z859 65) 82),Z1766,Z2678⟩,⟨⟨Z346,Z3973,Z346,Z346⟩,(R u82 Z1119 82),(R (R Z1979 u47 47) u55 55),Z2947⟩,⟨⟨Z551,Z4054,Z551,Z551⟩,(R u82 Z1325 82),(R u34 Z2119 34),(R (R Z3228 u110 110) u125 125)⟩,⟨⟨Z711,Z4143,Z711,Z711⟩,Z1501,(R u61 Z2286 61),Z3651⟩⟩,⟨⟨⟨Z184,Z3914,Z184,Z184⟩,(R Z938 u23 23),(R Z1795 u97 97),(R u61 Z2717 61)⟩,⟨⟨Z403,Z3994,Z403,Z403⟩,Z1197,Z2019,Z2997⟩,⟨⟨Z609,Z4073,Z609,Z609⟩,(R u95 Z1373 95),Z2179,Z3399⟩,⟨⟨(R u95 Z753 95),Z4165,(R u95 Z753 95),(R u95 Z753 95)⟩,Z1539,Z2344,Z3722⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3935,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z983 18),(R u98 Z1841 98),Z2782⟩,⟨⟨(R u65 Z447 65),(R Z4017 u23 23),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1227,Z2052,Z3111⟩,⟨⟨Z633,Z4103,Z633,Z633⟩,Z1428,Z2228,Z3489⟩,⟨Z789,(R u127 (R u95 Z1598 95) 127),Z2513,Z3784⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3854,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z818,(R u34 (R u1 Z1668 1) 34),(R (R Z2642 u119 119) u123 123)⟩,⟨⟨Z329,Z3960,Z329,Z329⟩,Z1070,(R u34 Z1906 34),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z525,Z4040,Z525,Z525⟩,Z1285,Z2094,(R u61 Z3182 61)⟩,⟨⟨Z679,Z4127,Z679,Z679⟩,(R u95 Z1474 95),Z2266,Z3615⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3899,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z894 18),Z1777,Z2682⟩,⟨⟨Z372,Z3978,Z372,Z372⟩,(R u95 Z1157 95),(R (R Z1984 u47 47) u55 55),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z558,Z4059,Z558,Z558⟩,(R u82 Z1332 82),(R u34 Z2131 34),Z3319⟩,⟨⟨(R Z722 u110 110),Z4153,(R Z722 u110 110),(R Z722 u110 110)⟩,Z1510,(R (R (R Z2323 u110 110) u111 111) u125 125),Z3670⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3918,(R Z190 u66 66),(R Z190 u66 66)⟩,Z950,(R u34 Z1801 34),Z2745⟩,⟨⟨(R u1 Z411 1),Z3998,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1210,Z2028,Z3004⟩,⟨⟨Z615,Z4077,Z615,Z615⟩,(R Z1391 u123 123),(R (R Z2195 u47 47) u59 59),Z3434⟩,⟨(R Z772 u111 111),Z1545,Z2446,Z3756⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3939,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z999 82),Z1856,Z2789⟩,⟨⟨(R Z483 u2 2),(R Z4022 u23 23),(R Z483 u2 2),(R Z483 u2 2)⟩,Z1234,Z2056,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z650,Z4109,Z650,Z650⟩,Z1433,Z2233,Z3498⟩,⟨Z793,Z1617,(R (R Z2539 u97 97) u114 114),Z3794⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3862,(R u1 Z100 1),(R u1 Z100 1)⟩,Z822,(R u98 Z1735 98),Z2647⟩,⟨⟨Z333,Z3964,Z333,Z333⟩,(R u18 Z1087 18),(R u34 Z1922 34),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z532,Z4045,Z532,Z532⟩,(R u18 Z1297 18),Z2102,(R u61 Z3187 61)⟩,⟨⟨Z695,Z4131,Z695,Z695⟩,Z1479,Z2270,Z3619⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3903,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u82 Z903 82),Z1781,Z2692⟩,⟨⟨Z386,(R Z3982 u23 23),Z386,Z386⟩,(R u95 Z1163 95),(R (R Z2008 u111 111) u119 119),Z2966⟩,⟨⟨Z564,Z4063,Z564,Z564⟩,(R (R Z1363 u31 31) u59 59),(R u98 Z2145 98),Z3327⟩,⟨⟨Z726,Z4157,Z726,Z726⟩,Z1515,(R (R Z2328 u111 111) u125 125),Z3686⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3924,(R u1 Z206 1),(R u1 Z206 1)⟩,Z962,(R u98 Z1826 98),(R Z2751 u125 125)⟩,⟨⟨(R u1 Z424 1),Z4007,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1215,Z2041,(R Z3016 u114 114)⟩,⟨⟨Z619,Z4083,Z619,Z619⟩,Z1400,Z2211,Z3452⟩,⟨Z780,(R u127 (R u95 Z1583 95) 127),(R (R Z2459 u47 47) u64 64),Z3761⟩⟩,⟨⟨⟨Z288,Z3944,Z288,Z288⟩,(R u82 Z1009 82),Z1881,(R Z2802 u114 114)⟩,⟨⟨Z497,(R Z4026 u23 23),Z497,Z497⟩,Z1247,Z2060,(R u63 (R u61 Z3125 61) 63)⟩,⟨⟨Z654,Z4113,Z654,Z654⟩,Z1439,Z2250,Z3524⟩,⟨Z797,(R (R Z1629 u31 31) u64 64),(R u34 (R u18 Z2561 18) 34),Z3816⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3829,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z811,(R u95 Z1635 95),(R (R Z2619 u55 55) u59 59)⟩,⟨⟨Z302,Z3950,Z302,Z302⟩,(R Z1046 u23 23),Z1893,(R (R Z2880 u55 55) u64 64)⟩,⟨⟨Z512,(R Z4032 u23 23),Z512,Z512⟩,Z1268,Z2068,(R u63 (R u61 Z3136 61) 63)⟩,⟨⟨Z664,Z4119,Z664,Z664⟩,Z1445,Z2256,Z3577⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3872,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 (R u1 Z836 1) 18),Z1751,Z2670⟩,⟨⟨Z343,Z3970,Z343,Z343⟩,(R u82 Z1109 82),(R u98 Z1950 98),Z2922⟩,⟨⟨Z546,Z4050,Z546,Z546⟩,(R u82 Z1319 82),(R Z2114 u97 97),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z703,Z4138,Z703,Z703⟩,Z1490,(R u61 Z2282 61),Z3639⟩⟩,⟨⟨⟨Z175,Z3909,Z175,Z175⟩,Z917,Z1792,Z2700⟩,⟨⟨Z400,Z3987,Z400,Z400⟩,(R Z1178 u119 119),Z2014,Z2992⟩,⟨⟨Z590,Z4069,Z590,Z590⟩,Z1369,(R u98 Z2163 98),Z3339⟩,⟨⟨(R (R Z750 u31 31) u47 47),Z4162,(R (R Z750 u31 31) u47 47),(R (R Z750 u31 31) u47 47)⟩,Z1533,Z2341,Z3716⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3930,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z971 18),(R u98 Z1837 98),Z2767⟩,⟨⟨(R u65 Z441 65),Z4013,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1224,Z2046,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z630,Z4097,Z630,Z630⟩,Z1413,Z2223,Z3465⟩,⟨Z785,(R u127 (R u95 Z1594 95) 127),(R (R (R Z2485 u110 110) u111 111) u128 128),Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3842,(R u65 Z28 65),(R u65 Z28 65)⟩,Z815,(R Z1658 u128 128),Z2630⟩,⟨⟨Z318,Z3957,Z318,Z318⟩,Z1064,(R Z1901 u97 97),Z2897⟩,⟨⟨Z521,Z4036,Z521,Z521⟩,Z1280,Z2089,(R u63 (R u61 Z3140 61) 63)⟩,⟨⟨Z670,Z4123,Z670,Z670⟩,(R u61 Z1457 61),Z2261,Z3602⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3895,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 (R u65 Z862 65) 82),Z1768,Z2679⟩,⟨⟨Z347,Z3975,Z347,Z347⟩,(R u82 Z1120 82),(R Z1980 u47 47),Z2948⟩,⟨⟨Z554,Z4055,Z554,Z554⟩,(R u82 Z1328 82),(R u34 Z2122 34),(R (R Z3229 u110 110) u128 128)⟩,⟨⟨(R Z719 u110 110),Z4147,(R Z719 u110 110),(R Z719 u110 110)⟩,Z1502,(R u61 Z2295 61),Z3661⟩⟩,⟨⟨⟨Z185,Z3915,Z185,Z185⟩,(R Z940 u23 23),(R Z1796 u97 97),Z2732⟩,⟨⟨Z404,Z3995,Z404,Z404⟩,Z1199,Z2020,Z2998⟩,⟨⟨Z612,Z4074,Z612,Z612⟩,(R u95 Z1378 95),Z2185,Z3412⟩,⟨⟨(R u95 Z762 95),Z4166,(R u95 Z762 95),(R u95 Z762 95)⟩,Z1540,Z2345,Z3724⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3936,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z985 18),Z1850,Z2783⟩,⟨⟨(R u65 Z449 65),(R Z4018 u23 23),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1228,Z2053,Z3112⟩,⟨⟨Z634,Z4104,Z634,Z634⟩,Z1429,Z2229,Z3493⟩,⟨Z790,(R u127 (R u95 Z1599 95) 127),Z2525,Z3787⟩⟩⟩,⟨⟨⟨⟨Z88,Z3858,Z88,Z88⟩,Z819,(R u34 (R u1 Z1669 1) 34),(R Z2643 u119 119)⟩,⟨⟨Z330,Z3961,Z330,Z330⟩,Z1072,(R u34 Z1910 34),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z529,Z4041,Z529,Z529⟩,Z1286,Z2096,(R u61 Z3183 61)⟩,⟨⟨Z681,Z4128,Z681,Z681⟩,(R u95 Z1475 95),Z2267,Z3616⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3900 u23 23),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 (R Z900 u2 2) 18),Z1778,Z2683⟩,⟨⟨Z377,Z3979,Z377,Z377⟩,Z1158,Z1985,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z559,Z4060,Z559,Z559⟩,(R u82 Z1334 82),(R u34 Z2134 34),Z3321⟩,⟨⟨(R Z723 u110 110),Z4154,(R Z723 u110 110),(R Z723 u110 110)⟩,Z1512,(R (R (R Z2325 u110 110) u111 111) u125 125),Z3680⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3919,(R Z191 u66 66),(R Z191 u66 66)⟩,Z952,(R u34 Z1811 34),(R (R Z2747 u119 119) u125 125)⟩,⟨⟨(R u1 Z414 1),Z3999,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1211,Z2031,Z3010⟩,⟨⟨Z616,Z4078,Z616,Z616⟩,Z1394,(R (R Z2196 u47 47) u59 59),Z3437⟩,⟨Z777,Z1546,Z2448,Z3758⟩⟩,⟨⟨⟨Z275,Z3940,Z275,Z275⟩,(R u82 Z1000 82),Z1867,Z2793⟩,⟨⟨(R Z484 u2 2),(R Z4023 u23 23),(R Z484 u2 2),(R Z484 u2 2)⟩,Z1235,Z2057,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z651,Z4110,Z651,Z651⟩,Z1436,Z2235,Z3500⟩,⟨Z794,Z1623,(R u34 (R u18 Z2551 18) 34),Z3800⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3863,(R u1 Z101 1),(R u1 Z101 1)⟩,Z823,(R u98 Z1736 98),Z2652⟩,⟨⟨Z335,Z3965,Z335,Z335⟩,(R u18 Z1089 18),(R u98 Z1932 98),Z2912⟩,⟨⟨Z539,Z4046,Z539,Z539⟩,(R u18 Z1299 18),Z2103,Z3196⟩,⟨⟨Z698,Z4132,Z698,Z698⟩,Z1481,Z2271,Z3620⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3904,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u82 Z906 82),Z1782,Z2693⟩,⟨⟨Z388,Z3983,Z388,Z388⟩,(R u95 Z1166 95),(R (R Z2009 u111 111) u119 119),Z2968⟩,⟨⟨Z565,Z4064,Z565,Z565⟩,(R (R Z1364 u31 31) u59 59),(R u98 Z2151 98),Z3328⟩,⟨⟨Z735,Z4158,Z735,Z735⟩,Z1516,Z2330,Z3688⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3925,(R u1 Z207 1),(R u1 Z207 1)⟩,Z963,(R u98 Z1827 98),(R (R Z2752 u119 119) u125 125)⟩,⟨⟨(R u1 Z426 1),Z4008,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1217,Z2042,(R Z3017 u114 114)⟩,⟨⟨Z620,Z4085,Z620,Z620⟩,Z1401,(R (R Z2217 u111 111) u123 123),Z3460⟩,⟨Z781,(R u127 (R u95 Z1586 95) 127),(R (R Z2460 u47 47) u64 64),Z3762⟩⟩,⟨⟨⟨Z293,Z3945,Z293,Z293⟩,(R u82 Z1011 82),Z1886,(R Z2804 u114 114)⟩,⟨⟨Z498,(R Z4028 u23 23),Z498,Z498⟩,Z1248,Z2063,(R u63 (R u61 Z3126 61) 63)⟩,⟨⟨Z657,Z4114,Z657,Z657⟩,Z1440,Z2252,Z3559⟩,⟨Z805,(R (R Z1630 u31 31) u64 64),Z2594,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3830,(R u65 Z24 65),(R u65 Z24 65)⟩,Z812,(R u95 Z1637 95),(R (R Z2620 u55 55) u59 59)⟩,⟨⟨Z304,Z3951,Z304,Z304⟩,Z1053,Z1894,(R (R Z2881 u55 55) u64 64)⟩,⟨⟨Z513,(R Z4033 u23 23),Z513,Z513⟩,Z1271,Z2076,(R u63 (R u61 Z3137 61) 63)⟩,⟨⟨Z665,Z4120,Z665,Z665⟩,Z1447,Z2257,Z3578⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3874,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 (R u1 Z838 1) 18),Z1763,Z2671⟩,⟨⟨Z344,Z3971,Z344,Z344⟩,(R u82 Z1113 82),(R Z1955 u110 110),(R u61 Z2931 61)⟩,⟨⟨Z547,Z4051,Z547,Z547⟩,(R u82 Z1322 82),(R Z2116 u97 97),(R (R (R Z3226 u110 110) u125 125) u128 128)⟩,⟨⟨Z705,Z4139,Z705,Z705⟩,(R Z1498 u125 125),(R u61 Z2284 61),Z3641⟩⟩,⟨⟨⟨Z176,Z3912,Z176,Z176⟩,Z926,(R Z1793 u97 97),(R u61 Z2705 61)⟩,⟨⟨Z401,Z3988,Z401,Z401⟩,Z1182,Z2016,Z2994⟩,⟨⟨Z605,Z4070,Z605,Z605⟩,Z1370,(R Z2166 u110 110),Z3359⟩,⟨⟨Z751,Z4163,Z751,Z751⟩,Z1535,Z2342,Z3719⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3931,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z974 18),(R u98 Z1838 98),Z2778⟩,⟨⟨(R u65 Z443 65),Z4014,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1225,Z2047,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z631,Z4099,Z631,Z631⟩,Z1423,Z2224,Z3467⟩,⟨Z786,(R u127 (R u95 Z1595 95) 127),(R (R Z2486 u111 111) u128 128),Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3848,(R u65 Z29 65),(R u65 Z29 65)⟩,Z816,(R u34 (R u1 Z1663 1) 34),Z2636⟩,⟨⟨(R Z321 u23 23),Z3958,(R Z321 u23 23),(R Z321 u23 23)⟩,Z1065,(R Z1903 u97 97),Z2898⟩,⟨⟨Z522,Z4038,Z522,Z522⟩,Z1282,Z2091,(R u61 Z3149 61)⟩,⟨⟨Z671,Z4124,Z671,Z671⟩,(R u61 Z1466 61),Z2262,Z3613⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3896,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 (R u65 Z864 65) 82),Z1769,Z2680⟩,⟨⟨Z352,Z3976,Z352,Z352⟩,(R u82 Z1121 82),(R (R Z1982 u47 47) u55 55),Z2958⟩,⟨⟨Z556,Z4056,Z556,Z556⟩,(R u82 Z1329 82),(R u34 Z2125 34),Z3317⟩,⟨⟨(R Z720 u110 110),Z4149,(R Z720 u110 110),(R Z720 u110 110)⟩,Z1503,(R Z2298 u47 47),Z3665⟩⟩,⟨⟨⟨Z186,Z3916,Z186,Z186⟩,Z948,Z1799,Z2733⟩,⟨⟨Z405,Z3996,Z405,Z405⟩,Z1200,Z2021,Z3001⟩,⟨⟨Z613,Z4075,Z613,Z613⟩,(R u95 Z1379 95),(R (R Z2191 u47 47) u59 59),Z3418⟩,⟨⟨(R u95 Z764 95),Z4167,(R u95 Z764 95),(R u95 Z764 95)⟩,Z1541,Z2354,Z3735⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3937,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z997 82),Z1852,Z2787⟩,⟨⟨(R u65 Z450 65),(R Z4019 u23 23),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1229,Z2054,Z3117⟩,⟨⟨Z643,Z4105,Z643,Z643⟩,Z1430,Z2230,Z3495⟩,⟨Z791,(R u95 Z1600 95),(R (R Z2537 u97 97) u114 114),Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3860,(R u1 Z89 1),(R u1 Z89 1)⟩,Z820,(R u34 Z1723 34),(R (R Z2645 u119 119) u123 123)⟩,⟨⟨Z331,Z3962,Z331,Z331⟩,Z1074,(R u34 Z1911 34),(R Z2908 u119 119)⟩,⟨⟨Z530,Z4042,Z530,Z530⟩,Z1287,Z2097,(R u61 Z3184 61)⟩,⟨⟨Z690,Z4129,Z690,Z690⟩,(R u95 Z1476 95),Z2268,Z3617⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3901,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z901 82),Z1779,Z2690⟩,⟨⟨Z378,Z3980,Z378,Z378⟩,(R u95 Z1160 95),Z1988,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z561,Z4061,Z561,Z561⟩,Z1341,(R u34 Z2135 34),Z3324⟩,⟨⟨Z724,Z4155,Z724,Z724⟩,Z1513,(R (R (R Z2326 u110 110) u111 111) u125 125),Z3683⟩⟩,⟨⟨⟨Z194,(R Z3922 u23 23),Z194,Z194⟩,Z953,(R u34 Z1812 34),(R (R Z2748 u119 119) u125 125)⟩,⟨⟨(R u1 Z421 1),Z4000,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1212,Z2039,(R Z3013 u114 114)⟩,⟨⟨Z617,Z4079,Z617,Z617⟩,Z1395,Z2198,Z3439⟩,⟨Z778,Z1547,(R (R Z2456 u47 47) u64 64),Z3759⟩⟩,⟨⟨⟨Z283,Z3942,Z283,Z283⟩,(R u82 Z1007 82),Z1877,Z2794⟩,⟨⟨Z486,(R Z4024 u23 23),Z486,Z486⟩,Z1236,Z2058,(R Z3121 u123 123)⟩,⟨⟨Z652,Z4111,Z652,Z652⟩,Z1437,Z2240,Z3505⟩,⟨Z795,(R Z1627 u31 31),(R u34 (R u18 Z2557 18) 34),Z3810⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3864,(R u1 Z102 1),(R u1 Z102 1)⟩,Z824,(R u98 Z1739 98),Z2653⟩,⟨⟨Z336,Z3966,Z336,Z336⟩,(R u82 Z1103 82),(R u98 Z1937 98),(R u61 Z2917 61)⟩,⟨⟨Z542,Z4047,Z542,Z542⟩,(R u18 Z1303 18),Z2106,(R Z3203 u64 64)⟩,⟨⟨Z699,Z4135,Z699,Z699⟩,(R u95 Z1484 95),Z2273,Z3632⟩⟩,⟨⟨⟨Z172,Z3906,Z172,Z172⟩,(R u82 Z907 82),Z1789,(R Z2696 u114 114)⟩,⟨⟨Z391,Z3984,Z391,Z391⟩,Z1167,(R (R Z2010 u111 111) u119 119),Z2969⟩,⟨⟨Z571,Z4065,Z571,Z571⟩,(R (R Z1366 u31 31) u59 59),(R u98 Z2152 98),Z3333⟩,⟨⟨(R (R Z747 u31 31) u47 47),Z4159,(R (R Z747 u31 31) u47 47),(R (R Z747 u31 31) u47 47)⟩,Z1525,Z2331,Z3697⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3926,(R u1 Z212 1),(R u1 Z212 1)⟩,Z964,(R u98 Z1828 98),Z2753⟩,⟨⟨(R u65 Z434 65),Z4009,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1218,Z2043,Z3071⟩,⟨⟨Z621,Z4091,Z621,Z621⟩,Z1404,(R (R Z2219 u111 111) u123 123),Z3462⟩,⟨Z782,(R u127 (R u95 Z1588 95) 127),(R (R (R Z2482 u110 110) u111 111) u128 128),Z3763⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3946,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1012 82),Z1887,(R Z2805 u114 114)⟩,⟨⟨Z504,(R Z4029 u23 23),Z504,Z504⟩,Z1251,Z2064,(R u63 (R u61 Z3127 61) 63)⟩,⟨⟨Z659,Z4115,Z659,Z659⟩,Z1441,Z2253,Z3560⟩,⟨Z807,(R (R Z1631 u31 31) u64 64),Z2604,Z3823⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
