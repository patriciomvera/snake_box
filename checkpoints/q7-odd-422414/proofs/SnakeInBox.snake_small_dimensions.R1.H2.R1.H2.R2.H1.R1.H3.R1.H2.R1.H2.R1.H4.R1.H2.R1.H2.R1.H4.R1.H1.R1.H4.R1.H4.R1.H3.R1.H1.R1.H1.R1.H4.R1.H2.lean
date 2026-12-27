import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s2574519 : Store4 := (node (node (node (node (node (node (lf 1161964990027153418) (lf 136355683172466) (lf 1161964990027153418) (lf 1161964990027153418)) (lf 12684992653) (lf 123709085556881) (lf 2040001)) (node (lf 3422773267) (lf 16443154611) (lf 136904298930391) (lf 123154966773776)) (node (lf 103914386186389) (lf 1548349) (lf 133056612303075) (lf 16107044899)) (node (lf 8265006124671624741008) (lf 15638012103) (lf 62129655382064) (lf 15435874371))) (node (node (lf 11342651529) (lf 96218677297294) (lf 119861130461395) (lf 3309861)) (node (lf 10671562903) (lf 100617327796375) (lf 50033282596890) (lf 119856968712216)) (node (lf 17594266632206) (lf 106115557073053) (lf 127558852821190) (lf 133052584837166)) (node (lf 10847144912192706764834) (lf 119860593524939) (lf 134156727894226) (lf 119861129461846))) (node (node (lf 1171471) (lf 97318524493969) (lf 16443416725) (lf 3244363)) (node (lf 101715094446217) (lf 66524816023593) (lf 123709890978005) (lf 117658213859356)) (node (lf 35736342749209) (lf 869298094524989600) (lf 8855486620552901755048) (lf 136351656640566)) (node (lf 11879653543) (lf 8707854109071898132620) (lf 991335) (lf 133055537627226))) (node (node (lf 113811198828687) (lf 92487031319405306755432466) (lf 118211594469526) (lf 3277175)) (node (lf 50029859659795) (lf 136901614182553) (lf 53332220182560) (lf 117658348077086)) (node (lf 88521357631633) (lf 127007486189767) (lf 68727060930667) (lf 12885450816)) (node (lf 102816082665643) (lf 53331750412361) (lf 16712114409) (lf 16242221170)))) (node (node (node (lf 1630345) (lf 1433647) (lf 132506252353681) (lf 136355549806784)) (node (lf 117108525703317) (lf 12685058197) (lf 136903762043033) (lf 131951059927056)) (node (lf 121508719763613) (lf 68723839311931) (lf 1876195) (lf 102266258800686)) (node (lf 417827) (lf 15638143177) (lf 16175177905) (lf 16643981379))) (node (node (lf 900812294652559497) (lf 35737416622121) (lf 6241820755) (lf 3244331)) (node (lf 14429659287) (lf 828762948696850582) (lf 120960977617050) (lf 128653061865496)) (node (lf 720663361889681550) (lf 1581121) (lf 127008761233574) (lf 105565330604086)) (node (lf 12282306727) (lf 1679437) (lf 133605831098546) (lf 126458199326806))) (node (node (lf 25840603750411) (lf 106114751766673) (lf 5973401671) (lf 3318163)) (node (lf 119309428007049) (lf 101717107974297) (lf 121510733389981) (lf 126454307012636)) (node (lf 53330676293663) (lf 811075) (lf 59380809351242) (lf 113262180548666)) (node (lf 11879653513) (lf 43985767317518) (lf 942167) (lf 126458870415456))) (node (node (lf 97317584773257) (lf 133603213631667) (lf 66526963769431) (lf 3219847)) (node (lf 102815008792731) (lf 33539064422427) (lf 15101272273) (lf 126454441230366)) (node (lf 106113677910169) (lf 15503794375) (lf 68727060930605) (lf 123158187999296)) (node (lf 102266259734699) (lf 62128917192781) (lf 136905641107641) (lf 1876092)))) (node (node (node (lf 1368215) (lf 26391433494542) (lf 8855446076609906933904) (lf 3293443)) (node (lf 17044108140563) (lf 3825655859) (lf 136904298930329) (lf 85772107743256)) (node (lf 6936696433977169445004) (lf 68723839311917) (lf 1892455) (lf 117659421818926)) (node (lf 1482921) (lf 1663051) (lf 1085497268139327664) (lf 123159127523406))) (node (node (lf 2885902347) (lf 62125695688721) (lf 14832804051) (lf 3350935)) (node (lf 118209782210711) (lf 35737953558581) (lf 53332555817045) (lf 10201563160)) (node (lf 87971601760398) (lf 35738154893344) (lf 62129453998121) (lf 119858981978166)) (node (lf 127005875364007) (lf 15906480331) (lf 68727597867061) (lf 136353804124246))) (node (node (lf 11745239183) (lf 8855301943827497320616) (lf 396364601467912214) (lf 3342691)) (node (lf 7969822186296669536392) (lf 136902151184567) (lf 1008927827197329564) (lf 136349911810076)) (node (lf 35736342732817) (lf 1876169) (lf 130307900334251) (lf 12483076154)) (node (lf 15637749897) (lf 114912858300559) (lf 712759) (lf 136354475212896))) (node (node (lf 7674566190327676371080) (lf 1482805) (lf 66526963769417) (lf 95667175669776)) (node (lf 102265185861787) (lf 32438948806682) (lf 1859683) (lf 136350046027806)) (node (lf 123708011454623) (lf 15503909063) (lf 132507057627309) (lf 131954281152576)) (node (lf 4094009387) (lf 132505178595533) (lf 136904835801273) (lf 136354877866086)))) (node (node (node (lf 1188989886728896521) (lf 96768768688294) (lf 120410953392339) (lf 3277079)) (node (lf 30238650327059) (lf 252231819058266134) (lf 1794139) (lf 102264782405656)) (node (lf 8117414155484147122316) (lf 106115557187741) (lf 128108608643271) (lf 15369355310)) (node (lf 1876149) (lf 120410416455883) (lf 134706483716307) (lf 131955220676686))) (node (node (lf 112711552966797) (lf 106114751783085) (lf 16443449557) (lf 3260741)) (node (lf 3246771085906328846344) (lf 66524279136281) (lf 68725718605853) (lf 102265050841116)) (node (lf 18144022470673) (lf 12953559225) (lf 132506789404841) (lf 126456051843126)) (node (lf 3825541159) (lf 14027432077) (lf 134706483601589) (lf 15369715802))) (node (node (lf 113811198713999) (lf 32439284441139) (lf 118211661586583) (lf 3309941)) (node (lf 32437673631771) (lf 106115288703129) (lf 1843297) (lf 102265185058846)) (node (lf 53328528744465) (lf 1630279) (lf 129758144512170) (lf 131953878499386)) (node (lf 58827831894059) (lf 114363102445710) (lf 8121131065) (lf 15705350250))) (node (node (lf 7674638256168252833928) (lf 7852236853) (lf 123709622509781) (lf 9664225296)) (node (lf 88521223397525) (lf 103366643826858) (lf 106994141370980030466244642) (lf 13825064995)) (node (lf 106113677893777) (lf 7047094345) (lf 1974385) (lf 13825065027)) (node (lf 15906218155) (lf 114912858284177) (lf 68727262117948) (lf 15704490090))))) (node (node (node (node (node (lf 1171593) (lf 16241361010) (lf 1171593) (lf 1171593)) (lf 15906349229) (lf 132505178579089) (lf 1974497)) (node (lf 5570256915) (lf 12685090997) (lf 123709622509721) (lf 15369109520)) (node (lf 121506572230805) (lf 35738222026805) (lf 827491) (lf 16241279011)) (node (lf 8265006124671490523280) (lf 13490512009) (lf 62129386946608) (lf 15704342595))) (node (node (lf 13490135177) (lf 1450033) (lf 133055269994707) (lf 3326245)) (node (lf 100615985504407) (lf 828762948696850582) (lf 121510733439131) (lf 123155503644696)) (node (lf 17594266599438) (lf 864795044787683500) (lf 127558852821158) (lf 136351119769646)) (node (lf 100617059377319) (lf 128656686547147) (lf 134156727894194) (lf 123159664394326))) (node (node (lf 25840603766799) (lf 132503030849705) (lf 9003002018649834406036) (lf 3342667)) (node (lf 119307280490633) (lf 66524816023577) (lf 123709890977997) (lf 119857237147676)) (node (lf 53328528793625) (lf 581699) (lf 9150634525732254580904) (lf 12214829110)) (node (lf 12416524455) (lf 1695823) (lf 991319) (lf 136354072559706))) (node (node (lf 114910844559503) (lf 102816619602099) (lf 1777753) (lf 3309943)) (node (lf 32437673615371) (lf 9150449853405433594024) (lf 436899747296051232) (lf 119857371365406)) (node (lf 106113677910173) (lf 13893181639) (lf 62129722712141) (lf 113262583201856)) (node (lf 129204361732267) (lf 62128917192783) (lf 16712114393) (lf 16643981413)))) (node (node (node (lf 1237135) (lf 26941189316623) (lf 8855446076609906966728) (lf 3162371)) (node (lf 116560313385109) (lf 16443220149) (lf 123709622493337) (lf 133050571571216)) (node (lf 103914386137229) (lf 68723570860085) (lf 1908965) (lf 105564793733166)) (node (lf 811043) (lf 14564270217) (lf 16175145169) (lf 1015875))) (node (node (lf 1812062219) (lf 62125695688745) (lf 6241853525) (lf 3326251)) (node (lf 118209782161559) (lf 101167352037526) (lf 120960977551514) (lf 131951596797976)) (node (lf 720663361889681550) (lf 35738222010417) (lf 1908841) (lf 12214362166)) (node (lf 127005875314855) (lf 6241755211) (lf 2007157) (lf 128657222615126))) (node (node (lf 43432789794827) (lf 132503030833297) (lf 5973401623) (lf 3162467)) (node (lf 6789122479188201341064) (lf 136901614297269) (lf 123709890928797) (lf 128653330300956)) (node (lf 18143888220177) (lf 11953940565911115726914) (lf 59380809351210) (lf 117660227125306)) (node (lf 15637815465) (lf 43985767284750) (lf 942135) (lf 128657893703776))) (node (node (lf 114910844559497) (lf 102266796671155) (lf 53332287348761) (lf 83572547584016)) (node (lf 120407194837147) (lf 32989308665898) (lf 15101272225) (lf 128653464518686)) (node (lf 123705863954585) (lf 127008023109831) (lf 132507057873101) (lf 15369502784)) (node (lf 128654538801323) (lf 62128917192777) (lf 16712016089) (lf 128658296356966)))) (node (node (node (lf 1630359) (lf 25841342136334) (lf 8855446076609772716176) (lf 3326211)) (node (lf 30238650343447) (lf 3825655847) (lf 136903761928345) (lf 86871619387416)) (node (lf 8117288054694580748428) (lf 68723839311901) (lf 7047274595) (lf 119858445107246)) (node (lf 1876137) (lf 58829979639883) (lf 1990771) (lf 15369617486))) (node (node (lf 5033385995) (lf 62126769446957) (lf 16443416787) (lf 3178821)) (node (lf 14429905047) (lf 35737953558569) (lf 53332555817037) (lf 86871887822876)) (node (lf 87421510402190) (lf 35738154827808) (lf 108807751456828358694338600) (lf 123157516910646)) (node (lf 15503581351) (lf 13758980237) (lf 112434528969722038816768052) (lf 14362312790))) (node (node (lf 13892722831) (lf 8855234388183685070992) (lf 119311441748167) (lf 3309929)) (node (lf 7969822190145161576584) (lf 101717107875993) (lf 1008927827197264028) (lf 10469998620)) (node (lf 53328528777233) (lf 1745101) (lf 130307900137643) (lf 15369453626)) (node (lf 8560118009301034123400) (lf 114363102478534) (lf 13798705061769037660214) (lf 15033401440))) (node (node (lf 7674638247921714299016) (lf 3825639475) (lf 53332287234073) (lf 100065222246416)) (node (lf 119857371906203) (lf 103916399648939) (lf 63229100089443) (lf 10604216350)) (node (lf 88521223381137) (lf 1035945575865450695) (lf 1080994218402152652) (lf 133053792796736)) (node (lf 11879686315) (lf 114912858316945) (lf 1121530463204868280) (lf 15436054630)))) (node (node (node (lf 10268844169) (lf 792729753094504590) (lf 133605092925651) (lf 3178789)) (node (lf 47830836371475) (lf 101717107957927) (lf 50583642456138) (lf 105563317338136)) (node (lf 8117414157133615890572) (lf 103916399665309) (lf 128108608643239) (lf 126455514972206)) (node (lf 125356406571176) (lf 129206509478091) (lf 134706483716275) (lf 133054732320846))) (node (node (lf 94568470151309) (lf 97318524526737) (lf 14564368533) (lf 3293509)) (node (lf 101715094462613) (lf 35737953542169) (lf 68725987057749) (lf 105563585773596)) (node (lf 35736342749213) (lf 12953526449) (lf 136904835915977) (lf 128655075131446)) (node (lf 7046766631) (lf 15906611405) (lf 1103514964915290292) (lf 126458467762266))) (node (node (lf 11745353871) (lf 32439284424723) (lf 118761685926086) (lf 3342709)) (node (lf 50029859676187) (lf 136901614280857) (lf 53332488683600) (lf 105563719991326)) (node (lf 53330676293657) (lf 56630687948871) (lf 129758144315562) (lf 133053390143546)) (node (lf 58827026554891) (lf 113813011087502) (lf 8121032793) (lf 16107044965))) (node (node (lf 1812127763) (lf 12416622771) (lf 136903762043093) (lf 113259361976336)) (node (lf 103914654638235) (lf 103366643826842) (lf 133606435250403) (lf 14362001443)) (node (lf 123705863938193) (lf 7047159881) (lf 62129454063665) (lf 14362001475)) (node (lf 12685025453) (lf 132506252353743) (lf 68726725247036) (lf 133057014022256))))) (node (node (node (node (node (lf 1237129) (lf 16644014200) (lf 1237129) (lf 1237129)) (lf 15906218125) (lf 123709085524113) (lf 1974465)) (node (lf 46730922074131) (lf 12416622741) (lf 136903762043081) (lf 126453501706256)) (node (lf 103914386186381) (lf 35738222026797) (lf 860261) (lf 16643981347)) (node (lf 319523) (lf 14564335817) (lf 16175177961) (lf 16107044931))) (node (node (lf 92919001391241) (lf 35737416622125) (lf 133055538430163) (lf 3162407)) (node (lf 118208171548823) (lf 101167352135846) (lf 120410684874907) (lf 15369175064)) (node (lf 88521357615255) (lf 851282596235411612) (lf 1044962122311188646) (lf 11677958190)) (node (lf 11745435815) (lf 128657491853515) (lf 134156727763122) (lf 14362124374))) (node (node (lf 43432789811215) (lf 106114751783057) (lf 1761367) (lf 3342675)) (node (lf 119309428007061) (lf 94300641405253634983526424) (lf 123709890977949) (lf 123155772080156)) (node (lf 35736342749201) (lf 614467) (lf 9150666052578913616040) (lf 105565599039546)) (node (lf 15637749927) (lf 44535523139599) (lf 991287) (lf 14630748250))) (node (node (lf 114908697043081) (lf 133602945179827) (lf 53332287348821) (lf 3342711)) (node (lf 50029859659787) (lf 9150449853405299277976) (lf 15101305049) (lf 123155906297886)) (node (lf 123705863954589) (lf 127008023060679) (lf 68726792478765) (lf 117660629778496)) (node (lf 129205167038635) (lf 53331750412305) (lf 16712114361) (lf 16644874360)))) (node (node (node (lf 1368207) (lf 26391433527334) (lf 8265082710607389065360) (lf 3187075)) (node (lf 116560313417877) (lf 9002857885867424759956) (lf 136903762026649) (lf 136349106503696)) (node (lf 121506572181645) (lf 68723570860061) (lf 1941733) (lf 11677491246)) (node (lf 10773348927599370633250) (lf 15638012041) (lf 16175145137) (lf 117661569302606))) (node (node (lf 2885804043) (lf 35737416622097) (lf 7852466261) (lf 3309875)) (node (lf 12282224791) (lf 100617260679318) (lf 120410617757850) (lf 133051108442136)) (node (lf 87971601793174) (lf 35737953509409) (lf 66528037642343) (lf 113261912113206)) (node (lf 15503532199) (lf 14027432139) (lf 68727597867123) (lf 131955757547606))) (node (node (lf 43433863667727) (lf 106114751733905) (lf 5839151127) (lf 3195235)) (node (lf 7969714099905612644488) (lf 106115288719529) (lf 123709890863261) (lf 131951865233436)) (node (lf 35736342732825) (lf 1679561) (lf 59380809154602) (lf 119859250413626)) (node (lf 12416524425) (lf 43435675926542) (lf 843863) (lf 131956428636256))) (node (node (lf 114910844690577) (lf 133053122248883) (lf 66526426882073) (lf 85771570872336)) (node (lf 120409073885339) (lf 32989308665882) (lf 15101206689) (lf 131951999451166)) (node (lf 106113677910161) (lf 14430101703) (lf 132507057873069) (lf 126456722931776)) (node (lf 128655344107691) (lf 62128917192721) (lf 16712016057) (lf 131956831289446)))) (node (node (node (lf 1630375) (lf 97318524510375) (lf 1728595) (lf 3350935)) (node (lf 47830836387863) (lf 3825655831) (lf 9150593986187843240136) (lf 95667712540696)) (node (lf 8117414157133615939732) (lf 106115557187765) (lf 7047274535) (lf 123156980039726)) (node (lf 1482925) (lf 99740291179273090748661770) (lf 7852679267) (lf 126457662455886))) (node (node (lf 95118293082253) (lf 62126769446953) (lf 14295916693) (lf 3195205)) (node (lf 1253401) (lf 35737953558553) (lf 68725987057755) (lf 95667980976156)) (node (lf 1318945) (lf 35737886392352) (lf 136905372803303) (lf 12214640694)) (node (lf 15503646887) (lf 14832771277) (lf 136905641320661) (lf 123159932829786))) (node (node (lf 96217938927759) (lf 8855301943827363070096) (lf 119311441748119) (lf 3342697)) (node (lf 7969822190145161560200) (lf 136901614297257) (lf 995415378645057692) (lf 95668115193886)) (node (lf 53330676293661) (lf 1876173) (lf 129207851638955) (lf 126456320278586)) (node (lf 1400875) (lf 936862535504150670) (lf 2039929) (lf 15435874405))) (node (node (lf 7674638256168252850316) (lf 4094107701) (lf 66526963769369) (lf 102264245534736)) (node (lf 119859250954395) (lf 103916399583387) (lf 106993846205060452603936802) (lf 12214255651)) (node (lf 106113677893785) (lf 1646665) (lf 1080994218402152620) (lf 136352327729216)) (node (lf 12684992683) (lf 123709085573321) (lf 68727262249052) (lf 131957099724906)))) (node (node (node (lf 11342585993) (lf 96768768688270) (lf 133605361361107) (lf 3195173)) (node (lf 47832447049751) (lf 101717107957911) (lf 50583642456090) (lf 113259898847256)) (node (lf 1302559) (lf 103916399599773) (lf 128108608413863) (lf 128654538260526)) (node (lf 1368103) (lf 129207314784459) (lf 134706483585203) (lf 136353267253326))) (node (node (lf 112161729937549) (lf 132503030849709) (lf 16443482325) (lf 3342661)) (node (lf 119307817394327) (lf 66524816023605) (lf 68725987057741) (lf 10469531676)) (node (lf 53328528793629) (lf 12953526433) (lf 136904835915945) (lf 131953610063926)) (node (lf 3825606697) (lf 14832738445) (lf 1117027413064843444) (lf 128657491050586))) (node (node (lf 13892837519) (lf 63225878470707) (lf 118761685926038) (lf 3211639)) (node (lf 50031738724379) (lf 106115288604825) (lf 53332488683552) (lf 10603749406)) (node (lf 53330676293649) (lf 12027736550504451858498) (lf 129207784521898) (lf 136351925076026)) (node (lf 90068884478223274941366282) (lf 1712209) (lf 8121032761) (lf 16108003440))) (node (node (lf 3422740499) (lf 12685058227) (lf 119311441764505) (lf 117657408552976)) (node (lf 121506840682651) (lf 103366643761306) (lf 128658297356515) (lf 14630469667)) (node (lf 106113677861009) (lf 14027399367) (lf 62129655578704) (lf 14630469699)) (node (lf 11879686285) (lf 123709085573265) (lf 2040049) (lf 136355548954736))))) (node (node (node (node (lf 1368201) (lf 8707709976289488486540) (lf 132505178546321) (lf 1843393)) (node (lf 99516339658901) (lf 16443187381) (lf 119311441666201) (lf 128652524994576)) (node (lf 121506840682645) (lf 35738222026781) (lf 958565) (lf 100067235512366)) (node (lf 352291) (lf 15638077641) (lf 16175177937) (lf 16241279043))) (node (node (lf 110511187435657) (lf 62125695688749) (lf 133055538446547) (lf 3326247)) (node (lf 12282175639) (lf 101167352135830) (lf 120960977617098) (lf 126454038577176)) (node (lf 88521357615247) (lf 864795044384964764) (lf 127558852591782) (lf 102266795671606)) (node (lf 127005338443943) (lf 128657491869899) (lf 1099011914909499570) (lf 15369683030))) (node (node (lf 43433863553039) (lf 132503030849681) (lf 5973401683) (lf 3211609)) (node (lf 119309428072601) (lf 106115288719541) (lf 121510733455517) (lf 15369207836)) (node (lf 53328528793617) (lf 680003) (lf 1925227) (lf 12482797626)) (node (lf 12416589993) (lf 43985767317574) (lf 942183) (lf 15369764960))) (node (node (lf 114910844559501) (lf 133603213615283) (lf 53332287348809) (lf 3187075)) (node (lf 50031738740763) (lf 1531963) (lf 15101304993) (lf 15369224222)) (node (lf 88521357598865) (lf 14430052551) (lf 68727060930637) (lf 119859653066816)) (node (lf 129205167055019) (lf 62127843434513) (lf 136905641238745) (lf 1015909)))) (node (node (node (lf 1630351) (lf 26391433527310) (lf 8855446076609906966672) (lf 3260675)) (node (lf 1237015) (lf 1499191) (lf 123709622395033) (lf 9664692240)) (node (lf 121508719730837) (lf 68723839311925) (lf 2007269) (lf 113261375242286)) (node (lf 1417385) (lf 8560262142083443769480) (lf 16174948529) (lf 119860592590926))) (node (node (lf 5033287691) (lf 62126769446959) (lf 14564368595) (lf 3211577)) (node (lf 14429708439) (lf 1515577) (lf 1810525) (lf 136349643374616)) (node (lf 87971601793166) (lf 35738154893360) (lf 62129454243881) (lf 117659958689846)) (node (lf 12282355879) (lf 14832738507) (lf 68727597867093) (lf 133055269191766))) (node (node (lf 10671497359) (lf 132503030800529) (lf 5839052823) (lf 3309923)) (node (lf 7969822190145161576596) (lf 106115288719513) (lf 1008927827197329612) (lf 133051376877596)) (node (lf 53328528777241) (lf 1745097) (lf 58830449360938) (lf 123157785346106)) (node (lf 15637881001) (lf 114912858300615) (lf 843831) (lf 133055940280416))) (node (node (lf 6493974569610265067656) (lf 133053390684339) (lf 53332287332377) (lf 86871082516496)) (node (lf 120409073901723) (lf 32989308600346) (lf 1013430876934635680) (lf 133051511095326)) (node (lf 123705863954577) (lf 15503843527) (lf 130307900154029) (lf 128655746220096)) (node (lf 1417261) (lf 123709085573325) (lf 16711884985) (lf 133056342933606)))) (node (node (node (lf 891803995751956616) (lf 792729753094504590) (lf 102158438002440724053245970) (lf 3293449)) (node (lf 47832447000599) (lf 3691405351) (lf 9150593986187708924056) (lf 100065759117336)) (node (lf 8117414157133615939724) (lf 106115557187757) (lf 6913024039) (lf 11677769774)) (node (lf 1876141) (lf 99740291233316286277107722) (lf 7718330419) (lf 128656685744206))) (node (node (lf 112710479126669) (lf 62126769446929) (lf 14832836821) (lf 3227973)) (node (lf 48932092846103) (lf 66524816023607) (lf 53332555816989) (lf 100066027552796)) (node (lf 18144022470681) (lf 292766964886405152) (lf 132506789404873) (lf 15369420854)) (node (lf 1384489) (lf 15906513101) (lf 136905641320629) (lf 14630559834))) (node (node (lf 113810124972175) (lf 1466419) (lf 119311441649815) (lf 3285391)) (node (lf 1269787) (lf 136901614297241) (lf 1008927826794610844) (lf 100066161770526)) (node (lf 35736342700049) (lf 125358554317000) (lf 129758144512202) (lf 128655343566906)) (node (lf 58827026571307) (lf 114363102478478) (lf 8121131113) (lf 15436914790))) (node (node (lf 7674638256168252850312) (lf 7852204085) (lf 103972048106303450790821912) (lf 105562780467216)) (node (lf 119859250970779) (lf 102816351084699) (lf 106994141352965631956762658) (lf 12482723875)) (node (lf 123705863938201) (lf 5973286983) (lf 1080994217999302828) (lf 12885917760)) (node (lf 11611234445) (lf 132505178595529) (lf 68727262249020) (lf 136355146301546)))) (node (node (node (lf 13490069641) (lf 96768768655502) (lf 133605361377491) (lf 3227941)) (node (lf 10256777044238889312274) (lf 101717107859607) (lf 50583642390554) (lf 117657945423896)) (node (lf 17594266632214) (lf 106115557138589) (lf 127008828350631) (lf 131953073193006)) (node (lf 56628540203047) (lf 129207314800843) (lf 133605898215603) (lf 13825441870))) (node (node (lf 112161730035853) (lf 106114751783081) (lf 14832803989) (lf 3211591)) (node (lf 119309428007063) (lf 35737953443865) (lf 68725987057693) (lf 113260167282716)) (node (lf 18144022437905) (lf 12953460897) (lf 9150666052579048063176) (lf 133053121708086)) (node (lf 7046897705) (lf 15906480269) (lf 991347) (lf 131956025983066))) (node (node (lf 13892968591) (lf 92487031301390908245950482) (lf 118761685827734) (lf 3252619)) (node (lf 32437673615379) (lf 136902151184537) (lf 53332488618016) (lf 113260301500446)) (node (lf 88521357631641) (lf 118211393167559) (lf 1941613) (lf 12483264570)) (node (lf 90068884532266470469812234) (lf 53331750412365) (lf 66528305946681) (lf 16241279077))) (node (node (lf 5570224147) (lf 12148170901) (lf 123709622509769) (lf 119856431841296)) (node (lf 86322065875085) (lf 102816283967642) (lf 133056343867619) (lf 15435874339)) (node (lf 123705863905425) (lf 14564270279) (lf 62129655578672) (lf 15033172035)) (node (lf 15906250925) (lf 132505178595473) (lf 2040033) (lf 16107143280))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1c52403c41f08b5 0x1c2a404c6810462 0x19da405c231046e 0x202e4058671045e) (w 0xd5a406c3e3078d 0x2a422f480f870a 0x204e11683349023 0x47a40ac4750d4d)) (q (w 0x1d740a4881781ce 0x1aaa40cc7c30de2 0x206e3fe87cd08ea 0x1f2240ec3f307ad) (w 0xbea40ac7f1102a 0x39c3a7481f81ae 0x208e1c284969043 0x117a412c4fb0a41))) (q (q (w 0x20a61ec88278016 0xd5a415c0a908c1 0xb0c19a482d890e 0x20c60a484e0905f) (w 0x20ce3f683ed0d09 0x20d637683ed0cdd 0xf6a41bc00d07b1 0xe7c25348398016)) (q (w 0x20f615782a69077 0x129a41fc1c50a89 0xeb44074841883e 0xd5a422c3d91087) (w 0x882423c3f307f2 0x212e0d7884983ce 0xaaa426c269054d 0xf74270484f835e)))) (q (q (q (w 0x214e1ee858290a3 0x1b3242ac22f0669 0x79c36c4857860e 0x23c15348598daa) (w 0xfb40ac84e090b7 0x17042e187a890bb 0x1fc42e687b090bf 0x39c090485f90be)) (q (w 0x1c42431c14910c3 0x1d02432c7230b86 0x1cba433c5c30ba2 0x21a643387b10b8a) (w 0x1ce2422c84507b5 0x1fc2435c5c10b8a 0x21ae43587410b9e 0x6ac29381cf0549))) (q (q (w 0x21be0ec820e90db 0x21c60a481450d01 0xf62439c1b30a4d 0x5bc098487587fa) (w 0x21e6058813290ef 0x106c22e84390b41 0x21f6184832e90f7 0x83243fc2870b79)) (q (w 0xe1422f4881845e 0xc0440f488386fa 0x22160498122903f 0x9ec13548878286) (w 0x222e18483309113 0x210a0b8c1710261 0x6c4291488d885e 0x224616c819a911f))))) (q (q (q (q (w 0x4b2449c0a50261 0xb4c0654895814a 0xd2c30a863c912f 0xdac1e948998c46) (w 0x224616e88909137 0xd5a416c47d1059 0x95c176489d87de 0x1ecc2e18804913f)) (q (w 0x1e742e2872c9143 0x1d942e887289147 0x1b5c2e886e0914b 0x1cbc15b87b0914f) (w 0x17443a148a98eca 0x22b60d882ac9157 0x1ccc39784690e81 0x1da415b87d0915f))) (q (q (w 0x170c3e848b18e66 0x8e40cd48b38f46 0x22de3d3819a916b 0x66a45cc6330695) (w 0x170c3ae48bb8fd2 0x170c37848bd8e96 0x124443448bf8dc2 0x171437844918906)) (q (w 0x185431148c18dae 0x143c2d14615831a 0x862461c5090c47 0x79c2ad48c583ce) (w 0x1dd42df8772918f 0x1ca42e287749193 0x1ccc2e287d09197 0x1d942e48772919b)))) (q (q (q (w 0x234627d8558919f 0x149a469c35f07b1 0x23246ac1a70a72 0x235e144843f021e) (w 0x23663f285c30f4d 0x149a46dc1010119 0x6c411048dd8362 0xc2418386d291bf)) (q (w 0x1d5418386c891c3 0x1ad4189872491c7 0x239e13f808c91cb 0x1682474c4c90225) (w 0x1eba475c5090a1e 0xbe2476c5cd0b8e 0x104a477c31504c6 0xf6c1c288f1875a))) (q (q (w 0x11a439148f387b2 0x12e43da48f58e22 0x104a47bc6c50fa6 0xf6247cc34f06a6) (w 0xc4c19848fb86de 0xc340ec82ee91fb 0x97612e82ec91ff 0x4b2480c5610a95)) (q (w 0x2416052890382be 0x241e0c7819505c5 0x17d2484c36d002d 0x73c1c7490b8ac2) (w 0x243e1ee83d8921b 0x244613d828305f5 0x182a489c1d90425 0x430d89158cce)))))) (q (q (q (q (q (w 0x75c0ed8917831a 0x3bc027867e83af 0x1bcc2d686f083b7 0x183430580009233) (w 0x18362b085fa8c17 0x7b248dc01307b1 0xc04198491d83e6 0x24861118334923f)) (q (w 0x248e15a82b70d5d 0x24963ae81d90e45 0x84a493c3f706ad 0x12bc2fa4213833e) (w 0x13fe28484fe9253 0xf6a495c05d0261 0x157c2fd492d873e 0x24c615b8334925f))) (q (q (w 0x24260e081c91211 0x83a499c22f0b01 0x157c2c049358082 0x24e60cf8210926f) (w 0x24ee0fa81fb0439 0x138a49ec1c10439 0x8b434444e387da 0x24fe104822f0e3e)) (q (w 0x1dd24a0c80b0b01 0x4409942b98572 0xd7c22f494380ba 0x251e2b08580928b) (w 0xf6a4a4c4eb0259 0x130c255494b86d6 0x253e2618356929b 0x1aea4a8c4c3094d)))) (q (q (q (w 0x542304953861a 0xd5a4abc01112ab 0x1743b14959886e 0x2576276813092b7) (w 0x11724afc01508bd 0x65412a496186fe 0x259623c845e92c7 0xd5a446c88d08bd)) (q (w 0x11824b3c47908fe 0x63c172496986da 0x25b61d784a892d7 0xf5a4b7c43106ad) (w 0x13044a74971801e 0x25d62ff877492e7 0x15f24bbc4f10a91 0xfd444e49798ac2))) (q (q (w 0x25ee03083da913b 0xd2c00089150c65 0x96412d89168c67 0x96e13482ac84b3) (w 0xbfa48ac52d0b05 0x22640c6497d84d2 0x25fe1f385809133 0x13f24c0c4b90bf5)) (q (w 0xd4c26944fd8a12 0xfb427044d189a2 0x260e20f845c89a7 0x16824c2c82d1021) (w 0x10742548987887a 0x262e18383329313 0x11824c6c39f07a5 0x10c339496192c2))))) (q (q (q (q (w 0x25b64b684ac931f 0x16a24c8c095023d 0xc24176499384d2 0xe1c1be8526932b) (w 0x266606c8990932f 0xf224cdc3a3094d 0x15842a4499d87c6 0x267e073849e8a93)) (q (w 0x122e247848b06ad 0x123e1c980db093d 0xbe24d0c3930a9d 0x4824d1c2810516) (w 0x36408f49a5808a 0xd5c20c83a0934f 0x1e400180749353 0x26b61b584609357))) (q (q (w 0x8824d7c4b5093d 0x25c41e9493d927a 0x26c600480cc92e3 0x4c24d9c5c10e35) (w 0x26de02b89b582ce 0xe6440e49b98142 0x26f613485a29377 0x1c4a4dfc0eb025d)) (q (w 0x15b42a249c1883e 0x270e2dc85b50336 0xf224e2c3e30af9 0x272602289c787ca) (w 0x47a4e5c0450245 0x14e429149cd813a 0x13824e8c1ab139f 0x11d426e49d387c2)))) (q (q (q (w 0x275e25a84dc93ab 0x1a524ecc4af09b9 0x12d42fa49db8286 0x277e25f84dc93bb) (w 0x26424f0c4b50e49 0xb4c15549e381ae 0x18f41a549e58352 0x279e00d80ca8c7b)) (q (w 0x66c2bb81ad139d 0x27a600a8522939f 0x63c4e189eb8a42 0x13ec2d085b9139e) (w 0x56c19849c386a6 0x1c2a4f6c309139f 0xf7426f49ef8c0a 0x27ce25a84da93e3))) (q (q (w 0x1c6a4fac52d1389 0x17fc38a49f78b9a 0x11ec059845c93f3 0x17042e787230e0e) (w 0x116c009845c93f7 0x27ee4fd871a93fb 0x13724ffc9b30e45 0x27dc3884a0182b6)) (q (w 0x26524fdc9fb1407 0x27fa502c6d501ce 0xf7426d4a078bfe 0x282e02786709413) (w 0x20e2506c5cd0e21 0x23d2507c96906da 0x27d43914a118bfa 0x284e2e0872293eb))))))) (q (q (q (q (q (q (w 0xcc24eec5ab13b9 0xf742be4a158292 0x286617b81e8942f 0x27ea50dc2f90e11) (w 0x17d24e1c7191386 0x173c38349fb8b56 0x15c36a4a1d8e36 0x50c40b4a1f8ce2)) (q (w 0x23c05886950daa 0x1c2422d84610912 0x288e00982aa9443 0xb545108a25802a) (w 0x2834387871b13ea 0x994134819b12e2 0x1c6c38f8719143a 0x27d44fd85a493eb))) (q (q (w 0x15bc1db83b10abe 0xd5c39284b50ad6 0x16024fac7191386 0x118c26d4a2187c6) (w 0x28a6295857c944f 0x27d64fa8a070e29 0xa94515c011054d 0x27d42538712945b)) (q (w 0x270c1ab83bb0762 0x14f44f549f58e32 0xa040cd85bd145f 0x27d427d85a10b52) (w 0x1c644e183570ade 0x1c2c18482ea9387 0x1574384860103aa 0x270c12b859f04d2)))) (q (q (q (w 0x28c6073849c93eb 0x17ec18083091435 0x1c2c4ee85a30aa2 0x12d450e89f50c02) (w 0x25c22a8c55f0e4a 0x14b44e2870f142e 0x157c38f85510e46 0x2822296c7150e36)) (q (w 0x106c5064551896a 0x1c64296856b06ae 0x1b52296c71b1386 0x126a4e2c671028e) (w 0xe4439289dd896a 0x1c544e184150a5a 0x1c4c20f8a0c8a5b 0x17fc38d89c30a5a))) (q (q (w 0x27d64af82ac8a5b 0x14b638d852d1425 0xaaa509c3910935 0xb341524a1b838e) (w 0x28ce1f184da943b 0x126c0fc83910ab9 0x66a51ac3530aee 0x10cc2db83570ade)) (q (w 0x28e60f4855c946f 0x14f451dc1ab0a45 0x16dc13285a2947b 0x1c645178a36947f) (w 0x28be29684fb1386 0x15f429583710a41 0xedc44d870f07c6 0x1c641ab84210762))))) (q (q (q (q (w 0x270c29684fb0abe 0x1c6424c84b5146a 0x14b427d89c3082a 0x28642554a358e3e) (w 0xec41dd856f0aba 0x286627d841d06ae 0x28bc51a85a30e26 0x270c392852d09f6)) (q (w 0xd2a517c9f90e32 0x15144f546378c6e 0x14ac4f54a35831e 0x29061b78528946f) (w 0x20fe290883f0a51 0xdc424c84211385 0x14b438c84fb107e 0x28d42bb4a43945e))) (q (q (w 0x1c6427d8a4306a6 0x27a2521ca2f0a5a 0x168c2de81910a8a 0x290c389841d1432) (w 0x270c38c8a2f107e 0x14a250cc52d09f6 0x28be27d836f106e 0x66c13383a11471)) (q (w 0x28e627d89eb0a72 0x28bc38a88f50aa1 0x17f451c87250c06 0x106c21987130b46) (w 0x15b42b58357083a 0x13ec4e187191432 0x35c24e452d8a5a 0x270e16882aa8aa3)))) (q (q (q (w 0x28661f18a2713f9 0x1382513c11f0da9 0xf8c4f94a2f82b6 0x28e61cd8a0e93e7) (w 0x1c3a4edc9db0da9 0x27f4231871f13e6 0x1c641ab8a390e4a 0x283c50c870e93e7)) (q (w 0x1c4c1ce84a7095e 0x1c7c38c835713e6 0x17a415349f393f2 0x286607382f093f3) (w 0x19c251cc093023d 0x1c2521c70b02ba 0x27cc5014a458036 0x25461ce895093e7))) (q (q (w 0xa9a523c1c50a81 0x1692524c2d7014e 0xd2a525c5b704ca 0xe74253463b8c76) (w 0x16a414085bc949b 0x27cc4ff4a4f8b42 0x57450f49f38bfa 0x13c0984a1f8292)) (q (w 0x19c4529c0af14a3 0x4d40a4815d0daa 0x27ce4f989fe94ab 0x137a52bc0450791) (w 0x118c26e4a59896a 0x280c23d89fc94b7 0x37424f49f393e6 0x110e04484429407)))))) (q (q (q (q (q (w 0x4ba52ec47913f9 0x3a452fc12d0016 0x298e056813094c3 0x27cc4ff4a6580ba) (w 0x27fe050892a93e7 0x27f2533c3a10aad 0xe7c5074a698872 0x29b621b89fc94d7)) (q (w 0x7a2537c4c11075 0xe8425482f7146a 0x10f42da883f06de 0x10f62d485a106a6) (w 0x28d617981f503d1 0x10f638c86030879 0x1c6421e85ff149d 0x27cc46884fb0aae))) (q (q (w 0x27f4432443d8a5a 0x29c62d085b50872 0x29c2539c36b08b5 0x2032538c9f309f6) (w 0x1c6441f8a7586b2 0x27aa53bc70f0e3e 0x17862d08a770bc2 0xe6c2f085fd149d)) (q (w 0x10f438a8a7106ae 0x13ec2ab83910e32 0xcc221ec52d13e6 0x5415645e18586) (w 0x29c61ac83ca93e7 0x16ea53bc2b50669 0x143c43f45bb8a1e 0x16f628785bc90ff)))) (q (q (q (w 0x150229fc50b0a7d 0x142c2a245418a16 0x15de28685768a8b 0x15d22b9c50d0ae5) (w 0x142c2a145758a1a 0x7760c381dc8a87 0xe5a1aec34306b9 0xd141ca4397868a)) (q (w 0x77e0c381de872b 0x16ca299c5050a65 0x62413045b38a0e 0x97e0c4825e84c3) (w 0x68220bc347082d 0x62c27b4185830a 0x13d60c584f48343 0x279227bc18b09f1))) (q (q (w 0x61c0eb44f9814e 0x75e3088000830f 0x2308c6130001 0x186c0c640018c1e) (w 0x184e30e818c8c1f 0x63230dc61f0319 0x18d41a5418d8c42 0xd2e31c834a8c3b)) (q (w 0x174a30fc6610ba5 0x198c2e946218cba 0x174e33285d28c6b 0x189231cc6670c95) (w 0x19a432646258cce 0x184e33486128c97 0x186a30ec6690c39 0x197c31b461b8cbe))))) (q (q (q (q (w 0x632b80008c6f 0x185a1a5c6570695 0x19240eb46178c92 0x18ee324863a83af) (w 0x18aa313c6310c4d 0x18c4308462b8c62 0x6861a481a08c23 0x13da27ac34909e9)) (q (w 0x140c0d044f78692 0x13d628184f48343 0x140227bc50309ed 0x51c4d245018a12) (w 0xdbc2ff883e8a07 0xd5c20e83a10c06 0x19260da826a8c63 0x20fc326c3710841))) (q (q (w 0xd4c1ce86030bfe 0x155c21e87190c62 0x18c6503852d09f6 0xab232bc29d1111) (w 0xe4c24d465d801a 0xbec0fa81ea8cbf 0x207c24e466185fe 0xba6174854c8cc7)) (q (w 0x18b2332c3090665 0xe644b8466783ae 0x207e21889868cd3 0x261e2d184330b51) (w 0x1b524f2c3930a91 0xe941e94a798242 0x29f62a4871e94f7 0x132c53fc8e50bf5)))) (q (q (q (w 0x2a063928561095e 0x1c74392860314f9 0x2c4502870894fb 0x95c2e287071326) (w 0x117453e84f1130e 0x266c389839310ca 0x2a0439285ff0e46 0x1c2c301871f0e1e)) (q (w 0x1c7438c83570c0e 0x13c42a447098c62 0x29f620d8864940b 0x11e44324a818bfe) (w 0xd5c54087091507 0x1852384c5ff0e32 0x29cc4324a818622 0x2a0e2ff8a830bfe))) (q (q (w 0x2a0a542c36f07b5 0xd5c503870914fa 0x2602384c5ff0e32 0x12e42474a7d861a) (w 0xf7420089409507 0x19c4405897e9283 0x12bc2668a7e92ff 0x25fe0bd897e94ff)) (q (w 0x239635a88e51301 0x250453f84ef12fe 0x180c385871f0ac2 0x18c438e87090c0e) (w 0xebc44d88649283 0x2394385497f87de 0x1a54405882e91cb 0x1c2c472817702f6)))))))) (q (q (q (q (q (q (q (w 0x25fc27781350e46 0x180c2ff871f0ac2 0x250438783ef0c0e 0x18c438e8709140e) (w 0x25061f38a5691cb 0xaaa4bfc4f10b51 0x73c2a24981836a 0x29fe0da82ac94af)) (q (w 0x1c3a543c4f113c9 0x2a261c883931136 0x1c641b88a05107d 0x13a454485ff0e3e) (w 0x2194318871d140e 0x1692472c8e50bfe 0x180c4724a07882a 0x95c20a897e91cb))) (q (q (w 0x2a260a0899092ff 0x20f2472c8e50e49 0x274091483d84ae 0x293c1c889769517) (w 0x1584432841f094e 0x1c6430187250e3e 0x130c1a986310e3a 0x17fc38488e50e26)) (q (w 0x1c261b884608c63 0x15da472c0dd0939 0x2a3e2ae8a8d83f2 0xb0c19b4a918aae) (w 0x2a562df87229527 0xe7c2554a978e42 0x2a6e15783349533 0x25764ae801307b5)))) (q (q (q (w 0x224a54ec4a512e1 0x2bc0984a9f82d6 0x2a8e1c983c69543 0x159e2b485671131) (w 0x15a616181570669 0x1c42552c0950245 0x171c38d4aa78b92 0x2aae06b84a89553)) (q (w 0x2ab61c880d70955 0x47a548c39f1521 0x12e424e4aaf811e 0x22c08d4ab181b6) (w 0x2ad600784609567 0x168255bca130aad 0x105432f4ab989fa 0x117255ec71d1577))) (q (q (w 0x105424d4abf814a 0x13ec20a8ab69583 0x105422d4ab7887a 0x2b0e406849b06b2) (w 0x137a562c42508b5 0x105424e4ac7826a 0x1c2c52a84dc9593 0xd942904acb8c0a)) (q (w 0x2b3e16482a6959b 0x2b461b881b50a51 0xd741e34ad389f6 0x20461b8881086bb) (w 0x2ac22e8ad31579 0x17042e2871b0e0e 0x118c47a84750d2a 0x2af654a87210e46))))) (q (q (q (q (w 0x13ec5274ad39466 0x1c7c565886495ab 0x155a55ecabd15a6 0x2ac22f4acb89f6) (w 0x2b5e1b2852695a7 0x2af256cc13509c1 0x107421e49e193c2 0x4ba55ec71906ae)) (q (w 0xe742ab4adb809e 0xdc44154add8ad6 0xf1c017839695bf 0xecc038402f8796) (w 0x2bc05489da878f 0x2b86059870893b7 0x1c1c3908ae3883e 0x17042e285bf0e36))) (q (q (w 0x278438988650e46 0x2b9620f89fc93c3 0x2af232ac6150ca9 0xd9422d4abd873a) (w 0x2ba601281d295cf 0x14b40fc834d0aed 0x2bae27d8acb0aba 0x6d4576c3690a51)) (q (w 0xaac1b48a5695df 0x2b4578c5290a46 0x2bd61f184e095e7 0x28b257bc2af0661) (w 0xa2c2de4af990fe 0x2b2c1d78a6695f7 0xdc422f4afd89f6 0xbf413e826c95ff)))) (q (q (q (w 0xe444064b0185fe 0x2c1606b889e9607 0x21f2583c4a90b4a 0x17e2584c2350582) (w 0x8d419745df8bbe 0x16c42d785670582 0x15da2b3c5fb0bf2 0x16be2ae855703ca)) (q (w 0x2c2e1a783651589 0x1c1c1b280b308bd 0x1c8c2e085c50e36 0x219454b863108fe) (w 0x27864f08715152f 0x48a586c3910955 0x9a41524b0f811e 0x196e30a865a9623))) (q (q (w 0x2782589c4bf09bd 0x17243904b158bfa 0x13242638356962f 0x2c6e0758a5e9633) (w 0x155c2ae83bb1519 0x2c760578afe951b 0x149a58fc4e108c6 0x2c7c36a4b218bd6)) (q (w 0x2c8e057845e963f 0x1c7c1f18b1f1551 0x4b258ac721162a 0x282a58fc13513b6) (w 0x2bc35a813102a6 0x2c5409a8b1f01d6 0xf8c26f4a0b8daa 0x2c5c5058710962b)))))) (q (q (q (q (q (w 0xd9c22f4a0b8e2a 0x282e5058712963f 0x2b6e075816115b5 0xab4155827b04dd) (w 0x2b4593c1b5164b 0x2cae2fe871e9653 0x1045384b2d87c6 0xd5a597c13308be)) (q (w 0x7a2598c48508f6 0x2cce2ab855d0ade 0x148259ac4631061 0x14ec5664b378a76) (w 0x2ce60598afe959b 0x1c4439085cb0e0e 0x1c2c1f185c9166a 0x1c842fe86010e3e))) (q (q (w 0x282e4f08a0b0e2a 0x124e249848d06ad 0x282e3908a0b1551 0x203e21b83b5101d) (w 0x138259ac423094d 0x2cb426d4b3b88c6 0x9b613682f8967b 0x282e50585ff13c1)) (q (w 0xf8c59fca5509bd 0x17f4300871f0e16 0x278458b87111683 0x1c545058725096a) (w 0x2c5e0ae84de9417 0x282a5a1c02501a5 0x25e2505c9e10bfe 0x14d438f8b4587c6)))) (q (q (q (w 0x2d2627d89ea968f 0x2cf24fcc9f90b45 0x27044f08463096a 0x17343888485087a) (w 0x282c2f58b490e36 0x14b455b49c193c2 0x14b639284b50a76 0x2ade21e838108b5)) (q (w 0x1c9425a8b4113c1 0x14b438d8a0d1683 0x2c0a296ca0b13c2 0x1c6c4128aeb06b2) (w 0xf8c59f87110b9a 0x17f4300871f0e16 0x282c4f084b50a5a 0x107c55b452d8e4a))) (q (q (w 0x14ec55e8aea956f 0x1c442e6871b0a6a 0x2d2438d4ab7956e 0x2adc57287110b9a) (w 0x1c944e0852d0e26 0x14b6505871513c2 0x1c7c51984491019 0x12d45a087110bfa)) (q (w 0x1c741c989e10e4a 0x2cf24e0c52d0e2a 0x2ade38a89e108c6 0x1b540a18b2d1675) (w 0x1224254869501d6 0xf8c5144abd883e 0x1c742b087151453 0x29c4c04aeb8a5a))))) (q (q (q (q (w 0x2cb61c885489607 0xa9259ec71d094e 0x13c459e859f036a 0x1c1c57585ef13d6) (w 0x1c442e6871b0ba2 0x12bc25f86b5157a 0x14b44e08713156e 0x2cac4f08a0b0e2a)) (q (w 0x1c2a55bc9e10e4a 0xd5a55ec601167e 0x11ac5174aeb876a 0xb5c16886950e16) (w 0x27842958b46945f 0x9a417d4b3d8e36 0x28be51789e0967f 0xd645a0c1b50a4d))) (q (q (w 0x24a42538391101a 0x173438d85d10e0e 0x16ac38e85610e22 0x24a42cc89ea9253) (w 0x1c6c1f18a2f0be6 0x17342e88707167a 0x27845058ae50e22 0x2784595871d0e4a)) (q (w 0x14b44e08713156e 0x99c2d2452d8e2a 0xd403749298b6e 0x282e21085a09383) (w 0x2b32517c2691459 0x17fc2964ab789f6 0x584097452d93c2 0x2a341a98b3493c3)))) (q (q (q (w 0xdac2904acd9522 0x15c4ed81309657 0x50c0ac86d50ce2 0x1a544eb8b3d826a) (w 0x1c3c55384630912 0x15c0974b478a5a 0x1b5435a867101d6 0x4d40a1814f02b2)) (q (w 0x2d2e217883a80af 0x2d3634a8b3d09b9 0x29e6020805d14f1 0x19c25a3cb470e41) (w 0x57435a86d515b6 0x1c4c26e81550292 0x1804392870b168e 0x7a25a3c71508c6))) (q (q (w 0xdb44144b4f83f2 0x117c00885289053 0xf5a5a9c36b16a3 0x27c44144b5580a6) (w 0x1c3c52a871516af 0x1c2c5a387150a5a 0x287c47d4a558c02 0x1c8452a8aa6968f)) (q (w 0x2b361cf8acc94ab 0x2d325accb190955 0x10dc5a54b4d905a 0x2d6e1cf89709697) (w 0xe7c41d8a9d0955 0x2d761b58836953b 0x11825afc5ad0bf1 0xe4424d89db082a))))))) (q (q (q (q (q (q (w 0x295454a49db87a6 0x8d430a4a558e42 0x2d1c3854a958466 0x2d8602983d8968f) (w 0x1740994b6386de 0x20a4244869496cb 0x19642d94b3d967a 0xdb422f46598c76)) (q (w 0x2da624480ab16cf 0x2dae2968b3d0e1d 0x1b5434a80a3136d 0x1804385814902b6) (w 0x26dc2e88706936f 0x1c44391852d0e1e 0xf741f6867116d6 0x1c7c38a84dd09b6))) (q (q (w 0xebc4ac4b6b8e46 0x136c1ee89da96db 0x14b4387836b09ba 0x17143834b6f8e2a) (w 0x1c4c20f89ad0166 0x1c3c5b58a5516de 0x2dac2ea88650a5a 0x29ae20f8a6a96df)) (q (w 0x2dae5b58b6f1365 0x2af641483dd1579 0x14a42e881b50e0d 0x290a5b7c4fb06de) (w 0x137c4dbc9b70c02 0x15241c88b5496e3 0x19c431d864f0342 0x2dc41ee83ed07d2)))) (q (q (q (w 0x1c1c2c9870d0e2e 0x119423385110ba2 0x1c3c2318abd0e22 0x2dbc38e87250a5a) (w 0x1c8c55e87110e3e 0x1c5e296870f08c6 0x19622d9c65b0b65 0x2d5a13cc279085a)) (q (w 0x16d42d0465b936e 0x9e42fa49b78836 0x196c38842798bf6 0x118c2e785cd0e0e) (w 0xf622fac71b0e46 0x14c32dc3f906c6 0x1c3c38b85f4957b 0x2dac52a87150a5a))) (q (q (w 0x1c1c1b58ad28beb 0x1a542e085c50e36 0x118c2ea88f508ea 0x1c545b5852d0e1e) (w 0xe6c40e45f58bea 0x2af402983570e2f 0x137438a481d8e32 0x10f422983d2957b)) (q (w 0x10bc21e4b558736 0x2d5e1cd83d2887b 0x1c8a493c3f1124d 0x226a5b5c5f50bfa) (w 0x2b044d64b6f874a 0xe441cc80a90e26 0x276c3894b719136 0x293c26e8453083e))))) (q (q (q (q (w 0x2d5424b8b7109fa 0x1c5438c834d06a6 0x1754296870f14aa 0x1c645a6846316d6) (w 0x118c296870f0e2a 0x276e23187151412 0x125255ec4631579 0x18145a34b4d8712)) (q (w 0x10f424a4b478e2a 0xf6450f89ee887b 0x10bc55c49ef86fe 0x27bc24a843d0872) (w 0x14b43878abd168e 0x17542fa8a550e2a 0x118c50489db16d6 0x106c493443d8e2a))) (q (q (w 0x276e38c8a731052 0x26ca4f7c35f14f5 0x26ce296870f13b6 0x1b524edc27d04d5) (w 0x52434a86711372 0x1814385815b02ba 0x23d4296870f09ba 0x1c5421e89b30baa)) (q (w 0x10f65b585f514aa 0x168a2fac3af12dd 0x285c5ae496f84ae 0xdac59585290a56) (w 0x1c6c29a8b2a9367 0x26e62df85c70e46 0x1c4c25788511539 0x1c3c38a843d096a)))) (q (q (q (w 0x26cc38d4a098a5a 0x1c7428085c70ac2 0x1c84296870f1412 0x2ccc54849b38e3e) (w 0xf6c0058aff09fe 0xe7c25580ed06da 0x171c5a9871a9413 0x26cc2318a090a02)) (q (w 0x1c4c25f86b5095e 0x1c5421e8725096a 0x26ce390852d0e1e 0x13fc47c80531509) (w 0x2a741cf8acd166a 0x1c844d98aa6942f 0xf7427087149367 0x1c3c21e84af153a))) (q (q (w 0x10645088a1f8a5a 0x20ec1f883f706ae 0x1c4c2578719153a 0x1c3c38a843d096a) (w 0x26e4388483b8a5a 0x14042e4852d0e1e 0x1c844d987251076 0x1b5455789689077)) (q (w 0x107c25480d701d6 0x1c3c25f86b5095e 0x12d4389883b0a5a 0x26ce38a843d0e4a) (w 0x1c9425a8a1f0e25 0x29024dcc715087a 0xd8c5a04a11836a 0xe6420e83570a76)))))) (q (q (q (q (q (w 0x287e38c84ab0952 0x15241c88a7907b5 0x13c450f80d706de 0x174438d87071422) (w 0x1c4c25788650b9a 0x1c5421e8725096a 0x1c4441d852d0e1e 0x26e438e871f1366)) (q (w 0x6d41b785268e3b 0x1c7429a87071373 0x26cc38888650ba2 0x1c444fb852d0e1e) (w 0x3ac513471d9366 0x1c6c3838a1f01ae 0x1c3c2e685d10896 0x1c4438e88f50a5a))) (q (q (w 0x1c4c35a883b1366 0x1c5439284b5097e 0x109238ec43d095e 0xe2441f483b885e) (w 0xd8459b49b38a42 0x287e269867093ef 0x14c4dd865b06ad 0x1c4232dc719083a)) (q (w 0x16fc2e48723167a 0x1c442448b52944f 0x1c8e2df85c90e46 0x282252ac9bf0da9) (w 0x1c72504ca171696 0x14b43878715144e 0x20744e24a178e42 0xe7c50484ab01d6)))) (q (q (q (w 0x1404391481d8e2a 0x12fc35a84af103a 0x1c4c38e80570d2a 0x1c3c38a843d096a) (w 0x1c8e39287210a5a 0x20761ff86051485 0x285c40e87231551 0x1c5438e852d0e1e)) (q (w 0x1744e247238e42 0x1804432481d80a6 0xf3c0a489850e16 0x2b6c4dd84a70daa) (w 0x15c34a87190cb6 0x51c338881d11f6 0x207409a89bf0daa 0x12fc35a87230e3a))) (q (q (w 0x1c9425a8713095e 0x14b43878715087a 0xf641b68a0c8cb7 0x1c3c38a871d103a) (w 0x26ee32d871b0a5a 0x1c642e689850e21 0xd5c20e84a7079e 0x1c6433883f307f2)) (q (w 0x1c8c38e80570d2a 0x12d4389852d0e1e 0x10f425787150e4a 0x4d40a38a5480af) (w 0xfe402b89ba87f3 0x12fc35a871d103a 0x10f439284b50e26 0x1c6c296870f0e2a))))) (q (q (q (q (w 0x17fc54b40578cb6 0x277c35a405780ae 0x10f61f1858287f3 0xfe409a8179143d) (w 0x14b6051813087f3 0x151232dc1d50a95 0xf2338c3890396 0xfb426f46958766)) (q (w 0x1c3e27d883e8d6b 0x79c10f81b309f9 0x1c6e05781328e33 0xf641b688af09b9) (w 0x1d0c25f84df07ba 0x1c7630185fd0e66 0x1adc391c4bf0e85 0x20761f2867302c2))) (q (q (w 0x21aa4ddc4b50e85 0x4c24e2c86906d6 0x1b5c34b804f0142 0x5740a4815b0ce6) (w 0x7541074a09826a 0x285e241845e941b 0x284098800f10d2 0x17fc4334a1f8bfe)) (q (w 0x1cf43028728944f 0x1382521c231045a 0x282452ac3cb0892 0x1ca4300886694f3) (w 0x1ccc1f2873314f2 0x13c3968673144e 0x1c9a53cc04100ba 0x1ada53dc6b71316)))) (q (q (q (w 0x138254bc16113be 0x1c1a54ec3e51412 0xb0c3a04aa780b6 0x2ae657a872c9553) (w 0x13c34b85690ce5 0x17fc3a08127143e 0x1ca4301873d045e 0x252422f45698c0e)) (q (w 0x1cbc2b4800b001e 0x29434b456994f2 0x118c56c812c9293 0x29e4397800b08be) (w 0x17439683e5001e 0x13c33985690e66 0x290c1f28914943f 0x181439e86010e82))) (q (q (w 0x117c2318a9d0e52 0x19cc007872f0016 0x1ccc02e872d009e 0x32a55eca790ad2) (w 0x64416e834111b6 0x19c41c484970a8a 0x181455e87390a4e 0x49c54e87290c02)) (q (w 0x19cc231842f143e 0x3c230845f0e5a 0x174027800d0006 0x1cbc2b487330016) (w 0x2cec22e412794f2 0x236e0f382fe8ad3 0x117a093c127154d 0x2c4c3994a1f94e2))))))))) (q (q (q (q (q (q (q (q (w 0x1adc0938131026a 0xc4c5494a718e86 0x5ac39487410d2e 0x4d453886070bfe) (w 0x1d0c35b81270262 0x13ac270873294e3 0x87c00a845f08c6 0x29c41118a430e0e)) (q (w 0x29c60938131026a 0x1d0453cc47513ad 0x8dc39e85fd0e86 0x2a7633287429527) (w 0x1cc439386971526 0x3a40af87330e52 0x29c40b2816301d6 0x29c60938131026a))) (q (q (w 0x2a4e35b80eb0e61 0x1c1c553c011043d 0x252255ec2231486 0x13643a088af08ea) (w 0x2b3627d855c9293 0x137425f89bf0d6d 0xc4c3a14ad98e62 0x2cd62ff886895b7)) (q (w 0x1d0c09389d715b1 0x2cd4399815b08d6 0x1a5c057872f024a 0x91410f4ad98142) (w 0x2cf63008868966f 0x2b660578ad90e52 0x2d061ed83f30749 0x2112391c72309bd)))) (q (q (q (w 0x25a41b6845f085e 0x11ac54b8742968f 0x4d439b8b470e5e 0x1ccc09881670d2e) (w 0x2a5a5a9c12710ee 0x17f43a1874108ea 0x1ccc0b38697026a 0x49c56c813110ee)) (q (w 0xf8c3914a978ce6 0x2d4c3968a970e7a 0x1ccc0b086b7026a 0x49c56c813110ee) (w 0x1c7439647238ce6 0x137c1f683e50e7a 0x17f45a388ae8e3b 0xfb41f2873d0e5a))) (q (q (w 0x1c8a54bc4d90e6e 0x3a43934a7194e2 0x1c7456cc6650d6e 0x17f43a1873d046e) (w 0x49c54b8a71115e 0x137409284d90e46 0x75417741259376 0x88c5218707043a)) (q (w 0x1c9c35b83070666 0x49439880ef01d6 0x49639180d7024e 0x1cbc38ec46b09b9) (w 0x4c40508697015e 0x290e4dd8127024a 0x1cc44df80ef14f5 0x4940988abd1486))))) (q (q (q (q (w 0x2a4a092c723024e 0x1cf2521c4bf096a 0x290c39186050d6a 0x49609287290e86) (w 0xc4c35ac2370665 0x1c8c301873d0e86 0x49439986070e52 0x1cf411b874315b2)) (q (w 0x181c39487230c06 0x1cca092c1250e66 0x55c0ac87290c0e 0x290c05086969487) (w 0x1c8c09281350262 0x138c39e4125824e 0x12fc0b686730c0a 0x25243a181630d6e))) (q (q (w 0x4bc09a86010266 0x181c3998127024a 0x1c8e23584e089c7 0xf64396881d09b9) (w 0x11ac009813507ba 0x2bc39780a10d2e 0x49c092812f0266 0x28434b846b09c2)) (q (w 0x2bc397812f026a 0x207609381250266 0xc4c1618237066d 0x1d0439e86730d6e) (w 0x180c0b781650e86 0x1a5c40e87330bfe 0x4bc09a81330142 0x138c3948127024a)))) (q (q (q (w 0x49e026820e824b 0x184219bc22f0665 0xcc206fc0df01c6 0x17e2271c2bd061e) (w 0x2076187833104ee 0x252611282290c1d 0x6cc29485550441 0x38407281d69487)) (q (w 0x1334265835681c3 0x894114818c81cb 0xbf413e82fe94e3 0x133456d86b694f7) (w 0x2a5e301873c9527 0x168255ec5fd0e79 0x87a21cc439085e 0x8b43324ad980a2))) (q (q (w 0x13ec21c4adb82ba 0x2d5640b872696a7 0x253a5aec42f0841 0x2474110494f886e) (w 0x91c10f491d843e 0x2dc609286d696d7 0x4ba5b9c00f043d 0xeb41d24b7582ca)) (q (w 0x2de61f284e096ef 0xe825bdc26705f1 0x15745bec5590762 0x2e0639b819a96ff) (w 0x2e025c1c00900e1 0x2a3a5c2c321063e 0xd5a547cacb09f6 0x13ec5a989eb0712)))))) (q (q (q (q (q (w 0x99c2db85a296a7 0x4c4007845e970f 0x2e2e0d382189713 0x2e3610e800d0431) (w 0x44c08a82010079 0x2e461c9849e971f 0x2e4e16c82dd1701 0xd5a5cac0db0241)) (q (w 0x17bc22f4b9786c2 0x12243514b998556 0xa2458c2b51162 0x1aca014c0c9039a) (w 0x7642a54b9b82a6 0xdb402983d4973b 0x2d861b68b60973f 0x117a5d0c3f707a5))) (q (q (w 0xeb42064ba38022 0x2e9e13e8326974b 0x2baa5d4c83b08bd 0x2bae25684ab0862) (w 0x9aa5d5c18f03d9 0x2eb62d485a10502 0x25ec5bbcb7707b1 0x223644683d892f7)) (q (w 0x16a25d7c5650bed 0xa042d44bb1883e 0x245a5d9c41f0b42 0x9ac2d4491783e2) (w 0x19925dac41f1766 0x6c41554bb7846e 0x2eee05681329773 0x1a825dec15b14ed)))) (q (q (q (w 0x5444c54bbf82b6 0x22c645887329783 0xdb44b4842f08bd 0x2f161c8854e9787) (w 0x155a5e3c0af0259 0x149a5a7c55d169e 0xdac2944bc98712 0x2f361b283569797)) (q (w 0x29da5e7c52b0afd 0x2cac3eb4a77845e 0x26b25e8c5090a16 0x22361b5894b111a) (w 0x2f4e21784531089 0x2f561c4838108bd 0x8425ebc2230cc9 0xc1c19b4bd9808e))) (q (q (w 0x2f760ec82ea97b7 0x15da5efc5610a99 0x345924be18406 0x34007852897c7) (w 0x2f9e117820e97cb 0x220e1a6888313dd 0x8324f7c0130a51 0x75449a4be9833a)) (q (w 0x2fb605682aa97d7 0xbaa211c4310845 0x17447d4bef84ae 0x2fce116833297e3) (w 0x2fd611082f70559 0xec62ac83b10ab9 0x2fde023804d0cdd 0x2fdc36f80430cf5))))) (q (q (q (q (w 0x2fe61f3858297ef 0x24c5fdc04d0245 0x2ffe4eb876697fb 0x19da600c03700f1) (w 0x300e3b486db028e 0x4b24a6c39d1299 0x3643664c0581d2 0x1562603c7590dda)) (q (w 0x17443d04c098ada 0x2743b24c0b8e62 0x157425283a0981b 0xbf2607c2f70762) (w 0x2f861d8855917c2 0x30461c283870be5 0x304e3b1804d0db5 0x168c2d08c0f17c1))) (q (q (w 0x30563f0819a981f 0x66a45ac23f1169 0x16c0984c178ea6 0x2e3260dc0a11833) (w 0x1b9c0cd8c1d83c2 0x30862188424983f 0x251a611c6e70335 0x12e43064c2587ce)) (q (w 0x30a60f0819a984f 0x1dac0cd4c2b8ed6 0x6bc05382ac985b 0x168c4c3887e985f) (w 0x30ce02d821e9863 0x30ca61ac4b50c19 0x16c0994c37847a 0x9ec14d82e29873)))) (q (q (q (w 0xf9426f4c3b8386 0x30fe1b78016987b 0x31061c683830a4d 0x14a2621c393135d) (w 0x13ec2914c4589f6 0x312614182f8988f 0x312e0e381c30431 0x2472626c16714a1)) (q (w 0x10c42104c4f80b6 0x314e01180cc98a3 0x315611081e31239 0x315e0f0893b05f9) (w 0x85a624c27b1891 0x1e6262cc1c70386 0x1b4a62dc3e507da 0x88262ec4b5096e))) (q (q (w 0x5ac0984c5f835e 0x60c24082e498c3 0x1b4423a869098c7 0x1f0c23a86a098cb) (w 0x31a65ea854298cf 0x1682635c27b0559 0x682636c45d0bd2 0x2a82637c6150ca2)) (q (w 0x545d44aa180aa 0x25b41d14c7192ae 0x2bc61c4c73895a 0xab263ac0ef1873) (w 0xe2c0144c77835e 0xe2e0748c388053 0x2ad260cc0b11831 0x3bc5d4c00f1752))))))) (q (q (q (q (q (q (w 0x1b0c25f87c498f3 0x11c1e54c5d98ba 0x31f630686ea98f7 0x2dfa63fc3ed14b1) (w 0x440984b7f83ce 0x281e2d58a069903 0x1352641c5a50ee5 0x23da642c34d069e)) (q (w 0x18343cf48f798ba 0x321e30687be98bb 0x1baa644c4f10a95 0x6cc10f4c8b8ac2) (w 0x2b62647cbe5191b 0x7846118c91834a 0x324c028821c9927 0x85e02882169927))) (q (q (w 0x3256200840506ad 0x307a553c00b154d 0x325e0ff818f032a 0x104264cc1e31811) (w 0x312a207c40f069a 0x308a208c18f03da 0x2f1264dc24b049e 0x101c1ab4c9d83b2)) (q (w 0x328607684a8993f 0x73c651c3890a89 0xac17745f18be2 0x1b8a015c1d9041e) (w 0xdfc4124ca5896a 0x73c1554ca78712 0x32ae1b888be9953 0x1b92656cc31054d)))) (q (q (q (w 0x14f44f44caf8c06 0x13ec56581f91846 0x203437249e99956 0x1bb436f83590bfe) (w 0xec44f483910bfa 0x16d41b786e706ae 0xda427d8cab0b6e 0x9942e886d693d3)) (q (w 0xaaa658c4fb0b46 0x168c1358cb38bda 0x303a65ac4fb13d6 0x32c46118cb503ca) (w 0x4c4f5853d0a6a 0x27a41b886e1002a 0x27a6655836f09f6 0xd5a607c5fd17c1))) (q (q (w 0x2a3a655c56b0a6e 0x32ae6558545069a 0x2e1c658c1b303d1 0x168c1338cb0996b) (w 0x32c42dc8caa9963 0x7e42a98c23196a 0x13ec29481c50dce 0x2302655c9e9104a)) (q (w 0x14a40ca8cb5036a 0x1082658c4fb13d2 0xd5c1ce8ba30866 0x261c2de853b0bce) (w 0x2b2c37386490b46 0x32c461181e51956 0x209427d8529038a 0x192429445e793d2))))) (q (q (q (q (w 0x19242f385a88c93 0x7146588c2303ca 0x27a441284fb0a52 0x6c464b826a8bcf) (w 0x8c42bf4c97832a 0x1b545f280730cde 0xe342de85a3192e 0x14ac2a2834f070e)) (q (w 0x27a44128529038a 0x7fc0ca86ed0abe 0x15641d88577040a 0x229a36ac4fb0bce) (w 0x209429d8357136e 0x13ec2f383b113d2 0x9a43244c978dce 0x14ec1ab8987192e))) (q (q (w 0x1b9c2bb81950daa 0xec42ac89e9104a 0x20942c284fb0bce 0x13ec2f3855913d2) (w 0x19261cf83d68bcf 0x1b561fe805907ad 0x151247ac8f50e29 0x11b435149e9870e)) (q (w 0x11ac3e8446d88d2 0x1a7a236c46d0d5e 0x11b43d887a308ea 0x32ae25b88e4992f) (w 0x1e32658c3930ff1 0x1f3a65ac69d08d6 0xa9265bc6ad08d6 0x341554cb984de)))) (q (q (q (w 0x32f60518cbb8262 0xc7c6114cbf82d2 0x179c3774cc18642 0x16fc662c6e91987) (w 0x71410f4cc78b82 0x8dc2c04cc98396 0x333609b8a389997 0x21c4337815d0dc9)) (q (w 0x1cf41f1872c90e3 0x9241268b80999f 0x23fe06c88fe99a3 0x334e18680d905d9) (w 0x253a66ac04d0e59 0x11545ae494f88fe 0x291e2858a4699af 0x300a5c9c2cf1725))) (q (q (w 0x284626487190e2 0x31360598c769807 0x293a458c3291161 0x141c32c4a4f91d6) (w 0x31de0aa89de8cb3 0x32a266cc00b1569 0x31c6314ca9838a 0x336e0ad85e098c7)) (q (w 0x31ea4bdc06112f5 0x1b4a63dc35b07ca 0x168a66ec7d3027a 0x2c9266fc9870b7a) (w 0x4c2934ce1835e 0x1e7c1f2868e99c7 0xb34163819a99cb 0x33a60d7821e99cf)))))) (q (q (q (q (q (w 0x1512675c14f0d75 0xaaa676c52315da 0x28c0964cef8016 0x33ce0f4855899e3) (w 0x2d7a32ac6550a65 0x6bc5f64cf5895e 0x1a041f3879099ef 0x21de02a887699f3)) (q (w 0x1bc267dc05f1235 0x9941524cfd8c02 0x15641d8857699ff 0x340e3f2819a9a03) (w 0x15322d3c5b90b4d 0x7ac47745b98726 0x2ac1534d05832a 0x34261348c309a0f))) (q (q (w 0x342e66f81ab09f9 0x259a686c2691622 0x14ac2924d0f899a 0x344e2b0857e9a23) (w 0x66a673c50919cd 0x98c0cd4d158a12 0x16ee21985ba9a2f 0x2e3268cc05f043d)) (q (w 0xcfc5c64d1b83ce 0x107c2d04d1d83ce 0x348625f8b149a3f 0x1832691c0ed0955) (w 0x257c1554d258626 0xc7468b4d278156 0x882694c2ff05fa 0x9a417c4d2b80a2)))) (q (q (q (w 0x6a468b82a69a5b 0x17c1104d2f8022 0x11841bf89589a63 0x8dc612495988ba) (w 0x34d62fe86ec9a67 0x13f469bc3710a4d 0x33be0068cee9a73 0x34ee68081ff0ab1)) (q (w 0xa9269ec2310cdd 0x6a46114d3f8362 0x6d46764d41862a 0xaac0d58d169a87) (w 0xc5c6a04d45854e 0x127450385f89a83 0xb346a082a4940f 0x350618b83151846))) (q (q (w 0x1bc26a3c0b30555 0x1b9425f860116be 0x350413486ef0c0e 0x1bcc18c86b30602) (w 0x35262e786e89a83 0x35366a08d4b8dae 0x353e37785e70dd5 0x31f625f85e718f9)) (q (w 0x353463e85cb0ddd 0xc0437286050dda 0x1b5c37983190d66 0x2c45dc4c7d9a82) (w 0x31246258d149a83 0xb2c16a8d149a9b 0x73c0098d449aa3 0x354e0d585230a52))))) (q (q (q (q (w 0x66a640cc81043d 0x345466f4d558d4a 0x66a6abc2d1059a 0x3643614d598f26) (w 0x357609088611ab7 0x1ed22a6c1d90a99 0x356a6afc7910726 0xe4c4cf4d5b81ce)) (q (w 0x358e2e787ee9ac3 0x359604e80930d3d 0x27563a789d50d31 0x359e0a9814f0cd5) (w 0x35a606e80e70d65 0x1a6436c80950e95 0x1a5c04a872e9ad7 0x50c3404d6d9aca))) (q (q (w 0x1f1c0cd4d6f827e 0x35ce3eb819a9ae3 0x1fc26bac043041d 0x35d26bbc741033e) (w 0x25642544d7583b2 0x201a6bcc41f12da 0x201a6bdc3810712 0x245a1bec37d070a)) (q (w 0x245e108820d005a 0x1f2c6bec3090c19 0x34242f289bc9aff 0x360e0f28d2c9b03) (w 0x361619c82c71aae 0x107c66c89571091 0xad40a083309b0f 0x15642c48d3a9b13)))) (q (q (q (w 0xbb401881dc8b13 0xefc2bb41dd85d6 0x14540dd8532877f 0x362e02682108377) (w 0x4540888037099d 0x363e02181229b1b 0x36462e585d10f5d 0x202e49f880b0ee1)) (q (w 0x2e726c9c1c704a1 0x7241284d958ac2 0x8620e4c07500e2 0x16926cbc2f90536) (w 0xd6c1e54d9984d2 0x25ae0ca896a9b37 0x367618182bd065d 0x1d26cfc5dd0afd))) (q (q (w 0x33b26d0c20503fe 0x7a4106818f033a 0x325c2704da383aa 0x369e02181209b4b) (w 0x28ba6d4c04110c1 0x36b63a58dab9b02 0x1d926d7cc311459 0x17f430087ad1102)) (q (w 0x36ba0cfc72f033e 0x36c63a58daf84d2 0x18ea6d9cc030dc1 0xe7c3d04db58976) (w 0x2a061878a809b6f 0x36e60f385891719 0x1b826ddc3090e96 0x1a7c09a81491836)))))))) (q (q (q (q (q (q (q (w 0x300c33e4dbd82b6 0x5240ae869f0dc2 0x29843604dbf82b6 0x4d40a481550dc2) (w 0x21f43a583351b83 0x3716288885e9b87 0x1992016c02d03bd 0x371e3d981df9b7e)) (q (w 0x34026dbc9af1b6d 0xacc0ea861503de 0x28bc397819f0562 0x23b42c984f70ca2) (w 0x370c15786fb0f4a 0x1d2c6dc87110f66 0x1e8c30087651b8e 0x1eac6e285fd0bfe))) (q (q (w 0x9cc0ee419f89e2 0x13dc328862b152a 0x36f43a583310b8e 0x8cc3888dbb1b72) (w 0x1e943d5819f045e 0x17fc3d184f10df6 0x1eb43d986010eca 0x15fa0cfcdc50bfa)) (q (w 0x1eb43d985610a26 0x9ce0cf8dc50bfa 0x12f425d82770cb1 0x158430685f70662) (w 0x12f425d863c89ef 0x15f41f584f68cb3 0x1c446de85610ef6 0xc246d644f7845e)))) (q (q (q (w 0x173c289872f09ee 0x67c27987af04e6 0x17fc3d185d509e2 0x1eb43d986010eca) (w 0x25ba0cfcdc50bfa 0x29c34f42738b56 0xabc45482c31772 0x67c19487a910fa)) (q (w 0x13ce3a585ff0f62 0x17fc3018da30ab1 0x7bc0f48d008a27 0x21f458482bd0c2a) (w 0x1bec3d2874b09e6 0x13d432887ab09e2 0x1ec430187ad033e 0x29c6a244f38bfe))) (q (q (w 0xaf434f861503de 0xabc16088a90586 0x1ea437d87a70f4a 0x67c27a86510652) (w 0x8420f7c5ff0f62 0x33b40ce820d005a 0xc3c1888615036e 0x36e438881ef065e)) (q (w 0x1bec3d284f305ce 0x18ac3d587a909e2 0x180c0cf84f50ca2 0x11c44e9402d8bfe) (w 0xaf625e8db483df 0x1e8a238c265116d 0x1d2c01681df83be 0x18ae05382aa89e7))))) (q (q (q (q (w 0xafc3978b030d3d 0xc3c18886150566 0x1e946e182af0666 0x1eba454cdc10df6) (w 0x1ec443485bf1b5e 0x1e8c45484f292df 0x13d432887a9005a 0x8bc388402d833e)) (q (w 0x1a7a279c7ad1b72 0x1e8c66d81491b66 0x1eb433e84e30c06 0x274e117822d1292) (w 0x13ce27985fd12dd 0x18840d885931971 0xcc415782b10e5e 0x2a5438882711b7a))) (q (q (w 0x17f43d187ad045e 0x1bec3d285d50bfe 0x2dcc29446218f52 0x1ea427881b11613) (w 0x274c3884b73833e 0x18843d8886916e6 0x88c279874b0612 0x194431c864b005a)) (q (w 0x1bec3d287ab09ea 0x31ba016c19f09e2 0x15fa279c5ad0b62 0x6cc52044f5946e) (w 0x33b45d582188b5b 0x33b40c78d528b63 0x2a9c5dc46218362 0xfac0df86548c97)))) (q (q (q (w 0x1e946e189470afe 0x8324e9c5610df6 0x36f41994185830a 0x33b40e585b0946f) (w 0x16c6434888f0362 0x9de2ca827718dd 0x15f45d5c37b09c1 0x9dc2fb4c6f87d6)) (q (w 0x28dc11982350662 0x16c42ff87a31b7a 0x1ea427886fb0f4a 0x1eb42b08547033e) (w 0x354e3a58309005a 0xa5c04086110ba5 0x83417582ef0b2e 0x1bec3bd85d50056))) (q (q (w 0x7641178309033e 0x17642fb402b805a 0x1ec46d1c32f0b2f 0x354c388822f0056) (w 0x1eb42b0874b0612 0x26f4397402b805a 0x165413b87af0566 0x13c437d87a50b56)) (q (w 0xc444e94277833e 0x1e8c51b82b3861e 0x1eb40cf85d50bfe 0x18844344595805a) (w 0xcc413b85f68c43 0x3704119802d0ac2 0x18842ca85ff0f46 0x13c40cf87a90056)))))) (q (q (q (q (q (w 0xa9213bc7ad0f4e 0x223c0d88d170bda 0x6842e5872f147a 0x2e3454a81e10ca2) (w 0x16541118277061e 0x1bec3d387a50c42 0x1eb40cf87a909e2 0xacc19942778056)) (q (w 0x17542ff87a31b82 0x8bc015802d033e 0x25bc3d682770e22 0x2dca015c4f10056) (w 0x1ea4278888f0b1a 0x2ebc30a4277833e 0x367419785d90582 0x2fbc66f42b38612))) (q (q (w 0x764159894904e2 0x13c437d87a50612 0x68431c8651005a 0x1ebc13b8711033e) (w 0x17f443487b10b7e 0x16fc3d78db10056 0xac2fe87b110d2 0x73c325402b89e2)) (q (w 0x223c0d88ced0396 0x14ac0d98522805b 0xae01587b284ef 0xace2918cc919d9) (w 0x1c422caca230a51 0x34045b981d5030a 0x33b40c781b70396 0x18143d484f10a46)))) (q (q (q (w 0x194431385c510d2 0x18043d885bf0342 0x6d40cf802b0eca 0x1804434819f0f52) (w 0x1652310c02b0eca 0x18e62918ced039e 0x1d2c38881d90309 0x72c0e78d0d16e6)) (q (w 0x148c6768191036e 0x21a430287a909e2 0x194431387af0b8a 0x18043d885bf0342) (w 0x1eac0cf802b0eca 0x23bc21985bc836f 0x7643a589bd1326 0x6c4388820d03aa))) (q (q (w 0x1ea427881b7033a 0x16fc3d78869033e 0xac3b286010f62 0x350a0dbc6210f56) (w 0x7643d58d01031e 0x1d2c18582eb03aa 0x9c466f825704d2 0x1c4411582270c2a)) (q (w 0x1ebc0d08b730ca2 0x1bec3d288690b7e 0x1ecc0cf87a909e2 0x18043d886050f5a) (w 0x6dc111802b0eca 0x1ecc6dd83328057 0x67e2ff87a31b7a 0x23b20dbcbcf111d))))) (q (q (q (q (w 0x1ea4332874b1b56 0x67c3d58561036e 0x17fc3d187b31b7a 0x6dc016885e836f) (w 0x1eca0dbc7650af2 0x9dc2bf42278cca 0x173c3d4422b8ac2 0x1ecc0cf87ab0456)) (q (w 0x267a0cfc8690e5e 0x6dc0cf422b8722 0x2c44476419f8eca 0xa3c1068185033a) (w 0x1e820c2c60f0c4a 0xe4406b80ed135e 0x17fc3d1855d181e 0x8340dc8184836f))) (q (q (w 0x1bec3d281b703aa 0xc443a586c1055e 0xccc332830f0626 0x17fc3d18dbf1b86) (w 0x59452f41858e22 0x157c6cf832e836f 0x217c3d887110a26 0x6144b7874b0612)) (q (w 0x1d942bc81850c12 0xa4c6e14185833e 0x157c2ac81d5041a 0x1ea438884f50f46) (w 0x1eac39785ff0b9e 0x9de0768a988373 0x1eac0c281b910d1 0x1e320c2c19f0eca)))) (q (q (q (w 0x6d41c9852906de 0x3b447687a10f52 0xc4c17e8d2d0d82 0x152c0ea83330602) (w 0x1d2c2b0802b0a92 0x17fc3d18dbf044e 0x9a44d18cde8373 0x152c3a581d5137a)) (q (w 0xc2e2b0802b1b2a 0x6e43d885bf0f5e 0x6140cf87110eca 0xe4c542878c8373) (w 0x1b0407687a117ca 0xccc180831305fa 0xe443a581d51b82 0xac2a48d950a96))) (q (q (w 0x1ea42ff87a30ac2 0x6e439785cf10d2 0x67c3888765030a 0x67e0da8638830b) (w 0x2ee20c2c1850f65 0x354451741b9814e 0x1e8413b86c08867 0x9de25784b5097e)) (q (w 0x28ba27ac301065d 0xabc5814513855e 0x188615788548b7b 0x173c6c884fb0f51) (w 0x77e2ff81de8c4b 0x189e3d785bf0f62 0x19643c68377005d 0x137c25a84bd04ee))))))) (q (q (q (q (q (q (w 0x1eac3d2877b09c2 0x1e8c6df88a90c86 0xbe3a587b10bfe 0x155417e80d71b6d) (w 0xccc18089710722 0xbc1ee83e30f1a 0x1e8c6df86270e96 0x13fc2df87b10bfe)) (q (w 0x217a017c7ab0f5e 0x1eac01784fb03be 0x1d2c289833483bf 0x17fc3d18dbf03be) (w 0x1cbc01784fb10be 0x1eba017c7ab0c4a 0x1ec442f85bf09f6 0x1d9401787b283bf))) (q (q (w 0x1041ec402f830a 0x9de0ce851f0422 0xdde2b08d9f10f9 0x17fc1138dbd0f45) (w 0x365438883770f62 0x16448e42278056 0x89c3d943778362 0x175c2fb42278e96)) (q (w 0x21a469683010afe 0x10454245138f62 0x1b841c981210f1a 0x35c07680e90f42) (w 0xc0418982fd0d82 0x17fc3d18dc10666 0xe442a581d50a26 0x140401585490ac2)))) (q (q (q (w 0x89c3d9854709fa 0xbe0c28765005e 0xac430d862903b9 0x2c240d8872f0522) (w 0x8cc11186fb0f4a 0xc241178711046a 0x192c39741858f66 0xcc415781850c4a)) (q (w 0x1e8c6de87ab0446 0xbc11787110bfe 0x6163d987650612 0x173c39781af15b1) (w 0x88c0c281dd8f52 0x8bc38882370cfa 0x1cba0c2c765005e 0x79c3128219035e))) (q (q (w 0x88c0c2874b1b72 0x1d94017822f0e22 0x77c01641858f56 0x1eac0c2886910be) (w 0xbc11787110af2 0x6cc56c41858eca 0x222a148c4fd044f 0x17fc3d187b31b7a)) (q (w 0x1c442bc85b10a27 0x151c3b2802f045e 0x217a2ebc2e7030a 0x8bc38885d70a26) (w 0x2eaa2ebc765005e 0xac427b86550af6 0x1e8c3d9872f0b96 0x2c242ea85ff0362))))) (q (q (q (q (w 0x1bec3d285110b62 0x8d411982230af2 0x6142a3822f0e22 0x1d94017832d0656) (w 0x1c4411185d703ba 0xbc11b867d045e 0x1c420eec2e70eca 0x1d94017822f0a26)) (q (w 0x16c60d88ad88a27 0x2eac32a45d790d2 0x15ec2d8872f0562 0x1ecc195832d09ee) (w 0x17542ff85130f46 0x13f42c985110bae 0x1bec3d281dd0a02 0x1c4411a82330446))) (q (q (w 0xbc11b867d045e 0x7760c285470eca 0x3604426801115b1 0x1ea42e788ed0e5e) (w 0x7743a58291044e 0x1c4433e81850a8e 0xbc111822f046e 0x158432d402f8eca)) (q (w 0xac32d8218830b 0x11c415241dd8ac2 0x77419d823f0472 0xb43d781df0f56) (w 0x21a442f85bf0362 0x18043d887b30af2 0xedc4b841dd805e 0xa461cf8a910aae)))) (q (q (q (w 0x67a158c3911339 0x77c42f88690af2 0x1c420cfc02f0c02 0x1ebc43481dd0616) (w 0x1eac30087b10b7e 0x77e01787b3033e 0x355c69681f71355 0x2c4419c833d0676)) (q (w 0x341413b830b84d2 0x1e3433e8d950e96 0x251c1ee83e307da 0x1c4430387a30056) (w 0x1ebc42f886903ba 0x1eac30087b10b7e 0x77c01787b3033e 0x147c59683d284ef))) (q (q (w 0x15f43c683dd0616 0x181c3d1802b168a 0x34143d587b30ac2 0xcae671825a8617) (w 0x22dc18b865b1a59 0xc2c295832b0356 0x19f46ca874b1a0a 0x15840ef82770462)) (q (w 0x16fc3d7819f0f56 0x774388886910be 0xbc30087b30f62 0x17c48e402b8056) (w 0x67e02f8ce8805f 0x2d8a0eeccef19d1 0x176419841df87fe 0xcc42de869e84ef)))))) (q (q (q (q (q (w 0x36fc42f886919b6 0x18143b286030f46 0xac3d685fd0f62 0x9de13b85f88617) (w 0xcae1778aad0a9d 0x1b840da8aaf04b5 0x9a417d80d701d2 0xc24189874b0d82)) (q (w 0x36fc3d7830b0602 0x1ec4434885f0b7e 0x17f43d187b30eca 0xac3d686030c0a) (w 0xc2e006825a8057 0xcb6074816314bd 0x1082238c145176d 0x309a27bc5a9130e))) (q (q (w 0x8bc3324513861a 0x83414b82ea8af7 0x5241848af6841b 0xbae2788b9c852f) (w 0x15f62b083930a99 0x1ba106c3090419 0x1240eb45d7800a 0x186e6b686e08bb3)) (q (w 0x189625a80e7140d 0x1892313c2bd14e1 0x11da312c0e7113e 0x156a23bc61d0c8e) (w 0x327a314c1f303fe 0x23c40b46398806 0x1bee01a80748c8f 0x28ea388c5bf0f5d)))) (q (q (q (w 0x12bc58a47a5839e 0x9f414182a49153 0x2526026886091df 0x11c107496f8f1a) (w 0x268e5ff8776930f 0x274e2e185c91001 0x1f0a130c66704c1 0x1f0a333c805096a)) (q (w 0x1cc2511c80513ae 0x23dc26e4a3793ae 0x248615789209477 0xbec17f81f5064d) (w 0x2a1610f805694e3 0x88c020819d0416 0x62404082608417 0x986116820e8103))) (q (q (w 0x47a54cc05f1919 0x1ffa556c4dd0896 0x15bc2ad4ad987da 0x2c2618986be8adf) (w 0x15ba596c1e71a55 0x304c0914b4583ca 0x1a225b9c6db00ae 0x2eae62d867b07c6)) (q (w 0x1efa5d7c53d0a4d 0x173439c4bcf89a6 0xf943c74bff8ba2 0x303e26e84e1096a) (w 0x78462dc23b0439 0x327e66a86d6991b 0x2aa64918aa90d2d 0xae649182b90d35))))) (q (q (q (q (w 0x11146b680970d25 0x248e51b8742812f 0x2fea51bc9d70d41 0x68c10f4cd5812a) (w 0x6b45764ce98482 0x92c127819a9a03 0x354e15b88549a57 0x1bb26cfca8b0e79)) (q (w 0x8bc5104dab95ea 0x36b65d584e09443 0x19da4c3c22d130d 0x1eea6d8c763008e) (w 0x19fa6d9c7f314b2 0x1bca6dac68f096a 0xc4c3ff4ca5994a 0x39c5564db78d9a))) (q (q (w 0x262e4c586be955b 0x32e26dcc6650de5 0x19943cf4cb98356 0x1adc2e286d09b77) (w 0x36fe43087669b7b 0x37063a286db1826 0x1bea6e1c1ab1621 0x6d461f46fb8496)) (q (w 0x30fe00d80a700a6 0x36da6e2c035022d 0x20126e3c33110aa 0x81a6e4c6d10626) (w 0x39c3934dcb8602 0x373e01b81129b9b 0x35d26e8c0870195 0x12d45564d75845a)))) (q (q (q (w 0x37563e188051ba7 0xe52492c9250fed 0xa4c6c540338066 0xe562df879a8527) (w 0x341a5a1c2d31685 0x81a6ebc2c904ca 0x376601a81e50ada 0x19b26edc3bd00e1)) (q (w 0x1ec26eec15502ba 0x13f2388c9d30e22 0x172c6624ddf836a 0x12d43f94cc58b9e) (w 0x4a602781289bc3 0xc6c6114de38142 0x15843cc4de5863a 0xadc3ce4de78f2e))) (q (q (w 0x22406a4de98e5a 0x22ae45587b29bd7 0x2ffc3d485cf0e5d 0x2ffe25b8b148e5f) (w 0x23b43d485c90fdd 0x23b62e086e88f53 0x1df444c4ded8de2 0x1ef237ec7b70dfa)) (q (w 0x44a44cc7f9096a 0xaaa6f7c3230402 0x4f435d4df197d2 0x28660ec8a189be7) (w 0x66a6fac4b7091d 0x172c36b4df783e6 0x171c39c4df98dde 0x358c39f4dfb8b96)))))))))) (q (q (q (q (w 0x7643fb4d639bf6 0x17143984dfd8eba 0x51c3364dff8f86 0x34f43764e01827a) (w 0x337666e86f29a7b 0x380e3ac81d90fe9 0x38163a185c51009 0x19ba703ccf9128d)) (q (w 0x251a5cdce011736 0x13436c4e0187c6 0x251c3764e098e92 0x171c3f54e0b8de6) (w 0x383e286819a9c1b 0x1b5a708c13d134d 0x2e543a64cc5998a 0x14346794b958d72))) (q (q (w 0x1c9c2e2875c9c27 0x385e2e1879c9c2b 0x1dc270cc5c10de1 0x1a6a70dc6ab02b6) (w 0x1a4a70ec1490286 0x1ff270fc14902b6 0x1a9a710c73d0b8a 0x3552711c6970b9e)) (q (w 0x51c0a1866b0492 0x50c09e86909c4b 0x1a4c0a786b29c4f 0x1f740cd4e299c4e) (w 0x1a7423a879c9c57 0x1abc66a87b09c5b 0x1f0c073875c8f63 0x38c63dc819a9c5f)))) (q (q (q (w 0x19aa719c4750eb9 0x38b41f2868d08ea 0x66a71ac4dd09be 0x56433646838d06) (w 0x2b2a6b3cd670d22 0x22f271bcacd03f2 0x375622285c31baa 0x38e635884751009)) (q (w 0x1b42719ce330d31 0x170c4508e3b897e 0x12fc3cf4e3d888a 0x12d46724e3f8d7e) (w 0x38e2720c4e109ba 0x1eca721ce35096a 0x2012722c6b108d6 0x390c7204e3b9c76))) (q (q (w 0x22de2e188b69c83 0x137c71683e31035 0x1a4a721c4d909ba 0x19aa723c14702b2) (w 0x3926723866f0286 0x1eea70bce170f19 0x1fca725c7a10b9a 0x1a9a726c7b30b9a)) (q (w 0x170c3d04e4f88d6 0x170c3604e518f86 0x2d745254e538da2 0x39566f3879e96bb) (w 0x1ac214dc29b19d9 0x36d40ac86a1096a 0x325c5d58e5789b6 0xe5989b2))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979736741134346),(20,119309427933321),(21,1753174),(22,9150666051479267631279),(23,1053956124741853350),(25,12175328513094859710491),(43,1425454),(64,34456821090472030252523530),(75,6715326495140123959319),(111,15089733922307694649371),(112,14942272563556993196059),(114,1026944424931295389),(146,12215115830),(147,355810761995796511),(148,720663361889681553),(184,1013416029701980302),(194,770184263341269090),(195,264949393987766175309473579026),(198,14905419600110310195234),(207,113811735838895),(208,194621209362531),(219,123705729720474),(220,1040432681274695833),(221,1621361843598065703),(228,4868293345967603203088656224075916),(235,1823994135250616330),(237,6899798441129872670736),(238,101167352119471),(239,132506654990481),(247,544988886527975456),(261,3288653839),(262,37781330205429361757511722),(265,463901001343385614),(267,792729753094504593),(275,127005405601937),(277,914281307998478367),(300,2028404386284037923462673126932490),(301,1094477526070509718),(302,517946946456313882),(303,11289920813158069854226),(304,292759817121046542),(310,8929070911221921120426),(313,133605830336563),(315,4612231004564197179424),(316,20771621605574722358532351492748804162),(328,1080993118353580239),(329,2914842299064660647967),(331,6825858310556631916575),(333,614090803558139171387154522280),(344,914292853273387022),(345,74962256293718159898493070),(348,1116998270905163831),(350,122408351372412926619615298),(372,3984978645767416143899),(373,1022376496222134319),(389,1094477526070378639),(405,66499000234647929617866794),(406,106115422740637),(411,508942496047685664),(421,14794739153262386675778),(430,98531217821736868208263240),(443,70730683775565250262589585),(446,1094495120404390089),(453,968376735967207581),(458,133054732378190),(459,12175328519691929477130),(472,129207784546474),(479,131957301543053),(483,62871706699349633019265160),(508,3914935905302320138624826176028704),(519,1080987069898670224),(520,1053944579802652841),(523,12470512451469814947858),(529,133055739773139),(537,9187573048223928344748),(540,133605831155925),(542,508963939007717424),(545,73752592536779443454320793),(566,1117015863091470423),(568,4612194960923368349713),(571,2434136767347830231678982132613144),(581,1026944424662892697),(583,3948017612972643049501),(584,123709622239385),(585,1121521666105114777),(616,123160135155868),(617,508960090112655377),(625,563016478237302816),(633,2535600817310809674953263623241762),(634,103908211359792),(635,1094498968896454834),(636,12282306713),(638,15705358563),(639,16242229475),(640,16242262243),(641,436892596644823057),(649,4612194984015260246045),(662,824246703410585742),(665,13282196222757367775272),(671,1117024664621465800),(672,1080992019110232232),(673,1117020816129196200),(674,1117024664621220008),(676,563012083009732682),(678,486447588594638895),(680,85218325913682),(691,20771641885506027784754795814830178338),(692,7933045790086737297440),(695,1058458625931321514),(697,131957302051020),(698,131957302050988),(699,131957301805228),(701,4612194960923368480800),(702,37783101309053013278023727),(708,129207784317098),(714,1040455771086053542),(715,563016481123041337),(723,8966135550450710519986),(726,127008761307311),(727,8855495625551522644155),(728,1040432131049119889),(729,2434178864865468816020628893401122),(732,486447589735653418),(733,134706416476340),(734,127005875183673),(745,15053083658781287170102),(747,6493974572909001293964),(748,122406174417886809864421391),(751,4612231004565807792185),(752,544971293066526745),(755,1094503917570736158),(760,131957033476281),(762,1026942225236975816),(773,1751936541212688394),(774,563012083009683516),(775,14315123789751604543522),(776,1842008533760098314),(777,14499591230488700059682),(778,15089887040847405711394),(779,3318025),(781,7896026205551489368087),(782,14499591248083033849922),(783,14757935753601934344246),(784,833228057832972320),(785,133606032556210),(786,73446855664506345412321311),(787,170157800778040553344717729201773397532706),(788,129206173704365),(789,101167352037529),(792,1094498417932353582),(793,247613398103517356855681761290),(794,14905509706191610757174),(795,14647165200672710262850),(796,1085492868750647441),(797,14942313105852063088706),(798,15052993570294320398402),(803,680093575471693855),(804,1058466322915647630),(805,1040432681274704047),(806,1040451374918820039),(810,2434149150677748454006948261855266),(811,102266997989527),(812,123315045737123898500644930),(813,94015492808802),(814,100617260548239),(815,481935743771099215),(816,1053945129088696474),(817,6899883974884686708797),(818,562985691509030944),(819,1117012562409168989),(820,120410483581133),(824,1117024664621359281),(833,810742502202146832),(842,111611974123661),(858,508942496047562769),(874,1013423729169260689),(893,72845455256526777952116878),(894,539769061058762446553242501160),(900,127008023134358),(903,614091710584585833374241325254),(904,16644980950),(907,1058459725644046478),(908,8375664079363223412878),(909,118208171557006),(910,436899747228549145),(913,436896997979717657),(919,15436791990),(978,1040455771153162409),(980,16242229462),(984,614082942625248672807664222239),(1027,1094495120471548102),(1028,8264925050529462878257),(1029,8855301942176215605295),(1030,508960089509019718),(1031,125359158403281),(1032,127008090284185),(1033,292764765259038737),(1034,9150621011629736509529),(1035,409860003831472150),(1036,614084152805618043778272600086),(1037,9150666047626010296409),(1038,563000535318700064),(1039,133605831188693),(1040,8264979067335235330075),(1041,9150593986187708997784),(1042,1094503917638443206),(1043,118761685827727),(1044,118761685909711),(1045,118211594469529),(1046,1026940026482163865),(1047,544971292261220377),(1048,436897547735801887),(1049,8855473062466563088465),(1050,8855148803293056737310),(1051,114363102445735),(1052,113813011087511),(1053,133055538471123),(1054,100615380738099),(1055,74962256293719262832951494),(1056,1094495670428688586),(1057,1026940026280878283),(1058,8412692695292820635790),(1059,1026937277300465809),(1060,1058448728514674830),(1061,1058448729051619470),(1062,1094477526137757846),(1063,101167352111254),(1064,114905475383328),(1065,114906549256240),(1066,508942495779250208),(1067,8855139778499468304443),(1068,8670739917045080899614),(1069,101167352135703),(1070,508960090112598033),(1071,16644882646),(1072,409860003831472142),(1073,3579078213603831308302),(1074,136353804566574),(1075,16644489303),(1076,16644751542),(1077,16644882614),(1078,1040440377856114857),(1079,481917598943272974),(1080,1008911880251637793),(1081,127558852591791),(1082,1013423728900579470),(1083,1013406134097330321),(1084,968374535870169230),(1085,1094498968695120022),(1086,562985691509096496),(1087,136355885252793),(1088,508942495175229478),(1089,8634058129426230091926),(1090,247715573772001294),(1091,436879402505281550),(1092,102266998014131),(1093,562985691509096480),(1094,8523422700980246069390),(1095,1044962122311065775),(1096,1026926830329102489),(1097,968361891486441614),(1098,968361891486449817),(1099,55314591967526261657600136),(1100,1053962166686457949),(1101,1040449725382910154),(1102,1026944424327389391),(1103,98410317701146),(1104,16644751484),(1105,136353267761230),(1106,117660630564928),(1107,117659959279646),(1108,995357646566055968),(1109,14362787964),(1110,1040432131183337622),(1111,9150593984536427307062),(1112,67707852753721205614714937),(1113,136354475982944),(1114,1026926829993599151),(1115,963869287847886969),(1116,14315123807345938333762),(1117,98967590600828),(1118,136353804664890),(1119,136353804435486),(1120,136351656951838),(1121,16309330098),(1122,1058448728581857446),(1123,1062978718233223343),(1124,136355683762240),(1125,136352328237120),(1126,136354475720800),(1127,133055269830720),(1128,1094504467595583658),(1129,968388282987126926),(1130,1085494517078286505),(1131,14832607381),(1132,16644874454),(1133,1058448728716075162),(1134,1044962120432017583),(1135,1040432130981970062),(1136,85766269542459),(1137,8486340029205837258813),(1138,414381199000559645),(1139,116560246309013),(1140,66196252509633430609363084),(1141,16309330130),(1142,126454441386014),(1143,103916131229862),(1144,8855446076609705607312),(1145,72543814295617704243101838),(1146,9150593984535890436142),(1147,123159933321309),(1148,1080987070167130256),(1149,127007553347726),(1150,562985691307573277),(1151,4612167936026263937053),(1152,563012083009732650),(1153,716158662750707862),(1154,968361341596418201),(1155,1116998273120780461),(1156,7933032294136094572686),(1157,563013732679901276),(1158,65289669010057027776749704),(1159,113812742193233),(1160,102816753819802),(1161,481917598876090382),(1162,544997684231667760),(1163,16616688737389692021116074740439859218),(1164,1116979576859156510),(1165,114363102060686),(1166,1053944579131490446),(1167,103908211359776),(1168,101716704370720),(1169,8043600124601765904416),(1170,9150639005139001606187),(1171,1085492868750647503),(1172,1121529911972421813),(1173,113810192195734),(1174,1058466322848465038),(1175,130300517253180),(1176,544971292731113504),(1177,508966136890007599),(1178,78618302996522),(1179,130299711848496),(1180,463901001410535438),(1181,103915594293390),(1182,96218677321870),(1183,1080943079768596527),(1184,508950193568473105),(1185,113810661957786),(1186,972895730905194646),(1187,563012083009585200),(1188,3357663238224448061471),(1189,1040449725315760270),(1190,1058469622188712090),(1191,8412728729038447386839),(1192,1058469622188753101),(1193,7084252354570109820987),(1194,118211594215574),(1195,14430126247),(1196,8412710711340798935190),(1197,864778549226750016),(1198,8301976199304429428878),(1199,118761685573782),(1200,118211594494102),(1201,8855301946026721869968),(1202,1013428127954157718),(1203,1026944424662982860),(1204,118211594543254),(1205,1116998273120706712),(1206,120410617782426),(1207,529900599851547674481162190879),(1208,13960339658),(1209,1026944424931451080),(1210,123707944009792),(1211,124801818386506),(1212,563012083009781840),(1213,8634058125027579388063),(1214,1094477526070542490),(1215,133597307232307),(1216,127005942538390),(1217,1094495120471548054),(1218,1026938926232289433),(1219,355820107844632593),(1220,1094498968963555482),(1221,62265435445620908900089888),(1222,1058466322915647686),(1223,6715263390866586460175),(1224,391830761847865369),(1225,1094498968359362743),(1226,562985691509047322),(1227,127007620407462),(1228,3209999198797743497241),(1229,8634067138824709456076),(1230,508960089509019662),(1231,414381198463688735),(1232,481939042305957930),(1233,8043645160598039691296),(1234,355801964828901393),(1235,265729972281516054),(1236,68916704768358342830153928),(1237,936845490254913676),(1238,1040449725517127830),(1239,563003285842771994),(1240,7969889744139572134036),(1241,74962256293719262833090758),(1242,716156463458951310),(1243,1121529913046393045),(1244,127558852665527),(1245,819708464737247286),(1246,1099011914909311159),(1247,986376289995956366),(1248,53199119357155448965939336),(1249,1121502422369616022),(1250,136353335009462),(1251,436892599530430478),(1252,436892599530545169),(1253,355801964828868625),(1254,391843406298734618),(1255,436884902009831449),(1256,1085494518957400233),(1257,16644980823),(1258,67706708771828323725033504),(1259,563003285842886688),(1260,121502545149984),(1261,103916332564659),(1262,563003285842837578),(1263,563003285641101341),(1264,716158662750642318),(1265,698105773145972761),(1266,4612194984015730270287),(1267,6789122479188201341073),(1268,1117024664621293736),(1269,15571149026),(1270,4612122903329330626585),(1271,127008760971415),(1272,114905475416096),(1273,109413689344150),(1274,972895729294393494),(1275,1121523315976560841),(1276,75264598406563314047271062),(1277,134698563895388),(1278,14497276114),(1279,113810192195737),(1280,436899747295928345),(1281,414381198463688733),(1282,1022385842474016842),(1283,73448811145479500027363354),(1284,819708462857895969),(1285,9003105606939157643476),(1286,94011465785358),(1287,118211594543306),(1288,127008761307319),(1289,111606604980306),(1290,436884902009831455),(1291,1013428126947156118),(1292,3948013091778883608607),(1293,824256049930616982),(1294,869295345343209638),(1295,7969961796231152394254),(1296,4169450602749730758703),(1297,9150566911255912316960),(1298,13356171447),(1299,15100985431),(1300,1049400842832846927),(1301,101167352135847),(1302,12349530290),(1303,133603213639863),(1304,414381199000559647),(1305,508960090381549647),(1306,103915862737067),(1307,65892065542198983366279192),(1308,247715573772009497),(1309,8265123215509063139360),(1310,1121523315976364201),(1311,1121529913046130869),(1312,127008761307302),(1313,8671010157771131052174),(1314,7674566194725924225164),(1315,1080992019110232231),(1316,136901480038553),(1317,1121529911972389045),(1318,1058466873409683661),(1319,1117026313418997970),(1320,87971601760401),(1321,118208238706833),(1322,3579060207453001220110),(1323,1117024664621220025),(1324,563003285842821152),(1325,119303521927200),(1326,123709488275666),(1327,10738720922),(1328,102815075917981),(1329,100616052662414),(1330,113811735707807),(1331,8707921672962785788108),(1332,134704604553426),(1333,1094503916765896911),(1334,121510465020114),(1335,8670983144970466771151),(1336,7084391996402779259034),(1337,1040450275608510671),(1338,896278454763905098),(1339,4169256924873861890073),(1340,4612231007314720849945),(1341,102816485294234),(1342,563009333156601885),(1343,127005875388566),(1344,123617277192009961460531234),(1345,4612167953620597465117),(1346,96768164479022),(1347,8375384821547146109007),(1348,391848903789723673),(1349,391843406298734606),(1350,1080993118353596618),(1351,8966198612941531087050),(1352,8855495625552529318092),(1353,68010231737541454230691894),(1354,123616834470152191827386402),(1355,123707272855606),(1356,127007485984943),(1357,101709188038688),(1358,6714907609245273161760),(1359,1013428124329910414),(1360,968370137890807953),(1361,481935193277063238),(1362,391830761847857166),(1363,11812593815),(1364,1116992773347090489),(1365,120960977616923),(1366,29319845736439718850330655),(1367,83015275634714),(1368,562999986703556637),(1369,544757697290793403921059741836),(1370,118211594076303),(1371,9187573052624927908041),(1372,62266394833956322886991904),(1373,950318351422021711),(1374,136901412388918),(1375,972895731106177177),(1376,116004651491402),(1377,534855080903489625480418156618),(1378,8929206035155875692742),(1379,88517196349520),(1380,116004651491354),(1381,1094504467595583690),(1382,1094503917571096746),(1383,824258249557745814),(1384,127008761372855),(1385,972895730301067417),(1386,74962366992199753001500882),(1387,1044962121573015718),(1388,1080932086800064529),(1389,4612122903329330552849),(1390,1085496717980950733),(1391,127008023134361),(1392,127008023134391),(1393,1094501717742641335),(1394,133605361385687),(1395,1040450275608510665),(1396,70124486732194071539032209),(1397,8412701700842472407194),(1398,127008761258150),(1399,127008761258167),(1400,74962256293718160435363990),(1401,74962256293718160435363999),(1402,508960090113040416),(1403,101709188136992),(1404,1117027411990864050),(1405,136355885252797),(1406,73450951463264434129682638),(1407,127008090284182),(1408,1089973926376063130),(1409,127005942538393),(1410,98416693051451),(1411,73753441105024531137265723),(1412,7600761188634916823101),(1413,8929264583050610270409),(1414,120960977158219),(1415,83015275634702),(1416,1094477526137757862),(1417,563003285104230429),(1418,508960090381475872),(1419,436899746759057425),(1420,1026942225773822109),(1421,120407261962397),(1422,127008090284191),(1423,118761685852310),(1424,1121523315372507302),(1425,118761685827743),(1426,1089973376687325334),(1427,1089998115900416150),(1428,1089998115900416159),(1429,1044962122311327951),(1430,1058448728514674833),(1431,65289927075298683755561039),(1432,1121521666105204940),(1433,8670987640872774353070),(1434,15101247670),(1435,869290946491195534),(1436,127008090284215),(1437,119303521828896),(1438,14362878134),(1439,1094478076094898330),(1440,70730204169238078947467406),(1441,65288746528717261354746001),(1442,1058458625931436205),(1443,1026938926433222798),(1444,133606435258599),(1445,1058466323519676623),(1446,9150634522432981614804),(1447,1058470170803519662),(1448,1040455773233799366),(1449,8966176092744169758924),(1450,56221765636780341953028118),(1451,1058460275534569670),(1452,8412701696994047139994),(1453,129207314809039),(1454,75264598370534519108722869),(1455,563016481593065532),(1456,118211460325521),(1457,127007553347729),(1458,113810125045910),(1459,118761685901462),(1460,1121514518608273561),(1461,1085463728604979342),(1462,1026942225639629000),(1463,70730683825120790760251596),(1464,12214255646),(1465,62266764043590907841478678),(1466,1013397337870123150),(1467,8634058125027915120782),(1468,436897547668422673),(1469,1094478076094881962),(1470,8670987648019868508330),(1471,8670987648019868377263),(1472,819754099772031030),(1473,7674741838959682371724),(1474,7121294492848293650486),(1475,1121529913046163637),(1476,972895727750733974),(1477,1040428282691272873),(1478,11812593834),(1479,66498447071048940483936400),(1480,481935743771074586),(1481,869296444452053046),(1482,65893320060386139829428238),(1483,8523422699330979070151),(1484,9187446931491174793366),(1485,711654512695975969),(1486,486447590205251631),(1487,968388282987135121),(1488,1085481323207401670),(1489,118761685827751),(1490,8265082710607321956496),(1491,864795044317855900),(1492,1089990971020722319),(1493,1080977169931051089),(1494,1094498968359354550),(1495,1121523314097201318),(1496,1094498968963571890),(1497,1094498968963571893),(1498,8966135553749580988598),(1499,4612194960923368357905),(1500,1040432681274695830),(1501,100615985512590),(1502,436884901674221593),(1503,8043465016613079097377),(1504,292766414593564689),(1505,118211795869846),(1506,111607611670570),(1507,118208238706842),(1508,1040450824424702118),(1509,1040455773166624934),(1510,8523422700980582056135),(1511,72543592394192535630905361),(1512,125908511481958),(1513,8412692696942356586638),(1514,128107534688406),(1515,797205857883873312),(1516,355810761995763729),(1517,4169256927072885145629),(1518,481918149437308975),(1519,563012083009536042),(1520,8855495625550381531290),(1521,1089973376687194255),(1522,15503999119),(1523,508942495175229454),(1524,91812442529834),(1525,94017841135663),(1526,101167352037535),(1527,98410317701162),(1528,127007553347743),(1529,292766964282294289),(1530,56524034363536096271450254),(1531,927828394320977935),(1532,508963937799503889),(1533,355810211233259542),(1534,2914833287466285522969),(1535,4169401059855294529565),(1536,62871706577752443885592712),(1537,10671562897),(1538,842261101920100502),(1539,8855274911783164182555),(1540,1085496717980573866),(1541,119861130215514),(1542,7896071189864206557207),(1543,65894057790558943997853713),(1544,1121530461661241528),(1545,7600923336362504347663),(1546,1089970077414260850),(1547,837768498281513018),(1548,968374536943960223),(1549,96218006151321),(1550,102816149790893),(1551,56523923687580202316316702),(1552,133055739805907),(1553,810742502202261534),(1554,4612194984014454849553),(1555,4612194984015260254237),(1556,8412557569709665771688),(1557,58035339234529919429312576),(1558,864790096045736000),(1559,100617260753049),(1560,1117026313418776754),(1561,96768768655519),(1562,4612194984015663161404),(1563,1085463729074913439),(1564,118209245339802),(1565,1116998273120755879),(1566,436899746691678225),(1567,1040445325658235025),(1568,127007083249801),(1569,4612167956919938048026),(1570,1094503917571063974),(1571,1094503917638443174),(1572,102816753819818),(1573,101716571013289),(1574,118209782366383),(1575,1053944579131490463),(1576,121510666354899),(1577,7969898751338826875028),(1578,837765749569536142),(1579,842269349196808334),(1580,833262149740863630),(1581,788225053955334286),(1582,7600567523956274872380),(1583,100617059385486),(1584,1013397337601654926),(1585,4401815256244570643064535781703824),(1586,9150287705671201398812),(1587,9150566928848098377817),(1588,9150634525731381903510),(1589,833266548525547670),(1590,75264598406562216347639958),(1591,508966138030923808),(1592,1089990971020861590),(1593,1053962723422486682),(1594,986406528444915871),(1595,563003285641371677),(1596,73147945028897312072712335),(1597,3800466176182080364561),(1598,8265010643666361106462),(1599,4612194978517701885969),(1600,792729752423358606),(1601,9002956969457071571008),(1602,121510666248348),(1603,72543592520302671315025980),(1604,124801818386474),(1605,8633787863964255625246),(1606,842269349196734606),(1607,127008761053359),(1608,96768768680081),(1609,56523923687580201645121566),(1610,1026944424327389329),(1611,1117015867252736089),(1612,1085496717980590253),(1613,8892141388778314014750),(1614,914289554805448751),(1615,7600878300365559554063),(1616,990912328639144093),(1617,1117024664621359272),(1618,981871586695684126),(1619,1094503917571219657),(1620,128105386942614),(1621,436899197137412125),(1622,9150679559526484951190),(1623,132501755133982),(1624,1053910488633172043),(1625,1121524412602171542),(1626,7896134288640320413774),(1627,8929233021562488823895),(1628,73148535320217816925634729),(1629,828762947488833686),(1630,828762947488833689),(1631,869295895434485913),(1632,7121294485151041167390),(1633,1058472916629209118),(1634,129204831371294),(1635,129203220455454),(1636,128104850071694),(1637,508966136890007569),(1638,247715023881977881),(1639,8855364996965891448886),(1640,7121262966551994310710),(1641,562982392370028573),(1642,3210089279036695240729),(1643,119861331779735),(1644,14430126223),(1645,544988885588344857),(1646,1008893188419584033),(1647,1117026313418735794),(1648,1089973376687399062),(1649,127558852329623),(1650,927820696397815889),(1651,1022423230701822124),(1652,824254950418817166),(1653,7084252339176946802713),(1654,9150666051479267508390),(1655,12349530255),(1656,824246703410593945),(1657,8707921672960638042284),(1658,995364245246730300),(1659,101167352111263),(1660,8265069165717538734161),(1661,114363102257303),(1662,106113476263966),(1663,1094475876803190950),(1664,127008761258153),(1665,1116991675178483832),(1666,8633945524040772264110),(1667,968375087236792473),(1668,9150679559526753444023),(1669,614091710362990689268201234599),(1670,614091710363008705866069606569),(1671,8412728729038313152669),(1672,1040455772025438313),(1673,563012083009781808),(1674,124806650757288),(1675,8412557571359201657000),(1676,113811266068646),(1677,129205167063215),(1678,1058452027854938273),(1679,1099011914909573335),(1680,4612194978516896579613),(1681,990912328102273181),(1682,4612194984015327404061),(1683,972895729361543321),(1684,68915671624569631903293594),(1685,1085492866602901649),(1686,1094478076094898346),(1687,8412557571909225906343),(1688,113811198918822),(1689,4612194984014454988817),(1690,136899801776158),(1691,127558852731046),(1692,1053969871388991654),(1693,1080993118353236138),(1694,8855148803289835233310),(1695,1040432681274720431),(1696,8523364137141049614495),(1697,9150666051479267631272),(1698,69823878640316744065187990),(1699,118209849516198),(1700,126454440845342),(1701,126456052301854),(1702,8375664084311025746090),(1703,1040418382992457758),(1704,1121521114201645228),(1705,4464621008333423632416),(1706,810742502202212376),(1707,73449364818067722708861100),(1708,927840490828922958),(1709,981870484633411611),(1710,8043483010116975058958),(1711,8265123242997524987979),(1712,3948017612972643278879),(1713,16242229430),(1714,963853886832238615),(1715,702645114417979425),(1716,711654509138894875),(1717,7896044219949998620695),(1718,963870386016215063),(1719,1008885483583037465),(1720,1008905284121591904),(1721,1035926881885814886),(1722,3947895998188370518033),(1723,9150620988537844391975),(1724,8966144560948835467414),(1725,1094502817254269129),(1726,4612194984015327404091),(1727,579423642843651365854587134011),(1728,1094498966815842487),(1729,8966176069101918019757),(1730,73450914380600910689001650),(1731,8966176086146227331247),(1732,292766964819157017),(1733,355810761995763743),(1734,4543799557155107736773363735101585),(1735,211686776753012753),(1736,16242098231),(1737,8855301948225745174700),(1738,4612194984015730008111),(1739,56826413437437686773571754),(1740,1099011913835569335),(1741,463918595744325646),(1742,544971292999589936),(1743,72542264296171569928200206),(1744,8744693534779314937998),(1745,4612231013360290201648),(1746,74961665921305920362119200),(1747,211686776753045521),(1748,644064778452729887),(1749,72541378784902590369103902),(1750,8855364976075170578464),(1751,1117026313418793143),(1752,7600923328665922953231),(1753,8486484114706763743264),(1754,981863890114289680),(1755,1080949679992610877),(1756,5829463893706811899934),(1757,7600409874877357883424),(1758,136351656935452),(1759,65893541006984408381775886),(1760,539804123892523433959388209184),(1761,8966158054153451397289),(1762,66497856833787026402918545),(1763,8855139752660340957216),(1764,1116978477548445757),(1765,8707655931444491026493),(1766,6863008500583537827867),(1767,66498483964537087903039633),(1768,55617266144289887205113992),(1769,37782510941182860168790047),(1770,74961444434246009039880223),(1771,1094492919233421465),(1772,596758130264273693579135918225),(1773,66800826302568819349110920),(1774,702640713217089569),(1775,128658095661223),(1776,1035883995898552411),(1777,720663361889706129),(1778,6973711525362110013470),(1779,8855491110951476633678),(1780,9150512902143969075257),(1781,65289853400915678606860424),(1782,136354878177310),(1783,4462605538907061055616509398958228),(1784,6789226060323517489194),(1785,7084252339176946802719),(1786,3948040130970779901981),(1787,1026919682966642856),(1788,133053122068510),(1789,15436529779),(1790,9150639005135377129515),(1791,136354073067610),(1792,4612194984015663063088),(1793,8855491099955487432747),(1794,16644489340),(1795,554659402592785821868665602096),(1796,7600896314764337471503),(1797,8855148782950950502430),(1798,128658296430698),(1799,130304208896168),(1800,436881601528569878),(1801,8671001163215454716076),(1802,136351925583930),(1803,136353804828750),(1804,136350045888542),(1805,8855301930079440609313),(1806,864774697848676383),(1807,711652310518341665),(1808,136355549462640),(1809,126456052252696),(1810,477899263356943534823896784927),(1811,702645111263338527),(1812,711654513232846881),(1813,1080962878159519856),(1814,9150512885652569923662),(1815,9150566947541339070491),(1816,981883686357368922),(1817,9150422813660022513722),(1818,74961001559291691874877472),(1819,1094503917571096749),(1820,1116976278793887833),(1821,1116978477548707933),(1822,1116978476005171287),(1823,927827291655610446),(1824,74961001559291691874869280),(1825,74962256181087482048905248),(1826,963853891463290969),(1827,711652310518079505),(1828,711652313672720417),(1829,126458468679770),(1830,15436791932),(1831,8486186877131357364311),(1832,136354073329754),(1833,136353804419100),(1834,1080992567254687822),(1835,65892065627767376286711841),(1836,5030631858818824550956803394641953)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574519,get4 s2574519 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574519 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1eb472dc5c30ff9 0x1aac0a786cc9cbb 0x1e742e087949cbf 0x1e7c6f385fa9cc3) (w 0x23dc6b384dc9cc7 0x45c21f808a9ccb 0x180470b4e678222 0x1ec63d886f09cd3)) (q (w 0x111473485c30c02 0x340a735c0b51cd3 0x9241a04e6d8c02 0xfb4346817982f2) (w 0x39b419086010ffa 0x1c42737ca2d04ca 0x170c2228e6f0c02 0x39bc3008e3c9cdf))) (q (q (w 0xe7c5a74e3d8c0a 0x38f671e84e09cdf 0xf741f68b630d19 0x217c30287fd09c2) (w 0x39c616884450b86 0x22fa71ece6b1c7a 0x50c2228e6b8c02 0x28b271ec4dd1c7a)) (q (w 0x50c7354e7384ca 0x228271ec4451c7a 0x38c2735c4450c02 0x375273ac321063e) (w 0x205c3c74dd58c02 0x2c645554e778e92 0x265c368859f023e 0x2c47d8cd30a52)))) (q (q (q (w 0xaac15282570026 0x217c38888bd0356 0x50c05a8e690c02 0x64c2e18095088a) (w 0x2562358e3d059a 0x2aae25a8bcf1b69 0x2560a180951ba9 0x39aa3d8c7b11c2d)) (q (w 0x18043d84095812a 0x170c2228143016a 0x50c7388a2e8f63 0x1804222871108d6) (w 0x39da04ac7b1012a 0x13ec6d747b197f6 0x9a46c28a2e979f 0x3756005825a9b0b))) (q (q (w 0x165271ec3dd16c5 0xaaa2cac1ab09f6 0x107c059895592aa 0x293a734c0950056) (w 0x29a45274e6b8872 0x39c657184fd1a3e 0x15a243fca6910fd 0x10ec08d80351756)) (q (w 0x3c41b384971632 0xa744c18d7908c2 0x21fc2d085a51a2a 0xce420f88eb09b2) (w 0xb1c168802b067a 0x50c05a86051cd2 0xb34734443b812a 0xfb44a3443b8876))))) (q (q (q (q (w 0xfb4118894694d3 0x29ac3008e709cd3 0x25421d802b083e 0x1e844b7874a8877) (w 0x25be25a8b148f43 0x1364535c8f71c85 0x1f146338c0e9c87 0x303e71a8e411b6a)) (q (w 0x22ec60b84b51461 0x13ec6a14e359c62 0x5e619081789a87 0x18043028e43181e) (w 0x38d2738c19b1c83 0x39060a180b51c82 0x390420a88eb1ce1 0x10ec05a8a2d04ca))) (q (q (w 0x2d46074e418286 0x3dc6c64c0f8286 0x390c0458c0f1b1b 0x1e8405a84d90836) (w 0x18140a180950876 0xce419e82c70c02 0x102c03b4c0f9c82 0x118c24b8dad06a6)) (q (w 0x118422e800906ce 0x21fc2d2829d156a 0x390419e833b181e 0x2d426c86050c02) (w 0x50c04a843b0f42 0x1ec604787b08f43 0x1ec443fc1a90555 0x10ec0a187a1059a)))) (q (q (q (w 0x36d45558ad88f43 0x1f1256cc4e109ba 0x1a32607c75f01ce 0x11d440d87f71cd2) (w 0x2d426c8ad91c72 0x2cc015481b8286 0x117a720c0951b5b 0x2f442cf8e439366)) (q (w 0x39c628889ad06d6 0x2f0c5d1882307b1 0xaac300836d19de 0x2d426c802b1c82) (w 0x1d7273bc7a1012a 0x206a73cc7550b82 0x1054475481b8876 0x2d1a71ac19b1c6a))) (q (q (w 0xab46568509001a 0x133c5c78a3a9cf7 0x22c5a784630736 0x3dc5e1859f08be) (w 0x136473d896906da 0xb1c40d8143016a 0x2cc19e860505a2 0x1e8473b80950056)) (q (w 0x2d1a40dc2090876 0x38d40cb8b8f80a6 0xb1c01580b31036 0x1e8421d80951cee) (w 0x1e861a984968877 0x10ec1668e4110fd 0x6446858a1c8877 0x21fe1638d569037)))))) (q (q (q (q (q (w 0x287605981b504b5 0xac3008cdf09fa 0x342e1348d851a0a 0x10ee04a82090876) (w 0x1fbe2df85c10fdd 0x1a326abc5c71001 0x39063458e358b7e 0x1d744028cd30da1)) (q (w 0x39ee2df87fa9cef 0x390e1b58bd11c85 0x1a343fb8e690ff9 0x7643fc4e7d900a) (w 0x27a41ec4e7f8ebe 0x3a060088cec93d3 0x10bc411898d0849 0x390e2888e429047))) (q (q (w 0x38c265cc1911971 0x355c3f84e8393ae 0xe543ce4d578fde 0x3a162858520872b) (w 0x2bd473dce7b0ff9 0x10ec3028601072a 0x208c2804e878286 0xdac72189ad08be)) (q (w 0x18047438dad0056 0x10ec04a80b509b2 0x18046ab48238c0a 0x208e21d88231d0f) (w 0x1fb2744c5bf0ff9 0x3a363fd8e8b8b8e 0x3a3e3ca85c70f35 0x2fec50fc08f143d)))) (q (q (q (w 0x1ff4716804d07c6 0x2d426c8601192e 0x208c23a84630286 0xdac22f4e918c0a) (w 0x180464b8dad1d27 0x118c05a84d91d22 0x10ec74380951046 0x10ee1b58844812b)) (q (w 0x1bba411c30117b9 0x18146d54dad8b7e 0x308a6d5c0950dbe 0x95c4114e739ce6) (w 0x39cc126881b0682 0x5e430085e70dd6 0x180437885c10dd2 0x30c2411c0950db2))) (q (q (w 0xb34175829b8536 0x179c37585611046 0x180437885c10dd2 0x1bcc36c86050dda) (w 0x18043788dad012a 0x4d47148e470cde 0xbae04a80b51b56 0x254175847519f9)) (q (w 0x13c40598e4285d7 0x1bb437988bf1b2a 0x1bc46d685e70dd6 0x1b6417586010c0a) (w 0x180437888ed012a 0x16fc37842eb812a 0x23b637786011047 0x2541758cfd945e))))) (q (q (q (q (w 0x13c40c286ea9b57 0x1bbc6c08bcf1a5a 0xc5c30286ed0b7e 0xbac16682c71846) (w 0x1bcc6d582d10de2 0x13f46844185812a 0x16fc3778dad9b06 0x308c3788317030a)) (q (w 0x36ac16382d1059a 0x38a204ac2eb012a 0x1a7a0c2cd55063e 0x12d435085c315c6) (w 0x1ac430086af09ba 0x7645f442eb812a 0x9943548223054a 0x6146aa8d430682))) (q (q (w 0x4d404a86050d32 0x1aa20c2ce2902f2 0x95c180859517ba 0x6ac12682a50682) (w 0x4d40a3866b030a 0x180404a869905d6 0x1d6466986cc830b 0xa9c12b84d30ffe)) (q (w 0x1b42175c043161e 0xd022cac7f711fe 0x2c0c0c24325864a 0x1ab42df86ae830b) (w 0x34547078cf295c7 0x350e18f832117d3 0x6143008b0315c5 0x2ce464b4185812a)))) (q (q (q (w 0x61423184d90c02 0x10d447341859606 0x2ac683845d019e 0x20142ca875c819f) (w 0x36ae2e086a68b2b 0x38a604a8e0f8d5e 0x167c42f80ab12a9 0x94c0f985891c8f)) (q (w 0x8245168d430682 0x38a430284f902ea 0x19b2739c1850c02 0xbac26e868f097e) (w 0xbae3028e731736 0x39dc2348d270055 0xbac2318a2d04ae 0x6143008e291ce6))) (q (q (w 0x94c0f9858885d7 0x355a129cd430682 0xbae0c2860105d6 0x162630081851c51) (w 0x2fa6516826517d1 0x349e104817909f2 0x7d41018e470ab1 0x28b45f482490682)) (q (w 0x614175817d0c02 0xc925f4c5890412 0x2fa40c8818f049a 0xbac2c4817d1a4e) (w 0xbae30081851aae 0x1fcc3f58e690d09 0x181473e85c10fda 0x17043eb43258c02))))))) (q (q (q (q (q (q (w 0x994736819b17d3 0xc940bc84f9145a 0xc962c482eb030a 0x1fcc3f588ff0d91) (w 0x18042ca85c10eaa 0xbae0c282eb064a 0x61617581851d0d 0x382a175ca690cdd)) (q (w 0x1bb469e866f07da 0xaac0d5819a864b 0x22fc2c4c0ab1bae 0x1804302832502f2) (w 0x1bac04a86930dce 0x1bb2192c1850bce 0x12fc18686050c1a 0x179c37583250d66))) (q (q (w 0x23b40c286d90de6 0x180470c430d830a 0x61418686e9064b 0x13ec6ca86a8830b) (w 0xb34168829b09e2 0x181435586990d62 0x36ac04a8185059e 0x61416782d10d5e)) (q (w 0x16fc356429b812a 0xb44357829b061b 0x61604a8185059e 0xa6e4d388170d85) (w 0x165604a86010d5d 0x1654476c2cf1605 0x355c1678a2e9a4f 0x165469386011a7b)))) (q (q (q (w 0x28bc1864595830a 0x1372693c095030a 0x13641048d0b08da 0x342e2ca85d5030a) (w 0x1a42693cd270b29 0x12d425f86a101da 0x1ac41348d0b05f6 0xb1c1668d55062e)) (q (w 0xc340c280951a4e 0x175a685c0950b2a 0xd40da825b0016 0x341440d8e251aaa) (w 0x19ac09a8269179e 0x17541868e27028e 0x2541048d0b1b56 0x148a186c595030a))) (q (q (w 0xc322ebc1ab0396 0x1b1c0cd481b91da 0xc640ba834091db 0x61469e830c979f) (w 0xc362ca85d51036 0x25434982cf19f9 0x1eb204ac30d030a 0x1b320c2c6ab08d6)) (q (w 0x2eaa186c66d07da 0x13822cac3dd07b2 0x1eb240dcbab1cb2 0x1b0267ec7ed0b9a) (w 0x1d2a685c6c90b9a 0xc32693c69908d6 0x1ffa186c4e113be 0xc3469ec68f09a6))))) (q (q (q (q (w 0x1a4423586c0861b 0x350e64b830c8d83 0x319a6cacd6709b2 0x2b465d4cab9956) (w 0x386604a81631c17 0xc32712c0b112a9 0xc363028e191ace 0x38944c184151955)) (q (w 0x31947198c970162 0x25426c830d08c6 0x252186ce190c02 0x18046ab830d1652) (w 0x6d45f6430d861a 0x15cc1db8da098cb 0x2b452845738aea 0xc34655c16d14a3))) (q (q (w 0x2c4098430d812a 0x32fc1864da1809e 0x325c40d430d812a 0x17043e14cbf89b2) (w 0x34f45558db3093a 0x10542cf85211cae 0x117c66c84630be2 0xab43028bab197e)) (q (w 0x35c075800d001e 0x2b4495812d0262 0xb44167809502c6 0x27543ae4aab861a) (w 0x32fe2cf852493ab 0x336269ec33d0619 0x4c407a8db3883e 0x18146ca80b1025a)))) (q (q (q (w 0xb3c04a8aab1a7a 0x254655830d05a2 0x239620a88e49557 0x2f8e0588be30261) (w 0x24ac09680eb1035 0x325c3028d95015a 0x25426c8d3d17c6 0x2aac18682d1059e)) (q (w 0x1e72186c0951956 0xefa40dc68d008e 0x82440543bf840a 0x25e14780969017) (w 0x3762555c7d71169 0x141432a4be38496 0x62e0c584f28a0b 0x363a279c14517e5))) (q (q (w 0x62412c4655828a 0x9660c88d0c8313 0x224a5f9c4fb0b41 0xc745f1489382d2) (w 0x62e283818a97c7 0x141e0968c790261 0x5b409a86011a85 0x2540b1860502d2)) (q (w 0x18146a1416389b2 0x181456c416989b2 0x118c00180d282db 0x5a4051813102da) (w 0x297a0b4c163012a 0x32f46b3416d81de 0x2b64300816895b3 0xc340b1816d14c2)))))) (q (q (q (q (q (w 0x58c04a8a51012a 0x4b414e82fa82d3 0x325c73280e90632 0x5a416884d9059e) (w 0xc3404a816302da 0x58e04a816314a2 0x31c20b4ccef10f1 0xaac0b480b101de)) (q (w 0xc3404a833d0162 0x2c4186850702c6 0x36b20b4c09502c6 0x21fc1688317036a) (w 0x5a4134825b054e 0x25418681630162 0x58e0fc819a812b 0x1a320b4c047138d))) (q (q (w 0x340a0fcc67d0b86 0x2c465d42d1916e 0x141e2b087ca861b 0x309233ec8091c0d) (w 0x3c425442318462 0x1b842e486ee9013 0x271e06e86d2916f 0x22ca56cc31f1ae1)) (q (w 0x2312638c0950c0e 0x165427048c58346 0x32ae51187d08b2b 0x1d3a65dc1b119d9) (w 0x337a3a5c74b08d2 0x32f613484fd1a0a 0x19d2682c3ed1b69 0x17043e44d0d98fe)))) (q (q (q (w 0x25444b389fc9a7b 0x7147404951883e 0x350e5958bcb1c86 0x1d3c37288ff0f95) (w 0x13443748ff8d8a 0x23fe47f87d29acf 0xdc42f88cbf0559 0x4c466c8aff036a)) (q (w 0xd5a65fc0b1061a 0x2543e94ae795ce 0x23c5fd4d8f8e4a 0x376640f8a4e9b2b) (w 0x1d72404c41f1012 0x17043e8474b8e96 0x356c3714e078f92 0xfe438a4e199ad2))) (q (q (w 0x181463888f50e3e 0xfe609a86071b1e 0xfe419e80b31301 0x1f3c2df87d0867b) (w 0x1c56303809507f3 0x15a38fc4631671 0x13c432d47158e2a 0x2196638886491eb)) (q (w 0x287438a8d851979 0x381a432c71510ca 0x32f63038057012a 0x334a14dc08f0535) (w 0xa6e14d82a704ae 0xa6a19ec33d1979 0x2c0c40486a3026e 0x1d3c47f86c509f6))))) (q (q (q (q (w 0xcf465f86e51b1e 0x31c43028cbd0e2a 0x219402b80950c0e 0x66c0bc867c8537) (w 0xa9c0d58e7104ca 0x1f343e580b30556 0x5e4129467d8f8e 0xa9c0d582650336)) (q (w 0x19f427d80b30556 0xcf43e38d8f0536 0x31c43028cbd0e2a 0x219402b80950c0e) (w 0xdc42f8852684a7 0x32f41298b39036a 0x94e302805718e2 0x28bc19c8dad10fd))) (q (q (w 0x22d214dcd5704d2 0x6c4152864b04c6 0x339c0f08d96867b 0x142419e833b0672) (w 0x94c302829b005a 0x2aac2e08d028537 0x313411f823904ca 0x7741298d5710be)) (q (w 0x325c2ca433984a6 0x33bc05980131c92 0xa6c3038b291606 0x142445a8265048a) (w 0xb4152864b1772 0xce430282530362 0x142445a826507f2 0x6c4152802d0c96)))) (q (q (q (w 0x94c30386050672 0xce67248da48537 0x181c19c8b3b08bd 0x16c724800f154e) (w 0x87c028805f1756 0x1814129833b035e 0x381c167c29b059e 0x167c57043398c0e)) (q (w 0x140445980b3055a 0x6c465d821903c6 0xb341678d710672 0x94c14d82c70676) (w 0x1b6a129c6050c0e 0x19da14dce1d1c3e 0x56c34c42cf82b2 0xc2466d43398e8a))) (q (q (w 0xcf602a89b48677 0x160a1fcca0d05fd 0x1a6a2cac22f0bb6 0x117401542cf859e) (w 0x1b6a33ec46308d2 0x95c17847159be6 0x20264c5874885e3 0x21960aa81490d65)) (q (w 0x52436f47158e2a 0x524374487f8ec6 0x23fe2e088b58eda 0xbba4c5c57b1009) (w 0x57c67849b5924a 0x31c618482769557 0x68c10c4cbd896a 0x138c3134cbf8486)))))))) (q (q (q (q (q (q (q (w 0x339e18382ee8c4f 0x17043b68c710fe5 0x249c1e94d859cf2 0x1ddc25f86ba9b1f) (w 0x36146f087ba9b2f 0x56c3354d858b82 0x207c2674da582ba 0x1aec0a986769bc3)) (q (w 0x5243b541539bba 0xc243124ddd8dce 0x38961c883cc9be7 0x20f6198883d05d9) (w 0x2632713c1650261 0x13fa714c39f15d6 0xe7c4968b4f06de 0x391e134886c9c87))) (q (q (w 0x30a272bc1af005d 0x396610f8221038e 0x9ba599c39d1665 0x6440c782a91a8a) (w 0x351628585450be2 0x25a2732ce03041d 0x19fa736cbc3084a 0x65c7094e719026)) (q (w 0x17c41544e138a12 0xaa65e5859f0a4e 0x169a6ddcdbb0e91 0x10d406645a784ca) (w 0x26ce74289b29ce7 0x227273bc22f0afd 0x106c5394e7d8832 0x32e63d28cb89d03)))) (q (q (q (w 0xd94742cba315d9 0x3a461cc89669d0f 0x186a74ac2230431 0xe445024097812e) (w 0x3a5e20d89fc8c37 0x120423f87e506ad 0x226c1d78b6e9d33 0x293c2fa8a8c96df)) (q (w 0x2edc3934e9b903e 0x21ba74ec7430ce6 0x5443354e9f808e 0x3a8e052833c9d43) (w 0x3a961a9841d1335 0x3a9e0a681570cd9 0x1aaa750cea10d21 0xcd2754c68902ae))) (q (q (w 0x2f344034eab9552 0x3abe1b68b229d5b 0x1d5c3ac8d250ebd 0x3c54f4eb18d72) (w 0xf6a759c0a5142e 0x2bc5c44eb5874a 0x6de07581b69d6f 0x33406982850119)) (q (w 0x3aee050812c9d73 0x1cea750cea71d41 0xae43944ea78b8a 0x1e7c5c887c48573) (w 0x271c3e24ebd8ff2 0x321e64387bc938f 0x209a75fcebd093a 0x271c75e4827801e))))) (q (q (q (q (w 0x3b065548330938f 0x1fe43cf8d610f89 0x4ec3364ec38de6 0x10545184ec5828a) (w 0x1fdc19d86a89d8f 0x1db2764c7cb0ede 0x3b363948ecb8b9e 0x1dda767c82710f1)) (q (w 0x1b9258bc7d3162e 0x3b463e58d5f133e 0x1b6c378833b0d25 0x199436d4ed38dca) (w 0x1a8c6b786e49dab 0x21fc3c84d6f9c92 0x1f2c0a4876e90ff 0x3b5e0a487669c93))) (q (q (w 0x1f0c3b3833b0d41 0xc24731433b8f6a 0x57433d4ed98ec6 0x1f3276dc7910ec6) (w 0x1d9a6bfc7691afe 0x1a1a76ec67f02ba 0x3b443da4edf82ba 0x3b866b086ec9da3)) (q (w 0x1baa76bced70dc5 0x8bc4374ee39c92 0x1a6c09b86da9dcb 0x50434841378d76) (w 0x57460186869dcf 0x16c02b886f0ede 0x4d405281310082 0x388c0ad8ecc9dd3)))) (q (q (q (w 0x2efe5df87669dd7 0x3bb63b38309190d 0x1fda777ced90f3d 0x3b843df4ea79d4e) (w 0xe4c1748b909dc3 0x574601867485d3 0x2c52778c7450672 0x23944fe4ef38292)) (q (w 0xeec40f84d49deb 0x261a77bcafd09f6 0x2aa44454ef983b2 0x3bf604988169df7) (w 0x3bfe1a6834f099d 0x57c780c0a51711 0x1e7466d869d1e07 0x1e443b183090bfa))) (q (q (w 0x126a66dc60309a2 0x7645ee854f12fe 0x3b7c3e5497f8726 0x56c60186a89dbf) (w 0x3f461c4f059dbe 0x306c60c8efa9e0f 0x306a60cc4d11e0e 0x3062783c4d102be)) (q (w 0x1a3260cc5fd0c06 0x25fa784c681197a 0x300c764497f8612 0x19941168f0912fe) (w 0x180c2578c1900ae 0x1f0a4bfc5fd19b6 0x17f4257897f04ee 0x55c340497f8612)))))) (q (q (q (q (q (w 0x3c0460ccda50d46 0x4d452f4da5826a 0x3c065c887f69d93 0x300c19d4f098b8a) (w 0x49476480d71e12 0x25fc09a8da51b42 0x17f466d8603095e 0x232c59c8d848677)) (q (w 0x25fe3ba876905ce 0x5a434d8f0700ad 0x232a0b4c76902b2 0x5a46d2c6771b42) (w 0x1dbc1c9897f026a 0x336c2fe833b0ece 0x167c4f941698c06 0x133c1dd83af0aae))) (q (q (w 0x2c422e845f0862 0x13447818efa8677 0x5a430185fd0676 0x25fc09a8eb692ff) (w 0x17f419d88ca92ff 0x1814301816912fe 0xcee2e787f282d3 0x1f4c6728b170d1d)) (q (w 0x1d0c58e833a92ff 0x12bc4bf81611b42 0x18140b4860309a2 0x25fe13b879c82d3) (w 0x177e26e85df1429 0x27ce36d8d610edd 0x35847244a158ec6 0x336e76b87b4962f)))) (q (q (q (w 0x2bf427d83bb1bc1 0x378644f85a499cb 0x39263728cbd0de1 0x37cc75bcd610f95) (w 0x39261848e4912fe 0x2ac560cac108b9 0x1bac76983931182 0x2c5c2578e4910fe)) (q (w 0x28542578e4910fe 0x37b250ac5fd095e 0x27f420a8b179462 0x5a42578a1519ca) (w 0x27f250ac5fd0c06 0xc242ef4e499d8e 0x1b8c3b38ed70f86 0x12bc2fe8a150f6a))) (q (q (w 0x376250ac1690c06 0x181450a4dd989e2 0x3b4e2e78730942b 0x2012761c4af1d85) (w 0x33943f985c10bfa 0x28540b486031d86 0x28564758ae682d3 0x116c26584cd1799)) (q (w 0x29f420a8dbd11d6 0x388475385610cbe 0x12bc76c4ae7895e 0x2f3459c8ae6979b) (w 0x3d47674ae782d2 0x2f340b28b88979b 0x9cc2fc4bcd8162 0x17043b6427385da))))) (q (q (q (q (w 0x2c5a77dc7751d87 0x293c20a886b179a 0x12bc57384fd103e 0x5a42578eed05ce) (w 0x38843068ea695cf 0x2e2607e8b889e07 0x3c1e4608d611d4d 0x2b9e0b48ae70c11)) (q (w 0xba2785c2531145 0x388475382e98ac2 0x12bc78582531e06 0x37fa786cae702d2) (w 0x2b9e5738f0d04a6 0x1b22509c4151425 0x12bc77b89fd11ca 0x2a3a472cae70b82))) (q (q (w 0x1fb456a8a139426 0x2852786c4af0fba 0x159a509c4af1426 0x1db437f87810faa) (w 0x284c3eb80e506ea 0x132c2668f0d095e 0x5a457385c111ca 0x6541508cde8acf)) (q (w 0xd942bb8aed08be 0x1db40728afd09f6 0x159c184876b1196 0x2b9c2e088e5099a) (w 0x3bd4368456782d2 0x3782472c567095e 0xc242d58ec701ce 0xc2425785f9095e)))) (q (q (q (w 0x284c4358bcd0de2 0x1dd447284cb099a 0x2b9c0b482e70ace 0x22d46d086848acf) (w 0x1db46c2815d026a 0xb9c43585c10f92 0x3b3c0588b8891cb 0x2e266f986f09427)) (q (w 0x1f443ba886b1426 0x159c2688ce511ca 0x142466f456795ce 0x181c2b348e58332) (w 0x3616129886a979b 0x2b9c2b38bcd19ca 0x1eec4978afc8acf 0x1f0c25783090b82))) (q (q (w 0x2bf63038ce4925f 0x2bf45e6c5c10f75 0x159c3e1892f0ece 0x24be2ff856795ce) (w 0x2b9e3b8860d0edd 0x1d8c3b882e90edd 0x3c1458a42e98612 0x2bf65c887f50f96)) (q (w 0x199440e81bd0b65 0x159426e842d1116 0x386a0dec5fb0bf2 0x1f6c0de8135112a) (w 0x164c30687cd0e02 0x1a1c02d89e0837b 0x1596117823700ae 0x19940ad8ee90d51))))))) (q (q (q (q (q (q (w 0x6f43fa87cb0aca 0x3b645738afd01ae 0x3b820dec5d505d2 0x3bcc37545658c1a) (w 0x15962b287f50ede 0xba40de8ed11dde 0x12bc49784d119ca 0x1cb20dec56702d2)) (q (w 0x1cea2d9c7950b9e 0x1a122fdc7eb0b9e 0x4d40b08665046e 0x20762a88a5e8fd7) (w 0x173c3f6876d0fd6 0x10540b484af024a 0x24bc2688a1313fa 0x37cc36f41bd837a))) (q (q (w 0x3b423f5c7910ec6 0xb5c68345658aca 0x225414d8b14912b 0x28c466286ed0dca) (w 0xeec1d785570b3e 0x27f420a8431099e 0x1fac2b384af0aca 0x15960b4892f037a)) (q (w 0x15941848e490db5 0x1bb20dec4af037a 0x173c39e45659916 0x173c33947eb8fda) (w 0x159c30081bc912b 0x27864138a44837b 0x137c09a8edd177e 0x10c426783b5077a)))) (q (q (q (w 0x1ed41f184af13fa 0x6f43df878f125e 0x6f62b3860102d2 0x6f42578ef7138d) (w 0x1bcc0a088168acf 0x23c05580b10d62 0x24bc2ff8e04925f 0x159c072836508be)) (q (w 0x159e0de87c50fd2 0x33943fc83931585 0x1e7c25785670fa6 0x6f43ff87770f8a) (w 0x1704402416982d2 0x173c3a145678fe6 0x5a42ff8566925f 0x284c49749c7837a))) (q (q (w 0x28c4379492f8fe6 0x13444fe8415125e 0x6f43e284af138e 0x94c702416982d2) (w 0x5a40de8601125f 0x6f632f87d882d3 0x5a24e3c13b1dcd 0x13c76d4a1389ca)) (q (w 0x57c052813104ee 0x177a518c7630612 0x1e4451886df10fe 0x28c63ce87630612) (w 0x34561c59f0559 0x492573ccd917ca 0x4c406b8ae71e12 0x2bf60af80a5025a))))) (q (q (q (q (w 0x23325c8ceb70dc9 0x244c02b4a099412 0x3241558bb9033a 0x326c03a80790082) (w 0x375c5c881490dd6 0x4d44388a090156 0x27cc2e2860918e2 0x1dd45c487d09227)) (q (w 0x28c457e891313e7 0xef41da84d1095e 0x10dc24b8ce5099e 0x244e0b48a131dfe) (w 0x2940988ae71bfd 0x3b5c2ef4a0982be 0x1ed41848a090dc6 0x125c48987c30ece))) (q (q (w 0x10dc77f84d1095e 0x1f32489ca1302d2 0x183470d45078a0e 0x28cc3fa4a0989ba) (w 0x3bb41748d7f1412 0x244c24485fd1db2 0x5a423184af19ca 0x154409642e99426)) (q (w 0x17043f6491382be 0x244e4898b169413 0x3b7413980d70251 0xc2426e81351dae) (w 0x335c48987670f6a 0x118c27e8a4f082a 0xab44834129892e 0xc00681e90196)))) (q (q (q (w 0x40c55a859f00b6 0x155c2ad812d0262 0xb9c139c0a502be 0x275a489c437092e) (w 0x244c4f98d3d11fe 0x23fe1d783bb08c6 0x1ed41398ed709b9 0x12bc24b812911fe)) (q (w 0x3bfc268846305ce 0x10dc26783af0776 0x4a61748a1302d2 0x1d8c47fca010d39) (w 0x27ce6d08eea9227 0x492518c29b09b9 0x28ce2f785cf19ee 0x28cc57ec57b00ad))) (q (q (w 0xc344584a338f92 0x15c117832f055e 0x28cc09a8c191542 0x1da418485fd0f9a) (w 0x27cc60c48b18912 0x118c25784dd026a 0x3f40984a338912 0x268a58bc0b110f2)) (q (w 0x19da5c4c16908c6 0x2e2409a815913e6 0x12244588a330d36 0x5a450982e90252) (w 0x22c60ee805685d3 0xabc2fe87cd045e 0x1ccc332888b0446 0x1a8c18481411b12)))))) (q (q (q (q (q (w 0x28c424487690dca 0x12bc094848905d2 0x4a60b48a1308c6 0x3362174c2531199) (w 0x4b406b8dff1592 0x5d41298893014a 0x3c1c785812893e7 0x10dc24b89f304a6)) (q (w 0x284c26881291dfe 0x94c6ff84af02d2 0x27ce09486010252 0x28ce3c783e30f7d) (w 0x27cc67286011b09 0x1bb2094c1291426 0x3b4c3dd49f38286 0x4b406b8ebc9593))) (q (q (w 0x267c379815f014a 0x1f143cf87f90726 0x52413986f29713 0x12bc24b8b8909ba) (w 0x1f4c268846305ce 0xeec3f48eff16da 0x1ddc0b48437099e 0x1ac2139ca130252)) (q (w 0x1ddc13984891402 0x4a43e98463095e 0x24ba0b4c1691426 0x5a430081690252) (w 0x5a62e086d08253 0x19ea139c8e3060e 0x238e3b186df028a 0x2612509c94900ad)))) (q (q (q (w 0x197c7534b8986ce 0x1ed463384dc9723 0x142428589ea977f 0x1b1409d86e493d7) (w 0x2ee2645c7150ed2 0x28243fe4d3d95ee 0x9ce17382729413 0x1bb26bfc3070661)) (q (w 0x1f926f0c6df07c6 0x2cc58f4be997d2 0x30641678768963f 0x37ce2e78732859f) (w 0x1dc2724c4fb1d0d 0x2aec2d0485790ae 0x168627e85fb0b66 0x2aee4de826915f1))) (q (q (w 0x1dbc35d848f0db5 0x2aec4354af98ec6 0x3af630184d09d6f 0x232a758ceb10e89) (w 0x354c6e44ec19d82 0x1aca6e4cdb71526 0x3a82763c693029a 0x3b3e0578131009e)) (q (w 0x4de09b89c71d8d 0x1bca4e3cb090f3d 0x123e18987f9091e 0x1b4c365839317bd) (w 0x2e340ea89c7091e 0x37246db822300ae 0x12bc57c8ec11d56 0x135458e8b391613))))) (q (q (q (q (w 0x372626884e51d7a 0x105440e8daf1611 0x13546e484fd13fa 0x12bc0948ebd1d62) (w 0x207626884e509ce 0x1a6c35d814b1b49 0x139c40e81371d9e 0x139c268481d89a2)) (q (w 0x2c267818e0489cf 0x242c11a818b0a91 0x1b2c18889310726 0x271c24786d30da2) (w 0x2be45848a931b6e 0x32b20c5c4d1095e 0x2ac156845f0a3e 0x120c288818b04d2))) (q (q (w 0x33a0c5c4d11d66 0x62c27e886b1a12 0x207424184d509ce 0x134475e81291d62) (w 0x349437640cf895e 0x36f409d86f30dd6 0x2ac4fa418b95f2 0x3acc067818b04d2)) (q (w 0x12bc758881d0906 0x33e75e84d10252 0x1d5c3af89e50eb1 0x10c452e418b8e92) (w 0x33e26880cf091f 0x33c77b81291cf1 0x242e4af825a903b 0x21ac058830b0261)))) (q (q (q (w 0x2fdc405820e8617 0x2d140ea88270392 0xef41da86030ab6 0x207446384e70c62) (w 0x123c26a83bb075e 0x13940678c8509a2 0x33c77b881d0616 0x1dda067c4e709a2)) (q (w 0x4b2185c6d30276 0x1a8454f80a503b6 0x4ec0a681510dc6 0x12bc75e8c8683b7) (w 0x1d9c3e286c30626 0x4d419b44e7819e 0x20740ed8336903b 0xeec1d788c70c62))) (q (q (w 0x180c24787bf09aa 0x1b0c3b3831309ce 0x4a406787c50e9a 0x134430384d1190a) (w 0x76e19d8742819f 0x1ca219dc04d0425 0x84e609876d0426 0x33e26885ff019d)) (q (w 0x1d2433a8c3d0e9d 0x10dc2fe8496891f 0x57c58e84d59dfe 0x30a2273c0cf0c06) (w 0x20440c0463184ce 0x24c65538afe903b 0x139c301881d048e 0xdc446a819a92bf))))))))) (q (q (q (q (q (q (q (q (w 0xbf417d81e104ce 0x1e44716891293eb 0x139c301881c9227 0x244c20a8b90903b) (w 0x275417d826913fa 0x4a4257881d02e6 0x17f407e8109026a 0x39c240ec0cf0c06)) (q (w 0x1cc45df82b702e6 0x1d343b387c3167e 0x17f44af8057103a 0x42409a8129095e) (w 0x2076067860301fa 0x42409489f51c29 0x2ee41aa85fd01fa 0x133c26a80bd018e))) (q (q (w 0x20740678603086e 0x244e26e87b4817b 0x83c11689d70d01 0x2cfc46582fd03aa) (w 0x17f423184af091e 0x15c5fb891300ae 0x118c26a8173017a 0x4d409484af103a)) (q (w 0x33c30180fd0212 0x235445d40bd89ce 0xbec1b881e104ce 0x221c35844d585fa) (w 0x13461e868f02e6 0x2cfc3a184d50e4a 0x1e7c3af86f30fa6 0x3f430184e7017a)))) (q (q (q (w 0x4a425781350212 0x2a8433a40bd819e 0x91c2d844d5987a 0x17142fe875c89cf) (w 0x139e33a84e70e4e 0x12bc26a86d91392 0x1d5c1c986030e9e 0x1b64751867489ab)) (q (w 0x135419c814902ba 0x2f43a487450e9e 0x19ba19cc1290c06 0xe4c75344d5987a) (w 0x171433945b19392 0x228c26a85b10d1a 0x18c417d45b1919a 0x12bc2d8463185fa))) (q (q (w 0x180c05e833914c2 0x9a46264725819e 0x17f419c8725103b 0x244e12382268e4b) (w 0x244c43847258e4a 0x2f419c8a610e4a 0x37fa19cc0cf0c06 0x4a43a685fd103a)) (q (w 0x180c24743398672 0x35c4d2448f895e 0x16c4116826907f2 0x1e443b486810dca) (w 0x2834696472597ee 0x19ec4bf822d0602 0x9dc346467b97ee 0x2cfc1fc8301045a))))) (q (q (q (q (w 0x19ec26a812101ae 0x19da1fcc26917ee 0x1a3a33dc763187a 0x19ec1fc879f187a) (w 0x298402b87250b62 0x12bc24786030bfa 0xce405e80cf0252 0x123e6d08e1487f3)) (q (w 0x1d4c60b82d30b11 0x2b9c37d45899bae 0x44421f84cf076a 0x35c0558589006a) (w 0x171418087270242 0x1b6470489d50bbe 0x2f4257875d091e 0x1d7c19c805707f2))) (q (q (w 0x33c301874f0e8a 0x2b021fcc5fd0252 0xe4c5fd808f14b6 0x233445188c11d4e) (w 0x180c05e8a6100ae 0x12bc067833907f2 0xce62fe83f9143a 0xfe63a68a1d1bfd)) (q (w 0xce609483390bfa 0x1d3c0a48ef10db1 0x180c466448f8e8a 0x33c05e8a608b13) (w 0x232c0a488c0817b 0x180c2478589017a 0x123c50e83390252 0x17f409486030672)))) (q (q (q (w 0x39e46d7886b017b 0x2f605e84fd0252 0x4a473c84fd1d6d 0x1f2219cc4fd103e) (w 0x2ef434e45899be6 0x173c39445b18e5a 0x1bee66b89f88cf7 0x241205ec5fd0179)) (q (w 0x181405e472581d2 0x13346878a14817b 0x37644f249058996 0x1d7c3ac865f082a) (w 0x257e25787490eae 0x167c5c886631cc5 0x392331c415095e 0x198a4bfc4e51d0e))) (q (q (w 0x198e2848905143a 0x12bc45181bd12fe 0x132c3318a4f082a 0x2f44af8609143a) (w 0x251a0dec129019e 0x15240d08651152a 0xe4c30683e3061e 0x1d7c3a287590e9e)) (q (w 0x1bdc3a487570ea2 0x27943e646518a22 0x3452331c7d30f96 0x7842f6853d051a) (w 0xbe41b888730206 0x40e2cc859f05f6 0x66c0d9853d1a71 0x1424081831b063a)))))) (q (q (q (q (q (w 0x164c2ff865113fa 0xdc44394103895e 0x40e08185eb0b33 0x1352328c31d1a29) (w 0x69c5d746f78242 0xdc40d985288ea3 0x2f40948103120b 0x29da081c0cf037a)) (q (w 0x1e64396869d02b6 0x198a4afc7910ec6 0x25fe733813509ba 0x21c45fb86f70cc5) (w 0x12bc06b80fd00e2 0x1402b895f12fe 0x287466c8461015e 0x2cc440783bd06e2))) (q (q (w 0x24a44fe84630912 0x40c278818b0a12 0x2f406781bd0bfe 0x1542331c4af0252) (w 0x25fe17d86f7895e 0x25fa283c5070fa5 0x62c33184150b3e 0x198e09480bd09e2)) (q (w 0x9a46a881ab0549 0xdc40d6852692ff 0xc6c18e8d150a7a 0x4a4278818b0cc6) (w 0x62e06781bd017a 0x15c331c22f1c01 0x1d7c3a287590e9e 0x2d424eac7490eae)))) (q (q (q (w 0x2ff435149f586e2 0x1aaa4fcc7330dca 0x283639e86ed17fa 0x27e250ac4dd13f1) (w 0x1da437286a30282 0x257c0748a3113f3 0x2fac0994a3188c6 0x58405782fd1016)) (q (w 0x28c47338135142a 0x12bc50e805712be 0x118c5c383bd0bfe 0x1bec4c943bd8912) (w 0x6b429246fb84d2 0xc741b8819b0a7a 0x27545c389f5077a 0x62c40f84cf06aa))) (q (q (w 0x4a40de85ff0206 0x149a081c0bd019e 0x15841b881b31452 0x1c4a0c5c7bf0f7a) (w 0x17fc3da818b1442 0x1ef43df856107f2 0x40c3c787c50ece 0x2412081c0bd0252)) (q (w 0x1d641c9854909e2 0x62e3a487570ebe 0x3f417d859f19b1 0x8fc66481cf0682) (w 0x6cc48285270a8a 0x3f60c5831906e2 0x1d3c02b80951c29 0x10dc05484968317))))) (q (q (q (q (w 0x1bda0dec9fd08c2 0x3bfc1b881bd082a 0xbec2cf883e877b 0x4a40c58319077a) (w 0xd5477f8371037a 0x3f40de8431099e 0x40c06786071dfe 0x3f61b88129017a)) (q (w 0x152c11f81d51719 0x241469c84f10a8a 0x2546ff418b8366 0x3bfc3da818b0e26) (w 0x1ef43df85610c0e 0x40c05e80fd0f8a 0x62e06b812081fb 0x3f6081860101f9))) (q (q (w 0xce2081c0e90e35 0x173c39341bd81fa 0xef602d8b168673 0xce41de8ef30db1) (w 0x1d24257874513aa 0x17fc300874f0eb2 0x27ec2d043bd8eaa 0x17ec0ed87eb0ac2)) (q (w 0xfe625780bd01fa 0xfe437d80b31215 0x33c05e81bd077a 0xef607e84fd0252) (w 0x1d343dd881d1da5 0x3f607e8129077a 0x1d9c2ff8a210f69 0x18043e285610f1e)))) (q (q (q (w 0x1ef43df80fd0e26 0x2f605e81bd077a 0x385207ecce51cf1 0x33c68780e5163e) (w 0x2f407e81290ea6 0x88c5c640fd8252 0xeec1d788c6837b 0xfe62188a6c877b)) (q (w 0x27ac74d8d0f1c91 0x2f4301886b09f6 0x2c7c07245a1819e 0x168413488e51a1e) (w 0x21aa2d0c0fd019e 0x1bde05e85a119ca 0x125c0d48dd71a29 0x2d14059890b04b6))) (q (q (w 0xfe42678abb075e 0x168437b80bd1dfe 0x16862ff80fd81fa 0x4a419cc3390ea9) (w 0x1bde2d080bd19ca 0x3a417e8109178d 0x75449a81028213 0x3b3402b822f0212)) (q (w 0xcec37641098fd6 0x331219dc7ed0e7a 0x16cc19d822f024e 0x15c41381030426) (w 0x387c58a410383aa 0x42419d821313f2 0x12bc081848912be 0x17f42ad81d500ae))))))) (q (q (q (q (q (q (w 0x3f406786f7077a 0xfe426783af0776 0x18042d080bd19ca 0x2c543ac40cf81fa) (w 0x12bc3a4874f091e 0x168407e85fd0252 0x3544059884c8207 0xebc2ab8103168a)) (q (w 0x3f41fc84cf0776 0x180406780bd0b42 0x202c5ec40bd81fa 0x54433740cf8cee) (w 0x21543cc40fd8d66 0x4260de83348207 0x49e36681550f99 0x4a63e881490de1))) (q (q (w 0x6f639981490dad 0x200207ecec501f9 0x1d02109c5c50b96 0x84c39f83bb8b7e) (w 0x3946878b0a877b 0xa84005822087f3 0x123e0058c5e8543 0x482267c0d70941)) (q (w 0x25c36b45a181b2 0x59435d40979ada 0xe4c25c8a028def 0x1c4e2e8872c8df7) (w 0xf223f6cd5d1729 0xe6444d481f8722 0x21363008212907f 0x2f2a463c00b1751)))) (q (q (q (w 0x2cc4280890b9746 0xdac3f08399073e 0x86e10d8056926b 0x1fec19a8223045e) (w 0xad428085550a6a 0x1ab429485270282 0x2c00887731bf2 0x39b442680af0152)) (q (w 0x36441b58213126a 0x1dca426c28f1ac6 0x217434549358c02 0x363c35683f30ff6) (w 0x11ec2448b310f9e 0x84c3f084630902 0x358c426889b06d6 0x8424afcd91051e))) (q (q (w 0x257c41349d5833a 0x358c6c8884d1296 0xa4c42a484d851e 0x17f43fd495f845e) (w 0x27e62448afe93eb 0xa3c1098d631b22 0x1f3a4fdcd910152 0xd645514a158bfe)) (q (w 0x1f8426283f89453 0x11bc239863c87f3 0x11409f81229463 0x29b606d8ccc94bb) (w 0x20464682710335 0x47c14c81890eb6 0x8d4105821f034e 0x358c3f082230466))))) (q (q (q (q (w 0x272c345895f00ae 0x12c0208093056a 0x18043b9829b110a 0x17fc3e785fd0ff6) (w 0x1e1c4fd86ad0426 0x37e4426879b0fbe 0xa6c15a8335051e 0x17fc3e786010ee6)) (q (w 0x2064fd86ad0426 0x18fc0758b0d06b9 0x12d430e86cf0f82 0x11cc25784bf097a) (w 0x1f7c2708b1508de 0x1ab42e885cf0f0e 0x1e6c1f1808113f6 0x84c50a8803109a))) (q (q (w 0x62625a8c3c8103 0x20449a815b1429 0x27d44fd86ad0426 0xe4c1e440818426) (w 0x88c32580568417 0x1040914213855e 0xcdc10983308467 0x180c3fd42138666)) (q (w 0x94c3b98237046b 0xa662ff80810e7e 0x1c8411ac22f0469 0x1dcc14c868b10ee) (w 0x20439f80b104a6 0x368214cc5ff0e22 0x31e4593435d82de 0x2c46ab8131025a)))) (q (q (q (w 0x20439f85ff0e22 0x5ac41786ac88df 0x200414c846f026a 0x1cfc2ff82530ee6) (w 0x51440942998102 0x1e94462850088df 0xab44b58d17038e 0x2cc239c1b11772)) (q (w 0x1ab4161846f00ae 0x1dcc6ab88010fc2 0x1cfc2ff871104a6 0x11be14c86ef0102) (w 0x1876055848315fd 0x1c446ab80810e7e 0x6c4592463f8bfe 0x1e9440987208f4b))) (q (q (w 0xa6437781451aae 0x94c3b986ad0586 0x390440080810e7e 0x390423780b30bfe) (w 0x20439f85ff0e22 0x17fc3888d570c3a 0x1dca237c0810e7e 0x6c43908253046a)) (q (w 0x17fc040873f1aae 0xa643778141066a 0x1dcc31f86ad0586 0x1cfc2ff880104a6) (w 0x21d43cd42358102 0x22a30ec041009a 0x35c089811711de 0x11e44b380370242)))))) (q (q (q (q (q (w 0x1f840bd83f909de 0x1bbc0a0846f1aae 0x1dcc31f86ad0532 0x20439f871104a6) (w 0x200a1fcc2350bfe 0xa64377814111fa 0x1cfc12987730586 0x1b3c2ff88010102)) (q (w 0xfe631f86ad07f2 0x11e43cd8a1f0245 0xfe41ee8c9507fa 0x11bc3f0804107f3) (w 0x1ab414c86ef0282 0x1c4412987730c7e 0x1e962ff80810e7e 0x50423787e107f1))) (q (q (w 0x18fc35682990dde 0x1cfc38882530ee6 0x1e6a1fcc5ff0102 0x1876026861d06d6) (w 0x140442480b3164d 0x33a410f824719da 0x1e941fc861d00ae 0x355c040873f046a)) (q (w 0xa6437785ff0e22 0x8bc3b9423588de 0x1f3c040873f012a 0x17f43884095846a) (w 0xfe60a381228533 0x10c0dcc1b900ad 0x8d43e7868b07f2 0x1ea4040873f05ae)))) (q (q (q (w 0x1e6c02681b887f3 0x6e63d480810e7e 0x1ea40408c3f0e7d 0x274c65b844b07f2) (w 0xfe63778445046a 0x8d43e781491269 0xfe40dc446f8246 0x111422586ef08de)) (q (w 0x1cfc11a8cb705ae 0x2d9a0dcc9d30102 0x1341e543f98166 0x117414085ba88df) (w 0x94c3b94281854e 0x16ee49a80810e7e 0x1ea230ec8170f81 0x20439f864b0166))) (q (q (w 0x102e1d6840a8c7f 0x20439f863f109d 0x204427873e8c7f 0x1e96040873f015a) (w 0x345c496861d0eb5 0x1d4429481f30a02 0xa94677836f091e 0x1f8405987a90362)) (q (w 0x52431f80810e7e 0x1f3c2dd87a50dde 0x1fea30ec08f046a 0x23742958535087a) (w 0x1cfc05987a90026 0x1f3c31f82230102 0x213c30e879b046a 0x273a21ec0810e7e))))) (q (q (q (q (w 0x27b43ad461d8602 0x16ec11a87cf03c2 0xb541658c15055e 0x20439f82d70d5a) (w 0x34a231fc803087a 0x18fc084475b81da 0xabc16b86ad02b6 0x16ec11a87cf087a)) (q (w 0x48a21ec0810e7e 0x18fe05586ef0536 0x1f3c5dc8d41011e 0x1c442dd8329046a) (w 0x10f46ab88df0082 0x18fa3d2c0810e7e 0x20439f808f0162 0x16ec19482350f9e))) (q (q (w 0x1a2c0ae83348c7f 0x71c13d8c150476 0x1e94157863f055a 0x237c10c80410446) (w 0x1c442dd82350f9e 0x1cfc21e8d570362 0x11cc592463f8102 0xaac19487e105a6)) (q (w 0x1cfc21e8d570362 0x2c92239c5bb0102 0x18fc2398c1503c2 0x6c415582ad04f6) (w 0x20439f843d1aae 0x1cfc21e87110166 0x28c356443d8102 0x1cfc0a4815b0dde)))) (q (q (q (w 0x16ec11a87cf0102 0x1cfc05686ee88e7 0x20c319463f8102 0xd641ec40838852) (w 0x12404184510f36 0x1f7c08f81230082 0x23c5fd87030f0e 0xfac26e843d0e42)) (q (w 0x4740dc84e107d2 0x8d43e784730c7e 0x6e414c87fb10a2 0x11cc11a87cf0f5e) (w 0x1cfc059863f023a 0x22343f740838102 0x26c04887af058a 0x183c309860b0c5e))) (q (q (w 0x1c0c3c387df0fc2 0x37c2162c0830102 0x1c84040873f03e2 0x355a0f8c083087a) (w 0x223414c44298bfa 0x114604187e10852 0x11ce11a84e10f9d 0x17f440086271005)) (q (w 0x1c0c3c387df09ba 0xf8421e87210b76 0x8d43e784730f36 0x1ec01886108c27) (w 0x1345fd8121041e 0x1ee2fe88008063 0x1c0c3ef8a810582 0x19642dd83350666)))))))) (q (q (q (q (q (q (q (w 0x1f3c3c387df1006 0x11cc3cd83e1046a 0x137430982350f9e 0x1f3a160c2350f9e) (w 0x200a309c23509ba 0x20b41cc87c1096a 0xdac161845f0d5a 0x17f438888011136)) (q (w 0x20c11a87cf0fc2 0x184c160847307ba 0x11ce21485bb066a 0x8b422880530d15) (w 0x1c842dd82c108e6 0x20c57f42c1887a 0x6e43d7842908c6 0xb4c57441b98582))) (q (q (w 0x1cfa160c1ab0a72 0x6e421480811652 0x3a40b0812c8853 0x12fc13b807a88a3) (w 0x16ec11a87cf0626 0x1ab4417880080f7 0x1144345822d0e4a 0x10a4401807b0d9e)) (q (w 0x10f439080830372 0x1ee14c85fd0b76 0x14120dcc59509c1 0xabc4c04299837e) (w 0x2154040873f0106 0x1fec21e87210b76 0x118c1fc442980f6 0x10a43d480810e7e)))) (q (q (q (w 0x2041fc873e88a3 0x2e2239c4290f52 0xfac31e8019010a 0x634162861709c2) (w 0x6740f889170c2a 0xabc15d82bf0556 0x1e1c3ef83350666 0x16ec040873f0e06)) (q (w 0x217402483a90106 0x1fec04a84510d5a 0x1f3c21e872100f6 0x1f842398b31046a) (w 0x10a43d480411aae 0x1f041cc8b9e8033 0x1a2c0b086cf096e 0x138426e84d307ba))) (q (q (w 0x1ec3fd82350f9e 0x4c422884290f52 0x20c02080190dde 0x1ea43f084731662) (w 0xaaa00cc4291aae 0x25419a82af13aa 0x1c84041807b0ff6 0x20439f85bb087a)) (q (w 0x20439f8b690032 0x662148d570f52 0xaaa042c2810be5 0x117c0428381148e) (w 0x1fec39085bb0c42 0x1ec21487a91aae 0x20439f843d0106 0x643cd83e31676))))) (q (q (q (q (w 0x8d43e7807b0ff6 0x1ab4601868a8033 0x5240ad815d0dde 0x8d43e785bb0032) (w 0x33440780788033 0x206033811a80f7 0x20e08980c300f1 0x1341e64095806e)) (q (w 0x30e18983368173 0x44e1c2837f1319 0x30120f8c0410799 0x1c7434d423582ca) (w 0xb165bb83da8503 0x281a1c0c3e70795 0x17f43ba43858972 0x1da425c86f68753))) (q (q (w 0x1c8c3b443cd896a 0x10f61f383c88853 0x14a2228c46b15e9 0x180c3b844738362) (w 0x14e61c984a08a0b 0xb8617082db0335 0x19da15ccaa90571 0x11c1e4443d887a)) (q (w 0x1ccc6c486a28b2b 0x2b459245bb8ed2 0x185e11e8c1c8c27 0x1d8a084c1e70211) (w 0x78c62d46279bd2 0x1136226811e8c5f 0x426409810900ad 0x18ce028801b00ed)))) (q (q (q (w 0x225a31fc4cd1b9d 0x2722010c021014e 0x100c03c468b8726 0x16dc1464403806e) (w 0x1eb458a878c8d5b 0x1eac2e8873a8def 0x1c7614a83348e07 0x942390c2930669)) (q (w 0x2e32391c191032a 0x2e5a11cc1e10472 0x211c1eb83d90732 0x1e1e0d98d308e7f) (w 0x1d9a3c6c1eb05f1 0x127e1c8839f093e 0x2eea3cdc95d07ad 0x1d9c25c849f01ae))) (q (q (w 0x1aec3bb879b073e 0x2b456381308973 0x35c24f83d707ba 0x12e43b48d971776) (w 0xf341408768893f 0x1d9409a816502be 0x1d9c0568b470262 0x127c5dd876b01d6)) (q (w 0x119c31e42818eee 0x277c3a143cd88ca 0x127e25b8a0288cf 0x38aa25bc1210dd9) (w 0xa0c10c8c4b03f6 0x18f60a283348973 0x94a3cdc60104a5 0x39ea129c1af1386)))))) (q (q (q (q (q (w 0x237a3d2c1af04b6 0x140474687af97ca 0xb5471581e104b6 0x6bc131884f0f4a) (w 0x1a2475481088f83 0x1e9416b87c1165a 0x94c3b8884f055e 0xb4c7154253835e)) (q (w 0x94c15647a58592 0x1f060568253835e 0x23c3ee82331cb1 0x1aac3e086ed0282) (w 0x94c14f82cd0ee2 0x2442166c7a51c56 0x1eb4376814113c6 0xb1c3b88c4d015a))) (q (q (w 0x1aac129829d059a 0x12e417c42c78f4a 0xa7c14e82c703c2 0x290214eca2f04a6) (w 0x17243d6429f8362 0x1fec12980b3058f 0x122c2774253853a 0xb3601b8b82853b)) (q (w 0x14c1fe8b8307b1 0xfa25cc48b0766 0x1c41b181fd01ca 0xff4029801b07b2) (w 0xff425c84ef075e 0xebc1fe8970875f 0x1dd409d86d0875f 0x1efc07387588973)))) (q (q (q (w 0x1eb670e87688f4b 0x623e0c2431715 0x105425047cf8b8e 0x1f8623484dc8fbf) (w 0xf1a3f7c9370aad 0x8c06843c7875a 0x200625289fc8ff7 0x2122401c01b0199)) (q (w 0x20be0f3821d0382 0x2bd2040c06d0101 0x8bc542484d88c6 0x26743cf485d8446) (w 0x8f40cd48978fa6 0x98c65f8219118b 0x1b940a087ac922f 0x1ac23d6c29b0d46))) (q (q (w 0x24d637987b319aa 0x6249bc22f128d 0x2606015895d8b92 0xfa4c6c0b304d2) (w 0x6143e6403f8766 0x270e65286e4830b 0x1f324e4cddd0f8d 0x102a4e7cbab19f2)) (q (w 0x1f3c3e4440b870e 0x278e1dc83d493a7 0x1db437484f30d09 0x27d61178d1293db) (w 0x1d324fdc1351b8d 0x280e3ac875f1a1a 0x1e8c36289990dc9 0x2ac24ccc74f0d46))))) (q (q (q (q (w 0x34d2226c0db089a 0x113422288a70426 0x11343784a158626 0x1ba250ac5c3142a) (w 0x28562e68a15089a 0x113650a844d0db5 0x28562b085fd0ee1 0x10d421880f70231)) (q (w 0x282e27d8bf31416 0x16a2520c4990841 0x282c2da8a4105e2 0x7dc0fa874501ce) (w 0x28fc0cd8a4183ca 0x234427d81d5147a 0x11142af8a150ede 0x170c3ba849912ba))) (q (q (w 0x1744394844d0d76 0x17343b686db0ed6 0x1b6c0ea8a40942b 0x28f43b584450336) (w 0x170c3ba84fb147e 0x1db424c85d10e52 0x15a520c95d0b9a 0x1d8c1ac8a478172)) (q (w 0x14ec4fb8825111e 0x360c50585b506ae 0x15641d882050406 0x66c71b83911482) (w 0x111427d8a3d147e 0x170c3ba849912ba 0x1b6c3b585d10e52 0x25d2101c5cd0eda)))) (q (q (q (w 0x8166e987690b86 0x66c615831d1a59 0x6c458882d50596 0x322427b49758ed6) (w 0x9a42228d2d03aa 0xb546e14a4192ba 0x1e3418d8c2c9527 0x2a5418e8a40952b)) (q (w 0x1d1413489751526 0x2854101876f040a 0x1aec39486db0eda 0x17344ae85d10eea) (w 0x80e22684990b86 0x26841c883db0f31 0x34b40ea854f1202 0x96c009800b09e2))) (q (q (w 0x9a422284f7036a 0x1fd2102c95d0932 0x28bc157820510aa 0x34b40f080570bfa) (w 0x8164ae831d1b06 0x126410280f314e1 0x257413481950406 0x360c27e84f6840b)) (q (w 0x9a42228d0b063a 0x29c12d497592ba 0x81451781b505ca 0x2574226849912ea) (w 0xca102c18f032a 0x126c24e85610c82 0x119422382790c6e 0x137458a83e907d6))))))) (q (q (q (w 0x1cac2e185c909be 0xce25a85d10e6a 0x170c3a085fd0e7a 0x9e62e882050e66) (w 0x9e214cc3790531 0x174410287410bfe 0xcc39942058b86 0x1d0455e85d1144e)) (q (w 0x1cca019c5d10b86 0x248410f42798bfe 0xde627e81b11622 0xde21f4c26909ed) (w 0x217a1bcc95d1096 0x257422284fb0866 0x6d457b8b108867 0x10cc3c684fd0602))) (q (w 0x2574134804106f2 0x10ce517895c86f3 0x10cc6a881b50fe1 0x25741f485c30b9a) (w 0x433888a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1805979736741134346),(12,1982578),(16,824251651280019604),(20,119309427933321),(21,1753174),(22,9150666051479267631279),(23,1053956124741853350),(24,1012658830855564870146263875615),(25,819723857765785632),(31,111611974221965),(43,1425454),(61,37887480728195765903539943364824760456),(64,66498631664601462463430801),(65,36558171682005433899783182154179158156),(66,616567288136468207895427080342),(74,36558171682014199202284711022618157201),(75,963870386419859479),(92,355825057190502431),(94,1094496220117393614),(97,4612194960922563051549),(103,72542633375163836296192038),(111,15089733922307694649371),(112,14942272563556993196059),(114,1026944424931295389),(126,711654512695713825),(129,72543149586752627638919200),(132,8670811923511693803537),(137,1058466323519627465),(146,12215115830),(147,8855446047466539458593),(148,9150593953745940783137),(155,864778000343957537),(169,864776900026572833),(177,1067478468093370536),(180,136349911670812),(182,120409073909919),(184,1013416029701980302),(188,869295894763380881),(194,8855446079355061403737),(195,264949393987766175309473579026),(196,4612122917624323768337),(197,85214298890254),(198,14905419600110310195234),(207,113811735838895),(208,194621209362531),(219,123709756268701),(220,36574175444396339576037408),(221,1621361843598065703),(222,8264961087019841667105),(228,4868293345967603203088656224075916),(235,1823994135250616330),(237,15436529788),(238,101167352119471),(239,132506654990481),(247,544988886527975456),(248,78620383592518),(252,136353804320784),(257,58034269075629479643578400),(258,475425498750938096445394968608),(261,481935193277063182),(262,37781330205429361757511722),(265,8523219982912391184416),(267,792729753094504593),(269,792727004046802990),(275,127005405601937),(277,914281307998478367),(280,4612194984014454841361),(281,78617229123606),(282,1013412731167154326),(284,106115422871725),(297,1080966727188471920),(300,74962366987671961165291689),(301,1094477526070509718),(302,517946946456313882),(303,11289920813158069854226),(304,292759817121046542),(310,8929070911221921120426),(313,9150620974240502358075),(315,4612231004564197179424),(316,136901412257846),(320,71032029719197724208906304),(328,1080993118353580239),(329,2914842299064660647967),(331,6825858310556631916575),(332,297137347494756763937762803746),(333,864778000075071521),(334,68917073743773313178796185),(335,1040455772629557423),(336,824257149844930711),(340,330794342172799683370721218246018749218966),(344,914292853273387022),(345,74962256293718159898493070),(348,1116998272919207993),(350,122408351372412926619615298),(352,72846303851798961763590289),(354,1053962173465280654),(355,131955757572208),(358,62871706681335235315114126),(359,1008911879848984609),(360,1117010367413059752),(368,1121521663957368985),(372,136354475810912),(373,391232578355881277534075486238),(376,98410250453018),(389,864776898683871263),(390,968375087236645023),(402,106113476124702),(405,66499000234647929617866794),(406,106115422740637),(411,508942496047685664),(412,126456320933946),(413,594280738806936846278479700010),(414,788217356233130129),(421,14794739153262386675778),(430,1013428125940572305),(443,70730683775565250262589585),(444,562081301869912626664841674767),(446,1094495120404390089),(448,508950193299922958),(450,73448811145478948190920730),(453,968376735967207581),(458,136355683876942),(459,12175328519691929477130),(468,132504037032000),(471,68917073685209472639901841),(472,129207784546474),(477,136351656599606),(478,16644980918),(479,16108069005),(483,7564079388915934544008),(486,123314123386405015691821122),(500,8966135553199758074039),(508,118761685901495),(513,72845344589573134576918664),(517,8855486617253091852491),(519,1080987069898670224),(520,1053944579802652841),(523,12470512451469814947858),(529,133055739773139),(532,67706929840000690592940057),(537,8043622689884540821591),(540,133605831155925),(541,69823878775441777262977166),(542,58033752512745622305505294),(545,73752592536779443454320793),(550,58034269075629479643316253),(552,4169401057656271274009),(563,6715051740376267489309),(566,1117015863091470423),(567,360331405596942367),(568,4612194960923368349713),(569,1040455772025577647),(571,2434136767347830231678982132613144),(581,1026944424662892697),(583,100617059385495),(584,123709622239385),(585,1121521666105114777),(591,436899196600541213),(603,8855148785696508166158),(604,9150449837458353037343),(615,85218258731082),(616,123160135155868),(617,508960090112655377),(618,47757882973970827443437598),(625,563016478237302816),(627,8892371077308252373008),(633,292766964282286097),(634,103908211359792),(635,1094498968896454834),(636,12282306713),(638,15705358563),(639,16242229475),(640,16242262243),(641,436892596644823057),(642,123707943944256),(643,1080992568462647392),(649,4612194984015260246045),(662,824246703410585742),(665,13282196222757367775272),(668,481935193411280922),(671,1117024664621465800),(672,1080992019110232232),(673,1117020816129196200),(674,1117024664621220008),(676,563012083009732682),(678,486447588594638895),(680,85218325913682),(690,8855491084563197567006),(691,16644882556),(692,7933045790086737297440),(695,1058458625931321514),(697,8855504637145870639246),(698,131957302050988),(699,131957301805228),(701,4612194960923368480800),(702,37783101309053013278023727),(708,126458871070816),(714,360331405865377809),(715,563016481123041337),(716,127558852731055),(720,265729972281516046),(723,8966135550450710536373),(726,127008761307311),(727,8855495625551522644155),(728,62266395009596707683442736),(729,126457663111246),(732,486447589735653418),(733,67706930267882239759450143),(734,127005875183673),(745,15053083658781287170102),(747,1040455771018895529),(748,122406174417886809864421391),(751,309521583406471128460841713695),(752,544971293066526745),(755,1094503917570736158),(760,131957033476281),(762,1026942225236975816),(765,128658296979562),(773,1751936541212688394),(774,563012083009683516),(775,14315123789751604543522),(776,1842008533760098314),(777,1089973376687325343),(778,15089887040847405711394),(779,132503701938349),(781,1022428724232855659),(782,851233660249505817),(783,14757935753601934344246),(784,833228057832972320),(785,133606032556210),(786,73446855664506345412321311),(787,9150512907648506642489),(788,129206173704365),(789,101167352037529),(791,1058442131310518414),(792,73450656103665879947215002),(793,7674638264415596781713),(794,14905509706191610757174),(796,1085492868750647441),(797,14942313105852063088706),(798,292764765326139409),(799,68009641239055374371422353),(803,680093575471693855),(804,1058466322915647630),(805,1040432681274704047),(806,1040451374918820039),(808,8375673092610127626397),(810,292759816382890001),(811,102266997989527),(812,123315045737123898500644930),(813,94015492808802),(814,100617260548239),(815,481935743771099215),(816,1053945129088696474),(817,37783101309056311812956207),(818,562985691509030944),(819,1117012562409168989),(820,120410483581133),(824,1117024664621359281),(829,105565330923584),(830,945838393240854617),(833,810742502202146832),(837,3948040130970779901969),(842,111611974123661),(854,75264598235408386131116180),(858,508942496047562769),(864,7895909108658951888924),(874,1013423729169260689),(891,72543445311136153897451552),(893,4612167953620597694493),(894,539769061058762446553242501160),(897,128657223237738),(900,127008023134358),(903,614091710584585833374241325254),(904,16644980950),(905,113261912186958),(906,864778000343506977),(907,1058459725644046478),(908,8375664079363223412878),(909,118208171557006),(910,292764215570333719),(911,127008022913113),(912,23878683261842879380979743),(913,1080969475833340078),(914,968376734893449369),(919,15436791990),(927,69823878784447326914224270),(933,9150593984536695742522),(936,1121523314097250473),(941,68916852234211894783967389),(963,127007485976746),(973,1581239),(976,9150593986187239162008),(978,8855419042361449373723),(980,16242229462),(982,1008911880251703329),(983,1040455771018879146),(984,65894058065308205329940511),(992,1085494515534741673),(999,1982567),(1007,116004584243226),(1008,544988887400505376),(1013,131956831862896),(1014,8043618171432110120974),(1015,8670987639217533354032),(1021,7969898764532966408340),(1024,986407080080007323),(1025,7969714099905612644497),(1027,1094495120471548102),(1028,62266542601553249636319264),(1029,1080969473349263407),(1030,508960089509019718),(1031,125359158403281),(1032,127008090284185),(1033,292764765259038737),(1034,9150621011629736509529),(1035,409860003831472150),(1036,614084152805618043778272600086),(1037,9150512881256066572303),(1038,1094492919501873327),(1039,111605799575566),(1040,8264979067335235330075),(1041,136350045986846),(1042,1094503917638443206),(1043,14497276047),(1044,118761685909711),(1045,118211594469529),(1046,1026940026482163865),(1047,1058448728514699406),(1048,436897547735801887),(1049,8855473062466563088465),(1050,8855148803293056737310),(1051,114363102445735),(1052,113813011087511),(1053,133055538471123),(1054,55313890563358362695893018),(1055,8523382168583667310797),(1056,1094495670428688586),(1057,1026940026280878283),(1058,8412692695292820635790),(1059,1026937277300465809),(1060,1058448728514674830),(1062,977343248056573984),(1063,101167352111254),(1064,114905475383328),(1065,114906549256240),(1066,508942495779250208),(1067,8855301932278463569979),(1068,8670739917045080899614),(1069,101167352135703),(1070,747675611052908593),(1071,16644882646),(1072,409860003831472142),(1073,3579078213603831308302),(1074,711654509541597217),(1075,16644489303),(1076,16644751542),(1077,16644882614),(1078,1040440377856114857),(1079,481917598943272974),(1080,1008911880251637793),(1081,127558852591791),(1082,1013423728900579470),(1083,1013406134097330321),(1084,968374535870169230),(1085,1094498968695120022),(1086,562985691509096496),(1087,8265069192108837552161),(1088,508942495175229478),(1089,8634058129426230091926),(1090,247715573772001294),(1091,436879402505281550),(1092,102266998014131),(1093,562985691509096480),(1094,8523422700980246069390),(1095,1044962122311065775),(1096,1026926830329102489),(1097,968380033428299918),(1098,100065222647824),(1099,8265069154722422276110),(1100,1053962166686457949),(1101,1040449725382910154),(1102,1026944424327389391),(1103,98410317701146),(1104,16644751484),(1105,136353267761230),(1106,117660630564928),(1107,117659959279646),(1108,995357646566055968),(1109,14362787964),(1110,1040432131183337622),(1111,9150593984536427307062),(1112,101167352119342),(1113,136354475982944),(1114,8486367051903113371681),(1115,133055269552158),(1116,14315123807345938333762),(1117,98967590600828),(1118,136353804664890),(1119,136353804435486),(1120,136351656951838),(1121,16309330098),(1122,8892357563210970554536),(1123,133055538454671),(1124,136355683762240),(1125,136352328237120),(1126,136354475720800),(1127,133055269830720),(1128,1094504467595583658),(1129,968388282987126926),(1130,1085494517078286505),(1131,14832607381),(1132,16644874454),(1133,1058448728716075162),(1134,1044962120432017583),(1135,1040432130981970062),(1136,85766269542459),(1137,7600923336367873310753),(1138,136355751174322),(1139,116560246309013),(1140,66196252509633430609363084),(1141,16309330130),(1142,810742502202245148),(1143,103916131229862),(1144,8855446076609705607312),(1145,72543814295617704243101838),(1146,124806046253163),(1147,123159933321309),(1148,1080987070167130256),(1149,127007553347726),(1150,562985691307573277),(1151,62265287957251557497094209),(1152,563012083009732650),(1153,716158662750707862),(1154,127008761372847),(1155,1116998273120780461),(1156,7933032294136094572686),(1157,8523413694331284480198),(1158,65289669010057027776749704),(1159,113812742193233),(1160,102816753819802),(1161,132506654728337),(1162,544997684231667760),(1163,596756014607177867081553363110),(1164,1116979576859156510),(1165,114363102060686),(1166,1053944579131490446),(1167,103908211359776),(1169,8043600124601765904416),(1170,9150639005139001606187),(1171,1085492868750647503),(1172,1121529911972421813),(1173,113810192195734),(1174,1058466322848465038),(1175,16644579452),(1176,1040450275608232111),(1177,508966136890007599),(1178,64683361205125271448313888),(1179,4612194984014522097711),(1180,463901001410535438),(1181,103915594293390),(1182,96218677321870),(1183,1080943079768596527),(1184,508950193568473105),(1185,113810661957786),(1186,972895730905194646),(1187,563012083009585200),(1188,3357663238224448061471),(1189,1040449725315760270),(1190,1058469622188712090),(1191,8412728729038447386839),(1192,8966176091094701007063),(1193,7084252354570109820987),(1194,968389380955103382),(1195,14430126247),(1196,8412710711340798935190),(1197,864778549226750016),(1198,1982551),(1199,34155069282441135797829663),(1200,118211594494102),(1201,8855301946026721869968),(1202,1013428127954157718),(1203,1026944424662982860),(1204,118211594543254),(1205,1116998273120706712),(1206,120410617782426),(1207,4612194978517702271008),(1208,13960339658),(1209,1026944424931451080),(1211,124801818386506),(1212,563012083009781840),(1213,8634058125027579388063),(1214,1094477526070542490),(1215,616567590331079147607972741289),(1216,1982678),(1217,1094495120471548054),(1218,1026938926232289433),(1219,355820107844632593),(1220,1094498968963555482),(1221,74957828543627195104747552),(1222,102816619585687),(1223,6715263390866586460175),(1224,391830761847865369),(1225,1094498968359362743),(1226,562985691509047322),(1227,127007620407462),(1228,554661821994100195748840472608),(1229,8634067138824709456076),(1230,508960089509019662),(1231,414381198463688735),(1232,481939042305957930),(1233,8043645160598039691296),(1234,355801964828901393),(1235,265729972281516054),(1236,68916704768358342830153928),(1237,936845490254913676),(1238,1040449725517127830),(1239,563003285842771994),(1240,7969889744139572134036),(1241,9150666051479267909830),(1242,614088988508968559886526275610),(1243,1121529913046393045),(1244,127558852665527),(1245,819708464737247286),(1246,1099011914909311159),(1247,986376289995956366),(1248,53199119357155448965939336),(1249,1008926173902381086),(1250,136353335009462),(1251,927827290380312637),(1252,1031447472856350753),(1253,355801964828868625),(1254,391843406298734618),(1255,1080987069696835665),(1256,1085494518957400233),(1257,133056343834720),(1258,91812442529806),(1259,563003285842886688),(1260,121502545149984),(1261,103916332564659),(1262,563003285842837578),(1263,563003285641101341),(1264,65289927295978364233457804),(1265,7637875395503328444557),(1266,4612194984015730270287),(1267,6789122479188201341073),(1268,74962256302714915336290446),(1269,1892581),(1270,69520318889213394820759599),(1271,127008760971415),(1272,114905475416096),(1273,8855148785700870299673),(1274,4612194984016132710447),(1275,1121523315976560841),(1276,1121523315237920918),(1277,8855162320686860927023),(1278,14497276114),(1279,113810192195737),(1280,436899747295928345),(1281,72543592795042589885022240),(1282,1022385842474016842),(1283,73448811145479500027363354),(1284,136355549855856),(1285,332155970182146158210538687547302078554252),(1286,594266230811630733592560525344),(1287,118211594543306),(1288,127008761307319),(1289,6419876808651683659807),(1291,1013428126947156118),(1292,3948013091778883608607),(1293,824256049930616982),(1294,1094501717473976503),(1295,7969961757748177854478),(1296,4169450602749730758703),(1297,9150566911255912316960),(1298,13356171447),(1300,896275155826376783),(1301,101167352135847),(1302,12349530290),(1303,133603213639863),(1304,123314123386405014953541657),(1305,8855419053355559501905),(1306,103915862737067),(1307,65892065542198983366279192),(1308,247715573772009497),(1309,8265123215509063139360),(1310,1121523315976364201),(1311,1121529913046130869),(1313,8671010157771131052174),(1314,7674566194725924225164),(1315,783669770838392863),(1316,136901480038553),(1317,1121529911972389045),(1318,1058466873409683661),(1319,1117026313418997970),(1320,100616052662417),(1321,118208238706833),(1322,3579060207453001220110),(1323,1117024664621220025),(1324,563003285842821152),(1325,119303521927200),(1326,355801414670401553),(1327,10738720922),(1328,102815075917981),(1329,100616052662414),(1330,113811735707807),(1331,8707921672962785788108),(1332,4612194984015662809105),(1333,5030631860632360854333536393240608),(1334,409857804741091353),(1335,8670983144970466771151),(1337,1040450275608510671),(1338,896278454763905098),(1339,4169256924873861890073),(1340,4612231007314720849945),(1341,102816485294234),(1342,563009333156601885),(1343,127005875388566),(1344,123617277192009961460531234),(1345,4612167953620597465117),(1346,96768164479022),(1347,8375384821547146109007),(1348,391848903789723673),(1349,391843406298734606),(1350,1080993118353596618),(1351,8966198612941531087050),(1352,8855495625552529318092),(1353,9187573050422951600297),(1355,123707272855606),(1356,127007485984943),(1357,101709188038688),(1358,6714907609245273161760),(1362,391830761847857166),(1363,11812593815),(1364,1116992773347090489),(1365,824246153520562329),(1366,29319845736439718850330655),(1367,83015275634714),(1369,544757697290793403921059741836),(1370,118211594076303),(1371,9187573052624927908041),(1372,62266394833956322886991904),(1375,972895731106177177),(1376,7969961796231957798986),(1377,8966140052949014200470),(1378,8929206035155875692742),(1380,126458468417626),(1381,1094504467595583690),(1382,1094503917571096746),(1383,824258249557745814),(1384,127008761372855),(1385,972895730301067417),(1386,74962366992199753001500882),(1387,1044962121573015718),(1388,67706967192906584519057504),(1389,4612122903329330552849),(1390,1085496717980950733),(1391,127008023134361),(1392,127008023134391),(1393,136355683434520),(1394,133605361385687),(1397,8412701700842472407194),(1398,127008761258150),(1399,127008761258167),(1400,74962256293718160435363990),(1401,74962256293718160435363999),(1402,508960090113040416),(1403,101709188136992),(1405,136355885252797),(1406,6420029949731114803232),(1407,127008090284182),(1408,1089973926376063130),(1409,127005942538393),(1410,98416693051451),(1411,73753441105024531137265723),(1415,83015275634702),(1416,1094477526137757862),(1417,563003285104230429),(1418,508960090381475872),(1420,1026942225773822109),(1421,120407261962397),(1422,127008090284191),(1423,118761685852343),(1424,1121523315372507302),(1425,118761685827743),(1426,1089973376687325334),(1428,1089998115900416159),(1429,1044962122311327951),(1430,1058448728514674833),(1431,65289927075298683755561039),(1432,1121521666105204940),(1433,8670987648569557074094),(1434,15101247670),(1435,869290946491195534),(1436,127008090284215),(1437,119303521828896),(1438,14362878134),(1439,1094478076094898330),(1440,70730204169238078947467406),(1441,65288746528717261354746001),(1443,1026938926433222798),(1444,133606435258599),(1445,1058466323519676623),(1446,9150634522432981614804),(1447,1058470170803519662),(1449,8966176092744169758924),(1450,56221765636780341953028118),(1451,1058460275534569670),(1452,8412701696994047139994),(1453,129207314809039),(1454,75264598370534519108722869),(1455,563016481593065532),(1456,118211460325521),(1457,127007553347729),(1458,113810125045910),(1459,118761685901462),(1460,1121514518608273561),(1461,1085463728604979342),(1462,1026942225639629000),(1463,70730683838633239379574991),(1464,12214255646),(1465,62266764043590907841478678),(1466,1013397337870123150),(1467,8634058125027915120782),(1468,436897547668422673),(1469,1094478076094881962),(1470,8670987648019868508330),(1471,8670987648019868377263),(1472,819754099772031030),(1474,7121294492848293650486),(1475,1121529913046163637),(1476,1026938926232314009),(1477,1040428282691272873),(1478,11812593834),(1479,1026938926433222801),(1481,869296444452053046),(1484,9187446931491174793366),(1485,711654512695975969),(1486,486447590205251631),(1487,968388282987135121),(1488,1085481323207401670),(1489,118761685827751),(1490,8265082710607321956496),(1491,864795044317855900),(1494,1094498968359354550),(1496,1094498968963571890),(1497,1094498968963571893),(1498,8966135553749580988598),(1499,4612194960923368357905),(1500,1040432681274695830),(1501,100615985512590),(1504,292766414593564689),(1505,118211795869846),(1506,111607611670570),(1508,1040450824424702118),(1509,1040455773166624934),(1510,126458467917914),(1511,7121285486749087408281),(1512,125908511481958),(1513,8412692696942356586638),(1514,128107534688406),(1515,797205857883873312),(1517,4169256927072885145629),(1518,481918149437308975),(1519,563012083009536042),(1520,8855495625550381531290),(1521,8892389092256384262289),(1522,15503999119),(1523,508942495175229454),(1524,16644882661),(1525,94017841135663),(1526,101167352037535),(1527,98410317701162),(1528,127007553347743),(1529,1099011915513651410),(1530,56524034363536096271450254),(1531,927828394320977935),(1532,508963937799503889),(1533,355810211233259542),(1534,2914833287466285522969),(1535,4169401059855294529565),(1536,62871706577752443885592712),(1537,10671562897),(1539,8855274911783164182555),(1540,1085496717980573866),(1541,119861130215514),(1542,7896071189864206557207),(1543,981886981669904411),(1544,1121530461661241528),(1545,7600923336362504347663),(1547,837768498281513018),(1548,1008889889078911009),(1549,96218006151321),(1550,102816149790893),(1551,56523923687580202316316702),(1552,133055739805907),(1553,810742502202261534),(1554,4612194984014454849553),(1555,4612194984015260254237),(1558,864790096045736000),(1559,100617260753049),(1560,1117026313418776754),(1561,96768768655519),(1562,4612194984015663161404),(1563,1085463729074913439),(1564,118209245339802),(1565,1116998273120755879),(1566,436899746691678225),(1567,1040445325658235025),(1568,127007083249801),(1569,4612167956919938048026),(1570,1094503917571063974),(1571,1094503917638443174),(1572,102816753819818),(1574,118209782366383),(1575,1053944579131490463),(1576,121510666354899),(1577,7969898751338826875028),(1578,837765749569536142),(1579,842269349196808334),(1580,833262149740863630),(1582,7600567523956274872380),(1584,1013397337601654926),(1585,4401815256244570643064535781703824),(1586,127005942538399),(1587,9150566928848098377817),(1588,9150634525731381903510),(1589,833266548525547670),(1590,75264598406562216347639958),(1591,508966138030923808),(1592,4612231004564197171232),(1593,1053962723422486682),(1594,986406528444915871),(1595,563003285641371677),(1597,3800466176182080364561),(1598,8265010643666361106462),(1599,4612194978517701885969),(1600,792729752423358606),(1601,9002956969457071571008),(1605,1008911880251736097),(1606,842269349196734606),(1607,127008761053359),(1608,96768768680081),(1609,56523923687580201645121566),(1610,1026944424327389329),(1611,1117015867252736089),(1612,1085496717980590253),(1613,8892141388778314014750),(1614,914289554805448751),(1615,7600878300365559554063),(1616,990912328639144093),(1617,1117024664621359272),(1618,981871586695684126),(1619,1094503917571219657),(1620,128105386942614),(1621,9150593986731289804832),(1623,132501755133982),(1624,1053910488633172043),(1625,1121524412602171542),(1626,7896134288640320413774),(1628,8929264587446643253417),(1629,74962256293718160435437736),(1630,37783396411922195417620512),(1631,1085468127255675049),(1632,7121294485151041167390),(1633,1058472916629209118),(1634,129204831371294),(1635,129203220455454),(1636,128104850071694),(1637,508966136890007569),(1638,247715023881977881),(1639,8855364996965891448886),(1640,7121262966551994310710),(1641,562982392370028573),(1642,3210089279036695240729),(1644,14430126223),(1645,8265123235304366096417),(1646,1008893188419584033),(1647,1117026313418735794),(1648,1089973376687399062),(1649,127558852329623),(1651,292766414190911514),(1652,824254950418817166),(1653,7084252339176946802713),(1654,9150666051479267508390),(1655,12349530255),(1656,824246703410593945),(1657,8707921672960638042284),(1658,995364245246730300),(1659,101167352111263),(1661,114363102257303),(1662,131956832125040),(1663,1094475876803190950),(1664,127008761258153),(1665,1116991675178483832),(1666,8043428996612623147089),(1667,968375087236792473),(1668,9150679559526753444023),(1671,8412728729038313152669),(1672,1040455772025438313),(1674,124806650757288),(1675,8412557571359201657000),(1676,113811266068646),(1677,129205167063215),(1678,1058452027854938273),(1679,1099011914909573335),(1680,4612194978516896579613),(1681,990912328102273181),(1682,4612194984015327404061),(1683,7896044216647773003834),(1685,1085492866602901649),(1686,1094478076094898346),(1687,8412557571909225906343),(1688,113811198918822),(1689,4612194984014454988817),(1691,127558852731046),(1692,1053969871388991654),(1693,1080993118353236138),(1694,69822218379288215059660832),(1695,1040432681274720431),(1697,9150666051479267893455),(1698,41210976806738123073608851340905463958),(1699,118209849516198),(1700,126454440845342),(1701,126456052301854),(1702,8375664084311025746090),(1703,1040418382992457758),(1704,1121521114201645228),(1705,4464621008333423632416),(1706,810742502202212376),(1707,16644980966),(1708,927840490828922958),(1709,981870484633411611),(1711,8265123242997524987979),(1712,3948017612972643278879),(1714,963853886832238615),(1715,3947959048583220944927),(1716,711654509138894875),(1717,7896044219949998620695),(1719,1008893188151312417),(1720,1008905284121591904),(1721,1035926881885814886),(1722,3947895998188370518033),(1723,9150620988537844391975),(1724,8966144560948835467414),(1725,1094502817254269129),(1726,4612194984015327404091),(1727,292766415130460189),(1728,1094498966815842487),(1729,8966176069101918019757),(1730,16644882625),(1731,8966176086146227331247),(1732,292766964819157017),(1733,355810761995763743),(1734,37222805972214643538891600549358239889),(1735,8892357580805170086086),(1737,8855301948225745174700),(1738,680086977596620831),(1739,864776896872423488),(1740,1099011913835569335),(1741,463918595744325646),(1742,544971292999589936),(1743,72542264296171569928200206),(1744,968374535937319057),(1745,4612231013360290201648),(1747,211686776753045521),(1748,644064778452729887),(1749,126454038732824),(1750,614091710215439258525422248109),(1751,1117026313418793143),(1752,7600923328665922953231),(1753,133605361377423),(1754,981863890114289680),(1756,5829463893706811899934),(1757,7600896270784342130720),(1758,136351656935452),(1759,65893541006984408381775886),(1760,539804123892523433959388209184),(1762,66497856833787026402918545),(1763,8855139752660340957216),(1765,8707655931444491026493),(1766,6863008500583537827867),(1768,55617266144289887205113992),(1769,37782510941182860168790047),(1770,1094477526070509711),(1773,66800826302568819349110920),(1775,128658095661223),(1776,8855364983771751915550),(1777,720663361889706129),(1778,6973711525362110013470),(1779,8855491110951476633678),(1781,65289853400915678606860424),(1782,136354878177310),(1783,4462605538907061055616509398958228),(1786,3948040130970779901981),(1787,1026919682966642856),(1788,133053122068510),(1789,15436529779),(1790,9150639005135377129515),(1791,136354073067610),(1792,4612194984015663063088),(1793,8855491099955487432747),(1794,16644489340),(1795,136354878718048),(1796,7600896314764337471503),(1797,101167351988383),(1798,128658296430698),(1799,136354878128152),(1800,436881601528569878),(1801,129207985717422),(1802,136351925583930),(1803,136353804828750),(1804,981871590654828571),(1805,8855301930079440609313),(1807,711652310518341665),(1808,136355549462640),(1809,126456052252696),(1810,111605732392974),(1811,1013397337870090382),(1812,71032804604059206840533146),(1815,9150566947541339070491),(1816,981883686357368922),(1817,9150422813660022513722),(1818,136349106462736),(1819,1094503917571096749),(1820,1116976278793887833),(1821,1116978477548707933),(1822,127007485730897),(1823,927827291655610446),(1825,73148683042801838890270862),(1826,963853891463290969),(1827,8966158060200966676649),(1829,126458468679770),(1830,15436791932),(1831,8486186877131357364311),(1832,136354073329754),(1833,136353804419100),(1834,1080992567254687822),(1835,1053956124741918895),(1837,136355548889175),(1838,136355549724784),(1839,8855139800492855271457),(1840,136354878570574),(1841,8855491110949261787196),(1842,72544183090835353116205070),(1843,56826155070416369027842188),(1844,4612194984015662800913),(1845,1117026313419038930),(1846,1089990971021189270),(1847,8670987648569691291822),(1849,65289853522512868277403784),(1850,8043649714780571410522),(1851,508966138500620335),(1852,136354878406714),(1854,68917073739273562312286415),(1855,1053944575707963435),(1856,8966158070098450620623),(1857,539796265136745092988350955552),(1858,8523413694331284431046),(1860,136355548913776),(1861,131956831314032),(1863,133056343687246),(1864,68917073739274662092333259),(1865,1040450275608486038),(1866,96218677297201),(1867,133605160050901),(1868,8302012232500166361208),(1870,56221765875503560011464736),(1871,3947959048583220944913),(1872,702645114417717281),(1874,8966171583096624423118),(1875,136355146809450),(1877,9150404799259365212192),(1878,601708682971479263127449272524),(1879,118761685901471),(1882,8634058125027982229646),(1884,65289816399338940839149704),(1885,87971601793177),(1887,594281949061138196001941061658),(1889,126456723087424),(1892,10671570977),(1893,126456722620471),(1894,126456723587136),(1895,64985666478548018056929313),(1898,58034269075611884840026142),(1901,8265069192107898028065),(1903,8634085111984552419361),(1905,8634085138376321482785),(1906,4169446081556575019022),(1909,8486367065100608348193),(1916,3947959051882494025745),(1917,136354878455872),(1918,3357573164031870754841),(1920,74962034432816043828830234)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574519 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x354404781230de1 0x170c2198b1104b6 0x11144ae83e906f2 0x70c488819a86f3) (w 0x8141bc80328867 0x17ca019c2030932 0x146c68a85b716ba 0x338a0d5cd510356)) (q (w 0x33fc0cd82ab0a7a 0x6ae0d58d510ea6 0x8162e882a50e4d 0x15c32581f3091d) (w 0x17cc2958cb313ea 0x13ec3ab85d10e4e 0x25742cd85fd0eb2 0x17343aa85c30eba))) (q (q (w 0x17fc4eb874e86f3 0xde423185c30eba 0x3a5402b4205840a 0xf5a1bcc937128e) (w 0xe441bc83dd0466 0x152c2a4874903aa 0x17f43ac856113ca 0x80c10282d71ad6)) (q (w 0x13ec3ab84f10db2 0x1d542e1875d0356 0xcc2e887270b9a 0x6d4222895d0932) (w 0x17343aa85d10e4e 0x6d429141ab8066 0x17343aa85d10e4e 0x174414f8726840b)))) (q (q (q (w 0x1d6214fc5cd0eaa 0x16d450543799cee 0xe6c0fb81f506ae 0x15843ab8e370ab2) (w 0x15a1ebc7530abe 0x1d641eb8379053e 0x14ec29584450bfa 0x1d54102853d182e)) (q (w 0x170c3ae8a3f0b9a 0x257424c85d10e4e 0x6c45f28c54853f 0x2e41c88e3686f3) (w 0x48c2b0844f0eae 0xde402b8e091cee 0x14f460b829f0e92 0x1d6451f82050a56))) (q (q (w 0x1b643ae81ab0bfa 0xcc39387550d72 0x170c2e6895d0ba2 0x2642019c203089a) (w 0x181c3e441ab81ce 0x205a101c5cd1ba6 0x6ac35382d710b6 0x1734222872f10be)) (q (w 0xc2407382ed04ae 0x1ba42e682030eda 0xcfc10f41ab8b9a 0x392c0d587f28407) (w 0xeb41ec41ab8b9a 0x23c4d3420587b6 0xbb600a8836853f 0x36b21ebc98d0555))))) (q (q (q (q (w 0x34540da86bf063a 0x29c16482ad18ee 0x9a46d784f9145e 0x111e3cf879b0ec6) (w 0x23fa226c5fd1c2d 0x118c3c78447096a 0x544ab8ba3083e 0x17f413480b3055a)) (q (w 0x1e6c3b186030f22 0x1872223c44d0f3e 0x11365178775055e 0x25c41ff81090d19) (w 0x36bc2268d2d0aaa 0x4263ba8a2f055e 0x29c32e8b4710bd 0x239427e81090d5e))) (q (q (w 0x23ea084cdaf04d2 0x96c293800b0b16 0x1a32226c1b506de 0x4d40ae812914a2) (w 0x34b2084c7750212 0x21942aa84f91bca 0xffc52889711c3e 0x21c2227c149026a)) (q (w 0x56c227866b13fe 0x21c2227c13502ba 0x30b2232c13514ca 0x1c5427c82c917c6) (w 0x113c2328a510536 0x96a14dca2f026a 0xf62227c0150026 0x2c64b849b90a2)))) (q (q (q (w 0x146e22780a70166 0xac30ec46909c1 0xbb45a383dd0c6f 0xa6c28d82ad001a) (w 0x13f413488e50212 0x381c2fe8daf089a 0x180c2fe8447089a 0x17b42a241098f36)) (q (w 0xa6e4368527132e 0x111e51784fd1b01 0x3cc18e8d510c11 0x13dc2aa8d2d05fe) (w 0xf6c14d8447125a 0x2cc056800b07b2 0x113c51782690022 0x24ac4fd8280889b))) (q (q (w 0x312468a831d01e6 0xabc2aa8d2d05fe 0x6bc02b81a9145e 0x9a4156800d125a) (w 0xf6c2238d81089e 0x1134156800d036a 0xa062278a2f04d2 0x24ac0d4865101e5)) (q (w 0xcba226c269055a 0x1dc2197c0571016 0x27b41978775122a 0x2b424780571016) (w 0xbfc6248301089a 0x24b427d85551a5a 0x28bc157844f04d2 0x111c0da829a865f)))))) (q (q (q (q (q (w 0x21d41ee84ed065e 0x113c13483d907b6 0x28bc1408d810bfe 0xa6e0068dd48503) (w 0x13f429385ed1c2d 0x215402b432f9b02 0x1b7c0a0832f1092 0x29c05980ad0d3a)) (q (w 0x28bc157844f04b6 0x1e6c3b187990536 0x31240ea8880865f 0x356427a8dac888f) (w 0x1d8c11782af088e 0xc7435f44478f36 0x1e7c65a8c771b06 0xb5c3c88d591746))) (q (q (w 0x111c2ff82cb0bde 0x1d8c3cc8a2f089e 0x6bc02b81a9033a 0xa6c140832f036a) (w 0x3982223c1090f36 0x111c27e85a30bca 0xa6c140832f036a 0x424134879b145e)) (q (w 0xcbe68a86228503 0x9a44be81f50866 0x1b6a219c2830386 0x2cfa223c3310242) (w 0x9a415382ad0866 0x19b42358c768867 0x1a0433b866b0d1e 0xb5c24987fa889b)))) (q (q (q (w 0xbd617a8b8c89db 0x17c1b6839907b5 0xf5e1eb82a489eb 0x146e1ab8b31163d) (w 0x17960d482d507ad 0x32541fe84191335 0x58e28681628c47 0xd02197c32f0335)) (q (w 0x19da320c24d05ba 0x3f435d86db0272 0x4e623c8e9881fb 0x1902328c1e51811) (w 0x93c160464182fa 0x18fe0bd863e8583 0xeba38ac34d1711 0x50444243af82fe))) (q (q (w 0x1fee09a8ece8f1b 0x252150c2f70541 0xaa44d6409582e6 0xd461a887148553) (w 0x13b238ac97f1479 0xdac15444ed814e 0xe261c48d448553 0x2b92425c48315c9)) (q (w 0x3ac481485b8912 0x72c02f89e890cb 0x21b61b788731532 0x1cca046c0f90119) (w 0x19ca07cc73d15ea 0x107c384487596c6 0x2d82472c0af0e13 0x20ac24b48ff908e))))) (q (q (q (q (w 0xdac21d8ba29057 0x1d72481cbcb17ca 0x11c34445a18b42 0x24862958bf8922b) (w 0x24ae37485cd0dc1 0x11724aec6570b49 0x1bc24bac0b10836 0x1b8c37286f314f2)) (q (w 0x24c398497f8d26 0x37bc08a49918d42 0x1a64161875c93cb 0x1e4429c87ca93d3) (w 0x199434749ed8f6a 0x1bca4fac6750cee 0x14e24fdc6d91daa 0x38cc57a453981ce))) (q (q (w 0x1afe58a86be9417 0x286a44ac8950d09 0x2c543b14a158382 0x289e6078a389437) (w 0x1ffc44b8cb10f89 0x25bc56448978f3e 0x29c61178d669483 0x3a9a094c1290ee9)) (q (w 0x2a566ff88a31342 0x135254fc8510781 0x135637286df1386 0x1a6a550c3091b11) (w 0x1aba551c7671dfa 0x19943e94ab18b8a 0x1d3471989d69577 0x8dc3374abd8baa)))) (q (q (q (w 0x27ec563c6db0dda 0x1ca4049869a93f7 0x1e7a573c6db0246 0x29dc34e4ae9896a) (w 0x1343cc4af98e5a 0x2a843b44b098dda 0x2c3623189d69617 0x238435c83130ebd)) (q (w 0x45607b811491c3 0x2312574cae90f1d 0x336410f48c58486 0x99430488c5035e) (w 0x166c30188eb0b4a 0xdc08b459b8f36 0x58452848eb82e6 0x15fc1f18e54962f))) (q (q (w 0x108c2564b1f8b06 0x58c2ae44238956 0x11a41d441638aae 0x50c66a43a989c2) (w 0x2c9e04b8bfa8abb 0x15a442c0411109 0x5443404b45845e 0x5460a986c50ed2)) (q (w 0x54e3b883e30ec5 0x34a5a8c3e30eb1 0x29c16b8023011a 0x273c270402389da) (w 0x13841f08658811b 0xb0c37844ed89ba 0x341c05882c38d26 0x308a32cc2af054e))))))) (q (q (q (q (q (q (w 0x324c5aec23b0482 0x181c63e86409707 0x2e462ff88be9713 0x1eb25cac5ff1bd9) (w 0x89c3748b95064a 0x98c1338df8864b 0x2ea61928b5d172f 0x2eae6fc8c4d116d)) (q (w 0x17fc45f8c4d1181 0xc9412287ad1752 0x2ea65cb82f8864b 0x2ebe42c8d1b16ba) (w 0x2ef61a082d9183d 0x2ef418a83171845 0x1d218bc2451712 0x1b5402c8c8d007e))) (q (q (w 0x188c45b403f87fa 0x325420289731d4a 0x1b8a311c4010dce 0x1bcc1898623184e) (w 0xc5c36d84090dda 0x1bb2204cd1b0dd6 0x102431946238c06 0xc5c645803f0d66)) (q (w 0x2e0a01fc135064a 0x23d417c44098322 0x246437782670b46 0x1bcc2ff85f70b56) (w 0x1bcc18986eb0aca 0x2ea2319c3170db6 0xb9c104863310b2 0x2302319cb5d048e)))) (q (q (q (w 0x1b5610a85ff11de 0x14427e81b30441 0x17dc48c86ef0b46 0xc0436a86f30bfe) (w 0x1bcc2b2828b04fa 0x32a13ec24716ba 0x9f4596801b0022 0x2d7431982890506)) (q (w 0xc5c3598c8b007e 0x2eba01fc135064a 0x1ab213ec2e70412 0x2eac61788c105c2) (w 0x10246f286e7172e 0xc9401f8087032a 0x185c028857285c3 0x308c0f08035040e))) (q (q (w 0x9f409a82e116ba 0xfe01f84091bca 0x144103c01b1381 0x19bc0ec826084fb) (w 0x10402f805300ae 0xb862f38b9484c3 0xa0436d82610db1 0x98637583c30f36)) (q (w 0x230418bc481104d 0x29ca130c2e104c2 0xf641fa880f0bea 0x17fc6f6836b1296) (w 0x2e52130c2610dce 0x130c260847f1d5a 0x1b9c13080bd12e6 0x147415542619722))))) (q (q (q (q (w 0xb8605582d708be 0xa1606982850199 0x1d3406d8d690d71 0x51433940db9ab6) (w 0x373439843258e52 0x21a44e8885e87eb 0x1bb409d86cc8813 0x179e1f38cca8b47)) (q (w 0x34b22fac2d71605 0x20f2100c20103ee 0x5743464617811e 0x58434646338fa2) (w 0x167c5f246ad8da2 0x2fb401482ad002e 0xdc4570841f01ee 0xa659c80b3036a))) (q (q (w 0x22b20ddc5db0375 0x90c1688265015a 0x6c43888c371866 0x217a2edc85f10d2) (w 0x21a236ac86914fe 0xbc436a46ef815a 0x22f406b89250dde 0xbc62ed802b0b86)) (q (w 0x4d40af8e3b1879 0x318409881f91166 0xdbc1728e171806 0x2f94156852904ca) (w 0x102463280ad036a 0x1c4442f82f109f6 0x21a401585c30f36 0xbc642f886915e6)))) (q (q (q (w 0x4c6238ca919d9 0x13ec43481b50a52 0x291a2edc85f0e22 0x66c0b18c990722) (w 0x2b741ab841d0b4e 0x22fc07b85db0812 0x113c1b78e1705e2 0x6d4576852906b2)) (q (w 0x1c4442f886909f6 0x11f422e42f191b2 0x329c74244098836 0x8322d3c4fb06ca) (w 0x55434d45db83b2 0x1b1236ac6910d46 0x44c1ab46ef829a 0x164c46341139696))) (q (q (w 0x22de099849910b3 0x1dd246cc00d10f1 0x246616a88f58b7e 0x291e3ad8c63104d) (w 0x13c13188c71232 0x1dac46c82ad0556 0x10cc3b9812d10f2 0x79452348d98162)) (q (w 0x291e131876b1a2e 0x291c05889190555 0xab42198773025a 0x21e4058804f0556) (w 0x2c42198879118e 0x462463c879001a 0x25ac045851b0992 0x33bc0638c63085e)))))) (q (q (q (q (q (w 0x7dc027882719b2 0x7ac13182f3031e 0x22dc3b38c750cc2 0x4b43b988c711b2) (w 0x1dac05888790866 0xd6c1c0850483ef 0xd6e27d8be484c7 0x1d94282c5cd0ed9)) (q (w 0x31143b6451b8a22 0x1dce006800f0a36 0x19dc1318c7b0ed1 0x22de2fe8efa84c7) (w 0x1da434d815915e9 0x3b0c3ba84810912 0x117c23188b70ee2 0x340078c450016))) (q (q (w 0x22de027867712b6 0x15c45b82630ec9 0x10402d804f12b6 0x340078c450eda) (w 0x117c2408efa84c7 0x3c62287730016 0x167c46d48b7801a 0x35c073874516fe)) (q (w 0x17c33b87630a06 0x1d9c13186db00a2 0x22dc3b4877319b2 0x1db414d867a918f) (w 0x19ee006800f188a 0x37043d684891df5 0x2c22f82630cf6 0x3c62288b70ee6)))) (q (q (q (w 0x19ee4638057001a 0x19ec02988711345 0x117c23188b70ed2 0x3c131800b0ee6) (w 0x98c6d9851a84c7 0x340078c450eda 0xff41fd880a8a37 0x5444df88708cf7)) (q (w 0xc545bd4773826a 0x1a240a286ec862b 0xb5c31548b78ee2 0xc9619286d68c57) (w 0x231e29085eb1365 0x10345d283b5094d 0x47a1bec37d083e 0x1b6c4ab8729181a))) (q (q (w 0x137c6cb80eb1bbe 0x35c3b985210a4e 0x129c25483d1079e 0x2c4a1e7c76907ba) (w 0xf3c58c86bb02a2 0x1ddc3b483dd0ed6 0xe7c56543cf883a 0x17f43018efb079e)) (q (w 0x1dac493858b0b0e 0xf3e3b183f707fe 0x21c41e8c61d0ee9 0x17f4301876907ba) (w 0x1da41ee83a887ef 0x306c34d43a98c06 0x19dc3b4813502b2 0xfde30183f70752))))) (q (q (q (q (w 0x1541d481351901 0x320a02ac3f70b1e 0x30ec143842f0b7e 0x32c00b80cd0336) (w 0x2a9c028827d06e6 0x1dac113801b1922 0x322c3d680890eea 0x17f4222858f026a)) (q (w 0x18e420383ff0c06 0xf4402a876b07ee 0xf7430187690bfa 0x17f42cc8efa80ab) (w 0x15602a87650b16 0x200a13ec47509c1 0xdce044847d0152 0xdcc1d4c5c30ec9))) (q (q (w 0xdce09a8c8b0f5a 0x13c09880af0751 0x180c3b5863906e6 0xdce09a85fd0eea) (w 0x3400785271df5 0x56434d80a10262 0x4d41b9867710e2 0x17f430187690b16)) (q (w 0x232c01488c882b3 0x3a42e187651df6 0x9f434d40298eea 0xf740148a5f02be) (w 0x17f430187750ed2 0x12d432f402982b2 0xdce30e876484fb 0x23241be81890ecd)))) (q (q (q (w 0xf743b1861d0eca 0x17f43ba86030ed2 0xdf633b81590eee 0x4241e78dbf0e89) (w 0x5642fe88cb1192 0x15c021837d0786 0x137a084c67700aa 0x42436d80291b2e)) (q (w 0x564301876907ba 0x232459d89748053 0x4263ba83731196 0x232420d8d950ad1) (w 0x1d8c08486db06e6 0x56401483ff0c72 0x1da43ba805500ae 0xf743b586030bfa))) (q (q (w 0x15614481168053 0x4260da8cb31371 0x23ec10285ff0825 0x14ec1b781090016) (w 0x17343b689b90a6a 0x4263cd85c30eea 0x1d1448e8c9d00ad 0x13c41e1828107b6)) (q (w 0x31143b780530a52 0x4243cd836f036a 0x1d9446785cd0eda 0x29943d641098f36) (w 0x12820acc79b026a 0x32cc52b428981ce 0x24b42c5800b19de 0x6d41b789b9132e)))))))) (q (q (q (q (q (q (q (w 0x17ca1b9c39f12e2 0x6c16b80d10882 0x10bc066437d814e 0xf0c1408980879f) (w 0x101e2f683d687ef 0x1a3a206c79b08c9 0x73c68b442f9026 0x110628582ab055a)) (q (w 0x119635781410de1 0x814423849306f9 0x15021bec05305da 0x5cc473834f0bfa) (w 0x22ea253c0d301a2 0x11ac2fe8a911d06 0x35c46aa8d1506aa 0x247462a802b0336))) (q (q (w 0x56402f81af07ee 0x23dc26e89988a43 0x1a541df85568a83 0x150435a8184877f) (w 0x616015844d11c2 0x399c34a89e30079 0x24b419180f7030a 0x33a467b8a250302)) (q (w 0x1e6c29081c70486 0xfdc48e8c550212 0x56402f81af043e 0x1b40338110807b) (w 0x87c3cd825519f6 0xaac477819100be 0x6bc16582a504fe 0x24b407b8c550bfa)))) (q (q (q (w 0x17c0d7891d144a 0xfdc01e82cb19ee 0x349c4d3869280db 0x15044cc86c108d6) (w 0x33dc0ac802b00da 0x289449682ab011e 0xfdc48e803d0596 0x6bc315805f035e)) (q (w 0x10fc08384d6807b 0x29c24980d101a6 0x35f43ec406d85ae 0x17f42ac87dd0fd2) (w 0x65c286875303d2 0x424257806d0a12 0x34102800707ee 0x1b601e862b002a))) (q (q (w 0x41e01585cd0fad 0xb5c05384a706f9 0x1c00a81a9036a 0x6ac2e687548223) (w 0x2aac608859d0952 0x23e420988e70046 0x28b413f826f0222 0x1b4176802b0bfa)) (q (w 0x124c069813501a2 0x8141fb81b5020e 0x18ac0038015001a 0x1fca011c2d7014e) (w 0x33f42e687550af6 0x15ec3e9406d8056 0x1aaa068c74f0f9a 0x41e37687a51512))))) (q (q (q (q (w 0x23ea088c5351371 0x26e4295858307ba 0xc245ee4181845e 0xbc3ff825700ae) (w 0x1d644dc85ed054a 0xdbc0da8c450fea 0x8bc2c141858222 0x4241ee81850357)) (q (w 0x2c059805711f6 0xa046228cb3005e 0x14ac1b781b50786 0xdcc280402f9372) (w 0x39b20c2ca11005e 0x6d40598aff0552 0x26e429581aa83d3 0x7a401e80570212))) (q (q (w 0x23ea137c111030a 0x9bc1ee862119de 0x56401e80570212 0x4440c281e90046) (w 0x184c0848023020e 0xfdc015802f036a 0x17fc088818503d2 0x41e005891a805f)) (q (w 0xfe401580231c9d 0x13842ff802f08c6 0x44601785fd1066 0x17340158b3b07f1) (w 0xbb45cc41858222 0x2cc1b6818507ba 0x44608885cd0056 0xbc2fe885519f9)))) (q (q (q (w 0x88c6e54185855e 0xfe20f4c3350662 0x2e3a0c2c1850bde 0x289424d426f8166) (w 0x143c28585f308c6 0x616088818500a6 0x1b213fc26f07ed 0x4440c2827f04de)) (q (w 0xf62036c5fd005e 0xdb4479801700d6 0x87c01e83f90166 0x17f42ff805f035e) (w 0x1b43e3826e807b 0x4462ff803d00ae 0xfe41b685fd11e5 0x2e62088c1110bfe))) (q (q (w 0x2cc1b68111001a 0x4442e687a28223 0x15c2ff806d0f92 0x19da017c02f007a) (w 0x2f0c23188ff09a6 0x1dc43b483f90166 0x1e6c017876b0212 0x8a017c5fd0bfe)) (q (w 0x17fc017815916d2 0x211c1e38b9e8047 0x6c029836d130a 0x4d43cd8a511392) (w 0x3742017c0a71786 0x10dc040406d8592 0x1c44238089019a 0x4464e0803503f6)))))) (q (q (q (q (q (w 0x5c04483630929 0x66c0d480211686 0x322c4e4806d0222 0x14c00d802f14ca) (w 0x8c3cd8135081a 0x10d41e74021814e 0x4460598968805f 0x1b1a010c02102b1)) (q (w 0x5663b586e70276 0x10041ab8009005d 0x117407e8a17080a 0x322c24181350156) (w 0xbe3cd8159026e 0x2ac4b98c2108b9 0x120c017815909de 0x1e6c6458135026e))) (q (q (w 0x61441480bc830b 0xbc277815912e6 0x322c09a81370906 0xe0c75c41598f36) (w 0x13bc22e843102b2 0xbc0558a170906 0x1e6c09b8c8b026a 0x15c1118c1c82b3)) (q (w 0xcc46e3833511c2 0x9be0da83d6830b 0x9a413787cf0d91 0xa9a137c3d71456) (w 0x180435d88e1113e 0x9fe06b826f0d72 0x9bc13f80ad01e1 0x56c67886d484ff)))) (q (q (q (w 0x772152c1351916 0xa942bd805717ae 0x1b1413786b904fe 0x1b4c2fe86cd0bfe) (w 0x1b4a0eec6010d76 0x9be30086bb0cca 0x19b411385cf0d91 0x88c117823700ae)) (q (w 0x1adc2fe86cd04de 0x9be30086bb03ba 0x56c0a88c030da9 0x1b14137827f9916) (w 0x9be30086bb0bfe 0x107c40389571641 0x2c844fe42a586e2 0x1982176c37112ae))) (q (q (w 0x231c43988250b3e 0x1afa1b1c5fd0bd6 0x209c5d18c45058a 0x180464580f306c6) (w 0xdc42fe86cd0d8a 0xbb42ff82a511ee 0x2c742a8836286e7 0x23dc176841506e6)) (q (w 0x1b241b882a50d86 0x172c2e7802b0d9e 0xa9635b85ff0ba2 0x7760ee826f0d72) (w 0x1a44476815b0309 0x1b1416b82cb05aa 0x180435d85fd0bfe 0x61615281dd055e))))) (q (q (q (q (w 0x1aec4708af703b9 0x1b1413f81850c02 0x61630086bb0bfe 0x258a0eec5611b45) (w 0x1634291426f8322 0x6cc5f2821f054b 0x6142e186d085db 0xdce73589fc86c7)) (q (w 0x1aec4708daf1b79 0x23dc13b81850c0a 0xd8c0158373083e 0x1b1436986bb04fe) (w 0x61436886030c0a 0xd8e00889ee84ff 0xace5f281b30565 0x2bc20b4c18502d1))) (q (q (w 0x73c6764373836a 0xdcc6de41cf8a46 0x6140b486c906c6 0x7442a2416984fe) (w 0x6d456141d1871a 0x394c36480b315c2 0x5a40c286d10b82 0x12720b4c1851b7a)) (q (w 0x2fd4099427f91ee 0x2b41bec05b035e 0x5a42df86ce8707 0x1bb20b4c1850da2) (w 0x21aa0c2c6f312f2 0xac2e5801911ca 0x2c721c6c28f0ba2 0xd6c00c43cf892e)))) (q (q (q (w 0xd6e147886b0b96 0x169c0b2815f079d 0x2bc098813301ea 0xd6c1c68bad0836) (w 0x172c00c886b09f6 0x57e14785d10056 0xf3e2e880af0055 0x13ac230841504fd)) (q (w 0x35c0748b1d06e2 0x57c1e781310266 0x21ac2e8802b06b6 0x57e147838d1bfe) (w 0xac1b887df08c1 0xe346ff886b0ba2 0xe4c09980d7051e 0x1744015888d0f3a))) (q (q (w 0x57c3fb87e510d6 0xa3c1c68dff0b8a 0x9fe2e8802b015e 0xd6e34683e70415) (w 0x1dd4466815d1445 0x118c34686050c06 0xac13f8b1d009e 0x21ac1c685c50ba2)) (q (w 0x13c13f43cf851e 0x1e741e787fd06b6 0x1fdc13f804100ba 0x1bc41c68dff02be) (w 0x2fca0afc28f0b8a 0x17f41e7427f8bc6 0x205c14a888a86b7 0x37fc3028775071b))))))) (q (q (q (q (q (q (w 0x38141ad85c50de2 0x4a21e7c5fd051e 0x1714200c6030c0a 0xd6c2fe83cf080b) (w 0xa3c43188cc879f 0x10362e287750de2 0x2f2c0068011168d 0x10d610283568827)) (q (w 0x17440158bb5079d 0xb9c2e58019051e 0x3a943018496879f 0x10fe6b7811e886f) (w 0x10dc083860307fe 0x11846bd808f0152 0xdc457289570a4e 0xac20f84a901ae))) (q (q (w 0x13ec2e286f10ba2 0x10fa21bc5cb0032 0xfc41fd83ff105a 0x1f9437885d10056) (w 0x10420643f18b8a 0xfc41ec86050c06 0xf3c21b8dff01ce 0xd6c2e285fd0de2)) (q (w 0xa3c2e8802b06d6 0xac4d68a73011e 0x199c78043f18ba2 0x6427d8603119a) (w 0x10dc6ff80e70b96 0x17f4378828f079e 0x1e74206c35b0b8a 0xfc62fe85c507e2)))) (q (q (q (w 0x10162fe835b0809 0x249c21fcda907b1 0x1014206879d06d6 0x10dc6ff83f10836) (w 0xa3c2e8802b079e 0xd6c37885cb0032 0xf3e2e285fd0fca 0x20a45b78ca716d9)) (q (w 0xf4e05e836b07a6 0xf4c493880f1d01 0x137446643d3817a 0xf3c25784630c06) (w 0x23321f8c28f0bfa 0x2c644b98dbd1c22 0x260c403808f06ca 0xf4c1ad86f107e2))) (q (q (w 0x17142fe87e5079e 0x6414785d10056 0xd6c2fe84010b96 0x122455f435b8b8a) (w 0x4f40a786e91c46 0x21ac2e8802b0b9e 0x17f4435414f851e 0xd6e147835b06cb)) (q (w 0x3a5a1e7c6011dd5 0x12bc26d43f188f6 0x118c598839d1082 0x173c3ca83e30fae) (w 0x2eb427e835b0fd6 0x64173886b083e 0xa3c2e8802b0b96 0x642e8802b15ca))))) (q (q (q (q (w 0x10062e787c90b96 0x2c64364814f13bd 0x2cc41cc87f31082 0x10045728463090a) (w 0xac20f87d710d6 0x172c00c828f0ba2 0x21ac2ff85cf0f92 0x17fc435414f851e)) (q (w 0x1a12202c28f0803 0x22d4775815d1806 0x10143e486010eda 0x2c542e7828f10d6) (w 0x1fcc20287c9096a 0x1e54564835b0fd6 0x1016147814f0b9e 0x173c24083cf0f91))) (q (q (w 0x1744015886b0912 0x189437443cf851e 0x53c56485cb0032 0x1fcc3b68309051e) (w 0x17fc3e48eaf0b9e 0x18042e8802b080a 0x10162e7828f10d6 0x101423183cf09b9)) (q (w 0x21ac2ff87c9096a 0x1fcc147814f1592 0x18040af414f8b9e 0x12042318a3a879f) (w 0x1744015811d02be 0x142402e843a880b 0x10de1ad808c881b 0xdc0278573153d)))) (q (q (q (w 0x118c1ad843702c2 0xe9c05e84050902 0x239427d847b081a 0x4740af85091662) (w 0xac2e58019029e 0x114c46344058ba2 0x584529427f84fe 0x12042318a3b086f)) (q (w 0x1744015811d02be 0x11365e889028877 0xb9c2028bb50875 0x174401585cb0032) (w 0x1014226808d051e 0x118c0a7835b0b9e 0x4740af847b0902 0x1f4a046c5d10056))) (q (q (w 0x15c22687910afa 0xd6c3e6847b0b9e 0x53c5da87b50f96 0x2342e5801905ce) (w 0xac08e815f0902 0x53c482828f0ba2 0x1f32202c5d10056 0x10346af835b140a)) (q (w 0x101447287cb08f6 0x172c00c814f0fa6 0xac08e815f0902 0x9fa046c08d0ba2) (w 0x1744015808d09f6 0x53c1ad85cb0032 0x10d2046c11d02be 0x1d9a13fc36b17a2)))))) (q (q (q (q (q (w 0x25742f9440592de 0x23458e814e886b 0x37da046c5d10056 0x33dc1568a1504f6) (w 0x34ec68d4215842a 0x43406a443b83ce 0x20e0b98082889b 0x12560c5881f0959)) (q (w 0x126e008800b1091 0xa3604382db0519 0x22b216dc2d7054d 0x17ac33844a784f6) (w 0xd861b08ba0895b 0x7060e581c10a4d 0x353226bc3ef16ad 0x3124616452183f6))) (q (q (w 0x245c3e0823d1a7e 0x6c410c879b0ed6 0x34fc29082f88a6b 0x10f2290c1b10432) (w 0x345c314823b0722 0x2124020876b038e 0x6c469887630432 0x1e6c0f385350ee2)) (q (w 0x10f60d8884919de 0x79c21e848f1159 0x313462288ce887b 0x6c43cd88ad0026) (w 0x14d63cd88ce891f 0x37dc61681ff11a1 0x13ec1328c8f0396 0x6c43cd876b188e)))) (q (q (q (w 0x2cc59241ff891e 0x14d40ff843d0362 0x7fe3cd870b03fe 0x24740ff850117c9) (w 0x1e6c38581ff0362 0x11042eb8aa6887b 0x1dac21e81e11a2e 0x7fc280888f0362)) (q (w 0x22b221ec79b0e16 0x1404239843d0026 0x10f63cd870b03fe 0x10f40ff85010f5d) (w 0x1c2a21ec79b0e16 0xea2247c79b00be 0x2314647859f0b36 0x1dac00588ad04f6))) (q (q (w 0x1e6c3ba870b087a 0x192c13288c48a6b 0x17f429a45419a7e 0x10f4385876b0a82) (w 0x24043bb45358f36 0x8640ea8c8f09e2 0x7fc3b7870b0362 0x1dc22a8c79b0ee2)) (q (w 0xe022abc6771242 0x88c2ab88dd06b2 0x1d8c29a87710e16 0x15443cd8677091e) (w 0x289446e43818a6a 0x7cc12a81cb038e 0x6c41c0821f11be 0xea2247c79b0e16))))) (q (q (q (q (w 0x9942fe8775189a 0x7cc2478243185a 0x6c41c088df043e 0xe063cd843d0e16) (w 0x424247c0450ec5 0x247412d80ad0db6 0x10f40ff80410f36 0x1c2c0d883810cee)) (q (w 0xdac24745358f36 0x72c05888dd0db6 0x10410f879b142a 0x994626448f8362) (w 0x7cc29a848f185a 0xe0402088df043e 0x1e6c38581b10cee 0x2cc45641f3887a))) (q (q (w 0x904616843d04ca 0x7cc3cd870b0476 0x34fc16587750752 0x8ec1208c2d04ca) (w 0x7cc21e879b0e16 0x1e6c38581f3044e 0x7ae10481ea83e7 0x1dd42e180b30ec9)) (q (w 0x24043b843818f36 0x7643bb84f10bfa 0x1d1451e84fb0ede 0x1e6c0c783810e2a) (w 0x226c6d5438183e6 0x1abc35289670736 0x383a1cdc69d0902 0x180c6a143a98902)))) (q (q (q (w 0xea424085930a02 0x35d4335443d8d3a 0x2fc447f80570d26 0xa0434d86991cae) (w 0x1a7435486a50f36 0x123c2e28696891f 0x1abc1d4843d0032 0x1a9434e889d0902)) (q (w 0x1a7444e839b08f2 0x2b8a1cdc4790d4a 0x114c56a443d8902 0x1204352843d0e1e) (w 0x180c1d4847908fe 0x114e1f38594887b 0x165c43e82231355 0x1a6418486a90ac2))) (q (q (w 0x1a44699866b006e 0x1584357869914fa 0x287434b447f8d52 0x1abc2df85c50032) (w 0x1204352896708fe 0x1a6c27584e90736 0x1ac430186ab0c0e 0x25dc527439b887a)) (q (w 0x64420841f0722 0x15841cd86a10b7e 0x180c27286b10d56 0x1aa424086af08f2) (w 0xdf21cdc3a9087a 0x2c4597437d8162 0x170459c86a68753 0x17fc35785c50d2e))))))))) (q (q (q (q (q (q (q (q (w 0x10944fe439b8736 0x11fe6268056887b 0x123e0228a1f1395 0x22e2272cc450031) (w 0x1a7a259c4b10966 0x294434b8a530ba2 0x30643518e1f026a 0x131c5988eac8a6b)) (q (w 0x2ec400c45518992 0x15665a98ae48aaf 0x1cb22bec6250031 0x1e722c3c673008a) (w 0x1f422cac68d008a 0x165e378868d028e 0x25c2cdc0930735 0x175e55a81328b3b))) (q (q (w 0x25ca2d4c5a90031 0x35922f1c0bd1af6 0x2d54398459b8b36 0x355c40e885e8c27) (w 0x18f4346462590d6 0x33bc02886f1055e 0x7cc10c822300b6 0x189410488df0362)) (q (w 0x72c65188268c57 0x6cc2cc82210b1a 0x18943158869171a 0x17fc25c41cb83ce) (w 0x1b6c0ac802b0b86 0x17fc46541599916 0xbc277415982b2 0x22fc46082610906)))) (q (q (q (w 0x5a2017c5ff026a 0x322c09b802f0276 0x1a6a017cc8b02b2 0x2fdc1e541598a6a) (w 0x7f40fd8ab284c3 0x19bc0a0866a83fb 0x55c0a286928973 0xc6c68a44b98972)) (q (w 0x189648a87988a6b 0x62315c8d10031 0x99400c441f883e 0x99e133801884cb) (w 0x622dbc5b70031 0x13ec00c45a58b4a 0x14062c9850089f7 0x10922cfc59f0031))) (q (q (w 0x106c00c44258b26 0x107620e80188837 0x62213c593084d 0x16d400c426984d2) (w 0x18f643d80188b6b 0x13fa335c593119d 0x264c00c44ff8b26 0x1a564c480188d23)) (q (w 0x6234fca4f0031 0x292c00c425b84b6 0x1ad656a80188d4f 0x6235fc5931589) (w 0x26dc00c46c1904a 0x1b1655b80188d87 0x62367cacb0031 0x164c59446d5900e))))) (q (q (q (q (w 0x1c5658380188dcf 0x62387c70f0031 0x2ed400c44398872 0x1dae5d980188ecb) (w 0x623b9c5931649 0x2e1c00c47af951e 0x1f3e5a980188f83 0x62401cc6d0031)) (q (w 0x342400c48079862 0x207666f80189027 0x6240fcb490031 0x347c00c482595ca) (w 0x21ee51780189067 0x6243ec9bd0031 0x2c4400c489f9a5a 0x96612c80189173))) (q (q (w 0x62464cd990031 0x361c00c48cf9252 0x23666c1801891a3 0x62473c9830031) (w 0x360400c48ed9af2 0x23e651f801891df 0x6227bc4f70031 0x2b3400c4901940e)) (q (w 0x1c462c98710922b 0x355a3d4c5930f51 0x164c74749198b26 0xe562c983949237) (w 0x39b2490c9510031 0xaa400c49298b26 0xe262c983888553 0x624a8c5931c85)))) (q (q (q (w 0x164c65c495d9b5e 0xef62c983bc92c7 0x6205ec0bd0031 0x3a9400c4971943a) (w 0x2106420801892eb 0x62318c6310031 0x25f400c49779d5a 0x2162c9808492fb)) (q (w 0x62136c59304d9 0x2cfc00c4981988e 0xa0614080189307 0x624c4ca930031) (w 0xcbc00c4385870a 0x10ce2198018865f 0x20ea4c9c5931601 0x164c4e9483b8b26))) (q (q (w 0x216e42d80189333 0x6214dc29b0031 0x113c00c48c39186 0x108e2c98422889f) (w 0x624d3ce470031 0xf4c00c42018402 0x169e2d3801887a7 0x6218ac3150031)) (q (w 0x146c00c47098e12 0x98e13180188a37 0x624dbc59319c1 0x212c00c4435886a) (w 0x102620480189097 0x621f8c3f10031 0xfa400c48e591ca 0x26f66d9801887d3)))))) (q (q (q (q (q (w 0x622a0c5410031 0x164c21e43818702 0x15462a88018887b 0x622acc5590031) (w 0xbc00c45938bc6 0xbe06887688033 0x34607780d713d9 0x13f46fd87c1065d)) (q (w 0x954034801706e2 0x37ec31e835680d3 0x34e41d383510782 0x103c0c1803b0b32) (w 0x64c1208cc91212 0x78417b857500d2 0x4c4110821f1092 0xe2c26885fd015e))) (q (q (w 0x3bc1be805b0bfe 0x13743e440699872 0x118c09281350b9e 0x1a40d980151746) (w 0x3bc1c585ff11ee 0xdf405781311872 0xdb44bd406980b6 0x494034815e865f)) (q (w 0x1814034c37d023a 0x34653580d086fb 0x3bc591883b12ad 0x105406844d1802a) (w 0x2e3417b84d10b52 0x13f41c58893026a 0x4c41be86010366 0x5c461c80ef065e)))) (q (q (q (w 0xcfc02d80af00d2 0x16c057813100d2 0x2bc09880690406 0x4c40348d1d00b6) (w 0x31ca034c05b015e 0x1bec35d40d1883e 0x45a0b8c76f0ec6 0xa642bf420381ee)) (q (w 0x10448742998b02 0xcfe23189d8865f 0x1ca21bec4dd0e65 0xd343d0438b8c0e) (w 0x160608f86d689a3 0x12042f1c5c90055 0x2dc231ec5bf0e82 0x51c5b847a18286))) (q (q (w 0x28409548938e66 0x1ccc09e86d68257 0x242635b8607024a 0x2424394813b16e1) (w 0x113427749098d6e 0x124c434444d8916 0x1cdc06a882d121f 0x6f4394497b826a)) (q (w 0x21c07f8cd10256 0x1dc01b844d12f6 0x242409a873700e2 0x1ca46f181bc8257) (w 0x4d408580ff0682 0x170c3a0497b9212 0x35441684930056 0xee409a873712f6))))) (q (q (q (q (w 0x37ac64a406780ce 0x1cdc1dc80670916 0x37aa033c909026a 0x3342249cc9509d2) (w 0x2840de49bf863e 0x2044df872913a7 0x1cdc06a80cb101e 0x6f206ac909026a)) (q (w 0x21c66887291806 0x19c037849301aa 0x242409a87370256 0x105413e873a80cf) (w 0x2104230870f0e62 0x102c5a683bd0a7e 0x2c0e980d3070e 0x1d0c39b800d001e))) (q (q (w 0x24245c2872d0e66 0x4d40de87290682 0x1ca41a08601021e 0x211c31c804f037a) (w 0x124c03380630112 0x18e39b81351212 0x18c06ac00b0195 0x352031c067026a)) (q (w 0x19a06ac067026a 0x11344bd410f8016 0x4d439b8079006e 0x18e06a80631212) (w 0x334439484910379 0x34c0318909010e 0x19c06a804f021e 0x1ec08d4063826a)))) (q (q (q (w 0xb6416e8cd1170a 0x2fc48481350e6e 0x18e46c94067818a 0x13c03dc06f00e2) (w 0x1ca448381bd067a 0x1224416803700ce 0x4d439b848308fa 0x35603180bf1212)) (q (w 0x46c0e382831701 0x3254266890700f2 0x242409a87370bfe 0x7ec040410f86a6) (w 0x1bc038807b101e 0x43c0de833d009e 0x242409a873706a6 0x1ca403180c5017e))) (q (q (w 0x1ee06a8737121e 0x1cdc03d8037121d 0x19a03dc0d51212 0x242403d8b93006a) (w 0x3fc6f1406780c6 0x19c09a80a1019a 0x3254277407b9212 0x286044810d0103)) (q (w 0x28406680a910d1 0x17fc09a87371212 0x2e4c394807b037a 0x19c0318909006a) (w 0x286005806e80f7 0x46c1418b81038e 0x4d42ff84cb120e 0x1ec19489d31212))))))) (q (q (q (q (q (q (w 0x28205dc0630176 0x28609a82d919a2 0x2c0388c9513a5 0x1cdc05087290176) (w 0x28603d8063026a 0x1c464a81310379 0x334044807b0e6e 0x242403381350142)) (q (w 0xb8c0e380788177 0x13c0de85ff192a 0x18c39b83290176 0x334044828500f6) (w 0x242403381350142 0x2fe41388688177 0x3344037806305be 0x1ec14280bb0e52))) (q (q (w 0x6c03381350142 0x19e14182e280c7 0x39401b80650539 0x181c4494065804e) (w 0xc9203dc0630ce6 0x18e031807b024a 0x49436b81410715 0x1cca03dc0630d2e)) (q (w 0x18c34b807b0f42 0x1ca415c888a80c7 0x106c44e407b80c6 0x2f2050c45b1052) (w 0xeea05dc869077a 0xdc03a40d58bfe 0x19cc111870700b2 0x122c23886650af6)))) (q (q (q (w 0x1b5c031873709d2 0x181c3948743024a 0x2fc03b40ff82ee 0xebc27780e5004e) (w 0x19ca013c17707fa 0x1cdc07f802708e2 0x1cf439381250dae 0x181c39487430c06)) (q (w 0x1c9c303807b0bfe 0x1ea013c5ff0e86 0x430c809f016a 0x202000c72b0dea) (w 0x24434b84910812 0x2ec43488670002 0x161c025808f02f6 0x1cdc24c8861102e))) (q (q (w 0x35409286d700c6 0x9c39685ff0e4e 0x13a416689668003 0x104412817b08c2) (w 0x47c0908673011e 0x107c25480d7134a 0x1b5c03187370056 0x219c06a84c5024a)) (q (w 0x1cb42ff80010e62 0x63a18607004e 0x8dc2ff80631d55 0x180c39e86070e52) (w 0x18c241848e804f 0x1cf41f381250dae 0x17fc43480270c06 0x1ee1ce8d22804f))))) (q (q (q (q (w 0x1cea040c4fb0875 0x2d5c27883910a92 0x13a44b389b31136 0x1ce443489c50142) (w 0x1cdc013872d0b82 0x17fc3a0873d0e86 0xcd2013c0d50c06 0x18c117857f0bba)) (q (w 0x169c1b8870e813f 0x1cf439b85610e76 0x181c04f87288143 0x21a405087410e7a) (w 0x180c2ff87430e72 0x196c110409f81aa 0x28448284f10366 0x1cec2ff874310d2))) (q (q (w 0x35400086030102 0x19cc04f870700a2 0x1d042e08739004e 0xd6c70a40018bfe) (w 0x27e545802a804f 0x1f0a050c6330ee9 0x1e205ac6d101ba 0x2f2206ac24b006a)) (q (w 0x1b9c3e440ff86fe 0x4ae09a8a52821f 0x1da20bbc15b0ddd 0x5de0ac817719d6) (w 0x19ac0fb80ef10b1 0x6f6005800d04b6 0x19842cf8d110b05 0x3c1e180ef18e6)))) (q (q (q (w 0x256c33b83e7001a 0x1ca449c876d0a36 0x15e4027880b0082 0x1d9a0e9c05b0e16) (w 0x1dbc0e981f78416 0x19dc1f380410a36 0x1ca42e5895b009e 0x34ac03941bd837a)) (q (w 0xf8c1f2873d0ce6 0x120434f41d38e6e 0x1ada105c439083e 0x107c0318ca108ce) (w 0x1b54105873308c6 0x82c1be424b8eca 0x12bc031882508c6 0xecc0e984e084fb))) (q (q (w 0x210c1ab872d0e66 0x2423184390416 0x26f4412836706da 0x1dac13e88410496) (w 0x47a0e9c73700c6 0x2cc4435424b81ae 0x11841b884fd073a 0x21040e9841f0e6e)) (q (w 0x2bc2c041d3904a 0x35c03181d3011e 0xdf20e9c41f0952 0x118c0318737129e) (w 0x74e41281d3095e 0x1cf413ec5fd0779 0xef4598802a8507 0x2ae214ec7370b92)))))) (q (q (q (q (q (w 0x275c398829d0cd2 0xa0c27083dd0e86 0x18f4399806308c6 0xa76664819a8507) (w 0x1cb2166c5d10e65 0x1f0a07cc06301f2 0x22bc07c42e38b7e 0xc962fe89ce81f3)) (q (w 0x1f0a19ec6670fa1 0x254c3bb435b8726 0x16fc3f2437d91c2 0x143c43e85ff06ff) (w 0xc243f4438b8a12 0x1f940ee87d88777 0x223c2ff8cf31176 0xeec286850b0a12))) (q (q (w 0x6640c98c2d0ea6 0x180c3ee838b032e 0x17fc5f48cbb168a 0x30b428486030fba) (w 0x7760cb81990326 0x1f921c5c9eb0fad 0x1cdc2ff83bb8b8a 0x39c12e41dd83ba)) (q (w 0x102e2418abe84bb 0xdfa226c4c51941 0x171c6b9437f8bfa 0x14242e58737111e) (w 0x6640cb81930a16 0x1cdc2fe83ba88cf 0x143c284837f10fa 0x17f42e087e486ff)))) (q (q (q (w 0x16fc5f788c28777 0x15c67987d903b2 0xdfc3a983090a1a 0x65c0c988bb185a) (w 0x14242fe87e50332 0x66413588c288e3 0x223c39b85cb04d7 0x14241dd87d708e2)) (q (w 0x26da1bfc37f0a16 0x2cc49443bb8166 0x1e9c4198a6688e3 0x35cc5f485cd007a) (w 0x384c233826b111e 0x143c0c985090332 0x14342858355032e 0x20cc61a87b8807b))) (q (q (w 0x14246b985cd0f4e 0x1f740ee87c70a1e 0x30b445d830906fe 0x1d4c0cb81990326) (w 0xd56233803d0fb2 0x119c1aa888f04d5 0x1a0a135c50b0a12 0x5744e4873714a2)) (q (w 0x8bc2bd85db026a 0xf43ec826b00ae 0x64c61687531176 0x7743e381970332) (w 0x1b1a01ec37f0fba 0x5544e486a50e4a 0x6640c98c2d02b6 0xf40ee87c7032e))))) (q (q (q (q (w 0xb5c244808484d7 0x18842f943558156 0x64c616850b0a1e 0xdfc3ee81970332) (w 0x2cac3c9826b109a 0x171c3f287a70fae 0x142443e85bf0b92 0x7743e3850b0a1e)) (q (w 0x64e1bf87dd007a 0x64c39b85cf0715 0x24143eb419380ae 0x1cdc2e885cf0f4e) (w 0x14240c9846710fa 0x1f9201ec03d0a1e 0x1e6c39b85c50c02 0x17fc161403d807a))) (q (q (w 0x65e22a83f88327 0x6660cb802310bd 0x109c1a984e51d69 0x10741ab41dd8842) (w 0x41c1028501132e 0xf40058529125a 0x66400581dd04d7 0x22f20cbc011032e)) (q (w 0x4c0cb4199936a 0x7761e88768832f 0xdf61be88e10e89 0x4413581970e5d) (w 0xfb4372426b8026 0x1bac33786ed030a 0x44272872e830b 0x2c1ed8353074a)))) (q (q (q (w 0x9ac21384210026 0x20643ba426b832e 0xe2e4f8810686ff 0xf4135841b11fd) (w 0xfe6054826a87a3 0x76c1c5c4b50715 0xf446b785891592 0x9ac22c801109ca)) (q (w 0x1d0a1e8c19707f2 0xe2e1c583f98b96 0xe2c213c5cb0e65 0x119e2e587308717) (w 0xe2e0cb83d10716 0xe2c245c5cb00c5 0x24b21c5c3d1032e 0x9ac22c838b0016))) (q (q (w 0x445e58dfa8717 0xe2c20f8501032e 0x65c6a543d184d6 0x209c4cb827e891f) (w 0x115441485110022 0x124e135848f0836 0x123c24985011215 0xe2c135845908aa)) (q (w 0xd4c1d28838891f 0x9ac22a84590d7e 0xce21d2c3d10716 0x2a46b74455829e) (w 0x48c02082c48927 0xf4422c808f0926 0x23fc135848f0716 0xf413583a50836)))))))) (q (q (q (q (q (q (w 0xb1473e83d88717 0xe2c13584590016 0x37ec20d42c5807a 0xf6c521803d113a) (w 0x19543b843a587b2 0x19ec2c186ed0d12 0x181c1fd83fd07ba 0x15c6fd85270a56)) (q (w 0xf6444e841b074a 0x23c00882c50016 0xe2c1358459032e 0x17440924197807a) (w 0xe2e2e58124858b 0x1aec3b48b130eed 0xf462e8802a874b 0x65e0cb80af04d5))) (q (q (w 0x17ec44a8a6903b5 0x2112135c5890fd6 0xfee01e845708fa 0x184a22bc19708b5) (w 0x2f222cc6d700c6 0xd4c264848f884a 0x133649187328927 0x20b21abc03d06ad)) (q (w 0xf444e44e9807a 0x142e01e89848a13 0x26a2286c03d12cd 0xf4422450f807a) (w 0x15e601e86b48a7f 0x2cc20cdc03d0335 0xf44074581807a 0x17ce01e8b188bbb)))) (q (q (q (w 0x2d1a30cc03d0e1d 0xf44464633807a 0x196e01e8aea8c7b 0x2f4a330c03d0f9d) (w 0xf464a4669807a 0x1a0e01e89268cf7 0x34ba352c03d1a2d 0xf44ac46b5807a)) (q (w 0x1b1e01e88ec8d7f 0x2d62377c03d1241 0xf46c74707807a 0x1c3e01e8e288e17) (w 0x18c239bc03d1d21 0xf46954631807a 0x1e4e01e89768ea7 0x343a3d0c03d12e5))) (q (q (w 0xf407247a7807a 0x18e601e863881cb 0xeba3adc03d0eb5 0xf46fb43af807a) (w 0x1f1e01e88468f73 0x245a3e7c03d171d 0xf448147d7807a 0x1f7601e88908fb3)) (q (w 0x1cfa3f2c03d1189 0xf41e9473f807a 0x104e01e841287a7 0x44a10ac03d0429) (w 0xf42c94113807a 0x156601e85588b27 0x15022a8c03d0aa1 0xf40324541807a))))) (q (q (q (q (w 0x1fa601e894e80cb 0x233201ec03d0539 0xf5a14ec79b0c02 0x1ad60ca82cb0d6a) (w 0xd241a285490f15 0x29cc0cb8e92901f 0x20b62fe87889033 0x160440c48338b8a)) (q (w 0x2a642c788fa9073 0x1043c6458f80be 0x1c2e5a5870a9087 0xa261a383450511) (w 0x156627d8add0ab1 0xe7c40c836b0e15 0x21162e8877a8e17 0x180c3bf89dd0f15))) (q (q (w 0x211e3be8347068a 0x22361a3834513b9 0x1df2448c5cf0f01 0xa2436e48938512) (w 0x22762e087888513 0x1522461c5ff0efd 0x20cc3c28349068a 0x6b427248c58f16)) (q (w 0xec40f2819b06e2 0x1f0436286c306ae 0x17142e887890ef6 0x172c448878309f6) (w 0x15243c141ad918a 0xe7c20f8a0e8a93 0x171430087889123 0xd141a1880c918b)))) (q (q (q (w 0x23b6406877e91c3 0x6b43a385db0f15 0x20cc3c2870d045e 0xd5c0ea83b091ff) (w 0x13ec3c586c3041a 0x8bc47f87830d8a 0x17143c488c50ec2 0x1e1414784550b96)) (q (w 0x6b43a3870d1066 0x120440c41ad908a 0x206421c87d8841b 0xdb429f443989f6) (w 0x17c31946c580be 0x21162ff889c8e1b 0x35c06e8b750d79 0x2236446878a918b))) (q (q (w 0x152427d80810ec9 0xd14446877d0f16 0x20cc3c2828f0692 0x1e042e8877b0b96) (w 0x1e2446181ad0b9e 0x26543c541ad8b8a 0x12a43a3825701ae 0x1e6c3b086910b52)) (q (w 0x20ce0d6872b09f6 0x2bb42278b3306ad 0x1cac27d81b509ca 0x20cc20e888d835a) (w 0x20cc260888c9067 0x20cc40787829067 0x1e0c30187848f07 0xb427d85488f07)))))) (q (q (q (q (q (w 0x180c3c285ff0f16 0x1cac1a483450f06 0x21143c04349835a 0x8c3bc43498692) (w 0x170c3c481ad0e56 0xd2447645498ef6 0x15243c1c343068a 0x23843bf480f8f0a)) (q (w 0x1e0e3c187849067 0x107c3c181110ef1 0x1e0e0d6872b101e 0xe743c085811139) (w 0x21043c18559104a 0x19e43a980728f03 0x140c00483ad0766 0x11843bc83a30ed6))) (q (q (w 0x2b84059811109fa 0x1dfc0d6872b137a 0x21043c186dd0692 0x1e0420f84a901ae) (w 0x1afc26480f080e7 0x255c05986c704b6 0x1cc20f81ad0e56 0x1af463b878a80e7)) (q (w 0x1b1c47380eb08c6 0x1e6c3b080730162 0xd243bf81ad0e56 0xd262e1882c80e7) (w 0x1e0a1d1c0ef0865 0x1ce039877b0692 0x211a121c243043d 0x3534409434980e6)))) (q (q (q (w 0xa042ff88ec8767 0xd243c283450686 0x10ca264c1ad0e56 0x170c3c44679899e) (w 0xd1433c44c98992 0x1df40d6872b068e 0x13243bd80b300e6 0x224a264c1ad0e56)) (q (w 0x19e6264874700e6 0x1de433c805d0db9 0xd1426788788d7b 0x1df40d6872b068e) (w 0xa2435e854900e6 0x13243a380730efa 0xd243c288330513 0x1cc462877c8693))) (q (q (w 0x19e436e84c90e8e 0xd1c1a284a10692 0xa240f880730efa 0xea2039c3450686) (w 0x1e120f8c4e108c6 0xd141a185fd101a 0x1dfc2df87890ef2 0x16fc3c4802300e6)) (q (w 0x6b60d6872b00e6 0xa261ce850f0951 0xdac40c84790a7d 0x17fc2df87888687) (w 0x66a039c1ad00e6 0xd1635a81ad8bca 0x13ec36783b70b5d 0xd3c2108578868f))))) (q (q (q (q (w 0x17fc46386191746 0xd2627284fb0c06 0x15dc0c7801519d9 0x18ac30183a989f6) (w 0x17fc27d83490762 0x17fc3268578876f 0xdbc53344a18692 0xd2427d84a106a6)) (q (w 0xd4c30187ae8693 0x12841db83490aa6 0x90e0d382428693 0x332401e831b0c61) (w 0xede29a8630807b 0xf0c2a381710eed 0x26ac0fd825082e3 0x19c4293886a8943))) (q (q (w 0xc007829b00f2 0x7240768859001a 0x12840c8818f0646 0x5ec24080370412) (w 0x1c8c4d541c98c06 0x5ec30181c91566 0x72601b83530412 0x13ec12d80b310bd)) (q (w 0x6b40cd88130352 0x13cc0fc432390f6 0x1bc4b88381117e 0x73402b84fd04b6) (w 0xecc40981a9038e 0x21ec0d6819b0646 0x41418d831d0536 0x3a444f830101f6)))) (q (q (q (w 0x41611d821681f7 0x1064383839d06ad 0x2ce457081b501fe 0x6b633d84ee8353) (w 0x4d43cd842f0eed 0x85e0a08bfc839b 0x4ca191c0ef0e35 0x181c3bb4381809e)) (q (w 0x128607884aa885f 0x5a264c67d15e9 0x29ec0cd41d183a2 0x133e0f3882f18ae) (w 0x1b6a0b0c1611b41 0x12e434d8677027e 0x12e647b8b14827f 0x50c0a0842f0fa5))) (q (q (w 0x12d4702442f8de6 0x13ce4668dff09ba 0x4d41e3813110e1 0x15ac367860509e6) (w 0x107c2f583490c32 0x139423081b5000e 0x169c23186610d82 0x13ec57f837117ca)) (q (w 0x143e57a88a289e7 0xdc4463859f08c1 0x13ec6ef453595fe 0x151e05383e904b6) (w 0x152603980e1023d 0x2a9cbd515ad 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,123707273224246),(12,864778000343646241),(16,123159195344929),(17,16711803063),(19,1117025211222769719),(20,132505178472512),(21,1753174),(22,9150666051479267631279),(23,72543814183016161840848928),(24,1012658830855564870146263875615),(25,58034269075629479643529248),(30,576936582046189323273158901874),(31,6899870500373311791134),(42,66497598520821549844570252),(43,1425454),(49,12214255649),(50,68007981018575742002372745),(51,9150449855604658192552),(52,118210050777247),(54,55315034689386229911437448),(57,67),(61,8670960626971792859293),(64,8855495628299160641650),(65,4462667441651053929332178511077516),(66,616564265231618840321659682931),(70,87415134281760),(74,4462667441652123926058495919726737),(75,963870386419859479),(79,963800558974787598),(80,9150593972439249518625),(90,9150566931048664883227),(92,355825057190502431),(93,1117014218254172342),(94,995415378846400626),(95,136353938849935),(97,4612194960922563051549),(103,72542633375163836296192038),(104,8634062633025789968498),(106,72845455256526777952116872),(109,8043618172539943247899),(111,15089733922307694649371),(112,14942272563556993196059),(114,123709890822301),(124,74962256262186367517638710),(125,6899906535768206827634),(126,864778000343892001),(127,127008157278374),(129,72543149586752627638919200),(130,788225053955506321),(131,13960339607),(132,117661637206080),(135,67706708911460804438311008),(136,118211594543287),(137,1058466323519627468),(138,544759510679549847462653173908),(146,12215115830),(147,8855446047466539458593),(148,9150593972440189042721),(149,118208171483169),(155,864778000343957537),(156,1013429227600052344),(159,864778000075456545),(167,15435522103),(168,1008911880117420065),(169,8855365002463449587776),(172,1008911879848075288),(175,16643448862),(176,968374535870193809),(177,1058470170803470504),(180,1277980),(182,120409073909919),(184,58034195207588390975832123),(187,1008911880117485601),(188,869295894763380881),(192,69823103859028155311857711),(194,72544183261997434166640670),(195,264949393987766175309473579026),(196,4612122917624323768337),(197,85214298890254),(198,14905419600110310195234),(201,8301746485477669019678),(203,14161666199),(204,614088989542040300900630102042),(205,12081004712),(207,113811735838895),(208,194621209362531),(212,71032915284528046003167386),(213,508963937866752047),(214,8302025743848803926161),(219,123709756268701),(220,36574175444396339576037408),(221,1621353596187115559),(222,7084391984855558004800),(224,127006882013353),(228,2509133319377256148046265112214714566136963119),(229,1117021912754937976),(230,6752233489690861699119),(231,9150666051479267647654),(232,74962256302709965386334350),(233,986406528108871734),(235,1823994135250616330),(237,15436529788),(238,74961665822190993291083808),(239,132506654990481),(244,71333006696401531641987104),(245,128654404575279),(247,544988886527975456),(248,532369531115719110605301997600),(249,127005874454574),(251,65893541200650740385185806),(252,136353804320784),(254,544757696995631995089851752600),(255,1058472918306521134),(256,842273747243212914),(257,544759510679549847462653173900),(258,113813212414094),(259,53199119357155449502834830),(261,8338941751643963318386),(262,1121523315909517519),(265,8523219982912391184416),(266,6752305564330484818070),(267,2914878327861612371993),(269,792727004046802990),(275,127005405601937),(277,914281307998478367),(280,4612194984014454841361),(281,78617229123606),(282,1013412731167154326),(284,106115422871725),(289,1085494515534733454),(293,85214298890262),(297,1080966727188471920),(300,74962034734607802572284018),(301,842273746773524594),(302,4243160997508596293663),(303,11289920813158069854226),(304,62265509529843026824314927),(305,8670951604924969795648),(306,100617462112370),(307,102816485367922),(308,102816619585650),(309,72544183289055318365044784),(310,6936818044912748806259),(311,1080969475833340048),(313,9150620974240502358075),(315,4612231004564197179424),(316,136901412257846),(318,16174727283),(319,69823399137573463825432678),(320,102816619053134),(321,119309226369078),(322,7969808679346279465096),(324,581898317464849825275187888282),(326,75264635128894884081279129),(328,1080993118353580239),(329,2914842299064660647967),(331,6825858310556631916575),(332,2434168959531839468935591106019362),(333,102816619290738),(334,15033966688),(335,680075981473701917),(336,6899906540717217112215),(338,1085494518957351078),(340,4868350298766709493825410859974770),(344,914292853273387022),(345,1117024664487215279),(348,1116998272919207993),(350,122408351372412926619615298),(352,8892371075658583056529),(353,9150296712868308394014),(354,12215115863),(355,131955757572208),(358,123157516910679),(359,1008911879848984609),(360,1117010367413059752),(365,1121496924475826326),(368,75264229494199290384801945),(369,136354072518746),(372,136354475810912),(373,391232578355881277534075486238),(374,132506655146159),(376,136355214180507),(378,851283145722814619),(389,864776898683871263),(390,968375087236645023),(394,869297544567799922),(395,136904298913935),(401,986406528444784782),(402,1121519466343170129),(405,66499000234647929617866794),(406,106115422740637),(407,113812741693455),(411,508942496047685664),(412,126456320933946),(413,594280738806936846278479700010),(414,1117015867520909405),(415,121510598287392),(417,1040455223410811022),(418,136901748514988),(419,72544220187038820416839794),(420,1058472921126355058),(421,14794739153262386675778),(424,14430052505),(426,9187523502030688821363),(427,14228750536),(429,9150566911256583331915),(430,1013428125940572305),(432,1085494517682487497),(433,15503999127),(434,16175120566),(441,9150666051479267631254),(443,70730683775565250262589585),(444,8523413677836462317741),(446,105565599793213),(447,614084153027105094344618287126),(448,87421510402193),(449,102816619552927),(450,53801811172329814988398618),(452,5030631863352923613366808732680307),(453,12215115891),(454,37782289463144991911313439),(458,136353267212366),(459,12175328519691929477130),(461,123709487775768),(465,8080516178031087370354),(466,8265006121917610459168),(468,614090803779540657958492364914),(471,1013423727491358865),(472,129207784546474),(473,614074783593735162487037575282),(475,562081301574764766021884788850),(477,968376186748395635),(478,16644489331),(479,8855495625549374685325),(483,7564079388915934544008),(486,123314123386405015691821122),(487,12952461342),(488,1753143),(489,8892371096552592826482),(491,102816686727334),(500,8338910223695779127410),(504,136903627808882),(506,8043618185727237677083),(507,117661637238967),(508,12214829171),(509,8006855315719552426126),(512,15436882102),(513,72845344589573134576918664),(514,539799890179962280573300899872),(515,1121524412870746278),(516,968391028141899890),(517,1013428127752511641),(518,69823841881953629843873951),(519,1080987069898670224),(520,1053944579802652841),(521,127008761372879),(523,12470512451469814947858),(525,118211795902578),(526,120410819158130),(527,120410953375858),(529,986405979695562867),(530,119860996235379),(531,123157517066336),(532,67706929840000690592940057),(535,86869740363801),(537,842273745968218226),(538,616567892599378012461369319538),(539,118208171581585),(540,1058472920455176306),(541,1080993118353318063),(542,981903480452710515),(543,62871780463769990797197343),(544,8597025012095827361942),(545,73752592536779443454320793),(547,58034268782876258719711246),(550,1013430326775996573),(551,109413957820530),(552,4169401057656271274009),(553,508950193568604177),(554,126456320933943),(555,972895730905170071),(556,8043618185734217187350),(562,9150296712871999447073),(563,119858982183002),(566,1117015863091470423),(567,360331405596942367),(568,981902930159788147),(569,1040455772025577647),(571,2434136767347830231678982132613144),(575,118209782366254),(581,12214755361),(583,8154442783510117376206),(584,123709622239385),(585,8154429270511809306781),(586,66196436616743308373516302),(589,129205167054999),(591,436899196600541213),(592,8117553791813754798236),(595,8523229028602338467990),(598,131957033476273),(601,117269494288334069109948482),(603,8855148785696508166158),(604,67707889381459041935024160),(612,63474140097987828366565408),(614,8265123229802110042144),(615,1058448728514576526),(616,1117015867454496920),(617,508960090112655377),(618,67707889606663765468905502),(619,1058469621383405766),(625,563016478237302816),(626,1058472919313989746),(627,8892371077308252373008),(628,119311441690777),(630,1010196854678518973768973959200),(633,1058472920454709362),(634,986406529787338927),(635,1017933376915914866),(636,12282306713),(637,129208120270962),(638,15705358563),(639,15436898419),(640,15705333875),(641,436892596644823057),(642,126456722808896),(643,1080992568462647392),(644,123709286916303),(645,118211191816345),(646,123709622509772),(647,74961001694382638265729056),(649,4612194984015260246045),(653,1058451475145834560),(656,69823841746828046554751146),(662,824246703410585742),(665,13282196222757367775272),(666,8855477605104021061746),(668,3948013104425213583391),(671,977397681265098894),(672,8892371076209278574706),(673,1117020816129196200),(674,1117024664621220008),(675,69823509827034109080445042),(676,14942272545964672933910),(678,486447588594638895),(680,75264155662188648540119154),(681,1040449724912812182),(683,1017933926738837618),(684,8892389116448727556210),(686,3579060206901097914393),(690,8855491084563197567006),(691,16644882556),(692,7933045790086737297440),(695,1058458625931321514),(697,8855504637145870639246),(698,131957302050988),(701,4612194960923368480800),(702,37783138157505163148353567),(704,136903762043084),(707,7600878292668978028559),(708,126458871070816),(711,132506654990511),(713,8597196169775274377330),(714,9150512881256066441231),(715,9150593953747551846433),(716,127558852731055),(717,1013393482733314071),(718,68008792679818029053501463),(719,124808731189362),(720,74960263545351978336100366),(721,8855148809891133005857),(722,134154512908402),(724,124258908258418),(726,127008761307311),(728,62266395009596707683442736),(729,126457663111246),(730,136905641074802),(731,136905640812658),(732,486447589735653418),(733,67706930267882239759450143),(734,127005875183673),(745,15053083658781287170102),(747,968389379277144214),(748,122406174417886809864421391),(749,37782879758955350617096239),(750,14832836817),(751,309521583406471128460841713695),(752,544971293066526745),(753,1753203),(754,136901748514985),(755,508966136822898705),(760,131957033476281),(761,121510733349021),(762,136904701304985),(765,128658296979562),(773,1751936541212688394),(774,563012083009683516),(775,14315123789751604543522),(776,1842008533760098314),(777,65893320177477531117805590),(778,15089887040847405711394),(779,55310754594347282367463447),(780,74962256311735308865028210),(781,1022428724232855659),(782,544988887064903712),(783,14757935753601934344246),(784,833228057832972320),(785,123705662242846),(786,8855364976076176875535),(787,9150512907648506642489),(788,129206173704365),(791,1058442131310518414),(792,6936818041063652671602),(793,118211392749710),(794,14905509706191610757174),(795,963836847220981792),(796,132505379938449),(797,14942313105852063088706),(798,1040449725315334286),(799,8301958157414907936913),(800,869298093518168209),(803,680093575471693855),(804,1058466322915647630),(805,1040432681274704047),(808,1085496717980688557),(810,292759816382890001),(811,102266997989527),(812,74961333740315296645193758),(813,986403230916870298),(814,100617260548239),(815,481935743771099215),(816,1058472920589369458),(817,37783101309056311812956207),(818,562985691509030944),(819,1117012562409168989),(820,977399330801049742),(821,117660630016064),(829,123709286916241),(833,132505379938511),(837,3948040130970779901969),(840,1017928977057505394),(842,1017933926604423282),(847,1117016966630621298),(850,842273747646120104),(851,1121511768218574962),(854,9150310227519171952656),(858,136901748514997),(864,1058473471284658290),(865,1121520566459342962),(866,977399330868158639),(867,986406526230118514),(874,986407080079966322),(883,1040433780786192499),(887,1058469622188793970),(891,72543445311136153897451552),(893,4612167953620597694493),(894,539769061058762446553242501160),(897,128657223237738),(899,986399382491603098),(900,1040451924875460722),(901,8892389116448727556303),(902,118211392954518),(903,8670956116774760267930),(904,16644751475),(905,113261912186958),(906,73752592550288586625744955),(907,1058459725644046478),(908,8375664079363223412878),(910,292764215570333719),(911,127008022913113),(912,23878683261842879380979743),(913,1080969475833340078),(914,968376734893449369),(919,15436791990),(923,8302021240799134081227),(927,8523382166934332252302),(933,9150593984536695742522),(936,1121523314097250473),(941,8080516178031825715357),(946,8338914727845095194738),(953,837770147146154099),(963,127007485976746),(966,292764214429425678),(969,69823546729544850863652978),(973,1581239),(976,123709890977992),(978,8855419042361449373723),(979,1013431426757615773),(980,15436791923),(982,1008911880251703329),(984,65894058065308205329940511),(988,98967926169768),(992,1121520564580032626),(995,116562259992721),(999,118211392749713),(1003,72844680538322124993282214),(1004,1040455773166665935),(1006,106115288629401),(1007,116004584243226),(1008,544988887400505376),(1010,132503232192687),(1012,1013431426891849943),(1013,131956831862896),(1014,8043618171432110120974),(1015,8670987639217533354032),(1021,7932816109807967150113),(1024,986407080080007323),(1025,75263971167721363864731762),(1027,1117016964818419826),(1028,62266542601553249636319264),(1029,1080969473349263407),(1032,127008090284185),(1033,9150602976892477169778),(1034,9150621011629736509529),(1035,409860003831472150),(1036,127008090284239),(1037,9150512881256066572303),(1038,1117016964482875506),(1039,129208187412594),(1040,8264979067335235330075),(1041,136350045986846),(1042,120411020517490),(1043,14497276047),(1044,118761685909711),(1045,614085967338302354055906263238),(1048,436897547735801887),(1050,8855148803293056737310),(1051,114363102445735),(1052,1121523315238363340),(1053,119861331779699),(1054,55313890563358362695893018),(1055,8523382168583667310797),(1056,990912328974811250),(1057,644050484533125145),(1060,1058448728514674830),(1061,1013430327111262322),(1062,977343248056573984),(1063,101167352111254),(1064,114905475383328),(1065,114906549256240),(1066,508942495779250208),(1067,8855301932278463569979),(1068,119861197004915),(1069,1121516718168154226),(1070,747675611052908593),(1071,16644882646),(1072,409860003831472142),(1073,3579078213603831308302),(1074,986375740105891990),(1075,16644489303),(1076,16644751542),(1077,16644882614),(1078,1117024664487059631),(1079,481917598943272974),(1080,1008911880251637793),(1081,127558852591791),(1082,8523332624587973640208),(1083,1013406134097330321),(1084,968374535870169230),(1085,102816686727282),(1086,1099002566443196530),(1087,8265069192108837552161),(1088,508942495175229478),(1089,8634058129426230091926),(1090,644044985431482393),(1091,436879402505281550),(1092,102266998014131),(1093,562985691509096480),(1095,1044962122311065775),(1096,1058466323385409650),(1098,126456052187152),(1099,72544183262030423676387342),(1100,1053962166686457949),(1101,1040449725382910154),(1103,846779546565165170),(1104,16644751484),(1105,136353267761230),(1106,117660630564928),(1107,117659959279646),(1108,995357646566055968),(1109,14362787964),(1110,1040432131183337622),(1111,9150593984536427307062),(1112,101167352119342),(1113,136354475982944),(1114,8486367051903113371681),(1115,8855301933380123099169),(1116,842274297670320242),(1117,98967590600828),(1118,136353804664890),(1119,136353804435486),(1120,136351656951838),(1124,1098993770350174322),(1125,136352328237120),(1126,136354475720800),(1127,1121511768487010418),(1128,8670956121171934175346),(1129,968388282987126926),(1130,1085494517078286505),(1131,14832607381),(1132,8670816494190054449266),(1133,1058448728716075162),(1134,1044962120432017583),(1135,1040432130981970062),(1137,7600923336367873310753),(1138,1040451924875534450),(1139,986407080079573106),(1140,66196252509633430609363084),(1141,66498484090637877469454481),(1143,1017916332539568242),(1144,8855446076609705607312),(1145,72543814295617704243101838),(1146,136352327688256),(1147,123159933321309),(1148,1121520564311597170),(1149,127007553347726),(1150,562985691307573277),(1152,53801811172330366824841242),(1154,127008761372847),(1158,65289669010057027776749704),(1160,102816753819802),(1161,132506654728337),(1162,1058472919582457970),(1164,16644882547),(1165,126457662562382),(1166,1053944579131490446),(1167,103908211359776),(1170,9150639005139001606187),(1172,981902930159517811),(1173,126458199785502),(1174,1058466322848465038),(1175,16644579452),(1176,1040450275608232111),(1177,508966136890007599),(1178,64683361205125271448313888),(1179,4612194984014522097711),(1181,103915594293390),(1182,96218677321870),(1183,1080943079768596527),(1184,508950193568473105),(1185,113810661957786),(1186,972895730905194646),(1187,563012083009585200),(1188,3357663238224448061471),(1189,1040449725315760270),(1190,1058469622188712090),(1192,71032472508611137922777203),(1194,968389380955103382),(1195,14430126247),(1198,1117016964952678514),(1199,34155069282441135797829663),(1200,118211594494102),(1201,8523413677836462268531),(1202,1013428127954157718),(1204,118211594543254),(1205,1116998273120706712),(1206,120410617782426),(1207,4612194978517702271008),(1208,1040449723973427314),(1210,8634067138824910782578),(1212,563012083009781840),(1214,842273747041992818),(1215,74961665939323621097078814),(1216,1058473471284396146),(1217,846779546565034098),(1219,355820107844632593),(1220,9187518983037898793074),(1221,74957828543627195104747552),(1222,102816619585687),(1223,6715263390866586460175),(1224,8043600154838469697559),(1225,842273197286178931),(1228,126458870521952),(1229,8634067138824709456076),(1230,508960089509019662),(1231,414381198463688735),(1232,481939042305957930),(1233,8043645160598039691296),(1235,8523287577596651708530),(1237,936845490254913676),(1238,1040449725517127830),(1239,563003285842771994),(1240,7969889744139572134036),(1241,9150666051479267909830),(1243,837770147750133875),(1244,127558852665527),(1245,819708464737247286),(1246,120410952818802),(1248,53199119357155448965939336),(1249,1008926173902381086),(1250,136353335009462),(1251,927827290380312637),(1253,355801964828868625),(1254,391843406298734618),(1255,1080987069696835665),(1256,1085494518957400233),(1258,91812442529806),(1259,563003285842886688),(1260,121502545149984),(1261,103916332564659),(1263,563003285641101341),(1264,65289927295978364233457804),(1266,544751652587908354480348020884),(1267,6789122479188201341073),(1268,9150422813657874776121),(1273,8855148785700870299673),(1274,7084387473003217420304),(1275,1121523315976560841),(1276,1121523315237920918),(1277,72542633564358456723636254),(1278,14497276114),(1279,113810192195737),(1280,436899747295928345),(1281,72543592795042589885022240),(1284,136355549855856),(1285,614074480144479855103802032160),(1286,594266230811630733592560525344),(1288,127008761307319),(1289,6419876808651683659807),(1290,100617193595030),(1291,1013428126947156118),(1292,3948013091778883608607),(1293,62266763768837797346541600),(1296,4169450602749730758703),(1299,65893319916269302486130713),(1300,896275155826376783),(1304,123314123386405014953541657),(1305,8855419053355559501905),(1306,103915862737067),(1307,65892065542198983366279192),(1308,247715573772009497),(1310,1121523315976364201),(1312,569518311243621778656233906208),(1314,7674566194725924225164),(1316,136901480038553),(1318,1058466873409683661),(1320,100616052662417),(1321,118208238706833),(1322,3579060207453001220110),(1324,563003285842821152),(1325,119303521927200),(1326,355801414670401553),(1328,102815075917981),(1329,100616052662414),(1332,4612194984015662809105),(1334,409857804741091353),(1335,8670983144970466771151),(1336,34156102363165156679475231),(1338,896278454763905098),(1339,4169256924873861890073),(1340,4612231007314720849945),(1341,102816485294234),(1344,123617277192009961460531234),(1345,4612167953620597465117),(1346,96768164479022),(1347,8375384821547146109007),(1349,391843406298734606),(1350,1080993118353596618),(1354,74962034874231485580984362),(1355,123707272855606),(1357,101709188038688),(1358,6714907609245273161760),(1360,4611978784842451247129),(1361,539799891175865763279543730207),(1362,391830761847857166),(1363,11812593815),(1364,1116992773347090489),(1365,824246153520562329),(1366,29319845736439718850330655),(1367,83015275634714),(1368,136349642842136),(1370,118211594076303),(1373,8264573726324194410528),(1374,539798077787411095000730517536),(1376,7969961796231957798986),(1379,8855301933380122583070),(1380,126458468417626),(1383,824258249557745814),(1384,127008761372855),(1385,972895730301067417),(1388,67706967192906584519057504),(1389,4612122903329330552849),(1390,1085496717980950733),(1391,127008023134361),(1392,127008023134391),(1395,58035154667997338966163470),(1396,981897974974750798),(1399,127008761258167),(1402,508960090113040416),(1403,101709188136992),(1404,510086307918688286936800813088),(1405,136355885252797),(1406,6420029949731114803232),(1407,127008090284182),(1410,98416693051451),(1412,8855364983772758269967),(1413,554655170651310261786093281305),(1414,977349845126438944),(1415,83015275634702),(1418,508960090381475872),(1419,100615985537169),(1421,120407261962397),(1423,72544183180907899177934896),(1425,118761685827743),(1427,529893348768790941153716600863),(1431,65289927075298683755561039),(1434,15101247670),(1435,869290946491195534),(1436,127008090284215),(1437,119303521828896),(1438,14362878134),(1440,70730204169238078947467406),(1447,1058470170803519662),(1448,8855274878243026100282),(1453,129207314809039),(1455,563016481593065532),(1456,118211460325521),(1457,127007553347729),(1458,113810125045910),(1459,118761685901462),(1461,1085463728604979342),(1464,12214255646),(1465,62266764043590907841478678),(1467,8634058125027915120782),(1468,436897547668422673),(1470,8670987648019868508330),(1471,8670987648019868377263),(1477,1040428282691272873),(1478,11812593834),(1484,9187446931491174793366),(1485,711654512695975969),(1486,486447590205251631),(1489,118761685827751),(1491,864795044317855900),(1499,4612194960923368357905),(1500,1040432681274695830),(1501,100615985512590),(1504,292766414593564689),(1506,111607611670570),(1510,126458467917914),(1511,7121285486749087408281),(1517,4169256927072885145629),(1519,563012083009536042),(1520,8855495625550381531290),(1522,15503999119),(1523,508942495175229454),(1525,94017841135663),(1528,127007553347743),(1533,355810211233259542),(1534,2914833287466285522969),(1535,4169401059855294529565),(1536,62871706577752443885592712),(1537,10671562897),(1539,8855274911783164182555),(1540,1085496717980573866),(1541,119861130215514),(1543,981886981669904411),(1545,7600923336362504347663),(1547,837768498281513018),(1549,96218006151321),(1553,810742502202261534),(1554,4612194984014454849553),(1559,100617260753049),(1562,4612194984015663161404),(1564,118209245339802),(1567,1040445325658235025),(1568,127007083249801),(1569,4612167956919938048026),(1572,102816753819818),(1574,118209782366383),(1575,1053944579131490463),(1576,121510666354899),(1577,7969898751338826875028),(1578,837765749569536142),(1579,842269349196808334),(1580,833262149740863630),(1582,7600567523956274872380),(1584,1013397337601654926),(1587,9150566928848098377817),(1588,9150634525731381903510),(1589,833266548525547670),(1591,508966138030923808),(1592,4612231004564197171232),(1595,563003285641371677),(1599,4612194978517701885969),(1605,1008911880251736097),(1606,842269349196734606),(1608,96768768680081),(1611,1117015867252736089),(1613,8892141388778314014750),(1615,7600878300365559554063),(1616,990912328639144093),(1617,1117024664621359272),(1618,981871586695684126),(1621,9150593986731289804832),(1623,132501755133982),(1625,1121524412602171542),(1629,74962256293718160435437736),(1630,37783396411922195417620512),(1631,1085468127255675049),(1632,7121294485151041167390),(1633,1058472916629209118),(1634,129204831371294),(1635,129203220455454),(1636,128104850071694),(1638,247715023881977881),(1639,8855364996965891448886),(1641,562982392370028573),(1642,3210089279036695240729),(1644,14430126223),(1645,8265123235304366096417),(1646,1008893188419584033),(1651,292766414190911514),(1652,824254950418817166),(1654,9150666051479267508390),(1655,12349530255),(1657,8707921672960638042284),(1658,995364245246730300),(1659,101167352111263),(1662,131956832125040),(1664,127008761258153),(1665,1116991675178483832),(1666,8043428996612623147089),(1667,968375087236792473),(1674,124806650757288),(1676,113811266068646),(1680,4612194978516896579613),(1681,990912328102273181),(1682,4612194984015327404061),(1688,113811198918822),(1691,127558852731046),(1694,69822218379288215059660832),(1695,1040432681274720431),(1697,9150666051479267893455),(1699,118209849516198),(1700,126454440845342),(1701,126456052301854),(1702,8375664084311025746090),(1703,1040418382992457758),(1705,4464621008333423632416),(1712,3948017612972643278879),(1720,1008905284121591904),(1723,9150620988537844391975),(1727,292766415130460189),(1730,16644882625),(1732,292766964819157017),(1733,355810761995763743),(1734,37222805972214643538891600549358239889),(1737,8855301948225745174700),(1738,680086977596620831),(1739,864776896872423488),(1741,463918595744325646),(1742,544971292999589936),(1743,72542264296171569928200206),(1747,211686776753045521),(1748,644064778452729887),(1752,7600923328665922953231),(1754,981863890114289680),(1756,5829463893706811899934),(1757,7600896270784342130720),(1758,136351656935452),(1762,66497856833787026402918545),(1763,8855139752660340957216),(1768,55617266144289887205113992),(1769,37782510941182860168790047),(1773,66800826302568819349110920),(1775,128658095661223),(1776,8855364983771751915550),(1779,8855491110951476633678),(1782,136354878177310),(1786,3948040130970779901981),(1789,15436529779),(1790,9150639005135377129515),(1791,136354073067610),(1792,4612194984015663063088),(1793,8855491099955487432747),(1794,16644489340),(1795,136354878718048),(1796,7600896314764337471503),(1797,101167351988383),(1798,128658296430698),(1802,136351925583930),(1803,136353804828750),(1804,981871590654828571),(1805,8855301930079440609313),(1808,136355549462640),(1809,126456052252696),(1810,111605732392974),(1811,1013397337870090382),(1815,9150566947541339070491),(1816,981883686357368922),(1818,136349106462736),(1820,1116976278793887833),(1821,1116978477548707933),(1822,127007485730897),(1823,927827291655610446),(1826,963853891463290969),(1829,126458468679770),(1830,15436791932),(1832,136354073329754),(1833,136353804419100),(1835,1053956124741918895),(1837,136355548889175),(1838,136355549724784),(1839,8855139800492855271457),(1840,136354878570574),(1841,8855491110949261787196),(1842,72544183090835353116205070),(1844,4612194984015662800913),(1847,8670987648569691291822),(1849,65289853522512868277403784),(1850,8043649714780571410522),(1852,136354878406714),(1855,1053944575707963435),(1860,136355548913776),(1861,131956831314032),(1870,56221765875503560011464736),(1871,3947959048583220944913),(1872,702645114417717281),(1875,136355146809450),(1884,65289816399338940839149704),(1885,87971601793177),(1887,594281949061138196001941061658),(1892,10671570977),(1893,126456722620471),(1894,126456723587136),(1901,8265069192107898028065),(1903,8634085111984552419361),(1905,8634085138376321482785),(1906,4169446081556575019022),(1916,3947959051882494025745),(1917,136354878455872),(1918,3357573164031870754841)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574519 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13cc008837109c9 0x15de5bb894a8ad7 0x15e63e686070ee1 0x2c2450688870282) (w 0x1e6437686ab0e7a 0x35c0a0811e8b4f 0x323459b803d0ee2 0x1b3429385a700ae)) (q (w 0xdc452e8a6d0d12 0x1bb435589710e7a 0x2bc00885770f32 0x1efc047800b0152) (w 0x27ca01ec56b06e2 0x386c72f86ab065a 0x12d471084dd0912 0x1204710432d88c6))) (q (q (w 0xcb43ff45a78f9a 0x2bfc4b885a70f7e 0x4f42bc403d807a 0xcb636686ed0b46) (w 0xcb40a184c50f99 0x2c2454545798dda 0x2c246cf45a38dda 0x12de60384b68b4f)) (q (w 0x1d22d7c48308b9 0xff41d7807700ca 0x1d6550875880cb 0x374a1d7c5d10e79) (w 0x1cc0c3462b8292 0x75e03981d6830f 0xd2a308c0730c21 0x1cc31d434b80e6)))) (q (q (q (w 0x182e039860a8c77 0x37a070c07301c1 0x1cc15e40df80e6 0x176603985d8857b) (w 0xc2326c0731461 0x1cc23b403180e6 0xf3603983cc88ef 0x12ca276c07309d9)) (q (w 0x275c3ff407380e6 0x19c65fd80568967 0x376a07dc0fb12f9 0x5f41e38841076a) (w 0x13a43e685030d12 0x1e6441289bd1096 0x107c230800912d2 0x5f466686aa82fb))) (q (q (w 0xcb4557879b0e7a 0x47406b86cd01e6 0xcb601e87ea82fb 0x5f407686798f36) (w 0x1bb4077832c82fb 0x13720bec79b02fa 0x1fa435587cd0af2 0x118c05480af095e)) (q (w 0x107c41286c70952 0x12a20bec17d0cf2 0x2094231841f13b2 0x31dc3ff45798292) (w 0x1dc42bc80ed0d9a 0x209423187cd02fa 0x15e419186ec8af3 0x1fa44124323937a))))) (q (q (q (q (w 0x92c20f83230952 0x1b340be87710276 0x23c20f8323089a 0x4ec05786ec8277) (w 0xdc437784fc8277 0x4ec47384610416 0x282209dc41f0646 0x82e240813b007a)) (q (w 0x4ec01e844f0fd5 0x82e105803d88be 0x386c0a487250dd9 0x49e3e68771024e) (w 0x1efc01e84630965 0x82c09387cd0276 0x1b1402b403d82fa 0x4ee09d832c8417))) (q (q (w 0x48a191c3c30502 0x1aac3768b090282 0x94c05580b100ae 0xf404783230276) (w 0xa201ec17d0ee2 0xa3c22a40298c0a 0x36e08e80da8277 0x3142013c28f004d)) (q (w 0x4742ce417d891e 0x7f60ca81fc8647 0x15a196c1b50ee5 0x180c438444d866e) (w 0x1a046d386e488ab 0x1cf474e8728891f 0x37ec3b2872e8967 0x167657a87fe8af3)))) (q (q (q (w 0x1fca33cc41f0951 0x6c1e3467d8b8e 0x17cc34788410d7b 0x120c3e98cdd028e) (w 0x26f4473896109d2 0x1ac43798135083e 0x1f746e846bf885e 0x1bc12682491176)) (q (w 0x1a3c3bb801b006e 0x1f4c66e81470292 0x1a3a0a3c6f3026a 0x1ddc27781450cf6) (w 0x27f41b6860702fa 0xd5c0a38483142e 0x1024379813506a2 0x51e35f842f0d62))) (q (q (w 0x1f4c0a4892f0eed 0x51c41384830912 0x51e379842f0d62 0x51407281ad0d1d) (w 0x120c30387770616 0x1bcc09a842f0d62 0x201235fc353069a 0x18040a386c58b7e)) (q (w 0x1afc3e981490eee 0xd9c1ab41478de6 0x117c35fc9b10112 0x51c274813519ba) (w 0x1afc50b46cf8c0e 0x1ddc18581490fa6 0x13a437981350d9e 0x51e0a3842f0d62)))))) (q (q (q (q (q (w 0x313c35886f3144e 0x381457f81b30912 0x2b82185c74303b6 0x209a217c4fd0b3e) (w 0x1704402891d0bde 0x10bc15589050fe6 0xc2a2f7cc4d035e 0x76c1b88461083e)) (q (w 0x4448e430b8bde 0x66a008c30b0016 0xaac00782d518aa 0x6bc4028b9904ca) (w 0x76c2e080b3189a 0x46008856b0fe6 0x160c108c5150421 0x1456026818a8617))) (q (q (w 0x10cc05980a71269 0x1d7c140811d0a2a 0x3b44b885468a2b 0x7940fa84fd1306) (w 0xb24169881d1176 0x1ac407d887b05ae 0x9a408e81410032 0x15a2a3c79b0eee)) (q (w 0x31240f385ef8a2a 0x247c46c46bf8ebe 0x1ddc35f88bb0d9f 0x96c0e182af0f36) (w 0x73409846bf8ebe 0xabc3cd896b1806 0x96c0d780570536 0x1ac471c8a00839b)))) (q (q (q (w 0x23dc0e688bb0592 0x1afc37983a301d2 0x96c0e1879b0eee 0x73626c875f0866) (w 0x204c27e89711141 0x10422344d98ebe 0xecc18080d71276 0x15c0f382f911b6)) (q (w 0x9a43cd811d0a2a 0xece26c82af0ebe 0x180c02b88550ffd 0x96c0e687d3035e) (w 0x13641d986f3015a 0xabc3cd87770ebe 0xece0268056839b 0x111e3cd86cf0eed))) (q (q (w 0xbe226cc2e70bdd 0xb5445d81e1123e 0x21ec15781cd0596 0x1e6c3bb826905ce) (w 0x17a422f44d989b2 0x377c227887d07d2 0xb2c45d844704b6 0xabc17381cd05aa)) (q (w 0x136437980ad0746 0x2b421941cd90f6 0xe8e0e685470de6 0x2b43588c610fa5) (w 0x1b4c0a681550536 0x151c37983a301d2 0x5363cd8777039a 0x14cc0aac63b0ca5))))) (q (q (q (q (w 0xe8e6d38056839b 0x15a223c0410241 0x1445b544d994e2 0x15141a683a08a2b) (w 0x285422085ff0c52 0x86427f85270c06 0x6bc5bf81e70536 0x14ce02f800b001e)) (q (w 0x26da196c32d0691 0x5a22a3c00b0a66 0x106c04584eb13ca 0x285c22f80bd19a6) (w 0x39e46f6801108c2 0x17fc12b826510be 0x3dc1968547055a 0x3c0d7879b0a66))) (q (q (w 0xcb602f805b0016 0x1394275c5ff10bd 0x3c0d789bd0a67 0x2c0d78773065a) (w 0x17fc2df81ca8017 0x66a005c00b0536 0x31ac10f82ab038e 0x212415581af18aa)) (q (w 0x178a005c1af0016 0x4c299800b0166 0x2e0d7800b0166 0x27fa0e5c0b30c65) (w 0x52436c432d826a 0xf8c24a45338e8a 0x15122f7c04d0a8f 0x18a61a880a913f2)))) (q (q (q (w 0x44a31dc245044d 0x2ee2089c81909a2 0x35c28144a7894e 0x1afe46e80568ca7) (w 0x1b3e3b380e70e89 0x1b4e054801b0509 0x50c36ec15f00c5 0x17da0a1c6010f36)) (q (w 0x9ec2d245ab8b56 0x2ac4031427b850e 0x50e0a186010f36 0x18a143c86d00ad) (w 0x4741e745f78b8a 0x1cae2df875c8e37 0x1d1e344814b0d99 0x1d4e34685c10d09))) (q (q (w 0x50c3b0c6070539 0xd040bc8ad88287 0x1f4433384da82f3 0xf741d6865b0b8a) (w 0x118c244848709d2 0x34c46b810b0106 0xb7405480cb0202 0x181c1268641004a)) (q (w 0x4d43cd80630286 0xb6401a88ba804b 0x22ea041c341022e 0x20a065c31f0642) (w 0x50c01280cb01ee 0xd41014083826a 0xd0416c8e310203 0xc84080410b9cea))))))) (q (q (q (q (q (q (w 0x12d40bc82d91ae2 0x50c30380830216 0x20e2578025026a 0xd408d80c5104d) (w 0x42e1a087dd0203 0x42c10387dd0285 0x50c09a8341095e 0x18042df8d028217)) (q (w 0xc7c1908d150eca 0x943cd80830216 0x18045af8d028107 0xc840658d150eca) (w 0x943cd8301063e 0x940cd410b8106 0x4d4085834105b2 0x17cc08041798286))) (q (q (w 0x80e00d83511382 0x42c1a0814302f2 0x10c46c6410b826a 0x30020bcc11508ba) (w 0x5e427480c90bba 0x1f1c03c40c9822a 0x345208ac10d02fa 0x45440e80f71b8a)) (q (w 0x314060845d084a 0x222416f80c90112 0x3063cd834105b2 0x4d40a186070152) (w 0x2402064c10b004a 0x32c60b80e704ba 0xc846608e7513b6 0x42c0648301063e)))) (q (q (q (w 0x943cd80630106 0x6c42c89c08107 0x270405e81008193 0x324054801b0f9e) (w 0x66c1018319179e 0x20c5e7831905b2 0x20e01281350286 0x21c064c0a913cd)) (q (w 0x9409a819b05b2 0x960a180830492 0x20e75c8e7308b9 0x32e3cd83cf00c5) (w 0x943b0813d02d1 0xfec40c40258196 0x2a462940cb8c7a 0x17142cb4101890e))) (q (q (w 0x943cd80630c02 0x1c6c03140258c0e 0x209a012c0250f36 0x21bc73c410b8912) (w 0x36d432f867e822b 0x3b7c08a822d0d02 0x7d42c88c090052 0x2f9408d8c6903f6)) (q (w 0x167c06280390ae2 0x1b415682ab0336 0xc020813509f2 0x10540a8850b001a) (w 0x42c304885919b2 0x1b74012800f142e 0x54424988650e4a 0x2c8c2858cd91db6))))) (q (q (q (q (w 0x2bc08e8025142e 0x13c09a8c1b00ae 0xe6085805d001e 0x31622f883b08c1) (w 0x1f22085cdb50d01 0x4563b6868502ba 0x1be03b83b900dd 0x2bc09a80390261)) (q (w 0x122c0b686e68073 0xdc40578135018a 0x1fec0de874680ef 0xb3c074839b0c06) (w 0x4d45298131025a 0x50e01c80af004a 0x1043a2886f0edd 0x21bc343415d9016))) (q (q (w 0x202c0ae81570cea 0x16c1cd860300ae 0x294c09882cf0082 0xe40578025026a) (w 0x2bc27981438286 0x120448c407780ee 0x13c167800f1646 0x13e03b80250072)) (q (w 0x3a8433b814b0d75 0x4d402781308297 0x55c3a9404f815e 0x4c42ff814304c6) (w 0x2bc027839b00ee 0x9401c812b059e 0x13f434f4143826a 0x107c377848108f2)))) (q (q (q (w 0x4ac167814311ce 0x2bc01c8077009e 0x247402b4039804a 0x1434377813f0392) (w 0x255c4de88250906 0x9400c8ca10cf2 0x13a2027c41f0072 0x13c3d688710d7a)) (q (w 0xe401281351082 0x1eb2027c9bd104a 0x13c3d385f3090e 0xe40128019104a) (w 0x322c1a885f2809f 0x1de01c80250f5a 0x4dc1b380a9142d 0x9403b84c50f42))) (q (q (w 0x72447440778072 0x14439180570116 0x11e4301807100f2 0x4dc09f850d006e) (w 0x4d403b84ef0906 0x18fa095c039004a 0x122a02ac03700aa 0x15407680050ee6)) (q (w 0x1c4d581fd0336 0x4fc01b812b003a 0x120c23c850d026e 0xe4012813509de) (w 0x4a203bc077009e 0x1eb402784890b7e 0x13e012803900ee 0x45c0e381fb0335)))))) (q (q (q (q (q (w 0xd9c486412b80f2 0xdc01a83570336 0x50e4138070806b 0x3340698089006a) (w 0x2a400d804f0da6 0x1dc3d68c8b10e2 0x13e01c8025026a 0x39203bc13513c1)) (q (w 0x1dc43884ef06a2 0x1de01c8025026a 0x13bc072801f0285 0x4d403b87ad027e) (w 0x164a03bc039004a 0x7c1c78829087a 0x13bc26580e506ce 0x9409a87ad027e))) (q (q (w 0x40200fc04f0072 0x39627780e5021a 0x34c06680890069 0x394438801b0da6) (w 0x4d403b801f0152 0x20a00fc039004a 0x4dc07e80a90036 0xe40128135003e)) (q (w 0xd645a87c8803f 0x1b406480670235 0x354127819b010e 0x6c03c84890152) (w 0x322c2748037026a 0xe400f848310e2 0x4ac6774067804a 0x1e4391829b01ee)))) (q (q (q (w 0xdc09a807100a2 0x1d3a03bc8711916 0x1dc2fb40878a66 0x336442c849300ce) (w 0x14c2448129009e 0xdc09a801b00e2 0x944388c8b09d2 0x19e01c801f0906)) (q (w 0x72403bc08b0c7d 0x1e402880570e46 0xdc3d3847900e2 0x7c2868603027e) (w 0x19c09b81350f5a 0xf02038c039004a 0x3dc42483a70ae6 0x7f4128819b00aa))) (q (q (w 0x7400380031356 0xdc3018b6100e2 0x4fc23c850d0f4e 0x7c03387ad026e) (w 0xe40128135009e 0x4fc50b88708007 0x140048039004a 0x1eb44b2867a800f)) (q (w 0x2400280070036 0x160018039004a 0xef2003caff1231 0x27f420d80070166) (w 0x4fc2ff867b08f2 0x1e0018039004a 0x87c11081c70f71 0x2413080568013))))) (q (q (q (q (w 0x285c4138359002a 0x238c14280d307ba 0x334044867b0a12 0x1409a84830152) (w 0x9401c80070006 0x1c05484830106 0xcea003c005026a 0xb5c4a381271c06)) (q (w 0x15bc7718609028e 0x71c02b8d930f72 0x5403780090446 0x209c22f8357078e) (w 0x18e43e3887f06a2 0x2bfc06980cd0112 0xc1ee81350da6 0x2a44388c8b000a))) (q (q (w 0x9401c80070f5a 0x18e42448608800b 0x1eb4002887108fa 0xc0128039000e) (w 0x164b083568007 0x1dd2003c05900ad 0xb84042401d88ca 0x19a4230401f85ae)) (q (w 0xdbc5a0402588be 0x2a44b4403996c6 0x172c472404f883e 0x1be11e805680cf) (w 0x15a038c23900ad 0x315c02b408383c2 0x2263a88056810b 0x15a054c88b0f89)))) (q (q (q (w 0x133c02b40c98566 0xedc18e8630819b 0x206040805681a7 0x39608e8dd30065) (w 0x84a07bc0411549 0x4063e680fd8612 0x1ed2086ca830d6d 0x1040c5411b9042)) (q (w 0x4ae4b18cba824f 0x1a3209bc9bb0939 0x29a433941439396 0x57630b811e828f) (w 0x1cf20b6c0091771 0x5e639686b71a42 0x1e720a1c1430f39 0x2de20becb150fc2))) (q (q (w 0x173401a41bd8896 0x17444e58672838f 0x78622584e08393 0x7262e8872d0392) (w 0x5b20fecd3d00ad 0x34f20b6c1b1094e 0x7cc08f8203811e 0x1d02103c20901b6)) (q (w 0x233446587430bbe 0x322c47b837d040e 0x1fb2103c027023a 0x322c1038057009a) (w 0x2dac2ca4207823a 0x6c4430822d8082 0x4a43ae8a130786 0x4742df83bd0f86)))))))) (q (q (q (q (q (q (q (w 0x13cc32b88068473 0x1a2c273423d89f6 0x22f42a0823d0eae 0x9c08d80e707ea) (w 0x4840208b6a847b 0x38540d885030cea 0x13ec17642498e9e 0x233425a8276849b)) (q (w 0x232c3a08e050612 0x1a1c0858d60849f 0x484020804516d6 0x92412781b1049a) (w 0x42e0138239047a 0x2b0433a88eb09d1 0x13cc3ab83930d16 0x2af405e83010156))) (q (q (w 0x1d7445e84b504ee 0x1b3c07383f5181e 0x4841e180d70236 0x9c0858057009a) (w 0x4a2085c239040e 0x42c001802b0b86 0x2bdc2a0410b823a 0x81e3e2874d0612)) (q (w 0x8940f784e30df9 0x1ef40ec820f0452 0x15c02687b109e6 0x9dc25d84bd040e) (w 0x39446ff87c50612 0x1d9c3e1874d0786 0x8e408587b519b6 0x8b4587410b823a)))) (q (q (q (w 0x42a0f7c1b11a7a 0x80c40b410b8c06 0x13cc01542038612 0x1a82103c08f013a) (w 0xe52116c7c30bc2 0x2c3440c42398216 0x1c443e88805047b 0x8e630182390b7e)) (q (w 0x47c27480930d5d 0x1d3c3a589d68493 0x2cc4d6424d8c06 0x1e7c5748276849f) (w 0x944301879084a3 0x1d8c3cf83090f3a 0x284212ec10b0e92 0x180c3a7426189f6))) (q (q (w 0x1d7c40c846313ae 0x9343af426384ba 0xdac21f424d84c6 0x106c55789ac84c7) (w 0x97407382630d06 0x22ca11cc24d0472 0x976450862b0c06 0x974142c5c30ee9)) (q (w 0x8e612682390056 0xcc2126c4470685 0xc2411683090b7a 0x8e43b387c50e9a) (w 0xadc054874c845b 0x1d9c3e1822d0e62 0x180c43f40a98472 0x77c22a422d823a))))) (q (q (q (q (w 0x2a4085822d023a 0x42e059816c8153 0x1b120efc1b10ee5 0x8b64a480570406) (w 0xe5211cc59510c1 0xb8c1de872b045a 0x2e0058056845b 0x18f212ec44711e5)) (q (w 0x1f0c6d482b38166 0x1cac11685bf0e22 0xade40c802a845b 0x140216cc3fd16c5) (w 0xdac6a1813909ae 0x4e62df87111032 0xef211bc2370669 0x30fc355422d845a))) (q (q (w 0xc38842dd916e 0x32a116c22d05bf 0x111c06542e18082 0x8b611688f485c7) (w 0x2ee4456842f039d 0x13cc4a480570362 0x15c10187fe8633 0x1efc710831f9292)) (q (w 0xc8605487990eb2 0x22b40e7859f0991 0xcee0d8875d1772 0x15c19d80ab1415) (w 0x1d3c45e83e30372 0x5b219dc7490eba 0x25241e480570082 0x5b402b43418726)))) (q (q (q (w 0xd9e0f0802a86a3 0x23c1a087f709e6 0x1e743e883e3102e 0xede40b833a875b) (w 0xac1db808f0631 0xc6619d83ad0b86 0x1f412f81d70c59 0x8bc0248a191b3a)) (q (w 0x13cc3cb816d00ae 0x218440b8041011e 0x170c01583190df2 0x1f6147833b075a) (w 0x14e20ebc8171c29 0x12c3088645082e 0xe4c4cf83c90962 0x75c10380990fee))) (q (q (w 0xf8c43387050e82 0x12e70a88a3119a 0x23c2318a7508bd 0x1cec1c98af5102e) (w 0x171440b808f09e6 0x228c4348e150096 0xb2025c07d119a 0x319c57a407d89f6)) (q (w 0x2ac119816c8133 0x167c2b440998132 0x23c5dc88ad039e 0x6e402b81b10132) (w 0x1ed47288dff1466 0x12e025878f0f86 0x12a04cc07d00ad 0x12e190822d0152)))))) (q (q (q (q (q (w 0x11e4286805500ed 0x36c0bd84ef0906 0x19d408f805581ae 0x217203bc3dd07ce) (w 0x1dc1e489470082 0x2f419081b10ebe 0x12c1a487570726 0xb9203bc671045a)) (q (w 0x73c208859f0b5e 0x6c45dc84a7115a 0x118402a87de81b7 0xf741f383590cea) (w 0x15c70483c90172 0xe4c03b808f01b6 0x47445e8757017a 0x12c1a480a90642))) (q (q (w 0x23c0b64055845a 0x218440b80570082 0x15602a80779292 0x15a05cc3090f3d) (w 0x2e4109417b81b6 0x1540e7c7490173 0x2cc06d40558642 0x1ef472884d90692)) (q (w 0xc8402a878f0e9a 0x8b402583490152 0x5fc20481ac80ab 0x205c357808f0922) (w 0x21a43a082391dfa 0x1adc289874281b7 0x385406d85c50002 0x1547538dff0176)))) (q (q (q (w 0x8b4190804b0692 0x10404780248097 0x961b58861023e 0x1563ac87a51cba) (w 0xfb41ec80530ce9 0x395c02b81b907ba 0x20641b589b309f6 0x2ee3ae874f117a)) (q (w 0x13cc01580e51009 0x8b43e8837f011e 0x350c01540db823a 0x2a427d80db0b86) (w 0x6aa06dc04b045a 0x1cc30783eb0a62 0xccc30583050606 0x2ab404d822f0092))) (q (q (w 0x18f40b6802b00ae 0xdfc431808f0082 0x2ec3f187050fa2 0x2a4116804b00aa) (w 0x1042bb4049823a 0x170c015836b10c2 0x15405d80db0092 0x126025822d0152)) (q (w 0x397402acda90685 0x27a442a40738eb2 0x206472b848300ae 0x201204dc349117a) (w 0xaa05dc2130612 0x39c05d85c3049a 0x2a402480730136 0x19fa024c04b045a))))) (q (q (q (q (w 0xf741f683d900a6 0x226a039c0570372 0x1ed423c8509178a 0x395c02b81d900e6) (w 0x26cc27884fb0f7a 0x1efc728881906d6 0x2a4024874d0f86 0xe2024c04b045a)) (q (w 0x271412e407380b2 0x6e412487408137 0x15c13183dd07e6 0x3884466809b00e6) (w 0x37fc07388691032 0x20644d984fb00aa 0x37fc4348e15138a 0x124025822d0152))) (q (q (w 0x12e2e1802a8093 0x1d143b3894903e5 0x15602487631196 0x1b3c3b380250095) (w 0x15402487750e8a 0x9400188bc804b 0xc1a488b28093 0xb204dc14900ab)) (q (w 0x15842a68057150e 0x39743fb8393100a 0xc0158e170b86 0x5b60d8891c81b7) (w 0x2a4024809b01b5 0xc7288025045a 0xc4344049804a 0xc02488688137)))) (q (q (q (w 0x8b402a4049804a 0x22ca02ac0250292 0x9406dc1490006 0x10477280568293) (w 0x743fb806506ee 0x4d42e181f9117a 0x1540a280030056 0x8b400c814905ba)) (q (w 0x2a401280490282 0x940018869023a 0x94001802b050a 0xc1c0f783a2804b) (w 0x194c0d4404981b2 0x1d743e880490da2 0x16fc38883951c6a 0xa5c4024049804a))) (q (q (w 0x137a02ac2470c96 0x13b2032c3df097a 0x19415d86150c9a 0x3640d486d08153) (w 0x4842df871101ae 0x1f4402a8057009a 0x942df83950eba 0x4c46e40498092)) (q (w 0x12602483bc80ab 0x18220a0c2890e0d 0x4ac02b40498092 0x8bc15887ee8293) (w 0x5fe1f1811d1c12 0x2b7434a8aef06ad 0x156417881d789f6 0x21a4024802503df))))))) (q (q (q (q (q (q (w 0x182402480250ab2 0x369c06b84228093 0x8b602b839f0d1a 0x30fc32480f70d5d) (w 0xac2c7822d07fe 0x21445ad40f78e16 0x8b6385802b08d2 0xc2408e8cf50941)) (q (w 0xffc24742398e9e 0x8e43838b5b01ae 0x8b43e9858f00ae 0xe7c08e80f706c2) (w 0x1c3a07bc049004a 0xdac1598487024e 0x2542116c1131032 0x8b41cf8423024e))) (q (q (w 0x9402480f710da 0x16b473740f7877a 0x9402480f709f6 0x12a07bc8f50093) (w 0x1dd401280f70ab2 0x77401541278092 0x1da40a9856b03bb 0x3de07b8049024e)) (q (w 0x9407b822d0211 0x35c17140f78092 0x20641b584870e1e 0x12407b88ca824f) (w 0x180c05d87fc8093 0x2ee2df80490eba 0xef2024c6030091 0x63c67940bb8176)))) (q (q (q (w 0x6d42728ced0752 0x1f427d8b4f073a 0x2ec012804900fb 0x13ec3b288688093) (w 0x12601280bb0092 0x15ac02540bb91ea 0x12605d80490eea 0xb7c02440bb81b6)) (q (w 0x180c03e809a81b7 0x36c01280490176 0x1dd4001804a8177 0x15a024c0490176) (w 0x5f43fe40bb88e6 0x2b4438840db8fc2 0xef407bc0490a02 0x24940268be682fb))) (q (q (w 0x15c3ce87fd031f 0xc2414f8d3c845b 0x91e2808a108473 0x1252124cd430e21) (w 0x1e74346859507ca 0xd2c21684dc849b 0x187c31a82bd0bf2 0x13424a83e107be)) (q (w 0xc24126891300ae 0x1444015841f100a 0xa3c3e8875d0fc6 0x6f40a1425d8f3a) (w 0x50e3ce89130d1a 0x25d41ab80370781 0xe442c885370be6 0x2e742a783dd0abe))))) (q (q (q (q (w 0x7e4368822314aa 0x1344c385a1041e 0x1d740a18057124a 0x11143ce87f70fa2) (w 0x47409484f104ba 0x6f6012804902fa 0x35212fc44b0245 0x5cc13882d10036)) (q (w 0x335427686af0c2a 0x8a452a83dd04be 0x168410786d1044a 0x24944c3804d03f2) (w 0x1f8c402814300ae 0x2744222879d0e0a 0x940be825d037a 0x1243e8811d0252))) (q (q (w 0x6f620f8ae08287 0x7e412ec05102d9 0x2bd4015844b1396 0x50c3fe822d037a) (w 0x4a40be80250f3a 0x50e02487d1023a 0x662116c41f049d 0x1d7436880d9060e)) (q (w 0x6663ae86d10472 0xcaa11ccbc506c1 0xc240cc82390be6 0x8b43fb875d100a) (w 0x9472b892509e2 0x1045f341998092 0x395c02b89250302 0x50c50881990ffa)))) (q (q (q (w 0x12408e812902fa 0x50c01387408287 0xdc441589fc8303 0x107c4ba899b069a) (w 0x1e743e888691152 0x5f401281810ffa 0x50c024811d0252 0xcfc12586788303)) (q (w 0x206420f89ad011e 0x50c0c088690333 0x5f408e81290fa2 0x5b402b4143804a) (w 0x5f40de802482db 0x8e648980568303 0x50c0c0c1810095 0x12e0de804a849f))) (q (q (w 0x21a2138c5c503a5 0x5f40128271049e 0xaa0a1c24f0286 0x9c4434424f8d8e) (w 0x50c0c0877484e3 0x15a0a1c1431196 0x180c3fe812b031e 0x4ae28085bf072a)) (q (w 0x50a0c0c57b0f3d 0x4ae47a80490256 0x1e4a0c7c6030285 0xa2626084c30fd2) (w 0x22f472e80fd1141 0x4ac0c781bd052f 0x12c3ba429f804a 0x12e012812b053e)))))) (q (q (q (q (q (w 0x7e43fb825d09b1 0x170c70b88bd1cba 0x180c001802b028a 0xa14024804b0286) (w 0x12602580030056 0x3dc024822d052d 0xac142818f004a 0x9407b8049045a)) (q (w 0x8b416c81f88097 0x8b40258109028a 0x50c012804901ee 0x166c24888e68093) (w 0x19e406b811f011e 0x50c43481d30512 0x96012817d0092 0x2102025c0590e7d))) (q (q (w 0x74c43440598e6e 0x2064144805881ef 0x12404d802480b3 0x15a024c919004b) (w 0x395c02b41098776 0x50e01285668257 0x93a0a2c0b30d8d 0xd5a0bec08f013a)) (q (w 0x220c7c7c711a6 0x6bc62682ab04ca 0x97602b824f8166 0x15a142c265159d) (w 0x26f412742898e1a 0xd647128840852f 0x3c44b084610be6 0x107c08e81450166)))) (q (q (q (w 0xc2430b881681e3 0x1f0c0738143053f 0xac6012886b0eba 0xace73c80e71799) (w 0x1eea028c05100ad 0xacc73c85c1053e 0x21ac01281430562 0x67c02b4143804a)) (q (w 0x3c412783b2833f 0x107c4de81111cc2 0x50c024802510be 0x15f2024c02510d6) (w 0x15f439840f18612 0x13a44a283568223 0x940248efa8287 0xac6001885e8093))) (q (q (w 0x17f4012c049004a 0xace2e58cce8093 0x284a0f1c1e30335 0x1ffc3ac82d18406) (w 0x73c3cc42d987c6 0xb6651982d9039f 0x1d3c080c1010fa5 0x86416581e285bb)) (q (w 0x25e411187570c96 0x6c4295853d0b06 0xb7e52c875e83c7 0xc7c3df42e38e9a) (w 0x1dc07e87c485e3 0xb640e782e305e2 0x2964233407785ba 0x1dc21382b307f2))))) (q (q (q (q (w 0x2d443a440778092 0xace6c4869c839f 0x80c02b8b0910c5 0x1fe2171c11d0ffe) (w 0x191c279834105a2 0x80e1018afc85a3 0x1e7c1688367102d 0x80e16f82e30406)) (q (w 0x1d343e280fd0f7d 0x1dc16e82d90406 0xf144d740fd8092 0x39c1f187ff10c6) (w 0x205c1038e6281cf 0x39c574879f0612 0x39e6678a33039e 0x183401584f30e75))) (q (q (w 0x23c1848dd3096a 0x47422c87430e7a 0x1224514845e8407 0x81c04987f90d62) (w 0x22ac1c68817011e 0x80c1c6879f071a 0x11da101c0e705be 0x20c41848d8918de)) (q (w 0x158426f84bd0976 0x942ea856b0f7a 0x11143a687bf0f6e 0x80c3e28c0b0e62) (w 0x94024807701ce 0xe34399407781fa 0x1dc3a787b50fa6 0x171c3aa407781fa)))) (q (q (q (w 0x3f62e387ba81cf 0x19f425a8b151d15 0x3f402480771236 0x25bc3af40fd80ee) (w 0x42101c7490eb2 0x6043cc401181e2 0x4600880571292 0x440158dd31c99)) (q (w 0x3f402480770406 0x18bc674819a8023 0x93c0078b988407 0xc2a127c0b3035e) (w 0xb6602682d1845e 0xb6402b824f1c95 0x1eec519878f0f7e 0x12407e8011004a))) (q (q (w 0xa7c3e9401180ee 0x443a7811b0f6a 0x4403b8dfa8023 0xce407881da81fb) (w 0x4403b80fd1592 0x4603b80110b12 0x20c203bc1b51a6d 0x3c602481cf0e3e)) (q (w 0x15a07ec1e3111d 0x3c42f1411b926e 0x15c1bc8c1681e3 0x13ec51e817f11f2) (w 0x17b402a417f8e92 0x151c2cf8d3f115a 0x10448e405581fa 0x1d7c3a481b100aa))))))))) (q (q (q (q (q (q (q (q (w 0x1d6401281cf02fe 0x1d5c3af811b0092 0x1d640e780f102fe 0x15600880250092) (w 0x12da078cc070241 0x62c0a040fd8be6 0x14ec08e80fd096e 0x134085805681fb)) (q (w 0x12aa07ec0fd0082 0x6ac084410b951a 0x9429580fd07c6 0x426020849481fb) (w 0x4402480fd00ed 0x4742f980f081fb 0x3c608e80f08237 0x3f40a0c50115a1))) (q (q (w 0x2e43cc40fd8bc6 0x15402480fd0173 0xd3c242879281fb 0x4c659417f869a) (w 0x6ae0da898109ca 0x237c2cf89cf0211 0x66c3dc83790476 0x17b43258d3f04ca)) (q (w 0x3c48e41098a7a 0x6ac0d8810911ba 0x22a408d41098bfa 0x5cc00d80788237) (w 0x29541ee8cd50d56 0x83c3448223006e 0x13470180f1130e 0xf8c52a407980ae)))) (q (q (q (w 0x25d41ab807901e3 0x42402b804d0236 0x942fe81ab0056 0x1e600880fd037a) (w 0x42629d836911b9 0x46e026825f09b9 0xaf432781a10655 0x1fd43ff8e030612)) (q (w 0x3c408d84af0fb6 0xdd40848057009a 0x940d585fd00f2 0x3f40de802b0a22) (w 0x2e203cc01100aa 0x9402a80790bfa 0x38c1d5839680ab 0x21bc4ce8643162a))) (q (q (w 0x13411780310242 0x3a2c37f83bb00ae 0x12407384990b8e 0x1543d4801100aa) (w 0x255203cc0551236 0x13f408f808f1006 0x19d40a280d70406 0x1a9c2a38041008a)) (q (w 0x1d642e6802b083e 0x11601285fd0eaa 0x2e60088079052d 0x12a2071c1e10245) (w 0x1382073c5a9160a 0x57406fc0df079a 0x39341848b15097a 0x17341f187d50dfe))))) (q (q (q (q (w 0x11405c802b19fa 0x4403c85fd00aa 0x36543634045804a 0x33f205cc04d0316) (w 0x13407183e30bfa 0x11402b80b90056 0x4403c8055004a 0xc2414b844c808b)) (q (w 0x17f43cc879f0173 0xaa078c749004a 0x1e5407880fd8b9a 0x4402a8079008a) (w 0x1d3c0248100808b 0x1560228999008a 0x1e63a785fd0201 0x1f343a780b90fa5))) (q (q (w 0x1e43e4804901fa 0x44012804500aa 0x15627f8578808b 0x1e61ab853b0b31) (w 0x2bfa05cc8a90e59 0x2e425580d7155e 0x27f420c8079073a 0x241428082830e7a)) (q (w 0x1d0c39e857b00ae 0x11402480110e4e 0x1542f185cb004a 0x25b202ac0450022) (w 0x10d42da87930496 0x239c36a808f0a32 0x2e63b28079883e 0x1a644b680930495)))) (q (q (q (w 0x107c05c84890b02 0x362435540b983a6 0x1ffc18488250912 0x3c4426807881e3) (w 0x14642d5843481e3 0xc2420f88e70daa 0x3f424482b281fb 0x3c43cf83091bce)) (q (w 0x1d9427d85fd0172 0x154022801103a6 0x112c57a40b9804a 0x2c5425e80df023e) (w 0x1cf43a186f50e6a 0x1cb4667802b0e4e 0x2e401580490ba2 0x74c39740b9808a))) (q (q (w 0x13844eb8a3281bf 0x7b40fa80c081e3 0x91410f821d034e 0x104026817500ae) (w 0x25041e48dbd0d1a 0x1fdc357839317fe 0x47c04782070126 0x37fc7108e2f07c6)) (q (w 0x9c2e288a310d2 0x181c08e879b05d2 0x205c39840278c02 0x4063cd86128183) (w 0x1cec1c989af0e85 0x23c300886909e6 0x1cc430387330202 0x1e6c01383f50e5a)))))) (q (q (q (q (q (w 0x4da080c5cb004f 0xa0c398845d082a 0x172401586470f36 0x1ccc39883f50e4e) (w 0x181c3cd80270202 0x9c0478708804f 0x40604e802b0b96 0x21a420f863b0499)) (q (w 0x9c14e879b04e2 0x4042e586710c0e 0x406300879b1146 0x426300879b0779) (w 0x74c303860501f1 0x1e6c01381010212 0xcbc27040278c02 0x218434c40f98246))) (q (q (w 0x18f424480411322 0x274049802b1032 0x11ec13f4101811e 0x178a08dc5111032) (w 0x51614181379032 0x576013879b0b96 0x1cc20bac79b10d1 0x5d40e9863d1b52)) (q (w 0x1c9c0ae8027011e 0xf7413141a18f36 0x69e40c846309c2 0x68443481d30181) (w 0x18043cd872702ba 0x1640cc82e88183 0x6860ae802702ea 0x69e3cd81a71bfd)))) (q (q (q (w 0x5d40d3860705d1 0x1e6c70a80270342 0x69e2e880c08343 0x5fc20f8cd90235) (w 0x57401381a70056 0xf44060411b8342 0x46c08080c082bb 0x48c01381a10f36)) (q (w 0x68441c82050082 0x9e013815d06d6 0x18c060c00307a1 0x9e3cd80270203) (w 0x1e6c013860110d5 0x46e426845e804f 0xd7c27484570285 0x31fc3f9414386ae))) (q (q (w 0xe641da884082bb 0x3c42ce417f907e 0x36c574833d08d2 0x2f9409840db8056) (w 0x57a078c4fb06c6 0x1cc20d0c601004e 0x6845b841a792de 0x2052013c0270f36)) (q (w 0x68664b84631032 0x15a097c041025d 0x79c02b41a38346 0x6be0d78056839f) (w 0x15a02fc05f00ad 0x69402b41b38366 0x7864398056834b 0x15a02dc05b00ad))))) (q (q (q (q (w 0x88402b41e38432 0x6c60d8805683cf 0x15a0fac23f00ad 0x90402b406180c2) (w 0x81e11d80568407 0x28d2107c93d00ad 0x235402b42198412 0x87e38c8056843b)) (q (w 0x15a110cb8b00ad 0x2dfc02b423b971a 0x9066178056847f 0x15a122c84900ad) (w 0x33dc02b424b98b2 0x93e5538056849b 0x15a12fccc900ad 0x234402b426390ee))) (q (q (w 0xa7e6a6805684ff 0x15a016c02d00ad 0x8245b942b39a62 0xaf665f80568413) (w 0x15a16cc63100ad 0x89c02b42dd920a 0xb7e4988056844f 0x15a171c59900ad)) (q (w 0x236c02b42f1909e 0xc1645680568607 0x15a129c25300ad 0x1e1c02b42a18542) (w 0xbd617a80568633 0x15a18fcd3f00ad 0x13d402b43218fae 0xfe01f80568657)))) (q (q (q (w 0x15a197c7e500ad 0x85402b433b9922 0xcfe21d8056842b 0x15a1a0c38300ad) (w 0x346402b42ed85da 0xd3624d80568697 0x15a1afcc3900ad 0x150402b43618a42)) (q (w 0x1a6034805686c7 0x15a1b3c58f00ad 0x34c02b42438486 0x416082805681a7) (w 0x15a004c00900ad 0x77c02b43758a2a 0x1ce039805683bf 0x15a14bc29700ad))) (q (q (w 0xc015404b8096 0xdde09a8b1a80af 0xada1bcc79b0249 0x1bca15bc46308d6) (w 0x142a1bfc6ed0af6 0x222c379438386da 0xe5e5be8914871b 0x1b620e1c1c30335)) (q (w 0x9c3a2874f00aa 0x21e0138087073f 0x27ea1d1c4891021 0x172402b43a9804e) (w 0x1d1405c874e8757 0x15ac1e843ad804e 0x116a1d9c5cb0276 0xdb419581970b02))))))) (q (q (q (q (q (q (w 0xd6422f432b8512 0x17fc012435988c6 0x15841888298876b 0x14fc42186988533) (w 0x20641b5848908f6 0x38540138745075a 0xa3c19c85d10056 0xdac1028838875b)) (q (w 0x19e21dcc061076f 0x12fc3a686b901d6 0xeee58a8c35095e 0xdf421b85e70ce9) (w 0x1b641dc87490776 0x1d142e5874f075a 0x1d643af8561004e 0xac70a83b30eae))) (q (q (w 0x17fc14783390ba2 0x20621dcc28f1c2a 0x10343ec43bb881a 0xd4e41c881906a6) (w 0xac1a98a210e91 0xeb436c85d10672 0x1d7c6a985610eba 0xecc3ab828f0e9e)) (q (w 0xee43ac80270e8a 0x354c2ff875c8673 0x9c3a283b90672 0x57a19cc0c10eb2) (w 0x1a6a1d6c027004a 0x9c05c43b99472 0xf1e2448818878b 0x20e41e3817f1545)))) (q (q (q (w 0x122406b83b88793 0x1d942a880790cf2 0x310a03cc027051e 0xe9403c87670d9e) (w 0x1b6c1e4876302a6 0xa3c09d808d114a 0x1dbc1d683390b96 0x9c3b487770766)) (q (w 0x123420e844280f3 0x22921dcc5b5098e 0x9c14780790006 0xf2603a86aa80f3) (w 0xdac35888850409 0x1bcc05c83c71072 0x8ac33f43cd804e 0xf741f68d051136))) (q (q (w 0x5fc039846309c2 0x9c05c88391032 0x4ec03c85cb0766 0xce41d685d10056) (w 0x5fc03983a88457 0x4ec2e583b31072 0x2341d685d10056 0x186c42040738672)) (q (w 0x2c5425789c30eca 0x8ac6a780730dbe 0x1e41d685cb079a 0xac19c808d0276) (w 0xf22039c28f0ba2 0x1ffc37680b9078e 0x2342e8802b00e6 0xeb419c80270276))))) (q (q (q (q (w 0x2c2c351407380f2 0xce401383c70457 0x8aa1d4c7d3075a 0x443b280fd0912) (w 0x2340a786e50752 0x141c3e982cd0056 0x172c147802700e6 0x1e41d683b30672)) (q (w 0x1bcc421820480e7 0xd4c41c836b0d62 0x5540dd408d878e 0x158c1bd842b1102) (w 0x2c7c5108af5162a 0x1f9c73f808d0f3e 0x4ec1d983ad0ff2 0xac0398079045e))) (q (q (w 0xce411786650ba2 0x1bb207ec07300f2 0xf1c1a986ab00ea 0x1d63ff8079075a) (w 0x1b3437d80670f7d 0x1e641e286ed086e 0x24fc2e8802b00ea 0x3f43ff87f50bb6)) (q (w 0x1cc03c83390276 0x9c039802f0766 0x19e1dc873e805f 0xeb2017c0c1005d) (w 0xeb2017c02f0bfe 0x1ba2017c02f0bfa 0x4ac36b40738b8e 0x1e60128dec80eb)))) (q (q (q (w 0x85415940fd804e 0x4ee05681af033e 0x53e01780fd024a 0x9c0128cc70de1) (w 0x6ee017812482ab 0x1840dd80ad06a1 0xef20aac14f02aa 0x53c0aa85010292)) (q (w 0x2640928cc28293 0x53c0a480750133 0x1d60178027004a 0x1d4030816d0376) (w 0x940a781490132 0x8c030c02f004e 0x44204ccdfb00eb 0x1ccc04c872f03a6))) (q (q (w 0x1c9c3a183090dae 0x8c01780270e52 0x18401181bb00c2 0x26401781448133) (w 0x1c52088c0610046 0x95c66986b70be6 0xd3c2da841d0b4a 0xbc01384b2828b)) (q (w 0x1cc40a2804a8293 0x1c1db802b01ca 0x1ca43a183090292 0x4443998727004e) (w 0x2dc401780610132 0x298a003c075005e 0x84031404b80b6 0xed2003c02f000e)))))) (q (q (q (q (q (w 0xbc5b88007004e 0x9c2ff807880c3 0x1c005806080eb 0x1c0958060800f) (w 0x9c02486d6800f 0xbc092802f000e 0x67c1118db88093 0x9436c86db0092)) (q (w 0x4ec00385fd004e 0x180c01040498092 0xbc0248063000e 0xe0458b80f4800f) (w 0x72c42f4021815a 0x12607e886b00ba 0x6e41ee8b631069 0x41c15440618dda))) (q (q (w 0x1b9428683ef106e 0x22fc1b5881900c2 0x18636b86f10b7e 0x8b43798ca518e1) (w 0x1bc436b85bf117e 0x9402486d90db6 0x184657802f004e 0x1b6c0178049000e)) (q (w 0x22fa030c027004a 0x9403080798006 0x9840244061804e 0xbc09280608133) (w 0x394373806081cb 0x26607280990092 0x41e4dc858b17e1 0x26e41b7805d03a1)))) (q (q (q (w 0x39450880ad1bbe 0x41c02480610132 0x126030804901ca 0x186393857b0e85) (w 0x9c394873d00c6 0x122003c007005e 0x12401180070bfa 0x9c2e3876c800f)) (q (w 0x220428b854a8093 0x152403f849c8133 0xa6203fc0e10bb2 0xdf419b40e184ea) (w 0x174057863281cb 0x45ed86b6820f 0x1ca4393873d0223 0x1cca095c02f004e))) (q (q (w 0x9c39486d700aa 0x12202ac007005e 0x1ba2024c05503fe 0x1bcc18485c70426) (w 0xe7c09dc0450dda 0x12402a8007004e 0x4405c80de8093 0x9c39486d70e66)) (q (w 0xaa008c007005e 0x7fc3b685cd052e 0x101401380490022 0x1dc43b187690eee) (w 0x22c205cc007004e 0x19944458223055e 0x1c02286d90de6 0x2e401380490022))))) (q (q (q (q (w 0x3640d486ba8093 0x19ac3b6812101ae 0x304c43087670b8e 0x21c02a80270db6) (w 0xdfa05cc0070092 0x21c02a80b9008a 0x21e0038049004e 0x1d9c05cc41f0a8d)) (q (w 0x304c071802b10c2 0x1b6c3b1876902a6 0x12401387450ee2 0x1b6206cc087000e) (w 0x4406c804506fe 0x1c0138049010e 0x1c0fb87628093 0x1c7c57a4087804e))) (q (q (w 0x171c335876d01b3 0x9c3b887630ed2 0xe7c09d800700aa 0x156003802700aa) (w 0x2cc0d788030555 0x10140138025083e 0x13f43bb85cd0056 0x1d8c3b481f30eda)) (q (w 0x12401380450ee2 0x4ee02a8011000e 0x39c05981fd09f9 0x2a12073c309083e) (w 0x144073892b0362 0x19bc25789c30446 0xc245db8b150666 0x1b7c37686e50de6)))) (q (q (q (w 0x9c09d86d90db6 0x15400880070092 0x21c05c802a81cf 0x1dbc0a98c1301c6) (w 0x1143b887630ed2 0x440038049004e 0x1b6a008c0e700aa 0x44022c6d906fe)) (q (w 0x5e2008c02701ce 0xbc3a18149086e 0x42024c011000e 0x19da02ac02f024a) (w 0x21e1d28231162e 0x246c3b980150235 0x2022071c0b1000e 0x213459740e7800e))) (q (q (w 0x39601380e48237 0x4402a86e701c5 0x443738e8b0bc6 0x171c08740e380aa) (w 0x38c008802f0e66 0xb940f6824a81c7 0x16c12e410f92d6 0x51602d83508277)) (q (w 0x93415682650011 0x16e0d780ad00b6 0x15607180550022 0x1ca20a4c0ad0289) (w 0x186017802700c2 0x25520a7c0271df5 0x556058841f0c42 0x206c43c816101e9)))))))) (q (q (q (q (q (q (w 0x6e43f8830b0082 0x8bc0aa8e6107c6 0x440718061029e 0x239a0a7c00700aa) (w 0x1c3b180b1109a 0x25bc3bb4155804e 0x9c3b181550ece 0x15403080070022)) (q (w 0x2764526415581c6 0x200c002846309fa 0x2c420f88e712aa 0x1c6dd400587e2) (w 0xc2c0ae87ba82db 0x273c4fa816d008e 0x8bc00280e502c2 0x9c030814f02aa))) (q (q (w 0x1c02a80e30022 0xac013850480c3 0x19943aa414f80c2 0x53c11785cd1c9a) (w 0x18602a80610056 0x2c5c4058db110dd 0x6f43b3814f82e2 0x1ca405884f30ede)) (q (w 0xbc01387450ec6 0x6043a44155800e 0x1994501415d800e 0x5844fa8047112e) (w 0x6f4279815d01ca 0x55411780490162 0x1c02a8011004e 0x774024c0e300c2)))) (q (q (q (w 0x396013800702a6 0x6ac3b780870eed 0x18402a80e30022 0x54c01787290ec6) (w 0x21e0728027000e 0x1c3b1814f0e89 0x39601780270e52 0xbc39688af15e9)) (q (w 0x385a0a7c049000e 0x18743ae4155800e 0x1240aa83e30056 0x5c627d837282db) (w 0x4cc35680d719cd 0x21bc4c380410262 0x8bc30e8dfd0fee 0xac071817107c6))) (q (q (w 0x21c0a781550022 0x5b402a80610092 0x28c2368af482db 0x440a7815502da) (w 0x1c9a0a7c0490056 0x21c117802f153a 0x574043415580aa 0x24dc3ab415d80aa)) (q (w 0x5b61f1875f0356 0x2bd40b8c57b1c89 0x574008816d0146 0x124043814f02aa) (w 0x5e6071805500c2 0x11c098816713e9 0x11240b883cb0082 0x5b41f1822f004e))))) (q (q (q (q (w 0x53c0aa815d0022 0x184024802b010e 0x2bd40bc80e300aa 0x38c02d404982ba) (w 0x4401780490e7a 0x186058814480b7 0x21ba043c0491411 0x1b340b0880b0c4a)) (q (w 0x1efc3fa8393093e 0x1cf405881bd09e6 0x1e643ac8027005e 0x21c72e814f800e) (w 0x12400880e300b6 0x1cf40028010810f 0x21c071802f0092 0x1dc44058664800b))) (q (q (w 0x16c0248759004e 0x1b3406e883c82ab 0x2c43df815502c2 0x1cf400887ff0612) (w 0x1243b88759005e 0x12467e8005004e 0x273c3128a54800b 0x53c01580070f32)) (q (w 0x38c024805b000a 0x215c17740dd8022 0x380c1c08b1701ae 0x1d6401380e30356) (w 0x4401780490e7a 0x374002808700b6 0xbc024873d015a 0x2aec3a740058022)))) (q (q (q (w 0x1da43e68055045e 0x17fc002c027000a 0x1d400240119232 0x1bbc13d810e8093) (w 0x2c42058955156a 0xbc01381d3083e 0x16e056826280ab 0x44002805510bd)) (q (w 0x4600285ff0092 0xd7a025c1650095 0x21ac42f804b01ea 0x17fc0088049000a) (w 0x4ac0024011800a 0x9402240558022 0x2a6c1864045804e 0x15442f800502ca))) (q (q (w 0x44504822f0092 0xcda024c0271df6 0x282473c804904e6 0x17fc00880271df6) (w 0x16c0024011800a 0x1403e83488093 0x114c33a40558022 0x5ea02dc0070e92)) (q (w 0x1b5c2df8cc70166 0x1401786f1117e 0x1d60088027004a 0x22f40fc8bb71141) (w 0x7cc02481450162 0x12603a80110376 0x12439e80611cb9 0x126008802f00ea)))))) (q (q (q (q (q (w 0x4443934045808a 0x18601780270e52 0x1d9c1a480e50edd 0x1dd42e1802b037a) (w 0x114030802711ea 0x1d600280110092 0x1f62df898b0eb9 0x1d5c1c9835d00b5)) (q (w 0x22f40de874d0692 0x16e03080070e92 0x1d403e805500c1 0x228202ac0050092) (w 0x16c030835d0af6 0x124022807500fa 0x1a1a043c0050022 0x19b206ec6cb1782))) (q (q (w 0x37419b83071d3e 0x149206ec22f01ce 0x2b842f882ad0b3e 0xc34413800f001a) (w 0x2c406e81651c4e 0x1fda06ec011000a 0x7e42e1804710de 0x21c06e802b1c2e)) (q (w 0x8bc03e805b00aa 0x14003806100ea 0x11e02280490022 0xd2440586251cc9) (w 0x3a2472e81bd06ba 0x12402280470e7a 0x14003802f004e 0x1600285ff0022)))) (q (q (q (w 0x19dc3b782310eed 0x4600380270ec6 0x14013802500f1 0x11e09a8a50808b) (w 0xbc0028063008a 0x15615880048093 0x9c02dc5c30141 0x186024800500ae)) (q (w 0x12c75080a30289 0x30943fb404b83e6 0x170c0fc8e171142 0x1b9c0da800f09ca) (w 0x15c00181350a5a 0x184025880b000e 0xbc031804500aa 0x1d60138049000a))) (q (q (w 0xd2203ec3ab0009 0x1a6c0a58011036e 0x1aba008c005004e 0x442e181f902ae) (w 0x184025807500fa 0xc02280550092 0xbc002806300ae 0x140018e5c8023)) (q (w 0x9c0e340118022 0x442ff800500ae 0x1142fa87ac808b 0xbc0028063004e) (w 0x11600885ff0022 0x11c16782d71c15 0xbc0318135004e 0x1400880450bfe))))) (q (q (q (w 0xf742858636800b 0x100c4e080d5001e 0x6c0368c9b1846 0x1b9407e82c1014e) (w 0x1b5c37880050c06 0x460138025005e 0x6e161838d0db1 0x11601380250db6)) (q (w 0x5cc02240118022 0x10bc16e40118022 0x2ac18281df1986 0xf9431b802f0dae) (w 0x1bc430186e5008b 0x4433780070dbe 0x3f40138025000a 0x9c01286db0036))) (w 0x16fc77c8d4e8037 0x1b7c07e86d90de2 0x19bc36d801b000e 0x4601380250022))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,123707273224246),(1,1761313),(2,1966266),(3,1695930),(4,833264898251276334),(5,129207717257262),(8,1116994972773752864),(12,864778000343646241),(14,9150449838560012861473),(15,616563963000163936112596926579),(16,981886985630376081),(17,16711803063),(18,136352328269855),(19,1581242),(20,16174948416),(21,1753174),(22,9150666051479267631150),(23,1523767),(24,123615579857358102141861919),(25,58034269075629479643529248),(26,8486511185786645037089),(28,8634116677870652891278),(30,1080982120619196528),(31,6899793932026177134622),(34,314451814790848703136773471631383845912593),(39,986406529786912882),(40,9731956782),(43,704545),(44,8523409192380924551282),(45,9150593972439249248289),(47,13892706350),(49,12214255649),(50,563003285037490208),(51,5050891985803742064346595903783026),(52,118210050646062),(55,132503030833198),(56,106115422855214),(57,126454441336862),(59,127558852731063),(60,136350045315102),(61,8670960626971792859293),(63,1002759240472528268430779080719),(64,8855495628299160141870),(65,102815948431406),(66,842268248410013742),(68,1121523314097201198),(70,75264155635160447598469175),(74,4462667441652123926058495919726737),(75,963870386419859479),(76,34156139382774984788533290),(77,16644489249),(79,963800558974787598),(84,170157800778005888907665418252958143086617),(90,9150566931048664883227),(92,4442380051875163796432841204817934),(93,1040455772025577518),(94,995415378846400626),(95,136353938849935),(96,450593),(97,4612194960922563051549),(98,981902929555538035),(100,1117024664487215150),(101,1040449725315358862),(102,1058448727105191982),(103,72542633375163836296192038),(104,8634062633025789968498),(105,68613440102104832433602606),(108,69823399006917390672453664),(109,614090803299848741502663270432),(111,1035948323033202742),(112,20771621603098540122172050996118028322),(120,1058472916763795570),(123,1117013116325871670),(124,62569216512607793287782422),(125,842273747042017394),(126,136354878406814),(127,127008157278374),(128,1490977),(129,72543149586752627638919200),(130,779216205164716078),(131,14430101663),(132,1581171),(133,8855495625552529277082),(134,450657327019011344221692411935),(137,614089292400855664595276783768),(138,8486511185785705512993),(141,4361111776266780479421502615838752),(146,12215115830),(147,581901642010853766051817324575),(148,9150593972440189042721),(151,87971601793039),(155,127008090218611),(156,9150666051479200718963),(157,968374535869841454),(159,864778000075456545),(160,1053969320827609203),(161,968390482010407065),(163,450653700241579530729233498160),(164,127005875232814),(166,102816619135090),(168,1008911880117420065),(169,8855365002463449587776),(172,1008911879848075288),(175,16643448862),(177,1058470170803470504),(180,1277980),(186,16644751553),(187,1008911880117485601),(190,8080367521303252688919),(191,8523382168583600185458),(194,72544183261997434166640670),(195,32342455257719094366240786),(196,4612122917624323768337),(197,85214298890254),(198,14905419600110310195234),(199,7933054828629254611086),(201,8301746485477669019678),(203,14161666199),(204,571994494771501847447356047391),(205,12081004712),(208,9150593980686123450457),(209,100616656707630),(210,11342766126),(211,539796867865413244000364052512),(212,71032915284528046003167386),(214,8302025743848803926161),(215,12282290222),(216,127005875298350),(217,15503515694),(220,36574175444396339576037408),(221,12483739807),(222,1040451924875731058),(224,127006882013353),(225,101716906573991),(228,510086307623468329112218894367),(229,118211393020046),(230,297137347494842347175700660264),(231,129205167022126),(233,986406528108871734),(235,72846451641947973993316466),(237,15436529788),(240,127558852591662),(241,96768433111086),(243,93469629595694),(244,71333006696401531641987104),(245,128654404575279),(247,74962293205223457559076978),(248,532369531115719110605301997600),(249,127005874454574),(250,106114751733806),(252,136353804320784),(256,842273747243212914),(257,97318121644078),(259,97318390079534),(260,62266763971481635616194582),(261,977399330868158510),(262,1121523315909517519),(263,93469830922286),(264,472934588944343054),(267,2914878327861612371993),(268,103915862712367),(269,792727004046802990),(270,1085494517078237230),(271,8375664079362954739758),(272,1040428282355720238),(275,127005405356078),(281,78617229123606),(282,1013412731167154326),(283,508942495779127313),(284,132506654482478),(285,11812552750),(286,69823399115010378799210528),(287,8670987648019868377134),(288,100617260572718),(289,1085494515131858990),(290,1058448727910498350),(291,1053969320290738291),(292,9150666051479267827827),(294,101167351980078),(295,11812397102),(296,539804121272684911145398009888),(297,1080966727187955758),(300,74962034734607802572284018),(301,842273746773524594),(303,128104447197230),(307,102816485367922),(308,102816619585650),(309,72544183289055318365044784),(310,6936818044912748806259),(311,1080969475833340048),(312,1117013116325929074),(313,9150620974240502358075),(315,4612231004564197179424),(316,136901412257846),(317,115461137539186),(318,16174727283),(319,8670956121171933675566),(320,102816619053134),(321,119309226369078),(322,824258247879999602),(323,1117024664487059502),(324,118211392749614),(326,75264635128894884081279129),(328,1080993118353580239),(329,2914842299064660647967),(333,102816619290738),(334,15033966688),(335,8375664084310824402990),(336,6899906540715874902062),(338,1085494518957351078),(344,16644882465),(347,1040445319886348313),(348,1116998272919207993),(350,1085468126920122414),(353,9150296712868308394014),(354,12215115863),(355,131955757572208),(358,123157516910679),(359,1008911879848984609),(360,4169428075404805398542),(364,6936818037214422122542),(365,1121496924475826326),(366,127008761372718),(367,1040450275608231982),(368,1040449725315358735),(369,127558852730926),(372,136354475810912),(373,391232578355881277534075486238),(374,132506655146030),(376,101167351906350),(378,851283145722650670),(385,1058448728715903022),(389,4169428075403664547854),(394,869297544567799922),(395,136904298913935),(396,127007485935662),(399,1040432681274720302),(400,72844680538322124657705006),(401,8301854571868054609943),(402,1121519466343170129),(405,1121516718168596526),(406,113810125037601),(407,132503232192558),(411,508942496047685664),(413,96768365830190),(414,1117015867520909405),(415,1080993118353317934),(416,102816619421742),(417,1040455223410811022),(418,136901748514988),(419,72544220187038820416839794),(420,1058472921126355058),(421,113811265994798),(422,129205166858286),(425,1121523315238363295),(426,9187523502030688821363),(427,14228750536),(428,118207567044679),(429,9150566911256583331915),(432,69823841746828046554710062),(433,8892371076209278074926),(434,16175120566),(435,132506654990382),(442,132502292406318),(443,120407194837025),(444,12953313334),(448,87421510402193),(449,118211393192089),(450,53801811172329814988398618),(452,5030631863352923613366808732680307),(453,12215115891),(458,136353267212366),(459,71032915316054894205812850),(461,123709487775768),(465,136904701567129),(469,942113),(471,131953610063959),(472,129207784546474),(475,1121523315238363278),(477,8523418197380954710175),(478,16644489331),(479,8855495625549374685325),(483,1121523315238363289),(488,1753143),(489,8892371096552592826482),(491,102816686727334),(500,8338910223695779127410),(504,136903627808882),(507,117661637238967),(512,15436882102),(514,539799890179962280573300899872),(515,1121524412870746278),(516,968391028141899890),(519,1080987069898670224),(521,127008761372879),(525,118211795902578),(526,120410819158130),(527,120410953375858),(532,67706929840000690592940057),(537,842273745968218226),(539,118208171581585),(540,1058472920455176306),(544,8597025012095827361942),(551,109413957820530),(552,4169401057656271274009),(567,360331405596942367),(568,981902930159788147),(575,118209782366254),(598,131957033476273),(604,67707889381459041935024160),(614,8265123229802110042144),(616,1117015867454496920),(617,508960090112655377),(618,67707889606663765468905502),(626,1058472919313989746),(628,119311441690777),(629,15436882134),(630,123315045737123898165157920),(633,1058472920454709362),(635,1017933376915914866),(636,12282306713),(637,129208120270962),(638,15705358563),(639,15436898419),(640,15705333875),(644,123709286916303),(646,123709622509772),(647,74961001694382638265729056),(653,1058451475145834560),(662,824246703410585742),(666,8855477605104021061746),(673,1117020816129196200),(674,1117024664621220008),(680,75264155662188648540119154),(681,1040449724912812182),(683,1017933926738837618),(686,3579060206901097914393),(690,8855491084563197567006),(693,129208120172658),(698,131957302050988),(704,136903762043084),(707,7600878292668978028559),(708,126458871070816),(719,124808731189362),(721,594273484366368263637007982624),(722,134154512908402),(723,4868288391184540946464508590948383),(728,62266395009596707683442736),(729,126457663111246),(731,136905640812658),(732,486447589735653418),(733,67706930267882239759450143),(745,15053083658781287170102),(747,968389379277144214),(750,14832836817),(751,309521583406471128460841713695),(753,1753203),(754,136901748514985),(759,542281209981927381693565763615),(762,136904701304985),(765,128658296979562),(774,563012083009683516),(780,74962256311735308865028210),(785,123705662242846),(787,9150512907648506642489),(788,8855486621101784891545),(796,132505379938449),(804,1058466322915647630),(806,15052993577442018426905),(808,1085496717980688557),(810,292759816382890001),(812,74961333740315296645193758),(814,100617260548239),(816,1058472920589369458),(817,37783101309056311812956207),(821,117660630016064),(828,990912328974418034),(837,3948040130970779901969),(840,1017928977057505394),(842,1017933926604423282),(850,842273747646120104),(858,136901748514997),(863,1044962120432017454),(864,1058473471284658290),(865,1121520566459342962),(867,986406526230118514),(883,1040433780786192499),(891,72543445311136153897451552),(897,128657223237738),(901,8892389116448727556303),(904,16644751475),(905,113261912186958),(907,1058459725644046478),(910,292764215570333719),(911,127008022913113),(912,23878683261842879380979743),(914,968376734893449369),(919,15436791990),(941,8080516178031825715357),(966,292764214429425678),(973,1581239),(980,15436791923),(982,1008911880251703329),(992,1121520564580032626),(995,116562259992721),(1013,131956831862896),(1024,986407080080007323),(1027,1117016964818419826),(1032,127008090284185),(1033,9150602976892477169778),(1036,127008090284239),(1039,129208187412594),(1041,136350045986846),(1042,120411020517490),(1043,14497276047),(1052,1121523315238363340),(1054,55313890563358362695893018),(1056,990912328974811250),(1057,644050484533125145),(1061,1013430327111262322),(1065,114906549256240),(1066,508942495779250208),(1069,1121516718168154226),(1071,16644882646),(1076,16644751542),(1077,16644882614),(1080,1008911880251637793),(1082,8523332624587973640208),(1084,968374535870169230),(1085,102816686727282),(1086,1099002566443196530),(1089,8634058129426230091926),(1091,436879402505281550),(1093,562985691509096480),(1096,1058466323385409650),(1098,126456052187152),(1100,1053962166686457949),(1103,846779546565165170),(1104,16644751484),(1105,136353267761230),(1106,117660630564928),(1107,117659959279646),(1108,995357646566055968),(1109,14362787964),(1113,136354475982944),(1116,842274297670320242),(1118,136353804664890),(1119,136353804435486),(1120,136351656951838),(1124,1098993770350174322),(1125,136352328237120),(1126,136354475720800),(1127,1121511768487010418),(1132,8670816494190054449266),(1143,1017916332539568242),(1144,8855446076609705607312),(1146,136352327688256),(1147,123159933321309),(1148,1121520564311597170),(1149,127007553347726),(1150,562985691307573277),(1160,102816753819802),(1164,16644882547),(1165,126457662562382),(1172,981902930159517811),(1174,1058466322848465038),(1177,508966136890007599),(1179,4612194984014522097711),(1185,113810661957786),(1187,563012083009585200),(1190,1058469622188712090),(1194,968389380955103382),(1195,14430126247),(1198,1117016964952678514),(1199,34155069282441135797829663),(1205,1116998273120706712),(1207,4612194978517702271008),(1208,1040449723973427314),(1214,842273747041992818),(1215,74961665939323621097078814),(1217,846779546565034098),(1219,355820107844632593),(1220,9187518983037898793074),(1222,102816619585687),(1223,6715263390866586460175),(1224,8043600154838469697559),(1225,842273197286178931),(1228,126458870521952),(1230,508960089509019662),(1232,481939042305957930),(1233,8043645160598039691296),(1235,8523287577596651708530),(1238,1040449725517127830),(1246,120410952818802),(1250,136353335009462),(1251,927827290380312637),(1254,391843406298734618),(1255,1080987069696835665),(1258,91812442529806),(1259,563003285842886688),(1263,563003285641101341),(1275,1121523315976560841),(1278,14497276114),(1293,62266763768837797346541600),(1296,4169450602749730758703),(1307,65892065542198983366279192),(1312,569518311243621778656233906208),(1314,7674566194725924225164),(1316,136901480038553),(1320,100616052662417),(1325,119303521927200),(1328,102815075917981),(1334,409857804741091353),(1335,8670983144970466771151),(1339,4169256924873861890073),(1340,4612231007314720849945),(1341,102816485294234),(1344,123617277192009961460531234),(1345,4612167953620597465117),(1354,74962034874231485580984362),(1355,123707272855606),(1364,1116992773347090489),(1365,824246153520562329),(1376,7969961796231957798986),(1379,8855301933380122583070),(1380,126458468417626),(1385,972895730301067417),(1389,4612122903329330552849),(1391,127008023134361),(1395,58035154667997338966163470),(1402,508960090113040416),(1403,101709188136992),(1404,510086307918688286936800813088),(1405,136355885252797),(1418,508960090381475872),(1419,100615985537169),(1427,529893348768790941153716600863),(1434,15101247670),(1436,127008090284215),(1437,119303521828896),(1438,14362878134),(1453,129207314809039),(1458,113810125045910),(1459,118761685901462),(1468,436897547668422673),(1485,711654512695975969),(1489,118761685827751),(1491,864795044317855900),(1501,100615985512590),(1519,563012083009536042),(1520,8855495625550381531290),(1522,15503999119),(1525,94017841135663),(1528,127007553347743),(1533,355810211233259542),(1534,2914833287466285522969),(1537,10671562897),(1541,119861130215514),(1545,7600923336362504347663),(1568,127007083249801),(1572,102816753819818),(1582,7600567523956274872380),(1595,563003285641371677),(1605,1008911880251736097),(1611,1117015867252736089),(1615,7600878300365559554063),(1617,1117024664621359272),(1621,9150593986731289804832),(1623,132501755133982),(1630,37783396411922195417620512),(1633,1058472916629209118),(1634,129204831371294),(1639,8855364996965891448886),(1644,14430126223),(1655,12349530255),(1664,127008761258153),(1666,8043428996612623147089),(1667,968375087236792473),(1674,124806650757288),(1681,990912328102273181),(1682,4612194984015327404061),(1699,118209849516198),(1700,126454440845342),(1701,126456052301854),(1703,1040418382992457758),(1705,4464621008333423632416),(1723,9150620988537844391975),(1727,292766415130460189),(1730,16644882625),(1733,355810761995763743),(1738,680086977596620831),(1739,864776896872423488),(1741,463918595744325646),(1754,981863890114289680),(1763,8855139752660340957216),(1775,128658095661223),(1776,8855364983771751915550),(1782,136354878177310),(1786,3948040130970779901981),(1789,15436529779),(1790,9150639005135377129515),(1791,136354073067610),(1792,4612194984015663063088),(1794,16644489340),(1795,136354878718048),(1798,128658296430698),(1803,136353804828750),(1804,981871590654828571),(1808,136355549462640),(1809,126456052252696),(1821,1116978477548707933),(1822,127007485730897),(1823,927827291655610446),(1833,136353804419100),(1837,136355548889175),(1838,136355549724784),(1844,4612194984015662800913),(1852,136354878406714),(1860,136355548913776),(1861,131956831314032),(1875,136355146809450),(1885,87971601793177),(1887,594281949061138196001941061658),(1892,10671570977),(1893,126456722620471),(1894,126456723587136),(1901,8265069192107898028065),(1916,3947959051882494025745),(1917,136354878455872)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2574519 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19ba00dc2390009 0x1b7c378801b008a 0x9c01280fd000e 0x9c0128005195e) (w 0x1161618d7e8037 0x1acc36d86d90036 0x6e01380250022 0xbbc06b86c71c31)) (q (w 0x22fc6a780ab03b2 0xbc36b86f10b7e 0x1b6436d86b3060e 0x3f40228027004a) (w 0x1b6400886b30036 0x1e401380250db6 0x142fe8027004a 0x440dd86e70023))) (q (q (w 0xddc008401b9232 0x4d452882ce804b 0x142fe801a808b 0x11e0dd80108037) (w 0x3ac42f80b10d8d 0x126008801b008e 0x2c420f8af712a9 0x3bec73c885f04e6)) (q (w 0x11c00d80270092 0x8400840498022 0x4400d813a8043 0x1fcc65e87ba8097) (w 0x2b6c40240558b82 0x9c77d80550d1a 0x217c02584371cf2 0x18602380110092)))) (q (q (q (w 0x9cc02a80b51079 0x217c0588e0700c2 0x9c0248efb1cf2 0x143018011008e) (w 0x1560a480108093 0x12411c8b790d19 0x75c6fe4061800a 0x18458b868d130e)) (q (w 0x22cc0758aab192e 0x170c3ba80071c2e 0x6c0de80270056 0x4402380050092) (w 0x300c64b89de80c3 0x7bc6fe898703f2 0x1dd403080551ca6 0x22cc70b88a10b86))) (q (q (w 0x1c01381bd0056 0x11c00280490036 0x222c45e40558022 0x12c0f982af1142) (w 0x14024801b06c6 0x62433b404b808e 0x1d8c3b487670eee 0x1540108007004e)) (q (w 0x2c42794061808e 0x22cc56d88bc80db 0x94203ac8a103f2 0x1d243ce879f0612) (w 0x62433a4079800e 0x1a3a03ec74d0ebe 0x36d2043c7f91df2 0x1a32050c8991df2))))) (q (q (q (q (w 0xc24050827715b6 0x1e603c807d010e 0x1e443408ef90f95 0x1d403680790e9e) (w 0x1c010804b00c2 0x4402380490036 0x1e002860300aa 0x300c0bb401b804a)) (q (w 0x44013801b02a2 0x460028603000e 0x15c013802100b5 0x1c01780630022) (w 0x142fe80050c06 0xcfa003c2e7000b 0x78a008c00509fe 0xc5468a81f5034a))) (q (q (w 0x1419f81cf00e2 0x365c4968a1a8037 0x79c07680151916 0x1dc43b4851b019a) (w 0x140e780110036 0x541948608802b 0x4413f872e802b 0x7ec1a24011800a)) (q (w 0x13fc44f897d05ea 0x73c00a8011067e 0x4f401f4011800a 0x1200ac0051736) (w 0x99c002401b9326 0x9618d80048043 0x12013c1e50009 0x3b4002402f839e)))) (q (q (q (w 0x11e0778004807f 0x12024c2f70009 0xbe4002404b81d2 0x16e17e800480ab) (w 0x12030c2fb0009 0x9a4002406385fe 0x1c6041800480db 0x1203ac2f30009)) (q (w 0x1a440024079863a 0x20e12d800480fb 0x12043c21f0009 0x1f0400240a197c2) (w 0x33611f8004816b 0x1206ac2450009 0x24440024085810a 0x38e624800481bb))) (q (q (w 0x12072c8130009 0x21f400240e78d4a 0x3ae44f800481d3 0x12076c8b90009) (w 0x232400240ef84b2 0x3f6467800481eb 0x12087c8d90009 0xa7c002411191de)) (q (w 0x4ee4ae80048257 0x1209ec9710009 0x2984002414585b2 0x52e39280048293) (w 0x120a7cd230009 0x9b4002415592fa 0x576181800482af 0x120b0c75b0009)))))) (q (q (q (q (q (w 0x260c002416584a6 0x5c6150800482db 0x12003c0070065 0x262400240338502) (w 0x5ee2f2800482f3 0x120c0c3d70009 0xc840024189931a 0x6962198004833f)) (q (w 0x120d5c6510009 0x113c00241b78536 0x6f64d380048377 0x120e3c87b0009) (w 0x110400241cf8402 0x75e203800483a3 0x120ecc3410009 0xfdc00241dd87d2))) (q (q (w 0x7961a6800483bf 0x120f6c3610009 0x1a400241ef94f6 0x1ee03d800480d3) (w 0x120fac2350009 0x20400241f78d6a 0x7f61a280048103 0x120ffc3470009)) (q (w 0x3ec00240d381a6 0x5360a6800481f7 0x66a002c03d0009 0xf60f78085041e) (w 0x2163fb8bdf1009 0x806435832b0e5d 0x1262ab804901a1 0x1cba102c2030675)))) (q (q (q (w 0x4427e82010092 0x255c0f340499bf6 0x1246fd841f137a 0xc39740498e5e) (w 0x77c02f81ca8403 0x1b42ab885e8397 0x4402484fd1232 0xb540d1818083bf)) (q (w 0x83e03881fc8347 0x1ea2109c04903be 0x1a1210ac04908fe 0x6bc08282af046e) (w 0x39c2e3876d05e2 0x5943cd82150312 0x1240ef82130346 0x6bc0db821a820b))) (q (q (w 0x3ac47c832703f6 0x68c1098161020a 0x1e6c00884fd03be 0x173402b40118092) (w 0x1243cd8011006a 0x12643585fd0023 0x38c0f281af0545 0x1bc0738055064e)) (q (w 0xbc15e81610476 0x17f448c40558f36 0x15427e813b0022 0x4600880490bfa) (w 0x2143ce835b0fed 0x794144872e8093 0x65c10589fc80ab 0x13f439786c30512))))) (q (q (q (q (w 0x1564358dfb00aa 0x1fac2d98a4103b5 0x1624100801100aa 0x2160e5805586ca) (w 0x33600884ff019a 0x3340aa80fb01e5 0x33602a8011005e 0x1b4071c47f03b9)) (q (w 0x4406684fd1232 0x25bc3f940cd80aa 0x5942e3891b0f76 0x17f402a80850022) (w 0xc3d44085819a 0x4140428998820b 0xbc07d84b8810b 0x4162fe81650066))) (q (q (w 0x35c18088f71d7d 0x83c0aa80eb01f6 0x41427e807d082a 0x17f401983c30022) (w 0x1f602a80cd010a 0x5a406b83010709 0x57407580fb029a 0x38a066c06d005e)) (q (w 0x1f43da80cd09fa 0x154042806d0022 0x4412087ac8023 0x1543cd808500da) (w 0x44034885e8023 0x44034872e80ab 0x9403c819a80fb 0x21603487a880f3)))) (q (q (q (w 0x3ac0cd81fb0475 0x93410782cb010a 0x4402a807d0346 0x15618983328023) (w 0x1ca400086b70e86 0x4844e6858680fb 0x3362008010810b 0x38e066800b0021)) (q (w 0x39e101820701cd 0x13f406689190275 0x4600885ff01c6 0x16e46ff40cd850e) (w 0x3a9c45180d10ac2 0x5744348e211c0a 0x18c0ea80cd077a 0xdc40e0824e81c7))) (q (q (w 0xef40a288690a6a 0x3ae071801100ea 0x6cc0f141058036 0x3ac02d81fb02ab) (w 0x3c0e0415d8022 0x5740cd803d0442 0x4408280e30042 0x140417640e381d6)) (q (w 0x6c017801101c6 0x38c1b3801081d7 0x90c007821c820b 0x414068886882bb) (w 0xd5a0b0c0eb005e 0x16142c5803b0782 0x6cc17183750a6e 0x9414585a50836))))))) (q (q (q (q (q (q (w 0x66a0b2c0710022 0x4405e816502ba 0x3ac030807101c6 0x584434802f074e) (w 0x5740a24061820a 0x3ac030801100ea 0xcbc0aa406181c6 0x44071806103de)) (q (w 0x441b380cc80c3 0xb8c12f8ca280eb 0x444348825137a 0x13c454a40cd877a) (w 0x1d401781d50192 0x21a064c0cd0022 0xbb44de82e30b1a 0x441de80c910d2))) (q (q (w 0x10409088c0819b 0xbb4171858d010e 0x44064806101ae 0xdd404284d481c7) (w 0x1d403080d70366 0x33400880c90c06 0xa72030c0e30056 0x640b48607002a)) (q (w 0x21c203ac03f002b 0x324302860306ea 0x18600880610366 0x782064c3190021) (w 0x79c00780cd8b1a 0x2fa071c23b0366 0x79c0078527095a 0x4403081b30476)))) (q (q (q (w 0x2fc0718010817f 0x4ac677406180c2 0xbc0f1805b03f6 0x6c4016850101aa) (w 0xcd205fc01100c2 0xaac00582af10e2 0x88c07380bf02e2 0x140401781e303da)) (q (w 0xb40d881f30f36 0x22005c01100c2 0x6c407680dd036e 0x1d408f88be805b) (w 0x9ec2a2834f0842 0x6ec00481bd0a4e 0x11fc01680d7036e 0x1b404180ed011e))) (q (q (w 0x4403081b10016 0x2ec00981d08017 0xbc03885010a46 0x4e00880610362) (w 0x1bc18f812b0549 0x6c400981e3033e 0x4e00880610016 0x20c0dd80cd049d)) (q (w 0x1840d8800b0026 0x2c54396400b8022 0x178a009c73d0e66 0xbc280801105ba) (w 0x1b9417586ea805b 0xbe37686f3158e 0x95413781fb02ad 0x14400780890c02))))) (q (q (q (q (w 0xb40d981e703c6 0x302a016c0110016 0x1cca003c8ab000e 0xbc030c5d10392) (w 0x8141b8802b139e 0x1c40cd808906de 0x20400586010bfe 0x3452017c011005a)) (q (w 0x2f940f1808903f6 0x16c01e81b3001e 0xf6008800b005e 0x612037c02f0191) (w 0x17ac413802b010a 0x3c02881e10a56 0xbc03781b303ce 0x2c2ff803d01ae))) (q (q (w 0x404008802d0102 0x1e003802a805f 0x65c00b806b04dd 0xdbc02f834b11f6) (w 0x29b434e40178366 0x23dc2dd8b150f1e 0x1b8c4d086de807b 0x23dc009803d1a9e)) (q (w 0x14171862901a2 0x5a40a283010102 0x4c19988a48027 0xaa009c1450602) (w 0x7842f5882700c2 0x89c192800f158e 0x5c0098223010e 0x17fc0f780d303aa)))) (q (q (q (w 0x13c400881910c02 0x2c01780fd016a 0x214c1e04013805a 0x14ac29d8357006e) (w 0x14171841b017a 0x89c11183a70016 0x9bc16f403d8022 0x1c171803d0bd6)) (q (w 0x5c0ca8575007e 0xbc07e80810026 0xb4008800b0c02 0x22ac02a88a4807b) (w 0x310407f838e80a3 0xf041ab853b06d2 0x88c113840f0076 0x107425284a300a2))) (q (q (w 0xf40b480f3083e 0x17fc00981b3002e 0x6542ba80fd0c02 0xb4040800b005e) (w 0x9414640138022 0x16dc00980150f5a 0x17fc300802f0042 0x2c2fe800b005a)) (q (w 0x3c0eb86be8027 0x2c0c082cb0012 0x2600880130362 0x2403482c50055) (w 0x354c004c00903b2 0x35dc6c5879c8017 0x49c089400b8016 0x4e5fd80088023)))))) (q (q (q (q (q (w 0x1ada00ac5fd0de1 0x12fc1c884af029e 0x1cca00bc99d162a 0x1d0c00b802580fa) (w 0x92016c729045e 0x8bc016873112de 0xef2012c7430e52 0x1cb439e80250c02)) (q (w 0x1cb2012c27d0012 0x327c0124017802e 0x37ec09b85cb0012 0x1da012c5cb0506) (w 0x6d40598b390712 0x11bc0478358805b 0xbe1f18bfb15ea 0x178c0da81d700ed))) (q (q (w 0xee012879b0c12 0x215415789d50301 0x1c442ff802c807b 0xb6012803b0bfe) (w 0x1dc43b1802f0ed1 0x160440083a08077 0x58c01380a10762 0x13fc0bd81f703fa)) (q (w 0xb448c8025005a 0x19aa028c02d0f52 0xbe3b18769005e 0x158c0df837b0399) (w 0x137c49985830856 0x1f441f1885509c2 0x8bc2df87f70fc6 0x1da202ac3950a22)))) (q (q (q (w 0xf202fc79b01b2 0x215201ec22f009a 0x186117833301c2 0x1eca01ec03d00bd) (w 0x17243d587a31c02 0x1e6c01e866b045e 0x1d8c0308796807b 0x144437c879f0f36)) (q (w 0x9401e80090baa 0x19aa01ec0510012 0x1843f9403b8076 0xec70685c70dfe) (w 0x943cd85d5007a 0xba01dc0510012 0xec48c879b00aa 0xbe0288009004a))) (q (q (w 0x1934231801f0d55 0x7e3e687db09da 0xee3cd83310ee1 0x193400f80ab0d55) (w 0x1f3403287db09da 0x7c540803a803f 0x8a43ff87010fb6 0x1e64004879b0ee2)) (q (w 0x2ac28e845e8077 0x1aaa01ec48906aa 0xabc0c0803d0152 0x2411282290076) (w 0x1ffc3cc87010fb6 0xee3e6879b0ee2 0x2401d8031003d 0x3a2c3ff87990e02))))) (q (q (q (q (w 0x9401782c71d12 0x23d2017c5ff003f 0xc6012802f0f36 0x1fdc38280611009) (w 0x2428880310b7e 0xbc48c802f00a2 0xbc2ff8e88805f 0x24dc379401f803e)) (q (w 0x14437586e51bc2 0x1bb4012879b0db6 0x208c2ff8009003e 0xbe2fe801f803e) (w 0x1f4471d81a90679 0xc438f84dc8063 0x24026812101ae 0x5042df87d10e22))) (q (q (w 0x180c012802f0e22 0xbc1ca401f803e 0x7e0178919003e 0x7e00f802f1045) (w 0x11c2017c0250046 0x7c09c87110022 0x922008c025005e 0xbc00f80110a02)) (q (w 0x32aa008c02f1232 0x1c4440c870b08c6 0x9412386030b7e 0x246400f8011005e) (w 0x17f44114011805e 0x44039802d0022 0x14c01c40118756 0x961b880c4803f)))) (q (q (q (w 0x11c1b880af0189 0xbe1c58010805b 0x149a018c4bf1a49 0x6d45dd800f03ae) (w 0x7c201cc02f0022 0x1ea474587c907c6 0x442e380391236 0x1bdc3d14039805e)) (q (w 0x172400880ad004a 0x3a2c58a87c88077 0x23dc2e3803b1236 0xbc01c80470096) (w 0x155400d402f8022 0x1741ed85290a02 0xbc008836f1286 0x2bc494401b9bf6))) (q (q (w 0x6c023802f0bc6 0xeac01780230022 0x46a011c3bd0037 0x16fc1ca87d107c6) (w 0x2b45b287110162 0x8c00d80111d12 0x11c0128918805f 0xbc0118711015a)) (q (w 0x6e1d5801b0022 0x2462011c3bd0bfa 0x31c26883570aa6 0x3466c88270832) (w 0x2c443c812d19de 0x8c00d80110bfa 0x9600d85fd0e22 0x4cc00780c50e21)))))))) (q (q (q (q (q (q (q (w 0x442fe8025015a 0x16a011c0230036 0xb42f1402583d6 0x6c2fe802d9232) (w 0x17fc00dc0110046 0x4cc18b83bc8047 0x178c00d8011015e 0x3144a6850c805f)) (q (w 0x44099801b104e 0x2b4099800f0e22 0x4400d802f0bfe 0x25ac5d38024801f) (w 0x340fa8d47055a 0x3c38880ad0266 0x44004802f0bfe 0x5ac75d400d8036))) (q (q (w 0x42400d8011001a 0x34011802c801b 0xabc6e3400d8022 0x1ca45fe8762801f) (w 0x6e34d86db0023 0x71a011c8550b4d 0x21540044025855e 0x23c06b81a4805b)) (q (w 0xcc0048bfb0242 0xcc004804d001a 0x157434d402f801a 0xaa01cc7690ec6) (w 0xad439640238046 0x8c009803b8d3a 0xac66180090072 0x1eb4006856b012e)))) (q (q (q (w 0x82400440238bfa 0x15ac01188688073 0x4c0814023801a 0x3466180090072) (w 0x1a5433081ac8073 0x4fc01f84c500f6 0xd2427d81350032 0x180c01c403d801a)) (q (w 0x8c2ff82b9007a 0x8e006856b012e 0x1eb400488550035 0xc2a01ec00d000a) (w 0xa4c2c48739199e 0x34002822f009a 0x1b5a01dc03b0012 0x3b3401d8693056a))) (q (q (w 0x8c1b28023007a 0x2201dc0230e5e 0x23f435b401b8036 0xf619187430002) (w 0x16cc004804d0246 0x3314011803b0036 0x1442ff8aa880a3 0x8c100803b0036)) (q (w 0x13ec08881c68047 0x6ec230403b801a 0x8c01786da80a3 0x14202dc7ad00ab) (w 0x17f44bf841f0166 0x146006802d0dda 0x21542e180150dd9 0x215400240158012))))) (q (q (q (q (w 0x5402886e080bb 0x1eb402d802f004a 0x1bb200ac023001a 0xbc0c98603005a) (w 0x96011801500aa 0x54012800309d5 0x6a00ac0230076 0x327c091401b8f5a)) (q (w 0x16c43c840238ba2 0x1ccc6678946804b 0x8bc4af873b0e86 0xb6004800d000a) (w 0x1342e288870d5d 0x1d0453c873080a3 0x3814028869703a6 0x3401685fd119a))) (q (q (w 0x29dc002402d8012 0x6c3d6800d0012 0x228c2fe872d0d3a 0x6c3d68015005a) (w 0xac04b8022805b 0x1eb4004802d0047 0x15945108004805b 0x17f4028c00d0012)) (q (w 0x1b7c00a88c10de6 0x229c016801b0dca 0xc8c009401b805a 0xb610b80088027) (w 0x1cc2008c0110011 0x1d0c0e98001021a 0xb6006802d0e76 0x4401685ff1145)))) (q (q (q (w 0x8c00d80150736 0x188a008c1010012 0x1b5c349800914ee 0x4436d86d70182) (w 0x1eb401780118036 0x3402880328037 0x340a686e50bfa 0xb609e8dec8047)) (q (w 0x1bb2011c00d0046 0x22fc2fe85651442 0x6c36d86e50046 0xcc00a8009029a) (w 0xb200ac00d0022 0x34001802f0bfe 0x5200dc0150022 0x170c00e40158bfe))) (q (q (w 0x4400a802f00ae 0x4400a88be8023 0x342b540118036 0x11c05786c6802b) (w 0x11c45486788037 0x143bb84050006 0x17f40018763001a 0x3400d89a2803b)) (q (w 0x743ba84750006 0x763b4869b0022 0x3b22011c4290d35 0x54a016c1770096) (w 0x4401680230bfa 0x8e3b4801d0056 0x232c2ff801d1149 0x11c05681a4803b)))))) (q (q (q (q (q (w 0x5dc4d14051801a 0x14405681a50096 0x11d4006801d0022 0x1a6c3b480230eea) (w 0x6740b780ce8047 0x2b4041865d0262 0x1b43b180090c06 0x4400e8023001a)) (q (w 0x4cc5f58062803b 0xefc08c40238012 0xe0401382190306 0x167c010808b0142) (w 0xfc409685d70046 0x2400e8005045e 0x34008801b017a 0x23dc58a85888047))) (q (q (w 0xc05780230096 0x4400d8015000a 0x141178025001a 0x8e0068009003a) (w 0x9c1ab8d010335 0x28405a8695073a 0x9600684fb0216 0x1cca028c15b02b1)) (q (w 0x1cba02ac6a314ee 0x440118047004a 0x66c29e881e80b7 0xe5c27d80b5004e) (w 0x16c397805f89f6 0x172011c00d0046 0x2400e800d0006 0x176011805b8572)))) (q (q (q (w 0x14400488551cb5 0x8c15c801d119a 0x2152011c05d0056 0x2a0419b40518006) (w 0x1bd439a87430ba6 0x111400482b5057e 0x17600680050006 0x17435886630d51)) (q (w 0x142ea800900a2 0x2402a8511001a 0x8c00680050006 0x140018af9003a) (w 0x8e004801d001a 0x49402882b51c45 0x7400880050046 0x1a5a011c00d0012))) (q (q (w 0xb3438984510ba2 0xac008802d075e 0x21a402d80238046 0x492011c5fd0046) (w 0x8c016c11d02be 0x57a011c5ff0022 0x4940118011023a 0x12c00740238022)) (q (w 0x1b400481a5054e 0x4400e8023001a 0x3e0118011015a 0x1460118011008a) (w 0x69402588fd02d1 0x1b408e80b10cb2 0x17f442f800d029a 0x17a45d140558076))))) (q (q (q (q (w 0x377c0dd80e9100e 0x1b40588083054e 0x31dc459405b801a 0x16c006814d02d2) (w 0x7544c381f880bb 0x325c02e80fb162e 0x4402a805b0bfa 0x1440048033003a)) (q (w 0x44022800d0046 0x4c200ec6030046 0x4d400680ad036e 0x44011801d001e) (w 0x1da404980f8801f 0xcc36d869b0e52 0x2064231836b0786 0xae4004800510aa))) (q (q (w 0x3400783c30066 0xf0c0198ecc8023 0x1a8a00ec00d001e 0x834046878d146e) (w 0x104006883902fe 0x133440c8463076e 0x5fc10683c30066 0x2064231800d1072)) (q (w 0x1a4c53b86d68047 0x140208ae70046 0xf0c0198009076e 0xa42011c00d001e) (w 0x38f449b404589f6 0x1d0c15b84d30ce6 0x1a5c39e87330e76 0x1141e1803307a2)))) (q (q (q (w 0x8c4528009001a 0x3400783c30066 0x1d0c06186b680a3 0x14202ac73d0002) (w 0xcc01180070bfe 0x17f4006800f0786 0xf542ee88408047 0x16041b689bd0732)) (q (w 0x1cbc006841f13fa 0x3400783c30066 0x8c00e40518046 0x63c20d89fc803b) (w 0x1a1402dc7170b02 0x173c3c686550082 0xf0c0198e230012 0x10402d405d801a))) (q (q (w 0x2432a81230ce6 0x17400683c30066 0x2dc4eb827880b7 0x76c711809310aa) (w 0xf0c019805b1322 0x34002800f00a2 0x33140048023003a 0x3400783c30066)) (q (w 0x17653b800880b7 0x63425a807f0245 0xafc15d83110e66 0x8bc19a833300fa) (w 0x18639a86f50012 0xafc15d81870131 0x1ce4030809110aa 0x2b242b0805d0e6a))))))) (q (q (q (q (q (q (w 0xcc2fd81db1c46 0x24006800f0786 0x1cbc002805b1a96 0x3c1e18033003a) (w 0x17f40288023001a 0xf0c01988cb003b 0x66a011c00d001e 0x1b042728021038a)) (q (w 0x1f42010c36f09ee 0x21a413880590332 0x14600683c30066 0x7400882330685) (w 0x210c1ec4011801e 0x1714357868d07fe 0xffc11983d880b3 0x195400880590ce6))) (q (q (w 0x21a400489c50046 0x7400683c30066 0xf424b4011801e 0x23c4d688830836) (w 0x10e440c80510022 0xcc00e82b910d2 0x3c00680230786 0xf0c019801d1182)) (q (w 0x2242008c00d001e 0x444354023801a 0x3c1e18033003a 0x2cd43d64011801a) (w 0xf0c01980110006 0xf42008c00d001e 0xcc008812506a6 0x76006800f0786)))) (q (q (q (w 0x341e180330059 0x760078011003a 0x3b2c7118a770fd5 0xcc00485fd024a) (w 0x74008800f0786 0xcc00e886b001a 0x46007800d0786 0x341e180330201)) (q (w 0x1e72007c00f0022 0x2fec396401197f6 0x15ac04b80110b8a 0x3400486011986) (w 0x3a008c00f0f36 0xf6435801d8c02 0x46008800f0f36 0x344b780b90d41))) (q (q (w 0x69a02cc009009a 0x242ae802b03a6 0x164351405b801a 0x18140028bfd0d62) (w 0x27c004800f001a 0x1e6c4518009009a 0x4a02cc01d001e 0x164451800f0f36)) (q (w 0x4e007801d0f36 0x2a0c39881d3164d 0x16c39980010d6e 0x1a5c3a1873b0e7a) (w 0x443cd80130e5a 0x3400786050012 0x74007879b1182 0x18641c383d88023))))) (q (q (q (q (w 0x13ec1b78be50d82 0x4e00686010c0a 0x381402889d71bfd 0x14440d0879b05d2) (w 0x3c00886070c02 0x3c300879b1182 0x46007879b007a 0x4408e801d02bd)) (q (w 0x404007801106f2 0x3c2007c00f0f36 0x2fec3134011801a 0x2c5200ec0090072) (w 0x2201cc7631b2e 0x327c00b403d8b46 0x5e39987430e7a 0x146006885b001d))) (q (q (w 0x5a02ccbfb0ec5 0x330c01280d7139a 0x1440158009001a 0x146028872e802f) (w 0x1cba00bc609002e 0x5c0068023008a 0x8e00a8868802f 0x17f443580170bfa)) (q (w 0x29240074017802e 0x182402dc00d00da 0x16440f4802880bb 0x3d457d834f0a86) (w 0x43c2ad81fb094a 0x34540e780270ada 0x4ec15782c9034a 0xec0e380a709f2)))) (q (q (q (w 0x3400b805d0bfa 0x257c2d94017801e 0x3400280091d96 0x1ce466782d08053) (w 0x16240148729193e 0x352c004800d000a 0x5c00a80068053 0x18638b838280bb)) (q (w 0x48c0208043112a 0x10e004872f001e 0x24021829510a9 0x1844c740438fd6) (w 0x2400781230082 0x1840478b6680c3 0x12240148ecd0086 0x331402e800f0e5e))) (q (q (w 0x7604e801c8053 0x2a011c0290045 0x8c435400b845e 0xbc6f640238052) (w 0x8c014c03b00b6 0x13ca021c5fd0047 0x2443488a31b2a 0x8202ec00d0086)) (q (w 0x13ec0d5805d0826 0x21ac0118017001a 0xbc00bccc50086 0x5c2fe803b1bda) (w 0x862ff80178046 0x2e004800b0079 0x24394809d00b1 0x180c02280150056)))))) (q (q (q (q (q (w 0x72011c00d002e 0x11401180550042 0x2400a802b0c06 0x212a00ac017001a) (w 0x27c00ec00f001a 0x2400b8c130e52 0xee20e8a6e8047 0x146c01186490a12)) (q (w 0x2a011c017001a 0x30c54b400b8c06 0x2c3a180010d6e 0x14245ad40018012) (w 0x7401580010076 0x5c00680150046 0xd2443540018042 0x5c00680210002))) (q (q (w 0x404000c029198a 0x56053800e8017 0x20c15382850385 0x1b407d8027002a) (w 0x64005800f001a 0x1dc2000c00d0002 0xf1c452400b8072 0x2e2fe800f0016)) (q (w 0xfc00685510cf1 0x1da400588a5002b 0x17bc004400b9d9a 0x271c71f8c5c802f) (w 0x107c00280170f2e 0xf44007800d078e 0xac1e38790802f 0x1f3411782cd0e42)))) (q (q (q (w 0x17f40078009002e 0x5c00a83d0802f 0x2e000800b00a2 0x240208067131d) (w 0x1cb4091800f001a 0x2401886b717f6 0xf7443a8cce802b 0x54225893709a6)) (q (w 0x2439d873d0e86 0x17f400681d30056 0x3406f40158e52 0x40058733002a) (w 0x561d1800e8017 0x291200bc00b000e 0x3c0b981230082 0x50c3e3871d006e))) (q (q (w 0x173c01885b30d92 0x162413581db0e42 0x14361822f0bf6 0x3b34004800d001e) (w 0x2c00b800709fa 0x1c7409140178002 0x5e2fe8016803b 0x288400383c70e59)) (q (w 0x3c39e87430ac2 0x24000873b0e52 0x1fc10840078bfa 0xc3c188852f031a) (w 0x12d42b0860d0afe 0x1bd439e822f0e86 0x1ce400487310e6a 0x1ccc39d80070bfa))))) (q (q (q (q (w 0x400580170e52 0xf1c51086de800f 0x1bb43798565114e 0x1b9436d8009001e) (w 0x35242fe8001000e 0x72003c0070dae 0x257c11788a305c2 0x32a005c8691c42)) (q (w 0x19cc434800f00a6 0x5e0dc8ccf07da 0x24007800b1195 0x1d0400b873c8017) (w 0x2400587290e66 0x62c0be400b800e 0x24451804d17f6 0x13a200bc00d000e))) (q (q (w 0x3400b881902fe 0x3dc0038869001e 0x13a200bc007001a 0x10245608639012a) (w 0x1a3406b8bfb011e 0x1a2c09082230da2 0x13439083931bea 0x1714007800d0012)) (q (w 0x296c40c401d896a 0x12d400e88a30043 0x23347538dff1c0a 0x3400383d31196) (w 0x21a400080170016 0x13a4408401d800e 0x35c0b98117006e 0x1cb434581210ce6)))) (q (q (q (w 0x8f40078009193e 0x21a4398800d07a6 0x177c18083130d6e 0x1d043a18731096a) (w 0x7439487330e76 0x1c000800b002e 0x1c460800710d6 0x22fa005c02f000f)) (q (w 0x2c02d8ded027a 0x404003c00d000e 0x5e416980ee8017 0xd200bc00f001a) (w 0x170c2e681290bea 0x2c0038057001e 0x2042005c5ff000f 0x76434800f0906))) (q (q (w 0x21aa011c00b000e 0xbc005c0230016 0xfc03c816c8047 0x39742e18048804f) (w 0x3ec00b81d5004e 0x8c00180570032 0x1c2ff83c30c06 0x3400580330002)) (q (w 0x415880228003 0x392000c0070bfe 0x341c56980830a3e 0x1b400784830156) (w 0x17fc45f85ff001a 0x37b400080070016 0x600385ff0002 0x1e2fe80470049))))))))) (q (q (q (q (w 0x27dc5f888f103fd 0x1c008805f02ce 0x4007800d09f6 0x39a46018676800f) (w 0x1da43b787710eee 0x2e000800f0012 0x22aa008cc03001d 0x442e88703028e)) (q (w 0x8bc00a802b059a 0x2400380010016 0x1cf400283d0800f 0x104a003c00d000e) (w 0x1c465400b8776 0x1d0466781b8802b 0x1024005815f119a 0x3400480a5000a))) (q (q (w 0x1c000811d001e 0x1e003801510d2 0x400385fd0059 0x5246018150800f) (w 0x40078007026a 0x260088000800f 0x6c47b84df0b11 0x34000800f0296)) (q (w 0x244e7872f000e 0x41c000400b800e 0x2e003872f0016 0x273c6cd804b025d) (w 0x2408a81511db6 0x2c09a8057065a 0xd940038001001e 0x262ff8007800e)))) (q (q (q (w 0x2400e400b90d6 0x217a003c00b000e 0x6d429680c715a6 0xa9c16d81b70376) (w 0x1c03680a30106 0x6007800d0002 0x107c56f40078c02 0x21a2004c00f001a)) (q (w 0x43cd8009000e 0x1c6c280008013 0x2004c0090017 0x118c28740118c0a) (w 0x1e6c00780051022 0x1c06d800d0002 0x400382e90012 0x1c000879b10d6))) (q (q (w 0x43cd80110136 0x340274009800e 0x2007c009001e 0x1e003800f02ea) (w 0x40048013003d 0x2cea007c00b000e 0x3400288191a0a 0x43cd88690012)) (q (w 0x140108008800b 0xba4000879b10d2 0x1c0008601001e 0xc59e40058016) (w 0x1814000879b000a 0x86070002 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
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
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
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
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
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
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h59 h67 h95 h126 h128 h136
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u206 := (R u136 Z3392 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u181 := (R Z3808 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u2 := Z3893
  have u66 := Z3894
  have u140 := (R Z3436 u212 212)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2574519 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),Z4165,(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,(R u82 Z1119 82),Z2052,(R u128 (R u127 Z3297 127) 128)⟩,⟨(R u1 Z423 1),(R u82 Z1323 82),Z2255,Z3909⟩,⟨Z703,Z1500,(R (R Z2539 u81 81) u97 97),Z4009⟩,⟨Z828,(R u98 Z1828 98),(R (R (R Z2883 u55 55) u64 64) u184 184),Z4091⟩⟩,⟨⟨(R u67 Z175 67),(R (R Z1181 u95 95) u119 119),(R (R Z2112 u73 73) u97 97),Z3495⟩,⟨(R u67 Z543 67),Z1381,(R (R (R Z2302 u47 47) u61 61) u173 173),Z3930⟩,⟨(R (R (R Z748 u31 31) u47 47) u143 143),Z1540,(R (R Z2641 u119 119) u123 123),Z4031⟩,⟨(R Z941 u3 3),(R (R Z1900 u69 69) u97 97),(R (R Z2959 u123 123) u125 125),Z4114⟩⟩,⟨⟨Z300,Z1214,(R u98 Z2163 98),Z3665⟩,⟨Z605,Z1412,Z2356,Z3950⟩,⟨Z783,(R Z1653 u95 95),Z2696,Z4048⟩,⟨(R u82 Z997 82),Z1955,(R u63 (R u59 Z3023 59) 63),Z4130⟩⟩,⟨⟨Z346,Z1260,(R (R Z2222 u111 111) u123 123),Z3855⟩,⟨Z631,Z1440,(R (R (R Z2460 u47 47) u64 64) u176 176),Z3970⟩,⟨Z805,Z1778,Z2755,Z4065⟩,⟨Z1051,Z2016,(R u128 Z3108 128),Z4148⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z1129,Z2057,(R u128 (R Z3316 u126 126) 128)⟩,⟨Z498,(R u82 Z1331 82),Z2259,Z3914⟩,⟨Z713,Z1504,(R u98 (R u82 Z2577 82) 98),Z4018⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1839 98),(R u128 Z2900 128),Z4099⟩⟩,⟨⟨(R Z193 u66 66),Z1187,(R u34 Z2122 34),Z3521⟩,⟨(R u67 Z547 67),(R Z1391 u123 123),(R (R Z2325 u111 111) u125 125),Z3935⟩,⟨(R Z771 u95 95),Z1606,(R (R Z2646 u119 119) u123 123),Z4035⟩,⟨(R u67 Z951 67),Z1905,(R (R Z2964 u123 123) u125 125),Z4118⟩⟩,⟨⟨Z314,Z1222,(R u59 Z2178 59),Z3756⟩,⟨Z611,Z1423,Z2364,Z3955⟩,⟨Z787,(R u34 (R u1 Z1669 1) 34),(R (R (R Z2721 u55 55) u61 61) u181 181),Z4053⟩,⟨(R u82 Z1008 82),(R (R (R Z1982 u47 47) u55 55) u167 167),(R u63 (R u59 Z3030 59) 63),Z4135⟩⟩,⟨⟨Z396,Z1274,Z2229,Z3868⟩,⟨Z647,Z1455,(R u128 Z2478 128),Z3975⟩,⟨Z809,(R u67 Z1782 67),Z2768,Z4070⟩,⟨(R (R Z1070 u69 69) u81 81),Z2025,Z3113,(R Z4152 u126 126)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),(R (R (R Z1154 u31 31) u55 55) u151 151),Z2062,Z3325⟩,⟨Z513,(R u59 Z1345 59),Z2268,Z3918⟩,⟨Z718,Z1515,Z2594,Z4023⟩,⟨(R u82 Z907 82),Z1852,(R Z2908 u119 119),Z4105⟩⟩,⟨⟨(R u1 Z211 1),Z1192,(R u98 Z2148 98),Z3613⟩,⟨Z557,Z1395,Z2330,(R Z3939 u126 126)⟩,⟨(R (R Z775 u95 95) u111 111),(R (R (R Z1629 u31 31) u64 64) u160 160),Z2666,Z4040⟩,⟨Z961,(R u98 Z1937 98),Z2978,Z4122⟩⟩,⟨⟨(R u67 Z332 67),Z1230,(R (R Z2192 u47 47) u171 171),Z3774⟩,⟨Z615,Z1427,(R Z2378 u126 126),Z3959⟩,⟨Z791,(R u98 Z1737 98),Z2733,Z4057⟩,⟨(R u82 Z1012 82),Z1988,(R u63 (R u59 Z3037 59) 63),Z4139⟩⟩,⟨⟨Z401,Z1288,Z2240,Z3900⟩,⟨(R (R Z665 u69 69) u73 73),(R (R (R Z1473 u31 31) u61 61) u157 157),Z2488,Z3979⟩,⟨Z813,(R u67 Z1792 67),Z2795,Z4075⟩,⟨(R u18 Z1081 18),Z2040,Z3117,Z4156⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),(R (R Z1177 u95 95) u119 119),Z2091,Z3427⟩,⟨Z524,(R (R Z1362 u31 31) u155 155),Z2276,Z3924⟩,⟨Z722,Z1529,Z2623,Z4027⟩,⟨(R u82 Z914 82),Z1880,Z2946,Z4110⟩⟩,⟨⟨Z293,Z1210,(R u98 Z2157 98),Z3637⟩,⟨(R Z587 u140 140),Z1404,Z2339,Z3945⟩,⟨Z779,(R u128 Z1645 128),Z2680,Z4044⟩,⟨(R u18 Z972 18),(R u98 Z1944 98),Z3001,Z4126⟩⟩,⟨⟨Z336,Z1236,Z2211,Z3848⟩,⟨Z621,Z1432,Z2435,Z3965⟩,⟨Z795,Z1746,(R (R Z2748 u119 119) u125 125),Z4061⟩,⟨Z1038,(R (R Z2009 u111 111) u119 119),(R u59 Z3075 59),Z4144⟩⟩,⟨⟨Z405,(R u18 Z1306 18),Z2250,Z3904⟩,⟨Z698,(R (R Z1495 u95 95) u125 125),Z2513,Z3993⟩,⟨Z817,(R u34 Z1811 34),Z2859,Z4079⟩,⟨(R u82 Z1109 82),Z2044,(R (R (R Z3200 u61 61) u64 64) u190 190),(R Z4161 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),(R Z4166 u126 126),(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,(R u82 Z1120 82),Z2053,(R u128 (R u127 Z3298 127) 128)⟩,⟨(R u1 Z424 1),(R u82 Z1325 82),Z2256,Z3911⟩,⟨Z704,Z1501,(R u34 (R u18 Z2551 18) 34),Z4011⟩,⟨Z829,(R u98 Z1829 98),(R (R (R Z2884 u55 55) u64 64) u184 184),Z4093⟩⟩,⟨⟨(R u67 Z176 67),Z1182,(R (R Z2114 u73 73) u97 97),Z3496⟩,⟨Z544,(R Z1388 u95 95),Z2309,Z3931⟩,⟨(R (R (R Z749 u31 31) u47 47) u143 143),(R Z1548 u126 126),(R (R Z2642 u119 119) u123 123),Z4032⟩,⟨Z948,(R (R Z1901 u69 69) u97 97),(R (R Z2960 u123 123) u125 125),Z4115⟩⟩,⟨⟨Z308,Z1215,Z2166,Z3670⟩,⟨Z606,Z1413,Z2357,Z3951⟩,⟨Z784,(R u34 (R u1 Z1663 1) 34),Z2697,(R Z4049 u126 126)⟩,⟨(R u82 Z998 82),Z1958,(R u63 (R u59 Z3024 59) 63),Z4131⟩⟩,⟨⟨Z389,Z1262,Z2223,Z3856⟩,⟨Z632,Z1442,(R (R Z2461 u64 64) u176 176),Z3971⟩,⟨Z806,(R u67 Z1779 67),Z2756,Z4067⟩,⟨Z1053,Z2019,(R u128 Z3109 128),Z4149⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z1135,Z2058,Z3317⟩,⟨(R (R Z509 u66 66) u73 73),(R u82 Z1332 82),Z2262,Z3915⟩,⟨Z714,Z1507,(R u98 (R u82 Z2583 82) 98),Z4019⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1840 98),(R u128 Z2902 128),(R Z4101 u126 126)⟩⟩,⟨⟨(R u1 Z205 1),Z1189,(R u34 Z2128 34),Z3525⟩,⟨Z548,(R (R Z1392 u95 95) u123 123),(R (R Z2326 u111 111) u125 125),Z3936⟩,⟨(R Z772 u111 111),Z1617,Z2647,Z4036⟩,⟨Z952,(R u34 Z1910 34),Z2965,Z4119⟩⟩,⟨⟨Z315,Z1224,(R u59 Z2180 59),Z3765⟩,⟨Z612,Z1424,Z2368,Z3956⟩,⟨Z788,(R u34 (R Z1729 u2 2) 34),(R (R (R Z2722 u55 55) u61 61) u181 181),Z4054⟩,⟨(R u82 Z1009 82),(R (R (R Z1983 u47 47) u55 55) u167 167),(R u63 (R u59 Z3031 59) 63),Z4136⟩⟩,⟨⟨Z398,(R (R Z1282 u73 73) u81 81),Z2230,Z3895⟩,⟨Z648,(R (R (R Z1469 u31 31) u61 61) u157 157),(R u128 Z2480 128),Z3976⟩,⟨Z810,Z1789,Z2782,Z4072⟩,⟨(R (R Z1072 u69 69) u81 81),Z2028,(R u128 Z3114 128),Z4153⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),(R (R (R Z1155 u31 31) u55 55) u151 151),Z2063,Z3327⟩,⟨Z518,(R u59 Z1350 59),Z2269,Z3919⟩,⟨Z719,Z1516,(R u59 Z2596 59),Z4024⟩,⟨(R u82 Z909 82),Z1866,Z2912,Z4107⟩⟩,⟨⟨(R u1 Z212 1),Z1197,(R u98 Z2151 98),Z3632⟩,⟨(R u67 Z558 67),Z1399,Z2331,Z3940⟩,⟨(R (R Z776 u95 95) u111 111),(R (R (R Z1630 u31 31) u64 64) u160 160),Z2671,Z4041⟩,⟨(R u67 Z962 67),(R u98 Z1938 98),Z2989,(R Z4123 u126 126)⟩⟩,⟨⟨(R u67 Z333 67),Z1231,Z2198,Z3799⟩,⟨Z616,Z1428,(R Z2379 u126 126),(R Z3960 u126 126)⟩,⟨Z792,(R u98 Z1739 98),Z2736,Z4058⟩,⟨Z1021,(R (R Z2005 u111 111) u119 119),(R u59 Z3042 59),(R Z4140 u126 126)⟩⟩,⟨⟨Z402,(R u18 Z1290 18),Z2241,Z3901⟩,⟨(R (R Z666 u69 69) u73 73),Z1478,Z2499,(R Z3980 u126 126)⟩,⟨Z814,(R Z1793 u97 97),(R Z2800 u126 126),Z4076⟩,⟨(R u82 Z1103 82),Z2041,(R Z3121 u123 123),(R Z4157 u126 126)⟩⟩⟩,⟨⟨⟨(R u67 Z172 67),(R Z1178 u119 119),Z2093,Z3488⟩,⟨Z525,Z1369,(R (R (R Z2297 u47 47) u61 61) u173 173),Z3925⟩,⟨Z723,Z1532,Z2624,Z4028⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z1881,Z2947,Z4111⟩⟩,⟨⟨(R (R Z294 u66 66) u69 69),Z1211,(R u98 Z2158 98),Z3639⟩,⟨Z594,Z1406,Z2341,Z3946⟩,⟨Z780,(R u128 Z1650 128),Z2681,Z4045⟩,⟨(R u18 Z974 18),(R u98 Z1948 98),(R Z3016 u126 126),Z4127⟩⟩,⟨⟨(R u67 Z343 67),Z1247,(R (R Z2217 u111 111) u123 123),Z3849⟩,⟨Z622,Z1436,(R (R (R Z2456 u47 47) u64 64) u176 176),Z3966⟩,⟨Z796,Z1763,(R (R Z2750 u119 119) u125 125),Z4062⟩,⟨Z1039,(R (R Z2010 u111 111) u119 119),(R u59 Z3079 59),Z4145⟩⟩,⟨⟨(R u1 Z417 1),(R u82 Z1316 82),Z2252,Z3906⟩,⟨Z700,(R (R Z1496 u95 95) u125 125),Z2525,Z3995⟩,⟨Z818,(R u34 Z1813 34),Z2878,Z4081⟩,⟨(R u82 Z1113 82),Z2045,(R (R (R Z3201 u61 61) u64 64) u190 190),Z4162⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),(R Z4167 u126 126),(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,(R u82 Z1121 82),Z2055,(R u128 (R u127 Z3299 127) 128)⟩,⟨Z463,(R u82 Z1328 82),Z2257,Z3912⟩,⟨Z705,Z1502,(R u34 (R u18 Z2557 18) 34),Z4013⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1836 98),(R u128 Z2896 128),Z4095⟩⟩,⟨⟨Z184,Z1184,(R (R Z2115 u73 73) u97 97),Z3498⟩,⟨Z545,(R (R Z1389 u95 95) u123 123),Z2320,Z3933⟩,⟨Z751,(R Z1551 u126 126),(R Z2644 u123 123),(R Z4033 u126 126)⟩,⟨(R u67 Z949 67),(R (R Z1903 u69 69) u97 97),(R (R Z2961 u123 123) u125 125),Z4116⟩⟩,⟨⟨Z309,Z1216,Z2170,Z3706⟩,⟨Z607,Z1418,Z2359,Z3952⟩,⟨Z785,(R u34 (R u1 Z1666 1) 34),Z2699,Z4050⟩,⟨(R u82 Z1000 82),Z1962,(R u63 (R u59 Z3025 59) 63),(R Z4132 u126 126)⟩⟩,⟨⟨Z392,Z1265,Z2224,Z3857⟩,⟨Z633,Z1446,(R u128 Z2473 128),Z3972⟩,⟨Z807,Z1780,Z2762,Z4068⟩,⟨Z1058,Z2020,(R u128 Z3110 128),Z4150⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z126 65) 67),(R (R (R Z1151 u31 31) u55 55) u151 151),Z2059,Z3318⟩,⟨(R (R Z510 u66 66) u73 73),Z1337,Z2265,Z3916⟩,⟨Z715,Z1510,(R u98 (R u82 Z2586 82) 98),Z4020⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1841 98),(R u128 Z2903 128),Z4103⟩⟩,⟨⟨(R u1 Z206 1),Z1190,(R u34 Z2131 34),Z3560⟩,⟨(R u67 Z555 67),(R (R Z1393 u95 95) u123 123),(R (R Z2328 u111 111) u125 125),Z3937⟩,⟨(R (R Z773 u95 95) u111 111),Z1623,Z2652,Z4038⟩,⟨(R u67 Z953 67),(R u98 Z1932 98),Z2966,Z4120⟩⟩,⟨⟨Z320,Z1225,(R u59 Z2186 59),Z3767⟩,⟨Z613,Z1425,Z2370,Z3957⟩,⟨Z789,(R u98 Z1735 98),(R (R (R Z2724 u55 55) u61 61) u181 181),Z4055⟩,⟨(R u82 Z1010 82),(R (R (R Z1984 u47 47) u55 55) u167 167),(R u63 (R u59 Z3035 59) 63),Z4137⟩⟩,⟨⟨Z399,(R (R Z1285 u73 73) u81 81),Z2233,Z3896⟩,⟨Z654,(R (R (R Z1470 u31 31) u61 61) u157 157),(R u128 Z2481 128),Z3977⟩,⟨Z811,(R u67 Z1790 67),Z2783,Z4073⟩,⟨(R (R Z1074 u69 69) u81 81),Z2031,(R u128 Z3115 128),Z4154⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z1156,Z2064,Z3328⟩,⟨Z519,(R u59 Z1351 59),Z2270,Z3922⟩,⟨Z720,Z1527,(R u59 Z2603 59),Z4025⟩,⟨(R u82 Z910 82),Z1875,(R u59 Z2914 59),Z4108⟩⟩,⟨⟨Z287,Z1200,(R u98 Z2152 98),Z3633⟩,⟨Z565,Z1400,Z2332,Z3943⟩,⟨Z777,(R (R (R Z1631 u31 31) u64 64) u160 160),Z2678,Z4042⟩,⟨(R u67 Z963 67),(R u98 Z1942 98),Z2994,Z4124⟩⟩,⟨⟨Z334,Z1234,Z2200,Z3800⟩,⟨Z617,Z1429,(R Z2380 u126 126),Z3963⟩,⟨Z793,(R u98 Z1740 98),Z2745,Z4059⟩,⟨Z1023,(R Z2006 u111 111),Z3071,Z4141⟩⟩,⟨⟨Z403,(R u18 Z1299 18),Z2242,Z3902⟩,⟨(R (R Z669 u69 69) u73 73),Z1481,Z2511,Z3983⟩,⟨Z815,Z1799,(R Z2801 u126 126),Z4077⟩,⟨(R u82 Z1107 82),Z2042,(R (R (R Z3198 u61 61) u64 64) u190 190),Z4158⟩⟩⟩,⟨⟨⟨(R u67 Z173 67),(R (R Z1179 u95 95) u119 119),Z2096,Z3489⟩,⟨Z531,Z1370,(R (R (R Z2299 u47 47) u61 61) u173 173),Z3928⟩,⟨Z724,Z1534,Z2630,Z4029⟩,⟨Z917,Z1886,Z2948,Z4112⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z1212,(R u98 Z2160 98),Z3641⟩,⟨Z598,Z1407,Z2343,Z3947⟩,⟨Z781,(R u128 Z1651 128),Z2682,Z4046⟩,⟨(R u18 Z981 18),(R u98 Z1949 98),(R Z3017 u126 126),Z4128⟩⟩,⟨⟨(R u67 Z344 67),Z1248,(R (R Z2219 u111 111) u123 123),Z3852⟩,⟨Z628,Z1437,(R (R (R Z2458 u47 47) u64 64) u176 176),Z3967⟩,⟨Z797,(R Z1770 u3 3),(R (R Z2752 u119 119) u125 125),Z4063⟩,⟨Z1046,Z2011,(R u59 Z3080 59),Z4146⟩⟩,⟨⟨(R u1 Z420 1),(R u82 Z1319 82),Z2253,Z3907⟩,⟨Z701,(R (R Z1497 u95 95) u125 125),(R (R Z2537 u81 81) u97 97),Z3997⟩,⟨Z820,(R u98 Z1826 98),(R (R (R Z2880 u55 55) u64 64) u184 184),Z4083⟩,⟨(R u82 Z1114 82),Z2046,(R u128 (R u127 Z3295 127) 128),Z4163⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z1126,Z2056,(R u128 (R u127 Z3300 127) 128)⟩,⟨Z497,(R u82 Z1329 82),Z2258,Z3913⟩,⟨Z710,Z1503,(R u34 (R u18 Z2561 18) 34),Z4017⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1837 98),(R u128 Z2899 128),Z4097⟩⟩,⟨⟨Z185,Z1186,(R (R Z2116 u73 73) u97 97),Z3506⟩,⟨(R u67 Z546 67),(R (R Z1390 u95 95) u123 123),(R (R Z2323 u111 111) u125 125),Z3934⟩,⟨Z752,(R Z1552 u126 126),(R (R Z2645 u119 119) u123 123),Z4034⟩,⟨Z950,(R (R Z1904 u69 69) u97 97),(R Z2962 u123 123),Z4117⟩⟩,⟨⟨Z310,Z1218,(R u59 Z2173 59),Z3726⟩,⟨Z610,Z1421,Z2362,Z3954⟩,⟨Z786,(R u34 (R u1 Z1668 1) 34),Z2700,Z4051⟩,⟨(R u82 Z1007 82),(R (R (R Z1979 u47 47) u55 55) u167 167),(R u63 (R u59 Z3029 59) 63),Z4134⟩⟩,⟨⟨Z395,Z1268,Z2228,Z3866⟩,⟨Z634,Z1447,(R u128 Z2477 128),Z3974⟩,⟨Z808,(R u67 Z1781 67),Z2767,Z4069⟩,⟨Z1064,Z2021,Z3111,(R Z4151 u126 126)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z127 65) 67),(R (R (R Z1153 u31 31) u55 55) u151 151),Z2061,Z3323⟩,⟨Z512,Z1341,Z2267,(R Z3917 u126 126)⟩,⟨Z716,Z1513,(R u98 (R u82 Z2587 82) 98),Z4022⟩,⟨(R u82 Z906 82),Z1850,(R u128 Z2905 128),Z4104⟩⟩,⟨⟨(R u1 Z207 1),Z1191,(R u98 Z2145 98),Z3582⟩,⟨(R u67 Z556 67),Z1394,Z2329,Z3938⟩,⟨(R (R Z774 u95 95) u111 111),(R (R (R Z1628 u31 31) u64 64) u160 160),Z2654,Z4039⟩,⟨(R u67 Z960 67),(R u98 Z1936 98),Z2977,Z4121⟩⟩,⟨⟨(R u67 Z331 67),Z1227,(R u59 Z2190 59),Z3773⟩,⟨Z614,Z1426,(R Z2376 u126 126),Z3958⟩,⟨Z790,(R u98 Z1736 98),(R (R (R Z2726 u55 55) u61 61) u181 181),Z4056⟩,⟨(R u82 Z1011 82),Z1985,(R u63 (R u59 Z3036 59) 63),Z4138⟩⟩,⟨⟨Z400,(R (R Z1286 u73 73) u81 81),Z2236,Z3897⟩,⟨Z660,(R (R (R Z1471 u31 31) u61 61) u157 157),(R Z2483 u111 111),Z3978⟩,⟨Z812,(R u67 Z1791 67),Z2789,Z4074⟩,⟨Z1076,Z2039,(R u128 Z3116 128),Z4155⟩⟩⟩,⟨⟨⟨(R u67 Z139 67),(R Z1176 u95 95),Z2088,Z3357⟩,⟨Z522,(R u59 Z1356 59),Z2275,Z3923⟩,⟨Z721,Z1528,(R u59 Z2609 59),Z4026⟩,⟨(R u82 Z912 82),Z1877,(R u59 Z2927 59),Z4109⟩⟩,⟨⟨Z288,Z1202,(R u98 Z2154 98),Z3635⟩,⟨Z575,Z1401,Z2333,Z3944⟩,⟨Z778,(R (R Z1632 u64 64) u160 160),Z2679,Z4043⟩,⟨Z970,(R u98 Z1943 98),Z2995,Z4125⟩⟩,⟨⟨Z335,Z1235,Z2205,Z3823⟩,⟨Z618,Z1430,(R Z2381 u126 126),Z3964⟩,⟨Z794,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2747 u119 119) u125 125),Z4060⟩,⟨Z1027,(R (R Z2008 u111 111) u119 119),(R u59 Z3073 59),Z4142⟩⟩,⟨⟨Z404,(R u18 Z1303 18),Z2247,Z3903⟩,⟨(R (R Z670 u69 69) u73 73),Z1490,Z2512,Z3985⟩,⟨Z816,(R u34 Z1801 34),(R Z2805 u126 126),(R Z4078 u126 126)⟩,⟨(R u82 Z1108 82),Z2043,(R (R (R Z3199 u61 61) u64 64) u190 190),Z4160⟩⟩⟩,⟨⟨⟨(R u67 Z174 67),(R (R Z1180 u95 95) u119 119),Z2102,Z3491⟩,⟨(R Z536 u3 3),Z1375,(R (R (R Z2300 u47 47) u61 61) u173 173),Z3929⟩,⟨(R (R (R Z747 u31 31) u47 47) u143 143),Z1538,Z2636,Z4030⟩,⟨Z935,Z1892,Z2958,(R Z4113 u126 126)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z1213,(R u98 Z2161 98),Z3644⟩,⟨Z601,Z1411,Z2345,Z3949⟩,⟨Z782,(R u128 Z1652 128),Z2694,Z4047⟩,⟨(R u18 Z985 18),(R u98 Z1950 98),(R u63 (R u59 Z3019 59) 63),Z4129⟩⟩,⟨⟨(R u67 Z345 67),Z1259,(R (R Z2221 u111 111) u123 123),Z3854⟩,⟨Z630,Z1439,(R (R (R Z2459 u47 47) u64 64) u176 176),Z3969⟩,⟨Z804,Z1777,Z2753,(R Z4064 u126 126)⟩,⟨Z1048,Z2013,Z3087,Z4147⟩⟩,⟨⟨(R u1 Z421 1),(R u82 Z1322 82),Z2254,Z3908⟩,⟨Z702,(R (R Z1499 u95 95) u125 125),(R (R Z2538 u81 81) u97 97),Z4005⟩,⟨Z821,(R u98 Z1827 98),(R (R (R Z2881 u55 55) u64 64) u184 184),Z4085⟩,⟨(R u82 Z1115 82),Z2047,(R u128 (R u127 Z3296 127) 128),(R Z4164 u126 126)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
