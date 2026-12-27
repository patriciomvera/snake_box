import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (lf 90119) (lf 97318524493969) (lf 118761685926038) (lf 3318163)) (node (lf 117108525703317) (lf 101717040758936) (lf 6375989279) (lf 126454307012636)) (node (lf 8117414157133615890572) (lf 56630151028807) (lf 1067481769849749676) (lf 12482797626)) (node (lf 7046897705) (lf 114912858300615) (lf 545000433077911608) (lf 917600))) (node (node (lf 5033287691) (lf 16308953267) (lf 119311441764505) (lf 3244411)) (node (lf 14429905047) (lf 103366643826858) (lf 827491) (lf 126454441230366)) (node (lf 35736342749209) (lf 5973352521) (lf 62129454063665) (lf 786496)) (node (lf 129204361732267) (lf 53331750363153) (lf 16443482301) (lf 15436021862))) (node (node (lf 96217938927759) (lf 16443154581) (lf 121510733439131) (lf 9664593936)) (node (lf 1269787) (lf 12685107357) (lf 127558852821158) (lf 16241279011)) (node (lf 88521357598865) (lf 58829979639883) (lf 134156727894226) (lf 983107)) (node (lf 15906218155) (lf 133605361377491) (lf 3227907) (lf 15906218155))) (node (node (lf 7674638256168252833928) (lf 1515577) (lf 121510733455517) (lf 126454038577176)) (node (lf 14698373275) (lf 292768064666468384) (lf 4501501009324950700074) (lf 11677925422)) (node (lf 1368103) (lf 7315628109) (lf 7986896999) (lf 128657222615126)) (node (lf 96768768688270) (lf 16443449557) (lf 3277107) (lf 96768768688270)))) (node (node (node (lf 1543626759) (lf 63225610018867) (lf 53332287348821) (lf 3211625)) (node (lf 47830836387863) (lf 67624059232299) (lf 436900847076180000) (lf 10469965852)) (node (lf 88521357615247) (lf 98531217821732469624815622) (lf 7584210991) (lf 12483035194)) (node (lf 15637749927) (lf 114363102478478) (lf 8255332411) (lf 15436914790))) (node (node (lf 112711552868493) (lf 7852171315) (lf 119311240331416) (lf 86871082516496)) (node (lf 3246879176145877778452) (lf 102816283967642) (lf 1876195) (lf 10604183582)) (node (lf 53330676293663) (lf 14027399367) (lf 508967238012370992) (lf 15704342592)) (node (lf 128654538801323) (lf 114912791199944) (lf 1007727) (lf 16241279088))) (node (node (lf 95668115996815) (lf 4353710855362368126998) (lf 990912328639266970) (lf 86871619387416)) (node (lf 50031738724379) (lf 4362592311) (lf 1908841) (lf 11677466670)) (node (lf 319523) (lf 129206509478091) (lf 2007157) (lf 13825253454)) (node (lf 1433647) (lf 1744981) (lf 3178773) (lf 1433647))) (node (node (lf 1728661) (lf 35737953558553) (lf 14832803997) (lf 10201530392)) (node (lf 3394471143134332141580) (lf 680003) (lf 130307900137643) (lf 113261912113206)) (node (lf 100617059377319) (lf 14832771277) (lf 7986798647) (lf 14630518874)) (node (lf 35737416622125) (lf 1761367) (lf 3195205) (lf 35737416622125)))) (node (node (node (lf 4764917767) (lf 102816619602099) (lf 66526426882121) (lf 3244399)) (node (lf 10671562903) (lf 4501284810151336230938) (lf 63229100089443) (lf 10603724830)) (node (lf 87971601793174) (lf 127008023109831) (lf 7449927759) (lf 128655343566906)) (node (lf 12416524425) (lf 53331750412365) (lf 13946292525157864652858) (lf 1876080))) (node (node (lf 25840603766799) (lf 7852236853) (lf 67626206978123) (lf 9664200720)) (node (lf 119309428007061) (lf 35738222026781) (lf 1892455) (lf 524323)) (node (lf 53328528777233) (lf 14564335817) (lf 63228563054643) (lf 13825065027)) (node (lf 7315234859) (lf 63228026216531) (lf 974943) (lf 7315234859))) (node (node (lf 1187857) (lf 101717107957911) (lf 1810525) (lf 10201071640)) (node (lf 102815008792731) (lf 4228341807) (lf 66528037642313) (lf 119858445107246)) (node (lf 10773348927599370633250) (lf 128656686547147) (lf 13724918087123332661300) (lf 13825343566)) (node (lf 4058562945784431853606) (lf 7852466261) (lf 3195173) (lf 4058562945784431853606))) (node (node (lf 1466523) (lf 35737953542169) (lf 6510338135) (lf 102265050841116)) (node (lf 103914654638221) (lf 1745097) (lf 129758144315562) (lf 12214640694)) (node (lf 100067236446375) (lf 8707854109071898132620) (lf 66528440295481) (lf 128657491050586)) (node (lf 62126769446959) (lf 4353854988144777773078) (lf 3342661) (lf 62126769446959)))) (node (node (node (lf 110512261177481) (lf 133603213615283) (lf 66526963769417) (lf 3252619)) (node (lf 118208171548823) (lf 103916399648923) (lf 133606435250403) (lf 119857371365406)) (node (lf 1318945) (lf 126458200178887) (lf 62129856913489) (lf 548928)) (node (lf 32438747504683) (lf 62127843434513) (lf 1941725) (lf 1876088))) (node (node (lf 43432789794827) (lf 12685090997) (lf 4501428942933745877018) (lf 9664462864)) (node (lf 7969822190145161576596) (lf 103916399665309) (lf 4353927054535982366758) (lf 786467)) (node (lf 53330676293657) (lf 14564270217) (lf 134706483716307) (lf 15435874371)) (node (lf 7315365933) (lf 14430150867) (lf 778303) (lf 7315365933))) (node (node (lf 7674566190327676371080) (lf 101167352135830) (lf 53332555767837) (lf 119856968712216)) (node (lf 120409073885339) (lf 4228243487) (lf 128108407095464) (lf 126455514972206)) (node (lf 1482925) (lf 6241755211) (lf 8121147507) (lf 14362083414)) (node (lf 97318524510375) (lf 14564368595) (lf 3326245) (lf 97318524510375))) (node (node (lf 1243039680132513813) (lf 101717107974297) (lf 6376087631) (lf 117658213859356)) (node (lf 8117288054694580748428) (lf 1876181) (lf 62129722712109) (lf 12214730806)) (node (lf 3288670247) (lf 4058707078566841499718) (lf 66527500640313) (lf 827488)) (node (lf 35737416572945) (lf 119311441649815) (lf 3342667) (lf 35737416572945))))) (node (node (node (node (lf 286727) (lf 97318457409704) (lf 118761685827734) (lf 3162467)) (node (lf 954862087519273109) (lf 101716906541208) (lf 53332555800657) (lf 128653330300956)) (node (lf 1302559) (lf 56630687948871) (lf 7584211051) (lf 113262180548666)) (node (lf 11879653543) (lf 114912858267791) (lf 544999333566283832) (lf 16241279072))) (node (node (lf 5033517067) (lf 16308986035) (lf 119311441666201) (lf 3342715)) (node (lf 118209782210711) (lf 103366643826842) (lf 860261) (lf 128653464518686)) (node (lf 53328528793625) (lf 7047094345) (lf 508967238281003088) (lf 827456)) (node (lf 129205167038635) (lf 62128917192721) (lf 15906611389) (lf 15704391786))) (node (node (lf 113810124972175) (lf 1499191) (lf 121510733373595) (lf 133050571571216)) (node (lf 17044376608779) (lf 12685058205) (lf 1044962122311188646) (lf 983075)) (node (lf 88521223381137) (lf 99740291179273090748661770) (lf 134156727894194) (lf 117661569302606)) (node (lf 12685025453) (lf 14698602707) (lf 3285391) (lf 12685025453))) (node (node (lf 1237141) (lf 35737953558581) (lf 14832853197) (lf 128653061865496)) (node (lf 1286173) (lf 292768064398032928) (lf 4501501009324950503466) (lf 102266795671606)) (node (lf 56628540203047) (lf 14027432139) (lf 7986896983) (lf 14362214486)) (node (lf 96768768655502) (lf 14564368533) (lf 3277117) (lf 96768768655502)))) (node (node (node (lf 2617368583) (lf 63225878470707) (lf 53332287348809) (lf 3309929)) (node (lf 47832447000599) (lf 67624059232283) (lf 436900847076114464) (lf 95668115193886)) (node (lf 88521357582479) (lf 118211393167559) (lf 7449960551) (lf 12483076154)) (node (lf 12416589993) (lf 114363102445710) (lf 8255266907) (lf 15704342629))) (node (node (lf 112161729937549) (lf 4094107701) (lf 1794139) (lf 95667175669776)) (node (lf 3246879176145877778440) (lf 1548349) (lf 1908965) (lf 11677319203)) (node (lf 35736342732825) (lf 14564270279) (lf 1990771) (lf 917568)) (node (lf 128655344107691) (lf 114912656949392) (lf 1007711) (lf 983152))) (node (node (lf 113260302041231) (lf 4353710855362368028694) (lf 120960977617050) (lf 95667712540696)) (node (lf 50029859659787) (lf 4362592303) (lf 66528037642343) (lf 11677491246)) (node (lf 352291) (lf 129207314784459) (lf 66528306159701) (lf 15369617486)) (node (lf 61026184060971) (lf 5973385299) (lf 3277077) (lf 61026184060971))) (node (node (lf 1269911) (lf 66524816023607) (lf 14832738461) (lf 86871887822876)) (node (lf 121506840682651) (lf 811075) (lf 129207851638955) (lf 117659958689846)) (node (lf 127005338443943) (lf 15906513101) (lf 7986667575) (lf 14630559834)) (node (lf 62125695688749) (lf 65426915254355) (lf 3227973) (lf 62125695688749)))) (node (node (node (lf 4765048839) (lf 12282405043) (lf 66526426882073) (lf 3285391)) (node (lf 12282175639) (lf 4501284810151336165402) (lf 106993846205060452603936802) (lf 10603749406)) (node (lf 87971601793166) (lf 117661570236615) (lf 7449927727) (lf 12483166266)) (node (lf 15637881001) (lf 53331750412361) (lf 2007277) (lf 16241279077))) (node (node (lf 43432789811215) (lf 12416622771) (lf 67626206978075) (lf 113259361976336)) (node (lf 119309428072601) (lf 35738221977629) (lf 61029808365639) (lf 13825064995)) (node (lf 53330676293661) (lf 15638077641) (lf 4501537042520553046098) (lf 14362001475)) (node (lf 4094042157) (lf 12470512453668838203458) (lf 974911) (lf 4094042157))) (node (node (lf 114910844559501) (lf 101717107859607) (lf 53332555817045) (lf 10201096216)) (node (lf 120407194837147) (lf 4228341791) (lf 108807456308923179341512744) (lf 11677728814)) (node (lf 1417385) (lf 128657491853515) (lf 16443662549) (lf 133054732320846)) (node (lf 4058562945784431853582) (lf 5973385237) (lf 3227941) (lf 4058562945784431853582))) (node (node (lf 1728667) (lf 66524816023605) (lf 6510338127) (lf 10469507100)) (node (lf 103914386137229) (lf 1876169) (lf 129207784521898) (lf 15369420854)) (node (lf 126455515512999) (lf 1695823) (lf 66528440164409) (lf 14630649946)) (node (lf 62125695688721) (lf 4353854988144777674774) (lf 3162439) (lf 62125695688721)))) (node (node (node (lf 109962438246537) (lf 16308936883) (lf 53332287234073) (lf 3342711)) (node (lf 118209782161559) (lf 103916399583387) (lf 128658297356515) (lf 10603986974)) (node (lf 35736342749213) (lf 1646665) (lf 62129856913457) (lf 13825065024)) (node (lf 58827831894059) (lf 62128917192781) (lf 1941693) (lf 128658296356966))) (node (node (lf 25840603750407) (lf 12416622741) (lf 4501428942933745811482) (lf 15369109520)) (node (lf 7969822186296669536392) (lf 12685107381) (lf 4353927053985891008550) (lf 15435874339)) (node (lf 53330676293649) (lf 15638012041) (lf 134706483716275) (lf 15704342595)) (node (lf 11879686315) (lf 133605361361107) (lf 549504033107984446) (lf 11879686315))) (node (node (lf 7674638247921714299016) (lf 828762948696850582) (lf 53332555702301) (lf 10201333784)) (node (lf 12550660251) (lf 35738222010417) (lf 1925227) (lf 128654538260526)) (node (lf 1876141) (lf 6241787981) (lf 8121147495) (lf 14362124374)) (node (lf 97318524477583) (lf 14832804051) (lf 3162407) (lf 97318524477583))) (node (node (lf 10537345173) (lf 101717107875993) (lf 6376087583) (lf 119857237147676)) (node (lf 8117414157133615939732) (lf 125358554317000) (lf 13429720636300764741676) (lf 133053121708086)) (node (lf 3825541159) (lf 4058707078566841499662) (lf 545000433883349080) (lf 1876064)) (node (lf 62126769446953) (lf 118211661586583) (lf 3342675) (lf 62126769446953))))) (node (node (node (node (lf 1161964990027087878) (lf 97318323159184) (lf 118211594469526) (lf 3228003)) (node (lf 1237015) (lf 1531963) (lf 53332287299617) (lf 10469900316)) (node (lf 18144022421519) (lf 98530627489893313900199942) (lf 7584211047) (lf 117660227125306)) (node (lf 12416524455) (lf 113813078204559) (lf 8255332459) (lf 983136))) (node (node (lf 95118293082253) (lf 1089973376620331187) (lf 119311374647496) (lf 83572547584016)) (node (lf 1253401) (lf 103366643761306) (lf 893029) (lf 10604118046)) (node (lf 35736342749201) (lf 7047159881) (lf 508967238281003056) (lf 1876032)) (node (lf 129205167055019) (lf 114912858316945) (lf 134156258083004) (lf 133056611369066))) (node (node (lf 113811198713999) (lf 65424767508519) (lf 120410684874907) (lf 9664659472)) (node (lf 32437673631771) (lf 12684992669) (lf 127558852591782) (lf 100067235512366)) (node (lf 88521290514576) (lf 99740291233316286277107722) (lf 134156727763122) (lf 119860592590926)) (node (lf 15906250925) (lf 16309215443) (lf 3326211) (lf 15906250925))) (node (node (lf 1269909) (lf 66524279136309) (lf 121510733389981) (lf 10201464856)) (node (lf 51131384569877) (lf 581699) (lf 4501501008774590709802) (lf 12214337590)) (node (lf 88859811084653856798556166) (lf 14832738507) (lf 7986896951) (lf 133055269191766)) (node (lf 96218677297294) (lf 16443482325) (lf 3350935) (lf 96218677297294)))) (node (node (node (lf 4764852231) (lf 11289920813158069854242) (lf 66526963769431) (lf 3342697)) (node (lf 30238650327047) (lf 2287666513556575436826) (lf 436900846807679008) (lf 100066161770526)) (node (lf 87421577519247) (lf 127007486189767) (lf 7449960527) (lf 15369453626)) (node (lf 11879653513) (lf 113813011087502) (lf 8255266875) (lf 15705350250))) (node (node (lf 112161730035853) (lf 3825639445) (lf 51133398278219) (lf 100065222246416)) (node (lf 101715631349909) (lf 35738222026805) (lf 1941733) (lf 12214255651)) (node (lf 53328528777241) (lf 15638012103) (lf 67627817787443) (lf 16241279040)) (node (lf 3288703019) (lf 1728595) (lf 1007679) (lf 16241328242))) (node (node (lf 113261375783055) (lf 4353710854812276670486) (lf 120960977551514) (lf 100065759117336)) (node (lf 50031738740763) (lf 4362592287) (lf 66527500755017) (lf 113261375242286)) (node (lf 417827) (lf 129207314800843) (lf 66528306159669) (lf 126457662455886)) (node (lf 26941189316623) (lf 7852433491) (lf 3293461) (lf 26941189316623))) (node (node (lf 1466519) (lf 66524279136297) (lf 995415378645057692) (lf 95667980976156)) (node (lf 103914386186389) (lf 11953940565911115726914) (lf 129758144512202) (lf 119858981978166)) (node (lf 127005875314855) (lf 14027432077) (lf 113038991888536552793096246) (lf 15369715802)) (node (lf 35737416622121) (lf 48934106488855) (lf 3260741) (lf 35737416622121)))) (node (node (node (lf 92919001391241) (lf 133602945179827) (lf 66526963769429) (lf 3309941)) (node (lf 14429659287) (lf 4501284809600976371738) (lf 106994141352965631956762658) (lf 113260301500446)) (node (lf 87971601760398) (lf 126457663258823) (lf 7449731119) (lf 133053390143546)) (node (lf 15637749897) (lf 62128917192783) (lf 2007261) (lf 16242221170))) (node (node (lf 43433863553039) (lf 12685058227) (lf 67626072694859) (lf 117657408552976)) (node (lf 6789122479188201341064) (lf 35738221912093) (lf 4353927054535982596166) (lf 14362001443)) (node (lf 35736342700049) (lf 14027399305) (lf 4501537042520553046066) (lf 14630469699)) (node (lf 3288702989) (lf 120410953392339) (lf 909407) (lf 3288702989))) (node (node (lf 114910844690577) (lf 828762948696850582) (lf 53332555817037) (lf 113259898847256)) (node (lf 12550643867) (lf 4228309039) (lf 108807751456828358694338600) (lf 11677769774)) (node (lf 1482921) (lf 128657491869899) (lf 16443662517) (lf 13825409102)) (node (lf 4058562945784431820814) (lf 7852499029) (lf 3260709) (lf 4058562945784431820814))) (node (node (lf 1728691) (lf 66524816023593) (lf 6510338079) (lf 10469531676)) (node (lf 121506572181645) (lf 1745101) (lf 1941613) (lf 126456051843126)) (node (lf 126456052383911) (lf 61028331806795) (lf 66528306077785) (lf 133055537627226)) (node (lf 35737416605713) (lf 4353854987594686316566) (lf 3211591) (lf 35737416605713)))) (node (node (node (lf 109962438312073) (lf 12550856883) (lf 66526963769369) (lf 3187075)) (node (lf 12282224791) (lf 102816351084699) (lf 133056343867619) (lf 10604027934)) (node (lf 53328528793629) (lf 5436416071) (lf 62129856716849) (lf 14362001472)) (node (lf 90068884532266470469812234) (lf 53331750395921) (lf 1810621) (lf 15435956326))) (node (node (lf 43432789794823) (lf 16443187381) (lf 4501428942383386017818) (lf 126453501706256)) (node (lf 7969822190145161576584) (lf 103916399599773) (lf 127008828350631) (lf 15704342563)) (node (lf 88521357631641) (lf 8560262142083443769480) (lf 134706483585203) (lf 917571)) (node (lf 12684992683) (lf 14698586323) (lf 3162371) (lf 12684992683))) (node (node (lf 7674638256168252850316) (lf 101167352037526) (lf 12839352759550854397980) (lf 10201374744)) (node (lf 14698143899) (lf 292768064666533936) (lf 67627280851019) (lf 11677859886)) (node (lf 1876149) (lf 7315529805) (lf 8121147479) (lf 15369683030)) (node (lf 96218744414351) (lf 16443416787) (lf 3162411) (lf 96218744414351))) (node (node (lf 14295441557) (lf 101717040857256) (lf 6376054863) (lf 10469769244)) (node (lf 8117414157133615939724) (lf 1630279) (lf 15906726093) (lf 12214796342)) (node (lf 3825606697) (lf 4058707078566841466894) (lf 545000433883349048) (lf 15435874400)) (node (lf 62126769446929) (lf 118761685926086) (lf 3211609) (lf 62126769446929))))) (node (node (node (node (lf 2617319431) (lf 1466419) (lf 1777753) (lf 3342691)) (node (lf 30238650343447) (lf 67624059232307) (lf 436900847076180048) (lf 133051376877596)) (node (lf 88521357615255) (lf 98531217785703672605851654) (lf 7584211023) (lf 119859250413626)) (node (lf 11342766217) (lf 114363102478534) (lf 8255332443) (lf 15435874405))) (node (node (lf 112710479126669) (lf 4094074931) (lf 119311374549144) (lf 85771570872336)) (node (lf 48930482233367) (lf 846779546229620890) (lf 958565) (lf 133051511095326)) (node (lf 53328528793617) (lf 7047028745) (lf 508967238280806448) (lf 15435874368)) (node (lf 102266259734699) (lf 114912858284177) (lf 1007735) (lf 15704457322))) (node (node (lf 113811198828687) (lf 4353710855362368127014) (lf 120960977617098) (lf 85772107743256)) (node (lf 50029859676187) (lf 4362592315) (lf 127008761233574) (lf 102266258800686)) (node (lf 88521156264080) (lf 120410416455883) (lf 133605831098546) (lf 13825212494)) (node (lf 15906349229) (lf 16309248211) (lf 3350935) (lf 15906349229))) (node (node (lf 1466517) (lf 35737953558569) (lf 14832853149) (lf 133051108442136)) (node (lf 3394471143134332141588) (lf 614467) (lf 130307900334283) (lf 12214362166)) (node (lf 88859811120682653817520134) (lf 15906480331) (lf 7986798679) (lf 14362280022)) (node (lf 1450033) (lf 9003002018649834406036) (lf 3178821) (lf 1450033)))) (node (node (node (lf 2617434119) (lf 11289920815357093109794) (lf 53332287348761) (lf 3244397)) (node (lf 47832447049751) (lf 4501284810151336230954) (lf 1859683) (lf 102265185058846)) (node (lf 720663361889681550) (lf 127008023060679) (lf 7449960495) (lf 126456320278586)) (node (lf 15637815465) (lf 1712209) (lf 8255135803) (lf 917605))) (node (node (lf 1171471) (lf 7852204085) (lf 67626206978131) (lf 102264245534736)) (node (lf 119307817394325) (lf 35738222026797) (lf 2007269) (lf 12482723875)) (node (lf 35736342732817) (lf 13490512009) (lf 64329148424243) (lf 983104)) (node (lf 4094009387) (lf 50033618231379) (lf 974959) (lf 4094009387))) (node (node (lf 113261375897743) (lf 101717107957927) (lf 120410617757850) (lf 102264782405656)) (node (lf 10671595675) (lf 4228341815) (lf 66527500754985) (lf 117659421818926)) (node (lf 811043) (lf 119860593524939) (lf 13724904574675183108148) (lf 128656685744206)) (node (lf 61026184060967) (lf 6241853525) (lf 3178789) (lf 61026184060967))) (node (node (lf 1728663) (lf 66524279136281) (lf 6510338139) (lf 100066027552796)) (node (lf 103914654638229) (lf 1679561) (lf 129758144512170) (lf 12214599734)) (node (lf 127005875364007) (lf 15906611405) (lf 66528440295513) (lf 126458467762266)) (node (lf 35737416622097) (lf 4353854988144777773126) (lf 3293509) (lf 35737416622097)))) (node (node (node (lf 110511187435657) (lf 12550840499) (lf 53332287332377) (lf 3342709)) (node (lf 100615985504407) (lf 103916399648939) (lf 106994141370980030466244642) (lf 117658348077086)) (node (lf 87421510402190) (lf 126458200129735) (lf 110620845065368920025317422) (lf 12483231802)) (node (lf 1400875) (lf 53331750412305) (lf 2007229) (lf 983141))) (node (node (lf 25840603750411) (lf 16443154611) (lf 4501428942933745877066) (lf 119856431841296)) (node (lf 7969714099905612644488) (lf 11658617006051033448476) (lf 4353927054535982596134) (lf 14630469667)) (node (lf 53328528744465) (lf 15638143177) (lf 4501537041969656250418) (lf 786499)) (node (lf 7315267629) (lf 133605092925651) (lf 909375) (lf 7315267629))) (node (node (lf 6493974569610265067656) (lf 101167352135846) (lf 53332555816989) (lf 117657945423896)) (node (lf 14698127515) (lf 4228309023) (lf 128108608430249) (lf 15369355310)) (node (lf 1876137) (lf 5436448843) (lf 1103514964915290292) (lf 119861129461846)) (node (lf 4058562945234340462606) (lf 7852433429) (lf 3309861) (lf 4058562945234340462606))) (node (node (lf 945853788618670228) (lf 66524816023577) (lf 6376087639) (lf 113260167282716)) (node (lf 6936696433977169445004) (lf 1876173) (lf 62129722712141) (lf 128655075131446)) (node (lf 1384489) (lf 61028331806791) (lf 66528306077753) (lf 14630715482)) (node (lf 62126769446957) (lf 119311441748167) (lf 3162443) (lf 62126769446957)))) (node (node (node (lf 2885804043) (lf 133603213631667) (lf 103972048106303450790821912) (lf 3219847)) (node (lf 14429708439) (lf 846779546229620890) (lf 133056612303075) (lf 15369224222)) (node (lf 18144022437905) (lf 7047028807) (lf 62129722695761) (lf 14630469696)) (node (lf 102816082665643) (lf 62128917192777) (lf 16443613405) (lf 133056342933606))) (node (node (lf 43433863667727) (lf 12685058197) (lf 121510733439179) (lf 128652524994576)) (node (lf 7969822190145161560200) (lf 12685107373) (lf 127558852821190) (lf 917539)) (node (lf 88521357631633) (lf 1663051) (lf 133605898215603) (lf 16241279043)) (node (lf 11611234445) (lf 16309199059) (lf 3187075) (lf 11611234445))) (node (node (lf 7674638256168252850312) (lf 100617260679318) (lf 14832853205) (lf 15369175064)) (node (lf 120409073901723) (lf 292768064666533920) (lf 4501501009324950700106) (lf 133052584837166)) (node (lf 125356406571176) (lf 5436448781) (lf 8121147447) (lf 126458199326806)) (node (lf 96768768688294) (lf 14832836821) (lf 3162419) (lf 96768768688294))) (node (node (lf 99516339658901) (lf 101717040857240) (lf 6376054815) (lf 15369207836)) (node (lf 8117414155484147122316) (lf 47834058006599) (lf 15906726061) (lf 12482773050)) (node (lf 7046832169) (lf 4058707078016750108686) (lf 545000433883217976) (lf 15704342624)) (node (lf 97318524526737) (lf 972895731106496662) (lf 3244381) (lf 97318524526737))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b4a3d7c3c107f9 0x1b223d8c63903e6 0x18c23d9c1f303fa 0x1ece3d9862b03e2) (w 0xe54283847306f1 0x1414283874c8f6b 0x1b64022863c8f6f 0xbea3dcc5050a12)) (q (w 0xca41c447bb8662 0xf141fe47bd871a 0xbec3e0c30b0f7f 0xbf41fe47c38692) (w 0x13b42478539096a 0x12bc394871d0f86 0x12d23e2c5530b26 0x1ecc29447c78ab6))) (q (q (w 0x1e7428486d88f93 0x141428986dc8f97 0x15a425a47cb8f96 0xb8a3e6c7a10dfa) (w 0xb2409487cf83de 0x1a9436e86410af2 0x1f463d587810df2 0x1a84164812905c5)) (q (w 0x1f4e2bc84cb0dea 0x15a43eac1630975 0x1f5e3d086fd0dc2 0x1f5c26587d30ef9) (w 0x10023e8c7d10f66 0x13b429c87d3812a 0x154c18582fb0692 0x1f662038593095e)))) (q (q (q (w 0x6fc1b883a50fa1 0x27c03582a3034e 0x132c3c247d18f96 0x107433047db8efa) (w 0x1f7e15882e08fbb 0x1eac3c0841d0cc9 0x13c405087d08fc3 0x1f461a484ed091e)) (q (w 0x1241c4838f0f91 0xa8a3e4c7cb0fc2 0xa40d387e380d6 0x1f443e483a506e2) (w 0xa61a484f1013e 0x1143e4c3a50711 0x1df43e387848fa3 0x10743e386608fcb))) (q (q (w 0x1df23e6c7e50f9a 0xb8a3eec7a10fba 0x4a413487e583fa 0x1aa433486450592) (w 0x1f343ed84cb0dfa 0x2843e887dd0a0a 0x1f643f0809f0052 0x123c29c853b0802)) (q (w 0xc2c17d834909da 0x164c25782fd0622 0x101c2a985970b2a 0x1f36135857c8053) (w 0xa43df47d98ab6 0x3343844029880e 0x1fa619884288fcf 0x13b41c3853907fa))))) (q (q (q (q (w 0x12fa3f5c5530b26 0x13243ed87ed8932 0xcdc3df47ef8f02 0x160e13b85828f7f) (w 0x1e1401485490cb6 0x25420247ef8fde 0x1fce21182fa8fe3 0x14e427683490f86)) (q (w 0x154c2c984af0fe2 0x132c2ad857a8f87 0xb2c16486c48fe3 0x1fde13b82e28feb) (w 0x1be42ad826b0afd 0x1fee3d5879d0ff3 0x4a43fec4750919 0x192426585828fff))) (q (q (w 0x1b42a345838d42 0x200e1e284051003 0x15a4402c58f0b75 0x1fc43bb86fd0e2e) (w 0x1fe43d548078a0a 0x201e23a82cd100e 0x201c35285830d51 0x20262af857e8b07)) (q (w 0x1e8433086f504ee 0x27c05085838b06 0x14ec27584050542 0xd3440184990a72) (w 0x15243e187eb0fde 0x160a3f5c0290b2e 0x111c2148401013e 0x1bd413588088b07)))) (q (q (q (w 0x1ffc35447ef8f42 0x1fee3fd87ef0fe2 0x1ddc401c46f0919 0x202e40187729013) (w 0x1dba404c7f11011 0x46440588091006 0xe3c3fd8099022a 0xe8c31e48038712)) (q (w 0xe8c31448098f3a 0x1fec40488070d4a 0x6fc0d387d1008e 0xc44401838306e2) (w 0x13c418885490b06 0xd242ca84470b26 0xe0e257830b05f6 0x1fe22c1c7cb0fad))) (q (q (w 0x6943f785830fe2 0xc4417e85490706 0xd24276848f09e2 0x164c257830b05f6) (w 0x57c0d081728707 0x160e12f8259030a 0x13c418883830142 0xc2c17d83490b26)) (q (w 0x1fc43be4383895e 0x14ec1c187810f0a 0xbec1a484ed0a72 0xa43f583110616) (w 0x154c2c98549095e 0xb2440240298aaa 0x88411186eb0e0a 0x68411081708707)))))) (q (q (q (q (q (w 0x131c25f818902be 0x14240eb47d7861a 0x68401786cf0fd7 0x624199815f0716) (w 0xc3426384bf02c2 0x1fe628285ba8fdf 0x1fbc3af47fb8ab6 0x1c14163858f0ff6)) (q (w 0x165c29e80730546 0x65c3b187670aaa 0x154c1a482fb09de 0xd343ab846f095e) (w 0x164c014875909da 0xb2413582468fdf 0x156c28283829007 0x1fbc2a387d70ebe))) (q (q (w 0xd243ab82fb08de 0x12bc27684ef069a 0x1d643b385550aa6 0xe0e2c980290ec6) (w 0x95c3f7c161096d 0x132c2ad857d04c2 0x111a403c48f0a0a 0x201c375480b869a)) (q (w 0x14ec3af84cb0fb2 0x1d9c3b183830932 0x962014c5490052 0x62426c438384c2) (w 0x198c04d86f68fb3 0x101c20e826b0802 0x156c26587f10afa 0x20361b187ba900f)))) (q (q (q (w 0x1b4202480f8716 0xc44403879a9023 0x1e8c2a485471022 0xa43b0877f0f4e) (w 0x201e0148761078a 0x10a422582ef06a5 0x10141fe809500d6 0x2643ff86a29023)) (q (w 0xe1c1c783310852 0xff420284071022 0x201c24d85390622 0x12bc014877f0ec2) (w 0x1232014c5530b2a 0xe9c17d48078276 0x88412c4811874a 0x1bdc40ac0931027))) (q (q (w 0x98413b826b0cc6 0x151c25e825e902f 0x1c42a348198442 0x201e1d188069037) (w 0x15742a488170afd 0xa43bf87a7081a 0x207617e83ee902f 0x183a40fc8050e2d)) (q (w 0x13ec2e9860f8c32 0x13ec30785ea9043 0x6940f244fb85da 0x208e0b181d08c1f) (w 0x1232412c21f04b1 0x14e42764827871e 0x16542c9834d088e 0x20ae0f882e29053))))) (q (q (q (q (w 0x20b63b984570d09 0x1faa417c55d0af9 0x1eac38b86e1058e 0x5c412c8261105e) (w 0xe2c15181a1005e 0x584037807302be 0x151c26481890666 0xc343eb84bf098e)) (q (w 0x1264276834905f6 0x154c2cb8549095e 0x1f5e0cb85930aaa 0x1fae04982210b05) (w 0x9dc13586610dea 0x1df42ae840d0afe 0x15542a484af0f42 0x15243f8482f8fae))) (q (q (w 0x1be43f586649063 0x103413b826b1062 0x20bc3eb8555095e 0x1ac151881e8fd7) (w 0x207e3bb82210b06 0x20ce3bb84711009 0x69437081f11045 0x159c0cb88330e2e)) (q (w 0x207c37e87ab0a0a 0x1fac40fc7ab0a0a 0x20a42aa8597095e 0x11c441785670fae) (w 0x11c42b3881e8fd7 0x20ce1588684903f 0x20d608a806b0225 0x207c41bc40d0afd)))) (q (q (q (w 0x165c2a484af0fd6 0x159c3eb88290aaa 0x36c15147eb905e 0x201241cc223103f) (w 0x11dc41dc5050ace 0x160c3e686ee907b 0x1c2411182a300d6 0x1e143ed8769107a)) (q (w 0x152425787eb0f02 0x1f5c41485550b2e 0x1a3a3e6c82f0ace 0x160a3f5c68b034a) (w 0x20e43718221013a 0xb3416382c90fd6 0x12bc3eb87cd0596 0x1fc22c1c5550b2e))) (q (q (w 0x1c3c38b8713081a 0x20ec3bb47cd8e12 0x11dc40247d78f42 0x1df43b4855d0a0a) (w 0x9623f5c7810f0a 0x198437a882f8126 0x15fc130827704d6 0x20ee2ae840d0fe2)) (q (w 0x20f625d816104bd 0x11c4163883b0fad 0x199441786f88faf 0x15fc130827704d6) (w 0x1f5c3d5855d081a 0xa843e682c70fd6 0x160c27784990a76 0x164c01485970a92))))))) (q (q (q (q (q (q (w 0x1c9a014c8171052 0x103439585490fe2 0x14ee01487210e5e 0xc3425f84c90af5) (w 0x15242ae840d0a76 0xd2417d872f0e42 0xa4394859309da 0x123229dc4af0aa6)) (q (w 0x1fc22c1c3a3026e 0x12fc3288727083a 0x1c7418587bf0f86 0x13b41a482fb0a76) (w 0x154c2c98549095e 0x1c84394872f0e56 0xb44364453b8052 0x101c20687c48f7f))) (q (q (w 0x1414265855b1062 0x1cbc29d84990e4e 0xa439087290e56 0x1b9416b86908053) (w 0x162c2c687068a77 0xb1c16486e28f87 0x156c2ae875e8f8b 0x140c285879c8f9b)) (q (w 0x11bc23887568faf 0x1e842b387668fd7 0x37422548178f9a 0x1d6423b87689053) (w 0x11c34748318fd6 0xb2c16682c70d8e 0x1b842ae86ce9077 0x15742b586fc907f)))) (q (q (q (w 0x1d9c2af86ea9083 0x203c1c648439082 0x156c2af86f4901f 0x1bf42b487a0908b) (w 0x64c12b4845908a 0x1a62423c16d098a 0x1a6a424c46f08ea 0x212e424876908f6)) (q (w 0x18e2426c19b03a5 0x1b1a427c129024a 0x1232428c2cb058e 0x4f433c4853881a) (w 0x10743ab865708ae 0x464246848b081a 0x215e2bc852890ab 0x1dba42cc2e3091a))) (q (q (w 0x177a42dc7570622 0x8342e785df8c3a 0x28c08b420d82a2 0x217e0f881d090bb) (w 0x218619483310805 0x1602431c4cb0971 0x219e2ad88658996 0xb82434c16f0981)) (q (w 0xb0437f486b859a 0x21be04c811490db 0x1a2c36780990221 0x21ce023811290e3) (w 0x21d636280470dd1 0x122a43bc2c705c1 0x11dc34c487988ea 0x21f6167868e90f7))))) (q (q (q (q (w 0x21fe06a80d70e0d 0x176417685c70be1 0x220e18883869103 0x221623183470899) (w 0x1d123f9c4210fe5 0x1d62443c6d1008e 0x1b4a444c47308fa 0x1c72445c747008e)) (q (w 0x1b3a446c72108e2 0x222c2388743008e 0x1b3c23886d29117 0x2246105824c911f) (w 0x224e3aa855f0dd1 0x225616382d30d21 0x225e38e856b0dc9 0x1c74375826b0ecd))) (q (q (w 0x226e0b7825e9133 0x1bf244ec46305f5 0x227e37786eb081a 0x2286390826b0f09) (w 0x15743c248a38dde 0x170c2f048a58eb2 0x57a2e1c5d5041e 0x179c17645e18eba)) (q (w 0x1c142ae87168bcf 0x1a5c2ae86a8914f 0x1a342af86a89153 0x1a9428386949157) (w 0x1cac283871a915b 0x5442e385d8915f 0xbb411685f10b8f 0xa9403882a0845b)))) (q (q (q (w 0x1a32458c19f0bb3 0x24408848b38592 0x1bfc45bc0db116b 0x11fc238869a9173) (w 0x22f625785429177 0x37c08b48bf8952 0x1c2423887049183 0x23161e184009187)) (q (w 0x1b22463c1a503bd 0x1b9402388c985aa 0xb2443a48cb8e36 0x13c2465c8cb0596) (w 0xb2437748cd834a 0x11c08b48cf8e42 0x1cbc2ac872c91a3 0x1b942af872e91a7))) (q (q (w 0x1bbc2af878491ab 0x1c742b1872c91af 0x2086410815091b3 0x44246dc49909dd) (w 0x12642a348dd81ba 0x2386185838a91bf 0x1dc2471c3b10871 0x23963e187110b1e)) (q (w 0x239e34582d30d8d 0x239c16c82d10d1d 0x21ee43d869691cf 0x21ec23f847b0ead) (w 0x1a9428186a290f7 0x23ae0b784c491d3 0x1dba476c16f03c9 0x1a02477c79f0762)))))) (q (q (q (q (q (w 0x1c52478c70f0562 0x1c6a479c6870562 0xb2c34548f58a2a 0xb6436448f78d22) (w 0xb8a47bc8f7059a 0x11d434b48f9859a 0x1a8245dc8bb0eb2 0x1a8a47dc77d08ea)) (q (w 0x1dfa47ec6a70922 0x23f423a87830922 0x1a7c23a877a91ff 0x12a425785409203) (w 0x241616c81d49207 0x241e21083b90801 0x242628585050f45 0x242e2b385610ec9))) (q (q (w 0x1c3c35080c50d01 0xbcc17c8424921b 0x244610e8258921f 0x143c36e49138126) (w 0x140c36d49158f46 0x1b8248ac9150a12 0x13c248bc6cf081a 0x92a48cc1bd038e)) (q (w 0x55413f491b8116 0x16e43e7427f8502 0x2476209857e8503 0x148a48fc20b0521) (w 0x4f408849218996 0x9f2492c0991247 0x18da493c15302b2 0x1c7c44380430502)))) (q (q (q (w 0x24a6239846f0e8a 0x24ae37681630edd 0xa82496c41d0afd 0x33c088492f840e) (w 0x24ce1c7838a9263 0x24d611982390545 0x1da249bc19b03ad 0x6a49cc74708f2)) (q (w 0x16f400243398672 0xca418b45bd8b7e 0x24ee103824c8b7f 0xe2249ec26f1259) (w 0x6aa2dfc38d0b7e 0x79c170493f8376 0x250e10382489283 0x92a4a2c2ab05bd))) (q (q (w 0x9ac334494782c2 0x1244272494984d2 0x1c5c0cd86e09297 0x1b1413586c8929b) (w 0x1bbc23986e8929f 0x254e06f844a92a3 0x24e423784730e89 0x2556137857e9273)) (q (w 0x16e42d5820b0529 0x25660b181d692af 0x256e44682690cad 0x12724aec34d09d9) (w 0x11c43a1449d8952 0x20c41a6895f8e8e 0x9ac17149619112 0x11cc23a869492c7))))) (q (q (q (q (w 0x1d1c240869a92cb 0x212c1a6896592ca 0x25a615882de92cf 0x6940f0496b8b72) (w 0x25be105824692db 0x25c626583a30a51 0x25ce32484750cb5 0x1a324bac26b0d21)) (q (w 0x13b24bbc6ef08ea 0x82c29b49798b46 0x25f627a852692f7 0x22722bac5750a65) (w 0x25fe223889d88be 0x257a4c0c0dd089d 0xf0c227495f9112 0x16d44ac498381c2))) (q (q (w 0x1bc08849858b72 0x26260438248930f 0x2541ff498b84de 0x11d434543ff8fe6) (w 0x384225498d8da6 0x2646185889c931f 0x264e3bf84750d45 0x1e0c384819b12ad)) (q (w 0x6f40e181e0932b 0x26660c181e0932f 0x91a4cdc5b50975 0xaac170499d840e) (w 0x26860218146933f 0x36c383846f0e11 0x11bc3b749a381ba 0x15242bf49a58efa)))) (q (q (q (w 0x17de30e85f6934f 0x113a4d4c0dd0eed 0x13242c049ab869a 0x1b740f78640935b) (w 0x26c60e481f1135f 0x15f24d7c7b3135d 0x9bc39749b38a92 0x8ec1f18082936b)) (q (w 0xc2c20149b780ee 0x26ee11e82829373 0x9624dec3c1089d 0xe324dfc173030a) (w 0x132c2be49c18622 0x27161ef82fa9387 0x271e1b488610802 0x20a24e4c32b0801))) (q (q (w 0x37408b49cb86ca 0x1c7c2378720939b 0x1a4423a8720939f 0x1c824e7c9cf01ba) (w 0x1a424e8c71b08e6 0x273c3908475022e 0x11bc1e1871e939f 0x2234390840513a7)) (q (w 0xa0a4e7c9cf070a 0xd9422549d582a6 0x273e4e789d093af 0x113a4e8c2a30dfd) (w 0x11d434880dd13a6 0x1c84237871f139e 0x27c34849cf911a 0x273e4e7872108ea)))))))) (q (q (q (q (q (q (q (w 0xaa24e9c163096d 0x132c29249d9840e 0x27762da852893b7 0x1302446c9cf1119) (w 0x11c1c649cf82e2 0x27860c2817293bf 0x1c44f1c9bf04bd 0x279e04e89e58222)) (q (w 0x274a4f4c9a70a89 0x87c12f49d38996 0x27b60f981d493d7 0x5424f7c21f0551) (w 0x11dc36848819102 0x12a424d49f18d9e 0x55c00c82fa8937 0x1b3423986d28033))) (q (q (w 0x27d61d1848c93e7 0x11324fbc3c10801 0x15024fcc4630696 0x27ee1dd844b07ca) (w 0xb7a4fec2b110ed 0xd341c349ff8b5a 0x16ac20784889403 0x27264e484049407)) (q (w 0x14b42e1c5c302a1 0xf043b94a058452 0x281e2c4858f0f52 0x28262d585a707e1) (w 0x113a505c4510911 0x157c49e49d793ae 0x283610f8546927b 0x962507c4bd0939)))) (q (q (q (w 0x15642dd4a118426 0x28561a884469427 0x14f611b853d0aad 0x15ea50bc0df0545) (w 0xe541bd4a198a92 0xcbc00e4a1b8a0e 0x33421d41918322 0x287e1a084e4943b)) (q (w 0x1602510c3970919 0x20d2511c4cb083a 0x103c1f94a25827e 0xc442024a278112) (w 0x28ae01485449453 0x16ea4ccc99903c9 0x9dc2c04a2d8a2a 0x16ea518c64b145f))) (q (q (w 0x13f42764a338ab6 0x1b2251bc349146b 0x132c2ad8a39945e 0x28f60a081149477) (w 0x201c3154a3f8086 0x24451f48078d92 0x290e10f85429483 0x4fc522c0d10225)) (q (w 0x10c5224a478086 0x291608c81290d16 0x148a524c0d30225 0x81c2a24a4b872a) (w 0x293e04583f2949b 0x29324a1c9430a89 0xaac1524a4d8a92 0x294e04783f294a3))))) (q (q (q (q (w 0x122252ac4cb1495 0xe4c2464a5788ae 0x296e3e585ba94b3 0x192a52ec18302e5) (w 0xc0c1f94a5f8246 0x298e160866c94c3 0x17c41764a6588ae 0x299e3f886dc8be3)) (q (w 0x1f2c534c4cb0f8d 0x2622535c6d90dba 0xbf4535498985ae 0x1514036840514db) (w 0x29be2a98541091e 0x1b82536ca6d07f9 0x1f2c4904a6f94de 0x13d41c786d90dba))) (q (q (w 0x248618b83870dc2 0x2482538c26f0b01 0x144452a492194de 0x1b8427a86dd14ab) (w 0x4640884a6f8da6 0x29d640286c694e7 0x1b3253bc4cb0969 0x248636c892114de)) (q (w 0x1502537c48f14d5 0x29ee2738a798aa6 0x248253ec0710895 0x299c36c492194f6) (w 0xbf41c7838694cf 0x29fe09c848894f7 0xb7a540c1330911 0x104c4aa4a838252)))) (q (q (q (w 0x248424c8a78950b 0x2a1e18a83fc9243 0x2a2631580430d15 0x149a545c317070d) (w 0x101c2434a8d872a 0x2a462038488951f 0xbea549c08907e5 0x1b5c4908a9589fa)) (q (w 0x2a5e06684389243 0xfba54cc1290d15 0x4742454a9b8606 0x17bc3008614953b) (w 0x97254fc2ed0a9e 0xe542434aa18316 0x2a960b684c09547 0x2a522f5c5eb05d9))) (q (q (w 0xc4c25f4aa78dae 0x24841df8aa69553 0x12fc3ec84c69243 0x2a9e06682928fb3) (w 0x1a2a555c1390919 0x297e04f809514be 0x1232556c0cd0529 0x26c2144aaf823a)) (q (w 0xbb2558c3fd080a 0x26402445ef8bde 0xe1c1c68429074a 0x1f1c17e83fd080a) (w 0x24841a484ed091e 0x2ace37086d705f6 0x156c2478a190a81 0x286636e86d90996)))))) (q (q (q (q (q (w 0x26434587ff0d91 0x286453582fd080a 0x2a1c1ca84070852 0x1f2c3698ab30d9a) (w 0x1b6436e86e10996 0x2ad609582de9567 0x201a55bc34b12fd 0x2a2e1a48a8b074a)) (q (w 0x1b341818a1914d5 0x1b7436c89171516 0x2adc4f886cf0dc2 0xbec55986d30dae) (w 0x6dc27d49f18dae 0x4a409d8a88836f 0x2a2604a864a9433 0x21c434580cf0cd9))) (q (q (w 0xfa408c81290266 0x2ace019837a9517 0x3340638a630d8d 0x2916522866c94c7) (w 0x29aa50ec58f1439 0x163c1484ab98606 0x214410f87f49577 0x2afe0948488957b)) (q (w 0x1b4a560cab90db1 0x288a55fc6c9157e 0x1a2c520864b04ee 0x201c364855b157e) (w 0x2afe36c86dd0da6 0x19b40408a3b0c95 0x2afc228845707ce 0x1b4c48b8ac10d9a)))) (q (q (q (w 0x1b642a0848f0dba 0x28ee36786e113e2 0x29bc561c34f09d9 0x27c42a98a3a94df) (w 0x1b1c5318aba9477 0x2afc5208a650d16 0x201c5608abd0d9a 0x1b4c21386c90556)) (q (w 0x123c10385a50dba 0xf841ef85410a8a 0x24843678a3b080e 0x29b4213c6e113e2) (w 0x154c2a0848f0dc2 0x1fcc518480793e2 0x1b242658807080e 0xbd436b84270dba))) (q (q (w 0x1b64370855b13e2 0x19b4099848c884f 0x1b2436680ed072a 0xf9c225880b0b4a) (w 0x245c49086dd08be 0x27c421386d10da6 0x1b32076c9f10aa6 0x1504405848f1572)) (q (w 0x1b3c07683e107be 0x1b4437089f10db2 0x202c54340ed884e 0x2a1c1ef8a7c87cf) (w 0x27c421386d101da 0x117c40548078a8a 0x109c36889f1100e 0xf841f283e688bf))))) (q (q (q (q (w 0x109c36880ed08be 0xd344c040ed93e2 0x263423786d107cf 0x3b607689f30da6) (w 0x442213c4eb0719 0x13644e7445f80da 0x88c0d3822102a6 0xc441fe48078dae)) (q (w 0x151c40388da93e3 0x3b607689210932 0xdf2403c27705bd 0x9a4171492185fa) (w 0x760c3801c93e7 0x14022abc4af0aad 0x1ee43db4501895a 0x136625584d88f73))) (q (q (w 0x134a29ec4af0a79 0x129c2a744d38946 0xc2617283088a9f 0xd0a1a2c2e70689) (w 0x52c0ce434385ce 0x67625184d48297 0x83a26ac4a70aa1 0xba41d9420f829a)) (q (w 0x59e0a481668767 0xc1a0b2c14902c9 0xb94182430785ca 0x12560a78494860b) (w 0x125a249c14f0925 0x222c45d414f829e 0x154604a8906892f 0x266a106c14d0419)))) (q (q (q (w 0x129c502488b8ad2 0x1fae3f58854920f 0x212242ac8b90a75 0xb5c4c548499252) (w 0x24a616b82489173 0x12324c5c47107e5 0x1204510499b88e6 0x289e23a8a26940b)) (q (w 0x294a518c46f0871 0x103c5274a3b8ad6 0x293e2b585ba9483 0x122e2c5c50009) (w 0x173c0a840058b82 0x173e2e881508b83 0x5422e8c5d302a1 0x175c0a845d38baa))) (q (q (w 0x17562f482ec82a3 0x145a176c5ed05d9 0x186c2b645178c22 0x175e31085908adb) (w 0x180a2c8c6230b21 0x18742f945e98c3a 0x176e30e85da8bdb 0x173a2eec61d0bb9)) (q (w 0x187c2ea45cf8c3e 0x17ce30c86048bab 0x1742002c6190009 0x18642f545d18c32) (w 0x174e30985d28bd7 0x1732176c61305d9 0x18042f745cd8c02 0x17162f285c48bdf))))))) (q (q (q (q (q (q (w 0x124a24ac2eb0929 0xbac0a7449385d6 0x12562508494829f 0x53a249c4a10925) (w 0x12a424f414f8942 0x14f61ee853c893f 0x200a24bc889092d 0x11cc50d45e58abe)) (q (w 0x180e0a689068c03 0x281223dc47b1439 0x11fc51d4605824e 0x184e2ad8a228c23) (w 0x16ea30cc56b1481 0x162c2dd461b8a16 0x10de1a084368c3b 0x133626684cf1101))) (q (q (w 0x6a2267c06f13c5 0xaa4151861f837a 0xfc2311c0730c43 0xf742a348038116) (w 0x23c49448898a86 0x2816286861c920f 0xa8a50dc9150b75 0xe645594a1d81a2)) (q (w 0x1b6c48a861c9447 0x28ee2af85ba8c3b 0x15fa520c1610989 0xe641bd4a5384ee) (w 0x299604e825894c7 0x81c1c14a6d8442 0x2ae62c685ba9567 0x32421c4abb8d8e)))) (q (q (q (w 0x2afe27a8522957b 0x2b06209808907e1 0x284a562c7d90db1 0x141c2dd4a138b0e) (w 0x2b2613b8864958f 0x134a565c5ef0c15 0x2a6a566c5cf0c12 0xeb41f74a9b8762)) (q (w 0x2b4656386dc959f 0x1b5c17e83031589 0x2b4e13082e2958b 0x112a56ac5030b75) (w 0x2b662008ad780d6 0xde256dc5890b75 0xb8a56ec50d0682 0x161c2dd4adf826a))) (q (q (w 0xeb419f844695c3 0x2b961d6840095c7 0x2b1a267c075099d 0x57a573c5590b0e) (w 0x2a8c36e4ae98dae 0x36006830895d7 0x134a573cae70dc1 0x26420044d38302)) (q (w 0x11a423582fa95db 0x2bc6247853695df 0xdec1bc85f50019 0x3620c84830baa) (w 0xff22faca8b0c95 0xff2579c2fd075a 0x2bde2018af580de 0x1b722fac1390be9))))) (q (q (q (q (w 0x2a2c3644ae795ce 0x245c36e83950916 0x2a2e370841d0c96 0x96257cc0990805) (w 0x2a2c5514afb84f2 0x17d62fa86c89517 0x13b2545ca8b0db9 0xd0436d8afd8932)) (q (w 0x1b5436c800d067e 0x103422984550d96 0x342418abe801b 0x156c2b786df0dba) (w 0x2b9c3708ad10b5e 0x8bc2a7400d9516 0xedc2a0422f8b02 0x8bc2bd456f8aa6))) (q (q (w 0x2a2e04d8402845f 0x85455fc5550a85 0xe542fa848c95cf 0x14e45584aff8dba) (w 0x2b4457f883e9603 0x1712006c00d15ff 0xdf41bc80210012 0x2c0e1b383508013)) (q (w 0x1b5c17d83bb01d9 0x15ec269857e960b 0x2c1e4c3844a89a7 0x1172584c1330d91) (w 0xd1222ec5eb0bfe 0x17ae1be83790042 0x148c2948361036d 0x136c36e81b78996)))) (q (q (q (w 0x17fe37086cb0daa 0x2b62585c2fd0805 0x171c3064ad98782 0x2c3617e8ace8c1b) (w 0xff2587c30f07f9 0x3b418787ed066e 0x1b7c04d89f69623 0x2b442af85590d8a)) (q (w 0x101c48b841d0c96 0x1b8400686d115fe 0x19b4557868a801b 0x114422580d901be) (w 0x132452085e4955f 0x253c2bf85810a5a 0x2abc243494f8d8a 0x1b741ca85890d8e))) (q (q (w 0x8e40de8ae89483 0x244c15182a9108e 0x253a568c07300ea 0x1b8456886c90b4e) (w 0x207436f85890d8e 0x245c2d38a41075a 0x207600686df0d9e 0x1b2440e8aab0c95)) (q (w 0x207648b86dd072a 0xe542438acf155d 0x207436c83030dba 0x1b1c48b86cf0b4e) (w 0x207600686df0b12 0x151a4a7c2230a8d 0xf1c24c8a4194fa 0xcb42604aab903a)))))) (q (q (q (q (q (w 0x16542a04aaf898e 0x292c36e4ad18932 0x2bf43f684f50992 0x2aac568843f161a) (w 0x1b3c00685a70b52 0x1232555c81d122e 0x47436e8ad1872a 0x36406f866d0d16)) (q (w 0x1b6c2c686c70896 0xf1c0068aab122e 0x1684151481d903a 0x98416f45a18a8a) (w 0x2bfe2288aea9557 0x1b7240ec917103a 0xc0c223833f0f6a 0x2c36367881d0db2))) (q (q (w 0x2c32589c0d90545 0xc0c567891715fe 0x342d3881d0db2 0x2b0a40ec9170d9e) (w 0xbbc24c85410b26 0x10bc2434acf81da 0x2b3c36c830307de 0x169c1b986dd072a)) (q (w 0x162c36d85870dbe 0x169c1f74acf8da2 0x2c5603a8542961b 0x2b141778ac30b26) (w 0x161c36f83730932 0xeb4586858b0db6 0x245c40e86d1159e 0x1b62562c00d0d9e)))) (q (q (q (w 0xeb45868ac50606 0x245c367800d159e 0xd94561481d903a 0x266a562c49915fa) (w 0x37c336868b023a 0x263a567c44b01b2 0x16243638b0d8786 0x2c5e40e800d0dbe)) (q (w 0x3b4195806b0809 0x1b7258cc58d0db6 0x2b642038acf072a 0x112c58c86c70782) (w 0x3458b83c115b2 0x2a743454acf903a 0x1074200864b0132 0x1b741ca8487080e))) (q (q (w 0x1b7c1e084670cda 0x92254ec4510b12 0x1b5c1ff4b178a5a 0x113c19f87b49633) (w 0x192c58c82fd01c2 0x2bae36e8aeb083a 0x122c08c811d10e1 0x110457f841d0c96)) (q (w 0x19b436e839515d6 0x11441f4846308ce 0x20745678a9d0d8e 0x184a438c6e1001a) (w 0x114c0db4a9d84de 0x13d45374acf890e 0x101c1fe82fd14aa 0x1b6436e8395159e))))) (q (q (q (q (w 0x3b458882ef0636 0x1b441b986cb0daa 0x20741e286df0db6 0x1b7c2c586e10b52) (w 0x3443886d10b0e 0x155410c8542801b 0xc6e03d80768433 0x96240ec0730899)) (q (w 0x1d4311487180e2 0x29561878af68c47 0x285403983510899 0x29be10f8256942b) (w 0xdea567c2610b01 0x26bc1714aeb8682 0x3600686d295ff 0x1186232846105f5))) (q (q (w 0x179a232c3950915 0x6722f5c5eb0bee 0x4fc5834acb9596 0x101c2464b0781a6) (w 0x100c01789209633 0xf644064b1b822e 0xf7c1b487ba901b 0x2c7640e84468f77)) (q (w 0x28d258fc0d70895 0xb402d4a358696 0x2c8e10e825e9643 0x2c9616182c515d1) (w 0x96254dc5611535 0xf1c2a34b279556 0x2cae1b482fa9653 0x1502596c21f0545)))) (q (q (q (w 0x17a42e04b15962a 0x4fc0894b2f829e 0xc4425f4b318086 0x10c52f81149667) (w 0x48c09b868b0c56 0xec41f74a5f8232 0x2cde1ec880a966b 0x297e3258a5f0911)) (q (w 0xbea59cc3471639 0x7040d34b3b8692 0x179c2fb8342967b 0xf941ee880a8687) (w 0xf96207880287bb 0x19b43458a250c55 0x286409981290276 0x200e3e58ae08bef))) (q (q (w 0x297a30dc61b0db1 0x1b5c44183490fe6 0x297e203800d0d9a 0xfc41f78011060d) (w 0xc4403784028023 0x1f2c509430793e2 0x2d061858af6967f 0xc1a59bc3df166d)) (q (w 0x297e00686cd14be 0xc1a5a1c53d0b49 0xe3c00686cd151e 0x100a52fc6d314be) (w 0x2a26203841d1512 0x1b443708a5f167d 0x17d42454a5f8dbe 0x1b341a68883071e))))))))) (q (q (q (q (q (q (q (q (w 0x2a3e52f86d3001a 0x13cc0e08983034d 0x2a3c24e834d09da 0x297e00686cd14be) (w 0x1b3424485f70d91 0x207440545f7801a 0x245c2fb481d869a 0x297e3698a5f0bef)) (q (w 0x5c41da80a11451 0x220c19b834705f6 0x2a3e0c486d7060e 0x111a03ec07d00ed) (w 0xcdc3ec4b3f8702 0x1b5c5a3c307168b 0x1b342fb83111666 0x297c24f86d3001a))) (q (q (w 0x14940d684e08bef 0x17bc0bd815109f2 0x152c2a68581096e 0x299c265839f0736) (w 0x1aac36586d50dba 0x156436c850b0922 0x156430d41518b0a 0x1b7c36d85850dc2)) (q (w 0x11b20d6ca5f0bee 0x7ec2e345f785e2 0x299e1718a5f83ee 0x1b22076c30b01d9) (w 0xd944e24a999532 0x2c461e28b109693 0x17d636985f50911 0x136c24c80291629)))) (q (q (q (w 0x187400686cd1697 0xccc1c34b4d907e 0x28d4582830d0fda 0x2c7a582c499069a) (w 0x1a2c08e866d08ce 0x15125a7c043078e 0xbec2a983bb14fa 0xe241868347113a)) (q (w 0xe8c3158b4f0716 0x1b442448487071e 0x1b3436b85f5169a 0x6b436e86d3001a) (w 0x1b240998a448beb 0xe8c3158a75148b 0x343668489090e 0x1b7436c855b0f96))) (q (q (w 0xd3455c86da94eb 0x2d3c52283890d8e 0x121c1c783a30c56 0x1b7400686cd0912) (w 0x1b4436c855b0f96 0x1b4c37085f514ea 0x2b9421c45f5835a 0xf140508400948b)) (q (w 0x3b607683fc94eb 0x2b961e380e1089d 0x1b6436283111515 0x1872545c55b0abe) (w 0xc443d786d11622 0x245c20e864b1516 0x2d3600686cd080e 0x3b23e4c3490f91))))) (q (q (q (q (w 0x3b600686cd078a 0x4e25b80130609 0x10743258a8b0b75 0x1b342038917060b) (w 0x2a2e5a687cb001a 0x1b5c3d7899115b1 0x1b442c58a8a9323 0x245c07686db1322)) (q (w 0x1b342fa84070dc2 0x3b60d686d3001a 0x2cca0d6c349070d 0x100229cc9f10a72) (w 0xd4c44145f5878a 0xbbc17a84249323 0x2d362a485449517 0x14da5a7c2230551))) (q (q (w 0xe142244b51840e 0xbf44994b53880a 0x3b4228881c96ab 0x2c7a5abc00d0d9a) (w 0x15643704b59878e 0x146451c4b5b8dbe 0x1fcc370864b0b76 0xe3c44183070692)) (q (w 0x2d6c36e86d7091a 0x161c00686cd0d9e 0x28e636986d10dbe 0x28e424f8b47097d) (w 0x3436683110dae 0x1ac5144a398d9e 0x28e44014b4780e6 0x200e3688b5b0dbe)))) (q (q (q (w 0x6da51cc407060d 0x1f2c37084830832 0x136c51c86d90dba 0x1b4422986cb0daa) (w 0x3436680ed0da6 0x2d7e52a87d896bb 0x186c20386d70622 0x200c5ae86db093e)) (q (w 0x3436686cf16b6 0x186e36886df0b0e 0x42401cb45097d 0x1b2c36a85e70bda) (w 0x2d161d88563001a 0x11545a2839f0919 0x186c36e84b108a6 0x1b4c07686df0da2))) (q (q (w 0x186c2b1858714b6 0xfa448b86d10dbe 0x202a30dc6d30c36 0x1b3407684510786) (w 0x28e42464a5b801a 0x2ccc2638a8f071e 0x1b4c1888a5b093e 0x296e00686cd0c36)) (q (w 0x286a547cb570c35 0x161452d86cf0ac6 0x286e36f8a8f0db6 0x207436d81510919) (w 0x1b4c00686cd0dc2 0x286c30d80ed08a2 0xdac17d41518dbe 0x29ac17e8a888c37)))))) (q (q (q (q (q (w 0x10642ff86db0922 0x1b7c37089170f96 0x1b4c2418a1b0db2 0x5460768151079e) (w 0x8be2f78615045d 0x1b122ffc8271321 0x4c3e348279476 0xdac1b388828027)) (q (w 0x14fc4238b250b4a 0xbbc17a87d91562 0x11442ff83110dae 0x3b436884570cda) (w 0x1b340a88b110da6 0x2c043ec45ff801a 0xcc419985388f8f 0x154c3e382ef1322))) (q (q (w 0x2c4418886d70bfe 0x209c00686cd02a2 0x1b6c2c589150dc2 0x14e636881511622) (w 0x162c29c84070609 0x1b3458886db122a 0x1b440a886d3001a 0x2d2c30e43058dc2)) (q (w 0x343668305107e 0x8ba182c6d102a2 0x15f229cc48d073e 0x171c13982df0462) (w 0x17c442c81f703f6 0x114c22a84830832 0x132c29c84cb0ab6 0xc1436c87cb0ab6)))) (q (q (q (w 0x114c37086c90dba 0x1b2c36a86d108aa 0x14ac07686d30d56 0xe3c3fe430582a2) (w 0x28449e86c48a73 0x10a42a4830b080a 0x2d1c24d856f0a82 0x1b841a387f30c96)) (q (w 0xf04223844b1016 0x114436986d715b2 0x1b34182815101da 0x38455d45ff801a) (w 0x3b422883c70896 0xc140a88b050db6 0x17fc41f800d0d9a 0xc140a88b05122a))) (q (q (w 0x29022ffc00d0d9a 0x11445ab849b078e 0x17fc182815101da 0xc161d883f082a3) (w 0x43a2ffc7f315f1 0x4ec364461d819e 0x2894345462b8c56 0x19b43648a190252)) (q (w 0x1b4c0a880ed08ae 0x544315800d0d9a 0x2a62006c6d30da2 0x34584866d160e) (w 0x1b4c076845102a2 0x360a886d30c56 0xa8a076c8170b75 0x27408841518446))))) (q (q (q (q (w 0x1aae2b18b348c57 0x10ea36ac30b0f5d 0x25c08a46d988ae 0x1f1e24784b68db7) (w 0x1f62413c0430229 0x11c4244483f8932 0x1a34048864c922f 0x112a50cc1290272)) (q (w 0xe5437c4a1b9416 0x103c520c48d144b 0x27c04886eb0c9a 0x286402186e912a2) (w 0x29ae2c586f694b7 0x1132544c9f50c59 0xc444224a8f9416 0x28943744a999086))) (q (q (w 0xd7c1e9822c944b 0x3a4073817d036a 0x32416f887701cf 0xc8437886ad0dce) (w 0x1a3450c893081d3 0x46409981290cde 0x6d606788b482fb 0x65c0e9422d827a)) (q (w 0xd341e3844e86bf 0x227c4fa86f887a7 0x1bbc0be847107d2 0xb2c42085ba9433) (w 0x1bb4371858f08fa 0x1232420c0dd01b6 0x4440a0864d081e 0x11f40be8a5b072a)))) (q (q (q (w 0x10c37488410df2 0x21063778a190c5a 0x210450cc5090df1 0x296e0be848c9083) (w 0x296a55dc5070df1 0x11f437c86ef0746 0x18b443a83e9113e 0x210642086c50082)) (q (w 0x21d252dc9f50ddd 0x1b9257cc5070a12 0x2be437c48419082 0x444067866e95f3) (w 0x113a580c1190262 0x2c161e18405070a 0x2162583c2770df9 0x1ba44a88b09872a))) (q (q (w 0x21624a8c2cb03e2 0xe8c1658b1183e2 0x1014195889c964b 0x3741e18b530802) (w 0x18b4592846f0dda 0x1b940be89510086 0x2be437986fd0df2 0x254642086eb013e)) (q (w 0x1bba57cc41d0df9 0x264326495192a2 0x2d1622b848a964b 0x2c662398b190801) (w 0x2d125a5c1a50551 0x2be42464b5388e6 0x2d4c337822d0c9a 0x2c0458c83c30dda))))))) (q (q (q (q (q (q (w 0x18b443a8473072e 0x2544362809f0082 0x210637788410dd6 0x1bf444f841d1649) (w 0x2be622b86ee92a3 0x101c20784010dd5 0x1bb42378af91502 0x1b9437780dd00e6)) (q (w 0x4fc33781410c9a 0x18b4420806b022a 0x11bc06e86ec9603 0x1224074848a964b) (w 0x1b8c3e28af90562 0x37406d866f0dda 0x245a074cb25019e 0x3a43724917881e))) (q (q (w 0x4bc37240e98dde 0x2c0407480cf0cde 0x11c404f86ea81d3 0x103c238848c95f3) (w 0x103c54c898a9603 0x24404f864d0dd6 0x1bbc0748117010a 0x2c96420838b05fa)) (q (w 0x21040748af9022d 0x25442464af98dde 0x46408b8b25071e 0x1bbc42080e90226) (w 0x4645204b2595f2 0x2c943748af90226 0x3a408b86ef12a2 0x25040f049519082)))) (q (q (q (w 0x2be60f882e09483 0x2c960f481ed0b81 0xb7a5a9c4571501 0x1f42138c2ad04e2) (w 0x8d415447d18692 0x1bcc0af4b57854a 0x2d761cb862c96b7 0xa925b0c2750b8d)) (q (w 0x49c4fa4b6381b2 0x1140be8a8896cb 0x1424362880f0dca 0x16d420386f30df2) (w 0x2aec374832b05e2 0x2a2613b88f882fb 0x28a20bec17d0ddd 0x140c37c4b67878a))) (q (q (w 0xf642a04b698dee 0x101c52d4b6b87c2 0x1bba52dc6f90b6a 0x25443468a5b024e) (w 0x11450c86c494b7 0x28661c58a5b0c5a 0x286452dcabb0dd1 0x2aee3ff86e49433)) (q (w 0x2daa5b6c1a50549 0x2aec3774b6f8932 0x1a3450c838f080e 0x24408b4a1992a2) (w 0x2cd437d4abb81ba 0x26640ba81e4966b 0x283e2958a0e96e3 0x5f459a8b6f0849))))) (q (q (q (q (w 0x1bd418886eb080e 0x286417e86f90a0a 0x109259ac5b50b5e 0x5f459a86ed166e) (w 0x10941fb8ab6884b 0x1bb459b82fb1432 0x5f6379817d166a 0x10960f1893f03c9)) (q (w 0x13020bec17d16d1 0x2544346493f82d6 0x5f60be8a5a9433 0xd4a55bc0470715) (w 0xd9c1a74b3586c6 0x3ea5b9c4f309de 0x78a5bac2c101aa 0x1940804b77808a))) (q (q (w 0x88c5944b7981fa 0x2df62d9857e96f7 0xaa25bfc16b03bd 0x1045ae4b8186be) (w 0xc1243ac6c510ea 0xd0421d43058ac6 0x2e0e18682fa96bb 0x18542a74b85910a)) (q (w 0x227458e4b878452 0x10141858901068e 0x22ec4b283c300d6 0x5840f24b899096) (w 0x26544458197131a 0xe143c188ff12ae 0xf8458e89930a8a 0x2e2417d83df166e)))) (q (q (q (w 0x38406089010e12 0x2d1c47d840100e2 0x1ac202830b05fa 0x22ec4b2884b0786) (w 0x10944c6499592ee 0xe14445816102c6 0x22ec035840505fa 0x1244425844512ca)) (q (w 0x222e14289671326 0x110c445898f0d1d 0x110e23a884b088a 0x1a9c2a085491279) (w 0x259c258849b0886 0x1fcc4b986a9088a 0x22ec4258965068e 0x1a82221c4751202))) (q (q (w 0x259445d8443168e 0x271c59f444388ea 0xed44bf488b880a 0x240445d884b05f6) (w 0xff43dd8ad69327 0x259444589930702 0x22ec48082fb076a 0x25941d283a71096)) (q (w 0x112603584489117 0x25fa270c19b09c1 0xf0c1c389938616 0x222c4b2884b1202) (w 0x2274225488b9176 0x2cfe1ef844a95af 0x28445d4b8985f6 0x263409c882a9717)))))) (q (q (q (q (q (w 0x9bc4078045111a 0x25cc3548b8b12ee 0x16e41fe84050846 0xbc4352869b1202) (w 0x263645d89650616 0x26325c6cb8b12ed 0x263642588bb0786 0xff420284431719)) (q (w 0x23fc53b4b8d9176 0x16d4258849b0ade 0x1a825c7c8bb0b62 0xbf43548b8f0622) (w 0x22741da844b171a 0x22ec480898d05f6 0x222c1a389670d36 0x222e35289651096))) (q (q (w 0x11263dd84491095 0x202c50087bb07f9 0x259c1e18993131b 0x212c4b288bb1202) (w 0x2e3603584009327 0x22ec223844b0886 0x7f429444439096 0xe8c5c8c4cb171f)) (q (w 0x16d435286a9111a 0x222e44586290d36 0x127c03685950a89 0x110c44e83371666) (w 0x27c44c68b8b12ee 0xc4434d89011452 0x22ec4b2888b0d42 0x212c45d83c31096)))) (q (q (q (w 0x222e4a384c68887 0x9bc4458943093d 0x10841f089730f0a 0x2144c685b10b72) (w 0xc444f88b8b12ee 0x2404425844308ea 0x250e4b288bb1452 0x15142a489550f09)) (q (w 0x2e2c4bb84070b62 0x27c404a897300da 0x22ec514844308ea 0x1124441494792ca) (w 0x12fc19b82fb068e 0x26344a18947093e 0x24041888a2913e2 0x250e42589651176))) (q (q (w 0xff42028449070d 0x112648089651176 0x251e4c7859d0545 0x1b4124820b0e12) (w 0x16c42dc878300d6 0x25dc3c2826f010a 0x1fcc4b984051716 0x212c4b28449068e)) (q (w 0x11d448088bb07fa 0x101424d88010886 0x259445d8901131a 0x25fa1fec9431096) (w 0xc2c4808449868e 0x212c45d896507fa 0x25ce036840092ab 0x264c24d8b6b1112))))) (q (q (q (q (w 0x250c480895505f6 0x22ec4b283fd0616 0x1c459f840092ab 0x240444e497780da) (w 0x212c4b283fd0616 0x16d441e498d9176 0x66c272483d8b62 0x1ac41e899489cb)) (q (w 0x212c4bb898d0896 0x23fc221847505fa 0xff44a188fb12aa 0x2e3422744439176) (w 0x212c2218967166e 0x20f2221c9651176 0x112417d447585fa 0x24041fe830b0886))) (q (q (w 0xf0c45d884b12ca 0x26021fec8bb1096 0x125c02389390786 0x2e22221c3fd0392) (w 0x1004202832b1396 0x125c1e180dd013e 0xff402389390392 0x2732221c4430ef6)) (q (w 0x27f44464449813e 0x20f608c81e303ce 0x16e4425c26905bd 0x23ee1da8ad69177) (w 0x112a47fc2690491 0x250e2a289018b2a 0x257a4aac8bb1119 0x110c1fe89390892)))) (q (q (q (w 0x196c08c895492cb 0x1c2406f81170122 0x25424aac3fd0886 0x37c08b8955013a) (w 0x25561fe87090886 0x26437788bb0cb5 0x22ee08c83fd0146 0x22ec4b3c9a3022d)) (q (w 0x223422189551062 0x259c1fe48bb87fa 0x25561fe8443013e 0x45c4b3c06d0545) (w 0x255441880df12ef 0x110c1fe88bb0556 0x268c08948bb8e12 0x22ee22188bb07fa))) (q (q (w 0x113c22683db1655 0x22443c149558652 0x1dec1788ad69123 0x6aa4c6c06b00de) (w 0x2dc40ba899382a6 0x250c24f4995884a 0x263417d8333097e 0x1bc036877b0716)) (q (w 0x25844ca834700d6 0x22ec142809d013e 0xcce1fe844312ca 0x12f417d89fb1121) (w 0x5844ca8333061a 0x16e44b08347084a 0x27c042877b0b62 0xa14035809d0dde)))))))) (q (q (q (q (q (q (q (w 0x110c1fe89651176 0x2734035806f089e 0x206a199c44307fa 0xff408b849b078a) (w 0x206e22183331062 0x1c403984750809 0x265440d87830922 0x22ec1428b47134a)) (q (w 0x20c43bf83fd022e 0x11d622189650666 0x277c40dcb350715 0x263624884ba9123) (w 0x196c3c08ac90f09 0x100420380b3111a 0x1cc4d28b7104b2 0x25942d88b4700e2))) (q (q (w 0x45408b83331062 0x100a4e5c44307fa 0x1e02406c38b101a 0x1e142d8888d1592) (w 0x273620385510cb6 0x22340fe87db13b9 0xbec3c087d10c72 0x269423a838f139a)) (q (w 0x10141858401168e 0xff408b877b00e6 0xccc41889650886 0x7402d8146939b) (w 0xe241a487f3005a 0x1014200830b139a 0x33c03981d90342 0x11d408a81171396)))) (q (q (q (w 0x110c4b283331062 0x19f200ec3fd0ef6 0x45400e80cf107a 0x22ec22183fd022e) (w 0x110e04f83fc803b 0x7600e83331062 0x2372199c44907f9 0x24e41fe8475813e)) (q (w 0xcac18a48bb92be 0xf0c4b2c4050802 0x27361e085469397 0x11c423983330e85) (w 0x2b5a199c939003a 0x277620284010656 0xccc084810b0786 0x11cc3a1874b07fa))) (q (q (w 0x22ec49c801d08e2 0x2cae06e83fc8667 0x275c5c44b359272 0x2e260b7825c967f) (w 0x11c5c5c09d022d 0x222a5c9c3fd0666 0xa8c24f8995061a 0x113c225859d069a)) (q (w 0x16c42dc895b15ae 0x1d745c986eb010a 0x45c048806f00da 0x11c41fe8333008e) (w 0x584126495b803a 0x1bc4a1895a9727 0xccc023811700da 0xccc023844907fa))))) (q (q (q (q (w 0x256e1fe80dd07fa 0x19645cacac90ee5 0x964059888d1352 0x269403885b116e2) (w 0x1cc2008407168e 0x256c2388757022a 0x11c08b801d08de 0x2c824d2c3fd0666)) (q (w 0xa0c0a382f502b2 0x5a405981910852 0x255c3ba419184b2 0x2654275854712af) (w 0x65c0ec81910dda 0x30408a883d134a 0x2d1c03880db0e0e 0xc2c1c080cf0cf6))) (q (q (w 0x45c0398401080a 0x1d5c1fe8333008e 0x74238846f12b6 0x16c45ca888c8323) (w 0x101c0c889df10b6 0x11c08b80730802 0x11c43ab83fd0666 0x256c00e846f0cb2)) (q (w 0x1c1c060895683b3 0x265426d8a2b01b6 0xc4406d80470dda 0xe06039807113be) (w 0x96405981d91351 0x10044d281970702 0x45c08a807100e6 0xff40c88757008e)))) (q (q (q (w 0x74237895b08e2 0x256c3ab809f0666 0xff400e847108de 0x27c5a38110803b) (w 0x646418893907fa 0x12fc263818902e1 0x2bb4039810e82e3 0x18dc32c80430132)) (q (w 0x1dda0ecc13b0272 0x27c08a433384d6 0x209a41ec8490703 0x4ec0ec863707f2) (w 0x4e432c41d9907a 0x20f604c883d1093 0x20f408880730809 0x24e41fe833303b2))) (q (q (w 0x27920ecc7691062 0x20c400e83fd0146 0x76444641918322 0x27f20c8c1910dda) (w 0x19f40f781d9825e 0x10c4d180cf0c72 0xff404f81150222 0x11bc36988311272)) (q (w 0x646446801d0322 0xc6a199c07b0171 0x7c43c0483d878a 0x37431583fc90b7) (w 0x2b7a4abc19107fa 0x444048865b04d2 0x7bc4ab86ef0b72 0x1b4c1fe80430c72)))))) (q (q (q (q (q (w 0x255e1fe8113003a 0x255e4ab8b2b0321 0x2cd44adc09f0221 0x255e1fe895712be) (w 0x26562798b3d09d9 0x195a4abc9570e41 0x43431549a5813e 0x1f3c31a410d87fa)) (q (w 0x4e4134809f092e 0x255c23885b9111a 0x22ec08689510086 0x2444d2410d87fa) (w 0xff44ab8471021a 0x125e44c82e2821b 0xd3445dc84d0ec1 0xff446e819092af))) (q (q (w 0xbf425d410d821a 0xe344aa83888977 0x255618782fa91bb 0xff408680dd0225) (w 0xc440b8410d8322 0x1b4c0f887208323 0x228c4b549a5803a 0x278c08c867d111a)) (q (w 0x4341fe8107003a 0x1ddc135896a93bf 0x11bc0868119111a 0x277c237867b0dda) (w 0x268c067807113c6 0x41c00e80dd168e 0x1492083c10d07fa 0x17742e0496b8992)))) (q (q (q (w 0x277e0f889f29347 0x18da1d5c3690755 0x1b424f2c63908de 0x277a56fc6d308de) (w 0x110c08b4b218b72 0x1e22083c10707fa 0x110e25484ab1666 0x28a256fc01d15bd)) (q (w 0x203618889c1101a 0x2cae3c0846f0ee5 0x9ac450846f0eed 0x2cce0b184b89143) (w 0x131259ec491096d 0x66c4a54b958622 0x1d2c239877a9297 0x4642dc87de972f))) (q (q (w 0x2cd408b4b99821a 0xff404f810707fa 0x2c2e2038b0a820f 0x4341fe810b1395) (w 0x2cfa59ac939020e 0x2cfe2028401061e 0xc3c2014b9b8786 0x2e7e0f881d2973b)) (q (w 0x24e45cb8b9b1669 0xff4083810b0212 0xd7c2784939821a 0x4644508280966b) (w 0x10c4f28adf021a 0x22861fe81071272 0x210412e82611055 0x2c1456f8b2b1142))))) (q (q (q (q (w 0x42408c85b9111a 0x41c49c810d0216 0x7cc595484187fa 0x41c02189e515be) (w 0x16e40ea893907fa 0x21040b0802f0b6a 0x24e4582810715be 0xff408381090216)) (q (w 0x744474107821a 0x1bc08b4841820e 0x16e44ab488f81ba 0x119c22648a18b6a) (w 0x76433c493981a6 0x230c44688a11272 0x41c418895f07fa 0x228642081f308e2))) (q (q (w 0x16e4446809d092d 0x21040f9810d0232 0x20c41fe80df022e 0x125e23888a1020e) (w 0x96413082811119 0xa0608c844f00ea 0x66c12f821d0e09 0x1d840ea81d302c2)) (q (w 0x16d42dc8281069a 0xa06085810903e6 0x127c2278385098d 0x1d7c1548b4f00ea) (w 0x74c0b08163032e 0x11c42da85b903aa 0x1d45c048a183e6 0x16e44508961089e)))) (q (q (q (w 0xa0437581090b6a 0x20c4420849703e6 0x11c41fe810d12be 0x25ec3b248a1820e) (w 0x113c24783ad078e 0x16ac2d88961132a 0x41c4618831003a 0x1bac45088c31176)) (q (w 0x7cc24b81090502 0x4341fe85b50b72 0x2104083883112be 0x7c45cc410988e2) (w 0x258446e41f39082 0x274375428192be 0x1c1406f81171642 0x223432b867903e6))) (q (q (w 0x18d40218141027e 0x43408c83fd0212 0x2104083883112be 0x267c4b3410988e2) (w 0x37c08b81190b72 0x424017810d111a 0x7ce083883107fa 0x19e224bc1f11119)) (q (w 0x20c408c80d313fa 0x11c424b81f31186 0x41c1fe810d1082 0xa0441848a1911a) (w 0x46443b4281820e 0x1baa45dc88d021a 0x4f432b8b8b13be 0x228445d82b10cf2))))))) (q (q (q (q (q (q (w 0x125c0f988c3111a 0x16e42388109005e 0x41c086811907fa 0x9dc3c241099082) (w 0x43408c85b905c6 0x4f432d8109134a 0x4341fe82b10cfa 0x21da0f9c88d0212)) (q (w 0x43408c8109134a 0x95a086c88d03e6 0x125e12e81f380da 0x2236037807504b1) (w 0x74c01782810351 0xa8c1548197037a 0x742da85b9043a 0x4244d2877b1082))) (q (q (w 0x43446183fd01be 0x1df2450c1071062 0xe1424f898502e2 0x1d40cb844f069a) (w 0x7415182a50446 0x43446180df1082 0xbc45086ef1062 0x42408383fd12be)) (q (w 0x1d42ce844a9143 0x20c408688c301be 0x2e04450810707fa 0x21042da85b9005e) (w 0xff406f8109134a 0x41c418810d1186 0x187e30f82a88b6b 0xa0400e806d01be)))) (q (q (q (w 0x16d408b81090ef6 0xff408688c301be 0x45c4b381071062 0x43446180df0b6a) (w 0x76083883107fa 0x41c3b184710f01 0x58c3be401d803a 0x4260378544820f)) (q (w 0x43617d83bb15ad 0xb82140c02f022d 0x1fdc3bb43bb83de 0x13bc1b384f287fb) (w 0x141c1cc8b8e8b6b 0x20c6181837c8fef 0x1b92420c3990a51 0x1bba450c7f51192))) (q (q (w 0x7c44824107820e 0x23c2b583f09177 0x1a4409386309187 0x15ac1f248c98e42) (w 0x255e2838a4a87cb 0x1c4c35280c50d09 0x1c6c01f869092bf 0x16e42d686d892c3)) (q (w 0x269606f82a8930b 0x22d243ec87d0d19 0xec451849e581ba 0xb5c16986e29497) (w 0x26161a0898495bf 0x57a56fcadf10f9 0x22ca590c69f1162 0x57a29dc53b059a))))) (q (q (q (q (w 0x9e447b8b21057e 0x14ec44a868f04f6 0x1a7c0af48b38d3e 0x2e060cf815e9657) (w 0x9ec2ec8b8f8e4a 0x225437f88f704f2 0x2e5e45982cd0a76 0x2e5a5ccc72502bd)) (q (w 0x2e6444a86ff057e 0x9e413d88b3059a 0x5d40ef48b38a76 0x2e5e06d811682eb) (w 0xe5c2454ba18122 0x2bb405981149747 0x1c840648984974b 0x5ca4c2c13d0ce6))) (q (q (w 0x8e44e84ba7808e 0x1b9413e82cf0466 0xaa40de82a293a3 0x8cc127827c9753) (w 0xb4437f4bab830a 0x2eb60b786c901b6 0xb3c5d7c0db0dfd 0x2baa5d6cbad0dca)) (q (w 0x16e42db8aeb872e 0x1efe3df86fe9763 0x4425d9caaf0625 0x2ec438f4bb581b6) (w 0x97c038862a976f 0x2eee24c84c69773 0x2ef639383030e39 0x1b925dfc4990981)))) (q (q (q (w 0x1bfc5cc82cf04f2 0x6940d0818b1783 0x1f1a5e1c1e503c6 0x71439584ef0996) (w 0x6940d08bc0978b 0x2f1e11c82a09783 0xb3c37f8bab04fa 0x2f0c0c28bc10dca)) (q (w 0x1cbc5e287269757 0x2eac13c816f1732 0x5840c28bc103c2 0x2eae2db85b31786) (w 0x1c6c2dc85b714c5 0x13c43958a63867e 0x9ec5cc8bc109fe 0x18c4023802f04f2))) (q (q (w 0x2eae4598bab0082 0x2f060c5818503bd 0x176411c82bf1732 0x1b9416786ff034a) (w 0xcfc36c4bab9756 0x1c7c33984f10e42 0xa9406080df01a2 0x2e640d184ff057e)) (q (w 0xb4413c827b0dfe 0x16b45d586c91142 0x207a36cc8b30b72 0x2e6415f88b3043a) (w 0x131a5d5c27904f6 0x16cc59e4bc385fa 0x150a59ec4cb0b6e 0x132c59e872d1366)))))) (q (q (q (q (w 0x5840b787270936 0x1ca413085b304be 0x1cbc45980970db2 0x2cf639582d10d92) (w 0x2614531844f0e3d 0x11c020871b0c62 0x1d42128111005e 0x1cac59e824f00e2)) (q (w 0x22cc04b86d90e52 0x2eac37f82d10d92 0x26162d68a4a85a3 0x7940f1818b171d) (w 0x298e15f85d89497 0x292c0c28b99171e 0x232c5758630967b 0x16e42db802f0082))) (q (q (w 0x9f2575c7211142 0x292e525827d830a 0x292c0aa80db13a1 0x1ca4459871f15d6) (w 0xb3c37f88a10db2 0x1c724e8c2d10dca 0x1dc1cb83c310a6 0x4640568721052e)) (q (w 0x24431881df0e5e 0x232c0c5818510aa 0xafc59e8b990082 0x37c45085b90472) (w 0xb3c37f88b313a2 0xd42056c2d10dca 0x215622789d7008e 0xa8c1198075167a)))) (q (q (w 0x1bfc4e880df015a 0xb4445086e5059e 0x1c12056c6d91166 0x2bb4381839710a6) (w 0x2cc023862f0e12 0x44408b81190282 0xb1c38b88b30b72 0x87403a80ad10a2)) (w 0xb384be 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1787965338231586822),(4,8295777903114884582873340615868439),(6,95663820357678),(8,6612357715470792692375182931247176),(9,54168495291984462241727274477375045704),(12,954875282531164297),(14,95),(20,134706483552362),(62,7859258829188887683222),(86,101715093749823),(89,55919571413189787833778239),(115,9135411188751258165245873797788206449078548275226),(116,100066229706806),(118,8486466111304243068990),(131,1035927976296177703),(132,134156727500951),(134,8966144560948097646746),(165,10994736881380184383498),(167,194621209395299),(168,133603280773274),(178,10847144907794660253702),(179,10847144912192706764806),(184,1040455772025569454),(186,8486322025807343861928),(190,119309226336310),(200,8523413693780991590574),(206,13282196222757367775272),(214,1058460275534569670),(218,87971601817753),(219,164715443166502209076519946296571892138050),(236,292766414593564689),(249,101167352037527),(262,34458075451054643992690728),(263,1378164162030895155),(268,133605830910133),(278,10671595673),(279,20106967042861848192901968291642802242),(312,2398355985198288732185),(318,101717040857255),(319,12416630936),(320,87421510402063),(374,14794739153262386675778),(386,4243174525351855054870),(387,127008090284239),(388,12027736550504451858438),(397,7748434238013682426006),(409,7969822190145430036630),(412,119308287082633),(417,2150183031385254387290908018622474),(418,12175328519691929477130),(431,6309281903255759478798),(448,118208238706830),(449,100617260548153),(469,121510062260368),(473,1522279352254496851),(477,2398355985747641892881),(489,1094503916765831322),(494,1103511116020621519),(498,3579091736498885025817),(499,1058466323049865375),(510,65889777875698621601808409),(511,8412683686993852940441),(530,1053944579131490446),(531,8670992145571644792974),(539,36876185524866912287866959),(545,125908511481958),(548,120410952949902),(558,247616118703174372530829410332),(559,98417029406874),(560,1026942225773822109),(562,4169401061505434771488),(570,120410952958111),(573,414381198463688735),(585,194620672491619),(586,194621209362531),(587,12349530278),(589,15705358563),(590,16242229475),(591,16242262243),(605,7342335626572483805222),(614,20106703344301110340738612848971055138),(615,126457998663854),(617,891353402645471220991630442568),(618,1675405039931916340),(620,15638003880),(624,36876296268389996135145519),(626,36876296263881447094837295),(637,269902968788159846498022473772),(640,130307833036972),(651,119687788712478638835613742),(668,941305654340223007),(669,12215107647),(670,16443400371),(679,1675403390463148084),(680,14430150809),(683,134706416484532),(694,123314861355260900778098742),(695,133605831139541),(698,302093943945625702691460816978),(705,4169401061505165893649),(712,15053097169580437749818),(720,8966113030801762697370),(730,129207784546474),(734,1751936541212622854),(735,1035945575932575886),(736,14315123789751604543522),(737,282280554242613596177798856738),(738,1842008533760032774),(739,15089887040847405711394),(742,3318037),(743,14499591230488700059682),(744,14647165183078376472610),(745,14794739135668052885538),(746,14499591248083033849922),(747,14610375311811408511034),(748,12617998506),(749,3186983),(750,3186987),(751,3186995),(752,963869287847886934),(754,544971292731129894),(755,14315123807345938333762),(756,3187043),(757,1226685282260015467361762109561884892551757890),(758,3187015),(759,14942313105852063088706),(760,15052993570294320398402),(761,3252579),(762,133605160050838),(763,995415378108162204),(767,8412683683694915084441),(768,508960089509019662),(769,4538425995178212163624),(770,436897547668414481),(774,13318999609771288756258),(775,1058448728514674830),(776,396364600662482975),(777,4464621029226963206169),(780,3579091736498079719449),(781,1067478470241165512),(782,720663362091008142),(783,8633927509641927180442),(784,1053945129088696474),(785,128657021952174),(789,100616052662426),(853,4243174525351855054918),(874,8966104026902922125513),(877,824246703410585742),(983,1094495120471548102),(984,783705507583754289),(985,95667176218673),(986,508960089509019718),(987,126457662546031),(988,1035906536960811024),(989,125359158403281),(990,113813011112078),(991,102266258849855),(992,1094493471136932041),(993,119859250684011),(994,102266795728959),(995,8375353294700285845542),(996,1058459725644046478),(997,15436464239),(998,126458199482487),(999,2398355983548618637329),(1000,1058459725644292241),(1001,118761685926041),(1002,35667370426252419142180911),(1003,15435948139),(1004,1040456873416392902),(1005,126451421356128),(1006,126454038577241),(1007,2398355985197953187869),(1008,10201464921),(1009,103366643826839),(1010,4169256928722756567057),(1011,837722313356206107),(1012,119311240405144),(1013,65894353100627797011603536),(1014,1094503917638443206),(1015,6161744005855139651682),(1016,544999334170386520),(1017,1026940026482163865),(1018,100067235602495),(1019,508963937799643153),(1020,4501537040870480265278),(1021,4501550551669362376766),(1022,436897547735531551),(1023,436897547735801887),(1024,133605831098519),(1025,1040456873416532166),(1026,4353927049037618855995),(1027,4464404833902377828377),(1028,1035907085978312785),(1029,1058466873409683663),(1030,8523422700980246069390),(1031,8412692695292820635790),(1032,1026937277300465809),(1033,133603012305046),(1034,133603012305049),(1035,15436791927),(1036,8966158066798841749654),(1037,8634058125027915120782),(1038,129207382008015),(1039,103366643826847),(1040,269902968788123804504984715298),(1041,33249260347934903160397866),(1042,1094477526137757846),(1043,932333094467453073),(1044,120960977617055),(1045,4169256928722756689952),(1046,981870488190722141),(1047,101167352135833),(1048,33249260492067685570043918),(1049,702623118883528763),(1050,10738720910),(1051,4464643554371925893176),(1052,133603280773279),(1053,932347387044175935),(1054,73450176443267473141342358),(1055,8966176092744169619654),(1056,4169459613797276057617),(1057,14362787959),(1058,15436529783),(1059,1040440377856114857),(1060,8043465016613079097377),(1061,2398355985748178763801),(1062,33249407921889691860066318),(1063,79169199546399),(1064,102266258858047),(1066,70730241067212231190724751),(1067,36574175502948083540893744),(1068,20106865620908193778685512627303874592),(1069,52780920610863),(1070,968374535870169230),(1071,34156212980577554080808998),(1072,118211527385238),(1073,36574359983911165934223398),(1074,4464643552723061112888),(1075,544997684231733304),(1076,1044962122311065775),(1077,292766964349403167),(1078,103914385440826),(1079,968361891486441614),(1080,101167351947414),(1081,932341340871843994),(1082,55011991501149145550733358),(1083,292766965087731744),(1084,436899746758787103),(1085,119861130018911),(1086,837769596852756510),(1087,86322065391674),(1088,2028448957264014187371642338213922),(1089,1040449725382910154),(1090,120410416455834),(1091,8043496567099238236206),(1092,133605831123122),(1093,571996609764096025585397456918),(1094,14161477815),(1095,120410684514446),(1096,70730204160225930347012238),(1097,113261912449102),(1098,10603716667),(1099,117659958960192),(1100,117659958689849),(1101,1040432131183337622),(1102,125359158419656),(1103,117659958714422),(1104,12215238719),(1105,12214599737),(1106,14362271840),(1107,117660227395642),(1108,117658348347422),(1109,100066162303006),(1110,113260301770782),(1111,13825335360),(1112,103366643802285),(1113,101715430023231),(1114,87971601793177),(1115,102815075917977),(1116,4464643520833666670617),(1117,34156212980569307139530766),(1118,133606032556210),(1119,16309330098),(1120,986391133402873998),(1121,3468384250458863493151),(1122,120411020517526),(1123,1058448728581857446),(1124,86871082795041),(1125,819742552953045055),(1126,1062978718233223343),(1127,12214599743),(1128,932341340804694166),(1129,16241320000),(1130,12214788160),(1131,12214788192),(1132,133055269232704),(1133,1094504467595583658),(1134,8412701699742960402574),(1135,1094503917571162290),(1136,968388282987126926),(1137,36876480672772091640733722),(1138,128657491705979),(1139,102266259619903),(1140,128653464559646),(1141,1044962120432017583),(1142,1040432130981970062),(1143,8929260079443331440723),(1144,8486340029205837258813),(1145,8929061886975671803965),(1146,113257147269167),(1147,11678236735),(1148,292764765326147615),(1149,8412701704141745488026),(1150,8929278060856559296542),(1151,35665710034614559717924886),(1152,134704872964250),(1153,16309330130),(1154,4058499894839288782862),(1155,4353823445353052389407),(1156,15704383591),(1157,133055269232743),(1158,8486340030308973068315),(1159,15369707734),(1160,102816686727318),(1161,102816686727321),(1162,15704899695),(1163,436899747228549145),(1164,129206173802669),(1165,35666521691354353029660697),(1166,4464643554371254550553),(1167,36876480528639309231087642),(1168,7342299588977828159502),(1169,716158662750707862),(1170,968361341596418201),(1171,12416630957),(1172,4353683833214512390166),(1173,8486484158686758821927),(1174,4464643554371925639193),(1175,103366643761203),(1176,87971601817750),(1177,113812742193233),(1178,102816753819802),(1179,33249407921889691792883726),(1180,120410080534685),(1181,6604465837232600956950),(1182,544999333096251417),(1183,1044962122311000233),(1184,797172872333721632),(1185,1094495120068591770),(1186,851216067862134816),(1187,986403779665871002),(1188,83567246254135),(1189,302092130261712345670204481583),(1190,837765196256469035),(1191,133605831098555),(1192,12215115830),(1193,990912328639144095),(1194,8523422700980582056135),(1195,508966138500882511),(1196,33249260347934903093248014),(1197,118208238706842),(1198,1062978719844098255),(1199,837756402579406875),(1200,927828388952268815),(1201,4464404833902042415136),(1202,1035946125889749142),(1203,103366643630231),(1204,2398355985198490058781),(1205,1049400842967154736),(1206,1058448728581857422),(1207,35667554709024130099240998),(1208,36574175502955781263065105),(1209,118761685926067),(1210,711635265403674654),(1211,846779544954421390),(1212,1058470172078719165),(1213,36876591447815424003498039),(1214,1067415241476407344),(1215,1026941125658230984),(1216,120410617757855),(1217,120410953302203),(1218,34760196396652087761952794),(1219,116009215451290),(1220,4353683833214512390169),(1221,4353868498943659786262),(1222,35667554925223303646330918),(1223,120960977617083),(1224,70730683825120790760251596),(1225,128655344099497),(1226,1058470170803519662),(1227,103915594293390),(1228,96218677321870),(1229,436897547735916576),(1230,6604465837232668205094),(1231,851216067862069280),(1232,7637677213477405655183),(1233,11031603344631304355874),(1234,986391134678106271),(1235,1103448437078818872),(1236,87421577265242),(1237,1058466323049865370),(1238,1049405241550372920),(1239,95667175825457),(1240,79169199677487),(1241,1103448437078949944),(1242,35188197744665),(1243,537329452481481841116341010582),(1244,972895730905194646),(1245,134702590918808),(1246,1094495120404332698),(1247,8486326530506415726742),(1248,1040449725315760270),(1249,4464643554372999766072),(1250,1026942225639637192),(1251,8412710711340798976150),(1252,118211594494102),(1253,1035948325248549014),(1254,1094498968963571890),(1255,8560329705972183711912),(1257,299617156988200271335037263919),(1258,101716906582168),(1259,120410617782426),(1260,102815746965555),(1261,4464621033075992485936),(1262,8412701704141543784598),(1263,34154552760096273048272921),(1264,126456253759655),(1265,1035928531555958934),(1266,120407261962393),(1267,1035928531287408799),(1268,73449991975806942420074552),(1269,1094477526070509718),(1270,34156212967058508257304590),(1271,1094477526070542490),(1272,1040450275608510671),(1273,2398355982998929932313),(1274,4169401061505165950993),(1275,1094495120471548054),(1276,129207314784410),(1277,1094498968963555482),(1278,292766414593589277),(1279,553978492321464352),(1280,1058466322915647686),(1281,4538335941879778246681),(1282,4353913538238736883774),(1283,968389926616694843),(1284,553991138517336086),(1285,995348850271780896),(1286,1094498968359362743),(1287,124807925784691),(1288,101167352160406),(1289,4464630040274307604542),(1290,1053963273782280396),(1291,986391685037965471),(1292,12214255646),(1293,66196436950019580564799520),(1294,846779546229530781),(1295,36876296263881448235851818),(1296,3579091737048439324689),(1297,34156213111191290935238673),(1298,927841585306673206),(1299,4353868498392762802201),(1300,1040449725517127830),(1301,1094490172064940138),(1302,4501537030423508926511),(1303,4464643547774251966489),(1304,4501442453732627988506),(1305,4501550550020094935102),(1306,129207784661197),(1307,129207784562893),(1308,127008023109721),(1309,4501550550019490693175),(1310,716156463458951310),(1311,932332544308986001),(1312,52896777140671973016698912),(1313,1099011914909311159),(1314,534855082268661278025188073498),(1315,932347937874485393),(1316,986376289995956366),(1318,133604756594739),(1319,4501501001627026833463),(1320,102815746965565),(1321,4464643554371321733145),(1322,127008090284233),(1323,3579091738698310746141),(1324,3579091737048439660576),(1325,113261912383542),(1326,126455716888743),(1327,123616834470152191827386402),(1328,35667112131297494145032214),(1329,12550774954),(1330,101167352135839),(1331,8295785332567955545685831299907616),(1332,4464621033075656900678),(1333,1053942376617959478),(1334,133603012305055),(1335,1094477526137757862),(1336,4464643547774251884569),(1337,87421510402081),(1338,133605160050871),(1339,36574359983911165934452806),(1340,133605831123154),(1341,113813010128967),(1342,120960977617075),(1343,3579091739248066830361),(1344,3579091739248066830365),(1345,3578961118364319547423),(1346,4464643554371254542361),(1347,8486475169637500305608),(1348,4464404826203917377561),(1349,14564376781),(1350,4169459615997507526704),(1351,66196141802114401211973664),(1352,977334451762331680),(1353,35666780062882018711822361),(1354,1067482319605629128),(1355,36875705900513246224801823),(1356,113812809629815),(1357,34760417766588171598618703),(1358,4464621029226963197977),(1359,289712427268365160154757873716),(1360,824256049930616982),(1361,4169401061505434845263),(1362,1044962122311065769),(1363,36875595084923771172503583),(1364,8560329705974331457736),(1365,833201669352685600),(1366,36875595084923220812709919),(1367,127008761258150),(1368,7933054830278254051511),(1369,100615380738099),(1370,2398355985748245848089),(1371,936862535235526815),(1372,4353927056184645763131),(1373,120407194804366),(1374,36875705900513246224801821),(1375,133605830860978),(1376,36574359898330127220858905),(1377,8707921672962785788108),(1378,73450951463264434129682638),(1379,4501537040869876162622),(1380,36574359983907316636852249),(1381,2434149150677748508063339809095720),(1382,2271889873848535090615370251567138),(1383,833232459436720216),(1384,4169401061505166336032),(1385,833201669352587296),(1386,4501537040870748700734),(1387,1026941125658214554),(1388,1094495670428696791),(1389,4353949575832050057275),(1390,3948026620171965292614),(1391,102266796490815),(1392,4353949575832050294846),(1393,120960976576587),(1394,133605361270971),(1395,133605830877365),(1396,810743601982406702),(1398,972895731106177177),(1399,125359158263965),(1400,8375371313497579864114),(1401,118761684885575),(1402,118761685827735),(1403,14497276102),(1404,4169256928723025125408),(1405,824258249557745814),(1406,1094504467595583690),(1407,6420115491735554424864),(1408,436896997979717657),(1409,130307833053387),(1410,8080642292014457733263),(1411,819690870134980633),(1412,20106865620908193778681009027676504096),(1413,118207567044679),(1414,120960977658043),(1415,1040450275608510665),(1416,20106865620908193778685512627303866400),(1417,986391685037965469),(1418,16376553698),(1419,304568917292938240479640084502),(1420,64987511112390551941013536),(1421,4381532836666137127547448691654735),(1422,14765744330),(1423,120960977617053),(1424,56826413414915290053197854),(1425,102816619479190),(1426,117269494144196338226946082),(1427,55314923963835207737901088),(1428,133605831172274),(1429,810742502202261534),(1430,1094478076094898330),(1431,282282369181081190045405478946),(1432,932332544577454225),(1433,35667370430758767548620847),(1434,584378730387581885042152300558),(1435,1058466323519676623),(1436,120960977592525),(1437,8670996651920655474888),(1439,69823878784448976383066262),(1440,118761685901513),(1441,1062970472500002995),(1442,3579091738697773875229),(1443,127008023109787),(1444,1026942225639629000),(1445,1058448728716075162),(1446,133604757094517),(1447,133603213525146),(1448,6604483882421463040082),(1449,3579091738698311016477),(1450,113808983597127),(1451,102816485294234),(1452,133605428519069),(1453,819754099772031030),(1454,36876185524866912287842330),(1455,8523422707028164534470),(1456,1012671525831125987457279295522),(1457,986391685037899933),(1458,4169401061505165942801),(1459,1094501717474140310),(1460,128655075172406),(1461,133605831155925),(1462,1058449279075868826),(1463,1094503917571219669),(1464,1035927981598785678),(1465,1058470171877425322),(1466,990894733097410708),(1467,932341891634348177),(1468,990895282853224588),(1469,133605831172283),(1470,544999332492337208),(1471,1040428282691272873),(1472,8412557569709665771688),(1473,8523422699330979070151),(1474,69823878784447326914666650),(1475,1819518578539003955),(1476,1040432681274695830),(1477,100615985512590),(1478,118761685926043),(1479,6899893027719043416128),(1480,36574175502955780122353681),(1481,6161743979463571816470),(1482,1044962121573064870),(1483,102815008735374),(1484,98967590600768),(1485,8523422703179806228630),(1486,1040450275608436886),(1487,34156212980577554080808974),(1488,102815008759950),(1489,3579091739247462580241),(1490,64987511270050628658970766),(1491,8486434611399444652175),(1492,102816283992218),(1494,8523147950613160525887),(1495,87421576806458),(1496,32342344752912631104413710),(1497,8523413693231168807078),(1498,102815075917974),(1499,539774199473124661045256921102),(1500,824250002012627094),(1501,1094503917571063974),(1502,1035945567341568064),(1503,1094503917638443174),(1504,101716571013289),(1505,127008760971335),(1507,842274847292014762)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb4615481a30c45 0xb2c4288ba915d1 0x93c13d8279015a 0x7745d046d98166) (w 0x13fc27748538552 0x1c4a525c1a113a3 0x1c5c2db83971722 0x45a575c2c70e1e)) (q (w 0x45c459483b9076 0x18bc5758708967b 0x20ec3818b3d0082 0x93c36c816f10a6) (w 0x2b416388b30166 0x67c4cb82a48167 0x20ee22b8ba28db3 0x22cc43a85b91689))) (q (q (w 0x214e05682c90596 0x2d6c37a81930985 0x67c0ee8303093e 0xf0c15486eb034a) (w 0xcfc2278ae500ea 0x16dc1be837b05fa 0x1bb449a802f0b72 0x232c43a866f10a6)) (q (w 0x44408b8119027a 0x1b8c3fa82cb1166 0x2b416382c90166 0x2b416480b30dde) (w 0x2f1a059c8b30122 0x3a445947f58466 0x3a605682c90166 0x214e1cb83a30ea1)))) (q (q (q (w 0x18ba43ac0db0e11 0x1c5c389870f12e2 0xa844b8c2c70b6e 0x7fc127816f10ea) (w 0x7840f2899703ce 0x3a405980ad058e 0x4ec41d49979166 0x18bc38186710e0e)) (q (w 0x16e406d80cf01ba 0x21d40238041058e 0x2cc05682c7132e 0x36c428483b9166) (w 0x20ec05680b31166 0x265e04b8ba49077 0x36c575c70d02bd 0x261622b8984967b))) (q (q (w 0x2b4163883b1679 0x3a413d82790166 0x10345a9483b9166 0x1c1438b85b910ea) (w 0x37438380cf0ce2 0x2b416380b31166 0x2cf605988b301b6 0x1cc12f81dd132d)) (q (w 0x2cf406d885100e2 0x2cc07480971076 0x278a056c8b3015a 0x28c038825f175a) (w 0x1cbc309872a8167 0x3a632887270e42 0x97c13080b302de 0x2ce05180ad00e2))))) (q (q (q (q (w 0x1c3c38b8ac90e25 0xb1c428864f02de 0x97c05685b30166 0x1cc200840700e2) (w 0x5bc02640b38146 0x28a45d3483b92ca 0x19c452b87069167 0x1a2420e8646932f)) (q (w 0x1ddc20e86589593 0x1efe42887be967b 0x28825c8c0ad028d 0x101c58d4a218b72) (w 0x18bc38483971442 0x4642dc85b70e06 0x217402380410222 0x2c6a5d2c0a30166))) (q (q (w 0x28c2dc85b7072e 0x104318871b0e42 0x2e9e163885d008e 0xb1c42e80410c61) (w 0x1c6a5d4c0b3174a 0x44420381191442 0xb1c42e80470146 0x2cc5d38ba90e42)) (q (w 0x2ce3df8ba5058e 0x1b925d2c6130e25 0x1f163e286ff059e 0x256a5d3c6070929) (w 0xf144b24ba9819e 0x2ce05987c49757 0x256a3e2c0db0225 0x774154495b81b6)))) (q (q (q (w 0x2f1e10e825f178b 0x295a4dbc9b70801 0x275c1a84bc98b72 0xb243184351889e) (w 0x1045e38bcb8c5a 0x2cc06d809f022e 0xf0c42a8448978f 0x1bda42ac1a501be)) (q (w 0x2e425e6c7290592 0x45a5c8cbc700a2 0xb245db4bcf813e 0xbc46788cb12a2) (w 0x42c0ee8b23179a 0x2f1c5c880d1179e 0x256c0598855034a 0x20ec591410b8166))) (q (q (w 0x11c5e3805104fe 0x27c05980db022e 0x1d41544051815a 0x42c06d805104ff) (w 0xb2c57440518166 0x36c154410b9732 0x22cc09f883a95d3 0x2c8c4db8117030a)) (q (w 0x28c06d895b043a 0xb4449a810a9077 0x2c8c0c288a1043a 0x228441d80a301b6) (w 0x14605680b300a2 0x1ba2059c04d022d 0x2d345be42d18606 0x22ce4a8853a9077)))))) (q (q (q (q (q (w 0x2d6a4dbc1a516e5 0x19ca5a6cb990592 0x13ca5b9c66f0592 0xb2438f4b7d834a) (w 0x261c1a84b918dda 0x2e445d888ce930f 0xaa40d28bcd130e 0x232c023802f01b6)) (q (w 0x22843e280411796 0x117e29d80db08be 0x2f023e2c5090a51 0x276a5c8c1530356) (w 0x2da5dbc51303e2 0xb045b14bc7802e 0x16ae2d5848c96c7 0x2f2e35385870d31))) (q (q (w 0x29fa55ec58f1579 0x2f3e2078bcd803a 0x16ea5e8c3b10a6d 0xcdc26c48ab9156) (w 0x28a43504bd38326 0x2f5635288ad0a0a 0x2f5e19b832b0fd9 0x11e4110887d1155)) (q (w 0x1a3c51a86990b1e 0x21f624c85470446 0x22ae1a484fd15f9 0x2f6635285090b75) (w 0x54c0d084d9139d 0xbec1df8a7897b7 0x126434f830d1156 0x10ac43e834e877f)))) (q (q (q (w 0x1a6243ec3bf0d2a 0xc4c5ea887d167e 0x2cac0d3816b155e 0x21f61df84990d3e) (w 0x6844e7832d17b5 0x1c4036887d02a6 0x126403a821b0442 0xf1c561432d8446)) (q (w 0x151c1e2831305de 0xefc24c84e9065a 0x21f61e3834e865b 0x151c2cf8a7d069d) (w 0x13bc1df887d0a82 0xcb624c832d0b6a 0xc4c54a84990add 0xcb457e83bf0d3e))) (q (q (w 0x2ec5428648869f 0x88c2a3806f00d2 0x5b40b5868d132a 0x7042aa8b2b030a) (w 0x152424c84f315fa 0x2abc34b88a9162a 0xd3c195830f065e 0x70624c86a9065a)) (q (w 0x1264196c5551629 0xefe1108170869f 0x21ec4738bd90d15 0x1a642c783c51152) (w 0x6841df8547078e 0xd3c59581a30d1e 0x1fb424c84c70312 0x7240b8434f8382))))) (q (q (q (q (w 0x1a2e27f8b2a877f 0x1fb426381890436 0x12641a784ef0382 0x150c2aa868a90f7) (w 0x6241a784ef10f6 0x12640e087ed098e 0xd3e1a683888383 0x193a345c0ad0171)) (q (w 0x2b7a43dc7170826 0x21f6167828512a2 0x22ae20684130cb5 0x22ac334840f0f09) (w 0x1d6420e865691cf 0x29f604e8bb894f3 0x29e64738a790ecd 0x151a542c4571579))) (q (q (w 0x10743974a958936 0x2b7e16386510e42 0x1cba345c0670d15 0xcbc2ff871d081a) (w 0x19c05d801b05de 0x1a2c0a087250e42 0x25c12e825902d2 0x2b4163840712a2)) (q (w 0xa141678adf0f7e 0xb3e16382d30d22 0x1a840e0c1c10d4d 0x78a169c55b0ab2) (w 0x1ef22ffc18f0312 0x24421a9c2ef06a6 0xb2438e468b813a 0xbfc5654adf8dd6)))) (q (q (q (w 0x1a6a565c4a305ca 0x213e42786290276 0x1ba25dcc11d14ad 0x143c2dd4bd5807e) (w 0x2136287884c97b3 0x2f76158813305c1 0x2322465c8cb0a75 0x14b45c3484f909e)) (q (w 0x230e23f88c29193 0x2a6a5c3c4770609 0xb1c1384a9b88f2 0x2106283884084e3) (w 0x1862270c58d09c1 0xb9c1a1461988e2 0x277e16489de8687 0x2b2a4c3c0dd130d))) (q (q (w 0x12045114acb8606 0x2b0623f8ac09447 0x74a5efc4770879 0xb244f94be18596) (w 0x133625184cc93e7 0x263223fc47f1525 0x11f41f7498d8a16 0x2f8e165882a9527)) (q (w 0x6da445c55f1115 0x11bc24441b78a0a 0xf9623883e497cb 0x119223bc4770d55) (w 0x143c270446588e6 0x1aae2378b5289c3 0x287a5a9c47315a1 0x11cc5634a1f8a1a))))))) (q (q (q (q (q (q (w 0x281623c8a0497cf 0x2b02511c5071445 0x4e44034ac18aba 0x2246023889097d3) (w 0x29a24c6c5611319 0x11442254a698a0a 0x2fb60dc888097d7 0x19da5f7c34d11b9)) (q (w 0x25925f8c627072e 0x2fce028825900ea 0x9625fac3031525 0xc542014235846a) (w 0x20c6418871c97ef 0x97a5fcc0cf0c55 0x262a5fdc09d0442 0xd4c18b4bfd810a))) (q (q (w 0x9844328726862f 0x16cc12f8259175a 0x1cac038872f059e 0xb3e163887d112a) (w 0xe241a9c33f17bd 0x2b3e5678254975b 0xb3a5ffc12d0ce5 0xb3e44a887d013a)) (q (w 0x300644a809d10f9 0x300e44a82cf022e 0xa0c0c9892111d5 0x97412f80ad0466) (w 0xbc43e85b90b6e 0x300c02086310732 0xb3c60088d10e36 0x1efc163872b112a)))) (q (q (q (w 0x2fcc4184921850a 0x21f42dc85b70e4e 0x1efc468871b0732 0x20c644a82c7050a) (w 0x18c4418816f1241 0x3004601802f0082 0x225439587bf059e 0xb1e43e82c7050a)) (q (w 0xb3e2608aaf09b1 0x2982418ca210c89 0x18aa2dcc5b90b66 0x20d243ec09d10e2) (w 0x248632088958082 0x13ba530c0970221 0x18340ce4bf3834e 0x18e41cc87468c1b))) (q (q (w 0x300e1d88bde9803 0x30163cf84cb0f59 0x1c82603c9f50ef9 0x1e640af4c098c26) (w 0x2ece5d984c69817 0x2344438c09d10e1 0x301c31e4c0d813a 0x303e0288258980f)) (q (w 0x57a608c09b04b1 0x8440af4c138952 0x174e2e985e2982b 0x11322f1c1a50bb1) (w 0x4cc2454c1781b2 0x306e10f82a09833 0x1aa260ec21d04ad 0x1a5c2a28549123a))))) (q (q (q (q (w 0x87c4f580a100de 0xb1c347853b0b66 0x307e056864904c2 0x104c5c389470d31) (w 0x1bc03580850d2e 0x192410e8b230142 0x1a3c29d86a7015a 0x30863548c1f058e)) (q (w 0x16cc2c084cb0d49 0x1a82611c6a904c2 0x127c29d8c2310d2 0xb1c34781a50a56) (w 0x16cc4d64c2591ee 0x150a4d6c6a904c2 0x5bc595849b047a 0x14ec10f8c1f02d2))) (q (q (w 0x1a3c47b819f034a 0x26b46124c1f858e 0x101c25d8402935b 0x94c35088fd135a) (w 0x16dc2d9816102de 0x23dc163868f034a 0x12ee610853b0a56 0x1a8435484131845)) (q (w 0x23dc29d8c2102de 0x12ec34b80ad0c92 0x101419589c48977 0x12ec35348fd8802) (w 0x26b62098b868977 0xa8425dcc1f0975 0x2c824e2c2c70d1e 0xb1c34788f70422)))) (q (q (q (w 0x8e415f8b2a983f 0xb1c3478c1f1843 0xb1c3478c21138a 0x61425d81de938b) (w 0x14ec4e288f70316 0x271603582a88977 0x14ec10e84bb04b2 0x96260fc2c70d1e)) (q (w 0xb1c347829d00d6 0x308660f853b0976 0x14ec611c21d0545 0x308661082c70d1e) (w 0x95c0b482bb1655 0x67c29d84bb052e 0x1a3c6108c1f11ee 0x28412c4297858e))) (q (q (w 0x307e0b782568977 0x30525f5c3ad17d5 0x308612c825d02da 0x246a612c3030d29) (w 0x28c5c4491b84de 0x1fd45e08c12984f 0x64c0f98c209853 0xa8a615c16d0982)) (q (w 0x117c3274c2d8576 0x1e340af4c2f858e 0x30ce3a5815e9863 0x30d63a681630dd1) (w 0x1e6a61bc2c70525 0x1b1a61cc5130a1e 0x19ea61dc00d058e 0xb1c4264c3d818a)))))) (q (q (q (q (q (w 0x66c28784e2909b 0x163414944e38b1a 0x247e2c4891e987f 0x30f2620c303144d) (w 0xd0423d4c3d819a 0x5840cb81de9887 0x16242c28710988b 0x23c0438656988f)) (q (w 0x58c2b484b89893 0x82c2b282489897 0x4c40968624989b 0xb1c2b2896e989f) (w 0x25be163896e98a3 0x314e06480cd0cd5 0x312432680890dd5 0x47c09186389893))) (q (q (w 0x315616381d2823f 0x57a62bc77b02bd 0x58c3d04c598f12 0x742dd4c5b8dfa) (w 0x27761e089dc98bb 0xdfa62fc48106fd 0x31862898303007e 0xa42631c08f0495)) (q (w 0x58424b4291858e 0x15f425c82611146 0x1f6c3c285a70b52 0xc0c2a484b10f02) (w 0x163401487470eb2 0x15ea632c5890f06 0x1e043ed87850b4e 0x2e3420385490962)))) (q (q (q (w 0x165463283c10896 0x163c3b485890f06 0x1c403689dc971b 0x1da41e085450ef6) (w 0x2e342c487830b1e 0x1d1c1818a7698cb 0x1da42d385a9069a 0x1e042c6877f0b1e)) (q (w 0x16243c18541091e 0x1e146328759171a 0x65c158828c98cb 0x119c06084f10cfa) (w 0x3194223844f0b32 0x1dfc2c787690b5a 0x151410387210b1a 0xf1c5c685890f06))) (q (q (w 0x163c3b485890f06 0xa341118708851b 0x31960398b4a971b 0x319e36981f105b9) (w 0x150c2a2849b18ca 0x1c842d684b1171a 0x165c15588a30f02 0x319a5c6c28d0e12)) (q (w 0x16143bf84ef034a 0x166c5c68783093a 0x1c242d684b10556 0x228c3c08721051a) (w 0x65c4ce82a0971b 0xa3438485a70b5a 0x1bbc0b18b8d1146 0x16b40f8816303a2))))) (q (q (q (q (w 0x1bbc3c087210b52 0x1e0c0708150933b 0x1dfc2c585850ed2 0x2e344ce86d30bc6) (w 0x28324cec28d0e12 0x126c3b48783078e 0x2e3626d858b0b0a 0x97c12c818518ad)) (q (w 0x176403582bb057e 0x2e343bf81a51696 0x68c4e84b8d843a 0x9dc489865a93a3) (w 0x48434d4c6584c2 0x319e32d809d17c6 0x2e34369891304b2 0x319410e84b10f02))) (q (q (w 0x1c243c28721133a 0x24c6334c69851a 0x319463489e11646 0x1e044ce8b8d0da6) (w 0x1c2425887850e42 0x13ac506428d851a 0x38457283c70552 0x2e360d18c1a933b)) (q (w 0x13c2632c1631235 0x48416f4c678696 0x962635c26918d3 0x422636c2210212) (w 0xfc3a3410980da 0x145401f890498df 0x31ce166829698e3 0x1caa63ac0c50521)))) (q (q (q (w 0x1d3a3d9c9b10f66 0x80a4d8c5150a1e 0x6341014c778316 0x151202cc05d00b2) (w 0x1d44b9405d843e 0xc0c288837c8407 0x27560ac89d492e7 0x123263cc58f0875)) (q (w 0x1a5a63dc01d14f2 0xb8408c812910fa 0x1d6416e82611132 0x1a5c44a863498fb) (w 0x31fe08c81290276 0x14a4292839b17d9 0x16241578b2e97db 0x2cbc4898704965f))) (q (q (w 0x2cbc2f187049903 0x31fc171827504e6 0x1d6463e82ab18ba 0x12c440b86b50eb6) (w 0x1d9c3b185050ec2 0x4a44f38696965f 0x226408c87591907 0x2cbc25882dd05c2)) (q (w 0x321e4b38110990b 0x205c62e4c8981a2 0x322e3b185050962 0x20d2641c1191905) (w 0x1f141ca87430086 0x4a409d86970c6a 0x132c3ac82e30232 0x2cbc36787670ec6)))))))) (q (q (q (q (q (q (q (w 0x9cc6408656906b 0x98413a889904ee 0x1d6c6458c85106a 0x176241ac7670d6a) (w 0x2cbe0d284ef0b36 0x9cc640c2ad05bd 0x16240a786070b8e 0x1d6463f8b2f0e0a)) (q (w 0x7dc0fd86cf1916 0x1ad43ad883503e2 0x1d8c3b08767091e 0x321625880ec906b) (w 0x1b3a41ac8350e39 0x1c741658b2f965e 0x1d8441a82c70e0a 0x12142c04835891e))) (q (q (w 0x297c30b4c8b85c6 0x142c6424c8d8a9e 0x19e2647c01d106a 0x4a409986971912) (w 0xb7417182ab0232 0x20940378a0c9923 0x1d5a649c2611132 0x162c3828c9596f6)) (q (w 0x1d942478c8f0b1a 0x1a5a647c8350922 0x4640948c97916e 0x32665f482df0cae) (w 0x2b7c52185971071 0x1c74163870518e6 0x20d42488765191e 0x7c0a54835891e)))) (q (q (q (w 0x20e663f8c82803f 0x7e0e8801f03a9 0x1baa52cc41914b1 0x325c32b4c8397f2) (w 0x323e08c81390252 0x5bc64bc1f31711 0x1a5c64186789937 0xb3c4c981de9907)) (q (w 0xb3c0a98c2a9327 0x2c0b34c2b82de 0x264a005c1d103a6 0x21a40b782cf031e) (w 0x64c64b4c9d9086 0x325e434816f059e 0x327e41a875f091e 0x22643ac8c7f05c5))) (q (q (w 0x592651cc9f1943 0x320452f400f801e 0x1d6c24986071946 0x31fc3b188350d6a) (w 0x59664f88990eb2 0x58452f896f174d 0x79c16f8993055a 0x22640b284db12c6)) (q (w 0x1d6c63f8c9f0dd6 0x20d43af848f0d6a 0x1c143b387630eb2 0x1b3c0f88c7c82cb) (w 0x7424c9c76302ca 0xb3c62e81610512 0xabc15685c702ee 0x1d6c24986071326))))) (q (q (q (q (w 0x20d43af848f0d6a 0x1b3c28481f10e0a 0x142455c876302ca 0x7438281650d9e) (w 0x244c32b41658ec6 0x3244130889904ee 0x1d640b2876702ef 0x264c0f88b2e9327)) (q (w 0x5943b1848f0ec2 0x10542a5857a9327 0x140c62e454b97da 0x2e9e3b18993165f) (w 0x16142c58c950ec9 0x5944c98ba718fb 0x4cc6414165891e 0x2d824c9c1190252))) (q (q (w 0xb8441582af055a 0x1d6c3828b6183e2 0x210c64f86cf0d6a 0x156424a86070ec6) (w 0x5942af8993106a 0xb8a24ac7590ece 0x7c44c984951926 0x156464f87650d9e)) (q (w 0x1d9c0b288430abe 0x59624787590ec6 0x125626085ff059d 0x99613682650b8d) (w 0x1b3a0b2c1650e39 0x1c7456f82cb1856 0x20d43af848f0eba 0x5960b282c70e0a)))) (q (q (q (w 0x1d0a136c4470ead 0x163c3ab834d1612 0x13bc27681a50e0a 0x31fc00e850509ea) (w 0x1d9c26585250eb2 0x1d7c282801d190a 0x324c64845ff992e 0x16342c287050eca)) (q (w 0x1d6464285ff0ec2 0x325c3af8505003a 0x17fe38e8ca10e3a 0x122241ac0d50545) (w 0x17c43ab841508a6 0x1c144ca8b61069a 0x1b3c35a875b0e66 0x9dc3a186571226))) (q (q (w 0xe6c1cf839504c2 0x90c4c9885905c6 0x1d6400e86cf0a12 0x6d432b4b098ece) (w 0x4cc09c86970cf2 0x226441581190252 0x17fc367871d1612 0x2a584c7610eb2)) (q (w 0x2d862e0800b8bb6 0x9b25d3c5091571 0x11441d6842d067e 0x147c244853309be) (w 0x16142a585790aee 0x2e9c3828c930eca 0x59435a875b0e66 0x9cc170801d0a12)))))) (q (q (q (q (q (w 0x1d9c4c9882b04ea 0x2a136c759073e 0x13e438285c10336 0x15c43b285251926) (w 0x9d4136855b0ab2 0x264c415885904e6 0x7428486b50eb6 0x1c12005c7670eb2)) (q (w 0x157c648826d9572 0x1d9c584800b04d6 0x1b3c284801d0eb2 0x97a005c71d0bfe) (w 0x1141a7442d8126 0x13e615582dc89bf 0x205c2ac84990ec9 0x2b4c537451f8ece))) (q (q (w 0x2c24d849f02de 0x14ce3ac871d191e 0x18822a5c3c7131d 0x326c367457780d6) (w 0x226428285090ebe 0x1b3c63f82e304c2 0x17fe3ac871d0a12 0x20e417082af1041)) (q (w 0x322c44c827304ea 0x132c29485250736 0x2b6c3b284990ebe 0x2c38e86b50eb6) (w 0x17fc3b38759003a 0x5dc38245ff8ec2 0x1c743ac87670bfe 0x5de00587610a3e)))) (q (q (q (w 0x740bb850304d9 0x14cc10f857684db 0x32441308899104a 0x127c38e875904da) (w 0x9b6005817709b6 0x114433c8b590ead 0x2fb4244845908a6 0x8ac13a85710ae6)) (q (w 0x216417082e3073e 0x1d9c2af87591326 0x140c24f826d0b62 0x1ccc005817709b6) (w 0x2e38e86b50eb6 0x1d920bbc4bd084d 0x17840bb896f065a 0x68437588990e0a))) (q (q (w 0x5840b7816b034a 0x1d0c02281e303c2 0x79c28285070ebe 0x7f431a81f10d9e) (w 0x5de3b0871d0016 0x1d0a136c0410225 0x12dc180816116ee 0xc06265816514ee)) (q (w 0x13ea196c17718b9 0x119c5ac442786c2 0x1d9416f82b10cf2 0x22642c785890eae) (w 0x1d6463f8c97065a 0x2c38e81f10d9e 0x123420a8426865b 0x1d0c1ca895708ca))))) (q (q (q (q (w 0xc040b081e3008a 0x5943ad8733096e 0x7f431a81f703ce 0x1d6463f801d02ee) (w 0x1c7400581f10d9e 0x5963af87670996 0x2b6c3b24301865a 0x7418081650932)) (q (w 0x32620b2c76102ee 0xaec2f081691132 0x17640ef82ab057e 0x1d640b28705034a) (w 0x7c436781e70ece 0x5963b0871d0016 0x210c40b851f192d 0x7c4367876102ca))) (q (q (w 0x2b540b2c71d0016 0x16345974177803a 0x31f40bb430182ca 0xcb6180870502ca) (w 0xf1c07085a10a95 0x5dc2c587570446 0xcb424f83010e0a 0x1b3a0bbc16509b6)) (q (w 0x1c7400581f1193a 0xa140bb816509b6 0x2752180c177102e 0x125c0d58221085a) (w 0x126c421816f03be 0x79c1428301093e 0x1c7400581f10d9e 0xc060bb816509b6)))) (q (q (q (w 0xcb64218c97102d 0x42403585970545 0x88c421816f1646 0x1c14196849f0936) (w 0x59426d81770602 0x1c7400581f10d9e 0x59619f86008017 0x2e5a005c00b0ec5)) (q (w 0x27412f817783ba 0x2b7c163870515d2 0x1c7416586cf18e6 0x1c1456f821d0016) (w 0x2a9a005c00b058e 0xb1c16f4301858e 0x10b616385ba865b 0x16f227dc0910c39))) (q (q (w 0xb1c402408d811a 0xf361e684d48a3f 0x247a26ac5db0b81 0x16343b04533858e) (w 0x1ef41d583888ae3 0x15de2c6842c8757 0x25ba2d0c5890ec9 0xa3a2d8c1cf0b5e)) (q (w 0x53c25b428f858e 0x1ad61638bd88bff 0x75a3adc5e90925 0xf3429b4839807e) (w 0x17a430b84930a6a 0x17fa1e6c5c10b8e 0x1a5a249c2650c0e 0x12645d945359892))))))) (q (q (q (q (q (q (w 0x17542fe841e8bff 0x6ec0e284f0883f 0x181e2ac87648bfb 0x2b9a44cc1931549) (w 0xaac435491f8932 0x16041e8854e92df 0x132c3e249938afa 0x2a96228846494ef)) (q (w 0x2ca2553c2c70ff1 0x284c3b24ab98442 0x2b560b4849695a7 0x1e6a19ac335016d) (w 0xb7a56dc7d71212 0x9ac3374adf84d6 0x15742b187ac95cf 0x2c2610385e495d3))) (q (q (w 0x258a49dc1611275 0x2145c34b2983de 0x2e9e17e84c496ef 0x2f6617282e907e9) (w 0x102c204839d0be1 0x99c0fc82e297db 0x12241f584389857 0xade2e982b698fb)) (q (w 0x174e244842f1411 0x1f5263fc4650df1 0x15ac4834c818606 0xbfc205898a920f) (w 0x24ee49d81de85ff 0x1d42641c5030ee5 0x6a642c50d0a06 0xe54320401b8676)))) (q (q (q (w 0x1eaa429c8530c66 0x122c24483a3081a 0x15ac2b386f49917 0x32460ff81e0991f) (w 0x1ba4649cb530df1 0x2f565ea868c992b 0x193264ccb530e35 0x1942583c949160e)) (q (w 0x2e9a4dac949136a 0x22c3244ba782c2 0x192a64ec3e91892 0x78a64fc6510596) (w 0x1e92650c20102d2 0x13b2651c5870b16 0x23c5c34b3b9676 0xafc15d8c56994b))) (q (q (w 0x32a622b8be4994f 0x20aa23bc2fd08ed 0x169c63e4cab84d6 0x240c3ca4c7d8b76) (w 0x32be2c5877e995b 0x75a1afc35f0541 0x16143a94cb1805e 0x1e540af4cb38e9e)) (q (w 0x2a360f88a8c996b 0x1d3a65bc8530919 0x1d4265cc7450b16 0x18b265dc5150a12) (w 0x16aa65ec64504d6 0x13a458145ab872a 0x2c0e2c287a889d3 0x1a8a65fc5850f19))))) (q (q (q (q (w 0x11943954cc1940a 0x1a1406387729987 0x6bc0bd82b6998b 0xacc16f4cc78456) (w 0x116c22c85f09993 0x3342c78c7c9997 0xa4c0e5887698fb 0xc0c59941cb8b52)) (q (w 0x2cce4fe86768527 0x19ea666c16d092d 0x128c2bd47df8fbe 0x157c34444a7894e) (w 0x171c5f64ccf8cde 0x334613189fe97db 0x92a669c12911f1 0x16143ba41cf839e))) (q (q (w 0x1d9a651cca30ee2 0x3f2569c75715a6 0x65c5f040fd804a 0x1f2c24c891497c3) (w 0x335e06686e299ab 0x1d4a66cc02701f1 0xb1407e4cdb8b12 0x1fc16180fa81fb)) (q (w 0x25364a687a699bb 0x31c266fc24518e1 0x15643a94ce198b6 0x9e410a8c1099c7) (w 0x339e10e883499cb 0x1792674ca330ef9 0x16143534ceb82c6 0x4cc09d862699db)))) (q (q (q (w 0x2ba4303876699df 0x9ac20685808c0f 0x1e8c2c5877299e3 0x32062b58c8099e7) (w 0x2caa67ac5e91649 0x1a2267bc2bd0572 0x9ac3aa4ae795ce 0x9ac6054cf98dd2)) (q (w 0x15a43754cfb96b6 0x1192375cc8f0ebe 0xb0c5754cfd88ae 0x158c3cf4cff858a) (w 0xb82485c90b0ebe 0x156c3504d018596 0x4cc33b4d038d52 0x1e3c39e88809a0b))) (q (q (w 0x61c0b948818d7e 0xbec27e8b3a9a0f 0x342646a85ba9677 0x19ca685cb870e3d) (w 0x66c5564d0d823a 0x343e22b8672955b 0x57a688c5890dfd 0x15943464d138376)) (q (w 0x158437a4d158d4e 0x16346184d178aca 0x16343d24d1995d6 0x1d8268dcc470e2a) (w 0x16ea68ec7650b0a 0x16343a74d1f908a 0x270c38b4d218e06 0x262a4e1c70f0e26)))))) (q (q (q (q (q (w 0x1bb2691c303081a 0x1e9a692c7770abe 0x1a3a693c7170b1a 0x1dda694c6a30b1a) (w 0x1bda695c7a70b16 0x1e8a696c6e30b1a 0x1a3a697c7130336 0x1a9a698c703007e)) (q (w 0x163c34c4d338b12 0x28ec3aa4d358d1e 0x157c38b4a3b8dd2 0x15743aa4d378dc6) (w 0x34ee09c872a9a73 0x163c38a4d3d8cca 0x48c3284d3f8b0e 0x16243ba4d418252))) (q (q (w 0x19226a1cd3f0e0e 0x193a6a2c1290272 0x1eaa6a3c6590b1e 0x352e37c8d498abe) (w 0x353632c85870ccd 0x353e376858f0dc5 0x2242dd840f0ba5 0x35461618b988ba7)) (q (w 0x1e726a9c79102bd 0x2b4423f8d558606 0x195420e87549aaf 0x356e41684889ab3) (w 0x2d72676cced0d45 0x1db40af4b5d8b16 0x357e20e87169abb 0x189a6b0c63b02bd)))) (q (q (q (w 0x313e6278647026e 0x193a6b1c4cb0e4d 0x11943b94d5f9abe 0x35641ca87e09acb) (w 0x19226b3c4890916 0x18926b4c127026e 0x18a66b486290246 0x1d5a3a1cd390e85)) (q (w 0x19e269cc7770aba 0x1eaa6b4c6890aba 0x1a126b5c7630aba 0xa926b6c665025a) (w 0x21fc2264d6f81a2 0xd344ca4d71869a 0x1e8c2c687129ae7 0x35de181847e9aeb))) (q (q (w 0x355e20781231aad 0xe7c1ad83d5045d 0x16343cd4d798fe2 0x12f42024d7b8e1e) (w 0x1c3c2ad87169afb 0x360617a84289aff 0x360e2ac855b0f3d 0x2d7a6c2c5610f59)) (q (w 0x12c418884431006 0x360c6c287a096bf 0x12fe25584be9b0b 0x1eaa6c3cd850b75) (w 0x362e3d48d898ab2 0x1e72671cce30ea9 0xc442014d8d8ac2 0x15c62b887049b1f))))) (q (q (q (q (w 0x3646381858f0e89 0x10a2503ca070e25 0x364e20084050656 0x2e9638b8ba50e1d) (w 0x156c2468d790911 0x31c3834d798996 0x28460498a109b2b 0x2b863d48ae10ee5)) (q (w 0x365e0b6818f0981 0x1e226ccc67f02bd 0x103c3b14d9b8ab6 0x159c3b14d9d8cca) (w 0x103c3824d9f8f3a 0x2e943274da18c9e 0x368e2ad87a6974b 0x303a6d2c0dd0c55))) (q (q (w 0x7243d94c0f8146 0x32761218c9c8f67 0xa5267fc2c119fd 0xb1c61f4295858e) (w 0x25ce23e8972987f 0x2a1256ec47915b9 0x4f427d4a8588de 0x287e2c58a1e89f7)) (q (w 0x31823f1c06d0fc5 0x15ac631447d88fa 0x24762ae891c98c3 0x2962631c2c918d5) (w 0x88c4ce447388e6 0x1f3e16587ce933b 0x33c252cc2c91855 0x14446404c2b8abe)))) (q (q (q (w 0x8d611c823498d7 0x246a306c4a30c19 0x163435a491b8abe 0x109e25284268d6b) (w 0x2ee2546c5151519 0xb2c5944bb988de 0xa4e28882929653 0x2ab2640c2d51955)) (q (w 0x14540e94aad8b16 0x33c616489629957 0x322a516c4811459 0x11bc182447188e2) (w 0x322e16a824c860b 0x2d126d3c55b0b01 0x12045634b4588de 0x8be253822e8903))) (q (q (w 0x1502237c46f1425 0xb5c6304ac78932 0x31361638c4c98c3 0x2d724edc50513b5) (w 0x159c149447988f2 0x2ab61638aac8527 0x2a0a5aec2c717b9 0xb645164a83859a)) (q (w 0x72e2db81ca945b 0x19125a2c11d1689 0x1df231ac6350aba 0x30943504bdd851a) (w 0x36a62c4862e984b 0x16243274dab8c86 0x193a6d7c6671b5b 0x18da6d8c6630b1a))))))))) (q (q (q (q (q (q (q (q (w 0x1c126d9c62f0b1e 0xe644b9487b90f6 0x36de03785469b6b 0x198a5eccbd90e65) (w 0x231a3b0c7610826 0x27d438448c782d2 0x36e616387130c5e 0x1c16382840d0e11)) (q (w 0x1edc3ce85110ea1 0x2e1a6ddc5bb0f6f 0x1fe43d04dbd881a 0x1df428887469b7f) (w 0x370e10e8c0e9b83 0xbea6e2c3c1088d 0x12942704b0f961e 0x89c0bc820d0942))) (q (q (w 0x2ab461f81d70366 0x334287819b109a 0x1286286874c841b 0x1386387858f0edd) (w 0x2ab638985050e1d 0x371e3c085050ef9 0x77a147c197051d 0x103462b4dc98356)) (q (w 0x1a3a6e5c5e11816 0x162465a4d339a66 0x16243c14aeb95d6 0x160c31e4dcd8e12) (w 0x160e28286610efa 0x301a6e7c5890e25 0x10343c04c078a0a 0x1c5a6e8c7ab0ec6)))) (q (q (q (w 0x37563d68dd38b12 0x375420685a10e09 0x205c6df45a19b9a 0x1c1638287169b7f) (w 0x21ec693858d0ec1 0x375e13086128ec3 0x1c246ecc58d0efd 0x37764ee87769bb7)) (q (w 0x32aa23cc0c908f1 0xb1c1064ddf806a 0x12ea6f0c03f041b 0x14443e4de3843a) (w 0x379624787ee90fb 0x379e3d585050f41 0x1f826f4c2210975 0x364a6f5c7dd0a0a))) (q (q (w 0x884050854507c2 0x23126f6c3c514ea 0x9dc5f14def8142 0x35046a286909be3) (w 0x37d6505898e9be7 0x16a6fbc1370c61 0x37d202dc05f01e2 0x4e432740f180de)) (q (w 0x26fc4f54df58dfe 0x9dc3094df9843e 0x37f609f862a9bf7 0x37fe02283170715) (w 0x380610e80a113c5 0x1cac166868b052d 0x2b44894e03815a 0x244c4f08b229c0b))))) (q (q (q (q (w 0x50445b4e078126 0x382e4cf82a29c13 0x25c251ec0411479 0x25c51e862f03fa) (w 0x383603a825e92e3 0x2c8a707ca0b1015 0x2744dfc21d137e 0x95a709c8f71c23)) (q (w 0xaa45c781691bae 0x3856036806b185a 0x369e12c82611b4d 0x19442658e15043a) (w 0x5a46eb82549c2b 0xaa46168b8e9baf 0x1c7c4c28672971f 0x2e3c06080e101aa))) (q (q (w 0x385670a87269c2f 0x95438e81691c2d 0x2b4049821d1bc6 0x339e1608ce69c2f) (w 0x194270ace171c29 0x1cb470a841d1c0a 0x385e02081469c2b 0xa8c08b81110582)) (q (w 0x386610e809d01b6 0xa5c70c80ad0d15 0x165c0844e1b859a 0x155402e4e1d8fc6) (w 0x375c5c7828300e6 0x1c9c3288e1d104a 0x20ba412c21f1c36 0x385410f8825015a)))) (q (q (q (w 0x2e92412ce131c36 0x2e96163864f04ee 0x2e9404b8a3d1b71 0x1bfc16682970f7e) (w 0x357a5d2c2c7104a 0xb3414b82c712e2 0x2984067867092e3 0x2e9408c8df50266)) (q (w 0x1bfc166829712e2 0x1efe16388250f7e 0x1b7414b8e031c31 0x1cac38982cb059a) (w 0x1efe16387bf104b 0x1c7a4b8c58b0e3d 0x355c2e9871b1356 0x1ac03786210e3a))) (q (q (w 0x274348821d0142 0x1f2c32887270ab6 0x355e0218116974b 0x25e458e4db981b6) (w 0x38431082a3069a 0x36e434885d30e3e 0x380438e8ad10e36 0x2e946fc849d043a)) (q (w 0x156c3e589f50c62 0x2e96328841d0e4e 0x36e606d82c1190d 0x4640968df30ce6) (w 0x308a5d2c651174a 0x381c5d24dd78582 0x13d42d24ba58f7e 0x8747054bb7976e)))))) (q (q (q (q (q (w 0x1efc0068ba503e2 0x191c5dc86589c07 0x1e7a705cdf10c92 0x382a237c76f08de) (w 0x380c07080d501b6 0x382e5d287bf001a 0x382e7058e0114f1 0x4e46f98db90c8d)) (q (w 0x2e9470581190266 0x384e5f082a89c17 0x12242a48451176d 0x11bc4cf800d0fe2) (w 0x340f880931bf2 0x2e943e58e0301c2 0x1e52237ce0b0f7e 0x384569499f997e))) (q (q (w 0x380c0498df91c02 0x1efc3e5846f081a 0x375c335446f9c16 0x4cc08c8e0b14c2) (w 0x2b4e5d2846f0252 0x2b4c06d80d50cd5 0x2e9423781330252 0x2fa4703866488df)) (q (w 0x1cac3df8c230556 0x37e45704ad388de 0x1f2c569806b01c2 0x11bc3ce855b0f7e) (w 0x19743298d7888df 0x3f232ecbe304ee 0x336c3814ad395de 0x2e966fb865095c3)))) (q (q (q (w 0xcfc1a6894b0e51 0x12246bc8451089a 0x23124a5c7230e32 0x2c32888c58136) (w 0x2ede203840d083a 0x1ca465fc3d30e59 0x32644a5858d0b12 0x34402871f176e)) (q (w 0x3ea4a5c55b0dfe 0x5c57780fd1aa2 0x3da5dbc725002a 0x9ec0af8025058a) (w 0x1ec5db80b504f2 0x1a44049811d0ce6 0x4643158df3109e 0x1efc39287271296))) (q (q (w 0x2a4a5c46f0f96 0x2ede203840d14ea 0x19746d9814114c1 0x350c2958bb713ea) (w 0x29b46d5465d9466 0x10c0a086549933 0x27408881171932 0x1f141308277072a)) (q (w 0x132c0f88be313ea 0x36bc1e18aec9933 0x103420e8bb70016 0x28cc32e8c99080e) (w 0x1ec0a180b48cbb 0x265c2c787de9933 0x24c12d8d071932 0x350c6d98d470442))))) (q (q (q (q (w 0x36bc1e98db08fbf 0x35cc68d43d38caa 0x17a409c813093a 0x62452e833d015e) (w 0xc6403b801702e6 0x8841e3810d04b6 0x1d3c3a989f913ba 0x1d2c319858d0b12)) (q (w 0x24c409804f0e06 0xe3c1ca87df07a6 0x27d43e2826104ee 0x28cc26581f117c6) (w 0x350a086c00d0cba 0x10340058def14ea 0x436519810d080e 0x2846f682211079))) (q (q (w 0x1c3c40287cd1b06 0x101c53a41738ede 0x16ec35587cd1b06 0x5ce3b781730d02) (w 0x282c22583c71b0d 0x1f74462800a8313 0x5cc0c48407081a 0x112c5db8a0a82e7)) (q (w 0x16243b7879f078e 0x43438781730b1e 0x1efc4a5846f0f96 0x3ec161815e821b) (w 0x5c0b9caef01fa 0x32640c4c07b002a 0x213c34f866b0126 0x1604130862b1be6)))) (q (q (q (w 0x1214265855b0232 0x4a431586a114ee 0x7c408681190266 0x4363df800d1296) (w 0x101c20684010015 0xc66686869084b7 0x434038806b13c5 0xcf65998702821b)) (q (w 0x8841e9c3c71285 0x16243b987a9090b 0x1c4c519865d8b1e 0x374067882c8fbf) (w 0x1a141588b269027 0x163c3b9883d81ae 0x1f7c038806b1466 0x1c4c39587bf0f96))) (q (q (w 0x11be086879d08de 0x4a43428bf90d49 0x11bc3efc1190266 0x351a086c10d0e56) (w 0x9c4533446f9bf6 0x23163fe839f0be2 0x2c8a4a1c3b70a89 0x2c403b494b8142)) (q (w 0xf1453a8de91bda 0x2842dd8d830442 0xaa24cbc7bf01da 0x29760d28a0b843a) (w 0x11ec22a84531189 0x16fc19f834d0ede 0x160c3508277008a 0x2b6c049809d0cc2))))))) (q (q (q (q (q (q (w 0x1e1c39c86bb0f6e 0x88451545838a0a 0x1f5c1d688ef118b 0xd4c2df4a678f6e) (w 0xd4c5b287b886a7 0x1edc3b780cd14ce 0x11460347b98a0a 0x1a843dc834d11ba)) (q (w 0x1edc005858311a2 0x2ab428287890e4e 0xb8a2c1cadb14ba 0x1fca28ec48d0a3a) (w 0x198424e8203146e 0x98413b8de904b2 0x2b6c2c180a10a3a 0x14143c487270f6e))) (q (q (w 0x12745a08b3a8b07 0x2c3dcca750aa2 0x160c203840d1bd6 0x2b6c3db85050f12) (w 0x160e08687bf132e 0x23762a1859309dd 0x2c8c4cbc16902bd 0x2834521806f095e)) (q (w 0x1ca42c2872c94cf 0x8740788ace9667 0x267c0af8169081a 0xafc5338ca31a3a) (w 0x29746118c2d0936 0x1c7a078c5a7043a 0x11ba567c6ff0b1e 0x8845678da70126)))) (q (q (q (w 0x11be20684cb1a86 0x2cee24d8ab91a35 0x148a50dc0751435 0x11427a8dab0746) (w 0x16a41a685bf09da 0x16243814b65893a 0x2d945a98ae0976f 0x2cec50d83d315c3)) (q (w 0x3c4005840d08de 0x299c4cf40f18996 0x126c15f816902be 0x29746118b23185a) (w 0x25921e9c0a1043a 0x1f0c11083c51456 0x2592237c0a11a86 0xf0c59d844f069a))) (q (q (w 0x11be05083d308de 0xafc2c28a670f3d 0x308c616849b0f36 0x1e7a50dc21d14ba) (w 0x1c3c2708589090a 0x160c23780f11436 0x343c38f40f1821a 0x28ac26d849a890b)) (q (w 0x286e26d8a2a8b07 0x1141a98dff11de 0x2b441c788090e9a 0x1c4060876f091a) (w 0x3c4039806b04b6 0x1efc08687fb0ebe 0x2b6c70787b686a7 0x205c1a988098b76))))) (q (q (q (q (w 0x3c4039806b04b6 0x14742dd43538f7e 0x160e2c185468a3b 0x2594130851d1b06) (w 0x1fec39383530976 0x1c4035807304b6 0x9521a9c0f10f7e 0x12b40af81691782)) (q (w 0x176427782bb057e 0x1fee24e8ca3034a 0x126c0d285970bb1 0x3843fd8a0d00ba) (w 0x1fee039806b00e2 0x23be12f8de50a8d 0x2b4668d8ae11a85 0xd34405859909d9))) (q (q (w 0x350c68d8ad112ca 0x16a426588ef093a 0x2c9a477c25b0b4e 0x1c9c27080d711e2) (w 0x1ac03987fb11de 0x1efc078835300e2 0x4a433540f1821a 0x1a5218cc3190266)) (q (w 0x112a1a9c71b0252 0x2b4c5cc48ef88ce 0x2b4c5954ad18e4a 0x108c56881290d3e) (w 0x5a425c82fd0806 0xc64427811902c2 0x1a8225ccdf30136 0x5ca568c7270252)))) (q (q (q (w 0x2e400a8017121e 0x103443282611932 0x5ce2ad807b0016 0x24c50884b904b9) (w 0x243e08c862b1be6 0x12e4569ce0d04b5 0x243c130827910ca 0x156c28284cb02e6)) (q (w 0x37cc0498319109e 0x18ac56881190c56 0x5ce0788119021a 0xce605c83390169) (w 0x4540b48041189e 0x1ac0328bf904aa 0x1034432826100e2 0x43407881730232))) (q (q (w 0x11c4b244b98ab6 0x2c04e811500e6 0x4cc5fc8680921f 0x46448784b90e4e) (w 0x12e608680f102e6 0x2192487c0d50631 0x96c568855b0706 0x12e4038806b00e6)) (q (w 0x2b3a0b9c0f102e6 0x23446dd43838252 0x156c08687bf013a 0x32da25cc1730f3a) (w 0x374408b88d10082 0x43425c846f013a 0x96c244446f82e6 0x12e603580731026)))))) (q (q (q (q (q (w 0x204e389858f0ee5 0x11be0b984b908dd 0x9c42c082af0999 0x24c12a44b997d2) (w 0x98413b81690cca 0xaec15f8a831aa6 0x434611821d0556 0x9560b986a50e56)) (q (w 0x122422a84530971 0x1afc395866504ee 0x1c4c3b9855b0e7a 0xec446287a88973) (w 0x13363db87d7075a 0xfbc246833f14f5 0x1edc3b184cd087a 0x2d0417d44cd819a))) (q (q (w 0x28aa462c5510fe6 0x28dc24e8221078a 0x1dcc25c84cd118a 0x1e742ad87910f7e) (w 0x5cc389846f0d4a 0x12e656d87b70fae 0x1edc25c834d151d 0x11bc12a8a3315b6)) (q (w 0x9563df81730f3a 0x101c3f087b91ba1 0x28cc56d87b704aa 0x5cc3ce87910f7e) (w 0x1e8c5338b0284ab 0x297415d82bf0936 0x1974389446f9846 0x5cc086825508de)))) (q (q (q (w 0x101c2008dd084ab 0x3540708d5a88df 0x133425c85ba899b 0x954035807308de) (w 0x5cc3df879d0ab6 0x1ac039846f1012 0x5cc3ce855b0f7e 0x1ac41e446f84aa)) (q (w 0x1c4c2c7877300e2 0x1efc12a846f0ff6 0x1f7c0b9872b021a 0x1fe2086c1730e56) (w 0x5ce39786e10596 0x3614050822113c5 0x1e843d58173102e 0x1044184173821a))) (q (q (w 0x234408b8a790eaa 0x370c345809d015a 0x265a12ac2cd0d52 0x2d3c4f58935033e) (w 0x205c6c280a11bc6 0x1cbc3cc82550b76 0x4343d587a10a0a 0x36fc3d5425582e6)) (q (w 0x43412a8717058e 0x8ec058828288df 0x29d412f807702d2 0x28411083c51bd2) (w 0x1c5c163846f1b0e 0x1e84282817304aa 0x295a058c10d0f56 0x375c703868914f2))))) (q (q (q (q (w 0x34ac2c7871714ba 0xd342df41738eee 0x11be57c86e084ab 0x16143d682bb14cd) (w 0x11bc52e849b0f4e 0x87415582a9037a 0x1cbc05885ad1846 0x1d52237c10d0f56)) (q (w 0x113c228834d08ca 0x349c6ea83c70896 0x4343d5817308de 0xf4c70041738162) (w 0x37542c78ddc87a7 0x5cc05083d30e2e 0x2c608687990162 0x5ce38b82c71b7d))) (q (q (w 0x165c4588ce502bd 0x36140b48ded00ba 0x3b470085bb1646 0x1e6406d86a9059a) (w 0x1eac3d085050e5e 0x2c4086807300d6 0x2a9c2c18d8481db 0x1e843d5817312ca)) (q (w 0x2c4039806b00e2 0x3b608680ed0e2e 0x174c33487fb1c0d 0x1eac3d085050ece) (w 0x36c35485a70b5a 0x43407687770162 0x5cc3fd8e0082e7 0x2c407080b101da)))) (q (q (q (w 0xac4593872e82e7 0x1c403580d70d12 0x5cc38b858f0eee 0x1cbc05880ed0b5a) (w 0x2fe435440b1821a 0x46409981290d12 0x2c6086872f0162 0x1ca2076c13d14c1)) (q (w 0x308a086c7270a16 0x33452241738556 0xf4e0a180b8859b 0xcbe195832f0175) (w 0x1e6a237cbbd0e35 0x161433344a18942 0x16143cd44b98cc6 0x14443a744cd8f3e))) (q (q (w 0x151a250c4a10a16 0x18922c1c07100e6 0x2e622ddc13b0272 0xe0c69a45d38252) (w 0x19cc09886308707 0x4a4392465d99de 0x29e45c3468b8d3e 0x27723dcc085012e)) (q (w 0x2acc14847bf8142 0x1fe610f88468fbf 0x2e023fdc1210ca9 0x20260f181e50316) (w 0x250a418c0df10b9 0xf142a345538aa6 0x874310483d8442 0x3402462c0e1108f)))))))) (q (q (q (q (q (q (q (w 0x2844e549438556 0x12fe25f8802932f 0x3132401c0851899 0x327429a49cb810e) (w 0x28ce06f8c868a6b 0x28f252bc8550551 0x33ac3ce4a678132 0x27c2fa4a7b8df2)) (q (w 0x20a61e388289507 0xb8a547c11917c5 0x25543d74aa7960e 0x2ace0b08c5092ab) (w 0x2b8625484ad09d9 0x1b92581c55f0ded 0x141c3d14b3b936a 0x33c438b4b41990a))) (q (q (w 0x2e066978c3696cb 0x301e34c8cc10d29 0x1d3254bc01d152d 0x2f32627c7550ab6) (w 0x2f3638f8659167a 0x1a6a628c0a317ed 0x47e314865b023e 0x1ca21a9c3530e8d)) (q (w 0x1c7a314c77f0252 0x4ec3194c878252 0x1c7a64ec7470e36 0x122a65bc6370276) (w 0x321c34c4cc1803a 0x336e31486a2990f 0x339634c811b0cf5 0x1c7a675c01d0859)))) (q (q (q (w 0x4e433148499092 0x745484cef8e52 0x341e00e84889523 0x24c2581cb030f4d) (w 0x343608c8df50132 0x222a687c12908c9 0x15a462e488b84de 0x2e8e00e8ba29aa3)) (q (w 0x16ec32d81350c71 0x1c6c28687288b77 0x342600e8d089ab7 0x1da221bc4370d45) (w 0x14443934d79990e 0x310c3bf4d838e36 0x2c3e4818b0e9b0f 0x369e397855b0e4d))) (q (q (w 0x1d3e6428b410e9d 0x1be2642ca970d29 0x1a6a6ddc79d0ad2 0x156c3ce4d879b0e) (w 0x1c6c53f86549b7f 0x2174075811494ff 0xe543b940eb8146 0x7421c4ddd8e8a)) (q (w 0xa14472842c8873 0x1d126f4c01d1bcb 0x368c3cd4c85990a 0x23540998cce9b47) (w 0x12ac4e74deb91ae 0x1dfa6fbc4a902ae 0x11e433e4cef99de 0x333c67e88d688f3))))) (q (q (q (q (w 0x119446b4dfb9a96 0x26c1664dff9a96 0x10b45f488930caa 0x1d5433b86950562) (w 0x7416387470e36 0x10b600e8d66859b 0x74216809b1489 0xa144728dfb1b0e)) (q (w 0x29163a78de918a6 0x1c8433e811b0d35 0x29141664d678632 0x359c3a7828511ca) (w 0x1d146b28768859b 0x2a0c2288d67059a 0x20064008400859b 0x29166818c431b45))) (q (q (w 0x310e00e874f1bc9 0x10da642c4511909 0xeb4642801d152e 0x11a414288e5161e) (w 0x313a21bc45108d6 0x11446218437148a 0x1192166c2cd1506 0x1d143b48773190e)) (q (w 0xb362288a83059a 0x1eaa21bcaab1711 0x25405b44699b7e 0x16645624a4580f6) (w 0x147e00e851e952f 0xb1c54b8dc119d1 0x163c00e8785059a 0xdbc2b7846c9557)))) (q (q (q (w 0xcb2587cac50932 0x2aac3b4432d8562 0x17de17785f69557 0x3d44938c7700c1) (w 0x7405840f5817a 0x163c6b28d908163 0x1edc058884518ba 0xa141638451152e)) (q (w 0x1a92493caab059a 0x1e62621c695072a 0x2af433e4c779b36 0x4cc33d4abd803a) (w 0x211428f8c858e3e 0x2a5c2fb87b718a2 0x2aac16689270632 0x2bbc541868a98a3))) (q (q (w 0x163c0588d1e99d3 0xb1c5558a970f6e 0x2da681c01d059a 0x2254058886101ea) (w 0x32dc6438099002e 0x33a454b8d031092 0x4641668aab18a2 0x11e43a340f5924e)) (q (w 0x16ec5d28720859b 0x2186682871a88f3 0x249e00e8deb0911 0x281254bcd670911) (w 0x2aae3bf8747058e 0x2e963a58a050f19 0x1db43b487f31799 0x1144166877e979b)))))) (q (q (q (q (q (w 0x1cac0998684859b 0x74244886117ce 0x74430848898a3 0x1ca43558682996f) (w 0x20ce419872a99d3 0x46453080c118f1 0x2a5c00e83411a0e 0x31444938cb719d2)) (q (w 0x101c1638451059a 0x3d41ef85f70852 0xa42166c01d0b1e 0xac41d687f1149a) (w 0x1e0455e877d0192 0x163c3c287210cfa 0x11a45518c4e8fe3 0x2c3c3f88c51124f))) (q (q (w 0xb1c228858f059a 0xb3600e80f5080e 0x1c7c3b48a810cf5 0x3d42038451059a) (w 0xbc65542cd803a 0x1a6a075c74701d6 0x7c40cd80eb1bc2 0x156c3be88eb1876)) (q (w 0x1dfc55588d70abe 0x1d1c14282c70a56 0x1df2075c01d0f0a 0x9dc0758bd710ce) (w 0x1fcc19b832b0cb6 0x1e14390878115de 0x11ac07a84070ef6 0x2f9c53f40eb859a)))) (q (q (q (w 0x12243f983379a7a 0x1fc600e8407174a 0x744498aa31a95 0x293620384511bda) (w 0x240c63b83f7097d 0x1fc452687f30952 0x11ac07a82c708a2 0x1fc6075858f059a)) (q (w 0x7420383370911 0x1d2c5f38790866f 0x249a19bc3370fe6 0x101c228842917ae) (w 0x31da214c01d07be 0x10a43f984ad158a 0x163c07587f1066e 0x11ac07a82c708a2))) (q (q (w 0xb342358bcd059a 0x2be2075c0f508a2 0x88c31040f58596 0xcde06a8b2c859b) (w 0x1c240948d0d0d1d 0x34449244298dfe 0x12260cb8caa88d7 0x277a3f8c0d502a1)) (q (w 0x1d4437486550272 0x1762481c7470e36 0x293616f89278556 0xdbe1b783651199) (w 0xf6e1ed83df150d 0xf7e3ce81630df1 0x10a453fc4650e25 0x1c0c2288a7e8853))))) (q (q (q (q (w 0x3ac38486710266 0x2a1e1ed846c94ff 0x29fe0758a7f0dfd 0x1c2438184510851) (w 0x2e8a214ca7f01d6 0x28143944127824e 0x7f447c4a7f8e3e 0x1d3c65c8a3a952f)) (q (w 0x11943bf4a3b803a 0x2a8e2288a050f46 0x1a0c555c1330efd 0x3062502caa3140a) (w 0x19ec3b98769072a 0x29fc00e8451140a 0x28146f58dfe940b 0x1ca2502c4511476))) (q (q (w 0x1c6a51dc6830266 0x11444a882c91986 0x117c08c853b119e 0x1d42502c429140a) (w 0x2a8e67c8a7f97c6 0x101c62886030afd 0x29ec125808517ee 0x58c4b181ed03d2)) (q (w 0x1eac3ce878104d6 0x1e12301c84508a2 0x11443018c8108ca 0x3ae55185f701d6) (w 0x3ac301cc7f0ddd 0x21843a340eb9546 0x1a14099878090c3 0x3ae22880ea92c7)))) (q (q (q (w 0x3ac08c895b1acd 0xf6c236836f001a 0x10a45028b0f0bee 0x274c39540eb803a) (w 0x3ac393872f0dca 0xdbc276800d091e 0xf6c3db846d06ca 0x2c3c42284290b32)) (q (w 0x3ae00e85f7140a 0x3ac450836f150d 0x10a45028b0f0bee 0xd96640878081d7) (w 0xdbe3c281290d51 0xf6e37781290d19 0x10a42fbc2c10fe1 0x5c52240eb81d6))) (q (q (w 0x162c32c40178846 0x29ac37649d38cc6 0x44470b8116940b 0x270e6bf89c294d7) (w 0x10a42ca83c500b9 0x15943d640eb81d6 0x156437e44298abe 0x1e9a53dc4290df6)) (q (w 0x122a543c7550a1a 0x7421d801d06ea 0x10ee050825e86eb 0x12321f7c01d07dd) (w 0x74243448b803a 0xfce00e83f2890f 0xfc21fac01d07e9 0x7421e43f1803a))))))) (q (q (q (q (q (q (w 0x123600e8858887b 0xdf21bdc01d06f5 0x741bc437d803a 0xdfe00e837e86f3) (w 0x293a42cc01d13e9 0x7400449f5803a 0x284e00e8a128013 0x17aa527c01d1635)) (q (w 0x7400645eb803a 0x4600e8010801b 0x2a022bbc01d0aed 0x7461d4a81803a) (w 0x1ad600e86b4957b 0x238a562c01d18f9 0x745ec48e3803a 0x3c600e80f095f3))) (q (q (w 0x2c4228ec01d0a39 0x744024b0f803a 0x2016060843c803b 0x1a32588c18b1969) (w 0xfca29acc490a6a 0x78c0064b1b8116 0x2f3618183f4974b 0x1d7c35089070de9)) (q (w 0x2fde19f837a97b3 0x220a60cc02f12e5 0xbf41be4c3b868e 0x7c466f8be29893) (w 0x31462288cc0989f 0x44263bc2ab01e9 0x2bb604c8aed00e6 0x3263cc5b305c5)))) (q (q (q (w 0x3d416f82611936 0x2ecc0d0849e98fb 0x1f3a63fc1ff03be 0x4641704135826a) (w 0x32de0f8872c9957 0x149a65ccb530ea5 0xd861cd8cc106c2 0xdf2199c1430665)) (q (w 0x11546604cdf807e 0xe3c6604ce98722 0x341603480fe9a07 0x199a56ac18b15a9) (w 0x26c3538df31512 0x1cb43c18b89184e 0x77c0f387ad0c0e 0x10a437d8d8502de))) (q (q (w 0x1a9c6f988f89513 0x10a437d80a30136 0xb8a686c72d0f06 0x32d40ff86430276) (w 0x343412f818b0466 0x77c0f38a8904c2 0x181c39687830b66 0x10a437d8d8502de)) (q (w 0x2c460dd8b109513 0x2c62686caef01fd 0xc443a987a9072a 0x1e0c0c988eb1c1a) (w 0x36140b7825d0c0e 0x343268fc4290df6 0x127c0338071155e 0x67c0d081bf11e6))))) (q (q (q (q (w 0xb7c1558d1f196a 0x2a2439685b30f2a 0x97412f823304c2 0x10a437d8d8502de) (w 0x1a9c0208642837f 0x78c0df81290276 0x97412f82331622 0x36140b7872d0f06)) (q (w 0x28454484290df6 0x6fe21486fb0c0e 0x742479c38f0915 0x2ba43b24a8982f6) (w 0x2c4621486fb0142 0x2592686c3c31451 0x9843e744cf899e 0x34409f81109a3f))) (q (q (w 0x16bc2d98b0e9acb 0x18360c0860c9b0f 0x31e2544ca8916c1 0x6b43f9866704ee) (w 0x2d7c1888d8f093e 0x181c1c783950ea6 0x1e0c3ca87ad0916 0x1ea465b8b110e5a)) (q (w 0x1d4a5b0c1bf0dbe 0x2c3c30383951b1e 0x1cb43c185af0b66 0x1ea458881bf0dbe) (w 0x36143d68b61080e 0x2c3e203848a837f 0x1a1c588c0cf01d9 0x4e409986a70cce)))) (q (q (q (w 0x1e0c39681bf0252 0x121a0dfc4290df6 0x142462e4429871e 0x1a1a63cc7a916c3) (w 0x4a435381331262 0x6fc62e49318232 0x199c0488930996f 0x1cb409481390d4e)) (q (w 0x2dc3dd80609263 0x366e029810080c3 0x31726d1c51518b9 0x24c43c14dbf8a0e) (w 0x13fc2ab85a49263 0x331c1704de582b2 0xfc0e981d505c6 0x331e2d485ad03e2))) (q (q (w 0x31726f2c2c51bc9 0x37c43334de98596 0x10c49881150282 0x37c404886669bd7) (w 0x32e436f89311bd6 0x123265cc7ad1262 0x5045764deb872a 0x103420e87650cce)) (q (w 0x2bb63d68cb9080e 0x1e0a65cc03f18bd 0x2cd43d24ded872a 0x13d416c833f09ba) (w 0xdec29381bf145a 0x7c43d444dd8a0e 0x10341838764966b 0x14246f44dfb880e)))))) (q (q (q (q (w 0xcc41958a009bff 0x381e20388f29c07 0x442705c1691839 0x23424d0c1171342) (w 0x383e16386ff01b6 0xa0a70ac4130e5d 0x21643954e17926a 0x2ec65d886309c33)) (q (w 0xe324e2c21d1389 0x382c47b438d9036 0x382e16386ff0a76 0x1bfa70dc39906f9) (w 0x23dc70582c7171e 0x1c825c7c06d00d6 0x2e3c5c48e0b8162 0x382a5c7c53b11ee))) (q (q (w 0x97c29d88f702de 0xb1c37f821d0a76 0x152448e48f78a76 0x9844d6872d0212) (w 0x1cbc0568651010a 0x944129843b0e3a 0x14ee5c7853b11ee 0x263a4d6c9ad0e59)) (q (w 0x1f8c29d871f0b3a 0xb1c37f88f700de 0x23de0d28b708a77 0x46432889170e41) (w 0x244037898f08a2 0xb1c37f809d08be 0x20ec39749178a76 0x1cbc59d8413135a)))) (q (q (q (w 0x24448b871f0ca2 0x14ec04e806d00de 0x123c50f483b810a 0x26b62078b52922f) (w 0x5b411a81bd0215 0x27ac4f78b2d02de 0x387e0b68b22971f 0x1c9461089351732)) (q (w 0x1bfc41d853b01be 0x6f45054e21858e 0x1bfc06f8e211846 0x3886705853b058e) (w 0x464390840d1441 0x232c02086310222 0x37c08b8e211142 0x14ec41d82c70dfe))) (w 0x510c71f0e5e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1787965338231586822),(4,1012668200547315341821214998551),(5,1753174),(6,11677450286),(7,10847144907794660253719),(8,807172572689278726433099333704),(9,54168495291984462241727274477375045704),(11,7933005263191676231825),(12,954875282531164297),(13,128104380104841),(14,531485235276660795),(15,6044430440735662447284741625708582),(20,134706483552362),(40,118209916428351),(44,62870562861605474578579596),(45,62871116281940435107168392),(46,1099011913835569335),(48,37887480728195765903539943364824760456),(62,7859258829188887683222),(70,117570471175457090184601610),(86,12416393279),(88,15436537953),(89,7600842272125008134288),(115,9135411188751258165245873797788206449078548275226),(116,126454038265912),(117,1094496220117393614),(118,824246153520562329),(120,8486326499166240120864),(122,508942496047685664),(126,8117346603139205382289),(131,1035927976296177703),(132,16376553623),(133,810743601982406719),(134,128658296397888),(143,86871620321313),(147,436899746691670033),(154,292764765258981393),(165,10994736881380184383498),(167,194621209395299),(168,133603280773274),(178,914292853273387022),(179,10847144912192706764806),(184,1040455772025569454),(185,102816619380797),(186,8486322025807343861928),(187,6899870507521614798998),(190,119309226336310),(196,68914675383287264176119945),(200,8523413693780991590574),(206,13282196222757367775272),(214,1058460275534569670),(218,87971601817753),(219,20106865611006487074551378498111995970),(223,16241320050),(224,1058472916629209118),(229,33550089841283958229434394),(231,292187399250492547794767044630),(236,292766414593564689),(249,101167352037527),(257,14497276083),(262,282282671080314557490545287182),(263,1378164162030895155),(268,133605830910133),(278,10671595673),(279,2454463750349346649189708462620738),(282,103916131229846),(298,8671005662968670707854),(301,945838393240854617),(306,123617129618052973334986786),(310,788217906391629969),(312,292766414929133593),(318,101717040857255),(319,116011027480730),(320,87421510402063),(326,8255234144),(327,770182610516664370),(328,549472143847866394),(329,3837386685927263756335),(330,549471593488007194),(331,10603716638),(347,247606446115881701997610811420),(355,516155),(358,1094503364862263450),(359,127008760987814),(360,7600878270131204579382),(361,1058432781971808286),(374,14794739153262386675778),(383,4353868498393367126038),(384,4501415414540529909791),(386,4243188036150737166358),(387,127008090284239),(388,12027736550504451858438),(395,70730646931632093518160014),(396,86871888371745),(397,7748434238013682426006),(406,292766415130460189),(407,7416487435122425118868),(409,7969822188495894134929),(410,65289705903524282327285908),(411,1094478076094898333),(412,55616786528941771532173456),(414,62266542601553249636319264),(417,262473514573395310948597170186),(418,12175328519691929477130),(423,1058466322915647630),(424,1053962723422486682),(425,113260301500449),(431,465521978620906287563681423374),(432,4169459609948851142688),(434,4464544447139758333984),(439,86869472190497),(442,302090920856209824533436432410),(444,495439944778072134),(445,495439944778072078),(446,495439944778039310),(447,495439394686681102),(448,118208238706830),(449,8043618172537729196065),(454,1053962173465280654),(469,995409330659524750),(473,1522279352254496851),(477,2398355985747641892881),(479,1040455772025569327),(486,1360508812254935739502189928356846109486022690),(489,65288783368158364753363089),(493,819741997962543137),(494,1103511116020621519),(495,1035927977369919527),(498,436896998114123801),(499,1058466323049865375),(503,531473140380483654),(504,531473140380483606),(505,531473140380385302),(506,531472590289027094),(510,65889777875698621601808409),(511,8412683686993852940441),(527,2434136767347830231678982132613144),(530,1053944579131490446),(531,32947139713123221101887532),(532,114905475416152),(534,927825092632346656),(539,571983612963129057768875982880),(540,549489738181656602),(541,118209782366374),(542,549489187821797402),(545,125908511481958),(548,120410952949902),(558,247616118703174372530829410332),(559,102816552321087),(560,1026942225773822109),(562,508960090381475872),(564,15436013680),(565,968376734893449369),(567,1035945575864393792),(568,436899747228549137),(569,544988886527975456),(570,120410952958111),(571,896279553872953431),(572,10201727009),(573,414381198463688735),(574,3800421135787424604191),(575,4353827965996116467737),(576,4501537040868869390367),(578,981870487184056384),(579,53332488683600),(580,6309142291667310993422),(581,53332220182560),(582,2454451369739769685316055043801120),(585,11053922031468704976763639736124109587891098009634),(586,1040455770481934478),(587,12349530278),(589,15705358563),(590,16242229475),(591,16242262243),(592,128658297176175),(595,66528373153880),(604,1089999762885664792),(605,118209849516210),(607,127008761389254),(614,1089999768120156262),(615,8486470661088258408598),(617,891353402645471220991630442568),(618,10884029392041627942946),(620,15638003880),(622,4908625408567767548273741520953358),(623,8670956117324985655441),(624,1035947773545898086),(625,486447588594638895),(626,36876296263881447094837295),(628,130305953980587),(636,851216067862134832),(637,87421711753358),(640,130307833036972),(651,119687788712478638835613742),(654,2474746159650508610282520186388512),(655,64878568759355),(665,517946946456313882),(666,963870386419859479),(668,941305654340223007),(669,10603724863),(670,16443400371),(677,133605428519099),(679,1675403390463148084),(680,14430150809),(681,133605092925618),(683,134706416484532),(694,123314861355260900778098742),(695,133605831139541),(696,1053959973032124502),(698,302093943945625702691460816978),(699,64878568890427),(705,16309305499),(712,15053097169580437749818),(720,1089988770051088473),(725,4538408002222662737952),(728,34760712756848120325087279),(730,129207784546474),(732,3800425643785434161174),(733,83572547919905),(734,1751936541212622854),(735,1035945575932575886),(736,14315123789751604543522),(737,282280554242613596177798856738),(738,1842008533760032774),(739,15089887040847405711394),(742,3318037),(743,14499591230488700059682),(744,14647165183078376472610),(745,6641602578036832870431),(746,14499591248083033849922),(747,14610375311811408511034),(748,12617998506),(749,3186983),(750,3186987),(751,3186995),(752,963869287847886934),(753,129205234262191),(754,544971292731129894),(755,14315123807345938333762),(756,3187043),(757,149741855744620889021833260342896732192834),(758,3187015),(759,14942313105852063088706),(760,15052993570294320398402),(761,3252579),(762,133605160050838),(763,16308986013),(766,129206173704365),(767,8966176092743230144678),(768,508960089509019662),(769,819705715018350624),(770,436897547668414481),(771,16242098295),(774,297137347494716231541116469282),(775,1058448728514674830),(776,396364600662482975),(777,4464621029226963206169),(780,436896997308817433),(781,1067478470241165512),(782,720663362091008142),(783,8633927509641927180442),(784,1053945129088696474),(785,128657021952174),(788,128649974259743),(789,100616052662426),(794,117657408823312),(814,85771571437601),(837,125904685375521),(853,436899197540114461),(858,64878367170607),(874,8966104026902922125513),(876,842269349196808334),(877,824246703410585742),(885,126458199982199),(898,117660227149882),(929,117661569572942),(935,15705161839),(941,213862125977699),(944,8634040099081110380633),(983,1094495120471548102),(984,783705507583754289),(985,9664077871),(986,508960089509019718),(987,15436726383),(988,64684283573869000140742743),(989,125359158403281),(990,113813011112078),(991,8966144560948835704986),(992,1094493471136932041),(993,119859250684011),(994,508963937866612783),(995,8375353294700285845542),(996,1058459725644046478),(997,15436464239),(998,126458199482487),(999,292764765259038737),(1000,1058459725644292241),(1001,118761685926041),(1002,35667370426252419142180911),(1003,15435948139),(1004,1040456873416392902),(1005,126451421356128),(1006,126454038577241),(1007,55313890820063541456216090),(1008,10201464921),(1009,12617998487),(1010,4169256928722756567057),(1011,837722313356206107),(1012,119311240405144),(1013,65894353100627797011603536),(1014,1094503917638443206),(1015,6161744005855139651682),(1016,133603280773277),(1017,1026940026482163865),(1018,102816753819818),(1019,508963937799643153),(1020,8966158060200966676649),(1021,7600743148397011410975),(1022,436897547735531551),(1023,436897547735801887),(1024,1094498968762245330),(1025,680106769611423799),(1026,698125018559299658),(1027,4464404833902377828377),(1028,68915671633582329186009230),(1029,1058466873409683663),(1030,8523422700980246069390),(1031,8412692695292820635790),(1032,1026937277300465809),(1033,119859250684016),(1034,133603012305049),(1035,15436791927),(1036,8966158066798841749654),(1037,8634058125027915120782),(1038,129207382008015),(1039,103366643826847),(1040,269902968788123804504984715298),(1041,33249260347934903160397866),(1042,100612830650426),(1043,932333094467453073),(1044,133605428519071),(1045,4169256928722756689952),(1046,981870488190722141),(1047,101167352135833),(1048,8080642281021287686286),(1049,85769423659067),(1050,103366643826845),(1051,4464643554371925893176),(1052,33248374904214966652682271),(1053,83018966892607),(1054,133605831139511),(1055,8966176092744169619654),(1056,508963937799503889),(1057,14362787959),(1058,15436529783),(1059,1053945129424240794),(1060,981868288160776225),(1061,2398355985748178763801),(1062,481917598943272974),(1063,10604380193),(1064,102266258858047),(1065,113259362132049),(1066,8080642281020750913695),(1067,36574175502948083540893744),(1068,508960090112655377),(1069,52780920610863),(1070,968374535870169230),(1071,34156212980577554080808998),(1072,113260167282721),(1073,36574359983911165934223398),(1074,4464643552723061112888),(1075,544997684231733304),(1076,1044962122311065775),(1077,292766964349403167),(1078,103914385440826),(1079,968361891486441614),(1080,101167351980187),(1081,932341340871843994),(1082,87421577068602),(1083,292766965087731744),(1084,436899746758787103),(1085,963872585039945786),(1086,968374535937318975),(1087,86322065391674),(1088,33853022344527157685223464),(1089,1040449725382910154),(1090,120410416455834),(1091,8043496567099238236206),(1092,133605831123122),(1093,571996609764109536384212213782),(1094,14161477815),(1095,120410684514446),(1096,8634058125027579388063),(1097,113261912449102),(1098,96218006151313),(1099,117659958960192),(1100,1040455771153162409),(1101,1040432131183337622),(1102,125359158419656),(1103,117659958714422),(1104,12215238719),(1105,12214599737),(1106,14362271840),(1107,117660227395642),(1108,117658348347422),(1109,83571004612695),(1110,113260301770782),(1111,13825335360),(1112,103366643802285),(1113,12214329398),(1114,87971601793177),(1115,102815075917977),(1116,4464643520833666670617),(1117,34156212980569307139530766),(1118,133606032556210),(1119,16309330098),(1120,986391133402873998),(1121,396364601467789343),(1122,1053962721878794414),(1123,8670811988390934077609),(1124,1819521877275213875),(1125,100065155334207),(1126,1062978718233223343),(1127,12214599743),(1128,932341340804694166),(1129,16241320000),(1130,12214788160),(1131,12214788192),(1132,133055269232704),(1133,1094504467595583658),(1134,1094503917235355818),(1135,1094503917571162290),(1136,968388282987126926),(1137,4501523518525920698394),(1138,128657491705979),(1139,10201276503),(1140,128653464559646),(1141,1044962120432017583),(1142,1040432130981970062),(1143,120410617389210),(1144,8486340029205837258813),(1145,114905475383328),(1146,113257147269167),(1147,8671005645374336917646),(1148,292764765326147615),(1149,8412701704141745488026),(1150,8412710711340798935190),(1151,35665710034614559717924886),(1152,134704872964250),(1153,927841588997636143),(1154,4058499894839288782862),(1155,391843957598208031),(1156,15704383591),(1157,133056343752823),(1158,8486340030308973068315),(1159,842260002139545633),(1160,102816686727318),(1161,102816686727321),(1162,15704899695),(1163,1022375945392742442),(1164,129206173802669),(1165,4464503913093844484121),(1166,544999332425170969),(1167,1094503917570941109),(1168,788217906391285776),(1169,716158662750707862),(1170,968361341596418201),(1171,12550750269),(1172,4353683833214512390166),(1173,8486484158686758821927),(1174,4464643554371925639193),(1175,103366643761203),(1176,16241279009),(1177,113812742193233),(1178,102816753819802),(1179,33249407921889691792883726),(1180,120410080534685),(1181,443235733257355284707916832790),(1182,544999333096251417),(1183,1044962122311000233),(1184,797172872333721632),(1185,851216066922536992),(1186,851216067862134816),(1187,986403779665871002),(1188,83567246254135),(1189,118210050842790),(1190,1053944579064004651),(1191,133605831098555),(1192,12215115830),(1193,990912328639144095),(1194,601708682971479263127449272524),(1195,508966138500882511),(1196,33249260347934903093248014),(1197,118210050654367),(1198,1062978719844098255),(1199,837756402579406875),(1200,927828388952268815),(1201,85769423691809),(1202,1035946125889749142),(1203,103366643630231),(1204,2398355985198490058781),(1205,1049400842967154736),(1206,1058448728581857422),(1207,851216066922414111),(1208,119855022694464),(1209,463918595744325646),(1210,711635265403674654),(1211,846779544954421390),(1212,1058470172078719165),(1213,36876591447815424003498039),(1214,1067415241476407344),(1215,1026941125658230984),(1216,120410617757855),(1217,120410953302203),(1218,34760196392146287500435482),(1219,1053962723153674399),(1220,4353683833214512390169),(1221,4353868498943659786262),(1222,517972787932479526),(1223,120960977617083),(1224,70730683825120790760251596),(1225,112434565867713786131447860),(1226,1058470170803519662),(1227,1035948325248549047),(1228,96218677321870),(1229,436897547735916576),(1230,1094503916765667511),(1231,133056612311163),(1232,7637668204628749254806),(1233,11031603344631304355874),(1234,986391134678106271),(1235,1103448437078818872),(1236,87421577265242),(1237,1058466323049865370),(1238,4169401057656271274009),(1239,95667175825457),(1240,128656685785135),(1241,1103448437078949944),(1242,10201014327),(1243,8670987648019868377263),(1244,972895730905194646),(1245,134702590918808),(1246,1094495120404332698),(1247,1035930730914758806),(1248,1040449725315760270),(1249,1035930176661700664),(1250,102816619511959),(1251,8412710711340798976150),(1252,118211594494102),(1253,4243016880121228550169),(1254,1094498968963571890),(1255,8560329705972183711912),(1256,129207784399021),(1257,1053962169773678616),(1258,12416557208),(1259,120410617782426),(1260,102815746965555),(1261,544997684567400496),(1262,8966144560948835467414),(1263,4169256924873861890073),(1264,126456253759655),(1265,1035928531555958934),(1266,120407261962393),(1267,1035928531287408799),(1268,73449991975806942420074552),(1269,1094477526070509718),(1270,34156212967058508257304590),(1271,1094477526070542490),(1272,1040450275608510671),(1273,292764215570333721),(1274,549499633517707319),(1275,1094495120471548054),(1276,129207314784410),(1277,1094498968963555482),(1278,292766414593589277),(1279,553978492321464352),(1280,1058466322915647686),(1281,4538335941879778246681),(1282,1053962171786944566),(1283,968389930844643440),(1284,553991138517336086),(1285,102816619511962),(1286,1094498968359362743),(1287,124807925784691),(1288,101167352160409),(1289,544998784213147710),(1290,1053963273782280396),(1291,986391685037965471),(1292,12214255646),(1293,1094503916161851570),(1294,846779546229530781),(1295,481939042305957930),(1296,49483862245439),(1297,508950193568473105),(1298,927841585306673206),(1299,4353868498392762802201),(1300,1040449725517127830),(1301,1094490172064940138),(1302,549504031027224607),(1303,4464643547774251966489),(1304,4501442453732627988506),(1305,986391685037818015),(1306,129207784661197),(1307,129207784562893),(1308,127008023109721),(1309,1053928081825996833),(1310,788217356233130129),(1311,932332544308986001),(1312,52896777140671973016698912),(1313,1099011914909311159),(1314,7969961801733878521992),(1315,932347937874485393),(1316,986376289995956366),(1317,129207784300717),(1318,6899847931242314399776),(1319,534855082600846817327569305679),(1320,102815746965565),(1321,4464643554371321733145),(1322,127008090284233),(1323,66196621566123641020866714),(1324,292764215100571665),(1325,113261912383542),(1326,1058448729051619482),(1327,123616834470152191827386402),(1328,824246703410593945),(1329,12550774954),(1330,101167352135839),(1331,968370137823649937),(1332,544997684231815238),(1333,6457076583911337951382),(1334,133603012305055),(1335,1094477526137757862),(1336,4464643547774251884569),(1337,87421510402081),(1338,133605160050871),(1339,4464621029225822289967),(1340,14362542169),(1341,16241836151),(1342,100616455323807),(1343,7600409874877156548640),(1344,436899747295928349),(1345,133605160050847),(1346,436899197137412125),(1347,128656685858927),(1348,1226679837741495613525919272475096149085470754),(1349,14564376781),(1350,4169450602749730758703),(1351,725141666776154159),(1352,119303521927200),(1353,4353827965996922167366),(1354,1094503367748239538),(1355,4169256925422611062801),(1356,113812809629815),(1357,4243215057748501389391),(1358,4464621029226963197977),(1359,289712427268365160154757873716),(1360,824256049930616982),(1361,7600878256385832640544),(1362,995357646566055968),(1363,6715299425711926149152),(1364,8560329705974331457736),(1365,1053900591283314717),(1366,126456320352314),(1367,127008761258150),(1368,7933054830278254051511),(1369,752164363649351735),(1370,2398355985748245848089),(1371,936862535235526815),(1372,133605831172279),(1373,120407194804366),(1374,12483674158),(1375,133605830860978),(1376,544983389170819097),(1377,8707921672962785788108),(1378,2231305244577956660812670629576735),(1379,1099011915513651410),(1380,702645111263797276),(1381,297137346941367964621597106216),(1382,2271889873848535090615370251567138),(1383,119859250683968),(1384,1035914782559707169),(1385,6752256010987332444249),(1386,100617193644201),(1387,1026941125658214554),(1388,1094495670428696791),(1389,15705358447),(1390,481935193277063238),(1391,4464404833902378016800),(1392,15772459210),(1393,120960976576587),(1394,133605361270971),(1395,819740898450939932),(1396,16241320023),(1397,8929061900173704495227),(1398,599215573153994989485628858433),(1399,125359158263965),(1400,8375371313497579864114),(1401,118761684885575),(1402,118761685827735),(1403,14497276102),(1404,117655663566870),(1405,824258249557745814),(1406,1094504467595583690),(1407,6420115491735554424864),(1408,436896997979717657),(1409,128655075237994),(1410,8080642292014457733263),(1411,100065759207481),(1412,806210858115325990),(1413,118207567044679),(1414,120960977658043),(1415,119303521828896),(1416,100615985537177),(1417,986391685037965469),(1418,16376553698),(1419,304568917292938240479640084502),(1420,64987511112390551941013536),(1421,4353827965996116664345),(1422,14765744330),(1423,120960977617053),(1424,56826413414915290053197854),(1425,102816619479190),(1426,117269494144196338226946082),(1427,55314923963835207737901088),(1428,4464404830053214715921),(1429,810742502202261534),(1430,1094478076094898330),(1431,549504033309417534),(1432,932332544577454225),(1433,133056611442752),(1434,1089933786348920879),(1435,1058466323519676623),(1436,120960977592525),(1437,100065759199289),(1438,981868288160776281),(1439,69823878784448976383066262),(1440,128656685785167),(1441,1062970472500002995),(1442,436899197002965021),(1443,127008023109787),(1444,1026942225639629000),(1445,1058448728716075162),(1446,819754099772031039),(1447,133603213525146),(1448,6604483882421463040082),(1449,508960090113040416),(1450,113808983597127),(1451,102816485294234),(1452,133605428519069),(1453,819754099772031030),(1454,436884901942657053),(1455,127008761372879),(1456,549504033309048879),(1457,120409073991837),(1458,6862481561285260869664),(1459,1094501717474140310),(1460,128655075172406),(1461,133605831155925),(1462,1058449279075868826),(1463,1094503917571219669),(1464,1035927981598785678),(1465,100066027626524),(1466,990894733097410708),(1467,680106771759169623),(1468,990895282853224588),(1469,133605831172283),(1470,1058470170803527855),(1471,1040428282691272873),(1472,579412157937680039042118705178),(1473,8523422699330979070151),(1474,69823878784447326914666650),(1475,517963990832963606),(1476,1040432681274695830),(1477,100615985512590),(1478,8966176069101918019757),(1479,73450766779624522144464959),(1480,1053944579802652841),(1481,6161743979463571816470),(1482,1044962121573064870),(1483,102815008735374),(1484,98967590600768),(1485,8523422703179806228630),(1486,1040450275608436886),(1487,34156212980577554080808974),(1488,102815008759950),(1489,436899746691678225),(1490,792724803412279342),(1491,127558851551271),(1492,118208238706845),(1493,1094501167718318230),(1494,515045623493308057539496787994),(1495,87421576806458),(1496,356559073658942431802119675918),(1497,1040455773099507878),(1498,102815075917974),(1499,927843786075037774),(1500,436899197539835933),(1501,1094503917571063974),(1502,1035945567341568064),(1503,1094503917638443174),(1504,101716571013289),(1505,127008760971335),(1506,6899884020519520125071),(1507,65289410570967669760229521),(1508,3579078226248483471389),(1509,1089990967195295774),(1510,4353895519991332724758),(1511,436899747228819481),(1512,36876591447815424607707186),(1513,15638143161),(1514,7600878300365559554063),(1515,1094503917571219657),(1516,69521130654046725679284274),(1517,71032915316044996990574763),(1518,15436046432),(1519,4501415429385480650778),(1520,6309281904905026920462),(1521,508942495779250208),(1522,436899747497443360),(1523,4501537040870077489214),(1524,4464548950739855573017),(1525,120406858768467),(1526,136129065463174158265326177157794008154129),(1527,8670996655768945770638),(1528,7600761199081552486428),(1529,8707921672960638042284),(1530,4353895520541424107599),(1531,914291202865094670),(1532,100616052662429),(1533,133602945056927),(1534,5571448188348534546502),(1535,702614872478982169),(1536,927820695659610193),(1537,4501523517975896342554),(1538,1089997561312190569),(1539,70730204155700336661086238),(1540,4464621029224748613657),(1541,98967590600824),(1542,932346290217803935),(1543,968374537145278527),(1544,968375087236792473),(1545,124806650757288),(1546,8412557571359201657000),(1547,990912328102273181),(1548,644071377401937999),(1549,1094478076094898346),(1550,102816686727334),(1551,1040432681274720431),(1552,69823878640316744065187990),(1553,103366643867802),(1554,8486430102296889712670),(1555,8523364137141049614495),(1556,8375664084311025746090),(1557,4464580493531110973495),(1558,102816485359770),(1559,819743103312715800),(1560,1053941280395296874),(1561,927840490828922958),(1562,8486430115490425069607),(1563,549472143847800858),(1564,128658296397871),(1565,8523382168583667310797),(1566,981870484633411611),(1567,481918149437243418),(1568,35667112144807742734065689),(1569,927828391167139870),(1570,96768767647783),(1571,128655343706227),(1572,896276804355612686),(1573,4058752127206894788655),(1574,517946396499173398),(1575,294663884419202946561789394975),(1576,121502545084448),(1577,711654509138894875),(1578,4058549434985549742094),(1579,98967590600800),(1580,1035926881885814886),(1581,1035927977906790439),(1582,67078129041470),(1583,4058639521273291726862),(1584,391843957598109727),(1585,292766964819157017),(1586,299617156619161784526542594073),(1587,1062978719374221482),(1588,2398355985748245864473),(1589,3800470679781707800623),(1590,134156727550135),(1591,927794302950825999),(1592,355810761995763743),(1593,10603733055),(1594,4501275802401721540637),(1595,851242456342454304),(1596,8928773635708799139887),(1597,963853889651212320),(1598,69822218100018308717183008),(1599,599232802376341099175820443793),(1600,4464621008333423632416),(1601,119854217388122),(1602,981870487184031777),(1603,981871586695659553),(1604,846779545021571229),(1605,4353679326865904680982),(1606,2373324208112046637570627813646370),(1607,126456051982423),(1608,788225053955334286),(1609,6715051740377945391136),(1610,7600878266832736665632),(1611,127008761110703),(1612,6789108968389319205000),(1613,127005942538415),(1614,113259361976353),(1615,95667712679960),(1616,824254950418817166),(1617,133056612221051),(1618,4243161012903638130719),(1619,103916399558752),(1620,436899197539844125),(1621,725115278295793712),(1622,15369650290),(1623,128651115626587),(1624,5276264235127957438502),(1625,1089999766509543502),(1626,1089970077414260850),(1627,1089938187684266046),(1628,4058639521273291857951),(1629,13825335343),(1630,819734301381173264),(1631,8670956116771672571968),(1632,53332488618016),(1633,436899746691940384),(1634,981870488190181403),(1635,167437701898978760499243808347466338918428),(1636,2398355983549021290525),(1637,123314123386407213708361757),(1638,127005942538409),(1639,100066028085276),(1640,4538191809097369034784),(1641,436884901741330463),(1642,133605897912431),(1643,6863008500583537827867),(1644,66498483964537087903039633),(1645,128653464518689),(1646,8117382631936224346265),(1647,4058644027621698297887),(1648,69519949783159397037760543),(1649,133054732361806),(1650,8043492070646436339745),(1651,12550856861),(1652,436899196936232992),(1653,67078129041467),(1654,1089999763288317982),(1655,128653061865505),(1656,544971292731113504),(1657,128657491189872),(1658,107295856132375647535620130),(1659,6973711525362110013470),(1660,927841584031473721),(1661,6715425585332478287929),(1662,4169401059855294529565),(1663,103915124400186),(1664,292766964349526048),(1665,114905475416096),(1666,8117517755318208249996),(1667,53332488683552),(1668,819722209773223998),(1669,8043298378478862729238),(1670,1040451924875927702),(1671,4169401060405050613791),(1672,102262836715584),(1673,1026919682966642856),(1674,1089971175985963038),(1675,126456051982451),(1676,8633913994994351669371),(1677,133056611958907),(1678,1089999767046414422),(1679,833201668345823249),(1680,1053955574985613390),(1681,36574359938868021761269782),(1682,119858982215770),(1683,128655343706232),(1684,1053944577990287390),(1685,128657491189880),(1686,1053944579600900150),(1687,1053944574902657067),(1688,7600896314764337471503),(1689,1089973375009251358),(1690,981886983952359454),(1691,102266796171322),(1692,119861129699418),(1693,61579160985625),(1694,83570400698401),(1695,133053390217307),(1696,83569393541151),(1697,133055538217083),(1698,711652310518341665),(1699,981886983549706264),(1700,7986872375),(1701,12214788208),(1702,1089990966792642584),(1703,981886985562972214),(1704,549499634591449143),(1705,98967590600816),(1706,1035889492785487943),(1707,932332544376094865),(1708,927825092632322126),(1709,128656685785152),(1710,981883686357368922),(1711,837753100084912186),(1712,810742502202146832),(1713,1035894442332856384),(1714,842260552030011537),(1715,10604478497),(1716,117658214129692),(1717,14362271856),(1718,702645112270495777),(1719,846779545692659869),(1720,71032509456154024601141306),(1721,8670987648569691291822),(1722,128655343706224),(1723,35667112104275346087731225),(1724,119857371365409),(1725,1053968769125146726),(1726,8523418197380820164758),(1727,126456320417850),(1728,119310770569368),(1729,126457662529600),(1730,16242229367),(1731,299617459219596615550576746528),(1732,7986897008),(1733,16241320048),(1734,126451824091248),(1735,1040450275608486038),(1736,981897980947685454),(1737,968390482211307670),(1738,8043618117555973234715),(1739,1040455771018895529),(1740,810742502202245148),(1741,544756790596415182150296567953),(1742,963853890657984601),(1743,126458199466096),(1744,7896044216647773003834),(1745,549504031027347503),(1746,120408805474463),(1747,15436013632),(1748,837748703783444496),(1749,1089973374069727248),(1750,837753101829955608),(1751,1089973374606598168),(1752,1053944577587634200),(1753,981886983012835344),(1754,4169428079254035374094),(1755,133605830836375),(1756,102815075917981),(1757,126456051982448),(1758,4464630033127280664598),(1759,549504033309188158),(1760,126457662529632),(1761,968376736504078399),(1762,1094495670428688586),(1763,15435948128),(1764,8633913992795529773222),(1765,963869287847886937),(1766,133053390217312),(1767,102262836715632),(1768,14362214489),(1769,102262836756595),(1770,133053390217336),(1771,102816619405466),(1772,128651115626555),(1773,128655343706208),(1774,981897974974726225),(1775,2914864813214439653393),(1776,282282671080404632232341659679),(1777,118210050850999),(1778,8929282598548362600605),(1779,15436021871),(1780,549504033107746863),(1781,2454451369739769680812455416430624),(1782,1089933789570408527),(1783,120411020517559),(1784,4464621008332886638617),(1785,86871619936289),(1786,837753100084658209),(1787,127008962429102),(1788,8966153550553756844182),(1789,73148535414758769852948569),(1790,824246153520562321),(1791,549504033309073455),(1792,1035946124346056878),(1793,1058466323519627465),(1794,102816619372607),(1795,119311038160928),(1796,102815008759953),(1797,15436537920),(1798,116010759012502),(1799,7637740263871785467967),(1800,1035930730914758815),(1801,463043377573797680209449050126),(1802,48934106431513),(1803,842274846419402904),(1804,436897546661789713),(1805,4169459600052776476686),(1806,16308986007),(1807,1040434330542088342)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bfa710c3990e55 0x2ed629d82c7176a 0xfa429d87210fd6 0x3884510842b1076) (w 0x38860b784c68fd7 0x19ca5dac83b1769 0x4fc39088ab1952 0x288429d81190282)) (q (w 0x1fac3184a21976a 0x20ec70747eb9442 0x2b470b4a218a76 0x874591825902da) (w 0x228439080db0162 0x1bfc3f5871b1442 0x1cbc41d853b058e 0xbc0208bb08fd7))) (q (q (w 0x288670c86309077 0x2ebe29d82c7175d 0xd4243ec87d08bd 0x27c29d4bb191a2) (w 0x184a5dac7eb0e3a 0x2c62654c72f1676 0x383e3188397872e 0x14ec3f58dc30e39)) (q (w 0x383a70cc2c70dfe 0x21f408c87210082 0x45c45088cb00ea 0x14ec03687eb0e3a) (w 0x36c16386ff1c32 0x21f616386ff0a76 0x2ebc5dacbb5022d 0x1c7443e8c0f1196)))) (q (q (q (w 0x1c82465c53b0fd6 0x2d2c39488cb1076 0x303c4508a570e3e 0x14ec3f5871d10fa) (w 0x14ec5da82c70dfe 0xb1c37f853b01b6 0x1fae2c38c5c8a77 0x10f241dc20b120d)) (q (w 0xbf423f487d8682 0x232e1c78adc88ff 0x112a52bc20b0e25 0x23425d7c0d71a0a) (w 0x22c3724bb58182 0x2c1c59d4d058ca2 0x383e15885329677 0x23c1fa8ae306fd))) (q (q (w 0x388e066843c9c33 0x32712cc730a75 0xd8c56148a19142 0x4844f9436389da) (w 0x29360d28a4c93e7 0x57a561c26b18c1 0x46c1714e278342 0x38ae67c871a9c53)) (q (w 0x1eda42bc85705c5 0x3242716c74f0932 0x389462e4c918342 0x38c63038c5c9c5f) (w 0x122a719c4511a0d 0x38d62c082e30a42 0x330271bc07b01f1 0x68c2ec4e398746))))) (q (q (q (q (w 0x312662484c49c77 0x27b271ec2ab13fd 0xd1c5c149ed8a12 0x2e0e40883890716) (w 0x2b3271fc50518b9 0x143c62e4acd82fe 0x390e021838a9c83 0x208a722c1a90541)) (q (w 0x117c37148238a26 0x161c38f445f858e 0x102c2f84e478e5a 0x1b45a54e498812) (w 0xd04286837a9c97 0x266e08c899a9c9b 0xe761ce83a10bcd 0xe241c5832b1691))) (q (q (w 0x393e42687a29693 0x40c639811b12d1 0x31ce058878092d3 0x2b6c62e4e5182de) (w 0x2f040e18d529ca7 0x2c8a72ac23903be 0x9ec6a94e519ca2 0x2747284e5784f2)) (q (w 0x9844a287e29cb3 0x396435281211c4a 0x395c728872b0cca 0x67c72a82a09cb3) (w 0x394412982511cb2 0x39564e28e5084a3 0x5bc037849b1419 0x7ca72cc1a514de)))) (q (q (q (w 0x7ce728825103ba 0x365c72dcadb1c5d 0x1e440f18257182a 0x127c6c5809d033e) (w 0x94472c87a90b0a 0x7cc0d287a31ca2 0x5bc72d41f39caa 0x16146c5809d03e6)) (q (w 0x39441288e590f52 0x7ce72a81a50f46 0x1c7a128c50519d5 0x9ac37f425799ca) (w 0x1c42274c158e2e 0x1cbc08d868899cb 0x365e2ae8c5c9b17 0x39463b980cd0e25))) (q (q (w 0x1bec3968c810f59 0x35066a087209cab 0x3174712809d119d 0x1da42c38782919f) (w 0x16742cb844b0212 0xa8c467806f00d6 0x233e036806b0e12 0x33aa72dc9070d35)) (q (w 0x104c58d4e5d8aca 0x14146fd879e9637 0x1e7c60280129cbf 0x10340df814f1bf6) (w 0x10542f385ed0bd2 0xe6c19087930e7e 0x1eb41ca87531cbe 0x17a61568a5e8027)))))) (q (q (q (q (q (w 0xfcc1fa83cb0765 0x397e2068d068767 0x74a730c08f07e9 0xa2443b4e638b52) (w 0xa5a144c03f1cc6 0xe5426e4e6385ae 0x25f427644dd807e 0xb1c0f8828892fb)) (q (w 0x399e2068b529ccb 0x2c7260bc467182d 0x23ba734cd4308ce 0x39ae6a180d70786) (w 0x37b43c185a10915 0xd343a989310f52 0x350c7358d1b1cd2 0x2f1e0a18bc69bdb))) (q (q (w 0x294e6d78d5f14a5 0x21fa734c1f10a4d 0x21fc4fc4e6b9a7e 0x13246154e6d85f6) (w 0x39ac1de88ee9cdf 0x39b46f685891a86 0x1c346a18d1b1a7e 0x36ba736cded0b12)) (q (w 0x16247354e71816e 0x318c3714e6b9bda 0x1bc6318e709ce7 0x16c37180f30662) (w 0x8040178ca100ae 0x346d5837b0032 0x1c4c6638a23072a 0x16a42d68dcd0252)))) (q (q (q (w 0xbbc357870b01c6 0x21b41558e6d05e2 0x1c0c19f88ef19fe 0x119c735844d069a) (w 0x37b42c48d431a36 0x36bc6508e728033 0x36ac1bd8143005e 0x331c5118395001a)) (q (w 0x16a42d687131b9a 0x464357870b01c6 0x33fc43682ab0032 0x11341a68703067e) (w 0x350c68d84671cd6 0x375200ccded0b12 0x8b46d78dcd17d2 0xaac43680191a66))) (q (q (w 0x666f685890b5a 0x3ec015814314a5 0x21fc6ea85a701fe 0x152437f85570482) (w 0x34fc00c85a51b9a 0x37941778ded0b12 0x119c68d8e6d05e2 0xd343de40199a86)) (q (w 0x3ec0a1802a80af 0x119c4778069175e 0x379469f887f05de 0x350c2338e6d05e2) (w 0x166c6f685891a36 0x357c2d540198032 0x35c4381402b8b12 0x373437f81290056))))) (q (q (q (q (w 0x350c2338d3f0032 0x37b42c48d1b0e26 0xae09c8b528033 0x373437f8daf1abe) (w 0xd343818713045a 0x346c00c8d331272 0x666f685891a86 0x16e65a85871ab9)) (q (w 0x3304079c43106f5 0x168c2ec40ff8b52 0x7840c1860e8663 0x166c27741e1834a) (w 0xafc0af8b7f093a 0x328c0d287950bc6 0xb042ec45ab9a86 0x190c1d18b450d0e))) (q (q (w 0x1dd465a82010f52 0x350c65181a50f06 0x21b415f88b090db 0x178a2d5cd430b56) (w 0x350c65185ab0576 0x21b60d28a628b57 0x1274155894116fd 0x190c4db813b0bb2)) (q (w 0x16b40f08041008e 0x350c65181a50f06 0x350c436805a90ff 0xaec2ec486d9946) (w 0x16ac353887f10da 0x16ae6518d43034a 0x190c09d83a30919 0x1eb457685a90b5a)))) (q (q (q (w 0x3459a87830f52 0x21b635385ad0b56 0xb8243fc2c11add 0x350c49381290b5a) (w 0x16b42d5800d166a 0x1eb2493c78310da 0x2cd42d487a9091a 0x4a42d685ab001a)) (q (w 0x1ea2511c78310da 0xec2e240138026 0x114c0e985f1006e 0x1e4c39f86c10b52) (w 0x16ac0068b350eea 0x249c0cb886d0b5a 0x1e0c3d4839f0736 0x328c26d80131a0e))) (q (q (w 0x288c3c1886d0252 0x21fc33d40139c8e 0x16ae092812f0d32 0x18dc6bc80db04d9) (w 0x69400985870b56 0x391c08c8d431946 0x2dfc24e89b68b57 0x7840d28201008a)) (q (w 0x16a42d68dea8d83 0x1da43b985ab1c8e 0x1dd600985870eee 0x2f2c3c9c96f0bb1) (w 0x6940e48775110e 0x4c2c385ab1c8e 0x16a2d5cd431946 0x16e6a182bb057e))))))) (q (q (q (q (q (q (w 0x81c2f2821d0dd9 0x183c0b0805b0542 0x391c0d285ab03c2 0x161c3bb8d431946) (w 0x1b0402d45ab8026 0x16ac0fe85e30c6e 0x161c6a18e470ee6 0x2f8a2d5cca30026)) (q (w 0x16b42d5800d1af2 0x1b0600985871c8e 0x350a3bac0f50ee5 0x9ac360486d843a) (w 0x391c360c7730eee 0x4c2c3886d0dda 0x16b456f8776910f 0x29cc43686ed1c8e))) (q (q (w 0x4c2c3807100da 0x350c44385d90556 0x342d48b9e90db 0x65c723802f0b5a) (w 0x161c3b985ab10da 0x161c6bc486d8026 0x16b41af48878026 0xbc6a1835f8b52)) (q (w 0x3472381f110da 0x221c63b85ad0b56 0x391c2d685ab001a 0x221e00985870ee6) (w 0xd7a493c0d501ed 0x384a1afc1f118ee 0x36c704863703de 0x161c2d6800d0b52)))) (q (q (q (w 0x391c01785ab0026 0x288e6a1888710da 0x2872424c8490ed1 0xaac3ba4a1d8582) (w 0x221c5118849103e 0x161c6a18e4710da 0x16b42d5800d0026 0x21b60f887728eeb)) (q (w 0x21b4155884905c1 0x16b42d5800d1c8e 0x452443c0130b0e 0x21b444380911956) (w 0x1dd42d685ab001a 0x391c00985870556 0x9ec13c8d5c90db 0x350c3ba8ba0910f))) (q (q (w 0x207c14e81169447 0x350c4368775013a 0x1dd66a1886d0bb2 0x1dcc723884913bd) (w 0x35342d685ab001a 0x161c3ba86ed1446 0x46408a47758026 0x21262658c4a903f)) (q (w 0x1dca436c0551b35 0x1dd43604a238996 0x4c2c386ed1c8e 0x16b413b8e348d83) (w 0x294e20781210b4e 0x221a576c5ad05c5 0x387c489805b1c76 0x1b0400985871946))))) (q (q (q (q (w 0x1da436080b11a86 0x24c02dc0130b0e 0x294c6a648878d82 0x391c3ba8bcb110e) (w 0x161c3bb87690ee6 0x7c41fe48878026 0x16ac0068e470ee6 0x1dd43b48c870b5a)) (q (w 0x16a1fec0130b0e 0x1d5c1fe8d4d0136 0x4c2c386c1110e 0x9e410882588027) (w 0x8462038b5280b7 0xff60f381f11749 0x169c2d6840d1c69 0x1b063e58c5c8b57))) (q (q (w 0x1a6c3abc1211a81 0xfc23bacdf30cb6 0x3172443cd0717d6 0x2ba462e4a538026) (w 0x1cb4685871c966b 0x2e7e165853a968b 0x36743c04ba598ba 0x2f2e2848ba4975f)) (q (w 0x1e02345c68b0ef5 0x1e02429c8531802 0x26143364beb8a12 0x30060d284ee930b) (w 0x1da2625c3050ee5 0xc8c3064c778b1e 0x24d40af45258a4a 0x398c62e4cab830a)))) (q (q (q (w 0x1ac08a4cc78206 0x14ea685c04710e6 0x3444c24d3f8592 0x1b3c16386c70182) (w 0xb1c06d86c6930b 0x350616386c71846 0x2c24d0c09d1341 0x268405680971842)) (q (w 0x1b1c15f82c10dae 0x303c4c249a1858e 0x268406f82990da2 0x1b3416386c71a82) (w 0x26fa366c6d30dbe 0xb1c363809d171e 0xb1c36380db0d9a 0x1b1e69f82970d8a))) (q (q (w 0x254414b46cd973e 0xa5c04e86d19a7e 0x268606788d0930b 0x26840a380ad1819) (w 0x1b444c28047022a 0x36824c2c6cd052e 0x1c1c0388bc9181e 0x2e5c06e88750ce2)) (q (w 0x234408a8119058e 0x45409f8a3d008e 0xa5c4c2809d008e 0x1c0a4c2c6d10d9a) (w 0x261414b82c701b6 0x1b324d0c297022e 0x26141638703178a 0x268406d821d04be)))))) (q (q (q (q (q (w 0xa5c16389850e06 0xa5c368809d0da2 0x1b340818e248d9b 0x3722368cc5d0d9b) (w 0xa424c2c15f02d2 0xaac5f449a192be 0xf140508404937f 0x32ac12f4b8f8622)) (q (w 0x6f410f810918da 0x1740398b2d13de 0x2f16206848a972f 0x2c43a34bc98016) (w 0x17424c862297d3 0x94c10f889b1486 0x19dc714869480bb 0x7c416680d501b6))) (q (q (w 0x1b3410f889b001a 0x236a606c7510e36 0x30340d18b8d038e 0x2fa402e823d02be) (w 0x1d2c1308253030a 0x27140de87e280bb 0x20543fd8694838f 0x340f882e1013a)) (q (w 0x1b3415589c51cb2 0x17412c871b0ea2 0x17412c87e3043e 0x31a434a405d843e) (w 0xaac38d86cd013a 0x30cc13d86550fc6 0x1f8c11c89c5037a 0x1744f58a6f04c2)))) (q (q (q (w 0x1fee4168cc080bb 0x32ac45ecc131179 0x61410f89ef037a 0x165c2a142398472) (w 0x2e5a619c21f181b 0xe32634c4a90b2e 0x37e466a84bd1962 0x2e340708197001a)) (q (w 0x31a45968c1b1162 0x12a45cb823d1826 0x97c12c818502c2 0x160c5964b8d843e) (w 0x2e365c68cb19866 0x2e343f18c691865 0x2cb202ec6cd00ba 0x87c12c825f0472))) (q (q (w 0x1a8c53086628473 0x2e3608c811b0256 0xa32619c5a71aed 0x2ccc3d68c051856) (w 0xd7a146c4cd0f52 0x7244624c05807e 0x1ea472a8ca31a36 0xc0c2664c699262)) (q (w 0xc4c65987d91526 0x127c2d382ef110a 0x38422583ad133e 0x2c3468e8783081a) (w 0x13363d68ca31a36 0x1f66058828d0df5 0x1f64442c16b155d 0x32d43c184cd05f6))))) (q (q (q (q (w 0x34741518c2d057e 0x112c5868075077a 0x328c070899f093e 0x346c2d68c69001a) (w 0x3474442828c899b 0x85c03a8cb511fa 0x22c461182a30df6 0x38424f859d12ce)) (q (w 0x346c2d68c69001a 0x328c4cf889d08c6 0x114472f428d899a 0x12e640384b8899b) (w 0x2e3408d80df19d9 0xb043418b331946 0x1f6668d828d0b0a 0x244a178c2f111f5))) (q (q (w 0x161415f8c3104f6 0x12e468d82bb051a 0x2ccc15585ad0fb2 0x12e614685850f4e) (w 0xb7a3ecc62312a5 0x16b43d3826b1556 0xb043418b330556 0x161425c86f71a36)) (q (w 0xc0c70c44b9851a 0x2b7a403c5a70b52 0x18a45f148858b5a 0x1bdc3ec826b19da) (w 0x343d38d1b1946 0x16143d18b330b5a 0x346c65188c5051a 0x16941b385008fb3)))) (q (q (q (w 0x112c226819f0a7a 0x2c21b3c2a50546 0x3841b34501992e 0x12e468d8ca30fb2) (w 0x1f8c1e188fc86cf 0x346c4cf85ab0016 0x4cc23187a30972 0x328c1b384670d06)) (q (w 0x1e9c37b826b0efe 0x1404599828d0b0a 0xa342c2877f093e 0x328c4628d1a8973) (w 0x320437b45018972 0x4cc25c800d0a02 0x16b41b384670d06 0x1e9c3d18b331946))) (q (q (w 0xa3614685850efe 0x9621b3c0e10545 0x8f45cb44b99cb2 0xa3460d8e450972) (w 0x56615d81590f1a 0x198a25cc49b1819 0x16b4130827b156a 0x29bc0b684b88a03)) (q (w 0x1ca461886830a02 0x56414682bf0582 0x1f8c4f544b98556 0x5640cf8c3102d2) (w 0x56614684b91836 0x65c2d4883900b9 0x306c3f189eb02c2 0x12e42d68159001a)))))))) (q (q (q (q (q (q (q (w 0x36c3514159851a 0xa3425c8b2d02b2 0x27140e381a882b3 0x1bc506849b02de) (w 0x16b441c41a9851a 0x9620e3c05d0b52 0x6a61468a6f0352 0x57a25cce1d0519)) (q (w 0x38411c4501917a 0x357229ec28d0972 0x16ae60d87f5057e 0x5842d681c70019) (w 0x6142d581970d32 0xa3425c81a913d6 0x71e29e81590b16 0x5bc280849b157d))) (q (q (w 0x12e44f58185033e 0x16ac0e381a9051a 0x12e44f581850a7a 0xa340ac858b0352) (w 0xa3425c823901b6 0x1bfc2c6872882b3 0x71e1d689e88353 0xf1c2a244b987e2)) (q (w 0x10346ec87048a03 0x101c53a853d8016 0x35f424d45ab851a 0x2402331c9cd0782) (w 0x2394146854501ba 0xa3447283c702b2 0x22450447d982b2 0x15242bf8d268feb)))) (q (q (q (w 0x169c3fa83ad0a8a 0x5643ec8d29051a 0x1fd653a828c8fb3 0x15c43b082770fb1) (w 0x5640d48d271b62 0x151420389a68ae3 0x15c41e087f50ec3 0x169c69381a904ee)) (q (w 0x5646d888e5051a 0x1f664778d668ae3 0x1c222b8c82f0ae1 0x6a431481290b1a) (w 0x5642d58d268c53 0x9842d3857e8b57 0x16ac0ac8d270ae2 0x15c42a485008ae3))) (q (q (w 0x5660ac828d11ca 0xa3431488291a51 0x1634341450191ca 0x279447245718ce2) (w 0x474694812d1b62 0x119c28045ab8232 0x376c47285ab0ae2 0x16ae1608b128a03)) (q (w 0x37c151859d0a95 0x140414685ab1ace 0x32142c58a3a8c53 0x20a665787688feb) (w 0x2874643858b19b5 0x18a428088290fea 0x18a61b98b408a03 0x1d5a363c6c70019))))) (q (q (q (q (w 0x9e45084757814a 0x20e60678dfc905f 0x208a45ec51519bd 0x145465c482385aa) (w 0x23ee2838e1a918b 0x388a431c50510c5 0xb2c42f49678b1e 0x217e2b58e608597)) (q (w 0x1b32178c2f905e1 0xb640e945b98b72 0x269e16c81d6933f 0x92a4acc51312b1) (w 0x158c3f542d785ae 0x28462b183f2941b 0xa2251dc4a31599 0xb1c5624289858e))) (q (q (w 0x2ad614b8c069557 0x218a21bc2c7086d 0x142416548638ab6 0x256616a89588597) (w 0x133a54bc125152d 0x14ec68444cf8142 0x169c53c83f0958b 0x165c2a283ad07d2)) (q (w 0x45c04282a3051a 0x25c64b88728959b 0xaac28085ad05be 0x2c4e15181591676) (w 0x11c58983c706a1 0x2b3606d828d159a 0x34ac209826f0971 0x2814045828d0b4e)))) (q (q (q (w 0x285a25cc9d302b2 0x12e430fc0df0c3e 0xf1c5d844b9959a 0xa3406f861f0122) (w 0x2b7c4b844b98972 0x14042d682a30556 0x12e46958159140a 0x162c3cd44b981b6)) (q (w 0x1e6e06989228c3f 0x1c02491c40d1411 0xa324e9c73b0b1a 0x10344f488e5078e) (w 0x349c135828d0b4e 0x376c0ac84b91a5a 0x12e625c81a90972 0x23c1d689231bb5))) (q (q (w 0x56469684b91a52 0x15fc1f4853c9247 0x9ac49185450a92 0x34b40d4828d0b4e) (w 0x304a29ecd2702b2 0x34aa491c2bf0576 0xa324f4c28d078e 0x341c3c24a098a96)) (q (w 0x34ac2808a0908a2 0x152c6954a09880e 0x151429e8595051a 0x1a324f4c28d13d2) (w 0x7a451d497592ea 0x2c4e72f86ee959b 0x14f2599cc930ddd 0x13345a0c28d0a96)))))) (q (q (q (q (q (w 0x2e364f485010e42 0xa342d381c71185 0x14040ac8b12838f 0x2e5e5a0845113d2) (w 0x2e345cb826b038d 0xad42e141c793d2 0xb8c0bc85c3844e 0x9ac630890705be)) (q (w 0x1de435c867d1763 0x14ac2d681c7081a 0x14f41428501051a 0x2e345cb8b4108ce) (w 0x33242a741c793d2 0xc8c2f7845d0c2a 0x16042bf835b07aa 0x169c2d68e5f0916))) (q (q (w 0x10ac280828d0a56 0x25d434e86930d22 0x10340ac84b9038e 0x12e40e3869b13d2) (w 0x1a8c2c58698838f 0x11762d68bb086b7 0x89c0d98179056d 0x241c16b82df05c6)) (q (w 0x169c2d6845d011e 0xa14280828d0a56 0x28140bcc26b0a7a 0xd6c4f4897102b2) (w 0x1e2c35e84b9038e 0x5e44b841b38b16 0x281425c835b13d2 0x6cc3b586b702b2)))) (q (q (q (w 0x341c4144179838e 0x185c1e0854f07aa 0x5fc2a485c70a8a 0x14ac2d385810afe) (w 0xb8c14681790016 0xacc15a85010b5a 0x129c28085ad05be 0x1ac56b41b38b4e)) (q (w 0x1ebc200849b061e 0x2c45f83c1139a 0x170a0e3c28d02f2 0xb7c17184a302fe) (w 0x1002113c57d0492 0x15142a48227010a 0x140429585a70b5a 0x281414681790016))) (q (q (w 0x71c472828502b2 0x2c1e281b3080e 0x1ab20d9c28d02f2 0x6cc0a681490bca) (w 0x227458641b382b2 0x34b450281c70846 0x2c45f8b3b04d6 0x89e146815902f2)) (q (w 0x71a15bc0dd13b9 0x2c2d383c10ec2 0x1176113828d02f2 0x19ea0d9c2270365) (w 0x20d2113c6830b16 0x117411388e50582 0x89e4b881b38366 0xf042a2859706ce))))) (q (q (q (q (w 0x89c14681790016 0x71a0d9c1b30352 0x6cc6958d271412 0x1ef430d83888367) (w 0x89e064867c838f 0x23921b3c197134d 0x36520acc159043e 0xd46da4389987a)) (q (w 0x11762458720806b 0x1c5a25ccdf50e11 0x3172280c64f04ee 0x63c5bf453d8abe) (w 0x33443e454f927e 0x18566af8b528b87 0x253a0d0c1a102e9 0x60c550461b878a))) (q (q (w 0x1af6232871a8d3b 0x196a3b0c08705ad 0x7f442b478b84ee 0xdbe1b7872e8f7b) (w 0x1b8a42bc9750d51 0x9ac3d5487d982a 0x269e37c894f8e56 0x15fa4f4cacf18b9)) (q (w 0x2d4c3d54a098fc2 0x3262550c7550f0a 0x1fcc5224b41812a 0x389442b82e2971b) (w 0x62c5374b978d22 0x122a463c169118e 0x31bc34d4bb18fc2 0x2e5e0f88b96980f)))) (q (q (q (w 0x277e37489df0ca9 0x3036352803f0ea1 0x1e82609c41d0ca1 0x1e3260ac7550a22) (w 0x24aa618c76d0b16 0xd6a30fc1630c3e 0x4643fa81291912 0x1fd4160897111ca)) (q (w 0x88c0d9435b91ca 0x24ae00988e50feb 0x31a66798c811a55 0x6cc10f861f1409) (w 0x2e2230fc8e50026 0xbc4ac4c6f8126 0x13cc0e3800d032e 0xd2417a84ed16fa))) (q (q (w 0x321608c8bf8838f 0x18c40988673109e 0x81c44d41318e42 0x123c24e8537190f) (w 0x14143934c898a56 0x35543a84c938e56 0x1bd404786a09933 0x1b8c2c486fa9947)) (q (w 0x55c0ad8aea995f 0x16243964aeb82ba 0x163c3864cb38dfe 0x101c5404cb58eda) (w 0x1c8409786389503 0x1c6a097c65d0cfa 0x1c4a32ec72b072a 0xb9c2f54cb9872a))))))) (q (q (q (q (q (q (w 0x12e21bcc37906b2 0x2b3c6a3813918ee 0x230c1688ca28bd7 0xfbc61283f107de) (w 0x3096429848a85a3 0x328e38b858f0eed 0x1aa2524c13d1491 0x28c664c64904ee)) (q (w 0x304613082591822 0x2caa073c32101cd 0x2ad266fc1ff0402 0x119c3dd805f008a) (w 0x375c5ba80b71a2a 0x35403d87e30bee 0x359c16085e30d3e 0x4643ba801519be))) (q (q (w 0x2ad630d8bb280bf 0x20d202fc15500bd 0x359c02f8cf7042e 0x359c02f8cf71642) (w 0x20d603d892680bf 0x249e146855918b9 0x8841e28b8f1529 0x1c4c2818710952b)) (q (w 0x2dd60288e249643 0x2de05e823b016d 0x1c1c0638c530ce1 0x210c62e40c7987a) (w 0x2b164b88ac48477 0x1c6a574cae914a5 0x1caa61ec6770562 0xbf445e4c539b7e)))) (q (q (q (w 0x19c07c4ced898a 0x335c3764cf780e2 0x231421a83f499af 0xbf441f846e886b) (w 0x1a9408d86849a13 0x346e13b86729a2b 0x16bc1f983770ffd 0x33040738d068fff)) (q (w 0xac4163887705be 0x3476099878481cf 0x35063c2813b0c89 0x350e6c28bab102d) (w 0x3536344813f0c89 0x109a68dcd1b0c8d 0xc942944d55864a 0x27b64f686849abb))) (q (q (w 0x35be110806b1135 0x10026b8c4990b05 0x2d21dbc3b70842 0x235c6c983951336) (w 0x302c49f819517a6 0x101c1fc823700ce 0x20045638547034e 0x186c41e83c517b6)) (q (w 0xbbc1a4883f0eaa 0x236c57e84990f32 0x2f5c57b42378f56 0x4cc328483f861e) (w 0x19f24cdc6470cb6 0x396c3774af78256 0x2cdc70182fa9aef 0x31742968988966f))))) (q (q (q (q (w 0x24f42c0872b0a32 0x1074245841d0a76 0x1b9439786510eae 0x144c3ea47579676) (w 0xbf431184049afb 0x340b184db131a 0x13ca311c6e50a76 0x1d42028965070a)) (q (w 0x45c31187290552 0x188e295849d0e4e 0x359439084851985 0x46408b871b009a) (w 0x9fc514498d8222 0x9fe2158623131a 0xaa403a83970e41 0x31721cbc71b0232))) (q (q (w 0xe5c31846239ab6 0x44413f88d10082 0x694311427f822e 0x15942c3853b11a2) (w 0x220c1c7845c872f 0x644203849f09d6 0x2564393898d060e 0x9fc0cb8397001a)) (q (w 0x10ac295853b0dca 0x44408c8117005e 0xe5e0d18caa84ff 0xe5c394850f03ad) (w 0x252c0b081dd001a 0x1c9429d81971bc6 0x117608b827f005e 0xaa22c3c0a31645)))) (q (q (q (w 0x378c10e8397872e 0x211a2c3c7250b0e 0x282c22e871f10aa 0x28c11c872d0b0e) (w 0x161e72f872e88bb 0xf9e38d83c707cd 0x113c19f86010e55 0x1c8401780dd078e)) (q (w 0x211e5de837e8c47 0xf9a42ac5070e55 0x159c5fa43e78c46 0x188e1118b4a8acf) (w 0x1c6c6c1802f108d 0x35c227833f1356 0x211e25883e9078e 0x1c824acc85f0dc9))) (q (q (w 0x2c742c3c4510b0e 0x11bc6b38c5f067e 0x1a44017871b1b06 0x161a4c6c4b107d2) (w 0xf1c4c6880b1ace 0x2e4a2c3c3e7108e 0x225c5d98207011e 0x2ae44d585470dca)) (q (w 0x1c9c24c83c71ae2 0x1a4429d83e90b0e 0x35c44ee43e787ce 0x1c9424c89cd00da) (w 0x1b922c3c3e70e3a 0x26ac6c189971aa2 0xf9c38e83c10a76 0x202a423c5870e4e)))))) (q (q (q (q (q (w 0x27dc4b28e03113a 0x1c94423889780d6 0x161c1f3871d0782 0xf043928896908f) (w 0x161e2c383e70e3a 0x1cbc59d892d0e41 0x1efc32885450a92 0x161c4ee809500da)) (q (w 0x1c741e088470b4e 0x6a1f3c72507ce 0x494352401b832a 0xbea2c3c72b0c82) (w 0x1cba423cb6f17ae 0x2f1438e4897978a 0x1c7c1d88966925b 0x265e01485a4931b))) (q (q (w 0xfba5b7c37300b9 0x7243604bbd881a 0x190401886a497af 0x1e845e2877c8063) (w 0x564009475f8ebe 0x2fd66f8865a82b3 0xb2661c7cb1749 0x1d8a016c15b05ee)) (q (w 0x36563328d659602 0x14e02a805301ed 0x1c8202ac3491329 0x13fc4cb4a219442) (w 0x56c68c499789b6 0x31dc3844d1982ae 0x4c5218cb498ef 0xa6c037844e9b37)))) (q (q (q (w 0xa34009834d138a 0x282a4e2c7e316de 0x387c24e4a0b81c2 0x8d40af89791b43) (w 0x68c570844d1846 0x4c1a689c51416 0x4c0708b6f051a 0x10a450049c596de)) (q (w 0x2c4183830d0b42 0x114444e8dcd1c06 0x4c575834d163a 0x6ca214c9c5051a) (w 0x10a411083c71436 0x2b860588c769437 0x2dbe4e282211136 0x12642a18595132d))) (q (q (w 0xb2a2cac1b313c6 0x6f42ca499782c2 0x88450d8b6f034e 0x13c20d3c429138a) (w 0xd3440585450b3e 0x69c11081b3078e 0x16564e28ae08853 0x10a411081b30932)) (q (w 0x69c11081b311ba 0x16662cc8b1c8853 0xa34009834d09e2 0x36da0d3c1a70852) (w 0x5642ca849900da 0x26aa214c1a70026 0x69c278c06f00d6 0x8840d941a78852))))) (q (q (q (q (w 0x69e0d38429851a 0xa922caccbb1749 0xbf430c459f9286 0x250e597868291bb) (w 0x17d24e2c5051aa1 0x2e7c24645f58212 0x2c433e4a1b83e2 0x354617e885e96df)) (q (w 0x160c1e389010a81 0x333c5b98c5c9203 0x9844468ae69b57 0x1a2441b867c9b5f) (w 0x15241e28d690cf2 0x19cc6d780750a86 0x20de28e86848cf3 0x19da6d7c59702a1))) (q (q (w 0x1a1428185070052 0x163c11085411b56 0x19e42a382230ce2 0xb3a2a0c9010cf6) (w 0x1362167c4c10326 0x15c219dc33b032a 0x2a7432346798fea 0x1a043448bab012a)) (q (w 0x17d420388668feb 0x19bc57387f50052 0x1a0434286890162 0x19cc2a0849b09b6) (w 0x98412e8ae68beb 0x24062658c2a8feb 0x2b9a6d5c40d10cd 0x1a241308d1b102a)))) (q (q (q (w 0x10342fa800a9b63 0x132c2c0867d0d12 0x19e22fac6890962 0x15042fa86810932) (w 0x150424c89428cf3 0x17d434045418cf2 0x15063398db10a82 0x389406d809d0471)) (q (w 0x17d6163867116e6 0x19e61e288190809 0x333c6b486810142 0x1a242fa85410ab6) (w 0x303c71245418d0a 0xc1c33b45f596e6 0x317428285070d02 0x1a2434385590bea))) (q (q (w 0x1a142a083c30026 0x2c04a825b0406 0x101c344840d1592 0x32ac59142038cfa) (w 0x17d648889d501b6 0x19fc5b98e25013a 0x2dca40cc2c70ce2 0x19c440c80ad1226)) (q (w 0x67c1544819858e 0x9ec06d8d99043a 0x16e04e805b1222 0x244c59183970c41) (w 0x19fc02d80db043a 0x27433f85f5013a 0x1c444d8b6e80b7 0x2d4c3424397813a))))))))) (q (q (q (q (q (q (q (q (w 0x44433b81190cfa 0x274101839711a2 0x20644158684872f 0x5844f686268beb) (w 0x17d468d87f50282 0x45c088802f0232 0x189e04e88190d12 0x21c23facbf10915)) (q (w 0xe5c336862704c2 0x368c33b46278ce6 0x1a242ac812f0086 0x1a1c33885891032) (w 0x17d408c81150a82 0x16c1cb866d0c4e 0x1a1202dc09d0ce6 0x284c33d43978a12))) (q (q (w 0x46409c864713ca 0x19f41cb86851056 0x20642a086870d12 0xe5e339805b15ce) (w 0x19b408c8895025d 0x11c3fa4627872e 0x45a323c2030082 0x162433880df1c96)) (q (w 0x15043438013051a 0x19f43138647106e 0x1a242a086870ab2 0x16c57388190406) (w 0x16e1cb866d0ce6 0x16241cbc51d0cf9 0x150434385590ce2 0x189e40c82030d12)))) (q (q (q (w 0x15043438559072d 0x80e40c82030d12 0x189c1018a4d0519 0x19cc34288190a82) (w 0x24c5c48b6e8407 0x80c1308d1b15ce 0x1a12101c6730d12 0x1a2440c855916c2)) (q (w 0x19c42a086870b12 0x346c57389130cda 0x80c339868904c2 0x19cc101866d0bea) (w 0xada02dc05b1ace 0x15940df8799013e 0x80e2af856b0016 0x8da1cbc0431019))) (q (q (w 0xbec1e28ac70b26 0x157c3cc883f0ade 0x6fc24c856b0016 0x8de12188450aca) (w 0x10b41888d031c85 0x2c0718457028e 0x80c69288450ad6 0x10b612188d70232)) (q (w 0x2cec21687e51a99 0x90c08c87ab0b66 0x1d52216c55f0e5e 0x4f44068ccf19fa) (w 0x21142b5800b0132 0x1eac1018d250f32 0x90c46b81190abe 0x15ac0058381085a))))) (q (q (q (q (w 0x150604f8b66885b 0xf1420282fd06fd 0xd0401785af013e 0x211421685410eaa) (w 0x15ac0058565037e 0x80c69282370f4e 0x1aa4101c55f0486 0x65c14a42378abe)) (q (w 0x10b6228848686ff 0xe02243c2431089 0xaa21c0c041027e 0x76c624417782ee) (w 0x246c3c241db805e 0x33aa2c9c6ef0cb6 0x5bc3d045f58a06 0x306a313c50b03be))) (q (q (w 0x2c43c246478582 0x19ce170872c8cdb 0x1bec0b4809d04bd 0x38945cf82c90dbe) (w 0x6f4616815f0e5a 0x1c543ca82a30552 0x87437d4677858e 0xb1c38a872d0592)) (q (w 0x115c71c46778cee 0x1c5406d8e248cf7 0x32dc33bc677058e 0xa344d580128fcb) (w 0xa3472087a48feb 0x363a40cc677037e 0x101c2068765012a 0x2f8c3d448378f5a)))) (q (q (q (w 0x20fe39689310dbe 0x199c41f82770f59 0x13743c146678e5a 0x137636f872d03e2) (w 0x20fe146881d0025 0x11444988d030f05 0xeb442f876490e3 0x38417e87f50786)) (q (w 0xa3441f88711402 0x1d4c0d386fb0026 0x20dc71a483f89ba 0x35cc3d6849d04d6) (w 0x1e0c3338677037e 0x4c146872d1262 0x13743a981a70df6 0x6fc2848c5d107e))) (q (q (w 0x113a26ec6df0cee 0x3144223483797ee 0x1ea2223c37b067e 0x4c63c44dd89ba) (w 0x199c0a089e4907f 0x190a26ec4dd0d4e 0x1ea21ddc4dd0776 0x6fc36f80131bfe)) (q (w 0x1b7c33b83bb0e5a 0x35521ddc72d1262 0x39a43e283cf0372 0x14240f78e3910b2) (w 0x1cfc26d87a90746 0x190c1dd89310f06 0x206436f872d09ba 0x6fc36f883f0dbe)))))) (q (q (q (q (q (w 0x37ec24541ef8cee 0x1eb428387531262 0xeee3d485050f3e 0x1d941e4840d045d) (w 0xe2c186831105f6 0x146432180450fa2 0xe3c1d1839f0736 0x6fc3ca873f0776)) (q (w 0x1e7c3d685070ea6 0x1e0c0f787a90a0a 0x8be0708b6c837f 0x1ea21aec35d1041) (w 0x33aa1cdc7a50a06 0x24ec5a543bb8a0e 0x226a1e4c28d034a 0x25c5c444dd8466))) (q (q (w 0x1bec64d80b08a33 0x2c8a321c26104d6 0x5bc058466782de 0x7bc321832c8d4f) (w 0x6434387ad1262 0x190e39687e50e2a 0x4c14680751355 0xe5403a88368d0f)) (q (w 0xbc5a586870ea6 0x4c321896d01c2 0x1ea40f787e5051a 0x24c433b86728dbf) (w 0x8bc15586df03ce 0x1f94009828d03de 0xe6c0df81ef8c86 0x2d5424541bf83de)))) (q (q (q (w 0x60c26241ef87e6 0x6fc3c14183831e 0x8be0e18c28837f 0x11721cdc5fb0765) (w 0x8bc15043b381b6 0x8be0b781df183e 0x87444d806b1695 0x210426481da88bb)) (q (w 0x6fa0edc5070732 0x12c46d84f1131a 0x17f40ff81c5067e 0x314c38d41c58d22) (w 0x104c6598b451356 0x8f439785450aba 0x1c7432881c51732 0x27403780a10126))) (q (q (w 0x23b40ef8bc100d6 0x117437f816f0a76 0x71644d8085183e 0x26ac5d984eb089d) (w 0x1ac037816f0876 0x1c720e2c89b038a 0x237c5a2423d9c2a 0x10ec04281c5047a)) (q (w 0x24c328806f02de 0x11fc47541c59136 0x84c24b82830326 0x1c7405281c502de) (w 0x23ec395423d91b2 0xbc02082fd0c62 0x64c38d81e311d6 0x1c414188d10d3a))))) (q (q (q (q (w 0x1a4403684970466 0x2940e2816f047a 0x76e0f381da847b 0x8f638e8e150479) (w 0x1c6c4d58bd10e3d 0x7fc247863103b6 0x2e6439582cf11da 0x1c403a84971a26)) (q (w 0x81c0b787250426 0x2b5465981bf038a 0x236438e86c908ba 0x8cc13d8e2683b7) (w 0x19440ed8c9b03be 0x7140b78725047a 0x8840e241db8d92 0x234c42a8cea847b))) (q (q (w 0x1b47068a290e36 0x71411e8cb303b6 0x1b240b7845d0dfe 0x76e0b782ce838b) (w 0x1b240e2849f192d 0x6ac04989d4847b 0x31742ae872e8357 0x69c394850308bb)) (q (w 0x8f40e28a950e3a 0x23ea23fc72b0a76 0x2fec02545fb85fa 0x11fc364816f047a) (w 0xe8c098889688ff 0xc4438e86310e42 0x63c47585fb0e36 0x6ec318872b040a)))) (q (q (q (w 0x5bc23f81e311da 0x1ac49a41318d92 0x109453789eb1012 0x1caa0ddc02f0e4a) (w 0x6a437f87290bea 0x5bc0dd823c840b 0x4c60e286c90262 0x1ca429d8b2f0e55)) (q (w 0x854050889a8377 0x7fc1008b99047a 0x1c7223fc1310d92 0x6cc397847f1b2e) (w 0x1cac5cc8503042a 0x1b2429d81ff0402 0x4c411e81c50e52 0x6ae70b81aa88ff))) (q (q (w 0x6cc21d845d0e39 0x78c0228d5b0442 0x71411e813108fe 0x4c629d86c902de) (w 0x15120e2c55d1749 0x4c4649443b9376 0x249c0df445d8a12 0x17d62b28c5c88ff)) (q (w 0x19922fdc5030aed 0x17f644a864b0a12 0x179a321cbbb037d 0x17aa325c45308aa) (w 0x196c6a281191b72 0x27d432b46739336 0x2fe4617864d1752 0x19cc2fe8d450232))))))) (q (q (q (q (q (q (w 0x196c6a2899b0856 0x390a2ddc1190b76 0x17f640882fb0616 0x34c088806f11dd) (w 0x266c08c85bb0cb2 0x6fa32bc65b1a8a 0xcc3744659939a 0xcc3aa46738c5a)) (q (w 0x216431640338c8a 0x1d1c3d88dde8cef 0x1a7600686390f02 0x11c632284710f09) (w 0x241a2c9c1070b25 0x22c37c46df84c2 0x1e0462586fb8cca 0x1cb6483800a8e2b))) (q (q (w 0x14c42a3c547037d 0x13ba298c3ad091e 0x14143d544898912 0x1cfe1b986cd18ba) (w 0x191443581fd0f55 0x2dc415580450e5e 0x36123a9c1a70bb2 0x1d4c39f884500ba)) (q (w 0x36c3548d8b06e6 0x6ca39fc4b101aa 0x57a3a9c01311be 0x79c48c8b7f0576) (w 0xaac60182e1067e 0x1e6446f85d9037e 0x1eaa3b2c3730d9a 0x1d943c1c7a70a06)))) (q (q (q (w 0x210c397875318ba 0x1e845a3889b0ece 0x1aa43bb8d8b0e7e 0x1c406d80d501c2) (w 0x1b34060807300d6 0x1b34520473f86e6 0x1d9639782ab06e6 0x77c0b089d90499)) (q (w 0x1aa439f886b03ce 0x1b3437e8765008e 0x1d9639782ab06e6 0x29740f386270f4d) (w 0x1aa439f886b18ba 0x69c1b986cd008e 0xaac39787651482 0x1cfc15283730d9a))) (q (q (w 0x4940f387928c4f 0x11c35481df0e5e 0x4964cc80450c8a 0x1ddc3d3850b0fd5) (w 0x2ec3f989d7038e 0x23c04387670cd2 0x1d41b986cd0f32 0x81c036824d00ce)) (q (w 0x2f041b986cd0552 0x5840df80470d52 0x5ac24e87a1030e 0x1bf44cc873f169e) (w 0x1d9a092c12502d2 0x362c5148627011e 0x70c15e86a902ea 0x1d460586fd11a2))))) (q (q (q (q (w 0xaa45ab821d00da 0x496092873f0bb2 0x4940bacb4f14f5 0x36140b7894a8387) (w 0x4940e189ef0c0e 0x2846a141258e7e 0x181a0e1c845102e 0x5bc6b781c79296)) (q (w 0x1512313c1250386 0x1c42ec873f8b2e 0x189c53d8843078a 0x71a0bac1750c4f) (w 0x70c0ba89ef02de 0x302a0bac627024a 0x5d462e41c7857e 0xf22313c125182a))) (q (q (w 0x12c3b3808f0402 0x254c58681e10d52 0x13bc53185a31816 0x4943138013051a) (w 0x1d45a7849d02ea 0x176410e86fd042e 0xaa410e86fd1a7e 0x2d5c0e382a48793)) (q (w 0x78436c8c0a838f 0x71a2d1c1a516ae 0x20dc00941c7834a 0x1bf403a82c918ba) (w 0xbc154817514ba 0x63c5df872f0b46 0x1eac1cc850702d6 0xf245bf82010c8a)))) (q (q (q (w 0x6940928755038e 0x4a1ccc071038f 0x1cc0708c5d0e7e 0x1d540ba87ab0a0e) (w 0x6941cc82a1024a 0x71c06d8e25038e 0xf240ee8b22838f 0x1bf410e809d1136)) (q (w 0x389406d872f0592 0x6cc111828c8593 0xf0c1e38e308733 0xb24070839906a2) (w 0x6fa1e4c1c7150e 0x252c53d45a3969e 0x245c55a46278c0e 0x70c0cb81dd0c4e))) (q (q (w 0xf243bb875502ea 0xb2462e81c70f4e 0x71c1e48d2b150e 0x70e5d581be82eb) (w 0x10142a285970fc5 0x6aa1e4c223078a 0x35bc3fc8c9b0126 0xf2442188170cce)) (q (w 0x4940ee8627038e 0x17454c41ab82ea 0x7741b986270356 0x150a0bac175024a) (w 0x6ae11185831b5e 0x5d462e81c70f05 0x5d60e382c90732 0xcec26c8193017d)))))) (q (q (q (q (q (w 0xb260428b88838f 0x19421e4cb4b0019 0x174c66f44d98cae 0x322a2e9c1ff0402) (w 0x1ffa0a6c14d0292 0x6fa044c089081e 0xb5462e462791b6 0xf061e081be8ccf)) (q (w 0x6fa10ac215037d 0x15540df421b8436 0x150e2a181be8aab 0x6fa2a2c545037d) (w 0x14ac2ab44998932 0x88e11181be8aaf 0x6fa24fc52b093d 0xa40df453f8a7e))) (q (q (w 0xf1e1e381be8053 0x6fa1e2c3c5037d 0x14ac112421f843e 0x88611081be844b) (w 0x6fa39fc52b11a5 0x14ac24e4765937a 0x1d9e4fd81be893b 0x6fa3c9c9eb037d)) (q (w 0x15bc0df47959456 0x1e7e3f681be8adf 0x6fa3d2ca6d037d 0x2bf40df47a99112) (w 0x1ebe3d781be8f5b 0x6fa3d8cb15037d 0x2b940df47e594ea 0x1fe65b581be8fdb)))) (q (q (q (w 0x6fa3e0c7c1037d 0x2d640df46d58daa 0x20665bd81be9013 0x6fa0a8c151037d) (w 0x306c0df48219486 0x210653781be907f 0x6fa438cabf037d 0x27dc0df488998da)) (q (w 0x234e4ee81be912b 0x6fa10cc219037d 0x4240df48d9933a 0x236e48f81be8213) (w 0x6fa2a5c54b037d 0x33540df4815902a 0x181e295860691d7 0x3612476c52b1215))) (q (q (w 0x14ac67148fb8a56 0x244656381be9217 0x6fa48bc52b1b99 0x2ae40df483d907a) (w 0x154e2a981be9237 0x6fa48fc52b1a65 0x14ac2d047bf8f7e 0x160e2c181be8b43)) (q (w 0x6fa493c52b14f5 0x1fc40df40eb81d6 0x200640081be8fe3 0x6fa498cdc5037d) (w 0x25540df4337866e 0x250e54181be9277 0x31fa166c2cd037d 0x237c0df494b8a56))))) (q (q (q (q (w 0x254e5df81be91bf 0x2cd24aacb2d037d 0x1740df498d8a56 0x8e611c81be80bb) (w 0x4a331c663037d 0x14ac14640138a56 0x22fe45f81be851b 0x6fa4cdcb8f037d)) (q (w 0x2b640df45f78bee 0x26ee2958cae933b 0x2ba200cc52b0031 0x2a540df49bd8a56) (w 0x186e30d81be939b 0x6fa4eac52b15d5 0x231c0df49d99a12 0x191e32381be918f))) (q (q (w 0x6fa15bc2b7037d 0x19e40df49dd9ae2 0x211e42381be8cf3 0x6fa2a0c541037d) (w 0x14ac6d043e787ce 0x188e31181be93d7 0x6fa1dbc3b7037d 0x14ac3fa49ed9ade)) (q (w 0x27be65881be8feb 0x6fa4fbc52b14a5 0x14ac34349fb97f6 0x8f6295823c8d0f) (w 0x6fa2ffc5ff037d 0x14ac23f443b8876 0x6ae0d581be88ff 0x18c20dfce2d037d)))) (q (q (q (w 0x9ac651452b997a 0x6c44114a2b9a9e 0x290e41987129483 0x4ba3fbc7db0fed) (w 0x11c4064a53819e 0x29be69f8c5c94db 0xd4253ac7b718b9 0x2cfc38f4a7b8782)) (q (w 0x9fe392827f1b06 0x77a392c59d1619 0x26dc2028a0f1282 0x34fc537827f0e4a) (w 0xaac4ad811911a2 0x90c15480750bb2 0x1d3a13fc09f01b6 0x317404f80db11a2))) (q (q (w 0x29ba13fcd3f04fe 0x36c04f88d10e9e 0x51a13fc27f034a 0x1dc0778401015e) (w 0x9fc1118151078a 0x27c08b804112b6 0x8fc041427f81b6 0x1dc05783e301de)) (q (w 0x34fc56f40838802 0x5441e28082815f 0x20e04f895b0446 0x3be081823704fd) (w 0x9840ee8945053d 0xecc6e1821d1646 0x45c08c89511bc6 0x36c077809f12b6)))))))) (q (q (q (q (q (q (q (w 0x2db4392801281df 0x3bc06d83990c46 0x8fe06e8b9a81df 0xa7e37185fb0df1) (w 0xf8e3b4840d0eed 0x32392c92718b9 0x1a222dbc5b70a1e 0x250638b8785150a)) (q (w 0x1dc24a2c4571cbd 0x149429347719906 0x16ee09c85ba8a4b 0x1c0a507cb9918ae) (w 0x1c4c3848a6f96a6 0x2a1e2fa86f89507 0x38ca54ac91518b9 0x286255ac6ef080e))) (q (q (w 0x1bbc55a8a19823a 0x341c3774ab58cde 0x115c58686ec9573 0x2ad433784071a0e) (w 0x2866377866f1432 0x1c9255ac28d18b9 0x2b1e4598abf82fa 0x360250cca191376)) (q (w 0x2cdc55a4ac985de 0x1be45a986e91672 0x22cc0be84070de6 0x114450c800b0ac6) (w 0x2ad633784570dda 0x149c15a84d1084d 0x1932268c2e10a52 0x474096868d13ca)))) (q (q (q (w 0x1bb455a811d8232 0x341a096c66f08ae 0x4b43378407023a 0x47450686ec823b) (w 0x286400588b302fa 0x1a407d411d8dde 0x36447782c108ce 0x4b608e80190026)) (q (w 0x4b6096845f157d 0xf6e4a883db0dc9 0x23e222fc0710a89 0x347434448b384c2) (w 0x35043974a198e5e 0x31dc09d8db2956b 0x4cc3844abf959e 0x383a56ac6ff0ce2))) (q (q (w 0x89c3b44ad98192 0x2b962428cc0844f 0x3e124800f048d 0x1c82574c13915ed) (w 0x2ba626c8ae917fe 0x2bae0068cbb18b9 0x1df439381330d01 0x2bde30087208d03)) (q (w 0x19642c1806d11a5 0x1b1258ac6f315fb 0x317c0178bd5084a 0xd1c1a586e90cc6) (w 0xcac0be83e105f6 0x101444a854505fa 0x37403580710d1a 0x24c4225833f0a96))))) (q (q (q (q (w 0x2ae2195c3c10de6 0xcac228840707b6 0x27c4278849a868f 0xd1c44a8b150782) (w 0x11441ed8602868f 0xcae1a386e90656 0x17e41a2835908c9 0x1ed41be80090042)) (q (w 0x10ac1ed86e70d5a 0x1be41ca850709b6 0xf6c59940098dde 0x24195800b07da) (w 0xa3459b80128013 0xf6c2038ac7192a 0x4b2010c6ef0de6 0x84564811d0286))) (q (q (w 0x1be424583a30c5a 0x8637783db080e 0x2aa208ec5070e25 0x1c4a096c2f30956) (w 0x1ba21a2c7031b7e 0x227c1a3c3db1666 0x1c4c542868487db 0x180e0098ba48bf3)) (q (w 0x1b4c081802b0d8d 0x1b24015c6e10826 0x2b464f86dd0d9e 0xac64f4663801a) (w 0x1b743318c21012e 0x3436486d70d9e 0x36c52e402b9142 0x2eca331cc97093e)))) (q (q (q (w 0xcba362c495008e 0x60c53583131852 0x11c03680671246 0x2d2c5b681df10fe) (w 0x1b1424f81a50c1e 0x30020c1c02b01b6 0x6942ec89230b36 0x354c099851c8627)) (q (w 0x329c6e58b9919f6 0x21fc2ec8b5700b6 0xcbe06d89511a7e 0x4645cc851d1aa5) (w 0x29e459d82bb194e 0x7745d089770226 0x254469f80db065e 0x60c0b58313051a))) (q (q (w 0xac331800b0ac6 0x1c6c57b872a8057 0x16ec4d687908307 0x1dec3668e050cbe) (w 0xb1c3868dc30bc2 0x1db40ab815d02b6 0x11445e7865e8627 0x1dec1898a151c0a)) (q (w 0x1784366837305ee 0x1c342568c011b86 0x55c0ad84a9058e 0x2d340858e2502ba) (w 0x56c0ae81571732 0xc4e43487888217 0x366a197c1a718b9 0x25722ddc4af0952)))))) (q (q (q (q (q (w 0xb22ecc4ad0952 0x1a7c0a080591b72 0x1864017803f0cbe 0xd418189731ac2) (w 0x341218df718b2 0x42c25684a91802 0xe5417982f70752 0x1e443bd85d90e96)) (q (w 0x55c0ae815b0bc2 0x12a46008e10805b 0x22f45954035895a 0xd40ad815d02ae) (w 0x30040068c590606 0x1d2c08584ad0952 0x5740ad85e10bb2 0xb4379812d02ae))) (q (q (w 0x17643a583950952 0x1a7a016c7910ef6 0x1224017803f1062 0x12a4600800d03e2) (w 0x55c5cc810b095a 0x17643a5815b02ba 0x13bc0cb8822806b 0xd43798df718b2)) (q (w 0x300400681f1005a 0x55c5cc84ad0952 0x1e44085815b02ba 0x27541e38cac805b) (w 0x17943cc402d805a 0x81c0068c5902c6 0x22fc60086f31bee 0xb40098cb50b76)))) (q (q (q (w 0x55c5cc84ad0952 0xb6085815b02ba 0x33fc33f813315bd 0x16343bd810b0556) (w 0x2e643cc86f30f1a 0xa340ae8d191042 0x56c254802d095e 0x11040a8403582ae)) (q (w 0x346465680350b4a 0x5740168c31051a 0x32b2016c4ad095e 0x3201ac8bf00ea) (w 0x4b608580598d6a 0x1dea179c9970981 0x12a425588690162 0x122613084968883))) (q (q (w 0x31643cc86a71b56 0x55c254815d10d2 0x1e443bd84ab02b6 0x9ac206851c8983) (w 0x3584069826c89df 0x4cc09d868b0cfe 0x5740ab8b990232 0x1bca2ddc77b02b6)) (q (w 0x55c5cc84c109de 0x1dec085815b02ba 0x15642dd8791005a 0x1d2a2ddc0350f32) (w 0x271462e84430a0e 0x110e3c8802d0216 0x1d742ecc4410de6 0xd43cc85590b76))))) (q (q (q (q (w 0x110e2b284428b77 0x1d7422184410de5 0x13bc3cc4441806a 0x56c0ae81571732) (w 0x1e44016877b0216 0x10427d44438ac6 0x1a2c507867f1ac2 0x1bcc22181330276)) (q (w 0x5740ab8b990982 0x1db401a877b02b6 0x4b2220c4410b76 0xbcc3c4412d8ac2) (w 0x2e6425584a9025a 0x1e440ad815d02ae 0x1e34085800d0336 0x12b4254844117e6))) (q (q (w 0xd601a870d02b6 0x15942b083130de5 0x1e62096c4ab0952 0x12bc25488210ab2) (w 0x37dc3c442f3806a 0xbce17986f30ad2 0x2084379855f0f31 0x12bc25482f3025a)) (q (w 0xbce2ec812d806a 0x5740ab8dff1731 0x1e44179800d02b6 0xbce016810b025a) (w 0x1bcc006886901e1 0x1e6409984ef1bfe 0x12a42d282c10cfe 0x2e6425684ab095e)))) (q (q (q (w 0x1e44016877b0216 0xbcc2f0812d006a 0x3c60ab815d02b6 0x5746e5431388a2) (w 0xbce179815b02ae 0xc4c3bd84419a0e 0x4e44f2865e8887 0x2e6422181190d16)) (q (w 0x1dec0ad815d02ae 0x42c5f3874a8887 0x4b43c8802d0ef6 0xbdc23680f0805b) (w 0x1102078c44305f2 0x42e189877b0d16 0x18ec09d82f317c9 0xb4078810b148e))) (q (q (w 0xd418984430eda 0x55c0ae8b990ef6 0x2c434d402d82b6 0x3c6094872a806b) (w 0x1c82085c9af05c1 0x376c62e412d912e 0x1dcc282876e82af 0x576014854282b7)) (q (w 0x1a9434888571055 0xfec1fa800a85e7 0xbde1d6808505fa 0xb41fc8421101d) (w 0x1bb428f86e285f3 0xfe600c8c5c8627 0x1fca17dc02d05f5 0xb44e34441805a))))))) (q (q (q (q (q (w 0x11b6016889c8887 0x57a1ffc02d07fd 0xb43dd415f805a 0x118601684608953) (w 0x2032255c02d15dd 0xb44bf44ad805a 0x13060168ad6895f 0x2e1227dc02d167d)) (q (w 0xb447e45bb805a 0x178601688d28bb3 0x24ea31dc02d0f7d 0xb4030465f805a) (w 0x198e0168b4880c3 0x204233fc02d1a25 0xb44c2468b805a 0x1a9e0168caa8d3f))) (q (q (w 0x2fba363c02d1705 0xb44ec46c9805a 0xade01682b68d9f 0xe5a36bc02d108d) (w 0xb459b4397805a 0x1bce0168a6c8dbb 0x62211fc02d047d 0xb45c64189805a)) (q (w 0x17f601685fc8e1b 0x55a016c02d15f9 0x1c24163877f0a06 0xa5c29e41578f02) (w 0x1c64528886a852f 0x10f407087348e97 0xe6406082e905ce 0x1d2c426870109b6)))) (q (q (q (w 0x74c0cb884d0e02 0xb660e485b705b2 0x1d2e399808f15f1 0xb9c55e85b709c9) (w 0x1c0426d89d305d6 0xb94462869289cb 0x1d2c349475d85ce 0xbac2c4897a8edb)) (q (w 0xb9c711477b85d2 0xb94462478985d2 0x2ef23c6c73105ce 0x1e223c8c2e905ca) (w 0x1e2434947998b1e 0x1eee3cc87348f13 0x1a4a3dfc7990d25 0xb9c3cc843d176a))) (q (q (w 0x13244d9479985d2 0xbac1728d7c8fe7 0x203e0948736901b 0x4641558a330d26) (w 0x1c640f88be305ba 0x29a43a048118e7a 0xb5413588109043 0x162c39a87410e32)) (q (w 0x204649785e48b17 0xb54284858b18b9 0x157c3a0458b8e7a 0x1cf22c5c58b1047) (w 0x159416a882b96c2 0x199e28486669063 0x7c416a880f05c5 0x2a3c519480f8e7a))))) (q (w 0x9ac39e880f0d26 0x13e43a088310026 0x7c416a874104d6 0x203439c44f98e7a) (w 0x1b2c27c8718901b 0x9f3 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,1787965338231586822),(4,71032472395981558443851799),(5,1753174),(6,11677450286),(7,5963320608152758503055371069145128),(8,807172572689278726433099333704),(9,14630740083),(11,7933005263191676231825),(12,102265118482547),(13,15637545097),(14,531485235276660795),(15,6044430440735662447284741625708582),(16,119309226369078),(20,134704066871402),(21,69823362131476081516896302),(22,124259512541298),(24,711647913478316047),(25,927820696128839695),(26,126456119410718),(40,118209916428351),(41,63173310847859545213141137),(42,8670987641972487307438),(43,1058466322848489614),(44,783691213529661499),(45,1277980),(46,102816619053134),(47,6899870500373311791134),(48,4482848325663525781442146834940040),(62,7859258829188887683222),(65,968376734893424754),(68,33551270554512861903970329),(70,117570471175457090184601610),(86,12416393279),(87,544971293066715168),(88,15436537953),(89,7600842272125008134288),(91,7969808679346279465096),(99,8043618172539943247899),(115,16617317568843919526204783753802522650),(116,126454038265912),(117,995415378846400626),(118,824246153520562329),(119,118210050777247),(120,61579160985631),(121,37178527655730861717446670),(122,508942496047685664),(126,8117346603139205382289),(127,37178048031371698632917006),(131,1035927976296177703),(132,16375799922),(133,6420115491735554457632),(134,128658296397888),(142,102262031114298),(143,86871620321313),(146,932347938948333688),(147,436899746691670033),(150,47834125041696),(151,10470162465),(152,127005874454574),(154,292764765258981393),(165,10994736881380184383498),(166,531454995753885718),(167,194621209395299),(168,103366643630194),(171,128655343665248),(172,128657491681403),(173,126458467835994),(174,1017927327185518698),(175,12081004712),(178,914292853273387022),(179,10847144912192706764806),(184,1040455772025569454),(185,102816619380797),(186,102816082419832),(187,56523849896095909200216214),(188,128654806835287),(190,119309226336310),(193,113254664241166),(196,5903665253401217867913),(200,8523413693780991590574),(206,13282196222757367775272),(208,71032878224385271357874344),(211,13893034107),(212,128655343706176),(213,15168135282),(214,1058460275534569670),(217,15704932475),(218,87971601817753),(219,20106865611006487074551378498111995970),(221,128651048697920),(223,124808395112559),(224,1058472916629209118),(225,1035946125620854898),(226,549505682375368751),(227,8597155625830064529556),(229,33550089841283958229434394),(231,292187399250492547794767044630),(236,292766414593564689),(237,1040455771153162415),(240,1058448728514699406),(247,512550097484612252087598972950),(249,102816619552880),(257,10671284279),(258,128655343665216),(262,282282671080314557490545287182),(263,1378164162030895155),(264,977343248056573984),(266,100617462112370),(268,124257364779122),(269,12148170866),(271,102816619585650),(272,12282388594),(273,12550824050),(274,837769598330101875),(275,981870487116668955),(278,10671595673),(279,69823841746828046554751146),(282,103916131229846),(283,7986405406),(284,842273745968218226),(285,963870384003596350),(286,1040432126954569774),(287,1040451924875534486),(296,549504033309384763),(298,8671005662968670707854),(299,981871590655082529),(301,945838393240854617),(306,123617129618052973334986786),(310,788217906391629969),(312,292766414929133593),(318,101717040857255),(319,64986662674787239665254455),(320,87421510402063),(324,304557128347483404903075020831),(326,15704481907),(327,770182610516664370),(328,549472143847866394),(329,3837386685927263756335),(330,549471593488007194),(331,5829720632974593417246),(335,837769594168762422),(347,986406526565662834),(355,516155),(356,1040432681274695703),(357,508942495175229478),(358,1053945128820097138),(359,127008761127078),(360,569514684466311556304588169298),(361,1058432781971808286),(363,4353683833213707083798),(364,32341237754595830288080910),(374,14794739153262386675778),(376,120410953392282),(377,6715326445659416166430),(379,116011832631414),(380,8006855315719552426126),(381,14228750536),(383,4353868498393367126038),(384,4501415414540529909791),(386,4243188036150737166358),(387,127008090284239),(388,12027736550504451858438),(393,8043618185731533291574),(395,70730646931632093518160014),(396,86871888371745),(397,7748434238013682426006),(405,986406528108871734),(406,292766415130460189),(407,932345736099381310),(408,130306960482474),(409,7969822188495894134929),(410,65289705903524282327285908),(411,846779546565058674),(412,55616786528941771532173456),(413,1908873),(414,62266542601553249636319264),(417,262473514573395310948597170186),(418,7600896294977154826298),(419,113261912195126),(423,1058466322915647630),(424,1053962723422486682),(425,113260301500449),(429,1053962167827308577),(430,269902968788146322503121567778),(431,463043376430113058438271729678),(432,4169459609948851142688),(433,8707921672962785812686),(434,4464544447139758333984),(435,6309281895008751050766),(439,10604183585),(442,302090920856209824533436432410),(444,18279035125076699032666660217813532742),(445,495439944778072078),(446,495439944778039310),(447,770182610449481754),(448,968370137823682705),(449,8043618172537729196065),(452,8043618171432042995739),(454,1053962173465280654),(459,8523364149783822516369),(460,15705006203),(461,123314787545753412656742422),(462,117269494288329120636485649),(469,995409330659524750),(473,968376736504078400),(475,968391028141899890),(477,549504033309188155),(479,1040455772025569327),(480,120410953375858),(482,14430134386),(483,14698569842),(484,8670811985640677687342),(486,1360508812254935739502189928356846109486022690),(489,65288783368158364753363089),(493,12214255649),(494,1103511116020621519),(495,1035927977369919527),(497,119852807954519),(498,436896998114123801),(499,1058466318552809536),(502,117661570089014),(503,531473140380483654),(504,531473140380483606),(505,531473140380385302),(506,531472590289027094),(508,6862895925440354828350),(510,6124958605745427300401),(511,968389382297403545),(527,2434136767347830231678982132613144),(530,1053944579131490446),(531,32947139713123221101887532),(532,15704973435),(534,121502545150032),(538,2495028562604699297414883911655446),(539,571983612963129057768741756960),(540,549489738181656602),(541,7748465774756885626994),(542,549489187821797402),(544,119311441690777),(545,995413729243439254),(547,542281209871246917803211751438),(548,120410952949902),(558,100612898152512),(559,134154512719986),(560,121510733349021),(562,508960090381475872),(564,15436013680),(565,968376734893449369),(566,14832853192),(567,1035945575864393792),(568,648584323213746208),(569,544988886527975456),(570,120410952958111),(571,896279553872953431),(572,10201727009),(573,414381198463688735),(574,3800421135787424604191),(575,1053908840976597054),(576,4501537040868869390367),(578,981870487184056384),(579,15436013623),(580,12282282041),(581,53332220182560),(582,2454451369739769685316055043801120),(585,11053922031468704976763639736124109587891098009634),(586,1040455770481934478),(587,12349530278),(588,129208120270962),(589,15705358563),(590,15436898419),(591,15705333875),(592,128658297176175),(595,66528373153880),(596,14832836817),(597,14832697501),(598,1040449725315334286),(599,120410617757896),(604,102264782405665),(605,118209849516210),(607,127008761389254),(608,120410617741466),(614,995362044612632608),(615,1035946125621125294),(616,11053866274160525901752028621857046273754243792925),(617,891353402645471220991630442568),(618,10884029392041627942946),(620,10200817688),(622,8523229028602338467990),(623,8670956117324985655441),(624,1035947773545898086),(625,486447588594638895),(626,102266259202115),(628,130305953980587),(631,20273181399470013918718412642582978592),(632,129207314800791),(636,842268795547967543),(637,8523382168583801094294),(640,837753097937174585),(651,119687788712478638835613742),(652,8523224525002308313241),(654,2474746159650508610282520186388512),(655,64878568759355),(658,19940712121438404135620792215157440546),(661,100065222270992),(664,97863179329587),(665,517946946456313882),(666,963870386419859479),(668,941305654340223007),(669,524351),(670,549505682375163959),(671,124808731189362),(672,1040449725315407986),(673,134155586650226),(674,134154512908402),(675,124258908258418),(677,120960977428594),(679,1040455770481967273),(680,14430150809),(681,118211795632242),(682,16443154546),(683,134704402956403),(691,463919145969926223),(694,123314861355260900778098742),(695,124259244089458),(696,1053944577856069660),(698,302093943945625702691460816978),(699,64878568890427),(705,15167873138),(707,86871083188257),(709,842231958687113263),(712,15053097169580437749818),(713,69519949927283933579821103),(714,113257885909039),(716,15906595018),(719,56523554653559055129632800),(720,963872583094001753),(721,102815746965618),(725,120409074057373),(728,34760712756848120325087279),(730,129207784546474),(731,11677851755),(732,463919145969770518),(733,8523382166934332694682),(734,1751936541212622854),(735,1035945575932575886),(736,14315123789751604543522),(737,36876185511350615042121759),(738,1842008533760032774),(739,15089887040847405711394),(742,3318037),(743,14499591230488700059682),(744,14647165183078376472610),(745,54408192818277211983061025),(746,14499591248083033849922),(747,14610375311811408511034),(748,995413729243398294),(749,3186983),(750,3186987),(751,3186995),(752,986406526230118514),(753,129205234262191),(754,544971292731129894),(755,14315123807345938333762),(756,1012669107979486760398422941730),(757,981886983549706273),(758,3187015),(759,14942313105852063088706),(760,15052993570294320398402),(761,3252579),(762,549502383840280631),(763,12550643826),(764,6862891418540984459346),(765,64878770217019),(766,7933054828629254725777),(767,8671010163818981802098),(768,508960089509019662),(769,981849597671227439),(770,436897547668414481),(771,14362271859),(774,297137347494716231541116469282),(775,1058448728514674830),(776,396364600662482975),(777,4464621029226963206169),(778,56220658931238753836417056),(780,436896997308817433),(781,124259243876466),(782,720663362091008142),(783,8634112174265387573287),(784,1053945129088696474),(785,1058448728514576498),(787,1062978720179241074),(788,15704383567),(789,100616052662426),(794,117657408823312),(797,986406528176308338),(801,1058472919313989746),(803,842273747042017394),(805,117269494288334069109948482),(811,83567246057496),(812,1017933926738837618),(814,113256207884352),(815,69823546729544850863652978),(817,995414828620832910),(819,549504033308991535),(822,15436537976),(825,7600878292668978028559),(827,55011437963718945912832032),(828,1040449723704721522),(829,4169401059852140388369),(831,98967926169768),(832,126454307012641),(835,932343539492151411),(837,116562259992721),(846,7600842263874777890858),(847,70729023460508926341406892),(851,842274846687944858),(853,436899197540114461),(858,64878367170607),(862,7600567518458716618784),(864,1035923579995078718),(866,8523413693229088161951),(867,8523382166934332252302),(868,1058466322848104590),(870,639039),(871,71032288036674493754171456),(872,67078129041486),(874,8080646800015688802418),(875,1058472920589369458),(876,842269349196808334),(877,824246703410585742),(878,1058466323519627468),(879,833213763510747167),(885,126458199982199),(889,8523364149784896331926),(893,819738702582046743),(898,117660227149882),(902,7933018773990558343304),(906,65893172468450493094101079),(914,819722210109145150),(918,963801110274261023),(927,7986896960),(929,117661569572942),(933,963835195940069407),(935,15705161839),(937,1040451374784331899),(939,55011733134152019611222047),(941,213862125977699),(942,86866720743471),(943,1035945568885145632),(944,4353683833213707083801),(946,986406529451376754),(947,1017933926604423282),(950,963857189595275319),(952,128657491091546),(954,10604445729),(957,531487982445092919),(961,15704457327),(964,711635817441288251),(965,684613670256779321),(966,113254194339871),(968,545000432608141379),(969,842273746773524594),(970,945869733147590762),(972,62568368201089878556434491),(973,986375740105891990),(975,1058473471284658290),(978,101167351980146),(980,124259109585010),(982,1062978720179503218),(983,986407080079966322),(984,16376414322),(985,9664077871),(986,508960089509019718),(987,15436726383),(988,64684283573869000140742743),(989,119851264204831),(990,2454451369739474537410875690844177),(991,86867526049851),(992,972895730905194610),(993,119859250684011),(994,508963937866612783),(995,8375353294700285845542),(996,1058459725644046478),(997,15436464239),(998,126458199482487),(999,292764765259038737),(1000,1058459725644292241),(1001,118761685926041),(1002,35667370426252419142180911),(1003,15435948139),(1004,986403777719517217),(1005,126451421356128),(1006,126454038577241),(1007,55313890820063541456216090),(1008,10201464921),(1009,12617998487),(1010,118761685704818),(1011,837722313356206107),(1012,119311240405144),(1013,531487985331036222),(1014,120410080764018),(1015,6161744005855139651682),(1016,103366643654770),(1017,1103510009931546680),(1018,945869731537051763),(1019,8486011233446146875409),(1020,124259378307186),(1021,8043483039258395672608),(1022,436897547735531551),(1023,274852008419498889360626147350),(1024,1017932277471658098),(1025,680106769611423799),(1026,698125018559299658),(1027,4462672367718843864114434370953230),(1028,120960977182834),(1029,1058466873409683663),(1030,1035892789977997359),(1032,56826413369849600052486182),(1033,119859250684016),(1034,101167351930994),(1035,15436791927),(1036,124259512311922),(1037,8634058125027915120782),(1038,129207382008015),(1039,87421241901089),(1040,508963389318938691),(1041,7986503735),(1042,100612830650426),(1043,932333094467453073),(1044,128657491189856),(1045,549504030222041135),(1046,981870488190722141),(1047,12282405017),(1049,85769423659067),(1050,6936818032816577257612),(1051,66196436950026726450782222),(1052,100615985537169),(1053,4243142982560129671199),(1054,124259243843698),(1055,846779546565165170),(1056,842274297670320242),(1057,14362787959),(1058,15436529783),(1060,36574175502955779451183151),(1061,2398355985748178763801),(1063,10604380193),(1064,102266258858047),(1065,13825605713),(1066,7449731136),(1067,100066161795102),(1068,508960090112655377),(1069,52780920610863),(1070,968374535870169230),(1071,391858252256043039),(1072,113260167282721),(1073,544997684231585830),(1074,4464643552723061112888),(1075,544997684231733304),(1077,292766964349403167),(1078,66498631664601462463430801),(1079,968361891486441614),(1080,124256962101362),(1081,932341340871843994),(1082,87421577068602),(1083,292766965087731744),(1084,436899746758787103),(1085,963872585039945786),(1086,102266795671609),(1088,33853022344527157685223464),(1089,1040449725382910154),(1090,4538444013425616412704),(1091,542264285204920222572702072854),(1092,134152768118898),(1093,571996609764109536384212213782),(1094,14161477815),(1095,120410684514446),(1096,8634058125027579388063),(1097,113261912449102),(1098,986407080079573106),(1100,1040455771153162409),(1101,1040432131183337622),(1103,117659958714422),(1105,12214599737),(1106,14362271840),(1107,117660227395642),(1108,117658348347422),(1109,83571004612695),(1110,113260301770782),(1111,13825335360),(1112,103366643802285),(1113,833201668412932127),(1114,87971601793177),(1115,102815075917977),(1116,4464643520833666670617),(1117,34156212980569307139530766),(1118,360331405596942367),(1120,986391133402873998),(1121,396364601467789343),(1123,8670811988390866919538),(1124,1819521877275213875),(1125,941311152100073542),(1126,1062978718233223343),(1127,680108422301745210),(1128,932341340804694166),(1130,12214788160),(1131,12214788192),(1132,1058466321506164850),(1133,1058472918307479666),(1134,896269657999597593),(1135,1058472920119394418),(1136,968388282987126926),(1137,4501523518525920698394),(1138,128657491705979),(1139,10201276503),(1140,128653464559646),(1141,124806247628911),(1142,126458199466099),(1143,120410617389210),(1144,8486340029205837258813),(1145,114905475383328),(1146,113257147269167),(1147,8671005645374336917646),(1148,292764765326147615),(1149,15436013683),(1151,35665710034614559717924886),(1152,36574175471427284665638967),(1153,927841588997636143),(1154,4058499894839288782862),(1155,391843957598208031),(1156,15704383591),(1157,113257684557902),(1158,8486340030308973068315),(1159,842260002139545633),(1160,1099007517198532722),(1161,102816686727321),(1162,15704899695),(1163,102262836715616),(1164,129206173802669),(1165,124259512279154),(1166,544999332425170969),(1167,837756400364838942),(1168,788217906391285776),(1169,124807254859944),(1170,968361341596418201),(1171,12214788211),(1172,4353683833214512390166),(1173,15705260155),(1174,7895751452434283102240),(1177,113812742193233),(1178,102816753819802),(1179,33249407921889691792883726),(1180,120410080534685),(1182,544999333096251417),(1183,1044962122311000233),(1184,837755300651688018),(1185,118761685508210),(1186,4464548965035184226333),(1187,986403779665871002),(1188,83567246254135),(1189,571992983282041853086264336499),(1190,1053944579064004651),(1191,7516659767),(1192,12215115830),(1193,1058473471284396146),(1194,846779546565034098),(1195,508966138500882511),(1196,6715006701082532904991),(1197,118210050654367),(1199,837756402579406875),(1200,927828388952268815),(1201,85769423691809),(1202,1035946125889749142),(1203,409872651033993247),(1204,292766415130451997),(1205,1049400842967154736),(1206,1058448728581857422),(1207,851216066922414111),(1208,128657491189824),(1209,463918595744325646),(1210,819742001720664094),(1212,1058470172078719165),(1214,71032730740470035249758256),(1216,120410617757855),(1217,120410953302203),(1219,1053962723153674399),(1220,4353683833214512390169),(1221,4353868498943659786262),(1222,549502383840485438),(1223,120960977617083),(1224,70730683825120790760251596),(1225,112434565867713786131447860),(1226,1058470170803519662),(1228,96218677321870),(1229,1040449725315604594),(1230,990912329042026610),(1231,4058499894839557218318),(1232,460561452939969891843472580658),(1233,11031603344631304355874),(1234,986391134678106271),(1235,12214730809),(1236,87421577265242),(1237,1058466323049865370),(1239,95667175825457),(1240,128656685785135),(1242,10201014327),(1243,8670987648019868377263),(1244,972895730905194646),(1245,837769594504372278),(1246,981847948068053054),(1247,6973414248747798872089),(1248,1040449725315760270),(1249,1035930176661700664),(1252,118211594494102),(1253,4243016880121228550169),(1254,1053960524197716082),(1255,8560329705972183711912),(1256,129207784399021),(1257,128655343706179),(1259,120410617782426),(1261,544997684567400496),(1262,129208119681138),(1263,510086307918688286936800813088),(1264,126456253759655),(1265,1035928531555958934),(1266,120407261962393),(1267,1035928531287408799),(1268,8043618150546623955006),(1269,8375664083211111284851),(1270,1040432130981847154),(1271,124257364795506),(1273,292764215570325529),(1274,549499633517707319),(1275,981849597671227454),(1276,129207314784410),(1277,100616455315570),(1278,292766414593589277),(1279,553978492321464352),(1280,1058466322915647686),(1281,4538335941879778246681),(1282,1053962171786944566),(1283,968389930844643440),(1284,5608355198841587105848),(1285,120409074098346),(1286,517974436394754110),(1288,517962341498273814),(1289,544998784213147710),(1291,986391685037965471),(1292,10469965857),(1293,299615645720186729164557377568),(1294,102816283877533),(1295,481939042305957930),(1296,79170743304224),(1297,981851246267523162),(1298,927841585306673206),(1299,4353868498392762802201),(1300,1040449725517127830),(1301,8043618185731868467257),(1302,549504031027224607),(1303,4464643547774251966489),(1304,4501442453732627988506),(1306,129207784661197),(1307,129207784562893),(1308,127008023109721),(1309,277330306866150144393750085666),(1310,788217356233130129),(1311,932332544308986001),(1312,4021854109070092787757),(1313,102265051283517),(1314,7969961801733878521992),(1316,986375740105891982),(1317,129207784300717),(1318,71031291772808704465240096),(1319,534855082600846817327569305679),(1321,87421577461793),(1322,127008090284233),(1323,837732760126152755),(1324,292764215100571665),(1325,113261912383542),(1326,1058448729051619482),(1327,123616834470152191827386402),(1328,824246703410593945),(1329,12550774954),(1330,101167352135839),(1331,968370137823649937),(1332,544997684231815238),(1335,62266542407908912563437600),(1336,4464643547774251884569),(1337,87421510402081),(1338,1035941172181123134),(1339,4464621029225822289967),(1340,14362542169),(1341,8634062633025789968498),(1342,100616455323807),(1343,7600409874877156548640),(1344,977334451627892765),(1345,927843783725760544),(1346,436899197137412125),(1347,6715164345214251679806),(1348,1226679837741495613525919272475096149085470754),(1349,14564376781),(1350,4169450602749730758703),(1352,119303521927200),(1353,4353827965996922167366),(1354,1053937978504560702),(1355,508942495779119121),(1356,113812809629815),(1357,4243215057748501389391),(1358,4464621029226963197977),(1359,289712427268365160154757873716),(1360,113257751445536),(1361,7600878256385832640544),(1362,995357646566055968),(1363,6715299425711926149152),(1365,272376128488520100196657659935),(1366,126456320352314),(1367,127008761258150),(1368,7933054830278254051511),(1369,752164363649351735),(1370,9664659489),(1371,936862535235526815),(1373,120407194804366),(1375,981886983012835361),(1376,544983389170819097),(1377,4464503914743111925791),(1378,1053962171786838080),(1380,14564303000),(1381,297137346941367964621597106216),(1382,2271889873847502041422045460684834),(1383,119859250683968),(1384,1035914782559707169),(1385,6752256010987332444249),(1386,102265050841121),(1388,4243161000257375363101),(1389,15705358447),(1390,481935193277063238),(1391,4464404833902378016800),(1392,1035947773546389627),(1393,120960976576587),(1394,8043483031010917482528),(1395,819740898450939932),(1396,10470228001),(1397,927837188938186814),(1398,553978492052963360),(1400,8375371313497579864114),(1401,118761684885575),(1402,118761685827735),(1405,824258249557745814),(1407,6420115491735554424864),(1408,436896997979717657),(1409,128655075237994),(1410,8080642292014457733263),(1411,100065759207481),(1412,806210858115325990),(1413,118207567044679),(1414,120960977658043),(1415,119303521828896),(1416,100615985537177),(1417,6715159828968562409504),(1419,304568917292938240479640084502),(1420,64987511112390551941013536),(1421,4464643538427195088921),(1422,14765744330),(1423,120960977617053),(1424,128655343607866),(1425,102816619479190),(1426,117269494144196338226946082),(1427,55314923963835207737901088),(1428,4464404830053214715921),(1431,549504033309417534),(1432,932332544577454225),(1437,12215058489),(1438,981868288160776281),(1440,7932928700348474990728),(1441,1062970472500002995),(1443,127008023109787),(1445,1058448728716075162),(1448,6604483882421463040082),(1449,508960090113040416),(1451,102816485294234),(1453,819754099772031030),(1454,436884901942657053),(1455,127008761372879),(1457,120409073991837),(1458,6862481561285260869664),(1460,128655075172406),(1462,1058449279075868826),(1464,1035927981598785678),(1466,14429921343),(1467,680106771759169623),(1468,990895282853224588),(1470,1058470170803527855),(1471,1040428282691272873),(1472,579412157937680039042118705178),(1475,517963990832963606),(1476,1040432681274695830),(1477,100615985512590),(1480,1053944579802652841),(1481,6161743979463571816470),(1482,1044962121573064870),(1483,55011954472535414842589214),(1484,98967590600768),(1486,1040450275608436886),(1487,516143),(1488,102815008759950),(1489,436899746691678225),(1490,67078129041455),(1491,127558851551271),(1492,118208238706845),(1494,515045623493308057539496787994),(1495,117657945636953),(1496,684608722521686048),(1497,1040455773099507878),(1499,927843786075037774),(1500,436899197539835933),(1504,101716571013289),(1505,127008760971335),(1506,544988887064903712),(1507,65289410557456870878118033),(1508,963836847220981792),(1509,67078129066031),(1510,4353895519991332724758),(1513,15638143161),(1514,7600878300365559554063),(1515,1035894992423862319),(1516,69521130654046725679284274),(1517,71032915316044996990574763),(1518,15436046432),(1519,4501415429385480650778),(1520,6309281904905026920462),(1521,508942495779250208),(1522,436899747497443360),(1524,126457663119438),(1525,7449870383),(1526,136129065463174158265326177157794008154129),(1529,8707921672960638042284),(1530,45943645766381285163786272),(1532,100616052662429),(1534,5571448188348534546502),(1536,1062978719843836079),(1538,3793251339715486237786613404139551),(1539,927828391099752463),(1540,4464621029224748613657),(1542,927828392173494287),(1544,7932924208287813410846),(1545,684613670324084800),(1547,120410080764061),(1548,644071377401937999),(1550,102816686727334),(1553,103366643867802),(1554,927820694585802784),(1555,8523364137141049614495),(1557,4464580493531110973495),(1558,102816485359770),(1561,37178269378793632556113945),(1562,8486430115490425069607),(1563,549472143847800858),(1564,128658296397871),(1565,8523382168583667310797),(1566,927827290380279867),(1567,481918149437243418),(1568,35667112144807742734065689),(1569,927828391167139870),(1570,96768767647783),(1571,128655343706227),(1574,517946396499173398),(1575,294663884419202946561789394975),(1578,4058549434985549742094),(1579,98967590600800),(1581,1035927977906790439),(1582,67078129041470),(1584,391843957598109727),(1585,292766964819157017),(1586,299617156619161784526542594073),(1587,1062978719374221482),(1588,70730203781850436070662176),(1589,3800470679781707800623),(1591,1040432681274695833),(1592,355810761995763743),(1593,15436537968),(1594,4501275802401721540637),(1595,119859250684000),(1597,963853889651212320),(1598,69822218100018308717183008),(1600,4464621008333423632416),(1602,100615985537057),(1603,1040432130981806131),(1604,562080092648846046909522927698),(1606,2373324208112046637570627813646370),(1607,126456051982423),(1608,1058442131310518414),(1609,15435948096),(1611,127008761110703),(1612,1035941171509780551),(1613,127005942538415),(1614,113259361976353),(1615,95667712679960),(1616,824254950418817166),(1617,119859250684024),(1618,4243161012903638130719),(1620,55011733111627424404602905),(1628,837722862441324602),(1629,13825335343),(1631,8670956116771672571968),(1632,53332488618016),(1633,1035923579995078703),(1634,981870488190181403),(1635,549504033107664927),(1636,711652308370792478),(1637,123314123386407213708361757),(1638,127005942538409),(1640,4538191809097369034784),(1641,436884901741330463),(1643,8043618185727237677083),(1644,66498483964537087903039633),(1645,128653464518689),(1646,8117382631936224346265),(1648,69519949783159397037760543),(1650,120410617757875),(1651,12550856861),(1652,436899196936232992),(1653,67078129041467),(1654,70126220681052069856403487),(1655,128653061865505),(1656,544971292731113504),(1657,128657491189872),(1658,107295856132375647535620130),(1659,990890335050899596),(1660,927841584031473721),(1664,292766964349526048),(1665,114905475416096),(1666,819738700904136727),(1667,53332488683552),(1669,113811198836895),(1670,1040451924875927702),(1671,4169401060405050613791),(1672,102262836715584),(1674,711654510548230177),(1675,126456051982451),(1679,833201668345823249),(1680,1053955574985613390),(1681,36574359938868021761269782),(1682,119858982215770),(1683,128655343706232),(1684,1053944577990287390),(1685,128657491189880),(1686,1053944579600900150),(1687,1053944574902657067),(1688,7600896314764337471503),(1690,981886983952359454),(1691,102266796171322),(1692,119861129699418),(1693,61579160985625),(1694,83570400698401),(1695,516151),(1699,981886983549706264),(1700,7986872375),(1701,12214788208),(1703,981886985562972214),(1704,896264160105914399),(1705,98967590600816),(1707,932332544376094865),(1708,927825092632322126),(1709,128656685785152),(1710,4169459605551006162992),(1711,837753100084912186),(1713,1035894442332856384),(1714,7895710920037636505625),(1715,10604478497),(1716,117658214129692),(1717,14362271856),(1718,702645112270495777),(1721,8670987648569691291822),(1722,128655343706224),(1723,6715326464353798389810),(1724,119857371365409),(1725,1053968769125146726),(1727,126456320417850),(1731,299617459219596615550576746528),(1732,7986897008),(1734,126451824091248),(1735,1040450275608486038),(1736,981897980947685454),(1737,968390482211307670),(1738,7895891072270209777696),(1739,549505682375368766),(1742,963853890657984601),(1743,126458199466096),(1745,549504031027347503),(1746,120408805474463),(1747,15436013632),(1748,837748703783444496),(1750,837753101829955608),(1753,981886983012835344),(1756,102815075917981),(1757,126456051982448),(1758,4464630033127280664598),(1759,549504033309188158),(1760,126457662529632),(1761,968376736504078399),(1763,15435948128),(1767,102262836715632),(1768,14362214489),(1769,102262836756595),(1773,128655343706208),(1774,981897974974726225),(1776,282282671080404632232341659679),(1777,118210050850999),(1779,15436021871),(1780,549504033107746863),(1783,120411020517559),(1791,549504033309073455),(1792,1035946124346056878),(1793,1058466323519627465),(1794,102816619372607),(1795,119311038160928),(1796,102815008759953),(1797,15436537920),(1798,116010759012502),(1799,4243043903368260198426),(1808,1040455772025577647),(1810,1294399),(1813,113261912113209),(1815,86869606842478),(1817,121502545149984),(1818,2454463750046856939858572935102496),(1819,8117288054694580789388),(1820,508960090381090833),(1822,851247953900666912),(1823,549504033309384766),(1824,549504032906395695),(1828,123314123386405015691821122),(1830,481935193277063182),(1831,8633580662093150281742),(1832,981886980864598043),(1833,1053968764830138430),(1835,833266547921461360),(1838,549502383840256055),(1839,544988887400505376),(1840,4353823459647710224415),(1842,304567404733485990960005644319),(1843,4464621025927757422624),(1844,4169459615996366561327),(1847,8596727727235715833911)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568065 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cf417582e514d1 0x5844b58952901f 0x13d4408873d0a12 0x1cf40f881970c4e) (w 0x1b2c39d880f0e72 0x29c32948118556 0xbdc10380bd0492 0x152420389110a86)) (q (w 0x46424c857d0b02 0x254c16784c90676 0x20440e881610c86 0x1cf40f8850905aa) (w 0x203c39c849904d6 0xb7439d86cb0e82 0x9ac39e81f105aa 0x9ac17186cb0e82))) (q (q (w 0x7c416a85a70e82 0x1b2c2c5873d0e32 0x199c36540a789f2 0x29e05388230e7a) (w 0x74617382e50f69 0x1cd216ec7b50e6d 0x203217bc509003a 0xb5417b802d0932)) (q (w 0x1cec380873d0d96 0x1dec053882309ca 0x29e05387011046 0xb941f7840d0e6d) (w 0xb56399856b05d2 0x35ca053c0a70e82 0x12640c842f78932 0x12bc70186d489cb)))) (q (q (q (w 0x1e5227cc3c1069a 0xb94410458b80e6 0x199e39c873d05d6 0xb7617382e505b9) (w 0xcc440e46d58e7a 0x1b54398834d119a 0xa340098701034a 0x57a198c0a70b12)) (q (w 0x69410c89d10a9e 0xb416a42198932 0x1c042c787410e6a 0xb5605384990432) (w 0xcc416a839913a5 0x1b446f42d58cce 0x1cd2198c8d100de 0x153e4d5806d0f32))) (q (q (w 0x151a3a5c3c50e95 0xcc4349874b0a9e 0x29c24c89dd05aa 0x1cec33385070e62) (w 0x31743bd873d0a06 0x1db2198cd3f05aa 0x141c39880db168e 0x86429b82071696)) (q (w 0x1cec17482eb0cce 0x34fc16a8c5d0a06 0x29c19887010e7a 0xb5624c802c814f) (w 0xfba053c823014d 0x172198c2e905ca 0x1cdc05386e703a2 0x29c19786e687df))))) (q (q (q (q (w 0x153e24c891a865f 0x1b9c19785030e76 0x38fc39c432f814e 0x74439881a7065e) (w 0x1b9c1f78701058e 0x1d020e8c737014e 0x1ccc39e81d10aba 0x4a454887e483a3)) (q (w 0x26ac22880dd0d26 0x29c37387191016 0x1cc40e883c10e6e 0x1b5439889cd0daa) (w 0x74605386e703a2 0x1b9a197c55d0f21 0xfbe36a80a700ba 0x1ccc3a0832f0e6d))) (q (q (w 0x1c040e887ba865f 0x266c4f1474b87de 0x1a4c05180470442 0x1cc405386e70e96) (w 0x201442e474b865e 0x29c37382e905ce 0x1cd41f787010b1e 0x1efc3a5832f03a2)) (q (w 0xfbc38081d10e6a 0x1d020e8c73d05ba 0xcbe62e82dd8ab2 0x1b2c1f7c5090e79) (w 0xdcc0d386d08e97 0x1db620687408da3 0x1c042078e050ca5 0x2a4c05386e7058e)))) (q (q (q (w 0x1b343808dc30e66 0xba417282c70b66 0xcc2329c0a70dce 0x1cf2198c1d10ac6) (w 0xbac29b477b8f6a 0xcc23ccc1d105d2 0x1dec39843318eda 0x1b9c17382e5034e)) (q (w 0xb743cc42e5814e 0x74439b820705ca 0x30b415f815e85cb 0x4c38080df142e) (w 0x61419781d10b12 0x28c172825904be 0x74432983310e66 0xb9639b80a70dce))) (q (q (w 0x1b9c3a5809d1135 0x1cf2197c2e5014e 0x1ce2198c2e50a0a 0x1d02197c331065e) (w 0xcc62d787330f22 0x16a42d78b51065d 0x74417482eb05ca 0xcbe1588c7485cb)) (q (w 0x1e22329c2e51c5d 0x3434399473985ca 0x199c0e886530ac6 0x1cca329c7390e6a) (w 0x21e42b1838f1106 0x1bc405845118ba 0x4a471281d10ca6 0x1cdc38c82e50d26)))))) (q (q (q (q (q (w 0x1ce439a834d0cce 0x1a4c3c6870107de 0xb943ae43ef85ca 0xc1c25488828ca7) (w 0x223448c86a68953 0x1b9c4d58c231646 0x1cc4070834d014e 0x57a353c3ef0ca6)) (q (w 0x5b449a8675058a 0x12ec5a384571846 0x101c6838b23043a 0xb943498129060e) (w 0x1b9c33387370e32 0x308a162c735014e 0x19d45ef82c10182 0xba41738741128a))) (q (q (w 0x1c6417286930252 0x29c37387350e6e 0x194c39882c50e66 0x1b9a162c3ef0d4e) (w 0x20aa173c0a70142 0x74417387330ac6 0xb14173c2e51c4a 0xfbe4c681d0858b)) (q (w 0x1a4c09481f105b1 0x1cf439b871905ca 0x199c39d84ad005e 0xb641f7873285b3) (w 0x16dc1728e2505ce 0x1e340e482c50e76 0x742162c2e50d26 0xb947128c5d05ba)))) (q (q (q (w 0xba41758b5085b3 0xcc20e8c5af03a2 0x1cdc0e8889b0142 0xb1436580a70dce) (w 0x1cc20e8c2d90cce 0x1b9c0e881a70daa 0x21464340a7814e 0xb160708a5c83a3)) (q (w 0xe6a16cc2210f51 0x140c66342dd8b8a 0xb9e0f9871285cb 0x79c17182611839) (w 0x72409881a503be 0xb1414642e982de 0x2c448b42eb8026 0x1682175c2eb0663))) (q (q (w 0x245c5a984071bde 0xbac1748bb705ce 0x69c2c4828d0026 0x7c422c84d085d3) (w 0x373c3388d0f072a 0x16142d48019122e 0x2edc05385891ba6 0xba400681a71a22)) (q (w 0x15fc2a68a3a85d3 0x2c5c2be42eb8b02 0x13ea1cdc5a70b5a 0x133c1f7c3c30142) (w 0x133e0918d068977 0x13461e1823f12c9 0xa0600980dd0501 0x2c7423183c30bb1))))) (q (q (q (q (w 0x10fc2ec44638026 0x153612d8b52887f 0x373c6e98bb70786 0xa0400c8d67122e) (w 0x4c231834d0026 0x10fc5864281851a 0xa0414680130696 0xa0600982811306)) (q (w 0x4c586859d0fc5 0x107426744638502 0x1a3c6d68451122e 0x1ac04f80950896) (w 0x16240098dd30786 0x319a140c28108c6 0x118e146801309fa 0x167c14085a917c1))) (q (q (w 0x57a267c71b03e2 0x6940f086d916ae 0x133e26787508b0b 0x16a41ca83c3106d) (w 0x133e26780130502 0x9842678de3134d 0x4c36485ad001a 0x4c070828d0b0a)) (q (w 0x2abc05883de899f 0x16a40f881d702c2 0xbc44fc82fb09d6 0x3414081970026) (w 0x75e2d6828d034a 0xbc619f86c90305 0x4c17881d715d9 0x260c1468281099e)))) (q (q (q (w 0xf1420041d78026 0x101418581c285e3 0xd343b244cf878a 0x1f61dc807c8b3f) (w 0x14143a38a290ef9 0x1c92329c7810a0e 0x54c0d046678026 0x1e9c59787aa8343)) (q (w 0x1a4e09d8e388ceb 0x29c22a8453153d 0x1b2e0508d0c8d4f 0x27406788390165) (w 0x10d62d384348167 0x150a095c12b0659 0x126436ac9530fe6 0x92c10381610366))) (q (q (w 0x178236cc55f0492 0x1b9e49581b300e2 0x126444a8a350dad 0xbec36b8b9c8e03) (w 0x6545e980b48e33 0x2fcc0af8119127e 0x19c4098bdb16a6 0x151c63b8d910436)) (q (w 0xbbc1e2861b107a 0x16d41788ac9080e 0x1c0427e87ad0692 0x1b9c24c856f0e32) (w 0x2fcc0b5815e8dcf 0x194c675470197b6 0x3772329c8d70e12 0x1c96683848b08ae))))))) (q (q (q (q (q (q (w 0x2a82398c2ef17b5 0x2d4c449457b8af6 0x194c2bd8d4b0e67 0x6540c980b50232) (w 0x254c264873102be 0x86c03385490e02 0x186c41e85471222 0xbc45648407078a)) (q (w 0x16d427e87ad0692 0x12642b7871905de 0x72466141938dce 0x1e021a4c845032b) (w 0x101c22081ad11e6 0x19940058d8f0622 0x1be40428087011e 0x15ec0e788f88af7))) (q (q (w 0x1be40e48de9122a 0x18720e7cbd7134e 0xb1c412457b827e 0x2c43d85b88b6b) (w 0x187604e81148b73 0xa0a329c0b10e11 0x2192380c0ad0466 0x16cc16387170a02)) (q (w 0x194c37145018a76 0x226a329cd3f058e 0x389404e84970e02 0xb1c371865302de) (w 0x1c0629d88511a7e 0x131417e898b0e11 0x63c042800b10f6 0x1a7c5c48519184e)))) (q (q (q (w 0x54c0aa85b31722 0x389469f86e302d2 0xb1c380853b10a2 0x226c672870682a7) (w 0x27400584eb0762 0x22645ba8bc10932 0x5a47128153092e 0x1b8c29d88510e02)) (q (w 0x16e20a9cd3f058e 0x97404280970146 0x1b8c38081691c4a 0xb1c29d88511a7e) (w 0x1316163825d8e1e 0x2dd443d85010b69 0x54c38784c504f6 0x34fc16386e30e02))) (q (q (w 0x1c040b489fa82a7 0x389469f82c70dc6 0x1b12262c53b10a2 0x274280870f1912) (w 0x9ec5ba887b098a 0x5a471285b30b5a 0x16d429d88510e02 0x5a669f82c70dc6)) (q (w 0xb1c3718ccd0e01 0xb1c0b4825d1a7e 0x3334329415382a6 0x1c040a983ad02d2) (w 0x54e69f82c70dc6 0x5a67128a65043a 0x97671280db02a5 0x38940b480510015))))) (q (q (q (q (w 0x389404e8b2280a3 0x2d4c369427b82a6 0x16d408c8b9f0d9a 0xb1e12e8e250222) (w 0x14416384130dc1 0x2740b480ad193e 0x3892028cb9f1c4a 0x9ec129824f02ee)) (q (w 0x14412e815302d2 0x1467128d3f12a2 0x3172056c5551221 0x1444fa415380a2) (w 0x5de20687fc82d3 0x1992127cbc50d51 0x14412442539406 0x114472f87808493))) (q (q (w 0x9ee13b87aa84bb 0xa340d9821f1ae9 0x87c0f989e2858f 0x104e16380a10326) (w 0x199427389bf0b49 0xbec22087f907c2 0x11b425787810696 0x281c3d588951392)) (q (w 0x28439584131026 0x12ea1f0c051058e 0x4c6e781f301c2 0xa9a1f0c1a707c2) (w 0x60c63182ab03ae 0x1a946b3804f0cca 0x10fc3c0809f012a 0x2d2c47787f5067e)))) (q (q (q (w 0x3844c18b0d13f2 0xa0400983e10df2 0x1e52027c0130786 0x13c1e2818389b6) (w 0x30341b382a883af 0x1a945a5800d07be 0x75c0e1809f00d6 0x13c1e285470932)) (q (w 0x88c02883e10b52 0x1caa027ccf30026 0x27020ebc2ab18c6 0x20b468342a79036) (w 0x104e44d800c86cf 0x1a943958a4318c5 0x12ee197872a887f 0x35c34280dd0d4a))) (q (q (w 0x384389820b1b9e 0x6cc5c044c58df2 0x1c4060853313ba 0x35c0708a430e26) (w 0x1e8c6978c3e89cf 0x290c38980c113ba 0x14400680d701c2 0x36240e581528a03)) (q (w 0x1c4c35280c105d2 0x1cac68a80e11486 0x139c37c80d701ba 0x144006850100a2) (w 0x96413089688397 0x1a94038806b0e56 0x37434280e10e26 0x373c62e44e781ae)))))) (q (q (q (q (q (w 0x39c3c0450180a2 0xd341bf84f28a33 0x373c0608adb0f6e 0x1be407087130416) (w 0x373c62e849d09ce 0x1442738dbb01c2 0x202c1b4834e86ff 0x22540e1849b0dba)) (q (w 0x1cc038806b0cb2 0xe401e82dc8a77 0x97440587511932 0x23c62e81b30f56) (w 0x1afc017853b0ec6 0x1a9403980710856 0x139c6dd86f901ba 0xe602880a706fe))) (q (q (w 0x97440588070ea1 0x133c1a684ae85bb 0x1eac16e87630386 0x1ac01c8c5d0366) (w 0x374352807300e2 0x139c6dd86f90f3a 0x1caa01cc05106fe 0x1e043c786bf01ce)) (q (w 0x1edc4058451014e 0x3046b3803915b6 0x38438980dd00e6 0x2b7a01cc0d70d0a) (w 0x3843d5872b1486 0xe444d86f901ae 0x2454028807100d6 0x131216ec03913ba)))) (q (q (q (w 0xe4038806b1136 0xb7616e80390396 0x54a1bfcd150e55 0x27740d984cf9a96) (w 0x1ac0e5889b098a 0xdfc16e803900e2 0x35aa01cc0dd01ae 0x1d8a0e5c0390c76)) (q (w 0x1be40e5856307de 0x18ea0e5cd490072 0xe46cf8dbb1b1a 0x7cc31041cb8396) (w 0x9bc50487aa85bb 0x15142a486650f56 0x72c2f0809500da 0x290a1f7c3c70072))) (q (q (w 0x397c3d544c591de 0xe4266844a89cf 0x1e043d58763078e 0x23bc4b186f907de) (w 0xfbe39583c70072 0x1e04266cdd11a0d 0x18ec225853b88a2 0x15561e383ef0072)) (q (w 0x1a942d6c1290f01 0x1cac2aa81191b4a 0x1444c643ef87de 0x19940448c5c8aab) (w 0x22602887810ec6 0x16ce3898a431341 0x16ca2dac05114e9 0x1d4103803911de))))) (q (q (q (q (w 0x77a2d9c3ef1b9e 0x5bc5d981e709d6 0xd4441b87b716ba 0x1e04429804d089e) (w 0x45c0a08685005e 0x1cac2d98da501da 0x1c4c03a806d0072 0x114427345b38ea2)) (q (w 0x4643c0844b09cf 0x1e0219cc0390672 0x23bc225837f09ce 0x19c01c8339147a) (w 0x8cc0aa807500da 0x16cc57583ef044a 0x1d8c1f78dcf0396 0x23fc395415580a2))) (q (q (w 0x81c0e586f90df6 0x1440aa86650ec6 0x13ac5e08282844b 0x2e240b7844f1766) (w 0x31743a886290f6e 0x1d403681cb0072 0x84c0aa83ef1b9e 0x72c5758051044a)) (q (w 0x55602883ef1b9e 0x1d403684fb0f6d 0x72c01c815518ba 0x55602883ef1b9e) (w 0x1b44eb85d90895 0x394a109c0750072 0x72c02889ab1b9e 0xe403a83ef044b)))) (q (q (q (w 0x1640ed8b888467 0x1444d587a30e26 0x1e8c35a871280b3 0x1cac4d382de83b7) (w 0x3446884c50fb2 0x72c119805903b6 0x5544d5849f00da 0x1441f780750072)) (q (w 0x1f644e4853a80b3 0xc2c1ff41558982 0x23440aa898e83b7 0x1d402c806d0072) (w 0x72c4d58687152a 0x14401c807507de 0x1440e58aea8467 0xa0c2ce8b6c8507))) (q (q (w 0x1d41198351131e 0x94a141c0590072 0x11440aa81110282 0x1a1439587810266) (w 0x4cc5d1864111de 0x23bc34287810e56 0x1d4410987630506 0x1644c784510466)) (q (w 0x55601c806d00ea 0x84e0aa8039128d 0x1be4058816d04bd 0x1bc0aa87ab15be) (w 0x354c3c080510556 0xaa41518c2d0346 0xe4109872b02aa 0x258c39542138732)))))))) (q (q (q (q (q (q (q (w 0x84e0aa82130b56 0x14431485150791 0xeb46e888c284a7 0x2bc46b942838ec6) (w 0xeb41f78dcf0396 0xd4610e82dc8673 0x8961f780390449 0x38840b783850849)) (q (w 0x72c1a88225152a 0x26ac24f844f0fea 0x89602883ef0072 0x72c1c2c6b50f45) (w 0xf26028800d0e26 0xe41e483391355 0xce61f787130416 0x12cc0b084c30f39))) (q (q (w 0x14dc126801b091e 0xfc417e84070176 0x72c028808f10be 0x1d8c03483ad07de) (w 0xe446886a50786 0x2b043d5401b80de 0x6a05dc7630cca 0x1a941d680bb0dbe)) (q (w 0x1d8c037803911a2 0x1b1c56d401b8786 0x6a05dc0450d92 0xe41de80bb0b52) (w 0x2ee5c984248037 0xa0a00dc01b18b9 0x1bc46886a50786 0x226c72942838072)))) (q (q (q (w 0x1b240d982830df2 0x1bc01c80750396 0x1f5c62e428380a2 0x257c28c43c980a2) (w 0x207422884670d0a 0x1cac2c383c90f46 0x69c44d81f305ce 0x1d40e5878f0d7e)) (q (w 0x114037803911a2 0x394a173c0a70506 0x72c01c8b4b0732 0x82c00d43c980a2) (w 0xfbc0e587131b9e 0x6e02882e70df2 0x127c0ee8bc310bd 0x6c5a583c90552))) (q (q (w 0x1a9414182e70df2 0xeb41f7803911a2 0xf0c3b1807500de 0x7760d98a948037) (w 0x72c01c80490d92 0xa0e028801b00ea 0x285c155801b0215 0x1cac02880750506)) (q (w 0xf266a88a0085cf 0x14403a83ad03ba 0xffe02188c083bb 0x6f46a989eb12f1) (w 0x8d41a68a0b103a 0xfbc01c82dd1846 0x1a920dec07500de 0x72c34583ff03ba))))) (q (q (q (q (w 0xf0c3b183bd00de 0x6f60de86f90036 0x6f41418a7305cd 0x29ca0dec06f0072) (w 0x6c19c41dd8072 0x223c0184235837a 0x14400d800d005e 0x144727800c8063)) (q (w 0x77468f82588507 0x1b2411a80490df2 0xe439587b30506 0x6c006807500de) (w 0xc432081bd0e26 0x72c54a403180a2 0xfbc0de8dcf0036 0x16ec24e41dd80a2))) (q (q (w 0x1a2c0ee8d731402 0xef400d81bd0062 0xe1200dc3ef0072 0x72c01c801b1356) (w 0xc60288713001a 0x234402380850175 0xe400d89ab0396 0xfbc389820b0062)) (q (w 0x253c626403180a2 0x2ee1f780850e26 0x1ec33282691395 0xfbc39580bb00ee) (w 0x16401886a50e26 0x54a03bc0390036 0x12ec34240bb95b6 0x82c01886a500ee)))) (q (q (q (w 0xfbc01c801b0fea 0x6c11240318e26 0xdfa018c0310df2 0xe408c8d0b11de) (w 0x14439582df0036 0x6f604a85d880ef 0xa8c15589a700ed 0xe400d89ab06a2)) (q (w 0x26ac54a82330062 0xfbc01c801b0fea 0x317200dc0510396 0x72c01c82530426) (w 0x554028801b0ea2 0xc40e585008063 0x32ec209407787de 0x22439541dd8f6e))) (q (q (w 0x1ffa044c6a50ea2 0x1d446e8872b011e 0x1dc3c087630d4a 0x1440ee42138036) (w 0x89644d80b083bb 0x1be404981dd18b9 0x6c0e580890426 0x5541f780311b9e)) (q (w 0x23bc21f415580a2 0x6f405086650df2 0x1edc22589d709f6 0xe40aa83c300ee) (w 0x2c0201cc0310036 0x27d43b1415590a6 0x1bec11f8762837b 0x1dc3db8039010a)))))) (q (q (q (q (q (w 0x2941348c4d0036 0x1be4018871307de 0x1a144d3832c8397 0x2444f2879b0232) (w 0xc438981cb0cca 0x7720e5c72b0072 0x1dc018809d00b2 0x72c018c0390036)) (q (w 0x504021810e80b3 0x98c15a8bec80ef 0x42c52c8d071982 0x343c786bf0f9e) (w 0x20b402880a70c82 0x46409e86850f02 0x1cac02c8077116a 0x72e3b186f90122))) (q (q (w 0x42c0268ba11485 0x1cac08c8141027a 0x204c62e410b80a2 0x32ec085c10b116e) (w 0x15ac02c800d0396 0x72e02886f90ec6 0x84e3c088530ff5 0x28f40888119027a)) (q (w 0x24402c81cb11a2 0x249408c82128397 0x1644688a3d0222 0x42a0e5c1cb0122) (w 0x72c0068cbb00b2 0x4ec3e7410b80a2 0x1dc3208781134e 0x72c00682030216)))) (q (q (q (w 0x144048872b0df2 0x1a14540872a8217 0x2c20e5c059105a 0x72e3c081cb1b1e) (w 0x1643c0882d0999 0x18ac08c80910396 0x33020e5c10b01da 0x1e0441681cb10a6)) (q (w 0x18ac07681190282 0x341a076c0590216 0x1a14416813304b6 0x33c3c087ab0e56) (w 0x24402c80ed00e6 0x42e0b789fa81db 0x262a0e5c09f0325 0x1bec3c087631b3a))) (q (q (w 0x224417e83110ec6 0x16bc07680590e9e 0x4dc49042138216 0x72c3c08d950232) (w 0x4de07686650426 0x72c109c6190ec5 0x19943a8874f06ee 0x4dc08586f901da)) (q (w 0xbf418882128467 0x3b43328233156e 0x4dc1c7810b0df2 0x290c42541378f02) (w 0x1be447b80510e56 0x2b6c3db80470cca 0x13ac2a342138232 0x1bc036809f0b7e))))) (q (q (q (q (w 0x2dc410980cf11a2 0x342c02387810162 0x3b409b87b715b6 0x1be41348134826f) (w 0x572109c051001a 0x1cac32082130442 0x23ac2db8665027e 0x4dc076800d1976)) (q (w 0x367408c836700a2 0x24543c080ed0396 0x57602c81370f96 0x84e4168d6d1a0d) (w 0x18ac37c88dd02e1 0x72c3c0876302ba 0x1f2c48a88eb13ba 0x4de0768665026e))) (q (q (w 0x5540aec13f04d9 0x1d8c3328cbb001a 0x2ddc468415580a2 0x5c606780590ee6) (w 0xe841ce85ed0021 0x2f942298b01014e 0x19040b8800d0a26 0xec42d786650f1e)) (q (w 0x5541b987631b3a 0x3b409b80cf1a7a 0x4602880590ee6 0x4441c83e50df1) (w 0x1d8c1d880ed0cca 0x1e0402c8773026e 0x8746ab81dc8023 0x17e438a808501b6)))) (q (q (q (w 0x3b43c08baf060a 0x1dcc09b87630762 0x18aa0aac01100b2 0x17e438a80db028e) (w 0x1d8c1d88781175e 0x55407680590ee6 0x4d2008c1370022 0x28a4446813584c2)) (q (w 0x11c320800d0f96 0x1cac07686650086 0x51e0288011013e 0x1e040a384ad0161) (w 0x1e020a3c011013e 0x10408c8407184a 0x1d442e862b0802 0x32ec0ee800d00e2))) (q (q (w 0x144008809f028e 0x5565218532828f 0x4dc5d481110182 0x16bc13f8713013e) (w 0x51c37c80110b52 0x5c60288cbb001a 0x1dcc34280c902a9 0x214c5d841558e26)) (q (w 0x5c408c81550702 0x32ec006827f0f02 0x16bc2d480ed00b2 0x51c37c8011026e) (w 0x23444d7415580a2 0xb8c34280cf027e 0x554008809f0256 0x51c37c82690232))))))) (q (q (q (q (q (q (w 0x5c602880ed0cca 0x28a40c883ad15e1 0x7762d785a90f96 0x220a0b8c1710e55) (w 0x1d415484eb0fd2 0xc1c51481910772 0x36c07787cb122a 0x51c008809f01da)) (q (w 0x342c0ee423382aa 0x8cc389820b02e2 0x27c0a386f902aa 0x2a1c008c1370022) (w 0x14402c87730b1e 0x1bcc6c68152826f 0x1643b9858f0022 0x446c68c5c828f))) (q (q (w 0x4d4320415580a2 0x5545148397111a 0x4dc3958147001a 0x1dcc2c780ed0cca) (w 0x273209ac05100b2 0x4de1e282210306 0x28a409b8dbb18b9 0x1dcc2c78135078a)) (q (w 0x4d6028801100b2 0x290c06487df0255 0x1cac2c782850d0a 0x4ae0088c5c8193) (w 0x14402c87730b1e 0x4d609a8d6b026f 0x51e3c08baf0425 0x27404f81bd0df1)))) (q (q (q (w 0x1dcc2c78011026a 0x1dca09ac05100b2 0x4da00ec051003a 0x42c0e141378406) (w 0x383458c4155813a 0x5546c6816f02e3 0x1be404e87510166 0x214c3c08119026e)) (q (w 0x214c6b28135027e 0x199408c813f0f02 0x1be45fc813501da 0x163c0088c5d026e) (w 0x4d602880590ee6 0x3b4332809d0191 0x32602c8773026a 0x32437c82030039))) (q (q (w 0x20a00ec01100b2 0x4aa064c0db0aca 0x1c4c0648059009e 0x5ca064c051003a) (w 0xb7c00e871301b6 0x1be46f183b304c2 0x1c4c4ad81190192 0x20b2064c051003a)) (q (w 0x87469e8d07143a 0x1e0400e871300b2 0x4ae07680c9175e 0x2e1c1118a1d028d) (w 0x1d8c5d7812b0df6 0x3b402c87730192 0x319200ec01d0e26 0x2f1c17d40c980a2))))) (q (q (q (q (w 0x4ae02889bc81db 0x1b0209ac05115fd 0x82c124413780a2 0x5562b28713028f) (w 0x1cac0948221164d 0x24c3c0801d0d4a 0x37843d1417380a2 0x1dcc4cd81930ea2)) (q (w 0x74352824300b2 0x160c4758aaa8307 0x945bc80f708a2 0x1643b981350286) (w 0x74352872b0252 0xcdc389807b0f02 0x395c13081730556 0x8843b18225102a))) (q (q (w 0x320dec0930f02 0x6f411280b10306 0x8843c083370e26 0x1440b982ab0126) (w 0x23ac6b58c5c8307 0x1cc2c187530cf2 0x2c8c11c81f313c2 0x5cc0c18a431226)) (q (w 0x14411080590126 0x1e045d78bb882e7 0x1f9420382128307 0x1643b986850306) (w 0x5cc3c0801d0d4a 0x2842a98d928307 0x6f60b98221078a 0x289c2c0831f0d4d)))) (q (q (q (w 0x1eac6b58277123a 0x4a43b18d070f1e 0x2ebc673871304e2 0x5cc3328183037a) (w 0x1643b9872b0252 0x5ce3c0801d0d4a 0x15fc68382290d4d 0x18443fe8907063a)) (q (w 0x269c09481838ad6 0x1eac37c878f0e56 0x7763b18dd1037b 0x7435280590ee6) (w 0x1a9a109c1730f02 0x160468382290646 0x8963fe82490afe 0x8c438988130521))) (q (q (w 0x151435382070446 0x160424585490646 0x84c1e2878f0afe 0x1e040b98d4b0f56) (w 0x204a119c0590ee6 0x341c3c0404f809e 0x8d44d38232846b 0x7435280f102e6)) (q (w 0x1f4c3f041738f02 0x84c1e28173080e 0x75602881d482e7 0xb8a0e9c05103a5) (w 0x144170421380a2 0x8d6028824a8467 0x1232125c05105bd 0x144123425380a2)))))) (q (q (q (q (q (w 0x936028824c848f 0x1712002c0a70009 0x29c0db4271814e 0x9fe05382ec836f) (w 0x179a141c0a70bdd 0x29c2f842b5814e 0xb7e05385d485bb 0x284a170c0a70b79)) (q (w 0x14400642e380a2 0x7e028801e801b 0x1202046c0a70119 0x29c21342e780a2) (w 0xc160538cca85db 0x2a9a18ec0510a39 0x144445432380a2 0xce60288a0c866f))) (q (q (w 0x31f21a8c0511511 0x1446cb436780a2 0xdfe053841e86ef 0x39221c0c0510fd5) (w 0x1445264385814e 0xe760288e34872f 0x1ef21d0c0511c7d 0x14429e43b980a2)) (q (w 0x39e05380e6877b 0x27da1f2c05107f9 0x1446df43ef80a2 0xffe0288e4087fb) (w 0x27a2209c0510d39 0x1446d1441f80a2 0x29e053864a884f 0x11fa21fc0510b25)))) (q (q (q (w 0x144179447f80a2 0x120602884ee85e7 0xfe21a2c0510689 0x14411d43f980a2) (w 0x123602889368477 0x2cba007c051001d 0x1442fa44b380a2 0xba602882e88977)) (q (w 0x19d2261c0510ccd 0x14436c44c580a2 0x14602881ce899b 0x4da0e7ccf302a5) (w 0x9ec39541379b76 0x139e155824a84f7 0x922275c74f02a5 0x38cc22544ef840e))) (q (q (w 0x39468344fb8782 0x9a40438c630152 0x13340a940e58252 0x4a423586a48a03) (w 0x1e0439589631a7a 0x1c942fb868488d7 0x101c235878100b2 0xf1451442f185e2)) (q (w 0x5cc2fb8cc488d7 0x65400680ef0d4a 0x1746a5804f08d6 0xbc602c82f106e6) (w 0x1ac30d86230935 0x164027813705e2 0x133a28cc37300ba 0x164027819111d6))))) (q (q (q (q (w 0x64628c837300ba 0x1be433281d70fc5 0x64407780950d4a 0x646178837300ba) (w 0x75e3db82190e9d 0x75c02c804f099d 0x13c5d242198322 0x6443a8851500b2)) (q (w 0x64610c800d1a96 0xaac090827b0495 0x28c3f186650d4a 0x1cac17881910136) (w 0x38e07183888243 0x19e2063c103018d 0x36c48741918142 0x9ee2ae8b1a8433))) (q (q (w 0x348a178c56b0499 0x48c58043898ab6 0x3262ad80c8899f 0xb4228cc5051091) (w 0x141c1be42d1991e 0x103e2078c328a3b 0x1d5a240c55d0901 0x3bc015453b924e)) (q (w 0x152639f81528a7b 0x54a2a9c5550015 0x23a40a9458391f6 0x23a40478b688b0f) (w 0x16ce14681528b27 0xf222dccd171872 0xa7c37b43c99a06 0x16de2db8cea853f)))) (q (q (q (w 0x54a2ddc3c10895 0x2c2c43145bd8ac2 0xeb44b345c590ce 0x17662ad81528bab) (w 0x87e10f87e304b1 0xa0e0ce82830c15 0x14a4293818109ee 0x15fc29782488bc3)) (q (w 0x205c0a945e784d6 0x144628881528bdf 0x54a2f8cd1102a5 0x5522fac5651212) (w 0x2a305c269010e 0x5544838085095a 0x1e720aac7130416 0x2d7c27545f58bea))) (q (q (w 0x373c24f85650bea 0x1c4c10589070016 0x11542978a308beb 0x9fc464820f0196) (w 0x172c2e685df05c2 0x1c1eb80790b92 0x48c05580a9064e 0x24f42c082350452)) (q (w 0x1e20e80871312 0x1e602080470c65 0x1c6a054c13910a9 0x4e408c80a91a16) (w 0x34ea054c0a50eea 0x2a6054800d0a12 0x4bc42781190369 0x28f2055c0a909b2))))))))) (q (q (q (q (q (q (q (q (w 0x32ec065c00d0122 0x2a605484d90156 0x34055c5090039 0x2a605481191a16) (w 0x1a92091c0910af5 0x4a434740f181e2 0xb0c436420f8dfe 0x111a114c3190ba6)) (q (w 0x23c6de427f872a 0x8fe04f823e8587 0x1832170ca570df1 0x84c5a9822b064a) (w 0x22b40a943198466 0xf5e2ac8152864f 0x14be3a285070ee5 0x22e226ec4dd1711))) (q (q (w 0x311414a457b8416 0xbb44ab42958bca 0x6760fd81f7033a 0x14a429381b90631) (w 0xc24001819d0466 0xad416f85ed0c12 0xdf47268ce91982 0xe1ca841b082e)) (q (w 0x54a15acc9b0019 0x20417d42df924e 0x105e29983da8613 0x54a20dcbcb0019) (w 0x172e2b285c98b12 0x54a2e6c23702a5 0x41c11a45df8366 0x183649581528bdb)))) (q (q (q (w 0x225230cc0850469 0x2f740a94629812a 0x12b417c83068c77 0x192e1de83da85f3) (w 0x54a187c30f05f5 0xf1422f46539bb6 0x199e6bf815288bf 0x1c9c31e813b0ef9)) (q (w 0x19d624381528c7b 0x1df233cc4250019 0x83c384468595a2 0x7940c5867e841f) (w 0xe0c63b467f83c6 0xf0c06b87d88707 0x46423a869d9ace 0x1cfc09986888d3f))) (q (q (w 0x28f400684270ab2 0x4bc02188610132 0x12f42a346a795d2 0x80c0a946b594fa) (w 0x70c20286b507b6 0x10c43085150d4e 0x4bc51e800d0232 0x1cc0388ae90132)) (q (w 0x2ba404c8119022a 0x1b0604c881e8d4f 0x101435a88d719d5 0x1ad603980710386) (w 0x1e1435a855919d5 0x1b0402188610a2a 0x3456a81190d4e 0x2ba404c812f147a))))) (q (q (q (q (w 0x14541018cea8d4f 0x4bc51e800d10c2 0x1dc1ed8ae90132 0x2b5408c86a714c2) (w 0x2ea45748099025e 0x46c34740778232 0xdb471b42038ce2 0x1cc0c4436986d2)) (q (w 0x359c08c83f7148a 0xfde03b8775109e 0xd4c34f88cb1af1 0x97a353c07705fa) (w 0x12f61b184bd19ee 0x336a35ac50705c5 0xdb41b586a7097a 0xfdc20084430882))) (q (q (w 0x359c3ba81190136 0xca418a80770d3e 0xda6039836886db 0x1e021fbc55f06dd) (w 0x12f6283844381e2 0x336c1b1849907f2 0xbf41ed83f715ba 0xc546bc8353071e)) (q (w 0x1a7c03b8d670652 0xc541b583a8862b 0x101218ac32906da 0x11046b3811906d2) (w 0x26c32543298eea 0x1dd41b783150652 0x1dc1a984bd00ee 0xca404a84028653)))) (q (q (q (w 0xc5603b8775062a 0xeda194c84502a5 0x15a42b083db0136 0xd8c1d080f086c7) (w 0xda63ba83070d0a 0xd8c1b482510f01 0x1a2c22083070d0a 0x1dd4427820f074a)) (q (w 0xbea128c31500ee 0x3218ac7d10aa2 0x17641b74363808a 0x336a1b4c0770d0a) (w 0x144c285800d062a 0x1dc342884f06d2 0x213c08c8d67002e 0x5e03b877500ee))) (q (q (w 0x14420e1c0950385 0xd4c1b786850ab6 0x336200bc077002e 0x154420082fb00e6) (w 0x2f1a18ac09500f6 0x27b432543698846 0xdc427a84e3001a 0x336c1aa850d0682)) (q (w 0xd061a98d7913ba 0x105a1aac51505c5 0xd041aa800d1136 0x83c6bc836f06a6) (w 0x3040388b470556 0x12ac01380f90202 0x1a7c08c836905f6 0x154404a825100ee)))))) (q (q (q (q (q (w 0x1dc427807b002e 0x3200bc0771ace 0xff41a942518ba6 0x1dc00b87748683) (w 0x6423385ba802f 0x1dd42f58ae901a6 0x46423a4077802e 0x10c3e485fc86ab)) (q (w 0xd544958abf0386 0x26400b83b70dce 0x162456a407780ee 0x1de00b80770032) (w 0x642c482031a21 0x1dc34e83828407 0xae407b4017802e 0xaf441a407780fe))) (q (q (w 0x1dd400b8119004a 0x182012c84f1ace 0x57c00a8b410316 0x25403d807701f2) (w 0x1dd400b811901aa 0x186012884f1ace 0xbec0af821700f9 0x25403d8bc7002a)) (q (w 0x9c220870d01aa 0x359c427802500c2 0x9600b81190eea 0x5c012811912b5) (w 0x9609f8ba8802f 0x1a0a030c2690469 0x336c6778133036a 0x284203bc1190e52)))) (q (q (q (w 0xe3c241838b05fa 0x1fe27781b280fb 0x3207bcbe30019 0x4c25d40f9833e) (w 0x62e0f0800c8267 0x31ac12682070a61 0x1144501419f82c6 0x1c8429d869083c3)) (q (w 0xaf615788768573 0xcda1aac8a502a5 0x89219bc49911ba 0x2f8c3d54225894e) (w 0xdae5f186f886d3 0x321b6c3970019 0x1fc0a943718b0a 0x179c1f8407f84de))) (q (q (w 0xe5e095800a84df 0x2eda1d4cb7d0019 0x1f9c3b443b796a6 0x9be047826e87ef) (w 0x374420685030f4d 0x1e5c0538438882f 0x103420583b1019a 0x1dca053c00b07c6)) (q (w 0x247c0a944758902 0x215c18e86a48907 0x2d4c3ce44a78d22 0x138e3828a82897b) (w 0x1bd2285c77102a5 0x54a288c6f90a0a 0x1e5c1a145319642 0x14ee15883668687))))) (q (q (q (q (w 0xebc20680230685 0x11ec61b832106ae 0x115c43c84391772 0xc8633f8b888047) (w 0x6820c1c7050305 0x7f431c41a183fe 0x12cc37c41ff8426 0x35c18d43438dee)) (q (w 0xc6e1e382210126 0x2604780090dd1 0x8cc12581fd0a55 0x119472f875486af) (w 0x93e621824e875f 0xc82007c4d5001d 0x1c5a190c16f09ba 0x5c2a942e385c6))) (q (q (w 0x115e04d8ad28873 0x21404781930015 0x2e603780b888f7 0x2a26ac51f0e05) (w 0x115c6ac44dd9472 0x11dc1c345698eaa 0x259c245833f071e 0x1ff43c244778762)) (q (w 0x9ac6bb4585880e 0x174e44f840d0416 0x2ac22f3c21b10e1 0xbbc17a833f0baa) (w 0xbbe18889911106 0x28a217ac55d0a3d 0xcfc4b383ad012a 0xc1c4c888831592)))) (q (q (q (w 0x1c5c35a87128bab 0xdfa2f5c7070e06 0xf3c00184551aba 0x122c0fe81270a0e) (w 0x1e5c01986450f56 0x181422b87e08007 0x15640a985070c82 0x214c25883e90006)) (q (w 0x3744302403382de 0x181c0a985070c82 0x342ac8426824f 0x49c1f480330006) (w 0x1ff2001c8530962 0x286a019c16f0ad2 0x7441f841279976 0x7461d8840d0a6e))) (q (q (w 0xcc64b800b091e 0x1d544858127001a 0xe42980030ea2 0x1e143c0855905cd) (w 0xc82001c0030e8e 0x2840b840338142 0x54c303817182de 0x84a173c507072a)) (q (w 0x98412d847305d6 0x10dc5c48e0d055e 0x1afc0b784b10142 0x1ffc72b82c884b7) (w 0x2c4a58dd10112 0x36243d5815304b6 0x226081816f05ce 0x1f140e981b10631))))))) (q (q (q (q (q (q (w 0x1b0c1ca81f1151a 0xfc21385591b12 0x12c4044800d0a2a 0x9840508b888113) (w 0x5bc4858569063a 0x6c40e8800a8363 0x1d543a88c97091e 0x1d44485841b1216)) (q (w 0x15641fe40898112 0x1d1c3c287810363 0xe001808903a3 0x2c04d816f15a5) (w 0x49c5e28b3d001a 0x1dcc3b4839516a6 0x17ac00187450eee 0x249c1a240038026))) (q (q (w 0x249c1dd87aa8113 0x10640fc888083a7 0xc5212dc6050426 0x155a164c14314aa) (w 0x9c2d281010482 0xb24220842109fa 0x115412d86410286 0x147c1ba845108a6)) (q (w 0x20cc15782ad0016 0x17d448386650556 0x269c170860b0a66 0x74c06689270df2) (w 0x4c0e986b50026 0x4060fe8212804f 0x295425582c90c66 0x195461e800b080e)))) (q (q (q (w 0x15ec2998481063a 0x1d443aa86e91c56 0x2240668927004e 0x147a013c0130006) (w 0x1d1c3c081d38a0e 0x249c0098089004e 0x14bc0a940278006 0x4c0018927004e)) (q (w 0x7f41d182528007 0x101c1838704804f 0x9061308c9a8113 0x14240068089063a) (w 0x1564389870905c6 0xc00987070e2e 0xb2642c864484b7 0xca170c4070f0a))) (q (q (w 0x114c1764033808a 0x122c1cf8d070a4a 0x28425642e383e2 0xb8c156836685d7) (w 0xbc62a82130332 0xcc00681f105d6 0x101c24f84db05c2 0x1ddc3c2830716be)) (q (w 0x15643038d890d86 0x96c00184b10b5e 0xf9402286448333 0x125c130821303fa) (w 0x147c284800d02de 0xab418042e38f56 0x7e40ef85d1032e 0x98410981e703ea))))) (q (q (q (q (w 0x127c26d8517092e 0x12c40e4816f192e 0x7d63c786bf06e6 0x1e040058dd108ed) (w 0xbb402482f885db 0x7d409a82770cca 0x4d600981030c82 0x10f4345833f1105)) (q (w 0xc4420283ad07b2 0x33417680a1060e 0x4d6009851f026a 0x10340fac3070015) (w 0x18e413bc31d080e 0x906120821303fa 0x2145c380931155 0x11401983210016))) (q (q (w 0xfbc284800d0482 0xc00982e3026a 0xfba09ac19904b6 0x22cc24b42418332) (w 0x5bc3b9863703fa 0xf8c04281ee84b7 0xcc022800b0642 0x904284800d04b6)) (q (w 0x66409a87730ed2 0x7e42e840338006 0x190428f82130a2e 0xabc156804509b6) (w 0x14cc00681550bea 0x1e3c7288051134e 0x12c437c87130d7e 0x249c00183730026)))) (q (q (q (w 0xc7438441358066 0x101c28f815590fa 0xc0098397060e 0x66609a8033124e) (w 0xf32044c08902a9 0x99c10941f98416 0x8cc15782ad03f2 0x29a0fcc4b103fa)) (q (w 0xec465285370eb6 0x1e1449380130016 0x1612053c6fd0416 0x29c18383111266) (w 0x1bf40fc8645008a 0x140c25887970d86 0x2240cc8509001a 0xc0198927026a))) (q (q (w 0xc1c5e440a78026 0x228c29580210746 0x137418e41f984d6 0x18b431c84810467) (w 0x7e649381f90202 0x1a2c337808107a5 0x2e1c5d68a85010a 0xbe4005889f0762)) (q (w 0x9ac58388a30042 0x51a040c0cd04c2 0xc1c2568021010a 0x329418e86ee828f) (w 0x2040a3800b0ba6 0x22405381f9008a 0x4d40cc8509001a 0x249c00180130206)))))) (q (q (q (q (q (w 0x9ac11940818066 0x1dcc3b486ed0902 0xc00980810eee 0x16b4001c033124e) (w 0x4c08183408067 0xcc00180170c0e 0x31bc13c867e8067 0x1424006816f008a)) (q (w 0x40c42787750872 0x20ea040c1290f02 0x83c04083db1146 0x4a400580130206) (w 0xe0198003002e 0x4c019c3fd0e35 0x29e22e851e8103 0xc1a09ac02f05f1))) (q (q (w 0xe3c0d64147961e 0xc1c18881470882 0x140c39482c30016 0x1b942bd86510a3e) (w 0x1bfc38f8721014e 0x11745d240818102 0x1cfc3958013047a 0x36f439040a78006)) (q (w 0xf6c04780170016 0x20400b800b014e 0x1c7c397873f0e56 0x6fc64b40038006) (w 0x206213800d02a6 0xc053ce5102e5 0xb3c29f854c828f 0x5bc38b8b891136)))) (q (q (q (w 0x66404d86148333 0x229c1ca8127001a 0x66638187170e12 0x7e61ca83190a51) (w 0x7e452f83850ad9 0x11541b382af055a 0x16bc25888790ffa 0x32119c3950486)) (q (w 0x8cc3c2423d8642 0x8ce3cb86c30eaa 0x8cc2ae81910015 0xf1440041998332) (w 0x2bcc56e42338932 0x101c11987a70b86 0x210c46b85a70ffa 0x224c46b83951a6e))) (q (q (w 0x92c2f482dc8467 0x11542b9841904a6 0x16bc43c87fd08a6 0x8cc2af86f10d5a) (w 0x235c4498d37072a 0x126464b41998332 0x90659e8b528467 0x90404d82211135)) (q (w 0x34946ee8127001a 0x1d143bb87691a72 0x3cc68741998332 0x2394119800d1a62) (w 0x40c38483950102 0x141c28f85070332 0x8cc00640818332 0x147c284874f01e7))))) (q (q (q (q (w 0x2060cc80810e06 0x2f1420387e50015 0x37743bb874516a6 0x1332040c0810ed2) (w 0x94e472824188f6 0x1c5c371887d07fa 0x664283851f0006 0x96e00181470102)) (q (w 0xb5c1fd81610c85 0x6fc23d81931002 0x2c20384d50e9e 0x1ba47158481063a) (w 0x96c3aa87471b22 0xc0a380810332 0x9ac1298152837f 0x6fc29787770dda))) (q (q (w 0x51c00181990102 0x126429c82ee8103 0xc1c1888407097e 0x51e3898d6b0f02) (w 0x189a0ccc99b114d 0xd44292819709ea 0xd9c5f182af055a 0x340f882430962)) (q (w 0x16bc3cb86c30466 0xc04081470332 0x15745af800a837f 0x2040018499037e) (w 0x84c20585e0837f 0x12c40fe83a310b2 0x1092129caab08a6 0x2c1298645008a)))) (q (q (q (w 0x1e9c3cb816f1336 0x7c41a88be284a7 0xab4129800d129a 0x90c2588367055e) (w 0x16bc3c286c30f2e 0xc04081470332 0x266c0054147837e 0x20400181470aba)) (q (w 0x51c4cd8d38828f 0x320a3c0810006 0x69c11981999bfe 0x94e1308888837f) (w 0x1dfc0148417063a 0x54c4cd85030016 0xc05381bf034e 0xa9a053c1470102))) (q (q (w 0x157c33b4147808a 0x235c2038d4b05c2 0xe3c6c38584837f 0x6fc0a3800d0baa) (w 0xc1c54c8d4b11ae 0x12fc24c8d251086 0x210c69b8a99060e 0x6fe05380810006)) (q (w 0x21f438982410111 0x29c04087170dc6 0x5ca120c003037e 0x96e12080cd0006) (w 0xe12153c0950325 0x115442c82af0b8e 0x1e5c238864506ae 0x2fa161c7850d86)))))))) (q (q (q (q (q (q (w 0x2b9c03d81430312 0x2c1c13089dd0562 0x50c05c854685c3 0xa44573820700f6) (w 0x1f4436b82e10046 0x2c1c153800b0586 0xdcc130826704c6 0x1e14066858f09b6)) (q (w 0x1bf428f8509001a 0x96c12081bf014e 0x8e00184990102 0x1ea432287d105f5) (w 0x58410381fd155e 0x8c16b82490426 0x11ec28f8509001a 0x12640df80810dfa))) (q (q (w 0x96c1208003014e 0xe8c022852a8047 0x19ba05cc7fd03de 0x21433b86ab0666) (w 0x227c28f817d0172 0x2c1c45182a70016 0x29c0df826104d6 0x204011825b0482)) (q (w 0x227c18e417d8006 0x81c36a41ef8dde 0x11ec16b890702c2 0x2c2c7849903de) (w 0xa440be81988523 0x163c12d802316be 0x20400184990482 0x14c2011c1bf014e)))) (q (q (q (w 0x5f601188e5037e 0x101c112808508d5 0x1be43c087ab060e 0xc3c089a703ba) (w 0x6660df80a70102 0x1e9c0eec5030a3d 0x9ac5b4851e8483 0x51c54b863884b7)) (q (w 0x96c5f1831d001a 0x51e1838311080e 0x7bc24081dd0efd 0x9040a3800b04b6) (w 0x6fc05380810332 0x8e0be802311ca 0x2d7c00583e30739 0x9ac3b984990ed2))) (q (q (w 0x239428541478eee 0x6fc01186ed028e 0x8e0018081014e 0x1c845a9809b1825) (w 0x1574394800b0326 0x90c09881531bc2 0x141c37f8acf0e3e 0x20446a841e8103)) (q (w 0x1cbc001871b0a0e 0x1c82040c0230e56 0x834017838b0a72 0x2d7c20384990e52) (w 0x4c412183070622 0x29c17a800a814f 0x1bfc38f800308ba 0x204011872b0e5e))))) (q (q (q (q (w 0x3405c8224814f 0x147c0058509081a 0x126423d872116be 0x1cbc37f871f0006) (w 0x235437280810e56 0x1ca2040c023014e 0x29c46a808103ba 0x8c38f86ff0e56)) (q (w 0x8c081820e8047 0x1e0445283fc8103 0x5c0818353014f 0x5bc21240b98252) (w 0x2042c780b8828f 0x8c0818d790046 0x2abc18481c68103 0x2e636b849912a6))) (q (q (w 0x57c0cb84ff0c4d 0x236c0b0816d0596 0x1e04452841a82fb 0x4a400180170466) (w 0x66604081a70046 0x16dc0a3c045028d 0x83c42788a519b6 0x8c0948103002e)) (q (w 0x6660cc8081034e 0x126452585e702bd 0x2e40b08c60837f 0x331c284800d0fa2) (w 0xe0c42787811146 0x40c6b381190eea 0x210c04081290006 0x5c005819907b6)))) (q (q (q (w 0xb9466d40818046 0x210c09481030f02 0x204472801707b6 0xca040c0230332) (w 0x1cbc2ae872b159e 0x8c00b800b0102 0x24c03d80ec8067 0x8cc02a86d705b2)) (q (w 0x213c3ba84991ace 0x2e40b581be80ab 0x331c284800d0fa2 0x1dd4427805507b6) (w 0xc0818d670232 0x1cbc2ae872b159e 0x8c00b800b0102 0x9ec32840038066))) (q (q (w 0xc25987288067 0x2b3c397872b0aba 0x8c00b800b0102 0x8e0b8800c8007) (w 0x1c0c02ac1b10e2d 0xc12040c2e90e26 0x297c43c87fd0832 0x2e605782130566)) (q (w 0x21f402a80190ce2 0x1abc38580810dc6 0x1c0c38483950e2e 0x141c0fc40558e26) (w 0x1b0c25882af0103 0x3b63d583670f56 0x3b40f882e70019 0xa076c5890f56)))))) (q (q (q (q (w 0x6661fe817180b2 0x1542c480ed0ab2 0x3b4493819881db 0x2a076c0550b12) (w 0x6663aa840d0ad2 0x5bc0cc84890639 0x2f2a0ccc90b0ea2 0xab400741b18b12)) (q (w 0x84c05781f703f6 0x6643748e2b0416 0x1d5448581b1001a 0x3b43a887490d66) (w 0x3e02a85890962 0x742076cc970019 0x3e02a8589001e 0x1560f8816512f9))) (q (q (w 0xb540b2c7050915 0xc3848713072a 0x157421341b1801e 0x134c1ea8e5e837f) (w 0x1eac1ca8054838f 0x15bc32f4055807e 0xe440e3888083a3 0x173c304848b0726)) (q (w 0x157420684b104e6 0x28d436b81d10016 0x7b43c786bf0932 0xab451d41c783d2) (w 0x122c1c985810496 0xa2435f81e9038e 0x10342ae81bf1cca 0x28d436b81d10016)))) (q (q (q (w 0x3400184990962 0x3465d80550466 0x6c400784990466 0x6fe15e808080ab) (w 0x18242e782ad19a1 0x6fc0ce81f703f6 0xff43fe88790812 0x1b0c37e87ab072a)) (q (w 0xbfc26d84b10f2e 0x10345a98170833b 0xb40058843033a 0x2c00480030932) (w 0x12640018055005a 0x23e202ac1b1001e 0x22940c9809b0f16 0x3473281f11796))) (q (w 0x26e3c087850466 0x228c23d84cd07f9 0x1e0404d88d70dde 0x3c0d880550f0a) (w 0xab 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,127008224264223),(2,218255339896838),(3,1349355714405606949383286932245319886013956121),(4,581898014753630906328421752855),(5,1753174),(6,1425454),(7,69823066979035960146395167),(8,10671226991),(9,14630740083),(11,1761313),(12,102265118482547),(13,14698537072),(14,1302640),(15,737845512785097024938428432422),(16,119309226369078),(17,571993284664595197448853766176),(18,118208171581585),(19,36574175502952480580567057),(20,134704066871402),(21,69823362131476081516896302),(22,124259512541298),(24,14698340464),(25,5608355181796069474359),(26,126456119410718),(28,14698135664),(39,119861196841072),(40,4198909435006787090463625127919647),(41,63173310847859545213141137),(42,581901641531107745371525480479),(43,1058466322848489614),(44,1794160),(45,1277980),(46,102816619053134),(47,6899870500373311791134),(48,4353724365610353369110),(59,128649974784033),(60,788217355561451536),(62,512550097373931790394121134102),(63,70726625091006877292240918),(64,19940712101628038112536566793628827680),(65,968376734893424754),(68,38385657297646106966366154704464330784),(70,14351814606019314769930),(83,117655932239951),(84,87418624286753),(85,10671218735),(86,1058472920119418994),(87,544971293066715168),(88,15436537953),(89,927842140230508701),(91,7969808679346279465096),(92,1349348908758268503381452420659130803991863325),(93,128658296488054),(99,981886983817388059),(100,4464575984431777832985),(101,87421443252270),(113,981886975428763675),(114,29319698045375944797167641),(115,2028481148540480599765180678905882),(116,126454038265912),(117,995415378846400626),(118,127008761110574),(119,118210050777247),(120,86868935581729),(121,1058472918306930734),(122,508942496047685664),(123,783688461931970592),(124,102815948431406),(126,8117346603139205382289),(127,37178048031371698632917006),(128,508942495779127313),(131,1035927976296177703),(132,16375799922),(133,1040432130981879922),(134,128658296397888),(142,102262031114298),(143,86871620321313),(144,118210050277488),(145,716158662683533454),(146,932347938948333688),(147,510067870361021069598015217696),(149,119854485848151),(150,47834125041696),(151,10470162465),(152,127005874454574),(153,119854485848119),(154,1040449725315358735),(155,1035927981531283568),(163,70730683775565250262589585),(165,10994736881380184383498),(166,531454995753885718),(167,194621209395299),(168,103366643630194),(169,8188248174),(170,3772978833330102016076978070175776),(171,128655343665248),(172,128657491681403),(173,126458467835994),(174,788217356501598353),(175,12081004712),(178,7896044186410062135328),(179,10847144912192706764806),(180,67077591982135),(185,7651328026),(186,102816082419832),(187,4464548962835691208735),(188,128654806835287),(190,581901640682471968832641048623),(193,19549658533319898996081747065902628042366112759839),(196,5903665253401217867913),(197,1058448728111824942),(200,127008022913138),(201,1058472920454709362),(202,126452025442351),(204,38385637007806747458785603912659902496),(207,292184982321312132606376402966),(208,8671005642625088069777),(211,13893034107),(212,128655343706176),(213,15168135282),(214,1058460275534569670),(217,15704932475),(218,87971601817753),(219,2454451368531065316717697570570312),(221,128651048697920),(222,450644632818245008703240200223),(223,19940712101628038112536572841211215904),(224,1058472916629209118),(225,1035946125620879474),(226,549505682375368751),(229,1058472920454783090),(231,1053962167491887214),(233,531486884544241723),(234,495422350444249102),(235,927844339320504431),(236,292766414593564689),(237,7933045821430000328857),(240,8154014876665941065753),(249,102816619552880),(250,127008090218582),(255,5313171252767164399648),(257,837756400364838945),(258,128655343665216),(263,102265185058849),(264,977343248056573984),(265,35737886392352),(266,100617462112370),(268,102814739865633),(269,12148170866),(271,846779546632380530),(272,12282388594),(273,12550824050),(275,981870487116668955),(276,4462647625241213372246557157236769),(278,10671595673),(279,69823841746828046554751146),(282,531455546046595094),(283,7986405406),(284,842273745968218226),(285,117659958984814),(286,1040432129304018990),(287,127008291610783),(291,531455546046693414),(292,531455546046693398),(293,35738154893344),(294,531454995955236886),(295,7600770180441612484638),(296,54408192741708868270538785),(297,134152700444729),(298,8671005662968670707854),(299,981871590655082529),(302,995362045619265568),(306,123617129618052973334986786),(310,788217906391629969),(311,299617157061888159639765704735),(312,224852409663494),(315,38385657139171345671491877038555856928),(317,544983388365709337),(318,101717040857255),(319,542281209981985938386473713678),(320,118205755318287),(321,297137347494842347175700660264),(326,15704481907),(327,770182610516664370),(329,3837386685927263756335),(330,3570137406133145780789373523345434),(331,5829720632974593417246),(335,1053944579600859190),(346,127005942538286),(347,986406526565662834),(348,819742003801514048),(354,1058466321506164911),(355,128655142379632),(356,5313202787312552575008),(357,508942495175229478),(358,1053945128820097138),(359,127008761127078),(360,69520835506141545387188306),(361,1058432781971808286),(362,1058472920723677298),(363,4353683833213707083798),(366,1837523629186318408),(367,100063746351214),(373,1040449725315604622),(376,391843407506751510),(377,819741996754403358),(379,71032915284523648158122098),(380,1040449725315358862),(381,14228750536),(383,4353868498393367126038),(387,127008090284239),(391,1040449725651321031),(393,8043618185731533291574),(395,70730646931632093518160014),(397,986388934245425266),(398,302093037066712476841127903264),(401,819738699427610656),(403,927828392845164574),(404,126456052007022),(405,986406528108871734),(406,292766415130460189),(407,4501298320399858393117),(408,1035930181158527091),(410,65289705903524282327285908),(411,4766938221730504733202942062174230),(412,63229301317719),(413,1908873),(414,62266542601553249636319264),(417,1053942376551071798),(419,113261912195126),(420,126456052006959),(423,1058466322915647630),(425,113260301500449),(426,117655932354656),(429,1053962167827308577),(430,269902968788146322503121567778),(431,463043376430113058438271729678),(432,4169459609948851142688),(433,113809185431598),(434,4464544447139758333984),(436,540467693170843680),(437,6714907607596005711904),(438,8670811923511693918240),(439,10604183585),(440,1058448727105191982),(443,67078330368087),(444,18279035125076699032666660217813532742),(445,495439944778072078),(446,495439944778039310),(447,297135835857889432578000748568),(448,64878904459355),(449,981886983952359457),(452,4464575989931483717654),(454,1053962173465280654),(460,15705006203),(461,37178933583186820344504342),(462,299617156988141716291329654816),(464,67078129066087),(468,1058470170803527726),(469,995409330659524750),(471,7600567518458716807200),(473,968376736504078400),(475,510087515774605771733677572128),(476,299615645720150700367538290705),(478,67078330368055),(479,1040455772025569327),(480,120410953375858),(482,14430134386),(483,14698569842),(484,39050514736421599592238033223297531935),(491,67078330409070),(493,12214255649),(494,1103511116020621519),(495,1035927977369919527),(496,118209781915760),(499,1058466318552809536),(502,117661570089014),(503,119854687215726),(505,531473140380385302),(506,531472590289027094),(507,981886979790856219),(508,837755850273480814),(510,67078129066063),(511,67078129016879),(519,37178269419326029202448409),(521,927837190414401578),(525,95665699864689),(527,981886981267898432),(531,67078128787503),(532,15704973435),(534,121502545150032),(538,304560755936689072120994717718),(541,7748465774756885626994),(543,8486322012607902048303),(544,119311441690777),(545,10604118049),(547,542281209871246917803211751438),(548,120410952949902),(558,100612898152512),(559,134154848264306),(560,121510733349021),(561,112711351361651),(562,508960090381475872),(564,15436013680),(565,1040449725315334258),(566,14832853192),(567,1035945575864393792),(569,544988886527975456),(570,4421867387539234902272207936217120),(572,10201727009),(574,3800421135787424604191),(575,128650981564526),(576,302093943761077187263253110816),(577,6862900429039982198814),(578,981870487184056384),(579,15436013623),(581,53332220182560),(582,4058765613814977445902),(585,11053922031468704976763639736124109587891098009634),(586,1040455770481934478),(588,129208120270962),(589,15705358563),(590,15436898419),(591,15705333875),(592,128658297176175),(595,450657931371290229989062213662),(596,1040453024387555530),(597,14832697501),(599,120410617757896),(601,67078129066091),(604,102264782405665),(605,67077927714871),(606,8485961694400605708320),(608,120410617741466),(609,119858982183022),(610,128651048714358),(614,69820004526785198222139414),(615,436896997979709465),(616,986406529719853206),(620,10200817688),(623,8670956117324985655441),(624,1035947773545898086),(625,963883582437670944),(626,71032915266509249380204658),(627,103908211359776),(628,130305953980587),(629,128656685875318),(631,806209208243904534),(632,129207314800791),(636,1058466323385409650),(637,66196621417469663710478368),(640,571964872509834101765802745878),(648,126456051916854),(652,4464621029225151258671),(654,508950743660150798),(658,19940712121438404135620792215157440546),(661,100065222270992),(663,119860592762970),(664,1053944575574327354),(665,517946946456313882),(666,963870386419859479),(669,69822218100018308515627037),(670,69822365953252905672663086),(672,1040449725315407986),(673,134155586650226),(674,134154512908402),(675,124258908258418),(676,67077927714880),(677,120960977428594),(679,1058472920723415154),(680,14430150809),(681,117655932395630),(682,67077927714903),(691,463919145969926223),(695,124259244089458),(696,1053944577856069660),(698,302093943945625702691460816978),(699,64878568890427),(705,126452025417838),(707,1053929182411538462),(709,932342989803372650),(712,15053097169580437749818),(713,8633895968497119977495),(714,113257885909039),(716,15906595018),(719,8670956121173276180594),(720,963872583094001753),(721,102815746965618),(725,120409074057373),(728,34760712756848120325087279),(729,128650780237934),(730,126457662619766),(732,1053968768856645679),(733,990912328974418034),(734,67077927714919),(735,1035945575932575886),(736,14315123789751604543522),(738,64985297372506115237412902),(740,64878904459323),(741,63229301055543),(742,67077591719966),(747,14610375311811408511034),(748,67078330368103),(749,3186983),(750,3186987),(751,128654806794350),(753,129205234262191),(754,544971292731129894),(755,15168086130),(758,569507428549931369830744973334),(759,126458199490670),(760,837734409595371584),(761,3252579),(763,12550643826),(764,6862891418540984459346),(765,64878770217019),(767,8671010163818981802098),(768,508960089509019662),(769,981849597671227439),(771,14362271859),(774,128657491148910),(775,1058448728514674830),(776,396364600662482975),(777,4464621029226963206169),(780,680108418677530662),(781,124259243876466),(782,100616052662414),(783,8634112174265387573287),(784,1053945129088696474),(785,1058448728514576498),(787,1062978720179241074),(788,986407080079597682),(789,100616052662426),(794,117657408823312),(797,126451756941408),(798,126453501706273),(803,842273747042017394),(809,1053944575305826400),(811,83567246057496),(812,1017933926738837618),(814,113256207884352),(817,995414828620832910),(819,1035930177064779834),(822,15436537976),(825,7600878292668978028559),(826,126452025376823),(828,1053944578527313966),(829,4169401059852140388369),(832,126454307012641),(834,126454441230369),(835,932343539492151411),(837,116562259992721),(841,508960090381361169),(853,436899197540114461),(862,7600567518458716618784),(866,8523413693229088161951),(868,1058466322848104590),(869,1040451924875927735),(871,71032288036674493754171456),(872,113811735363694),(875,1058472920589369458),(877,824246703410585742),(883,1040449721489907826),(885,126458199982199),(889,8523364149784896331926),(893,819738702582046743),(898,117660227149882),(902,7933018773990558343304),(918,963801110274261023),(921,62266394860986717348495392),(927,7986896960),(929,117661569572942),(935,15705161839),(943,1035945568885145632),(944,4353683833213707083801),(946,986406529451376754),(947,1017933926604423282),(952,128657491091546),(954,10604445729),(961,15704457327),(969,842273746773524594),(970,945869733147590762),(973,986375740105891990),(975,1058473471284658290),(978,101167351980146),(983,986407080079966322),(984,16376414322),(985,9664077871),(986,508960089509019718),(987,15436726383),(988,64684283573869000140742743),(992,972895730905194610),(993,119859250684011),(994,508963937866612783),(995,8375353294700285845542),(997,15436464239),(998,126458199482487),(1000,1058459725644292241),(1001,118761685926041),(1002,35667370426252419142180911),(1004,986403777719517217),(1005,126451421356128),(1006,126454038577241),(1008,10201464921),(1010,118761685704818),(1014,120410080764018),(1015,6161744005855139651682),(1016,103366643654770),(1018,945869731537051763),(1019,8486011233446146875409),(1022,436897547735531551),(1025,680106769611423799),(1028,120960977182834),(1033,119859250684016),(1035,15436791927),(1036,124259512311922),(1038,129207382008015),(1043,932333094467453073),(1044,128657491189856),(1046,981870488190722141),(1047,12282405017),(1049,85769423659067),(1051,66196436950026726450782222),(1052,100615985537169),(1053,4243142982560129671199),(1055,846779546565165170),(1056,842274297670320242),(1057,14362787959),(1058,15436529783),(1063,10604380193),(1065,13825605713),(1067,100066161795102),(1068,508960090112655377),(1069,52780920610863),(1071,391858252256043039),(1074,4464643552723061112888),(1075,544997684231733304),(1077,292766964349403167),(1079,968361891486441614),(1080,124256962101362),(1081,932341340871843994),(1082,87421577068602),(1086,102266795671609),(1089,1040449725382910154),(1090,4538444013425616412704),(1091,542264285204920222572702072854),(1094,14161477815),(1095,120410684514446),(1097,113261912449102),(1098,986407080079573106),(1101,1040432131183337622),(1103,117659958714422),(1105,12214599737),(1106,14362271840),(1107,117660227395642),(1108,117658348347422),(1110,113260301770782),(1111,13825335360),(1112,103366643802285),(1115,102815075917977),(1117,34156212980569307139530766),(1118,360331405596942367),(1121,396364601467789343),(1123,8670811988390866919538),(1127,680108422301745210),(1128,932341340804694166),(1130,12214788160),(1131,12214788192),(1132,1058466321506164850),(1136,968388282987126926),(1137,4501523518525920698394),(1138,128657491705979),(1139,10201276503),(1140,128653464559646),(1142,126458199466099),(1143,120410617389210),(1144,8486340029205837258813),(1146,113257147269167),(1147,8671005645374336917646),(1148,292764765326147615),(1149,15436013683),(1152,36574175471427284665638967),(1153,927841588997636143),(1154,4058499894839288782862),(1155,391843957598208031),(1157,113257684557902),(1158,8486340030308973068315),(1159,842260002139545633),(1162,15704899695),(1163,102262836715616),(1167,837756400364838942),(1169,124807254859944),(1171,12214788211),(1172,4353683833214512390166),(1173,15705260155),(1174,7895751452434283102240),(1178,102816753819802),(1180,120410080534685),(1183,1044962122311000233),(1184,837755300651688018),(1185,118761685508210),(1188,83567246254135),(1192,12215115830),(1193,1058473471284396146),(1194,846779546565034098),(1195,508966138500882511),(1196,6715006701082532904991),(1200,927828388952268815),(1201,85769423691809),(1202,1035946125889749142),(1206,1058448728581857422),(1207,851216066922414111),(1208,128657491189824),(1209,463918595744325646),(1210,819742001720664094),(1216,120410617757855),(1219,1053962723153674399),(1223,120960977617083),(1225,112434565867713786131447860),(1226,1058470170803519662),(1228,96218677321870),(1229,1040449725315604594),(1230,990912329042026610),(1231,4058499894839557218318),(1233,11031603344631304355874),(1234,986391134678106271),(1235,12214730809),(1236,87421577265242),(1237,1058466323049865370),(1240,128656685785135),(1242,10201014327),(1243,8670987648019868377263),(1244,972895730905194646),(1245,837769594504372278),(1249,1035930176661700664),(1252,118211594494102),(1254,1053960524197716082),(1255,8560329705972183711912),(1256,129207784399021),(1261,544997684567400496),(1262,129208119681138),(1263,510086307918688286936800813088),(1266,120407261962393),(1267,1035928531287408799),(1270,1040432130981847154),(1271,124257364795506),(1273,292764215570325529),(1276,129207314784410),(1277,100616455315570),(1278,292766414593589277),(1279,553978492321464352),(1280,1058466322915647686),(1282,1053962171786944566),(1292,10469965857),(1293,299615645720186729164557377568),(1295,481939042305957930),(1296,79170743304224),(1297,981851246267523162),(1298,927841585306673206),(1300,1040449725517127830),(1301,8043618185731868467257),(1302,549504031027224607),(1303,4464643547774251966489),(1306,129207784661197),(1307,129207784562893),(1310,788217356233130129),(1311,932332544308986001),(1312,4021854109070092787757),(1316,986375740105891982),(1317,129207784300717),(1319,534855082600846817327569305679),(1321,87421577461793),(1325,113261912383542),(1327,123616834470152191827386402),(1328,824246703410593945),(1329,12550774954),(1331,968370137823649937),(1335,62266542407908912563437600),(1336,4464643547774251884569),(1339,4464621029225822289967),(1340,14362542169),(1341,8634062633025789968498),(1342,100616455323807),(1343,7600409874877156548640),(1345,927843783725760544),(1346,436899197137412125),(1349,14564376781),(1357,4243215057748501389391),(1358,4464621029226963197977),(1361,7600878256385832640544),(1362,995357646566055968),(1366,126456320352314),(1367,127008761258150),(1369,752164363649351735),(1370,9664659489),(1373,120407194804366),(1375,981886983012835361),(1377,4464503914743111925791),(1378,1053962171786838080),(1381,297137346941367964621597106216),(1382,2271889873847502041422045460684834),(1383,119859250683968),(1386,102265050841121),(1388,4243161000257375363101),(1389,15705358447),(1392,1035947773546389627),(1393,120960976576587),(1394,8043483031010917482528),(1395,819740898450939932),(1396,10470228001),(1402,118761685827735),(1405,824258249557745814),(1408,436896997979717657),(1409,128655075237994),(1410,8080642292014457733263),(1412,806210858115325990),(1416,100615985537177),(1417,6715159828968562409504),(1422,14765744330),(1423,120960977617053),(1424,128655343607866),(1425,102816619479190),(1426,117269494144196338226946082),(1428,4464404830053214715921),(1432,932332544577454225),(1437,12215058489),(1441,1062970472500002995),(1443,127008023109787),(1445,1058448728716075162),(1449,508960090113040416),(1451,102816485294234),(1453,819754099772031030),(1455,127008761372879),(1457,120409073991837),(1458,6862481561285260869664),(1460,128655075172406),(1462,1058449279075868826),(1471,1040428282691272873),(1475,517963990832963606),(1477,100615985512590),(1482,1044962121573064870),(1483,55011954472535414842589214),(1484,98967590600768),(1488,102815008759950),(1490,67078129041455),(1491,127558851551271),(1492,118208238706845),(1494,515045623493308057539496787994),(1499,927843786075037774),(1504,101716571013289),(1506,544988887064903712),(1509,67078129066031),(1510,4353895519991332724758),(1514,7600878300365559554063),(1516,69521130654046725679284274),(1518,15436046432),(1520,6309281904905026920462),(1521,508942495779250208),(1522,436899747497443360),(1524,126457663119438),(1525,7449870383),(1530,45943645766381285163786272),(1532,100616052662429),(1534,5571448188348534546502),(1536,1062978719843836079),(1538,3793251339715486237786613404139551),(1539,927828391099752463),(1540,4464621029224748613657),(1542,927828392173494287),(1544,7932924208287813410846),(1545,684613670324084800),(1547,120410080764061),(1548,644071377401937999),(1553,103366643867802),(1555,8523364137141049614495),(1557,4464580493531110973495),(1558,102816485359770),(1562,8486430115490425069607),(1564,128658296397871),(1565,8523382168583667310797),(1568,35667112144807742734065689),(1569,927828391167139870),(1571,128655343706227),(1575,294663884419202946561789394975),(1579,98967590600800),(1581,1035927977906790439),(1584,391843957598109727),(1585,292766964819157017),(1588,70730203781850436070662176),(1591,1040432681274695833),(1592,355810761995763743),(1593,15436537968),(1595,119859250684000),(1597,963853889651212320),(1600,4464621008333423632416),(1602,100615985537057),(1606,2373324208112046637570627813646370),(1608,1058442131310518414),(1609,15435948096),(1611,127008761110703),(1612,1035941171509780551),(1614,113259361976353),(1616,824254950418817166),(1617,119859250684024),(1620,55011733111627424404602905),(1628,837722862441324602),(1629,13825335343),(1631,8670956116771672571968),(1632,53332488618016),(1636,711652308370792478),(1641,436884901741330463),(1643,8043618185727237677083),(1644,66498483964537087903039633),(1645,128653464518689),(1646,8117382631936224346265),(1648,69519949783159397037760543),(1653,67078129041467),(1654,70126220681052069856403487),(1656,544971292731113504),(1658,107295856132375647535620130),(1660,927841584031473721),(1664,292766964349526048),(1666,819738700904136727),(1669,113811198836895),(1671,4169401060405050613791),(1672,102262836715584),(1675,126456051982451),(1680,1053955574985613390),(1682,119858982215770),(1683,128655343706232),(1684,1053944577990287390),(1685,128657491189880),(1686,1053944579600900150),(1690,981886983952359454),(1691,102266796171322),(1692,119861129699418),(1694,83570400698401),(1699,981886983549706264),(1701,12214788208),(1703,981886985562972214),(1708,927825092632322126),(1709,128656685785152),(1711,837753100084912186),(1713,1035894442332856384),(1715,10604478497),(1716,117658214129692),(1717,14362271856),(1721,8670987648569691291822),(1722,128655343706224),(1724,119857371365409),(1725,1053968769125146726),(1727,126456320417850),(1731,299617459219596615550576746528),(1732,7986897008),(1737,968390482211307670),(1746,120408805474463),(1747,15436013632),(1748,837748703783444496),(1750,837753101829955608),(1753,981886983012835344),(1756,102815075917981),(1760,126457662529632),(1763,15435948128),(1767,102262836715632),(1768,14362214489),(1769,102262836756595),(1773,128655343706208),(1777,118210050850999),(1779,15436021871),(1780,549504033107746863),(1791,549504033309073455),(1792,1035946124346056878),(1793,1058466323519627465),(1795,119311038160928),(1796,102815008759953),(1797,15436537920),(1798,116010759012502),(1799,4243043903368260198426),(1813,113261912113209),(1817,121502545149984),(1822,851247953900666912),(1830,481935193277063182),(1832,981886980864598043),(1838,549502383840256055),(1839,544988887400505376),(1840,4353823459647710224415),(1843,4464621025927757422624),(1844,4169459615996366561327),(1847,8596727727235715833911)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568065 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26e007854f0005 0xb4005840d0739 0x1d4404d88931c56 0x126402a87550e8e) (w 0x26aa02ac003001e 0x5bc44d8e0d00e2 0x381c441407189e2 0x106a04dc34d060e)) (q (w 0x1eac04d860700e2 0x1540d380030f0a 0x69c5e5803082e3 0x1c400681710ab2) (w 0x2a038c00300aa 0xeb41e441719076 0xcbc34480d7089e 0x2c7422884a90016))) (q (q (w 0x1c5c37e87850416 0x2a0cec34d1ba6 0x114425481b19cbe 0x5c20e3c81d069a) (w 0x1bbc4518b1d0952 0x1c40ce81c70e12 0x1c60018055069a 0x1c41e389dd1355)) (q (w 0x1c6a02ac00300aa 0x34442a44071884e 0x15438d872b0a0e 0x676096800a82e3) (w 0x1c8432e800305aa 0x20720b8c17100aa 0x2c0e8c40d1c66 0x1c840e3872e83bb)))) (q (q (q (w 0x15602a800302e2 0x5c624c89dd0ecd 0x1caa0e3c26b0a01 0x5c05341e987fa) (w 0x40c1a982030252 0xe9c1c340a780aa 0x118458e41ed861a 0x29c0f7c34d03da)) (q (w 0x1544278d670006 0x119c6b340a78206 0x40c6b380031012 0x29e05381f780aa) (w 0x2c2ae81e90e35 0x80c053872f002e 0xc0f780550206 0x40c02a884f1ace))) (q (q (w 0x29e233880880ab 0x1c5a02ac05503ed 0xebc3d541e987ae 0x14ec38b41ef9cbe) (w 0x7e60f881be83ef 0x83625184a512ad 0x40c112c3f91acd 0xd4c28680170c0e)) (q (w 0x154081800f19b6 0x1cfc6ad8152801f 0x3e02a828d001e 0xc14686cb0aa5) (w 0x15414682df00aa 0x2243894233801e 0x127c64b89148113 0x96e41d86f68483))))) (q (q (q (q (w 0x9ac12d85030035 0x2d7c590800b0f06 0x127c119824116d2 0x3e001800f00aa) (w 0x30ea119c50308fd 0x1caa120c441071e 0x3c39787290466 0xf0458f400f80aa)) (q (w 0x96e05386888467 0x3c00187ab03ee 0x18a20fbc10306de 0xac463186690422) (w 0x210c37e87170d12 0xa2455282328513 0xff43aa87851086 0x3c00187550f56))) (q (q (w 0x154693810306de 0x904334423383ee 0xc1c20380e50ffa 0x96c37e81531086) (w 0x1e140fb82330f06 0x154081836f1a4e 0x54a0fbc003001e 0x2d4c16342339a42)) (q (w 0x157420681531a42 0x1543a781910016 0xd52120c1f7001e 0x1d3c1208ddb0322) (w 0x194a0c8c00f00aa 0xd4c09488a50a1a 0x40c0c8801719b6 0xcb4341419180aa)))) (q (q (q (w 0x81c04282488483 0x96e1de81b30dce 0x96a0e3c08f038d 0x96e195855f04d6) (w 0x2c42181c707d9 0x7dc007800304b6 0x64602a874f0322 0xc36583770015)) (q (w 0xa4129425b834e 0x10340188503063a 0x2c2ae81a704b6 0xc00781910d96) (w 0x12cc3c0425383ee 0x154129877f04b7 0x1b2c005855d034e 0x94e0fb80030322))) (q (q (w 0x94c3ba831b1acd 0x94e001800f0206 0xa26421855f0655 0xc1c2038b4709f5) (w 0xa2402a829e8523 0x7dc001800f04a6 0x16a4240801a853f 0xa44005829f038e)) (q (w 0x7dc12982890322 0x1540ab8003001e 0x3c0fb82530512 0x163412d41578006) (w 0x55c1078cdb0252 0x1540fb82530512 0x55e0818003001e 0x4b422383c10015)))))) (q (q (q (q (q (w 0x1c84001800f0cba 0x1c6c02a87290a1e 0x55c098810312c2 0x4b60e2800a801f) (w 0x6a4397800f002e 0x55c39481310a1e 0x1b2c096400f80aa 0xc098850f001e)) (q (w 0x15439481a90e5e 0x154102400382ae 0xe0ab800311aa 0xa52007c1a902a5) (w 0x334135821303ce 0x55e55681e8825b 0x17120c8c0130006 0x3834446816104c2))) (q (q (w 0xc2c141c592ca 0x82c09641c78026 0x14440ad87cb0026 0x71c6f38dc70162) (w 0x54a096c0030322 0x71e47d81919ba6 0xcc4371887d0171 0xe540f480190ce2)) (q (w 0x1abc38581c70e06 0x137a05cc0030e26 0x9c291862f071e 0x35cc1a684ed09ea) (w 0x1c4c38784cb0172 0xc09681c7093a 0x11cc20a81b68173 0x8341ca8b5308ca)))) (q (q (q (w 0x23ec2e480b8836f 0x245c0a940b98006 0x2e600188fb0172 0x2c741e181db08d9) (w 0xc7424087dd0016 0x1444135801b0a0a 0x379c2d488fb0162 0x1edc1a6849d146a)) (q (w 0xc09680b91b8e 0x2e656d85b28037 0x6e00188fb0036 0x2ea096cde702a5) (w 0x6e41ae41c791f6 0x9d416d89db0a52 0x160a0dcc4cb04e6 0x76e00d80031a22))) (q (q (w 0x324a0f4cc9302a5 0x6e00d81db0006 0x1dba0edc0030ccd 0x76c06687770bb2) (w 0x16ec2f741f78006 0x314060868908ce 0xf04477890c840b 0x54c06087cd0ab6)) (q (w 0x40c0fb81db040a 0x1c0a0fbc01b0006 0x1f02102c1a71a1e 0x3ae07584ab0846) (w 0x5403d8cd90e19 0x3ac66e80fd02be 0x1a4c3278db30286 0x814371887d000e))))) (q (q (q (q (w 0x38c2d380c10036 0x10cc72886af0e16 0x7dc65180c70e0e 0x1c1c2198ca30362) (w 0xfda00ac70903ee 0x335a063c0030162 0xa2c65180c7015e 0x180200ac1f7002a)) (q (w 0x1c0c3898005007a 0x126c26d859f0bae 0x1c2433880c3005a 0xf043b288ef067e) (w 0x1635780c10856 0x1c0c3898e670e11 0x1c5c002800b034e 0xc00d81f7002a))) (q (q (w 0x132c6158708807b 0x2c01e86e30e26 0xc38b870f000a 0x160fb80150036) (w 0xc01ec0b117b9 0x27fa063c1f70187 0x2f343aa40e395ce 0x1bf41a680eb811e)) (q (w 0x3f62d387a11a4e 0x1bda0a1c40d05a1 0x50e0a1834d015e 0x3f40a188850ddd) (w 0x11342dd83ad0016 0x31c071846711de 0x142c680c50516 0x40c06081f7002a)))) (q (q (q (w 0x2a002c01b0006 0x193c0e180158306 0x1b8c383870b153a 0x1c3c38b8713007a) (w 0x39400340c597ba 0x1abc385864f1abe 0x238417d40078e2e 0x1f4402285510d16)) (q (w 0x4046d980f711ca 0x1c5c3858007002a 0x264a003c6e30e0e 0x1c38440158c2e) (w 0xf443e8713018a 0xc0ed801b1afe 0xc3368328800f 0x156c058877c807b))) (q (q (w 0xca401e800302a6 0x85457d403d8006 0xab46468812808b 0x1604057857d07a2) (w 0x328c2d382131446 0x28ac2c7876b0d6e 0xc2708ae11a9e 0x1e00d8007007a)) (q (w 0x169c12582870491 0x31e1a584ae818b 0x1a22061c0c30079 0xf044b240e381ce) (w 0x101c228899c81cb 0x1102073cb5308ca 0x39c3c240c7818e 0x39c38940f78f56))))))) (q (q (q (q (q (q (w 0x39404280c50e12 0x3dc195826b06e6 0xbfc1ca837881cb 0x18441e5878503de) (w 0x1eac37e83031cc2 0x10ac00187970f42 0x30c01e85a7000e 0xe2425e40f786e6)) (q (w 0x2407b8bdd081a 0xc1b980e50016 0x6c00380c3007a 0x119c07140e589b6) (w 0x1e14361879708a2 0x38e38b8755103a 0x22544e480c70ca9 0x1c0c0628085010e))) (q (q (w 0xf0419584f904d6 0x38ac00480c4818f 0x2600d86e90e06 0x2bc109823114bd) (w 0x21f438985911386 0x3de38586af0dc6 0x3f640e84511625 0x3dc07e826b0189)) (q (w 0x136c215801b0006 0x31404780fc818b 0x38c063800b0012 0x30c01e800501ca) (w 0x1cb2002c01b000e 0x34b4016820704d6 0x1424d8d270366 0xc003803d0186)))) (q (q (q (w 0xc55640058036 0x2c46e34007800a 0x20cc28288f08013 0x297c28d80148187) (w 0x16bc3c386bb0f3a 0x542828172802b 0x92c156826b0426 0x379c288826b019a)) (q (w 0x1c00280030036 0xc002800902b6 0x2c0e88dc6800f 0x379c3db8adb09f2) (w 0x6c0038003000a 0x11044dc82fa800b 0x369c56781e8800f 0x2a004c003000a))) (q (q (w 0x1cac32e817701ce 0x24397801b0e36 0x16fa00ac0050e42 0x1b241a683dd08be) (w 0xeac40e40c587ce 0xd341a780c50d16 0x1400d801507ce 0x3a004c0090006)) (q (w 0x146d38009021a 0x5c2f740058006 0x1408183830006 0x4a45ee803c8013) (w 0x4a46e38003000a 0x1c9a007c0050006 0x147200ac71b0712 0x1cac32e8015020a))))) (q (q (q (q (w 0x1c84001871b08de 0x5c005800f0e5e 0x1a2c1a74015800a 0x80c0d483e7018a) (w 0x213c0048015007a 0x3c00280030206 0x16001800f1926 0x1c0a004c1fb0425)) (q (w 0x99c004400f9972 0x3244650815e8013 0x6e4ee844a802b 0x100420183b5061d) (w 0x3160e8828c807b 0x31e3a385070f01 0xf2066c11d0e05 0x2a2c36b403d8882))) (q (q (w 0x1bc036854681c7 0x3de6e88b8681cb 0x280408f80690669 0xc3470181ed1356) (w 0xd3408c846101ae 0x141c3aa406989e2 0x1dc3bf40d78f56 0x416284816880ef)) (q (w 0xc2c2208af5000d 0x1e51b856f05f6 0x1f2a086c51102a5 0x158c0fa411d9a16) (w 0x8341bc41438042 0x10241ca84650606 0x357c541415b8816 0x5de1e187d282d3)))) (q (q (q (w 0x56e073815b0015 0xc9a0c1c27b0cb5 0xc1c3ee41b1846e 0x29c438b41db880e) (w 0x76c53c41f58c9e 0x7de64c87d483b7 0x1320d2c1a50019 0x724024404d8392)) (q (w 0x77e0ef800c8093 0x320f1c1e30019 0x5bc00641e583ca 0x7ee0e487ca82df) (w 0x32020c0410019 0x5ac0064047808e 0x806100800c82d7 0x32101c1c91229))) (q (q (w 0x7244e742059332 0x8560e48994841f 0x32118cb7f0019 0x26dc00642539782) (w 0x99e307800c84b7 0x3213ac8d10019 0x22c4006428b984e 0xa7e0e48e00852b)) (q (w 0x35ca153c1c913cd 0x72431042ad8392 0xace0e482cc855f 0x32136c26d0019) (w 0x2db400642bd8bc6 0xb1e5a5800c8587 0x32166ca4b0019 0x7cc00642d590e6)))))) (q (q (q (q (q (w 0xb66600800c83e7 0x3216dca670019 0x25b400642e1927e 0xb9651e800c85c7) (w 0x3202fc05f0019 0x231c00642e798de 0xbb6311800c85d3 0x104a177c9ed0019)) (q (w 0x8bc00642f58392 0x5d60ba800c845f 0x32092c1250019 0x125400642ff8d8a) (w 0xc16379800c8603 0x32077c0ef0019 0x72427243098a7a 0xb16162800c8617))) (q (q (w 0x2ca186c8f70019 0x42c00640b38392 0x5760ae800c8217 0x3209bc1c9026d) (w 0x342c00641d783ae 0x8a6114800c861f 0xbda03cc0790019 0x5400641c98392)) (q (w 0x6860d0800c802b 0x320ccc1990019 0x5c005400d828e 0xbde3e382ac828f) (w 0xc5606e8bfd0221 0xbc6042816105e1 0x2a18cc5050905 0x119c335431b9856)))) (q (q (q (w 0x1a5c057899d0562 0x2194203840d028e 0x1a9418c83a11a6a 0x1aa434d868f090e) (w 0x1442b86910d42 0x166427643198486 0x7a2190c49d069a 0x55a0f4c013090e)) (q (w 0x141400841578026 0x14ca193c48702a6 0x9d409e80c10186 0x2c3ee809910de) (w 0xc9c3ce8481063a 0x54c0fd8dc7008e 0x4c18c848702ae 0x4741f740c384d6))) (q (q (w 0x121c0f480c30232 0xc3a061c3190642 0x30c096411d827a 0x30e24383210026) (w 0x4b63db84870be1 0x36a40a080dd04d9 0x2a745f181011b5a 0xe84009801915aa)) (q (w 0x121c384870f0e26 0x121c2e4812d04d6 0x64406187b70632 0x6624380c30f6e) (w 0x772061c2db0c5d 0x357c0fa412d89f2 0x18bc18d870905b6 0x1bfc38484870202))))) (q (q (q (q (w 0x1c5c265824310fa 0xc3a0a0c3190e1e 0xc640a081578232 0x21f45f186fe8283) (w 0x30ac0a341918486 0x1bfc26581410322 0x1c2438787130e2e 0x54c0968ace8283)) (q (w 0xd341f385be8323 0x64400b8153159e 0x121c39787211926 0x250c00541918032) (w 0x9ac18e8481080e 0xa422f827483d3 0x1dca0fac4db013e 0x2c0e884e11202))) (q (q (w 0x121c0a9858f03ea 0xc640c881410032 0x42190c4870c76 0xc842d48dc703d2) (w 0xc640c88019090e 0x19d2008c31902ae 0x4b4409415783f6 0x64400c81571902)) (q (w 0x440c883650022 0x24e44338680825b 0x219c2704157869a 0x24e20abc26b02ae) (w 0x55c4098963069a 0x51c243840d032a 0x54c17b8c7682af 0x1df43c081070fb6)))) (q (q (q (w 0x440fd812d02ae 0x64418c84870486 0x328c0fa82548023 0x642438153008e) (w 0x4b60088de70632 0x24e434482b11a01 0x7c40a98ca3069a 0x48c32b41578f56)) (q (w 0x2ad450c81390086 0x1e146f3812d02ae 0x121c0a081910022 0xf9c55d40118632) (w 0x2a740a98651159e 0x121c39387210e56 0x112418d412d8f6e 0x3741e388368283))) (q (q (w 0xbc020807910a6 0x9ac26581010282 0x64073875e80f3 0x1e4008874d072a) (w 0x4400c812d0f6e 0xb946d940798632 0x184c6a381010122 0x121c0f4807909c2)) (q (w 0x64008812d04d6 0x60c3ac40798632 0x121c03c863a825b 0xc6400e80110f6e) (w 0x54c18a8ace80f3 0x1edc390846f081a 0x5060a380170232 0x2444f282e5157d)))))))) (q (q (q (q (q (q (q (w 0x46409c86570b6a 0x4441728a5282af 0x1d1c181812d0122 0x51c0a081570efa) (w 0x121c03c8119002e 0x31ea03cc3190022 0x20dc0178abb01ce 0x1d541ca89a9078e)) (q (w 0x163c65187ab0f0a 0x6400887b702a6 0x1e438b84870632 0x195c5248ca28283) (w 0x286409c81530082 0x1cbc3c28141156a 0x1edc18c848700f2 0x39c49640798022))) (q (q (w 0x197438d8153159e 0x1edc24387210e56 0x745f1807881cf 0x64073826b0632) (w 0x11bc28c40e78022 0x2e920a0c7270e56 0x13820abc7b7090e 0x720c1c681014e)) (q (w 0xc640ab81831202 0x39c00b81470282 0x50600c801100f2 0x1e043a387db0525) (w 0x39c0a381410efa 0x2d4a073c0790022 0x328c2c7814182b6 0x1edc26d82430692)))) (q (q (q (w 0x1eac3d087550e2e 0x195c017812282af 0x2ad450c813912e6 0x1e841ca8157028e) (w 0x1cbc3c287550f56 0xc64008807901ce 0x37436440118032 0x1e60da812e8033)) (q (w 0x204a019c46f0065 0x7dc3ce40e797c6 0x55e067815c8247 0x1bfc56a813b0c5e) (w 0x64009413b8e12 0x1bfc3478089008e 0x1034253408980aa 0x620adc6a90d36))) (q (q (w 0x12a4005815b008e 0x1a6a00cc34d163a 0x27c1824183894e 0x60e18384070306) (w 0x1944682807d1601 0x10345f28485023a 0x90c39787210e3e 0x11d43bb407d808e)) (q (w 0x33c40182748323 0x6d6121811d1676 0x1a220c8c1910ed1 0xec42fc8a850902) (w 0x64600585890322 0x64433e82271c1d 0x2c0ad807d036a 0x8dc04485890032))))) (q (q (q (q (w 0x60c121801100aa 0x8dc12180890b12 0x30a00cc01100aa 0x5540b484e30772) (w 0x3c38986ff0e2e 0x112a03ec0cd0e12 0x223c6d6800b03c2 0x10406e80cb047e)) (q (w 0x4c10981fd1b52 0x21f4389868f00fa 0x1f602a87090dfe 0x162400880550361) (w 0x1c6c0e9871e8113 0x4f45d440c38e56 0x22411f8132819b 0x8dc00c824300fa))) (q (q (w 0x1f82099c01100aa 0x122c0638d590a0e 0x31c0128853019a 0x4f456c805a827b) (w 0x8fc06181330a5e 0x8dc00c807d0112 0x226121801100aa 0x1c843958e670e35)) (q (w 0x1f2099c72f0187 0x8dc12180190b92 0x7209ec01100aa 0x4f406380d70902) (w 0x1624005813302b6 0x15411b801900fa 0x6604482430022 0x792034c0691039)))) (q (q (q (w 0x1f61058ab3051e 0x6240298663016d 0x8a2029c07b19ba 0x3045d683a70956) (w 0x51c08c825100a6 0x78a029c07b06c6 0x1f415580531566 0x51c1d88363010a)) (q (w 0x22b40348699170e 0x359c34d840d02a6 0x51c11b884f0eea 0x90c35489750032) (w 0x4402a891f0d1e 0x172c05480c680a7 0x464029830f0276 0x247c5e540198032))) (q (q (w 0x1c4a029c2370d4a 0x1a638b86ff1902 0x2f2c395407d8032 0x15400c82370b12) (w 0x3972044c07d0022 0x9ac2c482130b62 0x4ee044807d0032 0x22409d8dff0f55)) (q (w 0x640088055046e 0xfe203ec07d0b12 0x8dc3898ad50a12 0x1f400c801100aa) (w 0x2a60548bea8113 0x14c11b80890b92 0x1f400880550032 0x2b403a88708033)))))) (q (q (q (q (q (w 0xb3417f816b02be 0x1540e081cb0932 0x1a4029c0190022 0x1264156841e80d3) (w 0x72c00582370266 0x6402a81c100a6 0xbf41df407d8022 0x2b6042808987e6)) (q (w 0x54c2f282870495 0x28d417d8aaf02c2 0x15424c823702e2 0x9ac03480110032) (w 0x39c0a9406980fa 0x8dc03e826b00d2 0x1a6008805500a6 0x1f602a80ab0381))) (q (q (w 0x39e397836900a5 0x328c0e481bf1c55 0x1e140f880e7174a 0x1c5c39786c30f56) (w 0x15411b84b100d2 0x4400c805300fa 0x111408740698486 0x126400d821500de)) (q (w 0x7241f3865d085a 0x14c08c80550382 0x1c8420680190022 0x83a00dc069028e) (w 0x126419d8953030e 0x1cbc00d841e81cf 0x14c03e8055046e 0x57a00dc0190022)))) (q (q (q (w 0x2dc13e410f830a 0x90c05680b7817a 0x2b47378952815b 0x126409c840d09b2) (w 0x90c07381470232 0x58430c80b6815b 0x1a408c8055046e 0x4400c805301ce)) (q (w 0x24405e413b8486 0x70409d82cf017b 0x39c034811900aa 0x4400c80530932) (w 0x29c63b413b8486 0x2b409d8ae902a6 0x1f402a823704d6 0x1a400b80e300a6))) (q (q (w 0x1f600d80190022 0x136409d82610179 0x6c03e87850272 0x46402a81c101c6) (w 0x14c0738069002e 0x4612180110032 0x9d200cc3b110bd 0x13d4292401b81ba)) (q (w 0x4462384ba80a7 0x311c2b280ba80ab 0x15940dd40698022 0x1dfa03ec011188e) (w 0x74056c5030902 0xc4748783188e 0x1d3c24f8b5f0016 0x15403e80690022))))) (q (q (q (q (w 0x46403c84788007 0x23a203cc04100d3 0xbc433c407d800a 0x82c03e8047022a) (w 0x51c02a874f1642 0xe00880030232 0x15639585030e51 0x258c69e811d01e1)) (q (w 0x1d3c03b85030f02 0x1ec07d407d80aa 0x80c0a9407b88ce 0x15946238003017b) (w 0x4429840038022 0x132c016831a81e3 0x1bfc0018d7b0936 0x1c443e18d270e26))) (q (q (w 0x214266402d8022 0x4469380030dce 0x1a3c036801a81f7 0x3ec3828a6f000a) (w 0x6cc3e1887d005a 0x1c44121870901e2 0x90c69b87130022 0xb40f88b64805b)) (q (w 0xd6a016c6ff0e26 0x2b540a98011014e 0x4459080030e12 0xb601681470ad6) (w 0x4456d80050b99 0x15c4069815c81e3 0x40431f824b0562 0x34a4135807717c6)))) (q (q (q (w 0x349c6ba858d11ca 0xb400880f10352 0x442c340d3800a 0x6ea078c005046e) (w 0x3ee00282370022 0x18e4312841d0639 0x18e2012c0cd004a 0x94005848102ae)) (q (w 0x33c419681fd00b6 0x15dc3d3402584d6 0x9dc3bf4025804a 0x1d3c3c1850304d6) (w 0xb400880fb004a 0x3c40698005046e 0x1411b8011017a 0x34e00e86a4804b))) (q (q (w 0x12ca012c025000a 0x9403b8005046e 0x9600280d30022 0xb42c680a70481) (w 0x440d4826b11ca 0x349c2c680770006 0xe0168011004a 0x432008c3ff0f4d)) (q (w 0xd434640258006 0x33aa016c0050006 0x1df43c28dc70ab6 0x25440d380b10e12) (w 0x92078c003005a 0x9600188451a5a 0x1e143bf855b0bf5 0x2c438487810efa))))))) (q (q (q (q (q (q (w 0xb9c6644025804a 0x247c169827704c2 0x1a9435486910d36 0x3c400280030d1a) (w 0x406001895081f7 0x11c080809d0479 0xb7a07dc0f101f6 0x311c24f80ed16d2)) (q (w 0x3ee078800301f6 0x3ce07989510381 0x22a413b82610569 0x1aa4348869b1336) (w 0x3cc34686a51a52 0xc00280f101f6 0x3cc085810101e7 0x6a079c0f101f6))) (q (q (w 0x20bc00a401b813a 0x3ee427877506c6 0x3ec080c0790c39 0xc07983db0232) (w 0x9e41734025804a 0x213c3ba8363002a 0x213a00ac1190202 0xc1ed8015001a)) (q (w 0x3403c8678801b 0xf6c012816f002a 0xe32006c00301e6 0x2fd43c04015862e) (w 0xb4c6ff86a4804b 0xc006868d034e 0x3ce00286a90d22 0x54c2ac89cd1151)))) (q (q (q (w 0x143c34681a70d52 0xc00680f30d46 0x26ec6ff40f3800a 0xc4a07dc0030dca) (w 0x142400180fb0392 0xc2c42140fb801a 0xc37c80fb0286 0x54a07dc0f1001a)) (q (w 0x69c079800d0156 0xa43d8410181f6 0x3c4014c4db0932 0x10c20382c8821b) (w 0x181c3c282eb060e 0x4340808d890ab2 0x3ee07980f101f6 0x406001895101e5))) (q (q (w 0x3ec006820308fd 0x69c07d800d0022 0x2d7c30340118202 0x3c407d849f0022) (w 0x3ec05e800c8023 0x18d2086c101034e 0x1e6c51f8d6903b2 0x27ec0b6843a822b)) (q (w 0x45411087a5078e 0x45639789cd013a 0xfac0ed8b111281 0x7c408a8d390962) (w 0x1574006872f0f56 0x273408688a70016 0x3cc07d81010022 0x216431a411d81e2))))) (q (q (q (q (w 0x1aac6b480cf1662 0x7c408a8d39023a 0x1cbc45388a50f56 0x2734005855d001a) (w 0x3c407981010022 0x2b52006c0fb021a 0xc1ed84b91622 0x2ba404b88268023)) (q (w 0x4645fc8119025e 0xc079800d07b6 0x3c62de8726801b 0x11b402b81ed0091) (w 0x2c202bc34d163a 0x93c1ca800b0046 0x1a3434a86a50d36 0x8e0068003000a))) (q (q (w 0xdf2079c0050d21 0x1aa207dc1d5174e 0x1a6c34a8395024e 0x3cc00286a50203) (w 0x1aa2011c00d0046 0x4c407840f394ee 0x1cac3728d1108ba 0xb6c32640f18006)) (q (w 0xd1c013841d0c5a 0x1be452d86fd07da 0x3c4011800d0006 0x101c5a98198804f) (w 0x8fc200801d0026 0x2c4051816f1c1a 0x9c2a9810d801a 0xeda08ac02301e2)))) (q (q (q (w 0x43400681150b42 0x43601180f1004e 0x16a43db85070331 0x9c078800d021a) (w 0x8a013c023003a 0xb92078c00312a2 0x7143be410d812e 0x45600186ef001a)) (q (w 0x8f4130804103fd 0x28c3c281150516 0x10639080030dde 0x4344738a2f0cb5) (w 0x1e143fb87db0c72 0x2c48b8554822b 0x9c3c080c70082 0x17c2013c023001a))) (q (q (w 0x10600680271976 0x1f1208ec0271bfe 0x3c5f18b530af2 0x4746e98589176e) (w 0x34013804103e2 0x1c5c36181f8801f 0x242c2ac873f0ac2 0x3e0068027001e)) (q (w 0x293a020c00d0679 0x36240a9411d8422 0x32ec0078dcf024f 0x19f2007c00d004e) (w 0x15643c2413193fa 0x245c0068cbb02a6 0x1192007c027001e 0x2c40784027890a)))))) (q (q (q (q (q (w 0x3c408580228277 0x4f6007813b01e3 0x1b945a984070fc9 0x50e00680030e36) (w 0xc5128a1b0df9 0x1020aac00d1976 0x1d5450d88531072 0x5540f8800d1976)) (q (w 0x3c011813d0286 0x55636181be8083 0x1041ca8a1b0e2e 0x32ec007814303e2) (w 0x4ec258800d027a 0x3432e819d0083 0x1ba444f8b528287 0x104006800302af))) (q (q (w 0x5a6006823282bb 0x5c6006817d0bfd 0x32ec007874302d2 0xe540b24169801a) (w 0x1040a1815d02d2 0x5520b2c13d0276 0x12c41ca81f1178a 0x50c0ae81690016)) (q (w 0x59409e813b0082 0x10400e80228083 0x1df42ec87848083 0x340638bdd0277) (w 0x3c07840c78082 0x20e409840f1818e 0x64c3bf819b05ea 0x4c63c081f10146)))) (q (q (q (w 0x3c40208ddb0179 0x1e040b88720827b 0x229409e80030dde 0x1c8406380f10262) (w 0x10400186ef0e12 0x3e0068023001e 0x3445682250381 0x34a41bb4023801e)) (q (w 0x3400288ad0d52 0x22a4011800f028e 0xb4002800f002e 0x4ec06e8c768047) (w 0x46405882a704da 0xc00783db0046 0x1b6a016c00d0f6e 0x11e431e88531832))) (q (q (w 0x51c08c800d193a 0xb4001800f07b6 0x33c574402d8046 0x464086826d0083) (w 0x1c7c24288e2818f 0x5840ea81f10e42 0xbc0598a7d1b4a 0x46453086db0182)) (q (w 0x442c4800307b6 0x3c0a3800d1976 0x277424680768167 0xbc53e81610166) (w 0x32ec5748a610db6 0x20e40068011018e 0xf6c011802d0232 0x57a006c003001e))))) (q (q (q (q (w 0x2fe4097401182da 0xc00783db0232 0x14069800d0046 0x1c6a002c2850007) (w 0x1cbc3908d6312ae 0x13cc27a834d0e56 0xc0d2849d05b2 0x7940a787ee801b)) (q (w 0x1c9c1f385f30996 0x10ac2eb872b0e5e 0xc42281a509b6 0x382c0068329000a) (w 0x15e4565837e801b 0x1164293831f02fe 0x1194052820d08b6 0xe544ab87b516a6))) (q (q (w 0x38ac59d88a315ce 0xd34001836d134e 0xb6427a84f3067e 0x69424e8b631ace) (w 0x492007c003001a 0xc0d284f903ba 0x8c0a08e2a8047 0x359c1b689a71146)) (q (w 0x69426d842b16c6 0x9ac1b640238006 0x8c6b386f50f42 0x3c00681a516c6) (w 0xd343f6400d8006 0x269c1b6400f8006 0xb1400640238006 0x1274007400d8006)))) (q (q (q (w 0xb6001834d0752 0x3601687b70019 0x2e2016c2ed0005 0x13a45a140779a2e) (w 0x305c2d5846711de 0x29600180d90582 0xa059c2170005 0x68c00140b98576)) (q (w 0x33e0d28002818f 0xa069c2230005 0x36400140dd81c2 0x37e06f800281b3) (w 0xa070c29d0005 0x34400140f18532 0x36e06d800281a3 0xa06ac0d50005))) (q (q (w 0xa94001410d8542 0x4c61518002825f 0xa09dc2c10005 0x140a5413d8552) (w 0x3e607c80028283 0xa0a1c21d0005 0xa6c001414b857e 0x57645b800282ab)) (q (w 0xa0b2c7930005 0x168c0014169931e 0x5f6002887482e3 0xa0bfcba10005) (w 0x99c001418384b6 0x6465b180028313 0xa0c9cb230005 0x20fc0014199926a))))))))) (q (q (q (q (q (q (q (q (w 0x67642080028337 0xa00fc005003d 0xa5400141a3985a 0x6a646c8002834b) (w 0xa0d8c8190005 0xa7c00141b58a96 0x6fe6f180028377 0xa0e2ce090005)) (q (w 0x308c00141c9921e 0x74e3f880028397 0xa0ecc2af0005 0xaf400141db8566) (w 0x786161800283bb 0x233a0f1c2c70005 0x7cc0014005800a 0x7a616c800283cb))) (q (q (w 0xa0f6c9550005 0xdb4001418b8316 0x17602e800283e7 0xa0fac5ab0005) (w 0x274400141f79246 0x7f6171800283f3 0xa105c2390005 0x3014001420d86be)) (q (w 0x8465318002841f 0xa02fc05f0005 0xba400142158c36 0x8764f78002842f) (w 0xa111c3990005 0x6ac00142258766 0x89e11780028357 0xa114cb570005)))) (q (q (q (w 0x494001417582ea 0x8be6dc8002824b 0xa119c9a50005 0x17dc00142198432) (w 0x5460a880028473 0xa041c0830005 0xc2400140ef81de 0xae0158002847b)) (q (w 0xa11fc6470005 0xdc40014241861a 0x48609080028497 0xa0ebc1d70005) (w 0x8140af4003843e 0x87e42280ba840b 0x93e0068223001a 0x17ba0e3c429038d))) (q (q (w 0x2b6c0e382210cb2 0x3412784290936 0x1aa407587a0801b 0x2c168889f081a) (w 0x7cc39040eb908a 0x166c0f441c79146 0x93e24e81e983c2 0x93c56d884507dd)) (q (w 0x24ac10f424f801a 0x8e46b3421f819e 0x87e006821e8473 0xca2127c24f02e2) (w 0x8c39542518f6e 0x7ce13581f28047 0x49419485111926 0x34c0864255843e))))) (q (q (q (q (w 0x211412a80ba84b7 0x136c069858a8177 0x3412780bb0026 0x96c07881b284ab) (w 0x3405d801304aa 0x93c0e4821f049e 0x211400683ee8177 0x942078c0bb0f6e)) (q (w 0x121435e41c98176 0x774155813b015e 0x2d6c10d810c843f 0x19cc0c581a103ee) (w 0x11920d0c0cf005e 0x1ba40d0837b0862 0x1edc10f8a250dda 0x7cc34841a18306))) (q (q (w 0x68601181a10d1a 0x23c192845306fd 0x93425b8cc10916 0x27cc0868361040e) (w 0xe540b081f703ce 0x1ddc0c4818b03fa 0x1e8437e872f0eaa 0x6843cb86a902ea)) (q (w 0x33c3db88450046 0x340e48183091e 0x3430680f10176 0x8e05d87b7108a) (w 0x1034181861100bd 0xdbc3428353109e 0x2ec01183db028e 0xca40e388288047)))) (q (q (q (w 0x8e0118dc7001a 0x8c02fc0d51acd 0xce434c4023849e 0x3c624e81828177) (w 0x343b48dc70701 0x43601188fb0162 0x66c1b981f70305 0x33c086805d042e)) (q (w 0x872006c023001a 0x8c006849b021a 0x57c0a581a4801b 0x1dc06f81e88047) (w 0x90203bc00d093a 0x52078c0f1008e 0x17ba00ac0ef008e 0x3c400a84a10026))) (q (q (w 0x11e006807701de 0xb424d80e504e9 0x1de006804701be 0x2c0f784510369) (w 0x11c006807701de 0x7fc065812c81cb 0x228c3a383030f02 0x1bbc3be87850e42)) (q (w 0x3bc005807701ca 0xb544c34077801a 0x37c01680770232 0xb203bc047001a) (w 0xb6023800d01b6 0x560068077002a 0x5425080ef0bdd 0x54200ac00d005a)))))) (q (q (q (q (q (w 0x34ac13580db1c7a 0x11c00a8971140a 0x56006802d00ee 0x1e4089821902f9) (w 0x5600680150232 0x3bc3ac88170229 0x79405887470e42 0x6e00a800d0036)) (q (w 0x1d640be87b904e9 0xdcc02e80b10ed2 0x50c0f1402d81de 0x2a6c2ba84b4808f) (w 0x1dfc10e84910762 0xc0c3b481590936 0x11a03bc7590efa 0x37043a3807702fa))) (q (q (w 0x6c01680b10f0a 0x5400680ef102e 0x6340c381de801b 0x6e019872e802b) (w 0x78c016c9270bbd 0x1e0c05680548067 0x2c0d9803316d2 0x78c24f800d16be)) (q (w 0x11c0fa8d66808f 0x2b407b40398072 0x1e0c2c9877100aa 0x2c0d9803316d2) (w 0xce0f1849f16be 0xe4019807d05bd 0xce0f1800d0366 0x15413584e70261)))) (q (q (q (w 0x210c0a98b690f06 0x6cc2cb8545078a 0xe611c813103c6 0xe2023c0af00a9) (w 0x1d3c01640338066 0x177a016c1e30066 0xe601981e30e9e 0x224c53d8a1f1a49)) (q (w 0x123c01c88431606 0x4c40f185970a86 0x4f40cb8033005a 0x1dc400c8b68805b) (w 0x56c17e84c105be 0xa3449384c7155e 0x33c24f8b5f0016 0x2cc0af816b00ea))) (q (q (w 0x13ac00680f9005a 0x66067828d124e 0xd8c019c0b5023d 0xb8418082cf0676) (w 0x2cc036815f02d6 0x127c07c800d00ce 0x642758119019e 0xb40678927051a)) (q (w 0xae200cc02d01a6 0x56c0a280b510d6 0x28a401cc00b124e 0x79c100804b0d0e) (w 0x8c1188253002a 0xaac125800d0276 0x19c114807503c2 0x8e016801900da))))) (q (q (q (q (w 0xaac0a9804716d1 0x249c00c8125025e 0x57a023c023051a 0x13aa025c2110452) (w 0x249c011828d008e 0x11e00c804a8047 0x804033806d0065 0x11c1188253002a)) (q (w 0xb400680230232 0x6600c81710032 0x3742011c0851251 0x54c02a826f015a) (w 0xb600589270686 0xa5a019c49f16be 0x6cc019868d11d2 0x3400c80cf01c2))) (q (q (w 0x11e47480ba8067 0x6cc49380330989 0xce00c80cf01c2 0x2c262802d02b5) (w 0xcc275402d924e 0x33c00c80e10366 0x15419c4033924e 0x16c023811b04ae)) (q (w 0x51c06780dd01aa 0x1e52019c0190066 0x1cc0b988430966 0x3840d980c1168e) (w 0x3401980cf0032 0x13ac39988d6808f 0x1ac0398401080e 0x6407081b30242)))) (q (q (q (w 0x8ec0198047019e 0x33c00c80e10366 0x11e019804703ae 0xcc02381d31acd) (w 0xe2019c01902aa 0x94c00a81e700ca 0x8140af83630462 0x37400982ab0172)) (q (w 0x64035821101aa 0x63c5ca8033001a 0x2e40af816b0462 0xcc00681dd0422) (w 0xe606e8018802b 0x296c06b81f3115d 0xe4009892702a6 0xa340164015802a))) (q (q (w 0x3400a849f16be 0x249c00a828d09d6 0x5402f8018802b 0x1cc2cb8544802b) (w 0x5401980d304b6 0x50c11340158032 0x66076849f019e 0x422016c00d002a)) (q (w 0x5bc0b281ed0b2e 0x3400a802d05de 0x9d40eb8152802b 0x54411185970212) (w 0x3406780f9047a 0xb600a80ef1086 0xb407782110055 0xb40b88015001a))))))) (q (q (q (q (q (q (w 0x64015c01501b6 0x54015810b001a 0x560ca800d801a 0x3aa00ccd170026) (w 0x112c1a683ad0786 0x166c2ce8bdd09da 0x5668b8015093a 0x2f72015c3490019)) (q (w 0x2594005802b03de 0x1f644d5816908a2 0x54098807500da 0x11bc4ac8690802b) (w 0x345c0ca402b8016 0x5400c402d801a 0x14200ac00d0b72 0x268c00f40199796))) (q (q (w 0x98c123401f835e 0x4ec03d40338412 0x2c9404682348073 0x1d24359803319e2) (w 0xdc01f89611c56 0x11e5cb86908067 0x4a025c19f07e9 0x5600a802d01ba)) (q (w 0x24165801f01e9 0x33c2004c26303e2 0x1c6c3aa8033039a 0x3200fc03f0aca) (w 0xb62b2828d017a 0xa3449383ff0019 0x32016c02d0dee 0x27e401e403385e6)))) (q (q (q (w 0x1562ca800c80a3 0x345f180590025 0x118c070820e80b3 0x5da02fc01313f2) (w 0x269c4a4805f0882 0x154009800d00b2 0xcc0068aa30aca 0x10445664059805a)) (q (w 0x8243d5857f0afa 0x241c47c8be30a5a 0x2043c2405f8aca 0x7c407a899f035e) (w 0x17c67c89a704d6 0x164005808f029a 0x159400a84b100aa 0x1560068cbb0066))) (q (q (w 0x21c32880dd00a1 0x14846764051810a 0xb5c1cd81610992 0xd6416e40598aca) (w 0x2d4c3008473082a 0x164132872108ca 0x1c8c358800d03d6 0x1c8202cc72f0e56)) (q (w 0xe6c26480fb072a 0x17e00a84bb001a 0x17c4da80950079 0x1644cf819708c6) (w 0xcc25d801300a2 0x1cac38d800d1976 0x5401680550e5e 0xf4061800a807b))))) (q (q (q (q (w 0xcc00f80550e5e 0xe94024401f801a 0xae417c8441035a 0xc1c188802d001a) (w 0x84a01ec01f002a 0x26c024c8a310b6 0x144009801880a3 0xb4006803d0aca)) (q (w 0xf600f8033002a 0x54c00981d10e41 0x3439585090aca 0x2c00f802d0e5e) (w 0x15c009403d807a 0x3400a802d003e 0x7c2b2800d0032 0x50200cc03d0066))) (q (q (w 0x176c2ee81670002 0x5ec13981af0b82 0x31c447c886b133e 0x1be4000c1f10a2a) (w 0x1bc435684db0962 0x3437486fd0dca 0xb4346800d17aa 0x4a00fc019002a)) (q (w 0xb40068bcb01fa 0xc1c00586fd124e 0x640108015003e 0x9fa00ac0190df2) (w 0x1c8400cc00b0786 0xa040a1820d0e36 0x3465d800b07c2 0x860a1820e803f)))) (q (q (q (w 0x345a9840d0e5e 0x1c6c0a1820c805b 0x2940c8403d801a 0xe7c13882dc80a3) (w 0x7bc5e2845b08b2 0x1d5401e80370076 0x3401687490d66 0x2016c05100b6)) (q (w 0x301c39087850ef2 0x3401687470d72 0x7c25884db0486 0x600a8031002a) (w 0x66006803f0031 0x3465d800102a5 0x242c00c87848003 0x42ac85631b12))) (q (q (w 0x6fa000c00d1976 0x6639f8be304c2 0x37fa00fc0130b2a 0x7c006402d9216) (w 0x32ec0938001002a 0x154c0008013001a 0x3465d80010026 0x5b4063815e8003)) (q (w 0x96412f813d0332 0x1a44080800c803f 0x32000c0010d4a 0xde00a80010376) (w 0x1cbc3908e670e39 0x1e1201dc72b0e36 0x840064025804a 0x2b8a010c03b17d2)))))) (q (q (q (q (q (w 0x1e7423e856704ba 0x1d443d587631ba2 0x5400680130042 0x32ec0a980370002) (w 0x401b88ed001a 0x407986a08043 0x3434886a503e2 0x8434d80211886)) (q (w 0x1c6c39f8a2c8003 0xc941414021851a 0x1f141e784f70302 0x2f8c2458cc11cd2) (w 0x1e9c3cb8785072a 0x7c414681530ab2 0xa3465d802d0962 0x3465d80210b06))) (q (q (w 0x32ec0938001051a 0x86000828d001a 0x465d847f0d51 0x1b44000c00d0042) (w 0x643034021802a 0x5400680211b12 0x50c5a3801e8033 0x5410180010142)) (q (w 0x600c800d03f6 0x20b406a813b0395 0x1dcc3c08dd117ca 0x142400a80010062) (w 0xe2000c00d0032 0x4646b3877501b2 0x4ac0a340158002 0x345e584428033)))) (q (q (q (w 0x4c00081470ac6 0x1340894001802a 0x1c6c0138720802b 0x9e09f822e8043) (w 0xfba016cbe10465 0x84395403181be 0xc62b180308043 0xde03a802f0059)) (q (w 0xcfc00286011205 0x740e2806f1302 0x51c2b1800d002a 0x4640888113005e) (w 0x11e2002c0190002 0x51a00ac0430122 0x33460940198062 0x1c84010872f16a6))) (q (q (w 0x1342010c71b0e56 0xc8a018c001013e 0x1340bf403983e2 0xe4099403b838a) (w 0x34000803b003a 0x2c01883ee807b 0x1122018c927007a 0xfbc000809f160a)) (q (w 0x54a01ec031124e 0x2c0188927018a 0xfbc390872f007a 0x2f8c09b403d924e) (w 0x1fd401b86c8809b 0x2e94000800d051a 0x4006801d03e2 0x3401e8603124e))))) (q (q (q (q (w 0x130a018c031124e 0xc6000803101be 0x64c0d1814b0021 0x40a181cb013a) (w 0x2e2a008c0311c16 0x340a1802d005e 0x7c400e402d8002 0x76000800d005a)) (q (w 0x242c3c283950239 0x154c05181530ab2 0x74008402d8002 0xb401840118062) (w 0x4c09380110026 0x50c00f40118022 0x181c5af80a3093e 0x440d3815311f6))) (q (q (w 0x406d80310002 0x46000800d0156 0x400880190009 0x4e08c862a800b) (w 0x44c00980150009 0x46400080190222 0x3400880a90022 0x18432a40018002)) (q (w 0xc0c0254005986a 0x44c02180688023 0x103c32640138232 0x564948bd90dde) (w 0x3a200cc4990429 0x48400c801d97c6 0x343ba8b3b0002 0x3424c8088803f)))) (q (q (q (w 0xb6421800b0002 0x1a9437c83df18c1 0x1dd459d80e917c6 0x2c29a8a79005a) (w 0x2b0a00fc00d003e 0xb63d586f907be 0xc600084990355 0xa01bcbe30019)) (q (w 0xdc1308cc912de 0xe000800d03e2 0x1d8c3ce84691881 0x48435287810cca) (w 0x1743ba8e0b0006 0xe00f80310002 0x1c84328865d099d 0x8ac0298626803f))) (q (q (w 0x21ac0a48197035e 0x401f8c71133e 0xde00681f10962 0xf632a82690dd1) (w 0x1b9439784cd00e1 0x1be2021c001001a 0x23e40f887ab099a 0x12e000800d145a)) (q (w 0x70400680431546 0x4433040438002 0x1bd2008c00d04d2 0x44377864d081e) (w 0x482008c00d145a 0x2cec124405197c6 0x3451681b3040e 0x101c3d7871e80a7)))))))) (q (q (q (q (q (q (w 0x22f42458e4d05fa 0xc46a805280ab 0x1c6c3728691010e 0x7c00540578ca2) (w 0x402a800c803f 0x81c011832a80ab 0x54c0d9892b0dce 0x400689b11676)) (q (w 0x12e59d804a8047 0x14d4025803d14fd 0x1dd400680030046 0x28946c3402380ae) (w 0x313c025c8d70dfa 0x277c0008121001a 0x210c000800d0242 0x8e02b87750046))) (q (q (w 0x2146c983c10c19 0x126c2b789b100a6 0x3400080030046 0x14c195860c80a7) (w 0x3400189b10002 0x30d401e876080a7 0x3402986550dd2 0x8c422802300ae)) (q (w 0x5e41038014807b 0x2c0068a2d0022 0x1ba2008c6eb0a6a 0x14d43758011000a) (w 0xc0068023007a 0x2f8c352400580ae 0x192434682690023 0x343ba8057000a)))) (q (q (q (w 0x1421484ea800b 0x197402a40158006 0x402e800d007e 0x1c84394801f0047) (w 0x7e3ba80050006 0x75413081610339 0x400681f117c6 0x35ac0008120807b)) (q (w 0xfc00f803d00a7 0x17400680031362 0x543ba8001000a 0x3460880108007) (w 0x1dd400080050442 0xc45480030d22 0xfc01e4003802a 0x16000805d001a))) (q (q (w 0x5c38d8b530241 0x1944390872f083a 0x3440ed40118002 0x56000800d15d2) (w 0x1cbc00d83370266 0x1c84008800b1a0a 0x1b9432880030002 0x96413080e88023)) (q (w 0xc10e8499013a 0x6e00080110442 0x10a411283770e39 0x23d4001872f0036) (w 0x20a008c011001a 0xbc5f0401b81be 0x7e0068117027a 0x142017c13909b1))))) (q (q (q (q (w 0x340088001002e 0x9ec3d5403d9676 0x2f8c37c86651932 0xc421f802f001a) (w 0x2c59d8011001a 0x37c443402f807a 0x2f8c3c086fb039e 0x2c421801514f2)) (q (w 0x32ec0178b3b007a 0x560088003001a 0xbe00080510019 0x9201ecbe30cc9) (w 0x4400680310162 0x36c0ec4011802a 0x541108003001a 0x2ba2008c0110002))) (q (q (w 0x540018011190a 0x1c9c65487208007 0xdcc02e830b0ca2 0xe4001800d0002) (w 0xdcc02e800d0242 0xa2008c0010006 0x32439740158002 0x9632886e50e4e)) (q (w 0xa60058b3b17c6 0x94014802d0d49 0x17400680110016 0xc00a800106e6) (w 0x54c148892a8023 0xdcc02e872111aa 0x34090820317c6 0xc1b9805d1676)))) (q (q (q (w 0x32012c0110002 0xdcc02e8b3b003a 0x48401280010006 0x1fc397401d8002) (w 0xdcc02e86510dca 0x37a42778178804b 0x32014c00d0406 0x2c012802906d6)) (q (w 0x4400682030a6a 0x17400e88431676 0x1dd4000800306e6 0xa2414887848023) (w 0x41b9805d1086 0x42a08010803b 0x341403f40258006 0x8dc00a80250016))) (q (q (w 0x17400889510206 0x1944000800306e6 0x1fc3d540258e5e 0x2c006808b17c6) (w 0x8dc00a8025005e 0x444a88b3b0206 0x4001837300ba 0x17459d800d007a)) (q (w 0x94001800106e6 0xc00680150406 0x406f8cbe804b 0x3406f81da8053) (w 0x3024395402d8002 0x41b9805d1676 0x94393872f0ca2 0x2f8c027402f8006)))))) (q (q (q (q (q (w 0x2cec008800d0036 0xbc000837300ba 0x3243d5401b8006 0xbc59d8be30f3a) (w 0x6c005800d004a 0x4001837300ba 0x17459d800d007a 0xbc000800306e6)) (q (w 0x9459d800d009a 0x4001837300ba 0x1740088951005e 0x6e000800306e6) (w 0x4a012c001001d 0xc008801b0082 0x301c45d87808007 0x7ec34d8721020e))) (q (q (w 0x4e0fd81228023 0x24140a7826319e9 0xf7c3c7801318c2 0x1a943958c0d0d7e) (w 0xac1d6827e8027 0x6e00689610e36 0x340fd80010025 0x38ac1358ce08027)) (q (w 0x4400d81f119a6 0x6c2008c00d03f6 0x70a00dc0010932 0x4a015c0030002) (w 0x4600588450022 0x1bd45ea8a2512e5 0xbca009c6ef0dd2 0xac00580130022)))) (q (q (q (w 0x3c26d800d0036 0x3e00081a90002 0x32008c39501fd 0x91447c40139bd2) (w 0x44516401b920a 0x344b0871b001a 0x1c7c00a80010382 0xae00787210e56)) (q (w 0xda00cc0010031 0x23c0218e2b04d6 0x5465d80010382 0xbe00c800b001a) (w 0xac01781570ddd 0x10a015c019002a 0xac37c89a7011e 0x70400a80190016))) (q (q (w 0x64421402b8002 0x4438d40198056 0x1f1c003401192c2 0x54c26580030022) (w 0x7ec000872702c6 0x10bc72f4007801a 0x1c005840d1186 0x1c84397871f02a6)) (q (w 0x340fd800f0dca 0x334a003c019108a 0x1b0c62d87850012 0x320400681f10f2e) (w 0x1c00c81fb09b6 0x6e44354009801a 0x3426d81f111f2 0x1bd437e86f10d5a))))) (q (q (w 0x340fd80070012 0x1e00680470032 0x1dcc3c081bd0015 0x435281211ba2) (w 0x1c9a003c00f000e 0x14390872f036e 0x402e800d0a2a 0x136c0188c73006a)) (q (w 0x29c6b34007800e 0x1e7a004c001000e 0x10d417e86cf09ae 0x2e640048d79020a) (w 0x7e42f383530886 0x5c0068499002a 0x1c0a3808f0002 0x13)))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,115),(1,152),(2,6752017298213090623519),(3,15771877408),(4,8671010133023125856287),(5,1753174),(6,46),(9,67078129041473),(10,15772475599),(11,1761313),(13,2413879109290265490894655634792462),(14,1040451924338335776),(15,53803065731103251281485872),(16,8043748803317617655840),(17,532376483324413941077554495519),(18,15772377295),(19,10671595665),(20,1058466322848145472),(22,15705268383),(24,1925351),(25,100066161590302),(29,113260369223727),(34,824258247879999602),(36,819707913102024736),(37,510086306701203170924406628384),(41,974960),(46,12281856078),(91,65288709626221914680901768),(99,15772000427),(105,1466482),(109,1302683),(113,1058472920589451378),(115,8671010146222164820015),(135,101716906573991),(144,14429339760),(154,1040449725315358735),(163,704545),(169,8188248174),(174,10738720921),(178,100616455241842),(217,15704932475),(224,1058472916629209118),(226,10671562897),(252,15772434605),(253,15435948079),(257,15704383535),(261,100615649935474),(272,12282388594),(273,1917051),(278,10671595673),(283,7986405406),(284,10604134433),(287,100616723734642),(324,986388382073413746),(347,986406526565662834),(439,10604183585),(493,12214255649),(532,15704973435),(545,10604118049),(565,1040449725315334258),(578,981870487184056384),(585,11053922031468704976763639736124109587891098009634),(588,129208120270962),(661,100065222270992),(672,1040449725315407986),(714,113257885909039),(755,15168086130),(758,569507428549931369830744973334),(767,8671010163818981802098),(783,8634112174265387573287),(829,4169401059852140388369),(834,126454441230369),(985,9664077871),(1057,14362787959),(1058,15436529783),(1097,113261912449102),(1130,12214788160),(1152,36574175471427284665638967),(1261,544997684567400496),(1282,1053962171786944566),(1293,299615645720186729164557377568),(1296,79170743304224),(1298,927841585306673206),(1312,4021854109070092787757),(1339,4464621029225822289967),(1378,1053962171786838080),(1394,8043483031010917482528),(1412,806210858115325990),(1428,4464404830053214715921),(1490,67078129041455),(1506,544988887064903712),(1509,67078129066031),(1521,508942495779250208),(1564,128658296397871),(1569,927828391167139870),(1575,294663884419202946561789394975),(1579,98967590600800),(1588,70730203781850436070662176),(1685,128657491189880),(1701,12214788208),(1715,10604478497),(1839,544988887400505376)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2568065 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (w 0x160428980010925 0x3e2b5800d02c6 0x3c0f58a4113b5 0x1a14006840d0996) (w 0x1ac439187210012 0x110c1b7814709b6 0x42ff4009800e 0x2dc03180be801f)) (q (w 0x179c62b800f030a 0x5407180e703f2 0x464001800d0932 0x17b40008007002e) (w 0x23c004812904d6 0xdbc0a383db0ad6 0x1a82004c00d000e 0x1a440e0869b1202))) (q (q (w 0x41b784430012 0x26003814707b6 0x43a007c0930005 0x3c0b28259008a) (w 0x4110823f018e 0x1c6b380090006 0x261118152800f 0x3e006820311aa)) (q (w 0x352c00e8c4f1125 0x80c00782230026 0x80c562400f801a 0x6a008c007001a) (w 0x313c0f88893026a 0x31a400988431a96 0x80c001800f0022 0x22007c007001a)))) (q (q (q (w 0x3410180010512 0x2600786fd000e 0xc000809508d5 0x444218bca8023) (w 0x245028a1b144a 0x1b9437786fd0df2 0x1c0068203001e 0x54c00382228013)) (q (w 0x2114003800d1872 0x1c72004c0330012 0x1cbc394855d0046 0x14545d283730e42) (w 0x10a4006800100ba 0x3c0028052801f 0x402e8515174a 0x1c0048429001a))) (q (q (w 0x1a946218a1a800b 0x1741b985150d52 0x1a4434d800d0002 0x411c8009000a) (w 0x404c82b6800b 0xc411140078006 0x3e4218ba48013 0x80c0048005000e)) (q (w 0x82003c00d0062 0x4600280010a82 0x397c51080270909 0x1cbc008800b081a) (w 0x1e00380050e42 0x15042ca82370095 0x40c000800d0242 0x1c0078009000a))))) (q (q (q (w 0x3401882030012 0x2608c815c800f 0x1e0028003000e 0x3e00281c50005) (w 0x1a243bb867b0c89 0x3401d80028023 0x8b40014013800a 0xa41d18ae4802b)) (q (w 0x14390872b0c62 0x34c06d801e802f 0x6600180010132 0x2f8a008cbc50021) (w 0x12400883a30a56 0x5c00c80250016 0x7ec00787b3002a 0x140098007001a))) (q (q (w 0x190459487aa8017 0x3c00b800b0df2 0x1400a800d0026 0x18c41d18a768017) (w 0x1c84393872f0e56 0x2c2450240118f66 0x54c0d98d2b0c3e 0x2c007802d0022)) (q (w 0x340fd8005108a 0x140018009000e 0x25c06d820a800f 0xc0008005000e) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1.H4 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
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
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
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
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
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
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h67 h73 h95 h126 h128 h143
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u73 (R u65 Z28 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u9 := (R u73 Z406 73)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u124 := (R u128 (R u127 (R u126 Z3291 126) 127) 128)
  have u120 := (R u128 (R u127 (R u126 Z3292 126) 127) 128)
  have u112 := (R u128 (R u127 (R u126 Z3293 126) 127) 128)
  have u96 := (R u128 (R u127 (R u126 Z3294 126) 127) 128)
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1214,(R (R Z2219 u111 111) u123 123),Z3756⟩,⟨Z498,(R (R Z1445 u96 96) u124 124),(R u63 Z2402 63),Z3955⟩,⟨Z723,Z1752,(R Z2802 u120 120),Z4051⟩,⟨(R u18 Z985 18),Z1985,(R (R Z3096 u64 64) u188 188),(R (R Z4137 u112 112) u120 120)⟩⟩,⟨⟨(R u1 Z207 1),(R u73 Z1277 73),Z2253,Z3869⟩,⟨(R u73 Z554 73),(R (R Z1495 u95 95) u125 125),(R u34 (R u18 Z2551 18) 34),Z3975⟩,⟨Z783,(R u34 Z1810 34),Z2878,(R (R Z4070 u96 96) u112 112)⟩,⟨Z1053,Z2029,(R u126 Z3222 126),(R Z4156 u124 124)⟩⟩,⟨⟨Z334,(R u82 Z1334 82),Z2309,(R Z3914 u120 120)⟩,⟨Z618,(R u126 Z1536 126),(R (R Z2642 u119 119) u123 123),Z4011⟩,⟨Z808,Z1866,(R (R Z2959 u123 123) u125 125),(R Z4099 u124 124)⟩,⟨(R u82 Z1109 82),Z2102,Z3321,(R u82 Z1109 82)⟩⟩,⟨⟨Z405,Z1394,Z2362,Z3934⟩,⟨(R u73 Z663 73),(R (R Z1630 u64 64) u160 160),(R Z2722 u181 181),(R Z4032 u124 124)⟩,⟨Z917,(R u34 Z1922 34),(R u63 Z3029 63),Z4119⟩,⟨(R (R Z1179 u95 95) u119 119),(R u98 Z2157 98),Z3559,(R (R Z1179 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1239,Z2224,Z3794⟩,⟨Z519,Z1456,(R (R Z2458 u64 64) u176 176),(R Z3959 u124 124)⟩,⟨Z752,Z1770,(R u63 Z2815 63),(R Z4056 u112 112)⟩,⟨(R u82 Z1000 82),(R (R Z2008 u111 111) u119 119),(R u63 Z3137 63),Z4142⟩⟩,⟨⟨Z289,(R u18 Z1297 18),(R (R Z2275 u112 112) u124 124),Z3897⟩,⟨(R Z588 u140 140),(R (R Z1499 u95 95) u125 125),(R u98 (R u82 Z2577 82) 98),(R Z3979 u124 124)⟩,⟨Z787,(R u98 Z1826 98),(R (R Z2884 u64 64) u184 184),(R Z4074 u96 96)⟩,⟨(R (R Z1072 u69 69) u81 81),(R (R Z2058 u112 112) u120 120),(R u63 Z3238 63),(R Z4162 u120 120)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),(R Z1364 u155 155),(R Z2324 u111 111),Z3919⟩,⟨Z628,(R u63 Z1560 63),Z2647,(R Z4019 u96 96)⟩,⟨(R u18 (R u1 Z833 1) 18),Z1881,Z2965,Z4106⟩,⟨Z1129,Z2117,Z3412,Z1129⟩⟩,⟨⟨(R u73 (R u65 Z441 65) 73),Z1400,(R u126 Z2374 126),(R Z3938 u124 124)⟩,⟨(R Z695 u142 142),(R u34 (R u1 Z1668 1) 34),Z2736,Z4038⟩,⟨Z948,(R u98 Z1942 98),(R u63 Z3036 63),(R Z4124 u112 112)⟩,⟨Z1184,Z2170,Z3633,Z1184⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1262,Z2231,Z3821⟩,⟨(R u73 Z539 73),(R Z1470 u157 157),Z2499,(R Z3966 u96 96)⟩,⟨(R (R Z773 u95 95) u111 111),Z1789,(R u63 Z2823 63),Z4060⟩,⟨(R u82 Z1010 82),Z2013,(R Z3149 u62 62),(R Z4146 u120 120)⟩⟩,⟨⟨Z308,(R u18 Z1306 18),Z2284,(R Z3903 u96 96)⟩,⟨Z607,Z1503,Z2594,(R Z3987 u96 96)⟩,⟨Z792,(R u98 Z1836 98),Z2932,Z4079⟩,⟨(R u18 Z1083 18),Z2076,(R u63 Z3242 63),(R u18 Z1083 18)⟩⟩,⟨⟨Z353,Z1370,Z2329,(R Z3925 u96 96)⟩,⟨Z647,(R u63 Z1568 63),Z2664,Z4024⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z1901 u69 69) u97 97),(R Z2991 u62 62),(R Z4110 u120 120)⟩,⟨(R Z1151 u151 151),(R u34 Z2131 34),Z3489,(R Z1151 u151 151)⟩⟩,⟨⟨(R u73 (R u65 Z449 65) 73),Z1406,(R u63 Z2388 63),Z3945⟩,⟨Z711,(R u98 Z1736 98),(R (R Z2750 u119 119) u125 125),Z4042⟩,⟨(R (R Z964 u67 67) u81 81),Z1955,Z3080,Z4128⟩,⟨Z1191,(R Z2193 u171 171),Z3641,Z1191⟩⟩⟩,⟨⟨⟨Z186,Z1268,Z2240,Z3854⟩,⟨Z545,Z1479,Z2525,Z3971⟩,⟨Z777,(R (R Z1798 u67 67) u97 97),Z2865,(R Z4065 u96 96)⟩,⟨Z1025,Z2021,(R u128 (R u126 Z3217 126) 128),(R Z4150 u124 124)⟩⟩,⟨⟨Z315,(R u82 Z1325 82),(R Z2299 u173 173),(R Z3909 u112 112)⟩,⟨Z614,Z1532,(R Z2619 u179 179),(R Z3999 u112 112)⟩,⟨Z796,(R u98 Z1840 98),Z2946,Z4091⟩,⟨(R u18 Z1094 18),(R u73 Z2094 73),(R u63 Z3246 63),(R u18 Z1094 18)⟩⟩,⟨⟨Z401,(R (R Z1390 u95 95) u123 123),Z2342,Z3930⟩,⟨Z654,(R u63 Z1573 63),(R (R Z2699 u120 120) u124 124),Z4028⟩,⟨(R u82 Z910 82),(R u34 Z1910 34),(R u63 Z3019 63),(R Z4115 u112 112)⟩,⟨Z1156,(R u98 Z2145 98),Z3496,Z1156⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z1423,(R u63 Z2396 63),Z3950⟩,⟨Z719,(R u98 Z1742 98),Z2757,(R Z4046 u120 120)⟩,⟨(R u18 Z971 18),(R Z1979 u167 167),Z3091,(R Z4133 u112 112)⟩,⟨Z1199,Z2205,Z3670,Z1199⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z1230 u96 96) u120 120),(R (R Z2221 u111 111) u123 123),Z3765⟩,⟨(R Z511 u66 66),(R (R Z1446 u96 96) u124 124),Z2446,Z3956⟩,⟨Z724,Z1763,(R u63 Z2808 63),Z4053⟩,⟨(R u82 Z997 82),Z1991,(R (R Z3097 u64 64) u188 188),(R Z4138 u112 112)⟩⟩,⟨⟨(R u1 Z213 1),(R u73 Z1280 73),Z2258,Z3872⟩,⟨Z557,(R (R Z1496 u95 95) u125 125),(R u34 (R u18 Z2557 18) 34),Z3976⟩,⟨Z784,(R u34 Z1811 34),(R (R Z2880 u64 64) u184 184),(R Z4071 u96 96)⟩,⟨Z1058,Z2031,(R u126 Z3223 126),(R Z4158 u120 120)⟩⟩,⟨⟨Z335,Z1341,Z2311,Z3915⟩,⟨Z620,(R u126 Z1545 126),(R Z2643 u119 119),(R Z4013 u124 124)⟩,⟨Z814,Z1875,(R (R Z2960 u123 123) u125 125),Z4103⟩,⟨(R u82 Z1113 82),(R u73 Z2103 73),Z3324,(R u82 Z1113 82)⟩⟩,⟨⟨(R u73 (R u65 Z434 65) 73),Z1395,(R u126 Z2363 126),Z3935⟩,⟨Z671,(R (R Z1631 u64 64) u160 160),(R Z2724 u181 181),Z4034⟩,⟨Z935,(R u98 Z1932 98),(R u63 Z3030 63),(R Z4120 u120 120)⟩,⟨(R (R Z1180 u95 95) u119 119),(R u98 Z2158 98),Z3602,(R (R Z1180 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1248,Z2228,Z3799⟩,⟨Z522,Z1457,(R (R Z2459 u64 64) u176 176),Z3963⟩,⟨Z755,Z1777,(R u63 Z2817 63),Z4057⟩,⟨(R u82 Z1007 82),(R (R Z2009 u111 111) u119 119),(R u63 Z3138 63),Z4143⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R u18 Z1299 18),Z2276,Z3900⟩,⟨(R Z590 u140 140),Z1500,(R u98 (R u82 Z2583 82) 98),Z3981⟩,⟨Z789,(R u98 Z1827 98),Z2912,(R (R Z4075 u96 96) u120 120)⟩,⟨(R (R Z1074 u69 69) u81 81),(R (R Z2063 u112 112) u120 120),(R u63 Z3239 63),(R (R Z4163 u120 120) u124 124)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),(R Z1366 u155 155),(R (R Z2325 u111 111) u125 125),Z3922⟩,⟨Z633,(R u63 Z1562 63),Z2652,Z4020⟩,⟨(R u18 (R u1 Z836 1) 18),Z1886,Z2968,Z4107⟩,⟨Z1133,(R u34 Z2119 34),Z3417,Z1133⟩⟩,⟨⟨(R u73 (R u65 Z443 65) 73),Z1401,(R u126 Z2375 126),Z3940⟩,⟨Z701,(R u34 (R u1 Z1669 1) 34),Z2745,Z4039⟩,⟨Z950,(R u98 Z1943 98),(R u63 Z3037 63),Z4125⟩,⟨Z1186,Z2173,Z3635,Z1186⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u73 Z1264 73),Z2233,Z3823⟩,⟨(R u73 Z541 73),(R Z1471 u157 157),Z2511,Z3967⟩,⟨(R (R Z774 u95 95) u111 111),(R (R Z1794 u67 67) u97 97),(R u63 Z2824 63),(R Z4061 u120 120)⟩,⟨(R u82 Z1011 82),Z2016,(R u128 (R u126 Z3214 126) 128),Z4147⟩⟩,⟨⟨Z309,(R u82 Z1316 82),Z2286,Z3906⟩,⟨Z610,Z1512,Z2606,Z3993⟩,⟨Z793,(R u98 Z1837 98),(R Z2933 u185 185),Z4081⟩,⟨(R u18 Z1087 18),(R Z2089 u9 9),(R u63 Z3243 63),(R u18 Z1087 18)⟩⟩,⟨⟨Z395,Z1375,Z2330,Z3926⟩,⟨Z648,(R u63 Z1569 63),Z2670,(R Z4025 u112 112)⟩,⟨(R u82 Z906 82),(R (R Z1903 u69 69) u97 97),(R u126 Z2997 126),Z4111⟩,⟨(R Z1153 u151 151),(R u34 Z2132 34),Z3491,(R Z1153 u151 151)⟩⟩,⟨⟨(R u73 (R u65 Z450 65) 73),Z1407,(R u63 Z2390 63),(R Z3946 u96 96)⟩,⟨Z714,(R u98 Z1737 98),(R (R Z2752 u119 119) u125 125),Z4043⟩,⟨(R (R Z966 u67 67) u81 81),Z1958,Z3081,(R Z4129 u120 120)⟩,⟨Z1192,(R Z2195 u171 171),Z3642,Z1192⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R u73 Z1271 73),Z2241,Z3857⟩,⟨Z548,Z1481,(R (R Z2537 u81 81) u97 97),(R Z3972 u112 112)⟩,⟨Z780,Z1799,Z2866,(R Z4067 u96 96)⟩,⟨Z1038,Z2025,(R u128 (R u126 Z3218 126) 128),Z4153⟩⟩,⟨⟨Z317,(R u82 Z1328 82),(R Z2300 u173 173),Z3911⟩,⟨Z615,(R u126 Z1533 126),(R Z2620 u179 179),Z4005⟩,⟨Z797,(R u98 Z1841 98),Z2947,Z4093⟩,⟨(R u82 Z1103 82),Z2096,(R (R (R u63 Z3247 63) u64 64) u191 191),(R u82 Z1103 82)⟩⟩,⟨⟨Z402,(R Z1391 u123 123),Z2344,(R Z3931 u112 112)⟩,⟨(R u73 Z656 73),Z1617,Z2700,Z4029⟩,⟨(R u82 Z912 82),(R u34 Z1916 34),(R u63 Z3023 63),Z4116⟩,⟨Z1161,(R u98 Z2148 98),Z3498,Z1161⟩⟩,⟨⟨(R u73 Z486 73),Z1428,(R u63 Z2398 63),Z3951⟩,⟨Z720,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R Z2778 u62 62),Z4047⟩,⟨(R u18 Z972 18),(R Z1982 u167 167),(R (R Z3092 u64 64) u188 188),(R Z4134 u112 112)⟩,⟨Z1200,Z2211,Z3706,Z1200⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u9 9),(R (R Z1234 u96 96) u120 120),(R (R Z2222 u111 111) u123 123),Z3769⟩,⟨Z512,Z1447,Z2453,(R Z3957 u120 120)⟩,⟨Z729,Z1768,(R u63 Z2811 63),Z4054⟩,⟨(R u82 Z998 82),Z1997,(R u63 Z3135 63),(R (R Z4139 u112 112) u124 124)⟩⟩,⟨⟨Z287,(R Z1283 u81 81),(R (R Z2270 u112 112) u124 124),Z3895⟩,⟨Z565,(R (R Z1497 u95 95) u125 125),(R u34 (R u18 Z2560 18) 34),(R Z3977 u120 120)⟩,⟨Z785,(R u34 Z1813 34),(R (R Z2881 u64 64) u184 184),(R Z4072 u96 96)⟩,⟨Z1064,Z2041,(R u126 (R Z3228 u125 125) 126),Z4159⟩⟩,⟨⟨Z336,Z1350,Z2320,(R Z3916 u124 124)⟩,⟨Z621,(R u126 Z1546 126),(R (R Z2645 u119 119) u123 123),Z4017⟩,⟨(R (R Z827 u96 96) u112 112),Z1877,(R (R Z2961 u123 123) u125 125),Z4104⟩,⟨(R u82 Z1115 82),(R u73 Z2106 73),Z3327,(R u82 Z1115 82)⟩⟩,⟨⟨(R u73 (R u65 Z437 65) 73),Z1398,Z2364,(R Z3936 u120 120)⟩,⟨Z690,(R u34 (R u1 Z1663 1) 34),(R Z2726 u181 181),(R Z4035 u96 96)⟩,⟨Z940,(R u98 Z1936 98),(R u63 Z3031 63),Z4121⟩,⟨(R (R Z1181 u95 95) u119 119),(R u98 Z2160 98),Z3613,(R (R Z1181 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z1259 u9 9),Z2229,Z3800⟩,⟨Z529,(R Z1468 u157 157),(R (R Z2460 u64 64) u176 176),Z3964⟩,⟨Z761,Z1778,(R u63 Z2820 63),Z4058⟩,⟨(R u82 Z1008 82),(R (R Z2010 u111 111) u119 119),(R u63 Z3139 63),Z4144⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R u18 Z1302 18),Z2281,Z3901⟩,⟨Z603,Z1501,(R u98 (R u82 Z2586 82) 98),Z3983⟩,⟨Z790,(R u98 Z1828 98),Z2919,(R Z4076 u96 96)⟩,⟨(R u18 Z1077 18),Z2064,(R u63 Z3240 63),(R Z4165 u124 124)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),(R Z1367 u155 155),(R (R Z2326 u111 111) u125 125),Z3923⟩,⟨Z634,(R u63 Z1563 63),Z2655,Z4022⟩,⟨(R u18 (R u1 Z838 1) 18),Z1892,Z2969,Z4108⟩,⟨Z1135,(R u34 Z2125 34),Z3418,Z1135⟩⟩,⟨⟨(R u73 (R u65 Z446 65) 73),Z1403,(R Z2377 u112 112),Z3943⟩,⟨Z703,(R u34 (R Z1729 u2 2) 34),(R (R Z2747 u119 119) u125 125),Z4040⟩,⟨Z952,(R u98 Z1944 98),Z3042,Z4126⟩,⟨Z1187,Z2179,Z3637,Z1187⟩⟩⟩,⟨⟨⟨Z184,Z1265,Z2235,Z3848⟩,⟨(R u73 Z542 73),(R Z1473 u157 157),Z2512,Z3969⟩,⟨(R (R Z775 u95 95) u111 111),(R (R Z1795 u67 67) u97 97),(R u63 Z2826 63),Z4062⟩,⟨(R u82 Z1012 82),Z2019,(R u128 (R u126 Z3215 126) 128),Z4148⟩⟩,⟨⟨Z310,(R u82 Z1319 82),Z2293,Z3907⟩,⟨Z612,Z1514,(R Z2615 u179 179),Z3995⟩,⟨Z794,(R u98 Z1838 98),(R Z2934 u185 185),Z4083⟩,⟨(R u18 Z1088 18),Z2091,(R u63 Z3244 63),(R u18 Z1088 18)⟩⟩,⟨⟨Z399,(R Z1388 u95 95),Z2331,Z3928⟩,⟨(R u73 Z650 73),(R u63 Z1571 63),Z2671,Z4026⟩,⟨(R u82 Z907 82),(R (R Z1904 u69 69) u97 97),(R u126 Z2998 126),(R Z4112 u124 124)⟩,⟨(R Z1154 u151 151),(R u34 Z2134 34),Z3493,(R Z1154 u151 151)⟩⟩,⟨⟨(R u73 (R u65 Z452 65) 73),Z1412,(R u63 Z2392 63),Z3947⟩,⟨Z715,(R u98 Z1739 98),Z2753,Z4044⟩,⟨(R (R Z967 u67 67) u81 81),Z1961,Z3085,Z4130⟩,⟨Z1196,(R Z2196 u171 171),Z3644,Z1196⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R u73 Z1273 73),Z2242,Z3866⟩,⟨(R u73 Z550 73),Z1490,(R (R Z2538 u81 81) u97 97),Z3973⟩,⟨Z781,(R u34 Z1800 34),Z2869,(R Z4068 u96 96)⟩,⟨Z1048,Z2026,(R u128 (R u126 Z3219 126) 128),(R Z4154 u120 120)⟩⟩,⟨⟨Z318,(R u82 Z1329 82),(R Z2302 u173 173),Z3912⟩,⟨Z616,Z1534,Z2636,Z4007⟩,⟨Z804,Z1850,Z2948,(R Z4095 u120 120)⟩,⟨(R u82 Z1107 82),(R u73 Z2097 73),Z3317,(R u82 Z1107 82)⟩⟩,⟨⟨Z403,(R (R Z1392 u95 95) u123 123),(R Z2354 u62 62),Z3932⟩,⟨(R u73 Z657 73),(R (R Z1628 u64 64) u160 160),Z2708,(R Z4030 u120 120)⟩,⟨(R u82 Z914 82),(R u34 Z1917 34),(R u63 Z3024 63),Z4117⟩,⟨Z1167,(R u98 Z2151 98),Z3517,Z1167⟩⟩,⟨⟨(R u73 Z489 73),(R (R Z1442 u96 96) u124 124),(R u63 Z2399 63),(R Z3952 u112 112)⟩,⟨Z721,Z1746,(R u126 Z2787 126),(R Z4048 u124 124)⟩,⟨(R u18 Z981 18),(R Z1983 u167 167),(R (R Z3093 u64 64) u188 188),(R Z4135 u112 112)⟩,⟨Z1202,(R (R Z2217 u111 111) u123 123),Z3726,Z1202⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z1235,Z2223,Z3774⟩,⟨Z518,Z1454,(R (R Z2456 u64 64) u176 176),Z3958⟩,⟨Z751,Z1769,(R u63 Z2814 63),Z4055⟩,⟨(R u82 Z999 82),(R (R Z2005 u111 111) u119 119),(R u63 Z3136 63),Z4141⟩⟩,⟨⟨Z288,(R u18 Z1293 18),(R (R Z2274 u112 112) u124 124),Z3896⟩,⟨Z572,(R Z1498 u125 125),(R u34 (R u18 Z2561 18) 34),Z3978⟩,⟨Z786,(R u34 Z1815 34),(R (R Z2883 u64 64) u184 184),(R Z4073 u96 96)⟩,⟨(R (R Z1070 u69 69) u81 81),Z2044,(R u63 Z3237 63),(R Z4160 u124 124)⟩⟩,⟨⟨Z346,(R Z1363 u155 155),(R (R Z2323 u111 111) u125 125),Z3918⟩,⟨Z622,(R u63 Z1557 63),(R (R Z2646 u119 119) u123 123),Z4018⟩,⟨(R (R Z829 u96 96) u112 112),Z1880,(R (R Z2964 u123 123) u125 125),(R Z4105 u112 112)⟩,⟨(R u82 Z1120 82),(R u73 Z2109 73),Z3328,(R u82 Z1120 82)⟩⟩,⟨⟨(R u73 (R u65 Z440 65) 73),Z1399,(R u126 Z2365 126),Z3937⟩,⟨(R Z694 u142 142),(R u34 (R u1 Z1666 1) 34),Z2732,Z4036⟩,⟨Z941,(R u98 Z1937 98),(R u63 Z3035 63),(R Z4122 u124 124)⟩,⟨Z1182,Z2166,Z3632,Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z1260 u9 9),Z2230,Z3813⟩,⟨Z531,(R Z1469 u157 157),Z2488,Z3965⟩,⟨(R Z772 u111 111),Z1780,(R u63 Z2821 63),Z4059⟩,⟨(R u82 Z1009 82),Z2011,(R u63 Z3140 63),(R Z4145 u120 120)⟩⟩,⟨⟨Z300,(R u18 Z1303 18),Z2282,Z3902⟩,⟨Z604,Z1502,(R u98 (R u82 Z2587 82) 98),Z3985⟩,⟨Z791,(R u98 Z1829 98),Z2922,(R (R Z4077 u96 96) u124 124)⟩,⟨(R u18 Z1081 18),Z2065,(R u63 Z3241 63),(R u18 Z1081 18)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z1369,(R (R Z2328 u111 111) u125 125),Z3924⟩,⟨(R u73 Z645 73),(R u63 Z1566 63),Z2656,Z4023⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z1900 u69 69) u97 97),(R Z2990 u62 62),Z4109⟩,⟨Z1136,(R u34 Z2128 34),Z3488,Z1136⟩⟩,⟨⟨(R u73 (R u65 Z447 65) 73),Z1404,(R u63 Z2385 63),Z3944⟩,⟨Z709,(R u98 Z1735 98),(R (R Z2748 u119 119) u125 125),(R Z4041 u112 112)⟩,⟨Z961,(R u98 Z1948 98),Z3079,Z4127⟩,⟨Z1190,(R Z2191 u171 171),Z3639,Z1190⟩⟩⟩,⟨⟨⟨Z185,(R u73 Z1267 73),Z2236,Z3849⟩,⟨Z544,Z1478,Z2513,Z3970⟩,⟨(R (R Z776 u95 95) u111 111),(R (R Z1796 u67 67) u97 97),Z2829,(R Z4063 u124 124)⟩,⟨Z1023,Z2020,(R u128 (R u126 Z3216 126) 128),(R Z4149 u124 124)⟩⟩,⟨⟨Z314,(R u82 Z1323 82),(R Z2297 u173 173),Z3908⟩,⟨Z613,(R Z1525 u62 62),(R Z2616 u179 179),Z3997⟩,⟨Z795,(R u98 Z1839 98),(R Z2938 u185 185),(R Z4085 u112 112)⟩,⟨(R u18 Z1089 18),Z2093,(R u63 Z3245 63),(R u18 Z1089 18)⟩⟩,⟨⟨Z400,(R (R Z1389 u95 95) u123 123),Z2333,Z3929⟩,⟨(R u73 Z651 73),(R u63 Z1572 63),Z2683,Z4027⟩,⟨(R u82 Z909 82),(R u34 Z1906 34),(R Z3015 u124 124),Z4114⟩,⟨(R Z1155 u151 151),(R u34 Z2137 34),Z3495,(R Z1155 u151 151)⟩⟩,⟨⟨(R u73 Z455 73),Z1413,(R u63 Z2394 63),Z3949⟩,⟨Z718,(R u98 Z1740 98),Z2756,Z4045⟩,⟨Z970,Z1964,Z3086,(R Z4131 u124 124)⟩,⟨Z1197,Z2198,Z3661,Z1197⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z1274,Z2247,Z3868⟩,⟨(R u73 Z551 73),(R Z1494 u95 95),(R (R Z2539 u81 81) u97 97),Z3974⟩,⟨Z782,(R u34 Z1802 34),Z2871,(R Z4069 u96 96)⟩,⟨Z1051,Z2028,(R u126 Z3220 126),Z4155⟩⟩,⟨⟨Z320,(R u82 Z1331 82),Z2307,Z3913⟩,⟨Z617,(R u126 Z1535 126),(R (R Z2641 u119 119) u123 123),(R Z4009 u120 120)⟩,⟨Z805,Z1852,Z2958,Z4097⟩,⟨(R u82 Z1108 82),(R u73 Z2100 73),Z3318,(R u82 Z1108 82)⟩⟩,⟨⟨Z404,(R (R Z1393 u95 95) u123 123),(R u126 Z2361 126),Z3933⟩,⟨Z660,(R (R Z1629 u64 64) u160 160),(R Z2721 u181 181),Z4031⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u34 Z1918 34),(R u63 Z3025 63),Z4118⟩,⟨(R (R Z1177 u95 95) u119 119),(R u98 Z2154 98),Z3553,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z497,(R (R Z1443 u96 96) u124 124),(R u63 Z2401 63),Z3954⟩,⟨Z722,Z1751,(R u126 Z2788 126),(R Z4050 u96 96)⟩,⟨(R u18 Z983 18),(R Z1984 u167 167),(R (R Z3094 u64 64) u188 188),(R Z4136 u112 112)⟩,⟨Z1211,(R Z2218 u111 111),Z3745,Z1211⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
