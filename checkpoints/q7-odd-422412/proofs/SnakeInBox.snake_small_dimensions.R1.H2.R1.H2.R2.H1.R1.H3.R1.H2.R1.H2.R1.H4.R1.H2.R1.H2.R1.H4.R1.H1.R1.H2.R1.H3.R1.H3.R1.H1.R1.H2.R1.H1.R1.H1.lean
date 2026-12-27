import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s2388360 : Store4 := (node (node (node (node (node (lf 147462) (lf 48934106488855) (lf 128655075131446) (lf 147462)) (node (lf 7896026202252887867526) (lf 63229100089443) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1360147563827027982) (lf 203417436708962) (lf 1360147563827027982) (lf 1360147563827027982)) (node (lf 127007083520135) (lf 3440975) (lf 127007083520135) (lf 127007083520135))) (node (node (lf 13624500363) (lf 123709622509781) (lf 1753174) (lf 13624500363)) (node (lf 2080563215) (lf 127008761233574) (lf 2080563215) (lf 2080563215)) (node (lf 132503030849705) (lf 134706416484532) (lf 132503030849705) (lf 132503030849705)) (node (lf 120410416439435) (lf 3375473) (lf 120410416439435) (lf 120410416439435))) (node (node (lf 188435) (lf 9150562459341049888920) (lf 1884262) (lf 188435)) (node (lf 15100813465) (lf 130307900334283) (lf 15100813465) (lf 15100813465)) (node (lf 12282388647) (lf 8658034801) (lf 12282388647) (lf 12282388647)) (node (lf 132505178595529) (lf 3506559) (lf 132505178595529) (lf 132505178595529))) (node (node (lf 47832446984199) (lf 6376087639) (lf 47832446984199) (lf 47832446984199)) (node (lf 127005338427527) (lf 7449960495) (lf 127005338427527) (lf 127005338427527)) (node (lf 1499311) (lf 3359023) (lf 1499311) (lf 1499311)) (node (lf 133605092909203) (lf 126454441230366) (lf 133605092909203) (lf 133605092909203)))) (node (node (node (lf 9799024774) (lf 12617996332616565440534) (lf 117661569302606) (lf 9799024774)) (node (lf 119309428007061) (lf 133606435250403) (lf 119309428007061) (lf 119309428007061)) (node (lf 11879702695) (lf 134706483585203) (lf 11879702695) (lf 11879702695)) (node (lf 127008023044231) (lf 3424599) (lf 127008023044231) (lf 127008023044231))) (node (node (lf 5301854223) (lf 136904298930391) (lf 131956025983066) (lf 5301854223)) (node (lf 10671546511) (lf 8053923942) (lf 10671546511) (lf 10671546511)) (node (lf 12416622771) (lf 13872528070710125199416) (lf 12416622771) (lf 12416622771)) (node (lf 128657491845258) (lf 3391859) (lf 128657491845258) (lf 128657491845258))) (node (node (lf 14161207443) (lf 120960977617098) (lf 136355548954736) (lf 14161207443)) (node (lf 1482925) (lf 129758144512170) (lf 1482925) (lf 1482925)) (node (lf 828762948696850582) (lf 1056881) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 131955422773448) (lf 113259898847256) (lf 131955422773448) (lf 131955422773448))) (node (node (lf 118208171548823) (lf 6376054815) (lf 118208171548823) (lf 118208171548823)) (node (lf 11879653543) (lf 1974385) (lf 11879653543) (lf 11879653543)) (node (lf 466993) (lf 3522863) (lf 466993) (lf 466993)) (node (lf 1089990970819895442) (lf 1294366) (lf 1089990970819895442) (lf 1089990970819895442)))) (node (node (node (lf 10134610055) (lf 118761685926038) (lf 128656685744206) (lf 10134610055)) (node (lf 745503) (lf 1892455) (lf 745503) (lf 745503)) (node (lf 11745419407) (lf 134156727763122) (lf 11745419407) (lf 11745419407)) (node (lf 14027399367) (lf 3440993) (lf 14027399367) (lf 14027399367))) (node (node (lf 43433863667727) (lf 136903762043033) (lf 126458870415456) (lf 43433863667727)) (node (lf 270367) (lf 136904835915977) (lf 270367) (lf 270367)) (node (lf 170428060852262) (lf 136905574121656) (lf 170428060852262) (lf 170428060852262)) (node (lf 12322920488879339913230) (lf 3449251) (lf 12322920488879339913230) (lf 12322920488879339913230))) (node (node (lf 17044108140551) (lf 123709890978005) (lf 17044108140551) (lf 17044108140551)) (node (lf 56628540203047) (lf 15906717868) (lf 56628540203047) (lf 56628540203047)) (node (lf 66524279136281) (lf 3514795) (lf 66524279136281) (lf 66524279136281)) (node (lf 49483795292178) (lf 126454038577176) (lf 49483795292178) (lf 49483795292178))) (node (node (lf 118208171532435) (lf 12987084341976450662432) (lf 118208171532435) (lf 118208171532435)) (node (lf 129204361715851) (lf 132507057856721) (lf 129204361715851) (lf 129204361715851)) (node (lf 1441222253261226016) (lf 3473719) (lf 1441222253261226016) (lf 1441222253261226016)) (node (lf 16443416787) (lf 126455514972206) (lf 16443416787) (lf 16443416787)))) (node (node (node (lf 13355901063) (lf 66526963769431) (lf 119861129461846) (lf 13355901063)) (node (lf 1802400) (lf 128108608643271) (lf 1802400) (lf 1802400)) (node (lf 7583703087) (lf 983157) (lf 7583703087) (lf 7583703087)) (node (lf 15638077641) (lf 3424615) (lf 15638077641) (lf 15638077641))) (node (node (lf 113811198697607) (lf 136904298930377) (lf 1835104) (lf 113811198697607)) (node (lf 6509830169) (lf 1117024664621220008) (lf 6509830169) (lf 6509830169)) (node (lf 12416639155) (lf 1056879) (lf 12416639155) (lf 12416639155)) (node (lf 114363102478478) (lf 3383707) (lf 114363102478478) (lf 114363102478478))) (node (node (lf 30238650327059) (lf 6510338139) (lf 30238650327059) (lf 30238650327059)) (node (lf 56078717214726) (lf 7584211023) (lf 56078717214726) (lf 56078717214726)) (node (lf 136901614297241) (lf 3440927) (lf 136901614297241) (lf 136901614297241)) (node (lf 133605361361107) (lf 100066161770526) (lf 133605361361107) (lf 133605361361107))) (node (node (lf 118209782145159) (lf 123709823844512) (lf 118209782145159) (lf 118209782145159)) (node (lf 15906250925) (lf 132506990543024) (lf 15906250925) (lf 15906250925)) (node (lf 56630687948871) (lf 3506497) (lf 56630687948871) (lf 56630687948871)) (node (lf 14564368533) (lf 117659958689846) (lf 14564368533) (lf 14564368533))))) (node (node (node (node (lf 1138823) (lf 12617996333166656897094) (lf 131953610063926) (lf 1138823)) (node (lf 7896026205551489900678) (lf 7114375267) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 11142328842871013425166) (lf 203417436708946) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 127008023109831) (lf 3457359) (lf 127008023109831) (lf 127008023109831))) (node (node (lf 1171471) (lf 136903762043093) (lf 123159932829786) (lf 1171471)) (node (lf 10551960966121102950414) (lf 1908841) (lf 10551960966121102950414) (lf 10551960966121102950414)) (node (lf 97318457409704) (lf 136355885252788) (lf 97318457409704) (lf 97318457409704)) (node (lf 129206509461643) (lf 3457393) (lf 129206509461643) (lf 129206509461643))) (node (node (lf 679955) (lf 1794139) (lf 131957099724906) (lf 679955)) (node (lf 123156108132504) (lf 130307900137643) (lf 123156108132504) (lf 123156108132504)) (node (lf 12282388631) (lf 8658034785) (lf 12282388631) (lf 12282388631)) (node (lf 132506252353743) (lf 3539327) (lf 132506252353743) (lf 132506252353743))) (node (node (lf 100615582834835) (lf 6376087631) (lf 100615582834835) (lf 100615582834835)) (node (lf 127005875298439) (lf 7449927759) (lf 127005875298439) (lf 127005875298439)) (node (lf 1499295) (lf 3440943) (lf 1499295) (lf 1499295)) (node (lf 133605361344659) (lf 128653464518686) (lf 133605361344659) (lf 133605361344659)))) (node (node (node (lf 1105927) (lf 119311441748119) (lf 119860592590926) (lf 1105927)) (node (lf 7969714099905612644488) (lf 15705358563) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 11879702671) (lf 133605898215603) (lf 11879702671) (lf 11879702671)) (node (lf 963883583378350214) (lf 3490135) (lf 963883583378350214) (lf 963883583378350214))) (node (node (lf 5301985295) (lf 123709622509721) (lf 133055537627226) (lf 5301985295)) (node (lf 87971601760398) (lf 136905372803303) (lf 87971601760398) (lf 87971601760398)) (node (lf 16443154611) (lf 13872528070710125068344) (lf 16443154611) (lf 16443154611)) (node (lf 1695823) (lf 3424627) (lf 1695823) (lf 1695823))) (node (node (lf 14161436819) (lf 14765744338) (lf 1966192) (lf 14161436819)) (node (lf 12081004712) (lf 129758144315562) (lf 12081004712) (lf 12081004712)) (node (lf 1515577) (lf 1056865) (lf 1515577) (lf 1515577)) (node (lf 131956429430984) (lf 117657945423896) (lf 131956429430984) (lf 131956429430984))) (node (node (lf 100615582834823) (lf 6375989279) (lf 100615582834823) (lf 100615582834823)) (node (lf 12416524455) (lf 13577380161132323209264) (lf 12416524455) (lf 12416524455)) (node (lf 466977) (lf 3359031) (lf 466977) (lf 466977)) (node (lf 1089990970954113170) (lf 117659421818926) (lf 1089990970954113170) (lf 1089990970954113170)))) (node (node (node (lf 11208351879) (lf 118761685827734) (lf 131955220676686) (lf 11208351879)) (node (lf 745491) (lf 13208364209916567371814) (lf 745491) (lf 745491)) (node (lf 792729753094504590) (lf 133605831098546) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 14564270279) (lf 3490145) (lf 14564270279) (lf 14564270279))) (node (node (lf 113810124955787) (lf 136904298930389) (lf 128657893703776) (lf 113810124955787)) (node (lf 6509830175) (lf 136904835915945) (lf 6509830175) (lf 6509830175)) (node (lf 170428060852246) (lf 136905573990584) (lf 170428060852246) (lf 170428060852246)) (node (lf 114912858300615) (lf 3539321) (lf 114912858300615) (lf 114912858300615))) (node (node (lf 30238650343447) (lf 15101305051) (lf 30238650343447) (lf 30238650343447)) (node (lf 56628003266567) (lf 16108069036) (lf 56628003266567) (lf 56628003266567)) (node (lf 8120639513) (lf 3547567) (lf 8120639513) (lf 8120639513)) (node (lf 62678203260946) (lf 128653061865496) (lf 62678203260946) (lf 62678203260946))) (node (node (lf 118209782145171) (lf 123709622460577) (lf 118209782145171) (lf 118209782145171)) (node (lf 95669055742090) (lf 132506789224625) (lf 95669055742090) (lf 95669055742090)) (node (lf 1745097) (lf 3506487) (lf 1745097) (lf 1745097)) (node (lf 14295916693) (lf 128654538260526) (lf 14295916693) (lf 14295916693)))) (node (node (node (lf 13356032135) (lf 53332287348761) (lf 123159664394326) (lf 13356032135)) (node (lf 1802388) (lf 127558852821190) (lf 1802388) (lf 1802388)) (node (lf 7583703087) (lf 136905641320661) (lf 7583703087) (lf 7583703087)) (node (lf 14027399305) (lf 3457383) (lf 14027399305) (lf 14027399305))) (node (node (lf 113811198828687) (lf 123709622395033) (lf 128658296356966) (lf 113811198828687)) (node (lf 794657) (lf 1925227) (lf 794657) (lf 794657)) (node (lf 101717107957927) (lf 1056863) (lf 101717107957927) (lf 101717107957927)) (node (lf 114363102445710) (lf 3408255) (lf 114363102445710) (lf 114363102445710))) (node (node (lf 47832446984211) (lf 6510338135) (lf 47832446984211) (lf 47832446984211)) (node (lf 127005875314855) (lf 7584210991) (lf 127005875314855) (lf 127005875314855)) (node (lf 136901614280857) (lf 3473695) (lf 136901614280857) (lf 136901614280857)) (node (lf 133604958691475) (lf 113260301500446) (lf 133604958691475) (lf 133604958691475))) (node (node (lf 6715326495144419672198) (lf 123709823778976) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1433647) (lf 132506722107568) (lf 1433647) (lf 1433647)) (node (lf 118211393167559) (lf 3522881) (lf 118211393167559) (lf 118211393167559)) (node (lf 16443482325) (lf 119858981978166) (lf 16443482325) (lf 16443482325))))) (node (node (node (node (lf 1204359) (lf 12617996333166656897046) (lf 136351656640566) (lf 1204359)) (node (lf 7896026205551422750854) (lf 7651246179) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1360147563759845390) (lf 203417369460818) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 118211393151111) (lf 3490127) (lf 118211393151111) (lf 118211393151111))) (node (node (lf 2080497671) (lf 119311441764505) (lf 126458467762266) (lf 2080497671)) (node (lf 10805829783) (lf 66528037642343) (lf 10805829783) (lf 10805829783)) (node (lf 133602945163411) (lf 2039929) (lf 133602945163411) (lf 133602945163411)) (node (lf 129207314768011) (lf 3482023) (lf 129207314768011) (lf 129207314768011))) (node (node (lf 14161191059) (lf 121510733439179) (lf 136355146301546) (lf 14161191059)) (node (lf 1417385) (lf 129207851638955) (lf 1417385) (lf 1417385)) (node (lf 100617327796375) (lf 1056889) (lf 100617327796375) (lf 100617327796375)) (node (lf 132506252353737) (lf 86871619387416) (lf 132506252353737) (lf 132506252353737))) (node (node (lf 118207768879251) (lf 6376087583) (lf 118207768879251) (lf 118207768879251)) (node (lf 819750800968704134) (lf 7449927727) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1433759) (lf 3457327) (lf 1433759) (lf 1433759)) (node (lf 981902380739747986) (lf 131951999451166) (lf 981902380739747986) (lf 981902380739747986)))) (node (node (node (lf 2617368583) (lf 118211661586583) (lf 123159127523406) (lf 2617368583)) (node (lf 7969822190145161576596) (lf 16242229475) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 11745452199) (lf 134156727894226) (lf 11745452199) (lf 11745452199)) (node (lf 1035941177416278150) (lf 3539287) (lf 1035941177416278150) (lf 1035941177416278150))) (node (node (lf 25840603750407) (lf 136903762043081) (lf 136354072559706) (lf 25840603750407)) (node (lf 1318945) (lf 132506789404873) (lf 1318945) (lf 1318945)) (node (lf 16443187381) (lf 13872528070709319761976) (lf 16443187381) (lf 16443187381)) (node (lf 61028197523471) (lf 3539315) (lf 61028197523471) (lf 61028197523471))) (node (node (lf 14295441557) (lf 14765744330) (lf 1982578) (lf 14295441557)) (node (lf 1368103) (lf 129207784521898) (lf 1368103) (lf 1368103)) (node (lf 3825655833) (lf 3449251) (lf 3825655833) (lf 3825655833)) (node (lf 1728595) (lf 119856968712216) (lf 1728595) (lf 1728595))) (node (node (lf 118207768879239) (lf 1843297) (lf 118207768879239) (lf 118207768879239)) (node (lf 15637749927) (lf 1657395039200722992) (lf 15637749927) (lf 15637749927)) (node (lf 401441) (lf 3408183) (lf 401441) (lf 401441)) (node (lf 14564368595) (lf 119858445107246) (lf 14564368595) (lf 14564368595)))) (node (node (node (lf 13355835527) (lf 118211594469526) (lf 136353267253326) (lf 13355835527)) (node (lf 14765260948) (lf 13208364209916567142438) (lf 14765260948) (lf 14765260948)) (node (lf 1450033) (lf 2007157) (lf 1450033) (lf 1450033)) (node (lf 15638012103) (lf 3514795) (lf 15638012103) (lf 15638012103))) (node (node (lf 113811198697611) (lf 123709622493337) (lf 131956428636256) (lf 113811198697611)) (node (lf 6509830175) (lf 136905372803273) (lf 6509830175) (lf 6509830175)) (node (lf 1396146674501730326) (lf 1121530463204868280) (lf 1396146674501730326) (lf 1396146674501730326)) (node (lf 113813078204559) (lf 3416479) (lf 113813078204559) (lf 113813078204559))) (node (node (lf 47830836387863) (lf 14832853205) (lf 47830836387863) (lf 47830836387863)) (node (lf 56628540137479) (lf 7584211051) (lf 56628540137479) (lf 56628540137479)) (node (lf 136901614297269) (lf 3383707) (lf 136901614297269) (lf 136901614297269)) (node (lf 120410953392339) (lf 136349643374616) (lf 120410953392339) (lf 120410953392339))) (node (node (lf 100615985488007) (lf 123709823844560) (lf 100615985488007) (lf 100615985488007)) (node (lf 11879686315) (lf 132506990739664) (lf 11879686315) (lf 11879686315)) (node (lf 1736904) (lf 3522871) (lf 1736904) (lf 1736904)) (node (lf 14832836821) (lf 131953073193006) (lf 14832836821) (lf 14832836821)))) (node (node (node (lf 11476787339) (lf 66526426882073) (lf 126458199326806) (lf 11476787339)) (node (lf 14765260948) (lf 127558852821158) (lf 14765260948) (lf 14765260948)) (node (lf 925745) (lf 136905641320629) (lf 925745) (lf 925745)) (node (lf 15638143177) (lf 3391851) (lf 15638143177) (lf 15638143177))) (node (node (lf 783713206178758790) (lf 136904298930329) (lf 131956831289446) (lf 783713206178758790)) (node (lf 15100813471) (lf 199018987479138) (lf 15100813471) (lf 15100813471)) (node (lf 101717107957911) (lf 909407) (lf 101717107957911) (lf 101717107957911)) (node (lf 113813011087502) (lf 3441023) (lf 113813011087502) (lf 113813011087502))) (node (node (lf 30238650327047) (lf 6510338127) (lf 30238650327047) (lf 30238650327047)) (node (lf 127004935774343) (lf 7449960551) (lf 127004935774343) (lf 127004935774343)) (node (lf 136901614182553) (lf 3490079) (lf 136901614182553) (lf 136901614182553)) (node (lf 133605361377491) (lf 119857371365406) (lf 133605361377491) (lf 133605361377491))) (node (node (lf 7895918115861830975622) (lf 123709555343520) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 61026184060967) (lf 1990771) (lf 61026184060967) (lf 61026184060967)) (node (lf 127007486189767) (lf 3547567) (lf 127007486189767) (lf 127007486189767)) (node (lf 16443416725) (lf 123157516910646) (lf 16443416725) (lf 16443416725))))) (node (node (node (node (lf 1204363) (lf 12617996333166656798742) (lf 1490998) (lf 1204363)) (node (lf 101715631349911) (lf 7651278947) (lf 101715631349911) (lf 101715631349911)) (node (lf 97318524510375) (lf 134706483716307) (lf 97318524510375) (lf 97318524510375)) (node (lf 127007486173319) (lf 3359063) (lf 127007486173319) (lf 127007486173319))) (node (node (lf 3154370575) (lf 123709622509769) (lf 128657491050586) (lf 3154370575)) (node (lf 10805829775) (lf 7517053030) (lf 10805829775) (lf 10805829775)) (node (lf 100067639189650) (lf 66527500640313) (lf 100067639189650) (lf 100067639189650)) (node (lf 119860593516682) (lf 3506545) (lf 119860593516682) (lf 119860593516682))) (node (node (lf 12013723795) (lf 120960977617098) (lf 1917034) (lf 12013723795)) (node (lf 1482921) (lf 129758144512202) (lf 1482921) (lf 1482921)) (node (lf 12282290327) (lf 8657969249) (lf 12282290327) (lf 12282290327)) (node (lf 123159329751240) (lf 100065759117336) (lf 123159329751240) (lf 123159329751240))) (node (node (lf 87421443301511) (lf 6376054863) (lf 87421443301511) (lf 87421443301511)) (node (lf 1035923583082487942) (lf 7449731119) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 12215238814) (lf 3506479) (lf 12215238814) (lf 12215238814)) (node (lf 1089988771796639890) (lf 136350046027806) (lf 1089988771796639890) (lf 1089988771796639890)))) (node (node (node (lf 2617434119) (lf 118761685926086) (lf 126457662455886) (lf 2617434119)) (node (lf 253971) (lf 16242262243) (lf 253971) (lf 253971)) (node (lf 11745452175) (lf 134156727894194) (lf 11745452175) (lf 11745452175)) (node (lf 1035945575462789254) (lf 3375457) (lf 1035945575462789254) (lf 1035945575462789254))) (node (node (lf 43432789794823) (lf 119311441666201) (lf 1785946) (lf 43432789794823)) (node (lf 2214846489) (lf 132506789404841) (lf 2214846489) (lf 2214846489)) (node (lf 1499191) (lf 136905574121688) (lf 1499191) (lf 1499191)) (node (lf 1504262754990153742) (lf 3375481) (lf 1504262754990153742) (lf 1504262754990153742))) (node (node (lf 1237015) (lf 14698561738) (lf 2031736) (lf 1237015)) (node (lf 30239724199943) (lf 132507057873069) (lf 30239724199943) (lf 30239724199943)) (node (lf 8120639543) (lf 3482023) (lf 8120639543) (lf 8120639543)) (node (lf 63228026216531) (lf 123155503644696) (lf 63228026216531) (lf 63228026216531))) (node (node (lf 118209782161559) (lf 1585337444088922144) (lf 118209782161559) (lf 118209782161559)) (node (lf 12416589993) (lf 13577380161132323209264) (lf 12416589993) (lf 12416589993)) (node (lf 3825606689) (lf 3424567) (lf 3825606689) (lf 3825606689)) (node (lf 14832804051) (lf 123156980039726) (lf 14832804051) (lf 14832804051)))) (node (node (node (lf 11208417415) (lf 1777753) (lf 1687630) (lf 11208417415)) (node (lf 14765260948) (lf 13208364209366475784230) (lf 14765260948) (lf 14765260948)) (node (lf 401455) (lf 958578) (lf 401455) (lf 401455)) (node (lf 14564335817) (lf 3539297) (lf 14564335817) (lf 14564335817))) (node (node (lf 113810124955783) (lf 136903762026649) (lf 136354475212896) (lf 113810124955783)) (node (lf 270361) (lf 136905372803241) (lf 270361) (lf 270361)) (node (lf 170427993604118) (lf 136904768684216) (lf 170427993604118) (lf 170427993604118)) (node (lf 114363102478534) (lf 3359103) (lf 114363102478534) (lf 114363102478534))) (node (node (lf 47832447000599) (lf 15101305045) (lf 47832447000599) (lf 47832447000599)) (node (lf 56078180343814) (lf 7584211047) (lf 56078180343814) (lf 56078180343814)) (node (lf 136901614297257) (lf 3359007) (lf 136901614297257) (lf 136901614297257)) (node (lf 133605092925651) (lf 1245208) (lf 133605092925651) (lf 133605092925651))) (node (node (lf 118208171532423) (lf 1013430876934635680) (lf 118208171532423) (lf 118208171532423)) (node (lf 15906218155) (lf 132506990739632) (lf 15906218155) (lf 15906218155)) (node (lf 1630279) (lf 3375425) (lf 1630279) (lf 1630279)) (node (lf 16443449557) (lf 1425454) (lf 16443449557) (lf 16443449557)))) (node (node (node (lf 13624270987) (lf 66526963769369) (lf 136353804124246) (lf 13624270987)) (node (lf 1302559) (lf 127558852591782) (lf 1302559) (lf 1302559)) (node (lf 132503030849709) (lf 136905641074869) (lf 132503030849709) (lf 132503030849709)) (node (lf 129207314800843) (lf 3539307) (lf 129207314800843) (lf 129207314800843))) (node (node (lf 1204243) (lf 136903761928345) (lf 136354877866086) (lf 1204243)) (node (lf 123705863954585) (lf 199018987479138) (lf 123705863954585) (lf 123705863954585)) (node (lf 12416639143) (lf 210015311741022) (lf 12416639143) (lf 12416639143)) (node (lf 123709085573321) (lf 3473791) (lf 123709085573321) (lf 123709085573321))) (node (node (lf 47832447049751) (lf 6510338079) (lf 47832447049751) (lf 47832447049751)) (node (lf 127005875364007) (lf 7449960527) (lf 127005875364007) (lf 127005875364007)) (node (lf 833265998702641304) (lf 3522847) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 120410953375891) (lf 123155906297886) (lf 120410953375891) (lf 120410953375891))) (node (node (lf 7896026205551489900690) (lf 1859683) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1360147563827028006) (lf 1666395641519816786) (lf 1360147563827028006) (lf 1360147563827028006)) (node (lf 127008023060679) (lf 3408207) (lf 127008023060679) (lf 127008023060679)) (node (lf 1761367) (lf 126456051843126) (lf 1761367) (lf 1761367))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xfba228c1dd041d 0xb6420744538236 0x65c0ba445585ae 0x6f40c881b888af) (w 0x10f416d83f088b3 0xb5c17283f487e3 0x9c08043f187e2 0xd5e1dc835688b7)) (q (w 0xf9a1b1c3b106c5 0xf2216c42d0122 0xd4c1bd445d803a 0x5c41a8837886f7) (w 0xa2414d445f86ba 0x8be117817488c3 0xe3a1b0c3b906c1 0xedc19f446386ae))) (q (q (w 0xee41d7435586aa 0x119e1dc838e88cb 0xcfc1c783b9076d 0x11941b543b784e2) (w 0x11a60cf824688cb 0x6ea235c0ed0571 0x115c0dd446d8022 0x11c61a9835e88df)) (q (w 0x5c2239c0d101fd 0xf0419f44758232 0xcfc1a983c28783 0xe941ad435f86be) (w 0x1b4109447786ca 0xb5416e843c88f3 0x96412d841888f7 0x106c130842288fb)))) (q (q (q (w 0x97c1ee447d88fa 0x9941ef447f84b2 0xbba23fc47f0846 0x5c41388327864e) (w 0x12061bb838f0742 0x84a241c14f0261 0x49a242c191032e 0x7b422b41298252)) (q (w 0x121e125827904f6 0xe4a244c23b04f9 0x12361bc848b872a 0x9f21c1c3a50705) (w 0xe541c2448f838a 0xdba1b3c367070b 0x984210434d869a 0x6fc0ba4491885e))) (q (q (w 0x12560c181b68927 0x8ba1dec3bd067d 0x99c20c4225844a 0xcc205422f84c6) (w 0xd3c1b244198012 0x24019840c892f 0x974133841a8933 0xfa4134842084cf)) (q (w 0x10e412c842e8937 0x127e1dc836a893b 0xe22250c35106e5 0x128e1ac83898762) (w 0xd621c3c3b9070d 0xe941df43b9869a 0xd96081833f06ca 0x10121a9c35306d1))))) (q (q (q (q (w 0xda61fe83f90432 0xd721d2c387071d 0x53c21b435d86a2 0xe4c13744a587fa) (w 0x9440ba435186a2 0x12a616d844a894f 0xb22255c1df0421 0xe0c1ad44ad8512)) (q (w 0xd041a3843686b7 0xd8e1b1836e8707 0x6ec0db801f0079 0xf9416a83e286df) (w 0x117e22f80a2895f 0x10ca258c28107c5 0x11dc05144b38502 0x3b417d44b58206))) (q (q (w 0xb5c22144b781d2 0xd7c05144b985ba 0x10d41a1844886bf 0x67417d43838706) (w 0x65c0e544bb832e 0xe8e1a783a2897b 0x12fe22182e107e9 0x12fc16d82d507e5)) (q (w 0xfbc170843287e7 0x12fe0c381ba87df 0xeaa260c11702e1 0xed41b643ab8762) (w 0xebc196436d8752 0x1dc03880088987 0x10341318422898b 0xea61da83a8898f)))) (q (q (q (w 0xf52264c0190375 0x10e2265c14d029e 0x102a266c41704ba 0x131e263825904ba) (w 0xf2a267c1c102e9 0x34414b44d1829a 0xd3e1a78370852f 0xb321b8c19f0379)) (q (w 0x1022269c01d003e 0x5c226ac40d04b6 0x99c26a44d7829e 0xd3e1a7839a84cf) (w 0x79a1cdc3b50739 0xa0415f439d83e2 0x13560678000876b 0xdc24c82590831))) (q (q (w 0x10920d5c4c70356 0x124a20cc43104b2 0x70c13a442584a2 0x136601b80088933) (w 0xfd226dc19f049d 0x3ec08c83f5822e 0xfd608e83f489bb 0x89c26fc17b0425)) (q (w 0x138e0ee824e89c3 0x6f21ccc3b10731 0x7d40ba43b18306 0x139e242821109cb) (w 0x842274c17b036d 0x13b60c684eb8326 0x13be110822702e9 0x9ea278c1850429)))))) (q (q (q (q (q (w 0x7d412544f3817a 0xd8c07f44f582ea 0x8e40ba4363826a 0x13e60c9817489ef) (w 0xc8227dc1ef02e9 0x13f61978337025a 0x5ec12684fb09cd 0x13fe0ee824a89cf)) (q (w 0x4d2280c0a504f1 0x4021a7c295069e 0x70c0db4503892e 0x141e0e281748a0b) (w 0x8bc20582610811 0x9ec0cb8278845f 0xe9e1ca83a68813 0xc32205c22508f1))) (q (q (w 0x764125847983f6 0x142e0cf81b68a13 0xa7a275c4eb0429 0xc32286c1990322) (w 0xee4051450f8512 0xaac17d43b98266 0x8ec11a81748a23 0x45415182fa8a27)) (q (w 0x14560a98171065a 0xb4227bc23309ed 0x145e17d82f501f2 0xe4a28cc1830429) (w 0x12841c54393874e 0xabc14e43a78266 0xeec19f40db81b6 0xeee0948332855f)))) (q (q (q (w 0xcba1b5c46706d5 0xefc19f446785e2 0xe2e1ca838a877f 0xf0c1bac37d06e9) (w 0x8421bec33f0266 0x6da1cac20f0032 0x83a250c1b9002a 0x63a0c6c395031a)) (q (w 0xcda250c1b70942 0x146e159829d01d6 0x62a09cc139061d 0xa6c28ec29d0036) (w 0x61e0c382a08a3f 0x11ae14d846b0541 0xc8a290c2ab065d 0x148e18683130256))) (q (q (w 0xcca292c2290319 0x17c0994527846e 0xb1c01081a68a53 0x60c107452b8592) (w 0x14be15582f48a5b 0x11fa298c14d02e1 0xcc26c41ab8356 0x12061a2848088ff)) (q (w 0x4a219fc3c3067d 0x12c187413d827a 0xd541bb43c383ca 0x14ce1ba813289b3) (w 0xc4a23cc1ef08f1 0x148229ac30f03e2 0x1240f245378636 0x136626c81708a73))))) (q (q (q (q (w 0x14da29dc2ab0a2d 0x764125453d8466 0xb3407b82d28a7f 0x84a2a1c2c70a83) (w 0x15c1024545809e 0x4e00980088a8f 0x9322a4c01f0011 0x754125454b833e)) (q (w 0x153e0cf85428a9b 0x25a2a8c0690421 0x1240f4455383e6 0x5fc2aac213041e) (w 0x5fc156829a8aaf 0x155e0b985568ab3 0x84a2adc17f0535 0x1a4109455d82fe))) (q (q (w 0x158614485228abf 0x9322b1c289058d 0x65414e4565834a 0x62410945678542) (w 0x15ae1bb81708ad3 0x9e22b6c50704f5 0x145a2b7c56d0442 0x9540ba4571855a)) (q (w 0xd461a883c08ae7 0xa7414d801b01c9 0x146c19b813f0aeb 0xad40ba4577853a) (w 0x15ee11181748af3 0xac414d457d845a 0x156e158855a8aff 0x160614d81930a3d)))) (q (q (q (w 0x8fe11f823702e9 0x14842c1c1fb09f9 0x7d422b45858556 0x5cc15a84fc88af) (w 0x5cc0cc84fc8b0f 0x162e075815e8b13 0xcda0aac1550665 0x2b404c415782ae)) (q (w 0x55618e81548133 0xc4a2c6c51b0ae9 0x65c2b8458f83c6 0x164e0ac83328b23) (w 0x156a1e1c3c30619 0xa242bb45958512 0x165e0c1829a8aef 0x3ca2ccc1ed08d1))) (q (q (w 0x11b4109459b81ee 0x7c40ba446d830a 0x7ec0f884688b3b 0x151e10d85468b3f) (w 0x6ea2cfc59f08cd 0x60c24a846d0a92 0x16862b9824c8a93 0x60c2a480490425)) (q (w 0x740dc45498a5a 0x16622d1c1a3059a 0x17c051459983ea 0x169e18d830c8b4b) (w 0x5d40e082b50a2d 0x13a60e084e88b53 0xbea2bbc2ab0aed 0x38c0c345ab81de))))))) (q (q (q (q (q (q (w 0x16be0f1824a8b5b 0x14b22d8c1ed03d1 0x16ce0c182130092 0x16d614d819d08d5) (w 0x16de159815d066d 0x8122bfc17d0afd 0x13404b45b9839e 0x157e112855e8b77)) (q (w 0x222dec0ad0139 0x5ec10745bf8342 0x170e0fb83308b83 0x11aa2e2c1fb02e9) (w 0x12400445c78512 0x84a2e5c0170b93 0x8ac10945cd830a 0x8540da824e8b9f))) (q (q (w 0x54c20241b583be 0x174e14482cc8ba3 0x61410981ed08dd 0x95c0ba44f189e2) (w 0xc322ebc2750bab 0xa242ecc1f703da 0x177601a81bc8bb7 0x6ea2efc1ed03c9)) (q (w 0x7b429c403b8076 0x158c14485408a73 0x17860ce81748a83 0x178e14485db0b02) (w 0x6da2c1c583065d 0xc5419a45e58382 0xbfc1b681348bcf 0xcbc19b83150296)))) (q (q (q (w 0x83c2e5821285ff 0xfa412f843886db 0x17a603b800884bf 0xc342f5c12b024d) (w 0x13b410a45ed8626 0x17be0ee831289db 0x774186812b0625 0x17c409383128be3)) (q (w 0x59412f45f183ba 0xa8407680e48be7 0x135408145f58536 0xc141d684d586a6) (w 0x10ac08b85f504fe 0x6ac01b803f03c2 0x7340f6846f0046 0x97c19e85190426))) (q (q (w 0x131c0c185f307da 0xe7a215c3fb08fa 0x68c21382bf0a66 0xf340de827f029a) (w 0x1a426280a90bea 0xfec215804f00ee 0x97c19e818302c6 0xe7e2f9847d098e)) (q (w 0x5c41bb849f0261 0xf3405c814d022e 0xfec068833b044a 0xd8407f442b82c6) (w 0xcf419d817106ee 0x2aa19dc11701a2 0x154404680450356 0x52c0a683cd00d2))))) (q (q (q (q (w 0x1064215816307f6 0x108c2f983ed073e 0x2ec19d825f08fa 0x108c12f816307f6) (w 0xe7c20c85f307da 0x236055825e808b 0x11602282590871 0xb1a0d5c33d06c5)) (q (w 0x13d212cc2cd0b36 0xa8219dc21109d6 0x2a412f433d8306 0x97c23f84cc86c3) (w 0xd8c0da842086c7 0x133421c825b008a 0x23604681b586c2 0xd8621c825b09a1))) (q (q (w 0x10741fa80d10355 0x6ae1f5850d0382 0x15cc0ba85530495 0x641b081bb0356) (w 0x11412f8067002e 0x17cc133804f036a 0x16820d5c43904b6 0xd860de81b90322)) (q (w 0x6ac1fc43638342 0x99c1b1800900ea 0x10e412d804504be 0x2203ac08d036a) (w 0x15cc12541ab86c6 0x6ae03b81aa84cf 0x105a1cfc17f02e9 0x97c04680750356)))) (q (q (q (w 0x6d421c825d008a 0x2ac0388420808b 0x96c12f81b5008a 0x60c2fa40458872) (w 0x236069800080eb 0x6840dc84e70379 0xcec0ef84f10012 0xea418140d3814a)) (q (w 0x6d61a980fe8357 0x52c0a88337087d 0x97c06980448373 0x97608c853081a7) (w 0x5d2181c183053d 0x34c24e43a989be 0x77c19d40d3899a 0x114053825e879b))) (q (q (w 0x7bc126404581a6 0x10c2069c24f03ce 0x114210425f81a2 0x11412d8438808b) (w 0xfae155829c808b 0x15d42c680eb0b85 0x95c24943ed853a 0xfee13c827d07f3)) (q (w 0x10ba20cc49304f9 0xdc25f441d84c2 0x10ae25d8174806f 0xbd221fc195031d) (w 0x178419842f5856a 0xc3c186804b0252 0x9c1ed447d8bb2 0x97c1fe447f8056)))))) (q (q (q (q (q (w 0x127616782c884bf 0x112a25dc05f0771 0x11f41dd44c58692 0xeee187830d0096) (w 0x11f60cb81990669 0xa82168c2d105ed 0x7bc0f244c78512 0x134628382fa899b)) (q (w 0xffa0f0c1e109d9 0xb6c17743ff8502 0x176423c827489bf 0xbae15282ea89cf) (w 0x13b60b985070ae1 0xc1217bc2ab05ed 0xadc2d544f18756 0x14c6283827489eb))) (q (q (w 0x4e614481390775 0x15460ce819308c1 0x222a9c1f30135 0xac40ba459b834a) (w 0x170e06482d28b57 0x10e20a3c1470425 0x66415c45e18696 0x86410e83ce8be7)) (q (w 0xf5410d84368bef 0x87c1e543d58bee 0x6642e2441b8836 0x107a2e2c27d04f2) (w 0x6321eac3d50836 0x123a20dc20f032a 0x70c23f441f8a26 0x11c0a185ea891f)))) (q (q (q (w 0x17640eb8211061a 0x7dc21541438a6a 0xb420fbc3370662 0x2ec1ef42d1856e) (w 0x94c243442b8162 0x17de17081008bd7 0xbd229cc20b0a71 0x9842dc45f98382)) (q (w 0x169613485a484c3 0x1452168c0c505a1 0x140414515868a 0x96c2a3407f80fe) (w 0x96e17082bc8107 0xc3a12ec34904b9 0x147215ec5350646 0xd82191c4610512))) (q (q (w 0x5e4220451d833e 0x159c15c4547882e 0xa9422745b9853a 0x8407945fb8882) (w 0xc82010c2c9058e 0x7741ca42c983e2 0x8540c984e4872b 0x87413042158422)) (q (w 0x6640cb833684c3 0x12860cf84a08bfb 0xaac2c683ed09f1 0xb94170843a87db) (w 0x1636155857489f3 0xf2e02f80530795 0xeda1a7c0d1069d 0xd9c0d745ff8686))))) (q (q (q (q (w 0x6d419f43678202 0xcee0ee833a836b 0x6760ca819d08a1 0x11c00481a10835) (w 0xe5422883110532 0x5d427281fb08f2 0x92c19d84e3033a 0x17c09a419d83ba)) (q (w 0x108e048842283f7 0x117a300c0310819 0xcda301c117004e 0x171611e83330b8a) (w 0x17dc20080d10875 0xb8420846058206 0x53c26c460785ce 0x122605f848889b3))) (q (q (w 0x362070c0e1030d 0x36607f8101001a 0x172a0c3c00f01ad 0xaac19846098342) (w 0x182e11e83328663 0x792306c2a30539 0x141a307c3130a6a 0x17400046118a7a)) (q (w 0x184e289827880bb 0x9e230ac2b509a1 0xd8230bc56d0466 0xfb4230461989a6) (w 0x23c00043ed8512 0x17602c805c8c37 0xc0230ec4f704f9 0xa0e14183018632)))) (q (q (q (w 0x402016c02d0001 0x3e4165431988ee 0x18c00440f581ea 0xc5e18b832880c7) (w 0xa7a194c35301b1 0xe6c15f44778326 0x187e14082af057f 0x10ea2c7c1250b1d)) (q (w 0x135a21dc47b0972 0xb84223447b822e 0xa5e0bc82968973 0xc26184830b0775) (w 0x135e16f82d50825 0x188617382e5081d 0xf1e26585d1078d 0x105a2e8c0310145))) (q (q (w 0xaac1f6462385ce 0xb94068836487db 0xb9c16d841286cb 0x189e048842e8c4b) (w 0x16c314c0610001 0x18b615583368c57 0x32a317c15b0195 0xa241f9412b8256)) (q (w 0x53c227463187e2 0x18d601884168c67 0xd1416d811909b1 0x56c18e83328c6f) (w 0x53c10c832c8c73 0x73c182434b8696 0xc3c02581288c77 0x24c000404b861a)))))))) (q (q (q (q (q (q (q (w 0x4a604883e88127 0xfa2187c11b07c9 0x2e41e2463d8c4e 0x244214463f816a) (w 0xf5c10f844e8853 0xf5c10d84208c83 0x190e0cf82588437 0x150a213c091084d)) (q (w 0x1102185c24f0616 0x9c051464585ca 0x19262da82128c8f 0x192e03980790011) (w 0x1252324c1830c91 0x17cc29685570c12 0x60c2cb85b508d6 0x60c109446b8b72))) (q (q (w 0x130e1aa84c28aaf 0xa96152811b09bd 0x11d22dac645076d 0xd0417543498692) (w 0xa5e171829685d7 0x12ea152c3410549 0x5cc30a426984d2 0x11d605886028683)) (q (w 0x187a1b3c2e706cd 0xb5c17544bb85ba 0x16260cb858885d7 0x181223dc34508f5) (w 0xd1426c460389f2 0x18160b981c689b3 0x8d613c82350ad9 0x11022b6c2190841)))) (q (q (q (w 0x104a16bc44b05ae 0x104e22a843d05c6 0xb7622382dd0881 0x10e222ac2e3082d) (w 0xb54223456d8ada 0x5dc2a246098896 0x1924076846a8a8b 0x105a235c597067a)) (q (w 0x1154220461585b2 0x138e0d284e288ab 0xfa2255c0730955 0xf6a30fc0b502c6) (w 0x7f404d43db816a 0x19260b1863c83fb 0xfda04bc0c3012d 0x16d41fb40c382c2))) (q (q (w 0x11341da84468b6b 0xabc1cd84f90882 0x166c12743b589f2 0x85c10c84210956) (w 0xb9c1b0840e8c9b 0x694269835105ca 0x108425583b50012 0xa342da82170432)) (q (w 0x6960b0864907ee 0xe2c10185bf0a8d 0xed621082190782 0xfdc1da859b09f1) (w 0x7340f181dd02c2 0x19240d2824b049a 0xa2c12a8522876b 0x86421081dd0c9a))))) (q (q (q (q (w 0xed432481a5076e 0x6960b083f70c8a 0x6921dac4cf036d 0x58c21541a58c3e) (w 0x12ae0cf85a0881f 0x9ae1f4826b082d 0x996217826507d1 0x98e2178263082d)) (q (w 0x134e0d082530499 0x5d22a3c01f0375 0x16cc004459b83ae 0x11427782748b67) (w 0x187e0ea84928b6b 0x92a2dac5b50935 0x9ac02285b50c3e 0x11412982650936))) (q (q (w 0x11405e826584ca 0x13cc2ea804484d7 0x9f224dc265008a 0x126c1138265017a) (w 0x6ea117c22f008a 0x89c0bd827d014e 0x126c0228265045e 0x112053c41d0842)) (q (w 0x94c204422784a6 0x9ac053849b008a 0x8be1cf8450814f 0xb42132c2ab0b01) (w 0x1634155829d01d2 0xb4605f8278853b 0x8a429b81d70a49 0x29c1fc8044873f)))) (q (q (q (w 0x13bc13c40a784c6 0x124402280a704d6 0x98e2ea8278814f 0xfda1fcc16500e9) (w 0x121c022441d82ca 0x89c0534045814e 0x29c1358044814f 0x29e253853e808b)) (q (w 0xd9a113c25304f1 0x9ae02284170056 0xd9e26b82d90885 0x18fc1e780af07bd) (w 0xf6e1ed840c815f 0x1032221c0b50865 0x110c1f1440d8176 0x114605d84328887))) (q (q (w 0xf3a248c31d0a41 0x9aa1e7c0bb016e 0x9ae0b283f7022e 0x18f20abc2b702ad) (w 0xd9c208426b84d6 0x11c09e436789ae 0x10460a3850c827b 0x113a24dc3c702e1)) (q (w 0x7d40c64345868a 0x34420144d783de 0x2d41f3443d887a 0xb7c22344f3886e) (w 0x11405145b5882e 0x80e02282028147 0x9ba138c04504e1 0x114103426f808a)))))) (q (q (q (q (q (w 0x8260228208840f 0x1202102c0450409 0x1140d74481808a 0x6c602281b0835f) (w 0x12d21afc04506bd 0x11422f44b5808a 0xee602283b888bf 0xdf21dbc045076d)) (q (w 0x1141aa437d808a 0xcfe022833e86ab 0xaba1dec0450779 0x1141e042af808a) (w 0xefe02283be8783 0x13621a8c04506a1 0x1142ff44d9808a 0x12ee02284ba8bff))) (q (q (w 0xd920dac0450369 0x11423a4365808a 0x187e022863688eb 0x130a31bc0450c8d) (w 0x1140d244c3808a 0x11602285d0834b 0x105a2e8c3a70409 0x3bc065402b8056)) (q (w 0x3e41978337063a 0x3be1a082f5056a 0xbe217ac4f70a61 0xf5a07ac2cf01ea) (w 0x17c02a840702b2 0x15c1a7841c82b3 0x2fc1eb8163080e 0x52c15183390252)))) (q (q (q (w 0x11040bc832f0666 0xc6c21084170a7a 0x9e40b98499073e 0x4a622682f50466) (w 0xbd4094853f085d 0x3bc2ea8129889a 0x8e42ea40ef889a 0x1752077c12901de)) (q (w 0x4a407781c5838a 0x4a6251820881df 0x28a119c2f10a55 0xaa417742398052) (w 0xbbe2a281b08553 0x1484316812d0591 0x4b6096815e8593 0x9c217ac1770361))) (q (q (w 0xe3c137431d891a 0x1e603c85cc8683 0xcdc19982b50b39 0xd6e1ad81b0869f) (w 0x1f218cc3190145 0x21cfc003000e 0x28c0818041001e 0x1462007c47106a6)) (q (w 0xad417d410383be 0x14bc07c8510891b 0xc7618e84c081f3 0x135229ec2cf05ed) (w 0x11c405144d582da 0xd340fd453f871a 0x64c28541fb86b2 0x46c22d4193832e))))) (q (q (q (q (w 0x6a40de435985b6 0x116e27b85208353 0x15162f084f70689 0xbf42a285830931) (w 0x17841a284c501de 0xad40e185d68b3b 0x13142f083450b3a 0x2fc1f4459d8a8a)) (q (w 0x178402b805f07ae 0x9d42c385d48b9b 0x15142f080ef05fa 0x160a31fc345098a) (w 0x92c217458385fa 0x18fa323c1cd039e 0x7162f084c5038a 0x131407786470411))) (q (q (w 0xe041c485e1068a 0x10bc1a7824a8703 0x58c1f4809102b2 0xd141c085cd080e) (w 0x151413c84c50842 0x105c19c81b10bc2 0x101a1c0c1c50b3a 0x33409f823903f6)) (q (w 0x18b414f814b02b2 0x2b421083450556 0x5dc2a281c504f2 0x178426280290702) (w 0x5e4220859d082e 0x105c21080290702 0xc7c2c5413f8b3a 0xaac290862d053e)))) (q (q (q (w 0xd140bb81790882 0x167420b84210a8a 0x1784262863f0a0e 0x59401583f682b3) (w 0x58c0ac83810057 0x167409f83e9017e 0x17842a281c504f2 0x17840e1802a827f)) (q (w 0xafc1bf402b898a 0xfa20acc2810672 0x5640d780290056 0x3bc22084170672) (w 0xd142f084c50386 0xac29584468057 0x14940ea81f108ce 0x3bc17e8587051a))) (q (q (w 0x70c1a28545027e 0xae2f084c50a0e 0xce4014835b0471 0x56405283e882b3) (w 0x844107804f02ee 0xbf4056802b0592 0xd142a2813f01de 0x178426281c3082e)) (q (w 0x15bc2c284d68057 0x161c0e185070056 0x178407782fd027e 0x175c26283450a8a) (w 0x3bc17e85450b0e 0xae2f084c5068a 0x812077c4f5066d 0xaac28f413f8946))))))) (q (q (q (q (q (q (w 0x6be1aa856a82b3 0x71628f81910535 0x8120fdc3a3077d 0xc9a14fc21d00aa) (w 0xafe1df81af0746 0x82218fc0c10139 0x6ac15743278716 0x107c2ea82348357)) (q (w 0xcbc0968336846b 0x8d60608234825b 0x4a19cc2e508e5 0x1684127850d03c6) (w 0xefa009c1b7037a 0xcd41c18105092e 0x18c406680e501d6 0xfdc0e081990a1a))) (q (q (w 0x10942d0824f060e 0x4c00185f508ae 0x4e0de8023036e 0xcd61bb83af0a29) (w 0x6ba157c02b055d 0x3fa1a2c02b095e 0xe9c10340ff8232 0x186a1adc21d00ae)) (q (w 0x1741af437f805e 0x9430d43818056 0x68c07882cc804b 0xdfe1bf8380859b) (w 0x18621c0c17d0bc9 0x67c22c4383833e 0x18e03580628713 0x1692035c14d0269)))) (q (q (q (w 0x1f21d1c05f0252 0x10c2114c2290c16 0xac1e0441f8966 0xccc0f881e88783) (w 0x8a419941e98b62 0xec40d1828e8453 0x13dc19b43b1867a 0xf7c16d84b488b3)) (q (w 0x9c2229c43508a6 0xadc17d44678432 0x128e1a3826e88e7 0xd020d2c3430349) (w 0x5441ad4341868e 0xd1e001836e82a3 0x3fa0d2c3250349 0x70c11940ff85b6))) (q (q (w 0xd6e11883948467 0x83a257c14f07b1 0xa41f444b3860e 0x131600f85a0896b) (w 0x9c209ec13d0621 0x14aa26bc1ff0436 0x12bc1f344f585a6 0x100c0a784488a4b)) (q (w 0x15ae044809a8a8b 0xf7a2c5c11d07c9 0xcd4225459d8c02 0x6842d045b187ae) (w 0x80e1d282028b9b 0xa5a090c12108e5 0x151c2744287850e 0x108214bc17b099e))))) (q (q (q (q (w 0xe5610b8219072a 0xfda239c4e50b09 0x87419a410b8216 0x1374058800e843b) (w 0x6ec00f85b28a8f 0x782236c46d092a 0xbf42c341e1800a 0x178602d81368b0f)) (q (w 0x12360ba84cf0919 0x16860cf81c10b41 0x5fc2a8836d0acd 0x12c199436d8512) (w 0xffe1ff84008097 0x5d22f2c219076d 0x6c20c9c5990326 0x6fc13b4599870a))) (q (q (w 0x68c2ee42778476 0x176c2a881748c03 0xb6c0fd84de8aa3 0x45c013800e83f7) (w 0xf7605883dc89bf 0x6ba2edc02707c9 0xfa21fac3f507e2 0x182e00581630c36)) (q (w 0xeda264c0110991 0xac19f43b78056 0x136a26fc4df0c33 0x65c208463f8092) (w 0x67c0c184950956 0x10461a7820e832f 0x191e08c82db035d 0xafe08c82bf0bfd)))) (q (q (q (w 0xe8e0bb80230745 0x17b22e8c1cf0ba1 0x1562324c5f5041a 0x145c0ba81910966) (w 0x14dc29081750b2a 0xcca259c2ab0afa 0x75c18d8211027a 0x3be15b80ee827b)) (q (w 0x28a15bc59b0a59 0xe0c3214025804a 0x54c10f831c8a2f 0xac0d740b98172) (w 0x4ca18ec117035f 0xcfe19f837500a6 0x67c0c280390379 0xdf6015837c830b))) (q (q (w 0x8e214bc173052d 0x1132014c02905de 0x4f40ba4239898e 0x17bc22642ef8afa) (w 0xd0e1a18270898f 0x97c02f802708a5 0x141c30e425f87fa 0x14c1eb425784ae)) (q (w 0xc4e189844c80a7 0xa0a053c0a70899 0xac423b44538756 0x7860f0844c88ef) (w 0xd16292858b0689 0x124607c84910195 0xf122acc2d90895 0xc8a1e2c0b70162)))))) (q (q (q (q (q (w 0x9222c5c2890466 0x1132124c1a10ae6 0x77422644ad895a 0xc36186844c83bb) (w 0x1132188c3110899 0xbf419042898512 0xa3e17e828e8643 0x5c2183c3070899)) (q (w 0xac13841718056 0xcae015832a84e3 0x1132196c02b0659 0x76422641d783ae) (w 0x76e0ed844c83b3 0x7aa0f3c2fd03cd 0x78c22641eb85fa 0xbb601582ec83c7))) (q (q (w 0x1132137c02b04dd 0x494226431b8636 0xd7e015835e824b 0xe7222fc02b08bd) (w 0xbf4146439d85fa 0x13f617e84fc851b 0x1132284c5090899 0x158422645238a46)) (q (w 0x155617e85548ac3 0x113229bc5370899 0xac1aa446188c2 0xef601583bc86ab) (w 0x11321dfc02b077d 0x14d4226447988f2 0x161617e85848a6b 0x11322bbc5770899)))) (q (q (q (w 0xbf42c445638ac6 0xf0e1e1844c8b13 0x11320aac1550899 0x176422645958b8e) (w 0x16be2d7844c8b37 0x11322e3c5f10899 0x150422643bb8776 0x17662f1844c8a83)) (q (w 0x113209cc1390899 0xaf422644e789ce 0xc8e191844c857b 0x11321a8c02b06a1) (w 0x17b422641438286 0x6760ce844c8bc7 0x113219dc33b0899 0xfb422645ed8c1e))) (q (q (w 0xc5e015831687db 0x12ea2e9c5d30899 0xac0da44bb8056 0x130601584c0836b) (w 0x11321b2c02b06c9 0xac23a45ef8c62 0x11ae17e846a88eb 0x1132287c50f0899)) (q (w 0xac261430b8616 0x163e2c7844c8987 0x113224dc02b0935 0xc24226422f845e) (w 0xb2617e82c88613 0x1132154c02b0551 0xac23340138026 0x135e01584d688cf))))) (q (q (q (q (w 0x11320f4c2fd03d1 0xac0d5435b86b6 0xec617e83b08357 0x34a2d3c5a70899) (w 0x13fc22640d385fa 0xe561ca844c89ff 0x1132271c4e30899 0xbf4239436d86da)) (q (w 0x11ce2a8844c85fb 0x191a05cc02b0171 0xac1fa45518056 0xafe01582be87eb) (w 0x11320fdc02b03f5 0x184422645f18c92 0xade15b844c8c1f 0x113209ec13d0899))) (q (q (w 0x12c22644b38966 0xcfe015833e8097 0x1132015c02b0bc9 0x124422642ef85de) (w 0x179631c844c8923 0x10e2226c58b0899 0xd4421c458b8c82 0xb8617083f68c23)) (q (w 0x100620082d50805 0x9c22f5c0bd0bd5 0x8f42f24631871e 0x18e6011835e8bcb) (w 0x83c23681d70925 0x1906129826a88db 0x190e07782b50259 0x31417b811f0b19)))) (q (q (q (w 0x1636013836485ef 0x4c2137c38f04dd 0x101a0c3c133030e 0x4fc051464782c6) (w 0x131c023833a827f 0x54422740478b8e 0x4ca0a8c40707ae 0xe941a1433b82d6)) (q (w 0x131e0a58170874b 0xf5a041c1cf0105 0x161a035c40700d6 0x16320acc15904ca) (w 0x45c28141cf8236 0x82c2364265877e 0xa5c0ba446d8306 0xfc42a38618852f))) (q (q (w 0x140e1da83f70046 0x174c05783f30631 0x1bc027850308da 0x82c03c845d0046) (w 0xfa40b083f709ba 0x10642154319876a 0x65c1f94419815a 0x155420c835f07e2)) (q (w 0x13c1da81610632 0x65e01183e90416 0x52c0a982290891 0x25c1eb850508be) (w 0xfdc037804f05b6 0x7cc0f881ef06be 0x1241058079032e 0x8c1f485dd009e))))))))) (q (q (q (q (q (q (q (q (w 0x137428280968453 0x17741fb85bd0452 0x65c0f781f300de 0xf60b0803c832f) (w 0x6f41058079032e 0x9e013835e832f 0x8a627c81a30011 0x143415b4319804e)) (q (w 0x16cc0a383b18762 0x65c0dd83c50632 0xfa4105807900de 0xc66061804f0092) (w 0x1e418c801f0079 0x9a00fc1970416 0xdc40b083f709f2 0x124027807d0022))) (q (q (w 0x18f4031801f07d2 0x9c1708426807b 0x7ac11c816107ee 0x14340ec817480c7) (w 0xa841b884c9051e 0x2403180798022 0xfa4024804f007a 0xfa405885cb003e)) (q (w 0x18e1298612807b 0x16f20cbc0ad0856 0xa8626681e503e6 0x133404d4197832e) (w 0x12400f81e503e6 0x106631c81bc8633 0x7641da83f3009e 0x1241f4839f032e)))) (q (q (q (w 0xc640d085dd003e 0x86409f4427807a 0x111424c802307de 0x106417083f3037a) (w 0xe740f681ef0b26 0x734027842703ce 0x17741f4839f032e 0xf418c84210342)) (q (w 0xf0209fc01f0092 0x704069835d0bde 0xe0c01184c50146 0x177409f83710a16) (w 0xe7c0cb83190342 0x124027801f007a 0xc9c1e0401f87d2 0x824011853e807b))) (q (q (w 0x6840bb81cd06c2 0x94c215413f8842 0x684126813f032f 0x7c10683e9009e) (w 0x7cc266831e827f 0x4a431b41c183ca 0x7340b0842107ee 0x4fc0e0842b02ee)) (q (w 0x6403e83e9009e 0x2400f820d0092 0x7e024801f0032 0x109428980c104f1) (w 0x124042807f0992 0x21c04e407d803e 0x6f4122807f0666 0x7cc1ce807f047e))))) (q (q (q (q (w 0x21400c801103ce 0x1842094c01f0092 0x764267843b0856 0x132403e83710252) (w 0x12404280110032 0x15b42274129803e 0xf041c58205027f 0x734027843b0842)) (q (w 0xdc426481d9099e 0x12404280110032 0x1f603e8129003e 0x91403e855303cd) (w 0x2140088019037a 0x81203ec01f0092 0x10cc094c219074a 0x1e403e41e7888a))) (q (q (w 0x1240428019002e 0x1240e04079803e 0x1f600f807f00f2 0x21403e81cb0991) (w 0x1e40f28173003e 0x4a4216407d8092 0xbcc162811280ff 0x108c03f832f0096)) (q (w 0x13c26481bd0856 0x59c0088019002e 0x177c24c8421039a 0x13340f281f100fa) (w 0x124042807903d6 0xc0d4404b803e 0xfa203ec0110032 0x7c042807d0096)))) (q (q (q (w 0xb4a025c04900f2 0xb2c28680e5018a 0x180400e84c5051a 0x142c1b8819f0706) (w 0x67c00883b50012 0x18f40ee81d506e2 0x12c106801f0092 0x124008800880f3)) (q (w 0x1f615182fe8023 0x12c10680110379 0x34403e83e680ff 0xf8415281fb0502) (w 0xf641f183e5061e 0x176c05980a280fb 0x2cc0134085886a 0x73c20340a38862))) (q (q (w 0xd7403e80850146 0x1d41aa83c10742 0xc2ee83f707e6 0x73402783b500fe) (w 0x754106820b003e 0x1e402581dd051e 0xeac1ff830480eb 0x13c41de407d877a)) (q (w 0xcdc0a5837c80ff 0x2161e9821f088a 0xa041e881b90265 0x1fc20f8271010a) (w 0xe3c027806d015e 0x10ec30c837506aa 0x1f4004828f067a 0x10ec00881bb0332)))))) (q (q (q (q (q (w 0x8341058049039a 0x172c19e81d502ea 0x1e414780750342 0x1e602581dd003e) (w 0x1e426784c90011 0x1d40d081d50092 0x125c1df40758096 0x1f60a7837c80f3)) (q (w 0x112a03ac0750c79 0x1fe30c835306b2 0x26a042c4cf0991 0x124c0f981bf09f6) (w 0x12c10680110376 0x9c1a2401180ea 0x9e0e183f707e6 0x28e1f285250aa1))) (q (q (w 0xd7c16d854508e9 0x68c0de80230146 0x7bc13c80ad004e 0xd1c1fb84930386) (w 0x7c008820d009e 0x9e025820b00ea 0x12c008820d068d 0x7a404382788147)) (q (w 0x124c0ea81d703de 0x12c10580270146 0x44001807b00ea 0xc7a013c049003e) (w 0x6fc24984fb03e6 0x1ec01380350376 0x83403a80110006 0x46024801f0096)))) (q (q (q (w 0x124c0f781ed0a01 0x129c2ef40278022 0x2fc244827d04f6 0x9f2025c0490102) (w 0x9c008820b014a 0x1d4264804a80eb 0x440b180270022 0x12e1c38630804f)) (q (w 0x133203ac1630021 0x9c21c407b848a 0x4403b83f8810f 0x12c10240a380ea) (w 0x734027842107aa 0x7bc04d404b804e 0xc7204dc4cf03e6 0xec05fc3f70452))) (q (q (w 0x12414780a30136 0x44025820d00ee 0x75c14b80088147 0x12402580770146) (w 0x152405f404b8022 0x82c106809b0076 0xee008804900ee 0x148420e84f90639)) (q (w 0x20404281ed03e2 0x44024804b0076 0x107201dc08700ea 0x7b41a7404b8982) (w 0x1d40248081010a 0x82c10684108103 0xec0a583c70102 0xd3c1e3403b80ea))))) (q (q (q (q (w 0xe5c1bd804b0296 0x1d4008842109ae 0xec0cf8539010e 0x12401d81a30bd2) (w 0x1dc2e4403b8022 0x13c035404b8022 0x10f412e83d080d7 0xd34203806b01a2)) (q (w 0x10741aa8377077a 0x1ae00880750876 0x3ac1bb847d0935 0x17bc07284dd06aa) (w 0xc1c15b816507ee 0x15241d883f9051e 0x82c03b807500d6 0x68c008804b0066))) (q (q (w 0x81201dc03b0096 0x135c1c783870436 0x13c043803b0842 0x29404a403b839a) (w 0x1a403d81e503e6 0x16fc02480110076 0x44024803b00ce 0x4405483608077)) (q (w 0x111a035c03b0097 0x14dc0f3408185c2 0xf40b283f305c2 0x9c00881cd009e) (w 0x7ac21081770a72 0x1ac0f28173031e 0x21600c820d0092 0x31c2ba82f10b85)))) (q (q (q (w 0x3c429a85a3024e 0x174c14485630012 0x7940b9818f010a 0x124106801903d6) (w 0x66035803b00ea 0xec00c80a90379 0x9c1e740198022 0x4400c8067004f)) (q (w 0x9c00c403b8b92 0x1a402482a0804f 0x4600c8011004e 0xec00881a10095) (w 0x83a00cc5c10023 0xd6421e40278022 0x12609f832c8077 0x5e401e804303a5))) (q (q (w 0x14b40088556807b 0x136a025c57d0087 0xe641de406783ba 0x1d6144851680d7) (w 0x2160ee82530495 0x32a043c1d90b4d 0x25607a815702aa 0x125204dc4730aed)) (q (w 0x11ba051c04308ae 0x2960c180430442 0x117a054c2530931 0x142f1405580aa) (w 0x2fe11c80e30512 0x139c18482330b29 0x118414481730a6a 0x7941b6817481cb))))))) (q (q (q (q (q (q (w 0xc00280bf01ca 0x5d2002c23901c6 0x29413540bf8636 0xa242fa82390222) (w 0x76c2d340a5800a 0x124c11985f301c7 0x3b400481a70376 0x178c07281e481d7)) (q (w 0x4442e980eb000e 0x17d42308239021a 0x29605280050512 0x8e414481410625) (w 0xa240a0853481cb 0x792075c0a50472 0x11cc07280eb028e 0x39600380a50472))) (q (q (w 0x3cc09280c90579 0x37c00282890012 0x16ac0728239014a 0x49400440eb88c2) (w 0x58c1b740ed8a6a 0x3ac2e981a70926 0x29406f80e501da 0x161448239000a)) (q (w 0x159c09d84590ac1 0x7942f1828902ea 0x5fc0d380070bda 0x174c0ba817d032a) (w 0xcca052c0050512 0x294239831b0272 0x240d1832281bf 0x3142dc82b90036)))) (q (q (q (w 0x62a00dc28905a6 0x6c24c81a70006 0x174c25681db03ae 0x11e40b9800508e6) (w 0x39606f8289014a 0x127409580db0bc5 0xa2418680a50a6a 0x5142f140db81ca)) (q (w 0x6c06282110b72 0x174c25680db05a6 0x14d40b9800508e6 0x39406f8289014a) (w 0x69c0d984e68037 0x142e9801b000e 0x5d200dc289014a 0x14144852b02fa))) (q (q (w 0x14ac0d98274814b 0x158c052859b08f2 0x139a052c0050512 0x50c22640db8512) (w 0x11e42a0849901b6 0xb0c14481730b36 0x3ca06dc01b014a 0x41c09585ed000e)) (q (w 0x150426883c301d2 0xa242b3819502fe 0x29407b82c3000a 0x36c0ba80db0036) (w 0x47405881ae800b 0x100c05d84d88037 0x1cc08140a58892 0x36e14482bc80e7))))) (q (q (q (q (w 0xb9422383ed0881 0x157206fc0fb05c2 0x15a2072c17508e6 0x75c10840e988e6) (w 0xa4a072c47301ca 0x62411c406b80d6 0x83c27784bc81d7 0x5c07540ed836e)) (q (w 0xe8c285401781d2 0x1e42fb40e98a3a 0x3ae032821480f3 0xbe1af802f0001) (w 0x59401184d507ed 0x1752078c0ad0156 0x3d630983fb0476 0x3d207bc07101c9))) (q (q (w 0x95c30b40f58182 0x41e0be85cc8207 0x68412781d9076a 0x18641a98100821b) (w 0xfdc08b86450223 0xd840118035021a 0xfcc308410d8342 0x5240a583f48227)) (q (w 0xc2c16980c501ce 0xd408982cb0a82 0x7c0018363003a 0x9341278197021a) (w 0x93412981630342 0x7fc069401f8342 0x39e00f81a1000e 0x39c21084e90b99)))) (q (q (q (w 0x5ec07640e78342 0x6da076c1a10492 0x442e6817b090a 0x1c06981a101da) (w 0x41200fc01f0342 0x39c00f40ed8046 0xd601a8362803f 0x39e20184a307f9)) (q (w 0xf7a086c17b0b99 0x10e2089c3f704be 0xcc21540b38166 0x18c1e2412986c6) (w 0x4a405683630066 0x6dc24284c480c7 0x4341b181a10022 0x3b401d830e8023))) (q (q (w 0x93a01dc4f90066 0xbea008c1a10022 0xec26783b5087e 0x18641a98603022a) (w 0xd41fb800309f2 0x7c00883630046 0x684127824d03de 0xec08380128077)) (q (w 0x1c0698035003e 0x4e0d0824d0022 0x10141b4820308cd 0x3a40bb843f065e) (w 0xfa421084cf076a 0x174c1c183070326 0x9340f78013003a 0x1c069824f039a)))))) (q (q (q (q (q (w 0xcc03184d30022 0xc0d0801f06c6 0x16941ab826e8007 0x46c1c982ec8077) (w 0xfc401d840301ce 0xfa421083f70006 0x34c009801d0ba6 0x18c2698011000e)) (q (w 0xd41b180230066 0x3a2001c1a1003e 0xc1fe8113099e 0x7bc00985d307d2) (w 0x93c12680d3039a 0x18c26980110842 0x1c1b1801d0066 0xe01a801f0342))) (q (q (w 0x461fb851709f1 0x4ca009c0b107d1 0xd3419d401d829e 0x28401e401f877a) (w 0x5e42cc83c08067 0x1854225403585c6 0x28615581f680c7 0x4f2069c1df09b5)) (q (w 0xa242ba40e78446 0x1e603c843281d3 0x102a076c0bb0871 0x2ec2184015802a) (w 0x2b400a80aa8177 0x2dc1eb401580ee 0x10aa00ac01500ef 0x2de00a80ad04fa)))) (q (q (q (w 0x5405b822b0855 0x41c27780ae820f 0x98a057c015016e 0x2b41e2842b0456) (w 0x2de057819b002a 0x9e2083c0150789 0x134249810d8c82 0x8ac036808b015e)) (q (w 0x10ac05b80ad020e 0x94c04c4015802a 0xf32036c42b009b 0x54004407180e2) (w 0xbd200ac06d00e2 0xb9c1e0855f070a 0x1a40558023081a 0x2b40b283f70006))) (q (q (w 0x1b42f58015079e 0x2ec1128042802b 0x191c1fb83cf06ca 0xfdc08b80ab0046) (w 0x2b41e7806902ca 0x43200ac01504d6 0x5405684ef07f6 0x6427040158026)) (q (w 0x19603281e08033 0x1862034c08d0369 0x3e16d8119001e 0x1b61388533072d) (w 0x72038c48b0685 0x118c138401d869a 0x23609083f68117 0x119a04cc1690265))))) (q (q (q (q (w 0x119409840ab8722 0x4da057c2a3065a 0x47c17c40b780be 0x43615a85d4820f) (w 0x2ba089c22507ad 0xcf42cb8217019a 0x47424040af8086 0x86402184208237)) (q (w 0x13bc021411f842e 0x4a616d82be8243 0x4ae04f809107b9 0x5841fb847f04c9) (w 0xfda09dc09f0273 0x4f609d81610c46 0xa20a0c4d9080d 0xedc2388385042e))) (q (q (w 0xee2014c6190782 0x113c203814f00ba 0x105c04f84b5027a 0x5161d082a88287) (w 0xb641bf414785b2 0x55620284490293 0x55e10c82e7076d 0x5960cf83810955)) (q (w 0xd820bcc1430c4e 0xfdc007c00f0046 0x189c2248161033e 0x112a0bfc1790286) (w 0x5841fb817f0252 0x3c21a412982f2 0x5e40b083f70252 0x3e3138143033e)))) (q (q (q (w 0xe2401dc0230075 0x152c05184210ae6 0x4a60cf8405086e 0x101c00ec05f0039) (w 0x5fe233839102f3 0x152c0cf80a30842 0x50c00781290872 0x94c313400f8c4e)) (q (w 0xf240a980548147 0x27c2478117046a 0x1534277853080ab 0x6b40a8412984a6) (w 0xf2c1be8269082e 0x108411a8407078e 0x4f4313800f0252 0x50e0aa84148253))) (q (q (w 0x220a8c55906f9 0x8ac0c4821103be 0x54402780530b9e 0x3c2038565029e) (w 0x3c05184170c4e 0x28e09e81290286 0x101c02f814f02a1 0x50c0518421082e)) (q (w 0x1582051c13d0252 0xa24128854300f6 0x4a6144850880f7 0x28c09ec2530a95) (w 0x3e0588627001e 0xe3c22784670871 0xa421c40a386aa 0xac21c4029882e)))))))) (q (q (q (q (q (q (q (w 0xa405184208287 0x28e02e837c8053 0xa20a8c6070185 0x122014c00f0b6a) (w 0x4140b780cd0c1a 0x5841fb803100f2 0xd541d780b5051e 0xb7c00a861906a6)) (q (w 0x12602f837c8063 0x542108407094a 0xf6c05a82df0062 0x27c01484f30886) (w 0x3430d4031801e 0x41621080b70b4a 0x16b400180730011 0xb6016811080e7))) (q (q (w 0x1cc210802b089d 0x189c007828f0062 0x53c05740738872 0x5e41de40af880e) (w 0x1cc14780af0842 0x1ce018800f089e 0x2aa040c1610101 0x5fc21c401d803a)) (q (w 0xa3c22780af0842 0x3c01880730102 0x192c28c40318166 0x112039c00303ba) (w 0x8bc02782170116 0x92c2b9825509d6 0x5841fb841703ba 0x11621c80310c4e)))) (q (q (q (w 0x5841fb8157082d 0x10e422780450842 0x16740b68078808b 0x2d416f816107ee) (w 0x27c022844307b6 0x17c03e4045801e 0xb7c252837c80f3 0xf6c05a840700be)) (q (w 0xa400a84210886 0xa6007809f008a 0x108400780810055 0xa421c862700e6) (w 0xb2022c031089e 0xac210402d8232 0x11620780448057 0x53c28c804f06f9))) (q (q (w 0x15c2039c40703ba 0x10c27f84e508ae 0x17c10c806c80fb 0x101c0a7807d0842) (w 0x113c0228029001e 0x1082036c6270062 0x10e2039c07300f2 0xdac09a406d80da)) (q (w 0x67418180cd04e2 0x85c0a78519009e 0x1e6021840703ba 0x1b400784010bfd) (w 0x11403c84210432 0x113c31380310052 0xa403c8421003a 0x189c018844f008a))))) (q (q (q (q (w 0x10d416a8072803b 0x1b400e843307fa 0x113c0228029001e 0x27c21586270062) (w 0xa63138253003b 0x9d410881d50a0d 0x14c2018c22b00de 0x9cc28a40458a9a)) (q (w 0xf5c2b78045042e 0xd541d783770062 0x11624780c28063 0x5840d8805507ed) (w 0x9d4022835f0402 0xf041c2809f042e 0x15611a83d6808b 0xa8c02284c302a6))) (q (q (w 0xa401884210a3e 0x74147844f09da 0x402014c627001e 0x5841fb863509ba) (w 0x54430c83530052 0x8d41204029801e 0x13b405382530a62 0x13740884031810a)) (q (w 0xc40b083f70c6a 0x189c014801d001e 0x189a014c00f02a2 0xa6014801d009a) (w 0x85c17485130b61 0x12640e18355089e 0x189c00e802904a6 0x3c0b083f70972)))) (q (q (q (w 0xfcc03f83f68053 0x2c4014800f02c2 0x14c2da837c8053 0x742038235078e) (w 0x9e2018c029001e 0x14c21080c10456 0x113c0a7837d00be 0xc41b38253080e)) (q (w 0xa400e800f0c4e 0x113c19a83d68063 0xf1c0298133093e 0x126410b8407046a) (w 0x7431381c304a6 0x101a022c0290062 0x18241be406d8052 0x1b4037c05f0c66))) (q (q (w 0xa3c022846b0842 0x12fa022c00f0062 0x94c2d780090072 0xe600181c302ce) (w 0x1b4090806f0841 0x189c04f80450072 0xc4014801d001e 0x3d41e2401d8162)) (q (w 0xc606a861a8053 0x58428b40398906 0x2c30d4045851a 0x101a005c44f034a) (w 0x2c22784410072 0x10e400e83bd069a 0x262005c01d08aa 0x1140a0840700ba)))))) (q (q (q (q (q (w 0xef41a6844f0c4e 0x2201cc00b003a 0x5fc210818501a6 0x189c00881610006) (w 0x2c00e828d089e 0xfda005c4390072 0x111c140816104b6 0xb74157839b0882)) (q (w 0x16404881d08023 0x53c1be8529060a 0xdd41d58011080e 0xb7430c8281077a) (w 0x2c220844f088e 0x46c225400b803a 0xef41d583008023 0x186a022c2810073))) (q (q (w 0x8d41eb802500a2 0x4ca012c3c106ba 0x584203405180a6 0x14611a849f00a2) (w 0x108410b80190bad 0x54c028821d0b62 0x70c174823507ae 0x9422a82e507ee)) (q (w 0x2c227801d0882 0x6c0b482ea8017 0x112c22083550742 0xb5c005801d089e) (w 0x22005c01d0016 0xe5414580eb09c6 0x9541db85230b16 0xac13681dd09fe)))) (q (q (q (w 0x73414f84208033 0x94c1eb824b09fe 0xe2c00c8439046a 0x2c313844f0782) (w 0xcc01a4019803a 0x105c13b81748037 0xa7c1eb80c10036 0x13fc0e681d90842)) (q (w 0x4421c82530496 0xf041c580190882 0x189c121844f06aa 0x14a2008c00b003a) (w 0xdd40b08407029e 0x10e200cc467072e 0x19c2108019027a 0x115416e82e507ee))) (q (q (w 0x7422786270882 0xea2005c0110016 0x8c28e4011844a 0x4ac00540198b4a) (w 0x8e059800a8037 0x8c00d804d0015 0x12dc08481228017 0x124200dc0f90a22)) (q (w 0x8b42c2402381de 0x15f4164402585fa 0xa0a012c0250496 0xa44192802b8576) (w 0x8ba019c3bd0756 0x99a01ac173045a 0x63201ac03503ba 0x161a026c1d50446))))) (q (q (q (q (w 0x1340ba4051845a 0xdfc20b404d80a2 0xd3c20d4053880e 0x23c0174059866e) (w 0x4ec029402f80be 0x1761aa814480a7 0x4da033c35b0011 0x15ec021406d81ae)) (q (w 0x1ce18d852680df 0xbf40c982c908d1 0x72203cc19f0702 0x5d203ec27b0812) (w 0x1ec243407f8252 0x1472040c56103c6 0x9c008403b8076 0x460ba817b044a))) (q (q (w 0xef41cc82bb050d 0x20c21740278882 0x3ec079408387ae 0x22e07d8166810b) (w 0xfda048c10f07ed 0x3ec1f840998212 0x29e07d83f2813f 0x962055c0fb0ae9)) (q (w 0x3ec2fa40af81f6 0x8607d80208163 0xa72059c0fb0a2d 0xb341fb40b581f6) (w 0x35e07d85f081ab 0xfda075c18507ed 0x3ec04d40e181c2 0x3be08383f68137)))) (q (q (q (w 0x1d2074c0fb01d1 0x54210407581f6 0x9e013841681e7 0x3d613f863b0511) (w 0x2057c1a7015d 0x2c1f440fb80b6 0xc5a080c41d0017 0x41e0a78355075e)) (q (w 0x4c2084c61f0895 0xb94068861906ea 0x113c220814f0202 0x446097808a821f) (w 0x46e08c83390505 0xef41d5861906a6 0x10842f086288247 0x1ae068806a8257))) (q (q (w 0xa540d582a30bcd 0x84c1088177039a 0x18641ba8137009e 0xc4099c3bd0732) (w 0x5341eb81050462 0xfa422080a30296 0x43c30c847106ea 0x4ca018c41d05ae)) (q (w 0xc9409140a38462 0x27c15d81058896 0xc404f81048247 0x1074215810f0576) (w 0xd4c08d844a820b 0x27c1de83ab0c32 0x13c02d80f08237 0xaec08d8104809f))))))) (q (q (q (q (q (q (w 0x18f202dc10f064a 0x41614680f18a9e 0x46e2258149082d 0x41620e810507d2) (w 0x18f405684f7044d 0x414087805b0267 0x13dc1fd405b883a 0x48c02d4105817a)) (q (w 0x64210405b821e 0x34c07580088033 0x11c41f480190006 0x34e31e80198c32) (w 0x18f41f480190235 0x1074097808b05ae 0x112c06880fe8033 0x27c30c83530882))) (q (q (w 0x46e07680198032 0x46c00c81050051 0x9c20e4123821e 0x3cc02d81230266) (w 0x16e087811b0032 0x104c04f841d0051 0x6600c811b00b6 0x5341eb80a30255)) (q (w 0x34409881370296 0x16e30c83750882 0x27e097808b01a5 0x45c30c83530671) (w 0x34e20e80a38882 0xbbc26780110c85 0x27a008c0e70afa 0x167c250409f81a6)))) (q (q (q (w 0x64c163858702ea 0x3ba069c28d033e 0x18fc10840e7859e 0xc07581d50012) (w 0x1442be81750c7a 0x10e2028c10f0032 0x18f201dc3e90076 0x43c00c805101a6)) (q (w 0x34e04f864500a3 0xe340a680570a65 0x34a041c08307ae 0x34e04f8645083a) (w 0x128408581730919 0xcda075c5a10a3a 0x1ce11f80730af2 0x4420e80eb0c79))) (q (q (w 0x4bc087801901a6 0x4bc04f80d301be 0x10aa008c10f0032 0xb9402d409f883a) (w 0x4404f805b8882 0xb9403540d3821e 0xcbc13f82a30176 0x17e40ba831b0776)) (q (w 0x5740ad80cb059e 0x4bc04f8073047e 0x6400880d3079e 0x10740284011821e) (w 0x1ae086812c80a3 0x1ac2f280e70195 0x23427b849900a2 0x440e1810f025e))))) (q (q (q (q (w 0x41404540518032 0x43c097801100a2 0x105c01783e88023 0x43c22a804d0842) (w 0x18f421580190022 0x4420b402f883a 0x138c0328066809b 0x110402f803c80a3)) (q (w 0x90c028842107d2 0x43c20e8011009a 0x53419f402f805e 0xbc01ec3e907ae) (w 0x115420e863d083a 0x16c087402f8022 0x52c18e404d805e 0x64310857d00b2))) (q (q (w 0x146087802f0022 0x440178621004d 0x1460288421009a 0x134028802701e5) (w 0x9e008802f0c42 0xdfc1f480bd0205 0x9c008810f082e 0x4600884550032)) (q (w 0x9c00880ad0205 0xfa2008c019021e 0x6620e8011001e 0x9e30c8375030d) (w 0x10bc02b83a704c1 0x18ac079402f80aa 0xf9416d855106fa 0x13609783e7095e)))) (q (q (q (w 0x18941bc811f00e1 0x10d426e80a502e2 0x187c0a78011025e 0x18ac2e840518032) (w 0x42400c4055829e 0xb6c22983bc80af 0xa4415d80570892 0xdf202bc0190022)) (q (w 0x13e0798619009e 0x64026814f0952 0x16602b8011001e 0xb6c02dc16b009d) (w 0x13402b80590892 0x13600c8011001e 0x6202bc1930151 0x113c1aa837708f6))) (q (q (w 0xddc23d844e80b3 0x2e4089406586aa 0x10ba021c0430872 0x108409f805502ca) (w 0x6400886230086 0x10e02c804d089e 0x15c210814f005d 0x6400886230242)) (q (w 0x113c0218059009a 0x18406781368087 0x13e02783e880ab 0x132a02cc0ed0085) (w 0x44007804f046a 0x13e02c8043009a 0x3ca02bc057082d 0xb9c02b814f005e)))))) (q (q (q (q (q (w 0x10c02c804f089e 0x35a00cc019009a 0xa2400b80e501ee 0xbe028844e802f) (w 0x2ac063812701b5 0x1fc2b082ad03c6 0xfa420e82890252 0x50c2104043801e)) (q (w 0x3c1f4841d002e 0x13609780110032 0x5d401b817d0161 0x76c0934037899e) (w 0xc54055850f018e 0x53c1a5832b0546 0xfa400b84210432 0xa2429a812f001e))) (q (q (w 0x4c2027c0190022 0xdec1ba817101fa 0xfa420e804f0766 0x13e0a78011001e) (w 0xa240278037082d 0xfa4097841d05ce 0x10e40088019001e 0xbe227802f009a)) (q (w 0x37423085f304e9 0x17640ba85670302 0x78c03d85650012 0x1d409480430ac2) (w 0x107400b802f000a 0x44144800f07d2 0x3b4007c019025e 0x4a40218080802f)))) (q (q (q (w 0x2b400a8017000a 0x440978019001e 0xacc2c0851a801f 0x44148802a802f) (w 0x3c1de83ab064a 0x153c015c0630033 0x1e40128158805f 0x96008800f005e)) (q (w 0xb2a017c11900b9 0x1894001819f010a 0xdc414c8582806f 0x64c16580910a96) (w 0x941698063033e 0xdc00c8011001e 0x71a00cc2d30032 0x91a01bc52f0b12))) (q (q (w 0x11da021c2c90b0a 0x93427284570036 0x1e401b82c10086 0x94008800f0032) (w 0x10e200dc63d0033 0x107400d40258106 0x5a40a3844a8037 0xde1aa8417004e)) (q (w 0x3c00884a90065 0x10e02d842a8067 0x18ba026c0330035 0x13e11f862d0b6e) (w 0x640258421004a 0x66008800f009a 0x10e420b82e706a1 0xf3a00cc0190036))))) (q (q (q (q (w 0x440268019009e 0xec2104019801e 0x3c008804b083a 0x6e019841d0c7a) (w 0xeb4316837b098d 0x10bc01280f5047e 0x12c17b81150842 0x6c03c82cf0a7a)) (q (w 0x64008800f025e 0x18c01780368037 0x3c19282910896 0x57a012c01b0022) (w 0x13f419083310ad6 0x3e42c482fd0c0a 0x4bc00d80250556 0x3140648011001e))) (q (q (w 0x9604f801b8032 0x133c17e85bb079d 0x9401980f90b12 0x2b400c8011001e) (w 0x1894021402f8036 0x96017801b004a 0xc8427e80890661 0xbf41e78605013a)) (q (w 0x9415580f90b12 0x32400d80ad005e 0x66008800f0032 0x41400c813d0c79) (w 0x6e015800f0032 0x116c012c1fd09f9 0xaac00c84f70b06 0x66008800f0036)))) (q (q (q (w 0x2400dc0e302e9 0xa242bf80e101aa 0x6414480f08057 0xfa4029802f8022) (w 0x112a017c02f00c6 0x12a4019c3550682 0x3c01580378872 0xba01dc0190022)) (q (w 0xcc21c402f883a 0xec01786250087 0x4b4060861c805f 0x17640ba82b1038a) (w 0x4a401a854f002e 0x3c144802f000a 0x5e00c812f0022 0x324010c2d30041))) (q (q (w 0xac00d85ed024e 0x6e144854f0afe 0xae20e842b002d 0xac002825300f9) (w 0x5c00a801b015a 0x4bc008800f0032 0x3a40628020800b 0xa2409481750562)) (q (w 0x49c06484f48043 0x2ba015c2890bda 0x84144802b000e 0x5c00a801b000a) (w 0x640978011001e 0x5d40c88022800b 0xeec230831b08e6 0x6414480050556)))))))))) (q (q (q (w 0x160978011001e 0x4a003c05307d1 0x4c2007c031083a 0x1104068833902d2) (w 0xd4c1ba800f0023 0x3e002843b0c32 0x17c2d2800d00d9 0x10742924015816e)) (q (w 0xa44013812f003a 0x662ad806e802f 0x64210801507d1 0xdd4238828f000e) (w 0x5c14880050c32 0x14304841d001e 0x22c003c41d0026 0x29c021400f825e))) (q (q (w 0xb42009c007000a 0x18cc1eb8253047a 0x33c049842f0026 0x112c1a4825d01fe) (w 0xd4c1aa8377001e 0x1400380a70c32 0x4e07d801e801f 0x3cc30c837500aa)) (q (w 0x1c00280a7001e 0xe6c142825a800f 0x41a007c2d5055e 0x112c003844f0bf6) (w 0xac0050876 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14698537099),(2,1925175),(3,16107069495),(5,2031774),(7,513472487108689967),(8,1396281926176137263),(9,495443791457820678),(10,136355549855799),(18,9187582058174177017971),(19,495452037862318126),(20,123708950954017),(22,508967234186764306),(25,131948778102816),(27,131956428103712),(28,65978416087138),(30,86871620042807),(34,540495184585908327),(35,1017933926738870386),(36,495443791525109791),(37,136904701567183),(49,16107815023),(50,1116953184418783264),(52,495452587081195538),(57,1121528810715684978),(59,1245217),(60,75264524660127114852950131),(67,1121520566727778418),(69,12215107631),(74,616566986015693764833307975794),(75,1008927273414492308),(76,11879637038),(77,9187564045425672339503),(79,15032762401),(80,1121528813870055600),(81,126451219619887),(83,131957099716655),(89,1058470171944542255),(90,75264524655623515695136815),(91,1396163716931960863),(95,136905640968306),(97,1499182),(108,11142328872558297219119),(121,704545),(127,166033839480870),(128,2031662),(129,136905372737696),(130,136904298848415),(136,10603651119),(146,100617327632498),(156,113261979877486),(158,129207717552335),(201,129207314882767),(241,120410684416114),(259,1540279456911376406),(282,16175079577),(301,199018786078767),(326,15436898419),(327,15705333875),(340,13577344132335304228912),(343,3407982),(366,15705358447),(382,9187564043225978699891),(392,134154512908402),(397,136905641074802),(398,60476898009120),(404,15975375819870199742511),(408,1121530463808970936),(421,13872496536165609562167),(425,3547439),(426,3383406),(442,3547447),(446,60476898074646),(453,3514711),(461,3416427),(501,1121528813870399654),(526,1302574),(532,131956025983007),(533,15033679905),(541,131957100691567),(552,128657893703713),(600,8633787858466026315806),(601,1121528813870309490),(604,15704383535),(605,7718396007),(615,132505379938511),(623,60476293906463),(630,1085496168560730313),(656,1121530463808970968),(667,9187564043225643262066),(669,1121528814071767248),(680,62126165450784),(703,1121523315976560841),(711,1017933924591100018),(712,1085496168560664777),(720,1085496717511106767),(724,1121528814071611599),(730,15705161839),(738,1121520014622720153),(763,1360145914559586318),(766,136903225057464),(772,16108044399),(773,1499271),(775,9187564043226247209074),(779,1121528813467697312),(780,3539054),(782,136904298856608),(785,13825335343),(787,1785887),(790,1121528813870317752),(793,16643465271),(798,1786014)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2388360,get4 s2388360 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2388360 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (w 0x40422586330aa1 0x54148800e802f 0x1c00284510202 0x189a003c44b002e) (w 0x10ec019400f808e 0x4741544015800a 0x541488007064a 0x1430483550742)) (q (w 0x4a003c4390896 0xd4c22580ff019e 0x27c07980a70c32 0x18f2003c007000a) (w 0x8f4060827904a6 0x182401e8101000e 0x444009c41d000a 0x18742fe81c8802b))) (q (q (w 0x154405e814b020a 0x4c00b8007002a 0x1041be40158896 0x17dc07f800d0002) (w 0x18641a98119088e 0x60098005014e 0x1da006c6330896 0x40a580ad0b8a)) (q (w 0x112c0068015000e 0xd4c00881008003 0x1102003c61906ea 0x1c1928447008a) (w 0x1e00282dd000a 0x4bc024800f0841 0x3600380050516 0x52c00380730001)))) (q (q (q (w 0xfa4005803d001a 0x1416e80a3083a 0x3604385a8800f 0xd2a007c0650201) (w 0xd541d78439054e 0x4003829105d2 0x46227800f01e6 0x3c008823500ed)) (q (w 0x264050400f8002 0xfac14880270296 0x1c0008005051e 0x1241f44011801e) (w 0x42598421083a 0x4e008800f000e 0x18b41988591017d 0x1400980158296))) (q (q (w 0x440038001001e 0xa3c00a831c8023 0x1c0008011016a 0x4e002800f025e) (w 0x1144157839b04b5 0x4405a827f0026 0x1c0028001025e 0xbf43074011801e)) (q (w 0x4c05686170a76 0x14007801109da 0x402007c001000e 0x4600780050972) (w 0x81c10b80250a41 0x17c05b83730716 0xa6c0bb83eb019a 0x10841f482ab051e))))) (q (q (q (q (w 0xa3c2bf82fd0096 0x1400080070022 0x8dc0fc80968027 0x14ec267853703ea) (w 0x400880050026 0x3c00285b5000e 0x3c00284b9083a 0x4c0e1853a8027)) (q (w 0x1400880070002 0x6002800f0b6a 0x1e0618005880e 0x3e00281630015) (w 0x4608c83290c31 0x1a009c08b000d 0x5631e813d006e 0x5600a80290856))) (q (q (w 0x2406c803f00d1 0x29c000861906a6 0x112c00a80070232 0x5e00180130c16) (w 0x23c214802d000d 0x5c0038015014e 0xf842588038802f 0x29c0078325002e)) (q (w 0x2200bc007002a 0xa2c30580030b1e 0x5c00a80130c4e 0x44225401787d2) (w 0x1c05382910002 0x189a000c015002e 0x4614680070166 0x4422384bb0881)))) (q (q (q (w 0x5626f80068023 0x1c00880790972 0x46313800f0002 0x16840c9819f0129) (w 0x189c0008013001e 0xa2c00640178022 0x400880170c4e 0xc6c2d4400d801e)) (q (w 0x2409281e30622 0x4c313860b0006 0x3c000800d0136 0x61f48011000e) (w 0x58c00080290856 0x58c0024001800a 0x1400081388007 0x16001800100c6))) (w 0x400386230029 0x40c215400187d2 0x2c00080ad000a 0x6))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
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
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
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
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h6 h13 h20 h22 h26 h30 h59 h62 h95 h97 h126 h128
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u13 (R u6 (R u1 Z199 1) 6) 13)
  have u70 := (R u6 Z247 6)
  have u77 := (R u13 Z618 13)
  have u14 := (R u30 (R u13 (R u6 Z679 6) 13) 30)
  have u18 := Z883
  have u82 := Z884
  have u94 := (R u30 Z1500 30)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u78 := (R (R (R Z3960 u14 14) u62 62) u126 126)
  have u17 := (R (R Z4015 u62 62) u126 126)
  have u81 := (R (R Z4016 u62 62) u126 126)
  have u33 := (R (R Z4101 u62 62) u126 126)
  have u50 := (R (R Z4151 u62 62) u126 126)
  have u114 := (R (R Z4152 u62 62) u126 126)
  have u146 := (R (R (R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u20 20) u22 22) u26 26) u50 50)
  have u194 := (R u146 Z3488 146)
  have u197 := (R u146 Z3491 146)
  have u199 := (R u146 Z3493 146)
  have u203 := (R u146 Z3496 146)
  have u204 := (R u203 Z3613 203)
  have u169 := (R Z3706 u204 204)
  have u177 := (R Z3774 u204 204)
  have u180 := (R Z3800 u204 204)
  have u200 := (R u199 Z3823 199)
  have u186 := (R Z3847 u200 200)
  have u198 := (R u197 Z3854 197)
  have u193 := (R u194 Z3866 194)
  have u129 := (R Z3317 u193 193)
  have u134 := (R Z3375 u198 198)
  have u147 := (R Z3498 u193 193)
  have u158 := (R Z3601 u198 198)
  have u8 := (R (R (R (R u6 (R (R Z268 u2 2) u5 5) 6) u14 14) u22 22) u134 134)
  have u38 := (R (R (R (R u6 (R (R Z272 u2 2) u5 5) 6) u14 14) u22 22) u134 134)
  have u72 := (R u8 Z353 8)
  have u29 := (R (R (R u30 (R (R (R Z1525 u14 14) u22 22) u26 26) 30) u62 62) u158 158)
  have u32 := (R (R (R u30 (R (R (R Z1526 u14 14) u22 22) u26 26) 30) u62 62) u158 158)
  have u96 := (R u32 Z1606 32)
  have u36 := (R u38 (R u34 Z1719 34) 38)
  have u42 := (R u38 (R u34 Z1723 34) 38)
  have u102 := (R u38 Z1905 38)
  have u37 := (R u38 (R u34 (R u6 Z1912 6) 34) 38)
  have u40 := (R u38 (R u34 (R u6 Z1918 6) 34) 38)
  have u46 := (R u38 (R u34 (R u6 Z1923 6) 34) 38)
  have u54 := (R u38 (R u34 (R u6 Z1924 6) 34) 38)
  have u93 := (R u29 Z1447 29)
  have u25 := (R u30 (R u29 (R u13 Z1453 13) 29) 30)
  have u21 := (R u30 (R u29 (R u13 Z1455 13) 29) 30)
  have u61 := (R u30 (R u29 (R u13 Z1457 13) 29) 30)
  have good : Claims4 f s2388360 := ⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u33 33) u129 129),Z2179,Z4045,(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u33 33) u129 129)⟩,⟨Z562,Z2499,Z562,Z562⟩,⟨(R (R Z1153 u21 21) u31 31),(R (R (R Z2934 u25 25) u59 59) u61 61),(R (R Z1153 u21 21) u31 31),(R (R Z1153 u21 21) u31 31)⟩,⟨Z1782,Z3683,Z1782,Z1782⟩⟩,⟨⟨(R u65 Z239 65),Z2250,(R (R Z4123 u62 62) u126 126),(R u65 Z239 65)⟩,⟨(R u13 Z735 13),(R (R Z2646 u119 119) u123 123),(R u13 Z735 13),(R u13 Z735 13)⟩,⟨Z1215,(R (R Z3016 u114 114) u126 126),Z1215,Z1215⟩,⟨Z1893,Z3826,Z1893,Z1893⟩⟩,⟨⟨(R u13 (R u1 Z417 1) 13),Z2273,(R (R Z4157 u62 62) u126 126),(R u13 (R u1 Z417 1) 13)⟩,⟨(R u78 Z816 78),Z2732,(R u78 Z816 78),(R u78 Z816 78)⟩,⟨(R u95 Z1378 95),(R u63 Z3269 63),(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨Z2043,Z3885,Z2043,Z2043⟩⟩,⟨⟨Z532,(R u63 Z2394 63),Z532,Z532⟩,⟨Z962,(R u63 Z2821 63),Z962,Z962⟩,⟨(R u127 (R u95 Z1597 95) 127),Z3536,(R u127 (R u95 Z1597 95) 127),(R u127 (R u95 Z1597 95) 127)⟩,⟨Z2106,Z3975,Z2106,Z2106⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R Z2196 u59 59),Z4103,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z607,Z2525,Z607,Z607⟩,⟨(R u95 Z1160 95),Z2948,(R u95 Z1160 95),(R u95 Z1160 95)⟩,⟨Z1792,Z3719,Z1792,Z1792⟩⟩,⟨⟨(R u8 Z309 8),Z2255,Z4129,(R u8 Z309 8)⟩,⟨(R u95 Z767 95),(R (R (R (R Z2671 u20 20) u36 36) u50 50) u180 180),(R u95 Z767 95),(R u95 Z767 95)⟩,⟨(R u82 Z1316 82),(R Z3093 u59 59),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R (R Z1903 u97 97) u102 102),Z3835,(R (R Z1903 u97 97) u102 102),(R (R Z1903 u97 97) u102 102)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z2324 u77 77) u111 111),Z4163,(R u65 Z447 65)⟩,⟨(R u82 Z910 82),(R (R Z2748 u119 119) u125 125),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R Z1391 u123 123),(R u63 (R u32 Z3273 32) 63),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R (R Z2060 u72 72) u102 102),Z3928,(R (R Z2060 u72 72) u102 102),(R (R Z2060 u72 72) u102 102)⟩⟩,⟨⟨Z545,(R u63 Z2401 63),Z545,Z545⟩,⟨(R u82 Z997 82),Z2859,(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R u32 (R u30 Z1617 30) 32),Z3543,(R u32 (R u30 Z1617 30) 32),(R u32 (R u30 Z1617 30) 32)⟩,⟨(R Z2115 u97 97),(R (R Z3980 u62 62) u126 126),(R Z2115 u97 97),(R Z2115 u97 97)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z2219 u111 111) u123 123),Z4109,(R u65 Z125 65)⟩,⟨(R u29 (R u13 Z634 13) 29),Z2594,(R u29 (R u13 Z634 13) 29),(R u29 (R u13 Z634 13) 29)⟩,⟨(R u95 Z1172 95),(R (R Z2961 u123 123) u125 125),(R u95 Z1172 95),(R u95 Z1172 95)⟩,⟨(R u98 Z1826 98),Z3760,(R u98 Z1826 98),(R u98 Z1826 98)⟩⟩,⟨⟨Z320,Z2259,Z4135,Z320⟩,⟨(R u32 (R u8 Z785 8) 32),Z2681,(R u32 (R u8 Z785 8) 32),(R u32 (R u8 Z785 8) 32)⟩,⟨(R (R (R Z1363 u25 25) u31 31) u59 59),(R (R Z3119 u123 123) u128 128),(R (R (R Z1363 u25 25) u31 31) u59 59),(R (R (R Z1363 u25 25) u31 31) u59 59)⟩,⟨(R Z1983 u40 40),Z3861,(R Z1983 u40 40),(R Z1983 u40 40)⟩⟩,⟨⟨Z517,Z2356,Z517,Z517⟩,⟨Z935,(R (R (R Z2804 u102 102) u114 114) u126 126),Z935,Z935⟩,⟨Z1404,Z3337,Z1404,Z1404⟩,⟨(R (R (R Z2086 u33 33) u42 42) u169 169),Z3934,(R (R (R Z2086 u33 33) u42 42) u169 169),(R (R (R Z2086 u33 33) u42 42) u169 169)⟩⟩,⟨⟨Z551,(R Z2460 u40 40),Z551,Z551⟩,⟨Z1065,Z2897,Z1065,Z1065⟩,⟨(R u32 (R Z1631 u31 31) 32),Z3577,(R u32 (R Z1631 u31 31) 32),(R u32 (R Z1631 u31 31) 32)⟩,⟨(R u98 Z2151 98),Z4028,(R u98 Z2151 98),(R u98 Z2151 98)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z2229,Z4114,(R u65 Z129 65)⟩,⟨(R (R u78 (R (R Z721 u70 70) u77 77) 78) u94 94),Z2623,(R (R u78 (R (R Z721 u70 70) u77 77) 78) u94 94),(R (R u78 (R (R Z721 u70 70) u77 77) 78) u94 94)⟩,⟨(R u32 Z1191 32),(R (R (R (R (R Z2991 u26 26) u42 42) u50 50) u62 62) u186 186),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u98 Z1837 98),Z3787,(R u98 Z1837 98),(R u98 Z1837 98)⟩⟩,⟨⟨Z345,Z2266,(R (R Z4140 u62 62) u126 126),Z345⟩,⟨(R u32 Z796 32),(R Z2699 u114 114),(R u32 Z796 32),(R u32 Z796 32)⟩,⟨(R u95 Z1368 95),(R u63 Z3234 63),(R u95 Z1368 95),(R u95 Z1368 95)⟩,⟨(R (R Z2008 u111 111) u119 119),Z3881,(R (R Z2008 u111 111) u119 119),(R (R Z2008 u111 111) u119 119)⟩⟩,⟨⟨Z524,(R u63 Z2385 63),Z524,Z524⟩,⟨(R (R (R Z941 u17 17) u20 20) u147 147),(R u63 Z2814 63),(R (R (R Z941 u17 17) u20 20) u147 147),(R (R (R Z941 u17 17) u20 20) u147 147)⟩,⟨Z1430,Z3463,Z1430,Z1430⟩,⟨Z2096,Z3964,Z2096,Z2096⟩⟩,⟨⟨Z558,(R (R Z2484 u111 111) u128 128),Z558,Z558⟩,⟨(R u82 Z1115 82),(R (R Z2909 u119 119) u128 128),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z1763,Z3618,Z1763,Z1763⟩,⟨(R u98 Z2158 98),Z4039,(R u98 Z2158 98),(R u98 Z2158 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z2191 u59 59),Z4046,(R u65 Z24 65)⟩,⟨Z563,(R (R (R (R Z2511 u17 17) u33 33) u50 50) u177 177),Z563,Z563⟩,⟨(R Z1154 u31 31),(R (R (R Z2935 u25 25) u59 59) u61 61),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z1789,Z3684,Z1789,Z1789⟩⟩,⟨⟨Z300,Z2252,Z4124,Z300⟩,⟨(R Z749 u31 31),Z2647,(R Z749 u31 31),(R Z749 u31 31)⟩,⟨(R (R Z1229 u72 72) u96 96),(R (R Z3017 u114 114) u126 126),(R (R Z1229 u72 72) u96 96),(R (R Z1229 u72 72) u96 96)⟩,⟨Z1894,Z3829,Z1894,Z1894⟩⟩,⟨⟨(R u13 (R u1 Z424 1) 13),Z2276,Z4158,(R u13 (R u1 Z424 1) 13)⟩,⟨(R (R Z828 u72 72) u96 96),Z2736,(R (R Z828 u72 72) u96 96),(R (R Z828 u72 72) u96 96)⟩,⟨(R u95 Z1379 95),(R u63 Z3270 63),(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨Z2045,Z3886,Z2045,Z2045⟩⟩,⟨⟨Z541,(R u63 Z2396 63),Z541,Z541⟩,⟨Z963,(R u63 Z2823 63),Z963,Z963⟩,⟨(R u127 (R u95 Z1598 95) 127),Z3539,(R u127 (R u95 Z1598 95) 127),(R u127 (R u95 Z1598 95) 127)⟩,⟨Z2109,Z3976,Z2109,Z2109⟩⟩⟩,⟨⟨⟨Z88,Z2200,Z4104,Z88⟩,⟨Z613,(R (R (R Z2537 u81 81) u97 97) u114 114),Z613,Z613⟩,⟨(R u95 Z1163 95),Z2958,(R u95 Z1163 95),(R u95 Z1163 95)⟩,⟨(R Z1794 u97 97),Z3722,(R Z1794 u97 97),(R Z1794 u97 97)⟩⟩,⟨⟨(R u8 Z310 8),Z2256,Z4130,(R u8 Z310 8)⟩,⟨(R (R Z772 u77 77) u111 111),Z2678,(R (R Z772 u77 77) u111 111),(R (R Z772 u77 77) u111 111)⟩,⟨(R u82 Z1323 82),(R Z3094 u59 59),(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨Z1958,Z3837,Z1958,Z1958⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z2325 u77 77) u111 111) u125 125),(R (R Z4164 u62 62) u126 126),(R u65 Z452 65)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R Z2750 u119 119) u125 125),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1394,(R u63 (R u32 Z3274 32) 63),Z1394,Z1394⟩,⟨(R (R Z2063 u72 72) u102 102),Z3929,(R (R Z2063 u72 72) u102 102),(R (R Z2063 u72 72) u102 102)⟩⟩,⟨⟨Z546,(R u63 Z2402 63),Z546,Z546⟩,⟨(R u82 Z998 82),(R Z2881 u54 54),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R u32 (R u30 Z1618 30) 32),Z3572,(R u32 (R u30 Z1618 30) 32),(R u32 (R u30 Z1618 30) 32)⟩,⟨(R Z2116 u97 97),Z4023,(R Z2116 u97 97),(R Z2116 u97 97)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z2221 u111 111) u123 123),Z4110,(R u65 Z126 65)⟩,⟨(R u29 (R u13 Z637 13) 29),(R Z2616 u59 59),(R u29 (R u13 Z637 13) 29),(R u29 (R u13 Z637 13) 29)⟩,⟨(R Z1178 u119 119),(R (R Z2964 u123 123) u125 125),(R Z1178 u119 119),(R Z1178 u119 119)⟩,⟨(R u98 Z1827 98),Z3762,(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩,⟨⟨Z341,Z2261,Z4136,Z341⟩,⟨(R u8 Z786 8),Z2682,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨(R (R (R Z1364 u25 25) u31 31) u59 59),(R (R Z3120 u123 123) u128 128),(R (R (R Z1364 u25 25) u31 31) u59 59),(R (R (R Z1364 u25 25) u31 31) u59 59)⟩,⟨Z1985,Z3864,Z1985,Z1985⟩⟩,⟨⟨Z518,(R u78 Z2359 78),Z518,Z518⟩,⟨Z936,(R (R (R Z2805 u102 102) u114 114) u126 126),Z936,Z936⟩,⟨(R u32 Z1413 32),Z3339,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R (R (R Z2089 u33 33) u42 42) u169 169),Z3935,(R (R (R Z2089 u33 33) u42 42) u169 169),(R (R (R Z2089 u33 33) u42 42) u169 169)⟩⟩,⟨⟨Z554,Z2479,Z554,Z554⟩,⟨(R (R Z1070 u81 81) u93 93),Z2904,(R (R Z1070 u81 81) u93 93),(R (R Z1070 u81 81) u93 93)⟩,⟨(R u98 Z1736 98),Z3578,(R u98 Z1736 98),(R u98 Z1736 98)⟩,⟨(R u98 Z2152 98),Z4029,(R u98 Z2152 98),(R u98 Z2152 98)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z2230,Z4115,(R u65 Z130 65)⟩,⟨(R (R u78 (R (R Z722 u70 70) u77 77) 78) u94 94),(R (R Z2641 u119 119) u123 123),(R (R u78 (R (R Z722 u70 70) u77 77) 78) u94 94),(R (R u78 (R (R Z722 u70 70) u77 77) 78) u94 94)⟩,⟨(R u8 Z1192 8),Z2994,(R u8 Z1192 8),(R u8 Z1192 8)⟩,⟨(R u98 Z1838 98),Z3789,(R u98 Z1838 98),(R u98 Z1838 98)⟩⟩,⟨⟨Z346,Z2267,Z4153,Z346⟩,⟨(R u32 (R u8 Z797 8) 32),Z2700,(R u32 (R u8 Z797 8) 32),(R u32 (R u8 Z797 8) 32)⟩,⟨Z1369,(R u63 Z3235 63),Z1369,Z1369⟩,⟨(R (R Z2009 u111 111) u119 119),Z3882,(R (R Z2009 u111 111) u119 119),(R (R Z2009 u111 111) u119 119)⟩⟩,⟨⟨Z528,(R u63 Z2388 63),Z528,Z528⟩,⟨Z952,(R u63 Z2815 63),Z952,Z952⟩,⟨Z1436,Z3464,Z1436,Z1436⟩,⟨Z2100,Z3969,Z2100,Z2100⟩⟩,⟨⟨Z559,(R (R Z2485 u111 111) u128 128),Z559,Z559⟩,⟨Z1129,(R (R Z2910 u119 119) u128 128),Z1129,Z1129⟩,⟨Z1777,Z3619,Z1777,Z1777⟩,⟨(R u98 Z2160 98),Z4040,(R u98 Z2160 98),(R u98 Z2160 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z2193 u59 59),Z4048,(R u65 Z25 65)⟩,⟨Z564,(R (R (R (R Z2512 u17 17) u33 33) u50 50) u177 177),Z564,Z564⟩,⟨(R (R Z1155 u21 21) u31 31),(R (R (R Z2938 u25 25) u59 59) u61 61),(R (R Z1155 u21 21) u31 31),(R (R Z1155 u21 21) u31 31)⟩,⟨Z1790,Z3686,Z1790,Z1790⟩⟩,⟨⟨(R u8 Z305 8),Z2253,Z4127,(R u8 Z305 8)⟩,⟨(R u95 Z756 95),Z2652,(R u95 Z756 95),(R u95 Z756 95)⟩,⟨Z1277,Z3071,Z1277,Z1277⟩,⟨Z1898,Z3830,Z1898,Z1898⟩⟩,⟨⟨(R u65 Z441 65),Z2307,Z4160,(R u65 Z441 65)⟩,⟨(R u82 Z906 82),Z2745,(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z1381,(R u63 (R u32 Z3271 32) 63),Z1381,Z1381⟩,⟨Z2054,Z3919,Z2054,Z2054⟩⟩,⟨⟨Z542,(R u63 Z2398 63),Z542,Z542⟩,⟨(R Z964 u81 81),(R u63 Z2824 63),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R u127 (R u95 Z1599 95) 127),Z3540,(R u127 (R u95 Z1599 95) 127),(R u127 (R u95 Z1599 95) 127)⟩,⟨(R Z2112 u97 97),Z3977,(R Z2112 u97 97),(R Z2112 u97 97)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z2211,Z4105,(R u1 Z100 1)⟩,⟨Z614,(R (R (R Z2538 u81 81) u97 97) u114 114),Z614,Z614⟩,⟨(R u95 Z1166 95),(R (R Z2959 u123 123) u125 125),(R u95 Z1166 95),(R u95 Z1166 95)⟩,⟨(R Z1795 u97 97),Z3724,(R Z1795 u97 97),(R Z1795 u97 97)⟩⟩,⟨⟨Z317,Z2257,Z4131,Z317⟩,⟨Z777,Z2679,Z777,Z777⟩,⟨(R u82 Z1329 82),(R Z3096 u59 59),(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨Z1977,Z3841,Z1977,Z1977⟩⟩,⟨⟨(R u78 Z498 78),(R (R (R Z2326 u77 77) u111 111) u125 125),(R (R Z4166 u62 62) u126 126),(R u78 Z498 78)⟩,⟨Z917,(R (R Z2752 u119 119) u125 125),Z917,Z917⟩,⟨(R u32 Z1400 32),Z3333,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2064,Z3930,Z2064,Z2064⟩⟩,⟨⟨Z547,Z2435,Z547,Z547⟩,⟨(R u82 Z1000 82),(R (R Z2883 u40 40) u54 54),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u32 (R u30 Z1620 30) 32),Z3574,(R u32 (R u30 Z1620 30) 32),(R u32 (R u30 Z1620 30) 32)⟩,⟨(R u98 Z2145 98),Z4024,(R u98 Z2145 98),(R u98 Z2145 98)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z2222 u111 111) u123 123),Z4112,(R u65 Z127 65)⟩,⟨(R u78 (R (R Z719 u70 70) u77 77) 78),(R Z2619 u59 59),(R u78 (R (R Z719 u70 70) u77 77) 78),(R u78 (R (R Z719 u70 70) u77 77) 78)⟩,⟨Z1182,Z2965,Z1182,Z1182⟩,⟨(R u98 Z1828 98),Z3763,(R u98 Z1828 98),(R u98 Z1828 98)⟩⟩,⟨⟨Z342,Z2262,Z4137,Z342⟩,⟨(R u32 Z787 32),Z2690,(R u32 Z787 32),(R u32 Z787 32)⟩,⟨(R (R Z1366 u31 31) u59 59),(R Z3121 u123 123),(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩,⟨Z1997,Z3875,Z1997,Z1997⟩⟩,⟨⟨Z519,(R u78 Z2362 78),Z519,Z519⟩,⟨Z937,(R u63 Z2808 63),Z937,Z937⟩,⟨Z1424,Z3341,Z1424,Z1424⟩,⟨Z2091,Z3938,Z2091,Z2091⟩⟩,⟨⟨Z555,(R (R Z2482 u111 111) u128 128),Z555,Z555⟩,⟨(R u82 Z1103 82),(R (R Z2906 u119 119) u128 128),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R (R (R u98 (R (R Z1745 u66 66) u97 97) 98) u102 102) u114 114),Z3579,(R (R (R u98 (R (R Z1745 u66 66) u97 97) 98) u102 102) u114 114),(R (R (R u98 (R (R Z1745 u66 66) u97 97) 98) u102 102) u114 114)⟩,⟨(R u98 Z2154 98),Z4030,(R u98 Z2154 98),(R u98 Z2154 98)⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z2233,Z4118,(R u65 Z232 65)⟩,⟨(R (R u78 (R Z723 u70 70) 78) u94 94),(R (R Z2642 u119 119) u123 123),(R (R u78 (R Z723 u70 70) 78) u94 94),(R (R u78 (R Z723 u70 70) 78) u94 94)⟩,⟨(R u32 (R u8 Z1202 8) 32),Z2995,(R u32 (R u8 Z1202 8) 32),(R u32 (R u8 Z1202 8) 32)⟩,⟨(R u98 Z1839 98),Z3803,(R u98 Z1839 98),(R u98 Z1839 98)⟩⟩,⟨⟨(R Z347 u72 72),Z2268,Z4154,(R Z347 u72 72)⟩,⟨(R u78 Z807 78),(R (R (R Z2722 u21 21) u54 54) u61 61),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1370,(R u63 Z3244 63),Z1370,Z1370⟩,⟨(R (R Z2010 u111 111) u119 119),Z3883,(R (R Z2010 u111 111) u119 119),(R (R Z2010 u111 111) u119 119)⟩⟩,⟨⟨Z529,(R u63 Z2390 63),Z529,Z529⟩,⟨Z953,(R u63 Z2817 63),Z953,Z953⟩,⟨Z1440,Z3465,Z1440,Z1440⟩,⟨Z2102,Z3971,Z2102,Z2102⟩⟩,⟨⟨Z560,(R (R Z2486 u111 111) u128 128),Z560,Z560⟩,⟨Z1136,Z2912,Z1136,Z1136⟩,⟨Z1778,Z3620,Z1778,Z1778⟩,⟨(R u98 Z2163 98),Z4041,(R u98 Z2163 98),(R u98 Z2163 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z2195 u59 59),(R (R Z4049 u62 62) u126 126),(R u65 Z28 65)⟩,⟨Z597,(R (R (R (R Z2513 u17 17) u33 33) u50 50) u177 177),Z597,Z597⟩,⟨Z1156,Z2946,Z1156,Z1156⟩,⟨Z1791,Z3716,Z1791,Z1791⟩⟩,⟨⟨(R u8 Z308 8),Z2254,Z4128,(R u8 Z308 8)⟩,⟨(R u95 Z758 95),(R (R (R (R Z2670 u20 20) u36 36) u50 50) u180 180),(R u95 Z758 95),(R u95 Z758 95)⟩,⟨(R (R Z1282 u81 81) u93 93),Z3091,(R (R Z1282 u81 81) u93 93),(R (R Z1282 u81 81) u93 93)⟩,⟨(R (R Z1900 u97 97) u102 102),Z3831,(R (R Z1900 u97 97) u102 102),(R (R Z1900 u97 97) u102 102)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z2323 u111 111) u125 125),(R (R Z4161 u62 62) u126 126),(R u65 Z446 65)⟩,⟨(R u82 Z907 82),(R (R Z2747 u119 119) u125 125),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨(R u95 Z1384 95),(R u63 Z3272 63),(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨(R (R Z2059 u72 72) u102 102),Z3923,(R (R Z2059 u72 72) u102 102),(R (R Z2059 u72 72) u102 102)⟩⟩,⟨⟨Z543,(R u63 Z2399 63),Z543,Z543⟩,⟨(R Z966 u81 81),(R u63 Z2826 63),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R (R u95 (R Z1600 u93 93) 95) u96 96),Z3542,(R (R u95 (R Z1600 u93 93) 95) u96 96),(R (R u95 (R Z1600 u93 93) 95) u96 96)⟩,⟨(R Z2114 u97 97),Z3979,(R Z2114 u97 97),(R Z2114 u97 97)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z2217 u111 111) u123 123),Z4108,(R u1 Z102 1)⟩,⟨(R u29 (R u13 Z630 13) 29),(R (R (R Z2539 u81 81) u97 97) u114 114),(R u29 (R u13 Z630 13) 29),(R u29 (R u13 Z630 13) 29)⟩,⟨(R u95 Z1169 95),(R (R Z2960 u123 123) u125 125),(R u95 Z1169 95),(R u95 Z1169 95)⟩,⟨(R Z1796 u97 97),Z3758,(R Z1796 u97 97),(R Z1796 u97 97)⟩⟩,⟨⟨Z318,Z2258,(R (R Z4132 u62 62) u126 126),Z318⟩,⟨(R u8 Z782 8),Z2680,(R u8 Z782 8),(R u8 Z782 8)⟩,⟨Z1341,(R (R Z3118 u123 123) u128 128),Z1341,Z1341⟩,⟨(R (R Z1982 u37 37) u40 40),Z3858,(R (R Z1982 u37 37) u40 40),(R (R Z1982 u37 37) u40 40)⟩⟩,⟨⟨Z512,(R (R (R Z2328 u77 77) u111 111) u125 125),(R (R Z4167 u62 62) u126 126),Z512⟩,⟨Z934,Z2783,Z934,Z934⟩,⟨(R u32 Z1401 32),Z3335,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2076,Z3931,Z2076,Z2076⟩⟩,⟨⟨Z548,(R (R Z2459 u40 40) u46 46),Z548,Z548⟩,⟨(R u82 Z1007 82),(R Z2884 u40 40),(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨(R u32 Z1623 32),Z3575,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u98 Z2148 98),Z4025,(R u98 Z2148 98),(R u98 Z2148 98)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z2223,(R (R Z4113 u62 62) u126 126),(R u65 Z128 65)⟩,⟨(R (R u78 (R Z720 u77 77) 78) u94 94),(R Z2620 u59 59),(R (R u78 (R Z720 u77 77) 78) u94 94),(R (R u78 (R Z720 u77 77) 78) u94 94)⟩,⟨(R u32 (R u8 Z1190 8) 32),(R (R (R (R (R Z2990 u26 26) u42 42) u50 50) u62 62) u186 186),(R u32 (R u8 Z1190 8) 32),(R u32 (R u8 Z1190 8) 32)⟩,⟨(R u98 Z1836 98),Z3764,(R u98 Z1836 98),(R u98 Z1836 98)⟩⟩,⟨⟨Z344,Z2265,Z4139,Z344⟩,⟨(R u32 (R u8 Z794 8) 32),Z2691,(R u32 (R u8 Z794 8) 32),(R u32 (R u8 Z794 8) 32)⟩,⟨(R (R (R Z1367 u25 25) u31 31) u59 59),(R (R Z3122 u123 123) u128 128),(R (R (R Z1367 u25 25) u31 31) u59 59),(R (R (R Z1367 u25 25) u31 31) u59 59)⟩,⟨(R (R Z2005 u111 111) u119 119),Z3880,(R (R Z2005 u111 111) u119 119),(R (R Z2005 u111 111) u119 119)⟩⟩,⟨⟨Z522,(R u78 Z2368 78),Z522,Z522⟩,⟨(R (R (R Z940 u17 17) u20 20) u147 147),(R u63 Z2811 63),(R (R (R Z940 u17 17) u20 20) u147 147),(R (R (R Z940 u17 17) u20 20) u147 147)⟩,⟨Z1429,Z3460,Z1429,Z1429⟩,⟨Z2093,(R (R Z3939 u62 62) u126 126),Z2093,Z2093⟩⟩,⟨⟨Z556,(R Z2483 u111 111),Z556,Z556⟩,⟨(R u82 Z1109 82),(R (R Z2907 u119 119) u128 128),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z1746,Z3614,Z1746,Z1746⟩,⟨(R u98 Z2157 98),(R (R Z4033 u62 62) u126 126),(R u98 Z2157 98),(R u98 Z2157 98)⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z2242,Z4122,(R u65 Z233 65)⟩,⟨Z724,(R (R Z2645 u119 119) u123 123),Z724,Z724⟩,⟨Z1212,Z3007,Z1212,Z1212⟩,⟨Z1892,Z3809,Z1892,Z1892⟩⟩,⟨⟨Z406,Z2269,Z4156,Z406⟩,⟨Z810,(R (R (R Z2726 u21 21) u37 37) u61 61),Z810,Z810⟩,⟨(R u95 Z1372 95),(R u63 (R (R (R Z3247 u31 31) u59 59) u61 61) 63),(R u95 Z1372 95),(R u95 Z1372 95)⟩,⟨Z2042,Z3884,Z2042,Z2042⟩⟩,⟨⟨Z531,(R u63 Z2392 63),Z531,Z531⟩,⟨Z961,(R u63 Z2820 63),Z961,Z961⟩,⟨(R Z1441 u96 96),Z3467,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2103,Z3972,Z2103,Z2103⟩⟩,⟨⟨Z561,Z2488,Z561,Z561⟩,⟨(R (R Z1151 u21 21) u31 31),(R (R Z2933 u59 59) u61 61),(R (R Z1151 u21 21) u31 31),(R (R Z1151 u21 21) u31 31)⟩,⟨Z1780,Z3682,Z1780,Z1780⟩,⟨Z2170,Z4044,Z2170,Z2170⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
