import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s2577747 : Store4 := (node (node (node (node (node (lf 90119) (lf 1396146674501828630) (lf 134706483585203) (lf 14631329882)) (node (lf 30238650327047) (lf 1679555) (lf 3440943) (lf 30238650327047)) (node (lf 157232243359766) (lf 133605361361107) (lf 3539313) (lf 157232243359766)) (node (lf 15637881001) (lf 14832853205) (lf 13825064995) (lf 15637881001))) (node (node (lf 11208351879) (lf 66524816023607) (lf 1693419987324829752) (lf 15369617486)) (node (lf 100615985488007) (lf 127008023060679) (lf 3440961) (lf 100615985488007)) (node (lf 417827) (lf 14832804051) (lf 95667712540696) (lf 417827)) (node (lf 11879686315) (lf 958565) (lf 117659421818926) (lf 11879686315))) (node (node (lf 113811198697611) (lf 11584825526706189451290) (lf 15906611389) (lf 128657491050586)) (node (lf 1269787) (lf 129206509478091) (lf 3490127) (lf 1269787)) (node (lf 1482925) (lf 118761685926086) (lf 102265050841116) (lf 1482925)) (node (lf 96768768655502) (lf 1044962122311188646) (lf 128655075131446) (lf 96768768655502))) (node (node (lf 12013723795) (lf 12685107357) (lf 3490073) (lf 16242221170)) (node (lf 120409073885339) (lf 183623744045126) (lf 3309923) (lf 120409073885339)) (node (lf 100617059360903) (lf 6241869851) (lf 119857371365406) (lf 100617059360903)) (node (lf 1482805) (lf 129758144512170) (lf 12483231802) (lf 1482805)))) (node (node (node (lf 1335431) (lf 101717107859607) (lf 134156727763122) (lf 1876163)) (node (lf 87421443301523) (lf 1876169) (lf 3277107) (lf 87421443301523)) (node (lf 19193389078) (lf 133605361344659) (lf 3252619) (lf 19193389078)) (node (lf 129204361732267) (lf 14832738461) (lf 14631067738) (lf 129204361732267))) (node (node (lf 13356032135) (lf 66524816023593) (lf 942139) (lf 13825409102)) (node (lf 6715326495144419672198) (lf 127007486173319) (lf 3547567) (lf 6715326495144419672198)) (node (lf 1466531) (lf 14564368533) (lf 13087473688) (lf 1466531)) (node (lf 15906250925) (lf 2007269) (lf 11677925422) (lf 15906250925))) (node (node (lf 113811198828687) (lf 102816351084699) (lf 3195139) (lf 827488)) (node (lf 50029859676187) (lf 120410416439435) (lf 3359063) (lf 50029859676187)) (node (lf 1368103) (lf 1777753) (lf 10469769244) (lf 1368103)) (node (lf 92487031319405306755432466) (lf 66528037642343) (lf 12482773050) (lf 92487031319405306755432466))) (node (node (lf 14161436819) (lf 21475369020) (lf 3473695) (lf 15435956326)) (node (lf 120407194820747) (lf 113813011087502) (lf 3457383) (lf 120407194820747)) (node (lf 6715398561535624495238) (lf 120410684874907) (lf 126454441230366) (lf 6715398561535624495238)) (node (lf 7852171285) (lf 13429720636300764741676) (lf 14362001472) (lf 7852171285)))) (node (node (node (lf 1597579) (lf 101167352135830) (lf 66528306159701) (lf 917571)) (node (lf 100615985504407) (lf 1026937276964864194) (lf 3473719) (lf 100615985504407)) (node (lf 87971601793166) (lf 8929206034056095482002) (lf 3473785) (lf 87971601793166)) (node (lf 129205167055019) (lf 106994141370980030466244642) (lf 15436374118) (lf 129205167055019))) (node (node (lf 10403045515) (lf 101716906541208) (lf 2007277) (lf 126458199326806)) (node (lf 1253401) (lf 8486466154191170060422) (lf 3260741) (lf 1253401)) (node (lf 434221) (lf 48934106488855) (lf 10201333784) (lf 434221)) (node (lf 20267261994) (lf 1612345848116297766) (lf 13087719478) (lf 20267261994))) (node (node (lf 927837191354310790) (lf 846779546229620890) (lf 3350935) (lf 917600)) (node (lf 50029859659787) (lf 8634004080183119200394) (lf 3539287) (lf 50029859659787)) (node (lf 56628003266567) (lf 66526426882073) (lf 10940039198) (lf 56628003266567)) (node (lf 133603213615283) (lf 1925227) (lf 117660227125306) (lf 133603213615283))) (node (node (lf 954862087519248530) (lf 680003) (lf 3227941) (lf 15704457322)) (node (lf 6862900449933387776138) (lf 925775) (lf 3309929) (lf 6862900449933387776138)) (node (lf 1384489) (lf 120410617757850) (lf 10604183582) (lf 1384489)) (node (lf 16443154611) (lf 202317723697256) (lf 1876032) (lf 16443154611)))) (node (node (node (lf 1105927) (lf 1515577) (lf 1103514964915290292) (lf 117661569302606)) (node (lf 118209782161559) (lf 12027736546106338197510) (lf 3440955) (lf 118209782161559)) (node (lf 10805821596) (lf 7852466261) (lf 3219847) (lf 10805821596)) (node (lf 8633859947400709554314) (lf 8929278099347788546210) (lf 16241680498) (lf 8633859947400709554314))) (node (node (lf 13624369291) (lf 4094124059) (lf 1941693) (lf 14630518874)) (node (lf 828750302635278484) (lf 127557845983430) (lf 3211591) (lf 828750302635278484)) (node (lf 1482915) (lf 1540278906820018198) (lf 10201464856) (lf 1482915)) (node (lf 97318524477583) (lf 128108608643239) (lf 12214599734) (lf 97318524477583))) (node (node (lf 5570224147) (lf 35738221977629) (lf 3547567) (lf 15704342629)) (node (lf 102814874558611) (lf 14832738507) (lf 3440993) (lf 102814874558611)) (node (lf 127005338443943) (lf 119311374647496) (lf 10603749406) (lf 127005338443943)) (node (lf 133603213598867) (lf 130307900334251) (lf 15369453626) (lf 133603213598867))) (node (node (lf 47830836387863) (lf 1728707) (lf 3309863) (lf 47830836387863)) (node (lf 51131384569877) (lf 1728595) (lf 3375473) (lf 51131384569877)) (node (lf 12416524455) (lf 53332555816989) (lf 12483584058) (lf 12416524455)) (node (lf 12685058197) (lf 7852679219) (lf 983104) (lf 12685058197))))) (node (node (node (node (lf 9518817198302440800262) (lf 1396146674501730326) (lf 133605898215603) (lf 786499)) (node (lf 47830836371463) (lf 1745091) (lf 3457327) (lf 47830836371463)) (node (lf 157232243359766) (lf 133605361377491) (lf 3277173) (lf 157232243359766)) (node (lf 1400875) (lf 14832853197) (lf 13825761358) (lf 1400875))) (node (node (lf 13355835527) (lf 66524279136297) (lf 13872496542763149099064) (lf 126457662455886)) (node (lf 118208171532423) (lf 118210990497927) (lf 3473729) (lf 118208171532423)) (node (lf 811043) (lf 16443416787) (lf 100065759117336) (lf 811043)) (node (lf 12684992683) (lf 1876195) (lf 11677728814) (lf 12684992683))) (node (node (lf 96217938911367) (lf 103916399648939) (lf 134156258083004) (lf 14630649946)) (node (lf 17044376608787) (lf 129207314784459) (lf 3539279) (lf 17044376608787)) (node (lf 1876141) (lf 118761685926038) (lf 10469507100) (lf 1876141)) (node (lf 96218677297294) (lf 127558852591782) (lf 12214730806) (lf 96218677297294))) (node (node (lf 14161207443) (lf 175926223011896) (lf 3522841) (lf 983141)) (node (lf 102815008776339) (lf 13893189830) (lf 3342691) (lf 102815008776339)) (node (lf 127005875364007) (lf 6107586587) (lf 10603986974) (lf 127005875364007)) (node (lf 7852171315) (lf 129758144315562) (lf 548928) (lf 7852171315)))) (node (node (node (lf 1597575) (lf 100617327796375) (lf 1099011914909499570) (lf 15436636262)) (node (lf 100615582834835) (lf 1745101) (lf 3326259) (lf 100615582834835)) (node (lf 88521357615247) (lf 8043744303020015894674) (lf 3375481) (lf 88521357615247)) (node (lf 102815948431499) (lf 995415378645057692) (lf 786467) (lf 102815948431499))) (node (node (lf 891803995751956615) (lf 66524816023577) (lf 876635) (lf 119861129461846)) (node (lf 7895918115861830975622) (lf 127008023044231) (lf 3178821) (lf 7895918115861830975622)) (node (lf 1859747) (lf 16443482325) (lf 113259898847256) (lf 1859747)) (node (lf 15906349229) (lf 1892455) (lf 102266795671606) (lf 15906349229))) (node (node (lf 783713206178758790) (lf 103366643826858) (lf 3285391) (lf 1876064)) (node (lf 32437673615379) (lf 129206509461643) (lf 3424599) (lf 32437673615379)) (node (lf 56628003282983) (lf 66526426882133) (lf 128653330300956) (lf 56628003282983)) (node (lf 102816619602099) (lf 13282160193960349040680) (lf 12482797626) (lf 102816619602099))) (node (node (lf 7748434236364146507923) (lf 21475369016) (lf 3490079) (lf 15436021862)) (node (lf 120409073901723) (lf 7583948877) (lf 3506535) (lf 120409073901723)) (node (lf 8486285992611741450374) (lf 120960977617098) (lf 128653464518686) (lf 8486285992611741450374)) (node (lf 12416622771) (lf 15906726093) (lf 14630469696) (lf 12416622771)))) (node (node (node (lf 1335443) (lf 828762948696850582) (lf 13724904574675183108148) (lf 1597552)) (node (lf 118208171548823) (lf 1630279) (lf 3506487) (lf 118208171548823)) (node (lf 87971601760398) (lf 6241820755) (lf 3506553) (lf 87971601760398)) (node (lf 129204361715851) (lf 133606435250403) (lf 15704809578) (lf 129204361715851))) (node (node (lf 11476787339) (lf 1531963) (lf 2007261) (lf 128657222615126)) (node (lf 10330573028832560988180) (lf 14564270279) (lf 3293509) (lf 10330573028832560988180)) (node (lf 10773348927599370633250) (lf 1540279456911474758) (lf 10201374744) (lf 10773348927599370633250)) (node (lf 20267261990) (lf 1612345848116068390) (lf 113261912113206) (lf 20267261990))) (node (node (lf 3422724115) (lf 102816283967642) (lf 3449251) (lf 16241279072)) (node (lf 50031738740763) (lf 8634058123378647646346) (lf 3244381) (lf 50031738740763)) (node (lf 88859811120682653817520134) (lf 66526963769369) (lf 100066161770526) (lf 88859811120682653817520134)) (node (lf 102816619585683) (lf 7315742819) (lf 119859250413626) (lf 102816619585683))) (node (node (lf 954862087519273109) (lf 811075) (lf 3260709) (lf 16241279088)) (node (lf 8043492070650799079562) (lf 7584096333) (lf 3342697) (lf 8043492070650799079562)) (node (lf 3825541159) (lf 1810525) (lf 11678277678) (lf 3825541159)) (node (lf 12685090997) (lf 1990771) (lf 15435874368) (lf 12685090997)))) (node (node (node (lf 2617434119) (lf 35737953558581) (lf 1693419988130267224) (lf 119860592590926)) (node (lf 100615985488019) (lf 118211393167559) (lf 3473723) (lf 100615985488019)) (node (lf 10805805208) (lf 7852499029) (lf 3383707) (lf 10805805208)) (node (lf 4094009387) (lf 1876069) (lf 983075) (lf 4094009387))) (node (node (lf 13624500363) (lf 3959840811) (lf 1810621) (lf 14630559834)) (node (lf 972865490711134356) (lf 1663051) (lf 3293511) (lf 972865490711134356)) (node (lf 1417385) (lf 119311441748167) (lf 10201530392) (lf 1417385)) (node (lf 792729753094504590) (lf 127008828350631) (lf 12214640694) (lf 792729753094504590))) (node (node (lf 5570453523) (lf 35738221912093) (lf 3383707) (lf 15705350250)) (node (lf 120407060603027) (lf 15906480331) (lf 3490145) (lf 120407060603027)) (node (lf 100616656707719) (lf 119311240331416) (lf 13087522846) (lf 100616656707719)) (node (lf 6863008549520194945170) (lf 130307900137643) (lf 126456320278586) (lf 6863008549520194945170))) (node (node (lf 47832447000599) (lf 1859779) (lf 3162411) (lf 47832447000599)) (node (lf 103914654638229) (lf 102158438020455122562727954) (lf 3441009) (lf 103914654638229)) (node (lf 15637749927) (lf 53332555767837) (lf 524323) (lf 15637749927)) (node (lf 16443220149) (lf 63228563054643) (lf 13826023502) (lf 16443220149))))) (node (node (node (node (lf 1138823) (lf 1396146124410372118) (lf 134156727894226) (lf 1597536)) (node (lf 47832447049751) (lf 1679561) (lf 3506479) (lf 47832447049751)) (node (lf 157232243359766) (lf 120410953375891) (lf 3309941) (lf 157232243359766)) (node (lf 90068884532266470469812234) (lf 14832853149) (lf 14362632278) (lf 90068884532266470469812234))) (node (node (lf 11208417415) (lf 66524279136281) (lf 942187) (lf 128656685744206)) (node (lf 118209782210711) (lf 127008023109831) (lf 3506497) (lf 118209782210711)) (node (lf 1368227) (lf 14832836821) (lf 102264782405656) (lf 1368227)) (node (lf 15906218155) (lf 1908965) (lf 126455514972206) (lf 15906218155))) (node (node (lf 113810124955783) (lf 103916399648923) (lf 3162371) (lf 133055537627226)) (node (lf 17044376608779) (lf 120410282221707) (lf 3162451) (lf 17044376608779)) (node (lf 1876149) (lf 118761685827734) (lf 113260167282716) (lf 1876149)) (node (lf 11879678120) (lf 127008761233574) (lf 133053121708086) (lf 11879678120))) (node (node (lf 12013756563) (lf 175926223011896) (lf 3359007) (lf 1876088)) (node (lf 120407194820755) (lf 13893189774) (lf 3359079) (lf 120407194820755)) (node (lf 127005338427527) (lf 121510733439131) (lf 10604027934) (lf 127005338427527)) (node (lf 4094107701) (lf 129207784521898) (lf 1597504) (lf 4094107701)))) (node (node (node (lf 1204363) (lf 828762948696850582) (lf 133605831098546) (lf 15704342595)) (node (lf 118207768879251) (lf 1876173) (lf 3359031) (lf 118207768879251)) (node (lf 88521357582479) (lf 8929188018558074372242) (lf 3424633) (lf 88521357582479)) (node (lf 129205167038635) (lf 193520556802136) (lf 1335392) (lf 129205167038635))) (node (node (lf 1138699) (lf 101717107974297) (lf 876603) (lf 14362083414)) (node (lf 7896026202252887867526) (lf 7896134315035445444742) (lf 3195205) (lf 7896026202252887867526)) (node (lf 368681) (lf 14832803989) (lf 117657945423896) (lf 368681)) (node (lf 1433647) (lf 57731273252903) (lf 12214337590) (lf 1433647))) (node (node (lf 927828394254614662) (lf 103366643826842) (lf 3293443) (lf 15435874400)) (node (lf 50029859659795) (lf 129207314768011) (lf 3473751) (lf 50029859659795)) (node (lf 30239724199943) (lf 66526963769431) (lf 10469900316) (lf 30239724199943)) (node (lf 133602945179827) (lf 13282196222757368004648) (lf 13087752250) (lf 133602945179827))) (node (node (lf 29139004497941) (lf 581699) (lf 3522847) (lf 15704391786)) (node (lf 120409073868947) (lf 7584096335) (lf 3539303) (lf 120409073868947)) (node (lf 8486322021408760414342) (lf 120960977617050) (lf 10604118046) (lf 8486322021408760414342)) (node (lf 12685058227) (lf 15906726061) (lf 786496) (lf 12685058227)))) (node (node (node (lf 1597587) (lf 101167352037526) (lf 16443662549) (lf 16241942642)) (node (lf 100615582834823) (lf 56630687948871) (lf 3522871) (lf 100615582834823)) (node (lf 87421510402190) (lf 7852433491) (lf 3539321) (lf 87421510402190)) (node (lf 129205167022219) (lf 8634112179769926238370) (lf 917539) (lf 129205167022219))) (node (node (lf 13624270987) (lf 4094124083) (lf 2007229) (lf 14362214486)) (node (lf 119307817394325) (lf 15638012103) (lf 3342661) (lf 119307817394325)) (node (lf 1384611) (lf 1540279456911474710) (lf 126454038577176) (lf 1384611)) (node (lf 166029410254886) (lf 1612345298024710182) (lf 117659958689846) (lf 166029410254886))) (node (node (lf 1812127763) (lf 1548349) (lf 3482023) (lf 983136)) (node (lf 102815008792731) (lf 761933) (lf 3318163) (lf 102815008792731)) (node (lf 100617059377319) (lf 119311441764505) (lf 102265185058846) (lf 100617059377319)) (node (lf 133603213631667) (lf 7315742763) (lf 12483035194) (lf 133603213631667))) (node (node (lf 1237015) (lf 1630403) (lf 3326245) (lf 983152)) (node (lf 1286173) (lf 925773) (lf 3244397) (lf 1286173)) (node (lf 7046897705) (lf 53332555817045) (lf 12214255651) (lf 7046897705)) (node (lf 12416622741) (lf 7852679267) (lf 15704342592) (lf 12416622741)))) (node (node (node (lf 4764917767) (lf 35737953558569) (lf 1693419988130267192) (lf 13825212494)) (node (lf 118208171532435) (lf 127007486189767) (lf 3350935) (lf 118208171532435)) (node (lf 319523) (lf 7852433429) (lf 86871619387416) (lf 319523)) (node (lf 7315234859) (lf 827491) (lf 1335416) (lf 7315234859))) (node (node (lf 96217938911371) (lf 3959840795) (lf 16443613405) (lf 15369715802)) (node (lf 972878684850667668) (lf 99740291233316286277107722) (lf 3342667) (lf 972878684850667668)) (node (lf 1482921) (lf 119311441748119) (lf 86871887822876) (lf 1482921)) (node (lf 96768768688294) (lf 127558852821190) (lf 15369420854) (lf 96768768688294))) (node (node (lf 12013707411) (lf 12685107381) (lf 3211543) (lf 917605)) (node (lf 102814874558603) (lf 15906611405) (lf 3514795) (lf 102814874558603)) (node (lf 127005875314855) (lf 1794139) (lf 113260301500446) (lf 127005875314855)) (node (lf 8929043885775664726162) (lf 129207851638955) (lf 128655343566906) (lf 8929043885775664726162))) (node (node (lf 30238650327059) (lf 1459221260487196738) (lf 3309867) (lf 30238650327059)) (node (lf 121508719763613) (lf 120410953392339) (lf 3457393) (lf 121508719763613)) (node (lf 12416589993) (lf 53332555702301) (lf 1335360) (lf 12416589993)) (node (lf 1499191) (lf 134706483716307) (lf 14362894422) (lf 1499191))))) (node (node (node (node (lf 1204359) (lf 101717107957911) (lf 134156727894194) (lf 1876035)) (node (lf 84023517546404981246148614) (lf 1745097) (lf 3522863) (lf 84023517546404981246148614)) (node (lf 19193389082) (lf 133605092909203) (lf 3342709) (lf 19193389082)) (node (lf 102816082665643) (lf 14832803997) (lf 14630469667) (lf 102816082665643))) (node (node (lf 13355901063) (lf 66524816023605) (lf 942171) (lf 13825343566)) (node (lf 118209782145159) (lf 118211393151111) (lf 3522881) (lf 118209782145159)) (node (lf 1400995) (lf 16443449557) (lf 10201071640) (lf 1400995)) (node (lf 12685025453) (lf 1941733) (lf 11677859886) (lf 12685025453))) (node (node (lf 113811198697607) (lf 103916399583387) (lf 3187075) (lf 14630715482)) (node (lf 32437673631771) (lf 129207314800843) (lf 3277139) (lf 32437673631771)) (node (lf 1026919682631073954) (lf 118211594469526) (lf 119857237147676) (lf 1026919682631073954)) (node (lf 1466419) (lf 1908841) (lf 12214796342) (lf 1466419))) (node (node (lf 14161240211) (lf 175926223011896) (lf 3440927) (lf 128658296356966)) (node (lf 102815008776331) (lf 13893157006) (lf 3424615) (lf 102815008776331)) (node (lf 127005875298439) (lf 121510733373595) (lf 15369224222) (lf 127005875298439)) (node (lf 7852204085) (lf 1941613) (lf 13825065024) (lf 7852204085)))) (node (node (node (lf 1335435) (lf 101167352135846) (lf 2007157) (lf 15705071722)) (node (lf 87421443301511) (lf 1876181) (lf 3424567) (lf 87421443301511)) (node (lf 87971601793174) (lf 8929206032956583854226) (lf 3449251) (lf 87971601793174)) (node (lf 102816082649227) (lf 1859683) (lf 1876003) (lf 102816082649227))) (node (node (lf 2885902347) (lf 101717107875993) (lf 745531) (lf 15369683030)) (node (lf 7896026205551422750854) (lf 8486430125394151096454) (lf 3227973) (lf 7896026205551422750854)) (node (lf 434217) (lf 1761367) (lf 119856968712216) (lf 434217)) (node (lf 166029410254886) (lf 1612345848116297798) (lf 12214362166) (lf 166029410254886))) (node (node (lf 927837191354310794) (lf 103366643761306) (lf 3326211) (lf 15704342624)) (node (lf 32437673615371) (lf 8043708269824413548682) (lf 3490135) (lf 32437673615371)) (node (lf 56628540203047) (lf 53332287348761) (lf 10469965852) (lf 56628540203047)) (node (lf 102816485367955) (lf 128108407095464) (lf 113262180548666) (lf 102816485367955))) (node (node (lf 46731190542357) (lf 614467) (lf 3178789) (lf 133056611369066)) (node (lf 120409073868939) (lf 794703) (lf 3211625) (lf 120409073868939)) (node (lf 8486322024707295297670) (lf 120960977551514) (lf 133051511095326) (lf 8486322024707295297670)) (node (lf 12148170901) (lf 1067481769849749676) (lf 827456) (lf 12148170901)))) (node (node (node (lf 873787397950750854) (lf 100617260679318) (lf 16443662517) (lf 1597560)) (node (lf 118207768879239) (lf 12027664488512300269574) (lf 3359035) (lf 118207768879239)) (node (lf 88521357631641) (lf 5704933397) (lf 3187075) (lf 88521357631641)) (node (lf 6862972516324592599178) (lf 8929260084949279064226) (lf 1335408) (lf 6862972516324592599178))) (node (node (lf 11476885643) (lf 4094124075) (lf 1941725) (lf 14362280022)) (node (lf 119309428072601) (lf 15638143177) (lf 3162439) (lf 119309428072601)) (node (lf 1417379) (lf 1540279456911376406) (lf 128653061865496) (lf 1417379)) (node (lf 97318524510375) (lf 128108608643271) (lf 119858981978166) (lf 97318524510375))) (node (node (lf 3422740499) (lf 35738222026781) (lf 3514795) (lf 15436914790)) (node (lf 120407194837147) (lf 893005) (lf 3375457) (lf 120407194837147)) (node (lf 96218610196615) (lf 119311441666201) (lf 10603724830) (lf 96218610196615)) (node (lf 133602945163411) (lf 130307900334283) (lf 12483076154) (lf 133602945163411))) (node (node (lf 30238650343447) (lf 1663171) (lf 3162407) (lf 30238650343447)) (node (lf 33537051025429) (lf 925793) (lf 3285391) (lf 33537051025429)) (node (lf 11879653543) (lf 53332555817037) (lf 12215148598) (lf 11879653543)) (node (lf 16443187381) (lf 7852679251) (lf 917568) (lf 16443187381)))) (node (node (node (lf 10134610055) (lf 35737953558553) (lf 1693419988130136120) (lf 13825253454)) (node (lf 118209782145171) (lf 113812943986823) (lf 3375425) (lf 118209782145171)) (node (lf 352291) (lf 14564368595) (lf 10939990040) (lf 352291)) (node (lf 7315365933) (lf 860261) (lf 13087653934) (lf 7315365933))) (node (node (lf 113810124955787) (lf 3959775259) (lf 16443482301) (lf 126458467762266)) (node (lf 972878685320454294) (lf 120410416455883) (lf 3457359) (lf 972878685320454294)) (node (lf 1876137) (lf 118211661586583) (lf 100066027552796) (lf 1876137)) (node (lf 96768768688270) (lf 127558852821158) (lf 126456051843126) (lf 96768768688270))) (node (node (lf 10403111059) (lf 12685107373) (lf 3424537) (lf 1876080)) (node (lf 120407060603019) (lf 1695823) (lf 3539297) (lf 120407060603019)) (node (lf 127004935774343) (lf 6241869907) (lf 117658348077086) (lf 127004935774343)) (node (lf 8929061900174174208146) (lf 129758144512202) (lf 12483166266) (lf 8929061900174174208146))) (node (node (lf 47830836371475) (lf 1646787) (lf 3359023) (lf 47830836371475)) (node (lf 1302559) (lf 133605092925651) (lf 3482023) (lf 1302559)) (node (lf 15637815465) (lf 12839352759550854397980) (lf 1597603) (lf 15637815465)) (node (lf 1396146674501828646) (lf 134706483716275) (lf 14630469699) (lf 1396146674501828646))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x18a233bc3030681 0x19ee32a867985da 0xd141838097002d 0xb04148829b0682) (w 0xebc335467d8596 0x1a0628d84e48cff 0x1a161da8683893e 0x127c343c51b08c9)) (q (w 0x1202345c1050d13 0x6bc273868d8a1e 0x16a40a783b50d1f 0xb92348c66b0b8e) (w 0x1a5600b86938066 0xd0c1f182a7011a 0xa4416083df07fa 0x10c41d484150536))) (q (q (w 0xf2432a46978692 0xd4c29a46998c9a 0x1a7628d849e8d37 0x14e234fc68904d1) (w 0x1a8633a865106a6 0x412351c09f0d29 0x191c2b885e101a6 0xb94019804a8d4b)) (q (w 0x1a5604e86948d4f 0x1a9e16083e30d4e 0x13a420e84550a21 0x16e41d782210d53) (w 0x129a355c64d0caa 0x1ab613584a788b2 0x148c1d7822109da 0x119a357c3530a6a)))) (q (q (q (w 0x19fc35284e70a1e 0x193233fc6ab0d5e 0x129234dc66b0d36 0x1aae235826b08ae) (w 0x171c29d86a5043e 0x27c34d867f0792 0x1a9c0c98191002e 0x1d434b86a10d2a)) (q (w 0xe3c1fe834306d6 0xa4416083e307be 0xa4c152829b054e 0x10cc218840f0752) (w 0x93233fc349082a 0x41435286958182 0x9ac24f845b08ca 0x171c2b8853b043e))) (q (q (w 0x1a6e287850c8d2f 0x9ac20e86a58942 0x1abe00f82e68d4f 0xff41ef82cb002e) (w 0x19fc1a08345060e 0x175233fc4310692 0xe4c1de46b181a6 0x19441e386990d67)) (q (w 0x7c18380168d6b 0xadc1738341068a 0xb0401983e28d6f 0x23404b8291002e) (w 0xd041a3835705ce 0x1aee1ab82908d73 0xff41ef82c10cfa 0x105421883a90d72))))) (q (q (q (q (w 0x1ae628d847e8cfb 0xf2420d81b10a16 0x1692290c5350a42 0x14340d884230792) (w 0x128422d845308fe 0x1484115826b093e 0x14ec03b86968847 0x108e21185c70ae2)) (q (w 0x424290c6870a15 0x88403b85a5883e 0x19d42e1856d0a72 0x11401082170846) (w 0x103c173833d008e 0x143428784d88847 0x1af61e4841a8d2f 0x100400b84230571))) (q (q (w 0xb1c33f8435060e 0xb0414886b7077a 0xb8c16583a9082a 0x10c41f081830cfa) (w 0x1ade00f80168847 0xd1c20682e700c2 0x108e17182cb0846 0x42435fc68709ad)) (q (w 0x1b0e21785e08d83 0x1b1e35e86c58c8e 0x19d42e18221083d 0x119422d850b0d8e) (w 0x10bc2aa46c78212 0x1b1e36386c98ac2 0x1692365c51b0a15 0x19ac29a85690456)))) (q (q (q (w 0x5c04e809f0d8e 0x92c1738075003e 0xff41ff83dd068e 0xb2c16384230726) (w 0x10d4207867d05c6 0x143420f44238cfe 0x146c26b467d88a6 0x1b36340850a8d8f)) (q (w 0x1b3e1e486bd075e 0x19a224bc51b092d 0xbdc2b646d185ee 0x1b5636786c48da7) (w 0x114c36bc4a104d5 0x88436cc41f0a1a 0x1b5433a85c30db7 0xa9414986d1081e))) (q (q (w 0xdac21883df071e 0xa6c14882c10866 0x143c25046d58752 0x19ac36d85be8dbb) (w 0x1b7e22a84e88db7 0x107c0a78511076a 0x170c36782210b4e 0x1b6c34885118d9e)) (q (w 0xa4c20786d50322 0xe3c1f18183054a 0xa6c14882c107be 0x5aa348c4310752) (w 0x8440bc81470312 0x1a4435186d5842e 0x10c41f182a7054a 0xea414d82910582)))))) (q (q (q (q (q (w 0x1954367864c8d23 0xff41ff86910ca2 0xa4416083df071e 0x108c14982a50536) (w 0x10c420783a90cfe 0xf82211c417082a 0x174233fc1270256 0x1a8e0ec8691885e)) (q (w 0x76c0a781910b41 0x75434846db8b6a 0x5a40eb80168dc3 0x51c17381890042) (w 0xa741e283bd02f6 0x19c12686908dc7 0x1b9e34e847e8dcb 0x1b92374c1b504d6))) (q (q (w 0x105421a830b0802 0x108c1ef82c70c56 0x1232372c4310cfe 0x7fc20e86cb8d96) (w 0x71c2da86db0442 0x18c41e486a30dc2 0xa44372840d0dc6 0xb2c16382c10c56)) (q (w 0x103c1d483df07c2 0x18d431b8417082a 0x1a8e218867f0846 0x65408280d30ba1) (w 0xb2c22983e308ce 0xec42af801709ce 0x52403a8091012a 0x864296820f0422)))) (q (q (q (w 0x19fc35e841d06a6 0xcc35b46db8792 0x1a4235bc3dd05d2 0x52410b86b70496) (w 0x13941d783b10526 0x19fc36d850b08b6 0xdaa348c3c9071e 0x64412546b7858e)) (q (w 0x53c21785a10ba2 0x142c22d84e50762 0x4122d0c221083a 0x34c36dc41d0a42) (w 0x9342af822b0ba2 0x22c02f809b0a5a 0x1aa41d846e180ea 0x85c10881490432))) (q (q (w 0x16842da86910dc2 0x18c41e486b70c56 0xe3c1c983fd07fe 0x18dc31686350d46) (w 0x10d4219840f0846 0xf7a211c4310cfe 0x108c2d0c27704f6 0xcfc17144238862)) (q (w 0x1a8e14982e28d23 0xb8a354c2190421 0x5ec1e746e1854a 0x19b417b864e8dcb) (w 0x5a211c4230dd7 0xb92376c01f006a 0xb241b786ef8062 0xb2c34983e28de3))))) (q (q (q (q (w 0xa4416082e48de7 0x10541d4829f0046 0x10c433f86f3002e 0x11b622c846c8deb) (w 0xfa4238850909e9 0x11c60c881c287d3 0x195227ac14f035d 0x170a37bc67505ee)) (q (w 0x1b6410c8221042a 0xb9c17186ed0042 0x1bb61a6840f05ee 0xb1c1b583fd07bd) (w 0x190a37cc4330862 0x1bd437646fb85ee 0x10c433f86f3002e 0x60c12785d48ddb))) (q (q (w 0x41c0d880c101a6 0x11402385630b46 0x116c232847f05ce 0x8417344658a16) (w 0x16e404a82150dfb 0xd4410c82210a62 0x18e423286bd083a 0x1bb432886b50c9a)) (q (w 0x5c37c8435081e 0x1bd4218867f0de6 0x1ad6060824e88cb 0x1bac21184650ded) (w 0x5ec37183ce88cb 0xef41e283e1081a 0x1bd418584650726 0x19fc20b84150752)))) (q (q (q (w 0xcbc37586f30df2 0x1532232c4310846 0x16a2376c64306f2 0x84410c86a70dd2) (w 0x18c0a3818902d2 0x10341e3817b0292 0xa7437183bd078a 0xe4c1ef82c10522)) (q (w 0x105c20a840f0752 0x1c21886f30cfe 0x75c36a46e38306 0x14d42df86f38116) (w 0xd3436c822b0442 0x103c1d4866b0c9a 0x1c218867f082e 0x1bcc29c46f58dc6))) (q (q (w 0x8ac11082f70b86 0x10c433f84170752 0x1b0a379c6e3000e 0x75c36a805f049a) (w 0x191a361c647000e 0x13fc23446f7885e 0x21408286ff8906 0x38c0a78571035e)) (q (w 0x64412685a90182 0x1c060c186f70bc2 0x171c38081d90d89 0x10d41d486f30d86) (w 0x1be4218867f082e 0x1ba2379c6f50dc6 0x17840c885a9029e 0x60c36185c70dee))))))) (q (q (q (q (q (q (w 0xb8c14985108b53 0x103436a838f07ba 0x644126806700be 0x10d420783a903b2) (w 0x1c218867f082e 0x1b0e12b854c8a23 0x1ba6321842f0bbd 0x16a41a6851105ee)) (q (w 0x105c21a83a90de6 0x1b8c37c84310cfe 0x38c12645118dea 0x10bc2ea45a983b2) (w 0x1b6a379c4350b52 0x1b542dc8221010a 0x76412680c100be 0x1bcc2b1842f0baa))) (q (q (w 0x194432a86990c72 0x10d420783a90a22 0x1be4218867f082e 0x177a288c6e3000e) (w 0x1b562ea867f85ee 0x190a36dc14f0365 0x1bce17b86e3885e 0x1bcc37ac42f0c71)) (q (w 0x10d412586f38daa 0x119428883e107fe 0x1bac37c84310846 0x108e21886eb0b42) (w 0x11962f682f70bed 0x25c1a244238846 0x10ac21685d28a23 0xba4018836e8def)))) (q (q (q (w 0x60410746f98592 0xf0a380c15d0786 0x76400b470382ca 0x29408a47058252) (w 0x1c2611081fe8e0f 0x99c08382550d29 0x116c22a849f08d2 0x127a23fc47f0906)) (q (w 0x58c1df4497892e 0x9a434481088e17 0x1c3e02481108e1b 0x17f62fe8585002d) (w 0x129426dc4dd09b5 0x12fe27f84be8e23 0x123a260c4dd0981 0x162400b445388a6))) (q (q (w 0x15f400b44ff8c02 0x181400b457d8bca 0x15e400b45898b1a 0x114425a45798b9a) (w 0xdba2c6c47504fa 0x1aea2f2c383057e 0x115424146bb86aa 0x1c4e25181b30907)) (q (w 0x1c56008801501e1 0x1c5e13b827906d5 0x107a38cc51b0919 0x1c6424f471b8d4a) (w 0x124a38fc2030e3b 0x1c86235820308ae 0x119c265c50f0995 0x1322392c3370e47))))) (q (q (q (q (w 0x114c23347278a36 0x16c42bb80168e53 0x116622c84868aef 0xa42243c163042d) (w 0xd342e3472b8706 0x11aa396c5b90b6a 0x1a74264472f88ae 0x17b411086548993)) (q (w 0x115c242469d8b72 0x122222bc46b0366 0x112e23981c90896 0x11ae3178585028d) (w 0x11d2239c4ab04f9 0x43a228c13308a2 0x93a23ac0e30112 0xea4203448981de))) (q (q (w 0x92a2c2c3a30957 0x9a2317c24d006e 0x3ac08a47318e22 0x168c0c785888e67) (w 0x49409482168e6b 0x39c07184fe8e6f 0x6440de473981d6 0x39c01e81148e77)) (q (w 0x9d413c83468e7b 0x1d060c883e28e7f 0x4ca3a1c0490229 0xe4c1f043e987d2) (w 0x1d1e38982688e8b 0xb9a080c7290201 0x12fc2344749854a 0x123e346848e8e97)))) (q (q (q (w 0xb9c17180350095 0xac613a82b08d1b 0x19023a6c7250211 0x177637b85dd085e) (w 0xf0a3a7c2c906d5 0x9ec1e2475182c6 0xf241d9475384ea 0x1d5e35581088eab)) (q (w 0x15ce2b9859f002d 0x167e39f8737002d 0x160e2fd8583002d 0x10120f7c1ef00e1) (w 0x42239bc3a30752 0x5aa3acc1b30dfe 0x74c108416b824a 0x115427e475b8116))) (q (q (w 0x1d7e15482e68ebb 0x9aa3b0c71304d5 0x1d9622d8763893e 0xa9c3b3c04705cd) (w 0x24c08b810e8ed3 0x9d413b82e28ed7 0x16dc0a7863e8edb 0x1dc601382e68edf)) (q (w 0x1dce0f581f30499 0x7fa3bac49f04cd 0x6d23bbc1b5091e 0x145c222448f891e) (w 0x1de6099800308de 0x1c2208c411083d 0x8842fa477b8652 0x1b9c134477d8ce2)))))) (q (q (q (q (q (w 0x1114001477f8362 0xb241724445888e 0x116c2468200888f 0x1e0e01482e68f03) (w 0x1e1610186cb0841 0x116e246845b0ee9 0x12323bac7830385 0x1e1e10087658eca)) (q (w 0x127c3c4c25504cd 0x3f408d478b849a 0x87c110853a8f1b 0x125e24b82668f1f) (w 0x107a3c8c0eb06d9 0x53c1da4793844a 0x4ac1d183968f2b 0x1e5e22a8490872f))) (q (q (w 0x1e6601b803907c9 0x1e6e0c183e707c1 0x19423cec2c705d1 0xd41f2479f85e2) (w 0x88413547a18066 0x1e9617b86268f47 0x128a3d3c3c90841 0x115613584fd08aa)) (q (w 0x1caa27ec2210aad 0x1ea61b5872b8702 0xb8a3d5c7a50c39 0x1c7410047ad8536) (w 0x404100471d84ce 0x1ebe076836c8203 0x1ec60d181a7037d 0x13a23d9c177037d)))) (q (q (q (w 0x46c08744e98f2e 0x1b7636e82668f2f 0xdc23dac2f70ce5 0x13123dbc27704f2) (w 0x103c20f44c58a2e 0x11402485728f73 0x1eee16383708ae7 0x9323dec3c70841)) (q (w 0x1c9c27c47898f12 0x1f0611285f88f7f 0x17da3e1c29b0689 0xc0c1b847c585e2) (w 0x139e28784e68f8f 0x1f260b581790421 0x1f2e0128029068d 0xb923e6c3250521))) (q (q (w 0xa41a247cf8092 0x1f4e15983428fa3 0x15f43eac2a7068d 0x1f6609d82308faf) (w 0x10723edc351083d 0x64c0e147dd881e 0x1f8624181b08fbf 0x5aa3f1c04905d1)) (q (w 0x1f2410b47e582f2 0x14a428f80168fcf 0x4d609a80168a3f 0x190a294c38f080d) (w 0x75410b47e985e2 0x1fb60ea82528fd7 0xe522c6c58d0265 0x1cc41c643958746))))) (q (q (q (q (w 0x1fbe18183428e63 0x1fc61c182c306dd 0x1012288c6bb0a21 0xc041b687f38656) (w 0x1fde16382e28feb 0x4ca3e9c7d3068d 0x1c8c19a444b8896 0x1afc1c647f9820a)) (q (w 0xb641b647fb820a 0x1e408247fd86e2 0x20060ea840c8fff 0xdb41b5803905a1) (w 0x80439481089007 0x7c42008418900b 0x1c6e38d82668833 0x94a403c0eb0499))) (q (q (w 0x13e41f8480987ba 0xbf416744f98a36 0xd1a28dc2770522 0x108c204480b854a) (w 0x1ece3d981c2901b 0xf7a377c0390ddd 0x2046160880f87d6 0x802409c1d5080d)) (q (w 0x1c8c08447298e52 0x1c940824815866a 0x1fb240bc0850e4b 0x12d413e4819832a) (w 0x56c1178214896b 0xebc36684209037 0x1b1c24646cd8792 0x1b1e01f8114891b)))) (q (q (q (w 0x1c12267c4dd099d 0x13e4272481d832a 0x1252272c3c9075e 0x9c1a144958952) (w 0x8c17144f98682 0x1b74286481f85ca 0xabc1a0450d8842 0x940b546dd89f2)) (q (w 0x168a410c20f0422 0x4122d3c5a705ee 0x13542824823810a 0x209613e84130966) (w 0xcd2413c3c9075d 0xefa414c4d90996 0x12bc13e482b82ba 0xefc01482ac895f))) (q (q (w 0xaa41e2482d877a 0xef437283c4905f 0x7ee0fd824c8dcb 0xd041a3809906b5) (w 0x12ce259827c9063 0xdc2419c2c306d5 0x214100483581de 0xf7c01d82ce906f)) (q (w 0x114173483987c2 0x20f615283409077 0x7ba1cbc27b072d 0x4ac1ca41ef80ba) (w 0x77e09481de872b 0x5ba0b4c12502d1 0x9e4185416f824a 0xe6609583988617)))))))) (q (q (q (q (q (q (q (w 0x772156c2750559 0x9e418741dd8252 0x65e0938196861f 0xb3a0ccc1270331) (w 0x9e418642cf84ee 0xc4613c8310861b 0xaba0b6c12502d9 0x4a40ed42af84ea)) (q (w 0xb4e13b82d283b7 0xb421f7c3a707dd 0xe941e742d184ee 0x15ce01f8572879f) (w 0xf2a20cc3a90831 0xe8420943cb873e 0x9be13782bc8827 0xf320c2c11f0309))) (q (q (w 0x4840e442bd873e 0x72613882fa8243 0xa620a9c11d02a5 0x9b414b427184da) (w 0x48e091839084db 0x206a14bc03d0fbd 0x11340014299812a 0xe46227800285f7)) (q (w 0x4ca001c4490005 0x12b413e413388de 0x9f6258827c879b 0x1182224c50f08bd) (w 0x12a4231444d89ba 0x117e28b84b6889f 0x11ea230c51708ed 0x146400144638a2e)))) (q (q (q (w 0xf3628c83cc8007 0x9f2237c509095d 0x135425d427d89ee 0xbee26a82fa88ef) (w 0x122a23dc4d50965 0x12741c8448b893a 0x49609280168723 0x5a09cc139002d)) (q (w 0x49c00b412b8256 0x4a60948016824f 0x5a09bc137002d 0x164400b449d8aa2) (w 0x12b62cc80168953 0x5a257c597002d 0x164c00b44b18b3a 0x260048146802f))) (q (q (w 0x51a007c00f028d 0x15fc0a340138026 0xe741398122828f 0x9ce13d83948247) (w 0x10621ccc3a30731 0x9ec095439d8646 0x51e30481468257 0x12a220cc55b0939)) (q (w 0x1854256449d8c16 0x12b630984ae8953 0x5a257c6170961 0xd2c23d40178c1e) (w 0x12ce25382688963 0x4a225bc75d07e1 0x66225dc00f0012 0x18c3f344d5806e))))) (q (q (q (q (w 0x68c0cc44dd800e 0x19c27bc253049a 0xb141b74509801a 0x145e03c81088a1f) (w 0x103228cc3210fe5 0x2012191c4070646 0x1d2c0834551810a 0xd4169457f85c2)) (q (w 0x9322c8c2e705c6 0x1fc1c8459381aa 0x4aa2cbc1090106 0x6622ccc0a10136) (w 0x1a1c083459d8066 0x1a94210460b893e 0x71c29446a584d6 0x1f7e03c87f88a53))) (q (q (w 0x1fce05182ab068d 0x99a40dc4a704cd 0x132413546898d12 0x20fe1f383de8993) (w 0x2052420c0210249 0x12c4270484380f2 0xbe415d836a8963 0x137603484dc908b)) (q (w 0xd1a423c293068d 0x5241df48498046 0x21360ba83ca9097 0x213e1c383890521) (w 0x104a428c39307bd 0x10120f3c42103ce 0x106a429c41505fe 0x2641a241e783ce)))) (q (q (q (w 0x215e20b840690ab 0xccc19b80590391 0x216616d82d080b3 0x213620d884d083d) (w 0xdfe23784d306fd 0x11be1558097068d 0xe32228c45109e5 0x13ce13384d38e22)) (q (w 0x216e07782cd06dd 0x21761e282b5077d 0xe323dec7bd0785 0x21408446c18d82) (w 0x20a6414838c90bf 0x932430c2570e61 0xb6441c486381c2 0xd1241cc39310a2))) (q (q (w 0x7b40ee48658556 0x93a433c253049e 0x21ae0ca886981ba 0xcca436c3e707e1) (w 0x1a4284486f85f2 0x21c60ea862e8a13 0x2192439c1d5041d 0xa40b448758146)) (q (w 0xb8243bc3bf077a 0x29c4324879852a 0x21f606d836c90f7 0x772407c2c3101d) (w 0x21fe125824f00ca 0x1032440c1d3042d 0x1ab426f48838612 0x221e03b8104910b)))))) (q (q (q (q (q (w 0x2082444c1d50499 0xc7c35b482183aa 0x223616082909117 0xd12447c1a5032d) (w 0x165a448c2a70d5e 0x9c22cbc107018a 0x7619a8333003a 0xb2c449c69307c9)) (q (w 0x222e192888a912b 0x1b8244bc29d05c5 0xe742214899858e 0x1a5e34b838c9137) (w 0x41244ec2870715 0x1f321b1c33506c6 0x3bc40c489f85b2 0x228e16582e49143))) (q (q (w 0x2296183809f0685 0x229e18480ed06e1 0xd62454c3070685 0x94a1acc2850516) (w 0x11ec28248ab83b2 0x21f6184887c915b 0x20f2187c31f061d 0x22be152834500c6)) (q (w 0x22c6033805f1015 0x22ce1de82b70dc9 0xd0214fc29f05cd 0x43a45ac29b060e) (w 0xa6c33b48b78136 0x13ac26082e09173 0x22ee04881128983 0x492372c3930dc9)))) (q (q (q (w 0xe5245ec02500c6 0xe560c881c102ca 0x16ca45fc0a30229 0x230e2dc88c185de) (w 0x23162e182f70b71 0x231e2d5842f0b6d 0x93a464c2f70b85 0xbb42d948cb831e)) (q (w 0x233e17785b8919b 0x171a468c2ed0b85 0x64412948d38456 0x235e1c983e491ab) (w 0x94a46cc7a70b7d 0x10ac2db48db832a 0x8ac27948dd8b82 0x1b9c0d844f386a6))) (q (q (w 0x32c067839091bf 0x33e12a82688197 0x93c470c1ed04a5 0x4c007857691c7) (w 0x38412748e58b7a 0x239600488e491cf 0xc7e193831f0809 0xf92474c191049d)) (q (w 0xe4c18f48eb872e 0x23b608c80b8863f 0x23be3d9816d0385 0xdaa478c0290385) (w 0x1d32479c36f00ce 0x5641df48f580f2 0x23e602482e691ef 0x23ee1f082db059d))))) (q (q (q (q (w 0x1a0c1d848fd87ca 0x79e45681e68d07 0x932456c5bd11c9 0xf2435248e583b2) (w 0x15dc382888291ff 0x5640de49018b62 0x93c032824a9207 0x17c3778576920b)) (q (w 0x24260648106920f 0x242e2f2829d0521 0x78c486c5050825 0x15b417b8562921f) (w 0x244e395836c9223 0x24561a088bd0689 0xf141e381490f09 0x7c0944917877a))) (q (q (w 0x13a41da491980c2 0x246e22c81b489d3 0x9aa48ec21f0f0d 0x184094471f8e3e) (w 0x10140f881da923f 0x87c38f4921881a 0xabe15982ae8e3f 0x1072491c3470686)) (q (w 0xbc430e49258d36 0x1032494c651124f 0x7c4206492b8606 0x1de20f8c303080a) (w 0x76c206492d8336 0x219a0f8c30303e2 0x58c10a492f831e 0x49c09281c29263)))) (q (q (q (w 0x9d413b87e29267 0xf140bd81688fc7 0x1143af4935877a 0x206e40d84ec926f) (w 0x223e1f2888f07bd 0x80249cc09d021d 0x27428f46cb8d96 0xa941e2493b8a5a)) (q (w 0x24fe1508290927b 0xf924a0c2a51269 0x251600b8943858e 0x52e0a8814b0ef1) (w 0x6ba3bcc4630265 0xa941e146e78dce 0x127c38c81fe928f 0x252e1b483469293))) (q (q (w 0xd1c1a18023055d 0x8401183c4855f 0x253e1508344929b 0x35e06b838506dd) (w 0xdba4a8c0270789 0x254e41a830d0642 0x2556002800d0159 0x85410780a1123d)) (q (w 0xc36190830c92af 0x10224acc14f0c99 0x237c135495b80c6 0xa44180891292bb) (w 0x22404784fe92bf 0x258e15982b092c3 0x25960e18249042d 0x259e1f082db07c9))))))) (q (q (q (q (q (q (w 0x17b44b4c2ed0bcd 0x189c177865092d7 0x25be17685f692db 0x1c324acc9590b71) (w 0x21419a4971810a 0x25d6176862092e7 0x25de31a82ed0c59 0x15124bcc2ed0cd1)) (q (w 0x15162e7855d018e 0x15744bdc2ed0ac5 0x17da4bfc56d12fb 0xbdc2f6498192d6) (w 0x15b4176855c9307 0x3c00484a8930b 0x242bc44a98cc2 0x94a4c3c5d9001e))) (q (q (w 0xc4420498981d6 0x173a420c1bf037a 0x4c4c3498b85de 0x263617685ce930f) (w 0x2400780130af9 0x25410b45f18be2 0x10c09c498f82c2 0xbbc2f34991807a)) (q (w 0x265605b81129327 0x15f234bc697083d 0xab24cbc0e301ce 0xe4c1e2499990ba) (w 0x26761c983be9337 0x10224cfc1f30495 0x5e40de49a180ce 0xa4c1e249a382fa)))) (q (q (q (w 0x269e34d87b8934b 0xc2a4d4c25f10fd 0x262c2ea49ab8642 0x26be1788674935b) (w 0x6244d8c3ed07c1 0x26ce17785d48313 0x93a4dac0430229 0x267a4dbc1870f62)) (q (w 0x5e40dd499f83d6 0xbbc3d249b982fa 0x39c07185889377 0xbc425649bd8baa) (w 0x844ca8914937f 0x92409382170052 0x24439f803701c6 0x186c17686429383))) (q (q (w 0x271618389229387 0xb4249cc0e31271 0x26d2168c3710ffa 0x2942cf49c78146) (w 0x272e0b082169393 0x1e7e3d589bb0f3d 0x19d24e6c0eb049d 0xcc12749cf85ee)) (q (w 0x9324e8c0e70222 0x16ca48cc1111232 0x274448c49d3852a 0x2fc3bd80b89233) (w 0x97412540b9811e 0x23f60c888fc8ef7 0x70a4e8c19107c9 0x268447249d58086))))) (q (q (q (q (w 0x275e1b289aa9343 0x7024ecc94904c9 0xf7a4edc01f004a 0xfc24eec3e10076) (w 0x98447349df8792 0x278601c80f091cf 0xf3a4f1c0e106d9 0x1aca4f2c181056e)) (q (w 0x215a4f3c2b70566 0xa141e749e9839a 0x246e48d851493d7 0x149225bc4b70921) (w 0x148a4f6c5e106a2 0x14c24f7c5c706a2 0x19524f8c34d06a2 0x27ce4f8853b069e))) (q (q (w 0x27d631683530a59 0x27de07280e90249 0x27e64f989f50c6d 0x1b722fec59f0bf9) (w 0x6f24fdc341056a 0x7024fec1c10066 0xb920bdc17f02f6 0x160a4ffc28505a6)) (q (w 0x247a500c1250fc6 0x280e126824f031e 0x22f21ccc27b0731 0x27c44fa48bd84f2) (w 0x227e13b889e93e3 0x243a25dc0130975 0x29c4e5490f87f2 0x144600585109397)))) (q (q (q (w 0x242a401c7171005 0x4f405c490b84ea 0x52e08e814a8173 0x13e027800500a1) (w 0xf7c1f0803b059d 0x12ee0a384ba80a3 0x24ba4d0c1d91341 0x1c05c492f801a)) (q (w 0xe5600583948173 0x261a4fac1a507dd 0x7c42449878bb2 0x1400380f09093) (w 0x281616382e481e3 0x842503c3a700a1 0x75c10b4a0983da 0x27fc1584a0b8136))) (q (q (w 0xefc42e83ce8563 0x2836031840c93ff 0x444af872b0a1d 0x283e20183968a1f) (w 0xaf2508c091021d 0x58409242bd88a2 0x284499445192ae 0x10420c4a138136)) (q (w 0xf243384a15808e 0x4c4994a178cce 0x3c00984ae9433 0xf1250dc6650012) (w 0xb1c40f49999332 0x287e02f80f2943b 0x842510c05f0499 0x103c4924a238132)))))) (q (q (q (q (q (w 0x3c009812a924b 0x12ea512c3a30012 0x4c0924a278396 0x28ae0a3800f1453) (w 0x1dd24f7c9ef0b69 0xc0c2024a2d808e 0x28c618184f8945f 0x30e06280c30721)) (q (w 0x20d2519c0e106dd 0x46405f4a35859a 0x28e60ea824a946f 0x84251dc0270429) (w 0x28f60ea8873004a 0x940ad8a270421 0x1cfc15987cc947f 0xf0a3e6c343068e))) (q (q (w 0x290e1398a418556 0x2916010801f0429 0x92c12980310f61 0x292602f8252948f) (w 0x8423d0c7a108e1 0x58c1074a4b813e 0x8540ae8a26949b 0x29c10a4a4f8422)) (q (w 0x294e076884094a3 0x1e1252ac2950ab9 0x1e16112835100f6 0x295e4cf89a31449) (w 0x204a52cc25d0499 0xec3e341fb83f6 0x28c49d4a5b806e 0x1c4c132493b865e)))) (q (q (q (w 0x3c00480168e27 0x241252ec65b0026 0x240934a5f830e 0x242c14a618026) (w 0x298e3108013001e 0x2996311814f0b65 0x14b2347c68f0761 0x1622296c08500ee)) (q (w 0x299e00780130012 0x14b429180790b69 0x53c03b85348a5b 0x299e3258a668b6b) (w 0x3c00980090939 0x4c25446578cae 0x115e22b89088953 0x24262e3814f0cd5))) (q (q (w 0xc0c3fe87cd06d9 0xad415b867694d3 0x4a416489fa856b 0x19dc20483b700c2) (w 0x227c19585191462 0x29a43e382b50522 0xc0c1b687fd0f6e 0xede0428202856b)) (q (w 0x12c617584b10245 0x194c21684231251 0x17c2c445198852 0x1b324fdc4f90686) (w 0x76c11580a7108e 0x110c35d81ed0a62 0x192c1b383d70586 0xe3c32885ed0c0a))))) (q (q (q (q (w 0x28c07841db80ca 0xdac1c183850f9a 0x27ec032858903b6 0x1b2c21041db8c96) (w 0x247c05385b90d3a 0x192c0ed8a6900ea 0x193c32a82330c0a 0xeac3288699085a)) (q (w 0xc0c20481c7145e 0x10a4329842f0c72 0x10dc1b541db8a32 0xc0c52d82cd07c6) (w 0x13e448f83428d97 0x102436581db0692 0x10a432986050606 0x10b4327842f0c72))) (q (q (w 0x206c41341db8a32 0x18742a4829504ae 0xdb434e82c7070a 0x195403281d706e2) (w 0x10b4327842f0c72 0x76c31686510bda 0x194c2048405071e 0x209a366c5190852)) (q (w 0x187414a84c18982 0x10bc31c82bb058e 0xe3c328842d0c9e 0x14642148653080a) (w 0x206e32a81db0c5a 0x2f41208219092d 0x7bc0c18257011e 0x3041f1854901e2)))) (q (q (q (w 0xdc421b8381070a 0x18e4119881b06d6 0x17b4216864f085e 0x10a43298409038e) (w 0x19544f883490a32 0xdc1f141ef83b6 0xb341b58371086e 0x8644ab869c892f)) (q (w 0x1a6c1d884210292 0x90424d84990dbe 0x1524078818304ae 0x10dc1c280c107c6) (w 0x8cc302836b06e2 0x194434c85ed0caa 0x10240e38405071e 0x7bc28c84290ca6))) (q (q (w 0x10b432784970b12 0x1b341d5842f0c72 0xccc18a81e681e3 0x1a0417584cf0a16) (w 0xa5441386cf09d6 0x7bc07882c70c3a 0xe3c36684970b12 0x19543248603080a)) (q (w 0x10bc31c84290ca6 0x194434c842d0c9e 0x76c31685190756 0x85404a853081e3) (w 0x52410c869d0456 0x1b7c28583b30842 0x195419984cd0e4e 0xeac32886990bda))))))))) (q (q (q (q (q (q (q (q (w 0x3c417c81db0c5a 0x192430184b083df 0xa540f784c10ca2 0x195415d82c70c3a) (w 0x18b4328842d0c9e 0x10bc31c842903b6 0x7bc40f892883df 0x194c07883090b12)) (q (w 0x3c621786390852 0x7be1f1843706dd 0x90616680330062 0x95c1d784b309d9) (w 0xf7c18ac549071e 0x1a642f68437070a 0x187414a82cd0ca2 0x10bc31c82411146))) (q (q (w 0x3c41d5842d0c9e 0xf921d7c1db0c5a 0xdbc01b80df062a 0x228c30e8295075e) (w 0x18b407882cd0482 0x17b4328869903b6 0x10bc21686390c9e 0x283c12940f18756)) (q (w 0x20d4077819507ca 0x1cd40a7877683b7 0x16e434e81c70306 0x10ec4098407049e) (w 0x9cc21286530866 0x3bc1b781db0c9e 0x1407885d50756 0x11544ef41db801a)))) (q (q (q (w 0x10e451c869d0483 0x17b432883e307ce 0x19543278653032a 0x76c31c842b084e) (w 0x299a0edc0f10baa 0x6fc0e189b702ee 0xc56129824f03da 0x16e434e814f13b1)) (q (w 0x277432743af8bda 0xece3298397084a 0x10e41d981d5075d 0x9540e383150b46) (w 0xd401d824f04a6 0x17541d581db0072 0x11c49341db81e2 0xebc2d183150767))) (q (q (w 0x71c12282430e0a 0x95432881db0c0a 0x3ca121c0f10baa 0xda42c4817713aa) (w 0x23543a080671082 0x99218ac6050322 0xc542d1814f0d06 0x101c204838f04e6)) (q (w 0x17b40ed83ab0486 0x16e432a86510792 0x98421a82550d3a 0x97412f8a670872) (w 0x992121c0f10baa 0x6442d1814f0dce 0x109432783e10306 0x10e41218653072e))))) (q (q (q (q (w 0x3c42ea83ab04aa 0x90e34e85b90bda 0x139c20e83f50761 0x1e6c1f843158d36) (w 0xc5424084fb035e 0x194c1cb84250c9e 0x194432a83c90756 0xe3c1f0864e875f)) (q (w 0xfc41d883e707aa 0x7fc248875d0dbe 0x17540c1824b038e 0x1a7432a83c901e2) (w 0x16e40a786510486 0x1156207852887eb 0x139c20e87090762 0x120424cc69b08a6))) (q (q (w 0x53c1d783f5035e 0x195432883c90bda 0x194a1fac69d0b72 0x107438483b108aa) (w 0x1a6c22984e7062a 0x195432883c90bda 0x18b218ac69d0b72 0x3ac49585631046)) (q (w 0x10ac21286390ca6 0x92c06081910c9e 0xf4c1f84455849a 0x126e32a86510792) (w 0x12c60c8886d07c1 0x1b7c327849b0761 0x71c0ff84910962 0xf2407885d508aa)))) (q (q (q (w 0x1a742dc86550ca2 0x119c1fa85a30486 0x1c2218ac31509f6 0x13b41258495038e) (w 0xe3c13983b10322 0x3c42ea83ab062a 0x195432883c90bda 0xfd42d182430b72)) (q (w 0x24141d98588862b 0x18b2248c19108e2 0x80451888270662 0xfc40e3834907a6) (w 0x1a6c3ae84550842 0x128c34387190d02 0x9cc2dc849f0942 0x194c21586390756))) (q (q (w 0x90c248864f084a 0x17540ed86550792 0x168c328869d01e2 0xcc618a814907ea) (w 0x9aa1e9c1d110ad 0xcc634e85ed0662 0xcc42c480ed11c9 0x10ac21286390ca6)) (q (w 0xc540a484910c9e 0x175412183f50b46 0x90e32881db01e2 0x18e432983091001) (w 0xf44215842504e6 0x8440bc8a66862b 0x17c12e825f042e 0x193c0c888d5120a)))))) (q (q (q (q (q (w 0x299a18ac1d3062a 0x97412f8a451346 0x19440c8849108e2 0x5f4533433182c2) (w 0x7041e98a3d030e 0x10941d986530386 0x1944198864f04e6 0xc5618a858902c2)) (q (w 0x27e4198c22b11fd 0x29c04a83b38a62 0x194412185ed042a 0x27e447f43f58caa) (w 0x1246053809508ab 0xd1416382a30a35 0xd244f883df09f2 0x192c12088ff07ce))) (q (q (w 0xe5c2138639101e 0x1fac32984250c9e 0x76c1fa82190922 0x19542f686510756) (w 0x126e07885d50486 0x299c251c18d1361 0x1094327849b0532 0x1fac0e58653072e)) (q (w 0xfd410c8491042e 0x195432882430bda 0xfd61d580f10baa 0x9cc24089251025) (w 0x28e40c1818d035e 0xe3c347449184be 0x267c42b81830937 0x754410849114ce)))) (q (q (q (w 0xf2418a85a3075e 0x3c42ea81db0caa 0x56c0a486510756 0x193a1d7c24307ea) (w 0x194c1cb84250946 0xebc10c8a3d147e 0x17541d5864b07ea 0x14c21d7c24301e2)) (q (w 0xfd610c822b0eb6 0x19443ad8a4b08a9 0xebc2c483f503a6 0x19542f6824303b6) (w 0x1152248c0f10baa 0x1f94440808b013e 0xebc2c483f50922 0x17b43288243062a))) (q (q (w 0x3c42ea83ab0caa 0xf7440040f183b6 0x3b4453830904a6 0x90e0c68a3883b7) (w 0x99a18ac183035d 0x28fc10a43af843e 0x75c4ad821087eb 0x124648f895a88ab)) (q (w 0x12c60468097024d 0x141a259c7e108d1 0x754204448b8916 0x13ee0a087d88983) (w 0x18b20b8c1710b19 0x2464087450785ee 0x146e0ec88828a33 0x14a60b380950429))))) (q (q (q (q (w 0x27fa2c6c165105d 0x291a2d1c3bf02f6 0x8c48f4605831e 0x5ec4fe8931041e) (w 0xf144ff817f0302 0xa420bdc70b02c6 0x654244468390ba 0x1a3e0c1877e8913)) (q (w 0x6fa366c3090f5d 0x1040df46cf8326 0x1c2e16388f28dbf 0x18d239ac1b905cd) (w 0xb041f145078a0e 0x1dde16183e28eb7 0x1e6e20683230615 0x18ca131c68b04c5))) (q (q (w 0x224c44747d9885a 0x123c38447e1858e 0x140e2818412891f 0x1a0e1c984150d05) (w 0xf8a3f2c52d0abd 0x247a0d0c1a10352 0x24c410789fd13b6 0x604415481b82c6)) (q (w 0x20ae1c989e89043 0x220a341c3eb0d05 0x88429f482f83ae 0x21b6236885e908f) (w 0x6d2434c18f10d1 0x220e08486ff8dfe 0x224e06086ab1045 0x1ca604287291045)))) (q (q (q (w 0x1c321afc35f0ff1 0x1043d9491984aa 0x1e5614a8794924b 0x137a494c0470385) (w 0x3243fd493190da 0xbdc1a686748ff7 0xbb43364957871a 0x1e3c469852292b7)) (q (w 0x1e3c3e0852691a7 0x14b403d851c8f83 0x3c53049b1865e 0xfac3ad49d5828e) (w 0x4c00780f28eb7 0x109c215866e93b3 0xf7c13b888c8cdf 0x1fee1bc87fa911b))) (q (q (w 0x193a4f8c7370cc1 0x11fc0da49fb8856 0x283e391885e88ff 0x1892254c6610951) (w 0x1a3a330c61b0856 0x934129868f84aa 0xec1ed8858947f 0x2166212867287b7)) (q (w 0x190a522c125041d 0x12d2064c54d0192 0x106a523c37d06f6 0x8521d0c3a1073e) (w 0x9ac0a48a618432 0x95c34f4a6b8366 0x18ac04285b694db 0x9ec13a83bc94df))))))) (q (q (q (q (q (q (w 0xd7e1b0835e94e3 0xd8a539c25b0265 0x137c26b846d0e4e 0xd8c1af838c86c7) (w 0x1904212864486bf 0x289c52c43638cde 0x34c2d54641801e 0x29160948a448c8b)) (q (w 0x90a53aca6d020d 0x11740434a7784be 0x8b40e68a22810f 0x29e6259810688bb) (w 0x29ee13981670255 0x29f6110834d0841 0x29fe336842b0c85 0x18a2423c8470a9d))) (q (q (w 0x286a540c5b30442 0x1532456c8ad0442 0x4c2564a8385da 0x2232542c00f0012) (w 0x2972446c29107d6 0x1892543c987085a 0x19c2312c5cf085a 0x1552544c5e1085a)) (q (w 0x191a545c56b085a 0x18fa546c6710856 0x2a463338a8f8856 0x1702549c4bb0f35) (w 0x15ba54ac5ab085a 0xb3409a456f8852 0xd7c3214a9784ee 0xd3c1af4a998c6a)))) (q (q (q (w 0x2894549435f80f2 0x2427f4a938026 0x2a1254dc013001e 0xa543344a858cbe) (w 0x14ac1a98628953b 0x2a6e31e8a9a953f 0x2a8629283530bc1 0x177a360c3730d81)) (q (w 0x23d2551c66d085a 0x7c3f548f5852a 0x2a9e0b3875f154b 0xd6a554c3bb068d) (w 0xe941de4aab8516 0x2ab61528344877b 0x1742557c19507c9 0x2451447d98fb2))) (q (q (w 0xd6a514c00f028e 0x2ac61a183470566 0x5aa559c1490eb1 0x109c3214ab58052) (w 0xefa55cc673156f 0xf9255dc15d02fe 0xb245224abd824e 0xd3c31a4abf84ee)) (q (w 0xfc4514ac18a72 0x3a439b8a689587 0xc0c42447378606 0x28560248a149093) (w 0xad249dc0931275 0x7f44d842b5874a 0x28860308a209363 0x76a0fdc1cb03f5))))) (q (q (q (q (w 0x1c24841db83b2 0x28260f98a088923 0x1a0a15ec39f0579 0xe840f3439f8752) (w 0xe861c9840483cf 0x49a248c0150921 0x2752341c0a10136 0xbbc31341a5834a)) (q (w 0x2b1e078864c958b 0x84410780751565 0x295652a8568841f 0x1492559c2930f39) (w 0x1012564c537085a 0x27b42e84acb84f2 0xbd617a847a93db 0x2b3631983510a6d))) (q (q (w 0x1cea3dac7b50ca5 0x74c094473b82aa 0x2b460b189fe959f 0x17462e8834d0ba9) (w 0x206e0b187531035 0x20c613a82831061 0x160a569c30306d5 0x10bc31f4ad585da)) (q (w 0xd345334ad78bb6 0x1552533c46b1436 0x10a425445558ade 0x10a432944a9930e) (w 0x10a42ef456f8baa 0x18d41a686508ca7 0x17442f049878cea 0x2a242168acc8ba3)))) (q (q (q (w 0x10b432749ed93da 0x292a56dc5d515b3 0xa4c4134a4b83a6 0x5402f8a0295bb) (w 0x61c4ea4adf8156 0x9fc13c883095c3 0x10241938ab09063 0xc1c45281d7013e)) (q (w 0x12b4198851e95c7 0x1faa572c49d0afa 0x1f9a573c1d50f92 0x17f2574c1d3013e) (w 0x1f2444045fd8132 0x1e6c21f836e8f93 0x9cc01d881315d7 0x2bb640c824d04a6))) (q (q (w 0x2bbe127825f0c81 0x21ca578c7e31265 0xc44ec81551372 0x94c12e825f01de) (w 0x27660ea818f1472 0x2bce56f84350921 0x17aa576c1d515d9 0x62c3204af58856)) (q (w 0x34576418b95de 0x2bb606a85188c83 0x93c12681d3024d 0x2bde212866c95df) (w 0x190c57cc953059a 0x343208673084e 0x2943ab856c95f7 0x2bee115807515f6)))))) (q (q (q (q (q (w 0x19b257ec19515ed 0x13cc212837310b6 0x2adc57e824f04aa 0x14e457d8ae70ce6) (w 0x2a6255bc2f70bee 0x19042b6867315f2 0x1d404c8091130e 0x9543a34641801a)) (q (w 0x5243398afd049e 0x8bc2d38ae7042a 0x2adc320865f0316 0xdb2320c2f70bee) (w 0x13cc1b986ed09ba 0x1b9e373826889e7 0x8bc045820d0292 0x60c4ea84f30a72))) (q (q (w 0x296412a826104be 0x540e98aef04a6 0x17dc2d38641095a 0x261a045c2f70cbe) (w 0x1d43fd86a10132 0x15343218ab915ce 0x39c06e80ef0ada 0x3b45738ab889e7)) (q (w 0x22c27984ad00be 0xdcc414408b85ee 0x13ce1b8836f05f2 0x13fe2bc842f09fd) (w 0xd241a683430a0d 0xe14430854c8c83 0x1f1c1b7898706e6 0x190c3368673059a)))) (q (q (q (w 0x17dc217842d0852 0x1fee17b808b0bbe 0x19b42178a050c85 0x1532414c5df085a) (w 0x3a406f856d14ea 0x1fec060842f0c86 0x22c17b85df0bee 0x2186219836c8ff7)) (q (w 0x19cc0eb83090812 0x177c21784290c86 0x1c6a54cc4ad14b3 0x153420782570d52) (w 0x190c33980db0812 0x19c320842f0852 0x12b454c806500be 0x22c2ef85f70ff6))) (q (q (w 0xe9c0c5408b85ee 0x63c3d083e102aa 0x1aa617f84088c83 0x3bc4ec88eb06c5) (w 0xdc01c80e701ba 0xf94409866e8f43 0x1e841d183a90c7a 0x19be01b803901de)) (q (w 0x147a3d0c2ed0c49 0x74c129451f8bfa 0x8c23fdc1910bfb 0x291409a81390162) (w 0x147e19788310a3e 0xea4440815513a9 0x20c6400881300c6 0x23ae2e4842f0bd5))))) (q (q (q (q (w 0x4c0aa89a30419 0xf8412e825f074e 0xe5c1b18191120a 0x64421a8904841b) (w 0x83440084c104e6 0x19c02f806501da 0xd8e1c2836c841b 0xe5c339864115ed)) (q (w 0x19060c7825303aa 0x19b40c982cd03dd 0x177c217842d0c86 0x20c442c41ef8c82) (w 0x97c12982730cda 0x2bbc0e987fb04ba 0x12b452c84ad002a 0x7be17b808b03de))) (q (q (w 0x19061a48343130d 0x836337820d0959 0x95c13482950d09 0x18d43138149071e) (w 0x20a40e183e50a9a 0xc401b80df0d96 0x10bc32186690072 0x10b433684290ce6)) (q (w 0x95c38d40378bbe 0x19042a6840f0432 0x19c06d84090422 0xdc256806500be) (w 0x10bc21486430ce6 0x22c0f7820d0bbe 0xde4e782f70bee 0x12ba045c03d0e0d)))) (q (q (q (w 0x284206fc0e301ce 0xec34941ef822e 0x19060e987c8841b 0x842337c22904d5) (w 0x232c5774685845a 0x1b2e09484f68d27 0x2af205ec2b30179 0x19c20647c98e2e)) (q (w 0x10b42bc482980ca 0x5f45704831802e 0x77a465c1c10386 0x4f409d8213149e) (w 0x77e1d283cf13ca 0x94a109c04915e1 0x105435443cf831e 0x3407789528d53))) (q (q (w 0x273e162836a92a7 0x279613c82750681 0x291410b80910461 0x4e409a81250252) (w 0xb14077836e9423 0xef61de88b2949f 0x22bc48a812b1279 0xc143d748af854a)) (q (w 0x273e4e788029167 0x1f924a9c2c912a5 0x53c38447e59362 0x22a24d8c5c30cd2) (w 0x255408a4a59813a 0x49409a89fe92ab 0x24dc09589371533 0x19dc4f2893e956f)))))))) (q (q (q (q (q (q (q (w 0x38c07384ac927f 0x2af60c788ee9573 0x2b8632f86130521 0x9ec13c80151241) (w 0x223e3f1888e95e3 0x2be61d183a707bd 0x2ec05f81f500e1 0x2fe3e085ac8177)) (q (w 0x7d6011801f0689 0x245a3e0c0a3123d 0x1dc3454afb844a 0xe8c503468b875e) (w 0x256e4ad864e940f 0x144257ec2ed0ca9 0x234c13542a38546 0x4fc1d2887695ff))) (q (q (w 0x214c1c54b018746 0x2c0e41c839305ba 0x186e21787e90c35 0x196a44ec2851139) (w 0x1b0c2fb4b058856 0x9e421984048d87 0x1f445734b0784f6 0x60c53c47d18fd6)) (q (w 0x7440c384ba9613 0x219604b88649617 0x2c2e1278b0b0499 0x1faa586c70509ed) (w 0xf12587c167014e 0x22fa588c2ab02ca 0x63c0934b1381aa 0xc8419286dc962b)))) (q (q (q (w 0xb7416c8740864b 0x1266110849885bb 0xcac26046dd8dae 0x3f45104b178642) (w 0x2c4c0888115024e 0x53c2e140fd81aa 0x1dc38f4b138cd2 0x186e30d89ac9633)) (q (w 0x422582cb050c79 0x112425047218e42 0x2c7603b87569637 0x1eac3f4842b12b5) (w 0x8840a787608f57 0x16cc53286dc8fd3 0x2a0431386230792 0x1fa433446dd8c52))) (q (q (w 0x53c24c47e98cea 0x9ac32686990942 0x2bf44adc22105da 0x1b7446786dd0fd2) (w 0xc941c582dd0b4e 0x186c3d58b03113a 0x27ec31c43259302 0x27ee25387a28fd3)) (q (w 0x71c09184e91361 0x37417d825109c2 0x12b4149802d032a 0xc1c1ab82a3068a) (w 0x20403e87cd0a72 0x53c390807500ee 0x165430886690ada 0xf441f9822112b6))))) (q (q (q (q (w 0x1eaa270c9af119e 0xaba274c4371072 0x3f4126810d0806 0x1b7427080d515da) (w 0x213c1f187410b4e 0x21ac5038051059e 0x9841c484e90f56 0x14621b83250c36)) (q (w 0x21a421b82cf0e81 0x260207ec2610712 0x10ac297405180a2 0x1d5c2ae410d8a6e) (w 0x26541ad43258bce 0x2b9c3e882110042 0xe260ea80a50fd6 0x17b42b1891910e1))) (q (q (w 0x1d405380370a3e 0xe24571835b0fa2 0x8bc0048ae68713 0xe2404c845d1446) (w 0x2c0c1c5828d05ba 0x29dc58b81d5113a 0x266028861b0f56 0x60c2d38a791221)) (q (w 0x222451c80c101aa 0x186c04c826101fa 0x14658380510f56 0x85c4e5809f024d) (w 0x4a400f81c28133 0x2b2a07ec1d30416 0x1f942a9428d84f6 0xa451d42dd8a5a)))) (q (q (q (w 0xe2e23681088713 0x16fa22ec7230671 0x138631885690aa2 0x5b2274c7150f6d) (w 0x87c58e416d8042 0x14b603a87568a3f 0x422297c4db0719 0x3405544b38966)) (q (w 0x2c6c05940ab800a 0x5cc49646dd84d6 0x6c402a802f0036 0x116408481070366) (w 0xe4238ac1e508da 0x6c402a801b005e 0x1ae408481070366 0x1374491401b8d0e))) (q (q (w 0x5d415e4391800e 0x1c54134417587e2 0x29aa15ec4a704d6 0x29f226ec4a708b2) (w 0x39c46d4715878e 0x1f4604287588e83 0x20923f2c4b1068d 0xe3418d81e905e6)) (q (w 0x129434d84db083e 0x8ac13586dd0942 0x104c245812083d3 0x119c22983b68243) (w 0x122e15987f6876f 0x232a41cc0eb06dd 0xcd2427c4c103ee 0x142c17c88698e4e)))))) (q (q (q (q (q (w 0x236e17c84c090d7 0x24b649480410251 0x23ba4adc1d31491 0x26dc00749958322) (w 0x236a4d8c18f0f66 0x272e19a88db881e 0x15f2503c74305a1 0x41251dc0a3013a)) (q (w 0x283c19c445d88ba 0xb3e16c82ce9493 0x286216cc1b30b4d 0x93a50cc00f0012) (w 0x1ec2d64a6b84be 0x234c05f4acb8a4e 0x234e2d0860e817f 0xb82416ca711059))) (q (q (w 0x179a3a5c1090e96 0x1e419a4a719502 0x1a7c0824ae386a2 0x1c6196807095db) (w 0xcb60cc859d12a9 0x5b60df816d0379 0x7724aac29d0fed 0x5944944b0380d2)) (q (w 0x2c2c4eb8408960f 0x26864d0813d03a2 0x135612684d50495 0xc841b280670615) (w 0x27ee4fd851493af 0x171a585c1090aa5 0x64445548d991b2 0x10ac21385c10b8a)))) (q (q (q (w 0xb9c159889e8b8b 0x27841b64b1785ca 0xdc32849e186d6 0x12b258dc16302c2) (w 0x85258ec0d901ba 0x69c5424b1f9636 0x2c860f981bd1346 0x2c8e58f818f1636)) (q (w 0x184c0e180310d25 0x2c6c0c78b23000a 0x1a1c35a81068d27 0x864590826b093e) (w 0x2c6c46580430ada 0x12b432f8b1f0396 0x72e2fb869303a6 0x19cc0e5819115ed))) (q (q (w 0x2a120e5cb1b0fd6 0x85a339c22d045e 0xf3a0e5cb1b0396 0x26c05084ad1572) (w 0x5f44fe46938396 0x42412a86888d6b 0x268c4ed809915be 0x15b410c80750c26)) (q (w 0x1ad42fb817d0d26 0x2a140e58209040e 0x14b42b646898ce6 0x268e0e289fc8a5b) (w 0x8643098a130a59 0x26c29649db8396 0x268c4ed801f095a 0x4f40e582090432))))) (q (q (q (q (w 0x1f7a296c6890bee 0x2c84125468985f2 0x824103852d030e 0x2bb42fb452d8396) (w 0x94c060856d04aa 0x1a4e0e580750d26 0xf42fb870d0ad9 0x1a4c10581c301fa)) (q (w 0x72c03a861304aa 0x70c01880fc8d27 0x1a4c125824f0416 0x200207ec1cb0c26) (w 0x21cc0b188bd04e6 0x2164105c18f0322 0x64433681cb0a5a 0x29c25640fd81fa))) (q (q (w 0x8842e441cb813e 0x34c2ef452d8bc2 0x116c38440d38c86 0x1a4e4aa872a88b7) (w 0x30417c829308b9 0xdae1b7836b05d2 0x216653c82390efd 0x8fc4d1c60b04d1)) (q (w 0x1a7a4edc859046e 0x8de42c8107046e 0x34076850905a1 0x27f61a883308d3f) (w 0x6440df817708e1 0x8843b28708950b 0x98406a824e8e13 0x2b7e03d891c8ecb)))) (q (q (q (w 0x28fc12580c11611 0x9be175826e95ef 0x2bdc06082551345 0x9842c942eb947e) (w 0x109c37d86388b27 0x110a584c7b515ef 0x292258dc3a9074e 0xd7c29a4a49810a)) (q (w 0x18fc2b486310c9a 0x2b0656086508c63 0xf8258fc11b0221 0x1db42fd4b218322) (w 0x121c3028a1e8bf7 0x5e43b989d48c0b 0x2c8e03d8336943f 0x1fb2592c4350811))) (q (q (w 0x574440420d841a 0x5ac55a86fc9103 0x836377820c82d7 0x124422a8a1f042d) (w 0x22243f681a303aa 0x1faa22ac4c100ce 0x5aa55ac029004e 0x1aba593c15b02c2)) (q (w 0x2c9c10b46af956a 0x1abe55381d50d5e 0x18a2552c0211549 0x298c380862313fa) (w 0x1fb444487730346 0x127c34387ff0182 0x14ac30c855d04d6 0x1fac04a80a70142))))))) (q (q (q (q (q (q (w 0x28f410c8ab503aa 0x204a380c5e70c4e 0x267c0fb81830936 0x126c53b8a628937) (w 0x28f431186290792 0x169c0ad81490c4e 0x1abc380816702c2 0x10740c1891a8937)) (q (w 0x10d43148a390792 0x126c1398407081e 0x5840b385a70c46 0x1abc31387010292) (w 0x126e0ea8a3d0432 0x1abe24d80370c39 0x21c40f9825f1455 0x13041c985090b06))) (q (q (w 0x121c0bc86211026 0x21c2284c20903aa 0x1a7c3304701886a 0x126c2c181d5090e) (w 0x90c0d587448d3f 0x28ac380869f031a 0x5e4357850903ee 0x6ae310849b0412)) (q (w 0x90e4ad81a31441 0x3040738aed0ab9 0x7544ad82530b06 0x169a284c0750bce) (w 0x14240c1820b0dce 0x5242f3849b04aa 0x1a7e0ea81ab0422 0x1abe3178a210b05)))) (q (q (q (w 0x7540d582110d3e 0xd4438d41ab8936 0x27c20786190d3f 0x179c310858308aa) (w 0x18a40ea86af04aa 0x1ffe3bf85a68e03 0x8bc29587010d6a 0x14240c181a314c6)) (q (w 0x864357825503e6 0x179c0d587eb10e6 0x12aa0d5c49b03aa 0x68c50f84ab944a) (w 0x7cc0bc81d50fda 0x1abe21a84068a13 0x121c02546b583aa 0x4ac21a84548e03))) (q (q (w 0x27f61d1820d1237 0x2b9c1dd870105cd 0x28944fe8a5f0b52 0xe8c095845503ee) (w 0x85c1088179041a 0x20a4092470183aa 0x200435a82791112 0x8340ea82170e02)) (q (w 0x4ac13c88008e03 0x28e451089fd824e 0x17e43ed85269457 0x1a1c34d849f04ce) (w 0xe8c48d4a5f88ce 0x8343808a2b0d6a 0x22220d5c49b0356 0x75410882170a12))))) (q (q (q (q (w 0x126e46d8ae2841b 0x9aa284c1411351 0xd341c646b59292 0x236e02281148e03) (w 0xa1e14382fd1225 0x1baa437c29510dd 0x246e3da86eb884a 0x3ac02180a10229)) (q (w 0x1a1c11087629293 0x26a604287568ec7 0x842531c1c70e11 0x1f7c2b54aa78416) (w 0x121c2838acd0142 0x9cc09582f9161e 0x14dc40984c108aa 0x2a9c11681f70ce2))) (q (q (w 0x21c451c84d50182 0x50432d891b1112 0x2b3419a445584ba 0x28fc2fa47df8c66) (w 0x5a571c2470b4e 0x4142b580e70142 0x256c133849f0d0e 0x8640bc87eb00ea)) (q (w 0x2bb648d87ed0182 0x5c07387590ad5 0x8440a4807512b6 0x29745768a3d10e6) (w 0x2b8c3f6825f0bea 0x95422a891b0b4e 0x55412f8a5c95c7 0x2b8c22a891b10e6)))) (q (q (q (w 0x39c06e89d895db 0x181452b40dd9236 0x20a406c80e304e6 0x297206cc91b01da) (w 0x5844dc81bb034e 0x37406c8017154a 0x196c48d824715da 0x1f7a06ccae308aa)) (q (w 0x103c39384c105f2 0x2b34133871b093e 0x8bc04c85f50ce2 0x82c52e8219143e) (w 0x1fb403a8187031e 0x95457180d9041a 0x1154307865b1236 0x2a94344884e81b3))) (q (q (w 0x28ac3198acd0ad6 0x26433885370d06 0x29740aa822f0fd6 0x183c32d8187154e) (w 0x30451c887108aa 0x26648d80d91112 0x21c451580950461 0x1bfc08340dd9236)) (q (w 0x222406081bb8306 0x28e406e87eb0292 0x2642d384d50276 0x82e48d845501b2) (w 0x9cc3cd89c10461 0x3ac07189fd02ce 0x3743f5820b0ad6 0x4ec438888908aa)))))) (q (q (q (q (q (w 0x36451c809909aa 0x28ac10840999236 0x3644388099147a 0x21c451540999236) (w 0x256c121819881b3 0x2004139812b02c6 0x62a06ec91b117a 0x246c06c82470746)) (q (w 0x275209dc15d01ba 0x4ec20381fb0752 0x68c123887302ba 0x246c51e821101b2) (w 0x3643838aea8277 0x220c2b0418b880e 0x101c0c5843f06de 0xec2d3813b04e6))) (q (q (w 0x60c123818f0066 0x1d40a480990856 0x84406e800d01b2 0x4ee48d8a3d10e6) (w 0x3bc2b0870d0bd5 0x37409d87ed0e72 0x84403a80d904aa 0x10ac48d8a3d10e6)) (q (w 0x98c2f540dd8132 0x15f209dc2550ac2 0x4ec077841904c6 0x4ee06082550e72) (w 0x17a452f849b0bf1 0x132c24f82670a4e 0x86408284670d0e 0x1a6c4e5841e8317)))) (q (q (q (w 0x127c25083510e4e 0x157c2ab82670ae2 0x95410c818b0a3a 0x25405080dd1236) (w 0x256c060813b014e 0x10ac48d8a390fda 0x1d406e82190132 0x110c4f583ee8317)) (q (w 0x66413989a10ea2 0x5040a2841710ae 0x246c55a8005027a 0x5f425588ca83f7) (w 0x8240cc820b8382 0x246c552800501ba 0x62c053824703f6 0x66604a80dd09f6))) (q (q (w 0x82a0d2c3a70349 0x22243b984f70346 0x246c0028aa50332 0x6660c580dd0412) (w 0x63c4fe809f15e5 0x7ee0c5891b0332 0x296c2b087570bd5 0x10ac0fd84f70156)) (q (w 0x37403a82190132 0x66406c818b048e 0x12ac4ea40ab9236 0x826575840683f7) (w 0x4342f5869f0c8d 0xff421f87910c56 0x82e12a891b081e 0x99c1a88869093d))))) (q (q (q (q (w 0x18ac08685eb0c8e 0x1c9c19a89768487 0x13cc2f64455893e 0x27e422a82670bd2) (w 0x130417c82430356 0x27f401d82090416 0x10ac05580a50136 0x95403a82190132)) (q (w 0x68c0fd822f048e 0x62c0cc80d903e6 0x8c2055c0dd1236 0xf24353418b87a6) (w 0x15c42b4856d0333 0x28e40c187c508fe 0x59c00485a704be 0xea409281ab02c2))) (q (q (w 0x101c1e98279081e 0x3bc0768a7b1002 0x5e40a4820d0432 0x37448d80ab0fd6) (w 0x267c12f8a9a83e7 0x9cc42b42099472 0x5e40c3816303f6 0x37448d80ab0fd6)) (q (w 0x82c0dd85a68417 0x10ac0f985610412 0x1fac0bc81490132 0x2ac10680c101ba) (w 0x27040c541bb9236 0x38c1048a7b0f36 0x5e40dd80eb01ce 0x37405587eb041a)))) (q (q (q (w 0x26648d80990856 0x2ae2e4842d0be9 0x103c206886b0fb5 0x177c0f485d481bb) (w 0x193a0c5c5cb0bae 0x1964306866d03d2 0x1d41f9818b085a 0x2b2405580a513da)) (q (w 0x246c54482110122 0x374203418b8132 0x58c3b085a681bb 0x5e4118885704e6) (w 0x26448d80ab0292 0x6ee058818b0432 0x1344253826b0155 0xdc401a8b1e83e7))) (q (q (w 0x7cc19a82f906c6 0x62c10c812b01d2 0x141c04d80a10162 0x17740dd8217014a) (w 0x29428380dd0132 0x86448d81bb042e 0x35c08d40dd8316 0x27dc08a810f006a)) (q (w 0x9cc184816714f6 0x105c42b828d0812 0x177410b81790462 0x5e60c5891b0132) (w 0x1d405289ed01b9 0x37604c80b102f2 0x141c1a68ad90ba1 0x229427c859e82f3)))))))))) (q (q (w 0xd240bc87370606 0x6ee04885dd1236 0x24ac1818aa904e5 0x59c4fb886083e7) (w 0x1024206827b04e6 0x82604c85dd1236 0x101c139816305b1 0x1164285841f081e)) (q (w 0x62c10c84d10e4e 0x24410b81bb0292 0x246c04c80dd1592 0x90e1dc82b88417) (w 0xdbc1218433080d 0x43c2878035016e 0x59c4fb8a11022a 0x87c091042e))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14499438098204019736582),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,1053922586415644778),(13,15238852613418722279455),(14,103375185313602399407587406),(27,126456119214177),(39,113261375897743),(40,1094496220117393614),(44,846853145309220565352855535686),(56,995394484165582994),(67,118477903405421912725274630),(69,7932924206644854997131),(76,128655411306674),(85,15704997952),(92,55616823422433217888854151),(93,65289816399338940839149714),(94,7416487435122425118868),(95,12215058489),(97,123615100178952994481725446),(100,981870488190181403),(101,123615100291544634567647238),(103,21476384833),(105,981886980864598043),(107,120410080534685),(108,8965964399369407094918),(110,8633900483095085129753),(111,842260551895662712),(120,843872),(126,102816619552880),(128,2066283061724846440470),(134,128657491427352),(135,2709855000415945876693027307226850789401239698),(144,35365286459710967164330002),(145,194621209395299),(146,873790146729820294),(147,873792345753075846),(148,873796743799586950),(149,124804368777350),(153,14315123789751604543522),(154,873791246241448070),(155,873793445264703622),(156,873797843311214726),(157,467997857851088989894662881302),(163,107214464712872),(165,2089335797133173826439968242941962),(169,10847144912192706764806),(180,819750800968704134),(181,1035941725427007655),(182,8486322025807343861928),(183,1035927981531652230),(184,418453959523344212887530209314),(186,7464223873909382567510261274869794),(188,1053959973032108121),(189,1040455771757142191),(194,10994736881380184383498),(196,129207784300717),(197,1053943480156831903),(203,837765199746654346),(204,4464634545523806183480),(208,129206173704365),(210,130304208887976),(213,133603213631566),(221,70729023460497379925368921),(228,12470512453668838203410),(229,968374535333167216),(237,8966176086144348250259),(238,1089971177462849682),(239,4908920073965484100296704517128338),(243,930967483754975380807849967682),(244,20106885910746344471149422985064161302),(247,824246153520562329),(248,73450582456316567458594962),(249,73450877604221746274427030),(250,118761685377159),(253,8965928365623847772328),(260,8634022083035078647967),(261,12655520377494817726585),(262,1094477526070411414),(263,828762948695875615),(265,7637740263871517638790),(283,292766414526472218),(288,4464621031976145002552),(305,2398346976348290105366),(310,1468220762757849094),(311,99740549559798609098661898),(312,1468229558850871302),(313,15705358563),(318,1805998431794724930),(323,8412701704141745438874),(326,16376553667),(331,1058442130840871051),(332,100616656593031),(335,113812943519879),(337,8412683683695116361863),(342,963883583378350214),(343,8486470663288824971407),(344,4746653365566915461945481910894726),(346,1094502817254269082),(350,130869909619371662761017375),(359,995415378242396298),(360,8634062630277010899082),(361,1053962173263995018),(366,963870386419859479),(373,842270991215616031),(378,1824019978203594818),(381,14942159955973048975366),(389,981902380739747986),(390,1089992620221554834),(391,1089990971155439762),(392,1089990970954113170),(394,166037731794982),(399,1094503917571219669),(401,133605831123122),(402,927828389891866646),(406,4746613740603850056077746822660248),(408,4464621029226359300121),(428,14564376781),(431,436899197472727065),(433,120410617389210),(437,544759813612053073614577328150),(447,30226576990133590396780572),(452,109413756493959),(453,29058392086),(456,69521167655635012883234963),(458,68613440138143526198296711),(459,16242229475),(460,16242262243),(462,16443400371),(463,74055672636498179599646886),(464,1099011915513651410),(471,1441187618913443865),(473,64683139704578752782270529),(475,10588822942266880737311),(478,127008761389254),(485,1621357445551800360),(486,1769969634775760962),(487,842270998598467723),(489,133605830910133),(493,130305953980587),(500,269902968788123804504984715298),(503,130307833036972),(506,68915671629080378624622727),(520,13872496542212319518776),(521,1675403390463148084),(524,711649014735487006),(529,134706483552362),(546,14351864145614343323654),(547,120410415939723),(548,3449113),(549,2312442300355490579888528234397714),(550,3514649),(551,3547417),(552,58639691477383589835980938),(553,3449143),(555,409853407164358685),(556,3547439),(557,36572404390318882435776550),(558,3210102802479893921814),(559,3187015),(560,3186983),(561,3186987),(562,64),(565,963869287847886934),(566,3547423),(567,1040449725516685447),(568,1058448728514674830),(569,1747451636638908482),(570,842261101920067731),(571,3318087),(573,1824012830304206914),(577,3481903),(579,1040432131183337622),(580,1058466321573306507),(581,1058466323519627465),(582,2892087),(583,36572404367797585227104294),(584,1099011909875818634),(586,3547447),(587,129207314825355),(588,1042418959786412277015595376678),(590,1035908187906162790),(593,129207784399021),(595,3547457),(596,1089973376486047912),(598,80273610948720),(599,80273610948728),(600,7932973744041330139274),(601,25841342078998),(602,1837523629186318402),(603,170981642305640),(605,1026919683100868776),(607,3481935),(610,3187027),(612,23018872888),(613,3449175),(615,3514711),(617,176478126571608),(618,8633923006042299809964),(621,3514721),(622,1950159254032228399),(624,69521130654046725679284274),(626,4464621031976145272902),(627,3449191),(628,986395533261389980),(633,66196141802114400809312278),(634,1360143716006092842),(635,8633918497494601515146),(638,711635265403674654),(639,981886983147176070),(641,1801504180029521972),(643,1753174),(644,1089973926376087722),(646,4464580488581832212536),(648,8412683683694915035271),(651,157236001497113),(652,7158183480144327598234),(653,1094498968963342483),(655,35737819144217),(656,3088671),(660,1040432681274515591),(662,102258474164279),(663,235851754471512),(674,7600896314770914394139),(680,391843957598208031),(682,133053390503966),(695,16241868896),(697,932332543839166510),(699,819735405792378934),(700,837749804301860922),(702,80273610948672),(703,355825057190371354),(705,927821796849270862),(706,16309330098),(708,80273610948704),(710,1040455772629491847),(712,1053962173465329862),(713,102816283877533),(715,123623216985055448724135965),(716,1022417731398590602),(718,1053937981860438159),(719,7932924192900087103622),(720,15839617219),(721,1040455770481934478),(722,4464634531776756441110),(723,1425454),(724,1094478076094701715),(730,69518842685763405895426071),(738,56523997470041351245226038),(744,117660227149882),(750,15705260218),(754,120410416455834),(760,98967590600768),(765,1597518),(766,842273747041992851),(773,21542199322),(781,14631420090),(786,128656686399566),(791,103366643826827),(792,8486484176283509129318),(800,69520134534379144305860742),(802,6863008500583537827867),(809,12483190896),(811,1035926881885814886),(816,128657491869774),(823,175929981149225),(825,833266547921461360),(827,1094495120471548102),(828,113257751650401),(829,13825409137),(830,1896081971361808440),(831,12483043386),(832,3383655),(833,7158160953350030549130),(834,824258249557745814),(835,3383583),(837,2398346975798534291481),(838,932353986195079302),(839,103915324973103),(840,968389932254576791),(841,71032915325063743600713922),(842,103366643826715),(843,4464634536726975152184),(844,126451421356128),(845,3449209),(846,12214599737),(848,10201464921),(849,13893189703),(850,544992735422586936),(851,544999333566095416),(852,133605092925618),(853,19260776504),(854,29058670648),(855,133605830926514),(856,837722313356206107),(857,1094503917638443206),(858,292764765796057126),(859,1058466873409683663),(860,3383599),(861,8412692696941886718105),(862,13872496542763753201752),(863,2892063),(864,995348849868660758),(865,85769423659067),(866,14631256184),(867,932332544376094859),(868,119859250970654),(869,579414578187675272742492520582),(870,1094495670428459155),(871,1058442681200525451),(872,15435874401),(873,10603995166),(874,1523770),(875,28186255416),(876,544999332492353592),(877,166033168457775),(878,3246919721736663646228),(879,932341891634380939),(880,127008023109834),(881,14630649915),(882,8966176092744169619654),(883,292766964282376230),(884,14631256176),(885,1917043),(886,981870488190722141),(887,13892804747),(888,120960977592459),(889,1786042),(890,14630518843),(891,14631256171),(892,990912328437907595),(893,14630527066),(894,113812742398087),(896,1585333595798208599),(897,1044962120431952007),(898,8965991420966902775942),(900,544971292731129894),(901,1058466873409659027),(902,35738154688534),(903,932341340871843994),(904,2892097),(905,292766964886396966),(906,113647623771502378138214455),(907,14765744323),(908,3383607),(909,4464634531777360658488),(910,2398346976349900914710),(911,292764214899187734),(912,252231818252902422),(913,2810143),(914,3247018808625449877526),(915,3383639),(916,3209985700644520189978),(917,1026942225773822146),(918,117659958714422),(919,3514655),(920,436899747295928380),(921,986391133402873998),(922,932353986396545191),(923,8966104026349407748235),(924,842260551895662682),(925,8670811988390934077609),(926,842269348257251467),(927,14430003350),(928,1058448728715944075),(929,932341340804694166),(930,1094504467595583658),(931,35738154819622),(932,127008023109774),(933,355825057190371350),(934,396364600662286358),(935,990912328639307915),(937,15503745190),(938,13208413754460270542886),(939,35737886253078),(940,25841073643542),(941,129206509478058),(942,3481969),(943,127007485706375),(944,35737886384166),(945,157788039290935),(946,102815747006621),(947,113812742463623),(948,118211392954503),(949,968361341596418201),(950,1695939),(951,8486484158686758821927),(952,113809588076679),(954,932341341542793351),(955,1062978719374221482),(956,11031603344631304355874),(957,102816485359786),(958,128649974456375),(959,35738154819626),(960,1860017436120989718),(961,113810661818503),(962,4464580488031405129753),(963,292764765796057110),(964,11806758478171301486648),(965,15200959387733858983992),(966,121508719763608),(967,83567246254135),(968,990912328639144095),(969,13872496542762075086873),(970,108202661326189092844003375),(971,716158112994885782),(972,129207784136843),(973,8966135553199758000274),(974,1058466322848465038),(975,206),(976,1053955574985531489),(977,175929981149239),(978,13825220686),(979,13872496541113814548536),(980,8412701701392228221122),(981,15705260238),(982,118211393175753),(983,990912328639144083),(984,103915594293390),(985,96218677321870),(986,1982578),(987,14698438810),(988,1693488158186602552),(989,1058466323049865370),(990,113647550331341190040584248),(991,3023191),(992,7932973748439779303562),(993,972895730905194646),(994,647232),(995,1094495120404332698),(996,581900130890490747562029564038),(997,118211594215559),(998,8412710711340798935190),(999,113813010899103),(1000,391843407305424927),(1001,118211594494102),(1002,968389382498336903),(1003,64987511369124872188936256),(1004,128657223270486),(1006,1693488158186733624),(1008,8670987648569691291822),(1009,113812541137055),(1010,64987511328616666476257418),(1011,8486326530506415587462),(1012,15705260128),(1013,1094477526070509718),(1014,1094477526070542490),(1015,1094495120471548054),(1016,129207314784410),(1017,1040449725516734599),(1018,1094498968963555482),(1019,129207314800838),(1020,3247018815222519644182),(1021,8670811988390866796691),(1022,120410617782426),(1023,95661874184234),(1024,1094498968359362743),(1025,8634067138824709456076),(1026,252231819058208790),(1027,986391685037965471),(1028,8670992143371883397274),(1029,1040449725517127830),(1030,1094490172064940138),(1031,129207784661197),(1032,129207784562893),(1033,1099011914909311159),(1034,396364601467592726),(1035,3247018808627060531226),(1036,8966176068551893532811),(1037,1040432681274704047),(1038,73450914385104509913620614),(1039,13893189767),(1040,1040455771153162409),(1041,1288077325875011610),(1042,35365286531782856464154676),(1043,13208413754460270772294),(1044,133605830647955),(1045,1094503917570941109),(1046,8560329705974331457736),(1047,1094498968963309715),(1048,1053944577185104006),(1049,1058466873409683661),(1050,986403780672577675),(1051,11437373169657520209951),(1052,990912328102273183),(1053,113812742332551),(1054,1040450275608510671),(1055,129207784521837),(1056,7158129430352400441490),(1057,396364601467592729),(1058,120960976576587),(1059,819740898450939932),(1060,1094495120403849351),(1061,127558852821031),(1062,113652309244507547402813528),(1064,1094504467595583690),(1065,133605831139541),(1066,972895730301067417),(1067,133605830860978),(1068,292766414526562335),(1069,1058466873409495179),(1070,127008761258150),(1071,157236001693727),(1073,986391685037965469),(1074,1040450275608043655),(1075,8929066404872709161106),(1078,238050106335263),(1079,12618523262569463603279),(1081,1094477526137757862),(1082,1040450275608092807),(1083,8560329705972183711912),(1084,1504258906229694538),(1085,1040450275608289415),(1086,1094495670428213395),(1087,8929070911221921120426),(1088,8523238035800787697811),(1089,211692274780987414),(1090,23689961528),(1091,1288059732078313497),(1093,1058466323519676623),(1094,71032804635587153480974530),(1095,581900130410798836606309752970),(1096,118761685901447),(1097,5718882511755428683807),(1098,129207784562827),(1099,127007486197961),(1100,1058472920723677391),(1101,1062970472500002995),(1102,121510666248348),(1103,1026942225639629000),(1104,8966176086144348250251),(1105,129206508961931),(1106,1094493471136735379),(1107,1094495119531794579),(1108,1094493471136465043),(1109,1094477525197996179),(1110,6715425585332478287929),(1111,69823436044572409723961478),(1112,1040449725315375251),(1113,990912328974688403),(1114,8966090515553747280019),(1115,824246703410593939),(1116,8966104026902922125513),(1117,824246703410585742),(1119,968361341394993287),(1120,113261912268854),(1121,13825916982),(1122,1490998),(1123,119859251167286),(1124,12214607926),(1126,927841586380546102),(1127,12214460470),(1128,100062068334646),(1129,15839289450),(1130,1058448728716075162),(1131,1094503917571096746),(1132,113647513365766309310562358),(1133,932332544376094855),(1134,128657491673142),(1135,21542330410),(1136,851283146058317978),(1137,102816485294234),(1138,1094478076094660755),(1139,120409073991837),(1140,1058449279075868826),(1141,14631256128),(1142,6789113473638415384724),(1143,8486322025257252274310),(1144,896312544523829383),(1145,120960977551507),(1146,3800425643785433899033),(1147,1044962122311000233),(1148,113812742463647),(1149,71032730812578762820239498),(1150,71032730812578761746538634),(1151,4464621029226359300152),(1152,601707171482019217629267410998),(1153,1040428282691272873),(1154,103366643761299),(1155,7637771786870221488182),(1156,1035927977906790439),(1157,69823878784447326914666650),(1158,1819518578539003956),(1159,222109201236019),(1160,1294366),(1161,8412701701392093954202),(1162,7969961822627082592394),(1163,571996609764109550677930729494),(1164,103908211154966),(1165,1982698),(1166,292764215704494102),(1167,873796744135131270),(1168,8966135548799832473746),(1169,8486470663288824971398),(1170,932341341543014539),(1171,13825351776),(1172,932341341542989959),(1173,1094498968963571890),(1174,512565815771121345115649622159),(1175,8929066404873044705419),(1176,194069641224223),(1177,7158124910807975280774),(1178,8523413684433464967302),(1179,127007485845639),(1180,968376734960574611),(1181,968361341193633816),(1182,1040455773166624934),(1183,601708682971479263127449272524),(1184,69823804979453883109982342),(1185,1058470171944542378),(1186,559615094083333523927737614442),(1187,1044962121573064870),(1188,8080516178032161185927),(1189,8080642289818387308694),(1190,127008760782983),(1191,1040450275608436886),(1192,1040455769877831815),(1193,8929210537655454359691),(1194,1058472920723611849),(1195,193520556802135),(1196,1035927976296177703),(1197,842273747041968275),(1198,35737886384170),(1199,73450656243286815922471066),(1200,8043496572600890507354),(1201,1035947225669755014),(1202,56524034363536096271450254),(1203,129207784546474),(1204,113257281757248),(1205,13825351744),(1206,1687664),(1207,6510207040),(1208,391848905736118303),(1209,12617969311018801094687),(1210,125907906732129),(1212,126450683093071),(1213,86869002543134),(1214,113260301787166),(1215,13825720350),(1216,1687616),(1217,925760),(1218,113260301656094),(1219,14362214489),(1220,986391134678106271),(1221,113262180704314),(1222,927843785403801658),(1223,824256600088977543),(1224,7158151948349799022735),(1225,13825220672),(1226,71032878246906568029356166),(1227,842260551895662656),(1228,8523413693231168536710),(1229,1094503917571063974),(1230,1094503917638443174),(1233,35738154688538),(1234,127008760971335),(1235,1896150141418274872),(1236,391848905467682847),(1237,995415378779332754),(1238,13825949754),(1239,983119),(1240,68915671611061580860604555),(1241,12482895930),(1242,788217356300238983),(1243,842269349196808334),(1245,1687649),(1246,716157561896435770),(1247,80273610948687),(1249,119860592648282),(1250,73450730012249808406995078),(1251,968370137823658119),(1252,7932924197847889428614),(1254,986391685037899935),(1255,8634067138824709456011),(1256,1058470170803527855),(1257,7600878270131204579382),(1258,1026919682631098536),(1259,121510397894811),(1261,35738087710751),(1262,129758144512139),(1263,1657391190910009447),(1264,66499000698567076326113426),(1265,990912328639144093),(1266,14497276099),(1267,1094503917571219657),(1268,133605830877365),(1270,1053959973032362073),(1271,963870386016690230),(1272,15369650290),(1273,10201276503),(1274,130307833036971),(1276,14362542169),(1277,207266062540855),(1278,73449143448125039587704966),(1279,127008760987814),(1280,52896666536813259746492494),(1281,58639839069350577686372486),(1282,129207314800782),(1283,579422134822602597914417217674),(1284,103916131229846),(1285,1094475325906346131),(1286,1094498966211584147),(1287,188572083085343),(1288,7158160946752088260742),(1289,58639654547857848767987850),(1290,932341339932188702),(1291,1053968764226060393),(1292,68915929865478614002499726),(1293,98967590600824),(1294,129207314800775),(1296,103366643605651),(1297,968375087236792473),(1298,124806650757288),(1299,8412557571359201657000),(1300,1026919682631073959),(1302,113811198918791),(1303,1099011914909573335),(1304,1094495120471548039),(1305,990912328102273181),(1306,1058466323049701515),(1307,7969822189045851299990),(1308,1094478076094898346),(1309,968361341193633856),(1310,1094477526137757831),(1311,842270997188452399),(1312,1044962121572728967),(1313,8634121186418619629703),(1314,7158165463545855164550),(1315,15052993577442286780445),(1316,391858252256043039),(1317,968376736571383955),(1318,1040432681274720431),(1319,990912328303599755),(1320,968375087236694151),(1321,66195846802871445708161179),(1322,8486430102296889712670),(1323,8375664084311025746090),(1324,1094493471136538771),(1325,1094495120404078731),(1326,1053941280395296874),(1328,100616455241785),(1329,806210858115325990),(1330,8486430115490425069607),(1331,963869287847886937),(1332,8966144560948835467414),(1333,102815948423322),(1334,157784281145373),(1335,8043744286519219970071),(1336,113261912113209),(1337,960671696029296936800586317853),(1338,292766413452714010),(1339,1094503914618151085),(1340,25841342079002),(1341,8634098644228005576842),(1342,113643491624268673533354039),(1343,15705260144),(1344,927841584031473721),(1345,85768417173532),(1346,1058448728514699406),(1347,1053944579467083944),(1348,15704998008),(1349,128655343992862),(1350,15705260152),(1351,126458467803238),(1352,128658297274470),(1353,73450656238788712510881960),(1354,128655344189494),(1355,8670956114573656211590),(1356,8523413682232025497734),(1357,981883686357368922),(1358,1035889492785487943),(1359,927825092632322126),(1360,837753100084912186),(1361,15704998000),(1362,1094477526070321287),(1365,119310770569368),(1366,1040450275608486038),(1367,1058470170803527819),(1368,968390482211307670),(1369,1058466322848006215),(1370,1094484123408851079),(1371,8523328113839977939082),(1372,842260551895662704),(1373,1040455771018895529),(1374,69520134529876093897367686),(1375,66196326490279354777616518),(1376,117657945636953),(1377,129206509101195),(1378,13825343585),(1379,1884256),(1380,128655343943704),(1381,819738700904136727),(1383,7158178974346951868550),(1384,1040455771018879144),(1385,1094495670428688586),(1386,7600716159789227188321),(1387,126458468450406),(1389,15704997984),(1390,13208765039629923311714),(1391,391848905400533017),(1392,116561924391024),(1394,69518843095641006141284440),(1395,73450729886136376067539078),(1396,69521167570066619963170950),(1399,58639839069354975732777094),(1400,133603750527158),(1402,14630608960),(1403,1785971),(1404,15772459210),(1405,571996609764109550677863374870),(1406,8053989455),(1407,175934075502657),(1408,127008962429102),(1409,1089987120515678387),(1410,15705350362),(1411,1040445325121503367),(1412,1982682),(1413,1288129559589732374),(1414,601709588411321238805166506118),(1416,1040455773166362759),(1417,1035927977369919527),(1418,7158178969948368552070),(1419,1026942225639661710),(1420,292764214899236889),(1421,15369732284),(1422,842259452384034928),(1424,1062978719843836079),(1425,12617969311017995788313),(1426,133604757184690)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577747,get4 s2577747 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577747 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x101c121c40f0db1 0xccc149810f04e6 0x9e417c83090416 0x6ec0f985070412) (w 0x8b410b8a870286 0x374564822f0122 0x26448d85dd0156 0x264544818b0432)) (q (w 0x103c2d28a8881bb 0x1e442182f90812 0x26406e8a8b1236 0xa8439589ce80f3) (w 0xe8c139812b054a 0x2294518867713ca 0x177448d892b0606 0x8ac03c410f8132))) (q (q (w 0x2a2456487d913da 0x90a03cc0990156 0x43c0c5c4090692 0x2ac11580790606) (w 0x2b242ee891b1512 0x83c54540798132 0x29342d3809901ba 0x43c0bc41bb84e6)) (q (w 0x43e04c8a890692 0x2aa0f9c8850719 0x2a240dd82190db2 0x1892104c10f0132) (w 0xeec53d82ed0df2 0x10241848adb042e 0x9cc5518209081e 0x82e04c891b0bba)))) (q (q (q (w 0x25409b86f10f41 0xc2456d827b0416 0x2a8c104840f0812 0x1e4117822d150e) (w 0x26448d85dd0376 0x8241b981f28413 0x6ec10c80ab15b6 0x2b6a087c10f0132)) (q (w 0x1e44c78487006e 0x86447641bb8132 0xdcc1c280710d2e 0x2641778ada80e3) (w 0x59c0ad816a8413 0x6ec10b86f1024a 0x9e403a82090c4a 0x1774087882f081a))) (q (q (w 0x5e403880991236 0x1e406e807515b6 0x24ac4f4882f1512 0x101c20780990bba) (w 0x2052038c91b021e 0x2a2406e8a8b02f2 0x24ac3ec840d05f2 0x26448d85dd021e)) (q (w 0x10b42a5407180e2 0x98443140798a82 0x37600684908133 0x2452087c00715d1) (w 0x1c320416b93ca 0x8263a789ce8377 0xa1a105c2850545 0x51c50c420f851e))))) (q (q (q (q (w 0x90e002868c828f 0x7a2143c0e71361 0x6440df41e986a6 0x82e144820a837f) (w 0xa1a147c09f0721 0xadc0ef4287807a 0xd1c155827283bf 0x141c03a83031256)) (q (w 0xa8e48d8823020a 0x1ee215cc04706d5 0xc0c51884090692 0xf2c176827085b3) (w 0x72402d8205075a 0x11cc27884c708be 0xdf4189847b04fa 0x10fc1b6405b871a))) (q (q (w 0x8843ab41c9849a 0xe4614a8a4886d7 0xee6129803b09ed 0x46a1ddc08f1369) (w 0x17d21e5c1110b26 0x17142db445595ea 0x102417c833500f6 0x2a341a880711236)) (q (w 0x4ac13c840a88ff 0x103c393847f024e 0x1154133871b093e 0x246c0868a8d06a2) (w 0x2fc129818f04aa 0x49a205c24d00e2 0x102c3db82d10612 0x246c1e580490086)))) (q (q (q (w 0x19821e5c253031e 0x14c09042ef85de 0x2cc10081e3063a 0xd4403d82250f26) (w 0x142c2688495089e 0x5fc0fd40538e4e 0x5941e184170382 0x5c33384090086)) (q (w 0x105c54941219236 0x10c204839502fe 0x1ce40b283c50786 0x484215863d0c7e) (w 0xbe447c8661052a 0x14c19b83350526 0xfcc0c38a8d06a2 0xcbc07180e70466))) (q (q (w 0x3ac46e807b1236 0x10ac00b412180e2 0x70c021813b002f 0x127c38c82030292) (w 0x115412a821f04ce 0x237403d81210496 0x3ac07380e3021a 0x107a090c0710796)) (q (w 0xbe4204840f13f6 0x894029833508aa 0x246c1f98a8d06a2 0x1c446e807b0466) (w 0x97c196413b821a 0x4ec075880704a6 0x48619780710242 0x13dc01d843b06dd)))))) (q (q (q (q (q (w 0x4ee0758253100e 0x49c0448309140d 0x94c09d818f0776 0x48448d80eb0f6e) (w 0x4ec3a187aa8277 0x38c00b87388383 0x152c1bc81f2863b 0x1c446e82210856)) (q (w 0xfbc221432d951a 0x102418589d70516 0xdf40b843c59236 0x275412d825906f6) (w 0x103c20b871b0d2e 0x17fc31d8547078a 0x884196863d0b0e 0x91c3f48455069a))) (q (q (w 0x164c19781c101c6 0x61c546807111ba 0x5a0b8c13b1236 0x5c40448961011e) (w 0x5e09d8121031e 0x1ecc52e842b1535 0xc7412f825d0086 0x5c129824b01ce)) (q (w 0x237c3d140178276 0x169c03888dd02e3 0x115409d8a8d002e 0x199a0e0c1830276) (w 0x97426a432d8856 0x6041e143c58282 0x164c08580230172 0x1e6c139815f0242)))) (q (q (q (w 0x24197813b01c6 0x5c1e2891b0b0a 0x39c18e824b04be 0xbba05cc1c104a6) (w 0x2e401587e90552 0x1e6c004827302be 0xf14197891b0b0a 0x97c09d80e3002e)) (q (w 0x39c18e808f0496 0x5e09081c104a6 0x2b6c05cc2f71545 0xcd200bc0170217) (w 0x4861a682210992 0xe3416a831b1049 0x129434d84db083e 0x145209dc34d0942))) (q (q (w 0x283c4b941c190da 0x1804215860e878b 0xd34498838c8797 0xbe40908ada87df) (w 0x2a5400b8a8b010a 0x5e2090c0ab00e2 0x102420786d9065e 0x2ac48d82210242)) (q (w 0x4865448071152a 0x5e612f825d1449 0x1d9a1e7c0ef079d 0x12bc33c840b8552) (w 0x9cc17585a7079e 0x48432a84070cea 0xc242fc80170ae2 0x19aa23fc91b151a))))) (q (q (q (q (w 0x132c1c88339134a 0xae40ab84670c52 0x3041b48a1b1046 0x10cc125824d030e) (w 0x105c04282f9086a 0xc241e784af07fa 0xe4617585a68573 0x1c42e385f90572)) (q (w 0x2a3409080170ae2 0x1e2215cc91b08fe 0x13443fc84a70182 0x4921e7c973010a) (w 0x82436688030dfa 0x9cc1e182b3050a 0xacc15b891b081a 0xade30b8a8d0866))) (q (q (w 0xe4223fc9af0c51 0x824366812b0816 0x246c2068273151a 0x4844d786290866) (w 0x102400b85710bf2 0x1d6215cc91b0572 0x88446844919212 0x25bc15c80710d3a)) (q (w 0x154a24dc0710d3a 0x26a446744ab89fa 0x1c424d897f0f8a 0x93224dc01705be) (w 0x1c4438044c18876 0x106c111805a898f 0x1a6c22984d7083e 0x205c00c84670d0e)))) (q (q (q (w 0x150c060857d1046 0x278c1b68209081e 0xd741f982f90812 0x16b404285ef0bc6) (w 0x1b3415c834d00e2 0x16b41e2891b0242 0xae42f6834d00e2 0x16c1b983ee80b7)) (q (w 0x1c42d682b90bda 0x1c442f872c80b7 0x1a1c3c54223865e 0x1a74090805b0446) (w 0x88e15c8071069a 0x88a138c3ad04e1 0x1c4396869d1126 0xae41a6805b065e))) (q (q (w 0x107c29088228447 0x10241b6840f0182 0x48448d83cf05f2 0x486111805b0572) (w 0x2322111c0711192 0xae403882230442 0x884090422380b6 0x88c2dc805b0572)) (q (w 0x964539412180e2 0x314337844504d2 0x424083808300fe 0x11b42dd85750b5e) (w 0x14fc38084df094e 0x16c15c80710b72 0x20e090838506e6 0x16c041876310be))))))) (q (q (q (q (q (q (w 0xeb422d405b8572 0x104c00e825903c6 0x131428282f900b2 0x11ec1bf840908be) (w 0xb5418d840f08e6 0x14543808421083e 0x246c1f984d109be 0x155c2a9849b06ba)) (q (w 0x16c25585650ab2 0xae41a68071002e 0x16c25585570d5a 0x158c03880170572) (w 0x158200ec01700b6 0x26a402cc56b0856 0x1c446e8221002e 0x5e15c801d08aa))) (q (q (w 0x9cc333892b151d 0x7600b85071236 0x4aa02dc60b04d5 0x1d453480ef01da) (w 0x4aa041c2a3020a 0x17c09541218556 0x24fc48987a9058a 0x27941a182730542)) (q (w 0xc0c4958a310cee 0x5c28385850d52 0x11bc09542239236 0x1aec3958a4f1166) (w 0x24ac111827306ae 0x2a542d888dd0606 0x141c2c280bf0442 0x96648d8071002e)))) (q (q (q (w 0x29a41a380e50241 0x88a090c3030e6e 0x5c28383030316 0x4aa0c5c2591236) (w 0x10d431785a90fe6 0xbb433042b98812 0x27d416d881f058b 0x177412587e914fe)) (q (w 0x227444f86e085b7 0x21d416d844300a2 0xc1c2c2862f0256 0x177413982b907fa) (w 0xb6e48d80170a0e 0x21d40af83490f79 0x167417482c48637 0x39c14382530772))) (q (q (w 0x1fa453f831b0256 0x161412c82b9060e 0x5c28385dd04e6 0xa9416242b99236) (w 0x99c250869b0572 0x95412f825d02f2 0x9cc53f87e905b6 0x177400b850704b2)) (q (w 0x21d415583bc8573 0xb140cc801c858b 0x29fc125862f024e 0x103c2ee8259086a) (w 0x10341838279080e 0xae400b85071236 0x3d402d818b00b2 0x10ac2a340f584b2))))) (q (q (q (q (w 0x62e2ee85930a96 0x201c074836300f1 0x28c04e82550256 0xd2420781210e36) (w 0x24ac111840904e6 0x141c2c2818b0606 0x3a612c891b002e 0xe1443e82090255)) (q (w 0x2a5454580790546 0x5c283892b0606 0x14fa03cc91b00e2 0x1e404c853d0106) (w 0x103c20f851508da 0x24ac11184090692 0x5c28385850606 0x3a412c891b00e2))) (q (q (w 0x1aac082407981ea 0x3a402d80588107 0x1e603c825901ea 0x7420e83c914fd) (w 0xe542038b11081e 0x177448d80170a0e 0x3a603c8454803b 0x1a6c25880bf05b1)) (q (w 0xa8c1558467068e 0x155c07780ed0afa 0xc0c403824d0496 0x141c495827304f6) (w 0x3a42d6891b002e 0x102421a807900e2 0x246c00b85070606 0x89434b40e981d2)))) (q (q (q (w 0x1e407480aa81eb 0x92c3f2835a80f3 0x82445984af0556 0x161435482b70e56) (w 0x9cc13d84090446 0x141c1818a891256 0x102421a891b002e 0x246c00b85070606)) (q (w 0x1e603c8a8d01d3 0x4864a0894d0e91 0x62e2ee869500f1 0x101c17582b900b1) (w 0x98448d8435151a 0x169c2ee818b08aa 0x9cc381812a8333 0x102420383070676))) (q (q (w 0x1c6c210840f078e 0x1a6c00b85070692 0x2a3412c82670942 0x1e40608253031e) (w 0x115412a891b0332 0x1aba151c5dd0316 0x55c00e817f1486 0x1a6c12e81fb03ea)) (q (w 0x2a3412c82670942 0x66403c80c104a6 0x62c22a825504be 0x141c48d82a30bba) (w 0xc1c592401d802e 0xa8c4f2801d024e 0x62c0cc8253031e 0x246c00b85070bba)))))) (q (q (q (q (q (w 0x99a00ec0790182 0x113c05985ed01ee 0x14542a48531094e 0xd8c074841f0d2e) (w 0xdcc53480750692 0x16143db86bb06da 0x88c03c80c10ffa 0x741818409081e)) (q (w 0x3de48d80170a0e 0x72454a82251591 0x1edc20486bb01ee 0xc0c11180e90ffa) (w 0x161403c80c1003a 0x246c03880170a0e 0x1e60c18882803b 0x1c603881d50bb9))) (q (q (w 0x27e053809f026d 0x3a647b817f1205 0x3de18381d90819 0x136003800d0099) (w 0x16aa0c5c4ab0ae1 0x88433a41998a5a 0xbb40e4c5c30bee 0x5f443941f594e2)) (q (w 0x1c820aac1550e76 0x2a7c198417d80ee 0x188c313852b0c52 0x96614a83328447) (w 0x5240a7893d1521 0x53c196876e84bb 0xade110871c8547 0x1c1215cc92d0385)))) (q (q (q (w 0xf2c15c818f0ed2 0x2c242ee801d03b2 0x11543848a8c858b 0x127c03a878085b3) (w 0x9cc201826b1016 0x169c546825d0442 0x75446e81c7058a 0x177400e84550292)) (q (w 0x9763f482ef1612 0x740ea82a311b9 0xb62151c5dd1612 0x71c0ea88dd04ba) (w 0x97600e85dd1612 0xb161b7830d06e1 0x6961ef81a507c9 0x11c407180291401))) (q (q (w 0xb6e54e862685b3 0xc362df80850ad1 0x51409f81430951 0x173421486148637) (w 0x18f421785d8865b 0xd5e35f81068663 0xc3209dc13b04cd 0xcd4199897313a6)) (q (w 0x13fa133c33314aa 0x3e00780090026 0xc3628e822b0ae1 0x8641088a23014a) (w 0xeb651e8ae68667 0xd241a68a310a0d 0xef64f788d88773 0x16da1e2c1c70039))))) (q (q (q (q (w 0xd445743cb8c8a 0xd644886e105ce 0x721e7c0071389 0x20a21f7c91b03a2) (w 0x20844ff441b8726 0xbfc1aa8342883b 0x279c0b5885c85ff 0x158a1aac3930542)) (q (w 0x23ba222c5b90e52 0x113e02481c30f06 0x116e445848b0521 0x117e04680970af9) (w 0x2352237c6ef0d8d 0x279c14844738e0a 0x108c221431f863e 0xb7c0d58b088937))) (q (q (w 0xb7c0d5891a8953 0x131616f81aa8957 0x12a62548a1d0955 0x2c22255c01f0ee1) (w 0xa9c41d407180e2 0x175c2e582bc8993 0x1cc40d88239023e 0x137c236810708b2)) (q (w 0xfb424d44d5871a 0x8fc11b449b87a2 0x158c4ed85d489e3 0x135427885d089f3) (w 0x13562d384f90da6 0x1c042f088590ae1 0x13c60d8848509b6 0x13ee09f8143150d)))) (q (q (q (w 0x246c00e81d50215 0x13f637a85d48217 0x143e11583510d49 0x12a40858a1d0de5) (w 0x19c031820c8953 0x14860ea88010f36 0xb1c4a986911069 0xf944ad812a8a5b)) (q (w 0xdc403181268a6f 0x14b429b82470f6e 0x246c58482c70952 0x17ec093452d898a) (w 0x12a416f85370a7b 0x131448d8b09058e 0x14b4244852d1442 0x12262628b091236))) (q (q (w 0x254c55786e1072d 0x3b42fe452d858e 0xe5a29bc3e50256 0x11041ef45419102) (w 0x49c50480130a82 0x2be43db836f15de 0x12242968537031a 0x246c2548b09058e)) (q (w 0x3b429e4013898a 0xb1c29685370026 0xb7c262891b1612 0x255401b40138952) (w 0x49c479872b0ade 0x2c2418d832d058e 0xcb600984a91236 0xc2400e83d11019)))))))) (q (q (q (q (q (q (q (w 0x13f2244c32d03ae 0x12a424384c5806e 0x126a243c01303ae 0x1f9c1c984070866) (w 0x65c0d1801d0952 0x4c0eb8489090e 0x10f44694197865a 0x15e41468717085a)) (q (w 0xcb40cb84ff024e 0x25120cbc0130952 0x13fc0958579085a 0x102421e83e28867) (w 0x7418482c70d6e 0x4c0cb843303ae 0x12a400984c50952 0x10cc0eb801d0726))) (q (q (w 0x10f600984a9032e 0x121e00984a90989 0x10f4203843107c1 0x65c21981d7003a) (w 0xe5a21ec4a90026 0xb1c1f288f30d26 0x10f448d8b090636 0x12a40cb8433002a)) (q (w 0x2ab416241978026 0x34502848b0062 0x1cac37843e58592 0xc6c44a839707ca) (w 0x65c00880131236 0x2b6c44b80368637 0x4c25483e58e56 0x65c37882c90022)))) (q (q (q (w 0x13e426a84f0887b 0x1042d3803f06e6 0x119453484898a0e 0x1bc421e8a050062) (w 0xc6e18d81970026 0x50c1d383df150d 0xc6c0a283a3027e 0xc6e0cb80130592)) (q (w 0x65c18d889500e1 0x1ba435184e4887b 0x228c01983e307ce 0x65c56b82cb0d8a) (w 0x2c2421e8393071e 0xce009831b00e2 0xbe41f887bf0671 0xe7c1e38507080a))) (q (q (w 0x1d4c4ce893d0526 0x20ac007815d1336 0xcc401980750726 0x1ba41f683e71612) (w 0x12a4262801300e2 0x247c506400f8026 0xe4c42882cb09fe 0x1c400785a1090e)) (q (w 0xcc00984a91612 0x18c02f87ba801f 0x49c211828c82bb 0x4c2548433065a) (w 0xcc007815d07a2 0x119445c8488832f 0x443958a050916 0x4c37882c715f2))))) (q (q (q (q (w 0xb1218dc197001e 0xc6c1cb88990dde 0xb1c0ae8197112a 0x1bc20aec00f0066) (w 0x81c55f801307ca 0x75c00784a90066 0x440ae891b003a 0x75c0e684fb1062)) (q (w 0x4c0ae891b003a 0x10455e400f8952 0xbdc2a44013800a 0x37606e88a88067) (w 0x235c21c8039049d 0x944a8415d8e8a 0x25340b285a2832f 0x59c20e8214840f))) (q (q (w 0xefc0c089fe8637 0xce019854c8303 0x10c0b089650229 0x28bc21f824e865b) (w 0xe7e181836d1242 0xefe49a833f1241 0x280c143818f11c1 0xc1c04e880a87cb)) (q (w 0x1d24022803f0256 0x11c40218128880b 0x107646a87fb052e 0x16e429887850ca9) (w 0x10f602084ae8867 0x2c22243c0a10659 0x28ca244c91b0f76 0xd3419b449b870a)))) (q (q (q (w 0xb5c1f44337852a 0x13161a88b2287d3 0x13560b08163006d 0x246c0078b030f75) (w 0x5dc1e144e59612 0x69c52b417782fe 0x13c6024899882ff 0x6f4526817f0495)) (q (w 0xa9401a417f82c6 0xb24165825c806b 0x13fe4cd87b489f3 0x35606a82610a31) (w 0x274228cc92b0f69 0x10ca296c27b04ee 0x256432686510792 0x1ec2e144338caa))) (q (q (w 0x10343da45378a72 0xbe41c783fb081b 0x2c24215880c87f7 0x3b403280670c8e) (w 0x2c1c37784ae80cf 0x1bbc51684ae8857 0x28543ba80de8a7b 0x30403381050ae2)) (q (w 0x7b424f868704a6 0x9543d88a1b04d2 0x1c342b840df8bf2 0x17e412a80df0092) (w 0x1cd442040df849e 0x37c014861700ce 0x3c0dc842b11de 0x185c06f80671082)))))) (q (q (q (q (q (w 0x24a421e81c28373 0x37e06f80670372 0x22ac09e84e504a5 0x249402384af00ce) (w 0x21406f41b98f66 0x15c40b6880b0c6e 0x286c2e38743034e 0x238c0e9891f00d2)) (q (w 0x34033890504a6 0x19e0dc8617000e 0x1ec436f8047026d 0x238c1278a1b034e) (w 0x37e03381b90c2e 0x19e06f80670a79 0x1c1448d40df88fe 0x5b60068007003a))) (q (q (w 0x1ed20d3c8ab0f69 0x10d447241b9879e 0x7b60ec8829080e 0x1ed2134ca170cd9) (w 0xc0c3da43cf8e8a 0x7360e687b48607 0x1ed20e8c1d10f69 0x101c3da4417882e)) (q (w 0x102620487b4880f 0x1ed21c9c3930f69 0xfcc1cc442b8e0a 0xffe1ff87b48733) (w 0x1ed2201c4030f69 0xfcc0ee43fd87fa 0x105620a87b483bb 0x1ed2211c4230f69)))) (q (q (q (w 0xfcc18843018602 0xc2618487b48623 0x1ed2183c3070f69 0x7543da44018802) (w 0x7660ec87b483ab 0x1ed20ebc1d70f69 0xfcc1cb443d8f8e 0x12be3fa87b4872f)) (q (w 0x1ed229ec81d0f69 0x1fac3da45419032 0x152640687b48a8f 0x1ed22a5c8530f69) (w 0xc8c3da45598d66 0x157e42887b48647 0x1ed22b0c6770f69 0x1b943da4565914e))) (q (q (w 0x15e645a87b48ad7 0x1ed22d0c8b90f69 0x257c3da41f183e2 0x16a61f9892e8b4b) (w 0x1ed22d7c9010f69 0x28c43da45c591ca 0x173651787b48b97 0x1ed22ecca3d0f69)) (q (w 0x28e43da45e39026 0x17d643987b48bd3 0x1ed22fec8570f69 0x296c3da45ff9242) (w 0x18163f787b48c03 0x1ed215ac2b50f69 0xf4c3da460b94d2 0x76e0ed87b487a7))))) (q (q (q (q (w 0x1ed228dc51b0f69 0x235c3da460d8f36 0x185636687b48c1f 0x15ba1d0c3a10f69) (w 0x20bc3da456f87e6 0x77e1f981de8c2f 0x1ed22aac3f30aa9 0x1443da462b9052)) (q (w 0x18be56987b480a3 0x1ed2319ca770f69 0x12643da4637927e 0x18ee57887b48933) (w 0x1ed231eca590f69 0x1fb43da463f961a 0x191654987b48c83 0x1ed2327c3f310fd))) (q (q (w 0x26743da428d851a 0x6ae0d587b48cb3 0x1ed20fdc1fb0f69 0x8343da466793fa) (w 0x36606c87b4841b 0xc3a336c3f310cd 0x2a943da430f87e6 0x16162c287b48cdf)) (q (w 0x1422338cab50f69 0xfcc162450987e6 0xee61dc87b4858b 0x1ed207bc0f70f69) (w 0x5543da43ad875a 0x5760ae87b482ab 0x1ed21aac3550f69 0xc7c3da441b8836)))) (q (q (q (w 0x101620287b4863f 0x1ed21dfc3bf0f69 0x11cc3da40dd81ba 0x19de45087b488e7) (w 0x2c0a17fc2ff0f69 0xfcc244467987e6 0x148629087b48913 0x1ed21cfc39f0f69)) (q (w 0x21243da46899416 0xfce1f984e48d23 0x1b120f6c1ed0f69 0x177a272c8c70442) (w 0xcec01546938d86 0x28c196402b9562 0xcee238825c865b 0x61c12483d303f5))) (q (q (w 0x6fe0df884104e6 0x92c0bc8435080d 0x19c20188fc83f7 0x9ac12a82210496) (w 0x137c25381910e62 0x2b1c12e8465071a 0x59419688c5000a 0x1c3e5830f0692)) (q (w 0xa40b589c701d6 0x6a42214067800a 0x7441ce8b1b0976 0x6fc0db81fb048a) (w 0x1f2c187806706e6 0x594014815702d6 0x3ac0058007000a 0x3ac19d8043138e))))))) (q (q (q (q (q (q (w 0x93a033c043138e 0xc720abc5c5162a 0x4ac075821311fa 0x5ae07180e700ce) (w 0x11ca0d4c30305a1 0x6de0c8852d0cda 0x1ca0dfc43b1165 0x2d419480fb03f2)) (q (w 0x1714183834300d6 0x1ae04e893903b2 0x2312039c9c90aed 0x1cc00a816d0ff6) (w 0x2bda039c16b00ce 0x5b423988e9037e 0x2d60b58067002a 0x6dc12e86eb0351))) (q (q (w 0x1cc0fe80b50426 0xf92039c16b00ce 0x44033830313e2 0x1cc04585a90e7a) (w 0x57447740b582d6 0x19c2d480b504ba 0x1cc045803d031e 0x64c477406782d6)) (q (w 0x141a045c005007a 0x116c46640b58dc2 0x5ae1f5877681f7 0x41a0c9c2851555) (w 0x78c22541a981a2 0x15e0ff820300ae 0x1b3a0dbc0970b11 0x4e409e81691322)))) (q (q (q (w 0x9241ec8406827b 0xe3c20785cc82d3 0xa4c2df88270d7a 0x3ec2de85610c6e) (w 0x16f41c083830b86 0x1a6c26b86810b62 0x171c1b9838d09b2 0x18ac030860a81f7)) (q (w 0x1a5a0dfc1f10a32 0x1aec2e385b9017e 0x173420785b10692 0xdcc3fe82730b7a) (w 0x230a0f8c30306da 0x1ff414881f10b42 0x9cc18185b1095e 0x2fc04141f18b7a))) (q (q (w 0x30403a85530b5a 0x3bc2d780970f22 0xd1c2de81bf06da 0x1d408240838606) (w 0xe0c26f87cd08da 0x172c1a485b9071a 0x3bc07585af0aa6 0xdcc2de81bf0606)) (q (w 0xf0407d81f083f3 0x172c3e580270692 0x16e42de860b056a 0x18041cf40fb8606) (w 0x14640ec80fb0aee 0x7e207dc5bd037e 0x230a07dc0fb0182 0x20c07785af054e))))) (q (q (q (q (w 0x16f40df80fb06da 0x25c1ad40838606 0xb0c13982ab068e 0x18bc04182850516) (w 0x200a07dc3030b96 0x23020f8c3930ebe 0x20c0f88273058e 0x16e418186910c5e)) (q (w 0x15fc2d940fb81f6 0xacc1938291057e 0xd1c30284090526 0x39402f80650aa6) (w 0x30401c80fb0aee 0x16c4317836d0576 0x2c2a07dc3030b7a 0x182c0958075013a))) (q (q (w 0x11b404183670592 0x16f42dc838d09be 0x230c07d83730692 0x3942a941f18d22) (w 0x30437781070256 0x2c5c34881f1087a 0xe3426f846d0106 0xdcc1a485bd0b72)) (q (w 0x1eea07dc8c301f6 0xc0c41e8273120e 0x3ec30285cb0106 0xe9441640839186) (w 0x39c2d440fb8512 0x7e6095899883e3 0x70a07dc3a301f5 0x11420fdc04302ca)))) (q (q (q (w 0x107414b8a5701c6 0x1d4c0bd83990322 0x15cc0fc417b82c6 0x9160c8847103f6) (w 0xe644ff82070269 0x168a122c753048a 0x295c05e428989e2 0x5e40bb8797055a)) (q (w 0x1d94024891f00ba 0x11c446a88e9037a 0x38c14483990322 0x7c43a98245000e) (w 0x2c8202ec5a702f6 0x49448281790872 0x59437581910a5a 0x5ec0f8805d02b2))) (q (q (w 0x884132405d8b4e 0x178a0bdc4c7017b 0xcc41d183a915ee 0x7c60ce8184837b) (w 0xe9c1d182c707bd 0x91632f864b12ea 0x195c0a787090cc9 0x16f458081c70b4e)) (q (w 0xcc40de85851642 0xe9c1d1824515ee 0x50c0a2813f0be2 0x169c0758742837b) (w 0x1d40a785670c42 0x8040ff883704b2 0x145428584950e4e 0x22b453383c90842)))))) (q (q (q (q (q (w 0x50c23585f10cca 0x195c2de813f028a 0x173400e81c70cbe 0xbe409f8143160a) (w 0xea437585e313e2 0x5140de84fb0746 0x1c644258056848b 0x4ec24f8131025e)) (q (w 0xe6c12a80bd0e36 0x192c303858f074a 0x16f4235865b085a 0x17c44568665048a) (w 0x51453384fb0bc6 0x2c141d486eb0b9a 0x4fc0a183a3037a 0x21dc2c6815680af))) (q (q (w 0x15c221836501f6 0x17344f885e3048a 0x6f458286eb09f6 0xea409f83a3028a) (w 0x15e30483a7074a 0x3c03184ab015d 0xf84218840681f7 0x104093812b123e)) (q (w 0x25c346806304f2 0xcfc17380fb067e 0x2244054404181f6 0xcf400780630082) (w 0xcfc3fb8af701f6 0x1bac181404181f6 0x3ea097c04101f6 0x106097804104ba)))) (q (q (q (w 0x2b207dc91f0039 0x2b600780630956 0x12742d3814f0e3d 0x22bc49d82130aee) (w 0x18c13c80751476 0xcf402080a3001e 0xd613c8034825f 0x2b605684f9025d)) (q (w 0x4be14582bf0615 0x4dc09a81390c89 0x9e416382cb0622 0x2b4049808f00c6) (w 0xada098c0570082 0x71c1278a8d04aa 0x7446e85dd08aa 0xec01c800f00ea))) (q (q (w 0x2b4049812f05a6 0x4be09880630082 0xb24098827901f5 0x104056808f025e) (w 0x7207dc2e5015b 0x247c09c812b034a 0x3ec00f803f026a 0x2b4020806304f2)) (q (w 0xa42020c341003f 0x15c35d406380ae 0x3ee02b872a815b 0x22097c0570a21) (w 0x15c2b5400980ae 0x4e602b84ba8263 0x1ea209dc0570b49 0x15c485413f80ae))))) (q (q (q (q (w 0x51602b8a268287 0xfd20d2c0570f99 0x15c30541bd80ae 0x91602b89d48427) (w 0xa1a0a3c057028d 0x15c446426580ae 0xa1e02b8a2884f3 0xf92145c057063d)) (q (w 0x15c0df429180ae 0xd601a883c80af 0x1c220dfc3c70fb9 0x57c27f42ad829e) (w 0xafe1c987e08567 0x1842168c3930241 0x1682169c60305ee 0xc0c163813f0916))) (q (q (w 0x3a414389fe85cb 0xe4c0c883d30946 0xc2e1c9805701d3 0xc3e19383870885) (w 0x19c44fc80a70689 0x2612188c3490cce 0x21bc204431d8e4a 0x91427581f7099e)) (q (w 0x85c0a4815b076a 0x141c14a831d00ea 0xe3c1c9863101e2 0x6342ec81d50a42) (w 0x2bdc00781ab00e2 0x7dc0b4844281e3 0x29c10b815b048a 0x30418880f100a2)))) (q (q (q (w 0x176412381d5001e 0x1c40c68af70cce 0xa64116824480a3 0x199c0c685d900a2) (w 0x22ca028caf700e2 0x19b40308679034a 0x12041fc867c81e3 0x5a611081b5091e)) (q (w 0xe5a0d2c0eb117d 0x11c449989d102ca 0x5ac57b43118a5a 0x238c0a3416b8dd6) (w 0x51e0c88a85136e 0x2bdc37587f101e1 0x14e2078c8e304a6 0xf8c1158a970532))) (q (q (w 0x3c452584390cea 0x8643758af70bee 0x97c12988e30272 0x6f2078c2ed049e) (w 0xbb43d2425f814e 0x292c12f8a44863b 0x6540c6831d0392 0x1edc10c86eb01e2)) (q (w 0x2bdc50287a515ee 0xbb457040f18dd6 0xa0c140879d0b06 0x2e005827f04ea) (w 0x49423883910af9 0xf8a13fc1290832 0xfb404f83891296 0x2bdc07786eb0a12))))))))) (q (q (q (q (q (q (q (q (w 0x72204fc6eb031a 0xbdc10c809f04be 0x3b4077800b04fe 0x2e57b86eb01e2) (w 0xfac1ec854b00c5 0x72c028820c813f 0x49a028caf7021e 0x12c41058343060e)) (q (w 0x6e2078c285015a 0x63618383470536 0x63404e8b190ad9 0x43c2e18b130bee) (w 0x14e41aa81910b4e 0x65457b861301e2 0x72e03c856c831b 0x1d405380a31626))) (q (q (w 0x2bdc1aa81910b4e 0x184c0ca818d024e 0x15b403b81ca8417 0x170c30980f10a72) (w 0xd540c885a71626 0x1e7a0e5c19515ee 0x65409381cb0992 0x44a0e5c18d0c26)) (q (w 0x14433785930236 0x49c10581cb03aa 0x6541aa80f1031a 0x1463098af70322) (w 0xd0a078c4230885 0xd2435083fd0962 0x103c20a869704f2 0x194433a8613032a)))) (q (q (q (w 0x37444881268227 0x44c0f986130692 0x72407883730ca2 0x27c2fb800f032a) (w 0x1b9a04fc3d10c26 0x2c4c2fb809f04aa 0x1444b6800f05a2 0x6442d3818315ee)) (q (w 0x27e163843c80a3 0x246206ec0a311b5 0xdd441240f180ea 0x101a089c2d306ee) (w 0x741c98659037e 0x80410181c70292 0x4fa0c6c4530d36 0x19415581290072))) (q (q (w 0xc0c10987d3068e 0x6fe39f825d003a 0x1cfc302880f0515 0xa2c4a741cb8726) (w 0x186a0f9c73f00c6 0xfac2af82c101ee 0xe4c2a581f30396 0xaac09841cb837e)) (q (w 0x157c01d81cb024e 0x7cc14283eb12ce 0x4c61c9873f0a96 0xd841c641bf837e) (w 0x7ce20b83a08397 0x82e00481450ef5 0x97e1b987010ca1 0x1bac00e81d51545))))) (q (q (q (q (w 0xa06007896c84ff 0x2bdc07684c11165 0x64421a824a8507 0xc1c1c9840902de) (w 0x184c092828301ee 0x26540b742838502 0x3bc01c8af70c1e 0xa0c0ca82530062)) (q (w 0x724389416f8502 0x98407980730b4e 0x94c12585f704aa 0x524140830300a2) (w 0x5bc3e58007000a 0x4bc0c1816a80e7 0x5f42418539036a 0x169c083800b08d2))) (q (q (w 0x3041b483110ca2 0x1c00282810b86 0x19d2005c56d15ee 0x17dc2d3818302d2) (w 0x1ccc00588d50cda 0xd141a4807315ee 0x943e580290042 0xa042e1816f000e)) (q (w 0x7243b0400b8292 0x3b4244896c8043 0xa657b8a35095a 0xb34128844107c5) (w 0x12b40ca80ef10b6 0xa657b8029060a 0x95413080c91345 0x17dc3a0856d04a2)))) (q (q (q (w 0x169c589845680e7 0xe42a684710c1e 0x15b40398b1d0062 0x12b432180510e82) (w 0xe614083070606 0x11c42d38b130ec1 0x1cc0e485f70062 0xe41408195146a)) (q (w 0xe41e885488063 0x94a039c00b0052 0x23542d38b1300f2 0x1d404e805f0ada) (w 0xc425680730372 0xa401c840d0726 0x13fa014c00b0502 0x13242b640318556))) (q (q (w 0x4bc58985391632 0x1da4153875b0b4e 0x170c00580290062 0x1ad2005c5f70502) (w 0x1d6c0978539043e 0xa9c2d382d11626 0x71c2fb85c30ed2 0x12540e481fe8053)) (q (w 0xb8c14983b509da 0x4c1c785a71626 0xb2c3078aaf0cd2 0x71c0ec80290252) (w 0x170c57b86130016 0x2e53f80510502 0x8658980210bed 0xc2005c00b12d9)))))) (q (q (q (q (q (w 0x12b2012c1bf004a 0x17da014c0ed01de 0x3942b680c114ea 0x36c2a680ed0bbe) (w 0x6e450282728063 0xe6032805f0a32 0xd2433a80f50ca1 0x1d2c2b6405186e6)) (q (w 0x15e41a086270526 0x103c195806300a2 0x23403085390812 0x541098075013a) (w 0xdb41b882bb0ffa 0x1a4a028c3090062 0x170c2fb817b06c6 0xc41b683730cea))) (q (q (w 0x14432886350612 0xe4c00e40518b86 0x185c0038651006e 0x1032028c05103ae) (w 0x54003842b1012 0xc4184837100a2 0x14400a816d001a 0x14202fc65300a3)) (q (w 0xc402f81cf07e6 0x28fc2d3405f92da 0xc42fb805f11aa 0x144329801502da) (w 0x2bda028c6e30063 0x1bb44ab405f8062 0xc423a81170ca2 0x1ce01886e880cb)))) (q (q (q (w 0x33c2e2406580ca 0x137c25385f700e6 0x17e02f863500ca 0x1960188af70c79) (w 0x136c1c6876b0dd9 0x19440e4826b094a 0xc402f80650692 0x292c349405f8bee)) (q (w 0x17dc1a480b70e62 0xda032c0310dda 0x19440038065155a 0x954577869280cb) (w 0x5400389870e62 0x194437685f7001a 0x22dc04480650062 0x17e3cf805f03de))) (q (q (w 0x1c02f8ab90dd1 0x58c344405f8062 0x1ce04e813080cb 0x194456086ed0719) (w 0x177c018800a80f3 0x2bdc106408980a2 0x177c07180310136 0xebc2fb409b80a2)) (q (w 0x164c03c84df094e 0x2bdc21585c504aa 0x1c044809b0b86 0x14e4018800d002a) (w 0x1442ef80e300be 0x1460e48756802b 0x107c1c681e30225 0x119c343869b09ae))))) (q (q (q (q (w 0x1ba202fc1050202 0x2341a1400b8016 0x22616982fa80f3 0x9f204dc2d306fd) (w 0xb4c23d409d85a6 0x33e16984b48193 0xa06dc2d30799 0xb4c065400385a6)) (q (w 0x3ce16981e68197 0x30a07ac2d30295 0xb4c52340c385a6 0x44e1698596820b) (w 0xaf2097c2d305e9 0xb4c0f4414b85a6 0x6e169801a82d3 0x1b020b7c0e70521))) (q (q (w 0xc0c109836d00ea 0xe320bdc5cb0692 0x112426b80b301f2 0x1a2c44384670d0e) (w 0x85a07cc21f00ee 0x2b120bec1d5014e 0x3e429c80970faa 0x5ec06080e10a9a)) (q (w 0x172c1a486510bee 0xc0c3e5817d0b86 0x3e40d2856c81f3 0xb2456240f98d22) (w 0x3e401484ad06e2 0x2c01883030ca2 0x3e60ca815c8053 0x23d20aec2d9028d)))) (q (q (q (w 0x140b7417b869e 0x5f6033805c82df 0x1b841cb88950dd5 0x158a0d2c2c9087a) (w 0xb744f984f3102a 0x141c0a189630176 0xfc0078005015e 0xbe40d2800d088e)) (q (w 0xdbc1c283710642 0xe1408c82e30592 0xb241b78447007e 0x1c2c3e4400d8dde) (w 0x23cc006812b001a 0x2be181836c807f 0x7542ec80d90421 0x2874163803e8177))) (q (q (w 0x4661c985fe81b3 0x17ea0a1c0370b11 0x13a20d2c127137e 0x169a0dac717070a) (w 0xc04341cf9036 0x6de04681b6810f 0x75e0fb81eb0811 0x1f020ecc40b0b4d)) (q (w 0xc25c41e78f6e 0x7a615080628007 0x7ae39f87d300c5 0x2622046c08d0371) (w 0x25c3ea41b983ce 0x7be03a81be83cf 0x1b416a809d0a05 0x2cc1c6879300de))))))) (q (q (q (q (q (q (w 0x1c6422684db0a16 0x1bac0e382010926 0x1b61a98225003a 0x169a037c1c71009) (w 0x2a142d3409d830e 0x8140e383fa8167 0x169a0c3c14f0f2a 0x51c2d341ff840e)) (q (w 0x3a607485a6828f 0x18e2103c9d10b4d 0xc425642178d62 0x47c08e81ae844b) (w 0x94604288c2823f 0x9f617687010c51 0x141a141c3b710bd 0xa1603a80850262))) (q (q (w 0x1742092c1251279 0x1e7a148c349006a 0x13640e542a7801e 0xa44142818d00be) (w 0x17842d581990baa 0x2bdc153879f0bae 0x2f202fc5dd085e 0x63408184a10472)) (q (w 0x8842e982850d56 0x17c2db85dd0c8e 0x17e4758af7054e 0x208a0e5c4291359) (w 0x128423380bd0472 0x362142c221031a 0xdcc06c429181f6 0x225c3b6829081b3)))) (q (q (q (w 0xa463cf805f058e 0x12bc180841b0231 0x63425042a78726 0x9f433a42ab817a) (w 0xa44375427d8e02 0xb064b885c6857b 0x9fa164c2911511 0x2b6c148862505da)) (q (w 0x214142427f8522 0xb2e1098506850b 0x1d408082390555 0x88400e81bf038e) (w 0xa1446142ab8106 0x17c4c582ab0a0e 0xa4413f82c9057a 0x3c13fc29115b6))) (q (q (w 0x22c4255812a850b 0xe3424682028557 0x2bc4a383730292 0x202c03a82ab056a) (w 0x20c18183490442 0xad60068057006a 0x1b5a169c2851191 0xb4c0428221031a)) (q (w 0xa1413f82b50a0e 0x2b6c02f82bd0592 0xa44055405f8522 0x88402d405f80be) (w 0x15bc214867e8157 0x277c0cf83e884ff 0x34a0cfc2270452 0x135410a40d385ee))))) (q (q (q (q (w 0xa16007898c8453 0x85a069c0d30ba9 0x10bc10bc00f1386 0x48c56e8344856b) (w 0x32c21084e30692 0x1d404086810d36 0x2f438e849f0942 0xf2415a83cb09ca)) (q (w 0x1b1437b827f0c86 0x8e411e805f15ae 0x1c72065c42f0b0e 0x85c1e58a6f09ca) (w 0x10bc11e82390196 0x29c01b40cb81a6 0x9cc04f898a81a7 0x84c2ea80d300ae))) (q (q (w 0x3c4d6409f8182 0x17540e08a7c8247 0x48c2d585df0792 0x17842ed809f0a0e) (w 0x27e065827f00be 0x11fa069c0d30425 0x2a0c2a24123801e 0x12fc43c41c181fe)) (q (w 0xbb43348259099a 0x8a404a852a842f 0x14343ff82190456 0x85c31386230792) (w 0xd8c1b782f90576 0xee428381c1070a 0x31c060803701a6 0x8fc11c8123158e)))) (q (q (q (w 0x32c13f805f001e 0x21416540d3813e 0x211c29f871d00ea 0x129c05e88c08247) (w 0x7061a6826709a2 0x170413482210a19 0x2b1c1a681c1058e 0x2bc17c85070582)) (q (w 0x48c1c2836306de 0x31c11e823901a6 0x304065809f085a 0x27e13f805f01fe) (w 0x31e2ef8285158d 0x31c2f080ab0b55 0x1a12055c05f013e 0x270c56340c7839a))) (q (q (w 0x402065c00f085e 0x16a069c263046a 0x17c05580cb09ca 0xc3c0f540ab813e) (w 0x9544f082c307ae 0x2f413980fb027e 0x84c30287d30072 0x6d4181808300ae)) (q (w 0x2f6161813e8073 0x17c00789bb158d 0xe14536854e8197 0xc0c157803881f7) (w 0x1d406989b28073 0x127c4d782210072 0xb7c07f81070d0e 0x2f405640398106)))))) (q (q (q (q (q (w 0x40619b8978817b 0x17542dc869d01a5 0x119c26589af0202 0xe428382510206) (w 0x32c04f805f05be 0x117201cc27f0156 0x8dc2d380471566 0x1adc17c82c7007e)) (q (w 0x21441180fb007f 0x171c31482e50a0e 0x3ee07f81b50bc2 0x18143e980bd0a55) (w 0x173c069807500ee 0xc0c04182e50442 0x34a05ec0ff036a 0x16cc2e78a7104a2))) (q (q (w 0x127c0cc826a8203 0x1c042dc41238d0e 0x1a1c26b803f06e6 0x884069403f8206) (w 0xfe0818123007e 0xd5c069c0d90e01 0x40401f80850b72 0xe407d80bd0a0e)) (q (w 0x9fc05580cb013e 0x88439485068073 0x2a5402b803f838e 0xe41398a89003a) (w 0x17c04f80ab0196 0x1f0c031403984fe 0xe42324057815a 0x116408f814a8073)))) (q (q (q (w 0x27e0b38a4080bf 0xd0c1a282fd03d1 0x2f60af82868157 0x2ba065c12b0249) (w 0xd2400682ab0d82 0xc0c4058075006a 0x2ae05680aa815f 0x23ba06cc3590515)) (q (w 0x14ba07dc2e911e2 0xbb4532410186e6 0x1f4001826c8207 0x15a001c0850102) (w 0x18c14d80ad0082 0x15e408854b0083 0x1f8203cc30500f1 0x13f203ec2c70f9e))) (q (q (w 0x9dc4474081940a 0x1e12008c27b0022 0x4ac54c411f8792 0x4960c885a68247) (w 0x169a09fc1610b4d 0x5942d34047808e 0x10e02185a682c3 0x169a025c1ad0095)) (q (w 0x63c2d341658386 0x58e0b185a6831f 0x169a01ec03d0b4d 0x5642d340498092) (w 0x64614b85a682b3 0x169a0dac1ad10ed 0x23e42d341c1872a 0x73649985a68387))))) (q (q (q (q (w 0x169a0f4c1ad1269 0x21042d341eb8fc6 0x8a647e85a6842f 0x169a11bc7430b4d) (w 0x6b402742399426 0x8f652985a6809f 0x167211fcad10b4d 0x6b40874251835a)) (q (w 0x98e0d687e0821f 0x1b2a0ddc1ad0375 0x6b427b4267835a 0x9b60d6863e84d3) (w 0x169a13dc1ad051d 0x23542d3427f91d2 0x6260c485a6850b 0x169a132c2650b4d))) (q (q (w 0x3f42d3428b8e1e 0xa3e59085a681fb 0x169a14bcb070b4d 0x6b4121429b9292) (w 0x4860d681208487 0x169a155c3bb0b4d 0x6b41d642af8572 0x5760ae85a6856b)) (q (w 0xefa0aac1550b4d 0x113c2d342b9835a 0xb0623985a6857b 0x169a009c0130b4d) (w 0x121c2d3416f82de 0x5fe0bf85a68587 0x169a06fc0df0b4d 0x2c542d342898512)))) (q (q (q (w 0x55e0ab85a68593 0x169a045c08b0b4d 0x19c2d341fb83f6 0x5f60be85a680cf) (w 0x169a165c1ad05a1 0x1942d342d18616 0x6b60d682be80cb 0x34a07dc0fb0b4d)) (q (w 0x141c53e851309b6 0x155c2b1855b05ca 0x155436485690792 0x261401c85710ada) (w 0x1f201cc0390ac6 0xa4c3aa407d872e 0xe403e8af6857f 0x1264250407d8396))) (q (q (w 0x10bc50286fa8397 0x20401c80490daa 0x1262040c0390092 0x1dbc56b82d38792) (w 0x2b5a16cc1fd05ca 0x141c069834d11fe 0x128425284db05b2 0x281216cc22104d6)) (q (w 0x1ba400684ad008a 0x1f421782d9002a 0x119436a80390022 0x25643b040118102) (w 0x119411081fd0022 0x95c3a340118102 0x1b1416380d70a9e 0x119400880811212)))))))) (q (q (q (q (q (q (q (w 0x1e7c01c81fd0daa 0x5617f80408023 0x173c06982c70169 0x136c2f085d505da) (w 0x177c1358af7094a 0x440fe85c90332 0xcfc57d40398852 0x24c08c8aa10a4a)) (q (w 0x7f4098807300ea 0xe41c982911222 0x80a020c5e10022 0xf9c1e386a1096e) (w 0x27742ac89170292 0x48c05f833f0322 0x1cc03a80930232 0x7fc0fe863b0262))) (q (q (w 0xa4401c89110726 0x71409e407d8022 0xa1c0f985fd00d2 0x7fc0c4828902b2) (w 0x1f436240818726 0xa44488808105a2 0xe40fe80110c76 0x2b0c034813480fb)) (q (w 0x6d41d08407126e 0x107c2e783c7081e 0x174434d82ed14fa 0x9ac02084a10a0e) (w 0x17240cc85df0baa 0x7f431d82911222 0x4401c839300fa 0x4c403982b88083)))) (q (q (q (w 0x23aa040c393004a 0x1f44c0839304c6 0x1b9a05ac0110072 0x34e35a82350476) (w 0x203c031885d0292 0xe4c31d80d7854e 0x7f4008803900fa 0x46605a82210082)) (q (w 0x52434d87150cb1 0x13f413580d30942 0x141c05a82210232 0xa44488807d0102) (w 0x1040fe80110072 0x18ec06b86c48083 0xe41c985e103fa 0x2062fc807d0022))) (q (q (w 0x1b140d682ed14e1 0x10433a86550102 0x7f4008803900fa 0xe647d860e8023) (w 0x5d2020c0e5046d 0x324282407d87ce 0x2d620281208103 0x4456d80110171)) (q (w 0x4400788c48023 0x8e402081cc8023 0x1060f58049001a 0x193205cc2b105cd) (w 0x2812064c6510766 0x101a025c00d0096 0x34e146812b0252 0x88a008c0110f3d))))) (q (q (q (q (w 0x8cc00840d785da 0x466176869c81cb 0x159410380470255 0x49400982c701f6) (w 0x26a431a40fb8022 0x170c014856d0392 0x6ac07d41298022 0xb7c1638207072e)) (q (w 0x226a07dc79f0022 0x2641c2836307b6 0x4407082610936 0x4f607d86ea826b) (w 0x420c4c1d10021 0x4940084191832a 0x6562158010824b 0x42077c0ef0021))) (q (q (w 0x38400840ed81da 0x3ae075801081c3 0x42073c0e70021 0x38c00841998492) (w 0x6b6125801081c7 0x420dac24f0021 0x98400841cd849a 0x7ae129801083a3)) (q (w 0x420c2c0e50309 0x27400841d583aa 0x63e0c78010813b 0x420e9c1d30021) (w 0x14f400841f3848e 0x8ce2a08010840f 0x4211ac5470021 0x1594008423990b6)))) (q (q (q (w 0x7060e080108477 0x42123c7af0021 0x273400841a7834e 0x92e07289bc8493) (w 0x42126c9970021 0x239c00842298452 0x5160a28010849f 0x42129c5e90021)) (q (w 0x6f400842578bea 0x9861e98010837b 0x420edc1db0021 0x8f400842638a36) (w 0xa1e30a8010847b 0x42087c10f0021 0x99c00841bb8376 0xa26527801084cf))) (q (q (w 0x42134c2690021 0x1904008426d84da 0xa463278010851b 0x4213fc27f0021) (w 0xa1400842a78e82 0xac63c88010850b 0x42132c2650021 0x3f400842b99072)) (q (w 0xa3e147801081fb 0x42059c0b30021 0x26400841ab8356 0x5e60bc80108133) (w 0x42168c4a30021 0x834008429b8536 0xb663368010841b 0x42172c8070021)))))) (q (q (q (q (q (w 0x39402942e985d6 0xbae337801080a7 0x4217ac6710021 0xfbc00842fb8a12) (w 0x3de07b801085fb 0x4215ac2b50021 0x554008415d82ba 0x3e607c801082ab)) (q (w 0x42160c2c10021 0x4c00842ff8cee 0x5be0b780108027 0x42161c2c30021) (w 0x5b400843018a42 0x7b60f6801082db 0x420bfc17f0021 0x238c00840df81be))) (q (q (w 0xc1e3198010860b 0x4206ac0d50021 0x176400843099312 0xb2616480108617) (w 0x42072c0e503e1 0x1ac008415782ae 0x19e033801080d7 0x420bec17d0021)) (q (w 0x3a4008405d80ba 0x7c6567801081d3 0x42187c7330021 0x51c00843118936) (w 0xc765358010828f 0x42105c20b0021 0x2ec00840298052 0x460dc80108177)))) (q (q (q (w 0xd8c4fa84010885 0x74404c83850bca 0xa7c09d409981c2 0x6940cc80470bca) (w 0x4f407d816d003a 0x1e0a09dc79f031e 0x740ca82af008e 0x4ec09e80fb02da)) (q (w 0x1f2c0b24047801a 0x6e618181950d22 0x3bc104843f02ad 0xc0c2e681b9000a) (w 0x7409d813d04e6 0x7d4394413d81f6 0x95415b899282af 0x21406080df036a))) (q (q (w 0x71c460898502ae 0x6d206fc507003a 0xadc22282550182 0x19542f6869d010a) (w 0x71c06f85b90ac6 0x3ec09e8507003a 0x93a023c0470276 0x42c02340998132)) (q (w 0x494375404781f6 0xbdc09485f681bf 0x8a207dc04715ee 0x97401f41298f32) (w 0x7422a88dd00b2 0x3ec563403f951a 0x33c061809a81f7 0x4f625480368277))))) (q (q (q (q (w 0x4f41148005006d 0x11c2138638800b 0x3ec0238397000a 0xb7c0bc8128800b) (w 0x6ac146815504a6 0x3ec0238125000a 0x1607d804700e2 0x3ac147843904fd)) (q (w 0x11e00283970dd6 0x3ee024815d0385 0x51a023c04715ed 0x4f604582c10086) (w 0x65415583630235 0xa2c11b801f081a 0x3ac09e8273001a 0x46e3cf8005008e))) (q (q (w 0x1416f808b01f5 0x684167844281f7 0x6241ff8a2507da 0x10c0598179035a) (w 0x85c07d81290256 0x494045813d01c6 0x22e08d8047000a 0x1c13981990c19)) (q (w 0x12405c8027046e 0x4c15e81c300ce 0x14023811b0116 0x11e02984c48027) (w 0x22c009811b05dd 0x4e045811b0fd2 0x10407e8037124d 0x10600980050536)))) (q (q (q (w 0xdc05080430229 0x4fc57b82348093 0x39c07181430142 0xf40f840498092) (w 0xf60a382850086 0x1c401e82c30495 0x4c00280410092 0x4e0cc801c800b)) (q (w 0x2bda01ec3bd0b85 0xa1400e404181d6 0x6540ec879e8093 0x124002818f01be) (w 0x51c1f9804c80e3 0x12403882d9060a 0x1c418e404d8dd6 0x2ce157879e8117))) (q (q (w 0x22c09c81a702b2 0x1402680490312 0x1d4402404980e2 0x1c60b682c8809b) (w 0x22e09280130091 0x3bc07681230009 0x71206fc0490173 0x12411e82fb02ee)) (q (w 0x22c0b081650046 0x8e57b80df000a 0x30414b80b9007d 0x22c01180e90092) (w 0x73a011c79f000a 0x58c11f81811576 0x5fc0e980b2807f 0xfc0b18399024a))))))) (q (q (q (q (w 0x22e00280230093 0xfc04583930215 0x5da011c0050046 0x7fc08a81c1004e) (w 0x27412280710086 0x9e0118005024a 0x9c03382fb00b9 0x48a01fc0050046)) (q (w 0x7ec01f81a704ca 0x9e0118005004e 0x5040be80e905f9 0x9e0118005004e) (w 0x1404e81fb026d 0xfe01180e301ce 0x3a4091801303f5 0x39c071803f02fa))) (q (q (w 0x4e0118005004e 0x7e2013c0050092 0x8d416f82c302de 0x58c01381ab00ca) (w 0x1401180670026 0x9543bf8464800b 0x6ba009c0050306 0x9f426f84590206)) (q (w 0xdcc4918507158e 0x18400387bb048e 0x140e681dd0cf2 0x1401080130306) (w 0x67a003caf70dd6 0x250c4c040138a02 0x861cb800715ee 0x8843b082f114c9)))) (q (w 0x9541484023800a 0x250c01189090e8e 0x1c57b8005072e 0x230456340218042) (w 0x1c57b89430042 0x21872e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,23576673167860408946712586),(2,1589294),(3,69520392784295876556439667),(4,98967590600839),(5,14631493744),(6,14698537099),(7,1695927),(8,66196621489552000585752714),(9,71780766223753988202122283558002696226),(10,64987400675173820775186546),(11,15704932439),(13,1860211499386290207),(14,1917106),(15,14161666199),(16,581901338856913025078003654769),(17,569514684909141502115619282999),(18,1058472920454586482),(20,14429339760),(21,537330964634826493988304961671),(24,14698045552),(25,1277980),(26,127008090284239),(27,126456119214177),(28,581901642269121693334019063922),(30,113647513509919434832543798),(32,10671579251),(35,4464625524028685606937),(37,8670956116771941171247),(38,680074333749919775),(39,113260302032943),(40,819716709194915862),(41,12655011432797665943577),(43,71032730799068513089822834),(44,128657491476510),(45,35737886253082),(47,1950113618595274783),(49,116561924391106),(53,968361341395034226),(54,579392512081387005329606385686),(55,806175123316138006),(57,8671010164365583343730),(60,986407080079597715),(62,7464513553994379998260925821190178),(64,205065630154828),(65,986406528108871734),(67,212942008510136900825406062598),(68,1823976541990764550),(70,8486470661086244921458),(76,1053962723220758642),(77,3689767698990916796444),(79,1044962121572868231),(85,69823546725035202713952406),(86,977399330331181209),(87,571996912770751109220832911391),(90,69823399115041719041540143),(93,103366442541170),(94,1040430481513177223),(95,12215058489),(97,15089589791726120427526),(99,824258247879999602),(100,8486466127797655699521),(101,69823399115048315239088262),(103,224307083640908),(105,1098958582689349746),(106,106663366615197),(107,8486430099000099872833),(108,8671010165468786344050),(109,216060746432588),(110,968387730009702535),(112,14698127515),(113,10671579283),(114,1342132619454013450),(115,10671579275),(117,14698143899),(118,14698111123),(119,14698111115),(120,103913982795807),(121,113643491669308518165020748),(122,255045873156951779398740230154),(123,124259243548786),(124,129208119550066),(128,235860076011608),(130,1837523630058872861),(133,1917111),(134,128657491427352),(135,1035946124077326383),(137,15090724729618878947357),(140,100063142076473),(143,36574175471421784959795225),(144,8523413693780991590447),(145,1040438176349503622),(147,873792345753075846),(149,124804368777350),(151,222658688745556),(152,1058472920454709362),(153,14315123789751604543522),(154,120410349068445),(156,98968060395688),(157,2028471244416404459751661459693574),(161,1035928529408180358),(162,100617327837352),(165,15975330763532491046943),(169,10847144912192706764806),(180,299615948062335617408839131158),(181,13758709875),(182,15705063571),(184,544971292731105322),(186,7464223873909382567510261274869794),(188,15235260584),(189,3800466176182080233497),(192,127008761127078),(194,1342130966025822218),(195,7261870192064704909931283600498710),(197,100066161795102),(198,127247965455200005283831830),(200,15771984011),(201,14564303000),(202,873796743262683250),(203,127008760848519),(204,12013887643),(207,61146942257474661218891827075759939618),(210,94018043199622),(212,157236269932555),(213,12281856078),(219,968358042658750560),(221,1035928529676689455),(222,828762948294066311),(223,127008022642802),(228,12214730809),(229,794794079433583558814008270886),(230,12617924762),(233,12282388627),(234,12282388594),(235,115461137539186),(237,1058466321237434482),(238,819754100241612915),(239,576949881779781130929118003315),(243,968389382498361479),(244,8523413684433464639535),(245,11946770586),(246,15167807602),(247,127008022347799),(248,873798945037435014),(249,12684976283),(259,8670843511388966535282),(261,824253301218672775),(262,100615649935474),(263,986406530189901978),(265,986406526230118514),(273,8486430098999025975361),(274,120405785362544),(281,1058446528081911922),(282,100616455241842),(284,129207382007947),(285,120410080436338),(288,4464621031976145002552),(289,932353985121181743),(292,120409141100703),(294,87421577379904),(295,14698234013),(296,1053936882281472047),(299,101167352037490),(300,12618036865563303231567),(302,15705260247),(303,1585388572990373975),(304,15168086130),(305,124259511984242),(307,70729318477791022252343343),(308,1053940179675463727),(310,70729318477786623937232943),(311,99740549559798609098661898),(312,12027750056905220087814),(313,15705358563),(316,8670987644721400709314),(317,8486470661088258187311),(318,1585380325042389079),(320,1499248),(321,391843957598109727),(323,120960977100914),(324,120960977576075),(326,100616723710066),(332,100616656593031),(337,1053968771272007719),(339,129204562944139),(342,4464575972337149952047),(344,120960977617055),(345,8671010155020405497970),(346,8486331036853211119663),(348,120960977551519),(351,13208765039629923311654),(354,8080637785666051260531),(357,71032915266509249379713071),(360,15772434605),(361,1042382087290700146190479450150),(364,819748601005752435),(365,1035941171509780551),(366,963870386419859479),(370,120409141166239),(372,97860897333279),(373,100614911615090),(378,109413688991858),(383,1058466321237368946),(384,1017933376915955826),(385,120410953375858),(387,129204898603122),(388,120408470012063),(389,101167351783538),(390,711652308370792478),(391,120407194779790),(392,14698496157),(394,166037731794982),(397,1040455771018674311),(398,11611226266),(401,124259109585010),(402,927828389891866646),(409,7932924208287813410846),(411,103367622153040725921095702),(431,436899197472727065),(433,120410617389210),(437,544971292730974230),(453,29058392086),(457,129208120270962),(459,15436898419),(482,1916979),(487,1062978720179241074),(520,13872496542212319518776),(521,1675403390463148084),(524,711649014735487006),(529,134704066871402),(537,8486322012607902048303),(553,3449143),(554,15705260096),(559,968358042658750528),(560,3186983),(561,3186987),(562,64),(566,3547423),(567,113810125013131),(571,3318087),(577,3481903),(580,115462613713011),(584,8486321995012427210774),(587,129207314825355),(588,1042382087290659613793833115686),(596,13893034119),(597,13892771975),(598,80273610948720),(601,25841342078998),(612,118211392823431),(613,3449175),(617,176478126571608),(621,3514721),(622,1950159254032228399),(624,69521130654046725679284274),(627,3449191),(634,1360143716006092842),(639,1058472919313989746),(643,1753174),(647,544992735355478041),(651,157236001497113),(652,1017933926738837618),(655,35737819144217),(660,1040432681274515591),(667,819738702582046743),(677,124259244089458),(680,391843957598208031),(702,80273610948672),(712,1053962173465329862),(716,1022417731398590602),(719,7932924192900087103622),(730,69518842685763405895426071),(741,986407080079450226),(742,1099002568590942322),(766,124256962101362),(768,986406527370879090),(770,986407080079573106),(774,8338910223695174844530),(816,128657491869774),(825,833266547921461360),(829,13825409137),(833,7158160953350030549130),(835,3383583),(839,103915324973103),(840,986406525491798130),(844,126451421356128),(845,3449209),(846,12214599737),(851,544999333566095416),(858,292764765796057126),(860,3383599),(872,15435874401),(876,544999332492353592),(877,166033168457775),(878,3246919721736663646228),(885,1917043),(896,1585333595798208599),(900,544971292731129894),(902,35738154688534),(906,113647623771502378138214455),(908,3383607),(910,2398346976349900914710),(911,292764214899187734),(913,2810143),(918,117659958714422),(919,3514655),(931,35738154819622),(934,396364600662286358),(939,35737886253078),(940,25841073643542),(941,129206509478058),(942,3481969),(944,35737886384166),(956,11031603344631304355874),(958,128649974456375),(959,35738154819626),(963,292764765796057110),(966,121508719763608),(967,83567246254135),(975,206),(977,175929981149239),(979,13872496541113814548536),(982,118211393175753),(992,7932973748439779303562),(1000,391843407305424927),(1003,64987511369124872188936256),(1012,15705260128),(1016,129207314784410),(1026,252231819058208790),(1034,396364601467592726),(1039,13893189767),(1041,1288077325875011610),(1049,1058466873409683661),(1055,129207784521837),(1058,120960976576587),(1062,113652309244507547402813528),(1066,972895730301067417),(1070,127008761258150),(1071,157236001693727),(1074,1040450275608043655),(1084,1504258906229694538),(1085,1040450275608289415),(1098,129207784562827),(1117,824246703410585742),(1120,113261912268854),(1121,13825916982),(1122,1490998),(1133,932332544376094855),(1134,128657491673142),(1151,4464621029226359300152),(1156,1035927977906790439),(1158,1819518578539003956),(1159,222109201236019),(1160,1294366),(1166,292764215704494102),(1167,873796744135131270),(1185,1058470171944542378),(1190,127008760782983),(1196,1035927976296177703),(1198,35737886384170),(1203,129207784546474),(1204,113257281757248),(1205,13825351744),(1207,6510207040),(1209,12617969311018801094687),(1213,86869002543134),(1214,113260301787166),(1215,13825720350),(1216,1687616),(1217,925760),(1218,113260301656094),(1219,14362214489),(1235,1896150141418274872),(1236,391848905467682847),(1237,995415378779332754),(1276,14362542169),(1282,129207314800782),(1288,7158160946752088260742),(1294,129207314800775),(1307,7969822189045851299990),(1320,968375087236694151),(1328,100616455241785),(1329,806210858115325990),(1330,8486430115490425069607),(1336,113261912113209),(1340,25841342079002),(1343,15705260144),(1344,927841584031473721),(1350,15705260152),(1368,968390482211307670),(1371,8523328113839977939082),(1377,129206509101195),(1379,1884256),(1381,819738700904136727),(1386,7600716159789227188321),(1391,391848905400533017),(1394,69518843095641006141284440),(1403,1785971),(1406,8053989455),(1407,175934075502657),(1417,1035927977369919527)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577747 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x2bdc010803105b1 0xb82003c6eb000e 0xd1425e829304de 0x127c03a802f0036) (w 0x6e135875700b6 0x860ce877901c9 0x16ec2ba819f0b8d 0x60c4a18022804f)) (q (w 0x9ac24f86b90362 0x1433585f30442 0xafc2fc403f8cd2 0x17dc29380ad068a) (w 0x12616387ac8087 0x19d402481191501 0x18c021826b0442 0x139c24f8507041e))) (q (q (w 0x1ae403a8077010a 0x1fc40d987590902 0x1bac57b8005029e 0x155c0c587608087) (w 0xfc0218005029e 0xfe1cb8af70dd6 0x154062825b01e9 0x29e43bf84b30a7e)) (q (w 0x250c16381830622 0x9c3b040438b76 0x140446180430e8e 0x170c2dd81e100be) (w 0x2bdc00285ad004f 0x16fc2a984250dd6 0x1e0038397007e 0x69201fc1870671)))) (q (q (q (w 0x3bc0768943143a 0x19aa021caf7072e 0x10c33485f30046 0x11a424186db000e) (w 0x1c0608005020e 0x3b450e84188087 0x2bdc2b6897d01de 0xba2021c043000e)) (q (w 0xf441cb802703ba 0x16b40028af70b7e 0x10c2a98af701da 0x12a003c6eb000e) (w 0x2bdc4bf8027943a 0xf8a021c6eb000a 0x2aa024c2cd0322 0x269c233404b8fe2))) (q (q (w 0x219408384430692 0x5ac25680c103e6 0xfac1c182890fe2 0x2bdc29c80310156) (w 0x1760b580aa80ab 0x257417681830a62 0x1403a807700aa 0x17202ac75715ee)) (q (w 0x1d5c0c1853b00ea 0x1402a895d0a3e 0x664174405595ee 0x17657b87f102d6) (w 0xb40cd802102e9 0x1d409184b30e1a 0x2b4055886500f2 0x198c0a5850100ba))))) (q (q (q (q (w 0x87410d878f0b36 0xeac02a81c90442 0x8657b800507a2 0x14ac06080750095) (w 0x29c428f805b064a 0x1bac0218af70042 0x88457e4007800e 0x141c4d48a810392)) (q (w 0x1e4c08043000e 0x1bac002802715ed 0x612003c0070043 0x118423181530002) (w 0x5cc113819b0266 0x1d643ab870d0966 0x54c09681848003 0xbc044847908fa))) (q (q (w 0x9e4ae876100b6 0x1e01080071185 0x8611c84370091 0x29c43d81df013d) (w 0xb60e981f102ce 0xa0401682e912d5 0xb601080050a0e 0x86411585290a55)) (q (w 0x4ec02d402f8bce 0x9f4179802f0822 0x7c426f85150032 0x160430f82e900be) (w 0x18a41a680050bce 0x10e09a824e805f 0xbe1ae82ed005d 0x1fc10a8219004d)))) (q (q (q (w 0x400c816700ea 0x195432482e903e2 0x14017858b0bda 0x841d583d103fa) (w 0x16a000c007005a 0xfdc40a807514c2 0x13bc233869b109a 0x41406d81130186)) (q (w 0xeac13e837d06f6 0x19d42fb85950cba 0x19cc1ee831c804f 0x14e418d8215058a) (w 0x41c28b80750182 0x9c26f846d0212 0x19444c3801902ce 0xcbc0008031044a))) (q (q (w 0x10c0198021005a 0x64bf8af7000e 0x6c107804f0055 0x1d844ae80c1023a) (w 0x2944261821900b6 0x29c0ad829909ba 0x6e002810f0286 0x51400d82990445)) (q (w 0x2b1c168896b05d2 0x109c57b80210286 0x4087839707a2 0x1c1408007000a) (w 0x9e06486548037 0xb841f882bb107d 0x17c14a84c30a02 0x1a6432686490c5a)))))) (q (q (q (q (q (w 0xae002839705da 0x25447f82190379 0x18641118037069a 0xac311861d0c52) (w 0xae4c0839705a2 0x21e412c825f1089 0x52c26184d109be 0x19d431a89870cd2)) (q (w 0xac32e85950c4e 0x1c0028af71302 0x1bac4bf801b0002 0x42439183368003) (w 0x1c00780008037 0x1e09382d88003 0x3e184868f0399 0x7c244402b80d2))) (q (q (w 0xac244402d91b6 0x340038001000a 0xb43cf846515ee 0x402080010f3e) (w 0x840f8800e800f 0x1c3758001000a 0x1e7a007caf708ca 0x400780a111b6)) (q (w 0x12a43cf400f800e 0x3c07380e31422 0x9a2000c001000e 0x1e002800d123e) (w 0x148a007c295007d 0x201427085b902f6 0xe4c15081e88043 0x2a2015c001000a)))) (q (q (q (w 0xb61c9813101ee 0xbe4c080d7158d 0xb60008029005a 0xa40168025005d) (w 0xa4c3a6402d8002 0xe4c48881e9005f 0xc62838001000a 0x15b42e18b130505)) (q (w 0x2604219822305da 0xbc27f4033817e 0x984168800902be 0xcc1c989110062) (w 0xb428382dd13f2 0xc6a016c001000a 0x3e40f68123032e 0xa32017c0010726))) (q (q (w 0x257402d81830182 0x1400081ab12f6 0xad407880ba8063 0x140188219061a) (w 0x5ec33440318002 0x15b432885390c6a 0x6ac4c080310052 0x30410640318002)) (q (w 0x4084810700ea 0xb401780308067 0x1d7403e83ce805b 0x4740c1819b03ca) (w 0x1d64259870d08d2 0x141d580010212 0x14ac10f85b28063 0x217c0c68466807f))))) (q (q (q (q (w 0x448885ad0bf2 0x14d2020c9110eae 0x114c002821f001e 0x16fa007c4e70996) (w 0x3c2dc852302f6 0x20a007c10908ce 0x9740df81c7009a 0x12600080bf003a)) (q (w 0x1d5a025c3c51239 0xb402482dd017e 0x16d43b040499302 0x2fc00280490eae) (w 0x20c12e404d9302 0x1360168001009a 0x3c00b81c70041 0xa0a007c2dd0a0e))) (q (q (w 0x3c2d98a65007e 0x14024804d0a0e 0xa2007c981005a 0x3c2ae800112f6) (w 0x8416e804a8043 0x2604007851d0aa6 0x52412b400f805a 0x1413581b30432)) (q (w 0x120c343849f0002 0x3a010c03308d2 0x48a007c02d0216 0xb6039802501f2) (w 0x3ac18486830419 0x42019c00103aa 0x84c24b80a3034a 0x46075830300d6)))) (q (q (q (w 0x140e6868f03d5 0xb6000802c807f 0x193432a86990931 0x400285b912b2) (w 0xb4026c0d70093 0x4014826b0942 0x13e05f8981001e 0x45430681990071)) (q (w 0x48c4a68197061e 0x41c980f903da 0xb6c02386748073 0x88c17685c30a72) (w 0xe400284330002 0x13c2838981001e 0x1560f7804a809f 0x16e00085310b72))) (q (q (w 0xbb429580550b65 0xa4027898100b6 0x9ac250804d0002 0x2fc4c080010052) (w 0x15603d804a809b 0x16ca02ec5310b72 0x174176852b00aa 0x10c036854c80bb)) (q (w 0x14dc53f86750cba 0x1742e186510a72 0x2604027804d0a0e 0x180412a8248809b) (w 0x71c3e080750e3a 0x400e825d037e 0x4340e38ade809f 0x1e34088405d802e))))))) (q (q (q (q (q (q (w 0x68c01d82510572 0xcc18482e50466 0x754007800501d6 0xc52019c001009a) (w 0x56c24f820b0d72 0x167c11a826b0292 0x14052833304f6 0xc1c0ea82a701fe)) (q (w 0x110a01dc02f0002 0x7dc0eb83d91356 0x56c118820b02f2 0xdc11a82110376) (w 0xec18080270b32 0x141538307005e 0x1340ea8981001e 0x13408580330002))) (q (q (w 0x17e41a987a6801f 0x1dc1c58515017e 0x149c2d685f30bda 0x6ac16580278aae) (w 0x3c002800105be 0x128417b80488067 0xb7c0d58aff0596 0xcc00280010052)) (q (w 0xce000800f0052 0xa7442e80bd03d1 0x17f419182d104f2 0xb7c0d580050726) (w 0xaa415940378002 0x225416881950272 0x41c9803704c2 0x17e40a7811e806f)))) (q (q (q (w 0x149c2d685f70be6 0x53c3ab85688077 0x1c6434d803d0406 0xb74135849f0942) (w 0xcc28380bf0076 0x416f81ab000a 0x972019c00f006e 0xf62ab85ed015e)) (q (w 0xb9c14386910195 0xe341b985910486 0x9ac02d84a509b6 0x140908193007a) (w 0x2fc01a8349054a 0x400782df0356 0x6ac01340358066 0x9e000800f05be))) (q (q (w 0x1c6455880750401 0x127c0e380830606 0x9c135801d04ba 0x3c16f81ab017e) (w 0xd4139854b0002 0x9e00080330052 0x150c17c80e106c5 0x17ac029806d12e6)) (q (w 0x16b42f685f906be 0x6ac2ab85ef0a4e 0x1bc00b403585be 0x16e40b485c6802f) (w 0x42dd85230b86 0x5c025851c807b 0x141c4fc8035007a 0x9c05f803305ba))))) (q (q (q (q (w 0x400782df0356 0x6ac05a8004802f 0x3c000801705be 0x115404c8542804f) (w 0x9c2838acb00da 0x6ac46280370bda 0x17bc000800f05be 0x141a013c5f90a4e)) (q (w 0xdc013804f00aa 0x6ac00b88c5017e 0xce000800f05be 0x634133807511b5) (w 0x5b425080eb001a 0xcc29d826b021a 0x6ac46280bf000a 0x5c01b800105be))) (q (q (w 0x99a013c027001e 0x14075800d11b6 0x1ac5618ae48067 0x13242f6824d06a6) (w 0x5c002803b0a0e 0x149c00082df0356 0xd600780270bf2 0x3ac00680dd0329)) (q (w 0x141c0008455003a 0xb7c0d580170076 0x140138001001e 0x24243b04035806a) (w 0xd4c47f86d08077 0xb4a01dc0050076 0xec29d8535029e 0x2c1358ac70942)))) (q (q (q (w 0x9c00b80050022 0x416f81ab017e 0x1c7a005c00f006a 0x11dc13840119212) (w 0x1b6418b890f029a 0x143c36e891d0e3e 0x14c19a835100f6 0x1ec0088351008e)) (q (w 0x6ac01380bf000a 0xd4000800f05be 0x104c16b80808023 0x1c241a586a703c6) (w 0x53c12088ff0792 0x14cc29d85390a6a 0x1400585070022 0xb7c0d580bf004e))) (q (q (w 0x231401a8001001e 0x400782df0356 0x3406e826c8017 0x4002825d01d6) (w 0x27e408084328023 0x7c10082b10926 0x1740e3803300ea 0x44283801d02da)) (q (w 0x9c05f8017000a 0x400782df0356 0x9b2008c00b006a 0x3ac00680330956) (w 0x6ac00288dd02da 0x2c008800105be 0x250a005c00f002e 0x8ec022812b024e)))))) (q (q (q (q (q (w 0x3e00082c7140a 0x146401284970329 0x4600083930606 0x1d6200bcad5036d) (w 0x1f4200fc56312b2 0x9e002856d1626 0x2c30285cb002d 0x5e0008303092e)) (q (w 0x25a43ab82210921 0x141c0028085003e 0x15c41a688fe803f 0x62c2b185690ada) (w 0x6c2f940358aae 0x28da00dc5e70bf2 0x240cb815f0302 0x98c16882610246))) (q (q (w 0xe4c00880d901f2 0x46021800b0002 0x5c05683831065 0x41818029011a) (w 0x7c01340178016 0x141c46180350a0e 0x34a008c011002e 0x3411d8423103e)) (q (w 0xf440008011058e 0xa6411680088023 0xc1c01781430616 0x76c17f800b0002) (w 0x25a2008c0010022 0x5e2f685f7006e 0x48c031819112cd 0x9407b854b0056)))) (q (q (q (w 0xc200fc0010726 0x244404280410442 0x5c461801f0a0e 0x2140204017806e) (w 0x141c00b85c30392 0x1200bc911003e 0x961b5801f8922 0xa011c0230cf5)) (q (w 0x139c39783b50352 0x191c27a8481090a 0xb7c335859b1212 0xe3c3ad818302e2) (w 0x1d40118057002a 0x440058001004a 0xe0028983002e 0x2141b58085003d))) (q (q (w 0x5c0018507003f 0x4c38640039306 0x141e8814b0eae 0x4e2e385bb0aea) (w 0x3341d88151010d 0x52c53c84ed01a2 0x60c00580b1000a 0x15c00a838f0eb6)) (q (w 0x15d40058001065e 0x8e03a85bf0b76 0x1454380837501e5 0x1cb4179814b09be) (w 0x230400980230a0e 0x16dc2df85c70792 0xc2ba85bb0b72 0x1400880011306))))) (q (q (q (q (w 0xf240e54003802e 0x15a42b8826b029e 0xc2ab85530316 0xe00280170002) (w 0x72458982830a0d 0x42b680290b86 0xe00b8003000a 0x6ac16f80211301)) (q (w 0x6ac16f897f0002 0x5d2001c0010006 0x86c0cd83d50a02 0x154438684b300be) (w 0x345384011810a 0x25c1768787032a 0x401481bf00ea 0x42009c1c70016))) (q (q (w 0x1df411086630b36 0x21400e81c70f0e 0x21400283ab00a2 0x4600e80130a0e) (w 0x1d404281bf0a0d 0x71c008869d0f0e 0x462328001003a 0x141c0e380850f0d)) (q (w 0x2a3412e801d0442 0xc00884650027 0x117c3eb4011918a 0x17b44b785e7001a) (w 0x5e00083030016 0xbb45388a650d69 0x1a743534021800a 0xa401086990caa)))) (q (q (q (w 0x5c0e385cd081e 0x9cc00080f70a32 0x65200bc0110006 0x146400b800d03ce) (w 0x9cc00580010606 0x208a00bc0030022 0x26c067872f0186 0x6418982d50926)) (q (w 0x15f44b98701040a 0x3426884df038e 0x53c1c5801d02da 0x17e42f9801b069a) (w 0x142bd85ef0bda 0x141c00f808506ba 0x23140088003002e 0x4400184548023))) (q (q (w 0x237400880030026 0x1e1a008c0110006 0x154c00081bf00ea 0x1a6c38a83c28027) (w 0x9ac35a84a10292 0x261400684190552 0x71c2a980130a0e 0x4c15685688027)) (q (w 0x1400e816d038e 0x62c2ab80030aa6 0x442b180590ae2 0xc08540118006) (w 0x23c46d40038022 0xdc01680388023 0x23c00340138006 0x2c075879f0066)))))))) (q (q (q (q (w 0x1e009816d0006 0x1d4330846f156d 0x29fc110878705da 0x5b43f488dd151a) (w 0x1194003801d038e 0x9b2003c0130006 0x14075800d0022 0x352006c00b0002)) (q (w 0xfa008c00b022e 0x644103812b01c6 0x15c26480150eb6 0x4e00580010126) (w 0xc640f1812f1219 0x256435388ff0d6a 0x195434e86990c9a 0x417b86490b72))) (q (q (w 0x56003800508ca 0x15341bc84d30f45 0x170c32889870cea 0x2b0c00780150c86) (w 0x443cf84650026 0x298c46e400f8006 0x119400e8a8d0546 0xc007879f001a)) (q (w 0x9ca002c007000a 0x2dc42a8301060e 0xbac17a81671176 0x38c1178a110012) (w 0x84406380e701d6 0x7540488235041a 0x2c0008003000a 0x2001c2750003)))) (w 0xc171400184ee 0x10f3e 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.H4 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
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
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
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
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h6 h7 h8 h16 h24 h59 h61 h95 h126 h128 h136
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u136 := negOk (f:=f) (i:=136) (fun eq => h136 ((endpointIff z 7 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u4 := (R (R (R (R u8 (R (R Z374 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u40 := (R (R (R (R u8 (R (R Z377 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u36 := (R u40 (R u34 (R u4 Z1812 4) 34) 40)
  have u104 := (R u40 Z2011 40)
  have u125 := (R u61 Z3124 61)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u124 := (R u128 (R u127 (R u126 Z3291 126) 127) 128)
  have u120 := (R u128 (R u127 (R u126 Z3292 126) 127) 128)
  have u112 := (R u128 (R u127 (R u126 Z3293 126) 127) 128)
  have u96 := (R u128 (R u127 (R u126 Z3294 126) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u68 := (R u4 Z141 4)
  have good : Claims4 f s2577747 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z1364 u31 31) u59 59),Z2948,Z4084⟩,⟨Z529,(R u98 Z1731 98),Z3539,Z529⟩,⟨(R (R (R Z745 u7 7) u16 16) u31 31),Z2096,Z3832,(R (R (R Z745 u7 7) u16 16) u31 31)⟩,⟨(R u82 Z1011 82),(R u126 Z2361 126),Z3993,(R u82 Z1011 82)⟩⟩,⟨⟨(R u65 Z126 65),Z1401,(R (R Z3096 u59 59) u64 64),Z4107⟩,⟨Z555,Z1780,Z3616,Z555⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z2148 98),Z3922,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u82 Z1103 82),(R u34 (R u18 Z2561 18) 34),Z4023,(R u82 Z1103 82)⟩⟩,⟨⟨Z342,(R Z1468 u31 31),(R u126 Z3223 126),Z4128⟩,⟨Z618,Z1881,Z3686,Z618⟩,⟨(R u82 Z910 82),(R (R Z2217 u111 111) u123 123),Z3945,(R u82 Z910 82)⟩,⟨(R (R Z1180 u95 95) u119 119),(R Z2644 u123 123),Z4045,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z446 65),(R u126 Z1536 126),Z3437,Z4148⟩,⟨Z654,(R (R (R Z1984 u7 7) u47 47) u55 55),Z3773,Z654⟩,⟨Z960,(R u61 Z2286 61),Z3971,Z960⟩,⟨Z1288,(R (R Z2748 u119 119) u125 125),(R Z4063 u124 124),Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1375,(R (R Z2961 u123 123) u125 125),Z4090⟩,⟨Z539,(R u98 Z1737 98),Z3559,Z539⟩,⟨(R (R (R (R Z749 u7 7) u16 16) u31 31) u47 47),Z2109,Z3854,(R (R (R (R Z749 u7 7) u16 16) u31 31) u47 47)⟩,⟨Z1053,(R u126 Z2375 126),Z3998,Z1053⟩⟩,⟨⟨(R u65 Z130 65),Z1412,(R u63 (R u61 Z3137 61) 63),(R Z4112 u124 124)⟩,⟨Z559,Z1791,Z3620,Z559⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z2158 98),Z3927,(R u82 (R u65 Z864 65) 82)⟩,⟨(R u82 Z1115 82),(R u98 (R u82 Z2587 82) 98),(R Z4032 u124 124),(R u82 Z1115 82)⟩⟩,⟨⟨Z346,Z1490,Z3319,(R Z4133 u112 112)⟩,⟨Z622,Z1893,Z3716,Z622⟩,⟨Z917,Z2223,(R Z3952 u112 112),Z917⟩,⟨Z1260,Z2652,(R Z4050 u96 96),Z1260⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),Z3464,(R Z4154 u120 120)⟩,⟨Z659,(R (R Z2010 u111 111) u119 119),Z3789,Z659⟩,⟨Z964,Z2320,Z3975,Z964⟩,⟨(R u18 Z1308 18),(R Z2778 u62 62),(R Z4068 u96 96),(R u18 Z1308 18)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z1390 u95 95) u123 123),Z2968,(R Z4095 u120 120)⟩,⟨Z544,(R u98 (R Z1745 u66 66) 98),Z3577,Z544⟩,⟨(R (R Z774 u95 95) u111 111),Z2116,Z3862,(R (R Z774 u95 95) u111 111)⟩,⟨Z1064,Z2513,Z4006,Z1064⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1446 u96 96) u124 124),(R u128 (R u126 Z3214 126) 128),Z4118⟩,⟨Z565,Z1796,Z3637,Z565⟩,⟨(R u18 Z894 18),Z2179,(R Z3931 u112 112),(R u18 Z894 18)⟩,⟨(R (R (R (R Z1153 u7 7) u24 24) u31 31) u55 55),(R (R Z2616 u55 55) u59 59),Z4037,(R (R (R (R Z1153 u7 7) u24 24) u31 31) u55 55)⟩⟩,⟨⟨(R Z351 u72 72),(R Z1498 u125 125),Z3328,(R (R Z4137 u112 112) u120 120)⟩,⟨Z633,Z1901,Z3724,Z633⟩,⟨Z936,Z2233,Z3962,Z936⟩,⟨Z1268,Z2700,Z4054,Z1268⟩⟩,⟨⟨(R Z510 u66 66),(R u34 (R u1 Z1668 1) 34),Z3491,(R Z4160 u124 124)⟩,⟨Z665,(R u40 (R u8 Z2021 8) 40),Z3799,Z665⟩,⟨Z970,(R (R Z2328 u111 111) u125 125),(R Z3979 u124 124),Z970⟩,⟨(R u82 Z1323 82),(R (R (R Z2881 u24 24) u55 55) u64 64),(R Z4072 u96 96),(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨Z88,Z1394,(R Z3015 u124 124),Z4103⟩,⟨Z548,(R Z1769 u36 36),Z3593,Z548⟩,⟨(R (R (R Z827 u72 72) u96 96) u112 112),(R u34 Z2131 34),Z3868,(R (R (R Z827 u72 72) u96 96) u112 112)⟩,⟨Z1072,Z2539,Z4012,Z1072⟩⟩,⟨⟨(R u65 Z238 65),(R u61 Z1457 61),(R u128 (R u126 Z3218 126) 128),(R Z4124 u112 112)⟩,⟨(R Z612 u68 68),(R (R Z1850 u68 68) u104 104),Z3644,(R Z612 u68 68)⟩,⟨(R u82 Z903 82),(R (R Z2196 u47 47) u59 59),(R Z3936 u120 120),(R u82 Z903 82)⟩,⟨Z1161,Z2624,(R Z4041 u112 112),Z1161⟩⟩,⟨⟨(R u1 Z421 1),Z1512,Z3339,Z4143⟩,⟨Z650,(R u98 Z1936 98),Z3760,Z650⟩,⟨Z950,(R (R Z2270 u112 112) u124 124),Z3967,Z950⟩,⟨Z1280,Z2733,Z4058,Z1280⟩⟩,⟨⟨Z519,(R u98 (R u65 Z1694 65) 98),Z3505,Z519⟩,⟨Z690,Z2064,Z3826,Z690⟩,⟨(R u82 Z998 82),Z2333,Z3986,(R u82 Z998 82)⟩,⟨(R u82 Z1331 82),(R u61 Z2919 61),(R (R Z4077 u96 96) u124 124),(R u82 Z1331 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z1366 u31 31) u59 59),Z2958,(R Z4085 u112 112)⟩,⟨Z530,(R u98 Z1732 98),Z3540,Z530⟩,⟨(R (R (R Z746 u7 7) u16 16) u47 47),Z2102,Z3847,(R (R (R Z746 u7 7) u16 16) u47 47)⟩,⟨Z1023,(R u126 Z2363 126),Z3994,Z1023⟩⟩,⟨⟨(R u65 Z127 65),Z1403,(R Z3097 u64 64),Z4108⟩,⟨Z556,Z1781,Z3617,Z556⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z2151 98),Z3923,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u82 Z1107 82),(R u98 (R u82 Z2577 82) 98),(R Z4025 u112 112),(R u82 Z1107 82)⟩⟩,⟨⟨Z343,Z1478,(R u126 (R Z3228 u125 125) 126),(R Z4129 u120 120)⟩,⟨Z619,Z1886,Z3688,Z619⟩,⟨(R u82 Z912 82),(R (R Z2219 u111 111) u123 123),(R Z3946 u96 96),(R u82 Z912 82)⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2645 u119 119) u123 123),(R Z4046 u120 120),(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z1627 u16 16) u24 24) u31 31),Z3439,(R Z4149 u124 124)⟩,⟨Z656,(R (R (R Z2005 u104 104) u111 111) u119 119),Z3774,Z656⟩,⟨Z961,(R u61 Z2295 61),(R Z3972 u112 112),Z961⟩,⟨(R u18 Z1297 18),(R (R Z2750 u119 119) u125 125),(R Z4065 u96 96),(R u18 Z1297 18)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1381,(R Z2963 u125 125),Z4092⟩,⟨Z541,(R u98 Z1739 98),Z3561,Z541⟩,⟨Z752,Z2112,Z3858,Z752⟩,⟨Z1057,(R Z2377 u112 112),(R Z3999 u112 112),Z1057⟩⟩,⟨⟨(R Z139 u68 68),Z1413,(R u63 (R u61 Z3138 61) 63),Z4114⟩,⟨Z560,Z1792,Z3632,Z560⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z2160 98),Z3928,(R u82 (R u65 Z866 65) 82)⟩,⟨(R u82 Z1120 82),Z2594,Z4034,(R u82 Z1120 82)⟩⟩,⟨⟨(R Z347 u72 72),(R (R Z1495 u95 95) u125 125),Z3324,(R Z4134 u112 112)⟩,⟨Z630,Z1894,Z3719,Z630⟩,⟨Z924,Z2226,Z3956,Z924⟩,⟨Z1262,(R Z2670 u36 36),Z4051,Z1262⟩⟩,⟨⟨Z455,(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),Z3465,(R Z4156 u124 124)⟩,⟨Z660,(R u40 Z2014 40),Z3791,Z660⟩,⟨Z966,(R (R Z2323 u111 111) u125 125),Z3976,Z966⟩,⟨(R u82 Z1316 82),(R u126 Z2787 126),(R Z4069 u96 96),(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1391 u123 123),(R Z2990 u62 62),(R Z4096 u120 120)⟩,⟨Z545,Z1746,Z3578,Z545⟩,⟨(R (R Z775 u95 95) u111 111),(R u34 Z2122 34),Z3863,(R (R Z775 u95 95) u111 111)⟩,⟨Z1065,Z2525,Z4008,Z1065⟩⟩,⟨⟨(R u65 Z232 65),Z1447,(R u128 (R u126 Z3215 126) 128),Z4119⟩,⟨(R Z588 u16 16),(R u98 Z1827 98),Z3639,(R Z588 u16 16)⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z2191 u47 47) u59 59),Z3932,(R u18 (R Z900 u2 2) 18)⟩,⟨(R (R (R (R Z1154 u7 7) u24 24) u31 31) u55 55),(R (R Z2619 u55 55) u59 59),Z4038,(R (R (R (R Z1154 u7 7) u24 24) u31 31) u55 55)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z1499 u95 95) u125 125),Z3333,(R Z4138 u112 112)⟩,⟨Z634,Z1903,Z3745,Z634⟩,⟨Z941,Z2242,Z3964,Z941⟩,⟨Z1273,(R u61 Z2705 61),Z4055,Z1273⟩⟩,⟨⟨(R Z511 u66 66),(R u34 (R u1 Z1669 1) 34),Z3493,(R Z4162 u120 120)⟩,⟨Z666,(R u40 Z2025 40),Z3800,Z666⟩,⟨(R u18 Z972 18),Z2329,Z3982,(R u18 Z972 18)⟩,⟨(R u82 Z1325 82),Z2912,(R Z4073 u96 96),(R u82 Z1325 82)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1395,(R (R Z3092 u59 59) u64 64),Z4104⟩,⟨Z550,Z1777,Z3594,Z550⟩,⟨(R (R (R Z829 u72 72) u96 96) u112 112),(R u34 Z2134 34),Z3881,(R (R (R Z829 u72 72) u96 96) u112 112)⟩,⟨(R u18 Z1081 18),Z2541,(R Z4013 u124 124),(R u18 Z1081 18)⟩⟩,⟨⟨(R u65 Z239 65),(R u61 Z1465 61),(R u128 (R u126 Z3219 126) 128),Z4125⟩,⟨(R Z613 u68 68),Z1852,Z3649,(R Z613 u68 68)⟩,⟨(R u82 Z906 82),Z2198,(R Z3938 u124 124),(R u82 Z906 82)⟩,⟨(R Z1176 u95 95),Z2636,Z4042,(R Z1176 u95 95)⟩⟩,⟨⟨(R u1 Z426 1),Z1514,Z3341,Z4144⟩,⟨Z651,(R u98 Z1937 98),Z3762,Z651⟩,⟨Z951,(R (R Z2275 u112 112) u124 124),Z3968,Z951⟩,⟨Z1282,Z2736,Z4059,Z1282⟩⟩,⟨⟨Z522,(R u98 (R u65 Z1695 65) 98),Z3517,Z522⟩,⟨Z709,Z2089,Z3828,Z709⟩,⟨(R u82 Z1000 82),Z2342,(R Z3987 u96 96),(R u82 Z1000 82)⟩,⟨(R u82 Z1332 82),Z2932,Z4080,(R u82 Z1332 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1367 u31 31) u59 59),(R (R Z2959 u123 123) u125 125),(R Z4086 u112 112)⟩,⟨Z531,(R u98 Z1735 98),Z3542,Z531⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),Z2103,Z3848,(R (R (R Z747 u16 16) u31 31) u47 47)⟩,⟨Z1048,(R u126 Z2365 126),Z3996,Z1048⟩⟩,⟨⟨(R u65 Z128 65),Z1404,(R u63 (R u61 Z3135 61) 63),Z4109⟩,⟨Z557,Z1789,Z3618,Z557⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z2154 98),Z3924,(R u82 (R u65 Z859 65) 82)⟩,⟨(R u82 Z1109 82),(R u98 (R u82 Z2583 82) 98),Z4028,(R u82 Z1109 82)⟩⟩,⟨⟨Z344,Z1479,Z3317,Z4130⟩,⟨Z620,Z1887,Z3697,Z620⟩,⟨(R u82 Z914 82),(R (R Z2221 u111 111) u123 123),Z3949,(R u82 Z914 82)⟩,⟨(R (R (R Z1234 u72 72) u96 96) u120 120),(R (R Z2646 u119 119) u123 123),Z4047,(R (R (R Z1234 u72 72) u96 96) u120 120)⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R Z1628 u24 24) u31 31) u64 64),Z3460,(R Z4150 u124 124)⟩,⟨Z657,(R (R (R Z2008 u104 104) u111 111) u119 119),Z3784,Z657⟩,⟨Z962,Z2309,Z3973,Z962⟩,⟨(R u18 Z1299 18),(R (R Z2752 u119 119) u125 125),(R Z4066 u96 96),(R u18 Z1299 18)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z1388 u95 95),(R (R Z2964 u123 123) u125 125),Z4093⟩,⟨Z542,(R u98 Z1740 98),Z3572,Z542⟩,⟨Z755,Z2114,Z3860,Z755⟩,⟨Z1058,(R (R (R Z2458 u16 16) u47 47) u64 64),(R Z4000 u112 112),Z1058⟩⟩,⟨⟨Z194,Z1423,(R u63 (R u61 Z3139 61) 63),(R Z4115 u112 112)⟩,⟨Z562,Z1794,Z3633,Z562⟩,⟨(R u18 Z890 18),(R u98 Z2161 98),Z3929,(R u18 Z890 18)⟩,⟨Z1129,Z2604,(R Z4035 u96 96),Z1129⟩⟩,⟨⟨(R Z348 u72 72),(R (R Z1496 u95 95) u125 125),Z3325,(R Z4135 u112 112)⟩,⟨Z631,Z1898,Z3721,Z631⟩,⟨Z934,Z2229,(R Z3957 u120 120),Z934⟩,⟨Z1265,(R Z2671 u36 36),Z4052,Z1265⟩⟩,⟨⟨Z471,(R u34 (R u1 Z1663 1) 34),Z3467,(R Z4158 u120 120)⟩,⟨Z663,(R u40 Z2019 40),Z3792,Z663⟩,⟨Z967,(R (R Z2325 u111 111) u125 125),(R Z3977 u120 120),Z967⟩,⟨(R u82 Z1319 82),(R u126 Z2788 126),(R (R Z4070 u96 96) u112 112),(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1392 u95 95) u123 123),(R u126 Z2997 126),Z4098⟩,⟨Z546,Z1763,Z3579,Z546⟩,⟨(R (R Z776 u95 95) u111 111),(R u34 Z2125 34),Z3864,(R (R Z776 u95 95) u111 111)⟩,⟨Z1069,Z2537,(R Z4009 u120 120),Z1069⟩⟩,⟨⟨(R u65 Z233 65),(R u61 Z1454 61),(R u128 (R u126 Z3216 126) 128),(R Z4120 u120 120)⟩,⟨Z604,(R u98 Z1828 98),Z3641,Z604⟩,⟨(R u82 Z901 82),(R (R Z2193 u47 47) u59 59),Z3934,(R u82 Z901 82)⟩,⟨(R (R (R Z1155 u7 7) u31 31) u55 55),(R (R Z2620 u55 55) u59 59),Z4039,(R (R (R Z1155 u7 7) u31 31) u55 55)⟩⟩,⟨⟨(R u1 Z417 1),Z1500,Z3335,(R (R Z4139 u112 112) u124 124)⟩,⟨Z647,(R u40 (R u34 Z1916 34) 40),Z3756,Z647⟩,⟨Z948,Z2253,Z3965,Z948⟩,⟨Z1274,(R u61 Z2709 61),(R Z4056 u112 112),Z1274⟩⟩,⟨⟨Z512,(R u98 (R u65 Z1689 65) 98),Z3496,(R (R Z4163 u120 120) u124 124)⟩,⟨Z671,(R u40 (R u8 Z2027 8) 40),Z3813,Z671⟩,⟨(R u18 Z985 18),Z2330,Z3983,(R u18 Z985 18)⟩,⟨(R u82 Z1328 82),(R u61 Z2917 61),(R Z4074 u96 96),(R u82 Z1328 82)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1399,(R (R Z3093 u59 59) u64 64),(R Z4105 u112 112)⟩,⟨Z551,Z1778,Z3613,Z551⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z2137 34),Z3919,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u18 Z1083 18),(R u34 (R u18 Z2551 18) 34),(R Z4014 u124 124),(R u18 Z1083 18)⟩⟩,⟨⟨Z340,(R u61 Z1466 61),(R u126 Z3220 126),Z4126⟩,⟨(R Z615 u68 68),Z1877,Z3670,(R Z615 u68 68)⟩,⟨(R u82 Z907 82),Z2200,Z3940,(R u82 Z907 82)⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2641 u119 119) u123 123),Z4043,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z440 65),(R u126 Z1533 126),Z3424,(R Z4145 u120 120)⟩,⟨Z652,(R u98 Z1948 98),Z3763,Z652⟩,⟨Z952,Z2276,Z3969,Z952⟩,⟨Z1285,Z2745,Z4060,Z1285⟩⟩,⟨⟨Z524,(R (R u34 (R Z1729 u2 2) 34) u36 36),Z3524,Z524⟩,⟨Z713,Z2091,Z3829,Z713⟩,⟨(R u82 Z1007 82),Z2344,(R Z3988 u96 96),(R u82 Z1007 82)⟩,⟨Z1341,Z2946,Z4082,Z1341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1370,(R (R Z2960 u123 123) u125 125),Z4088⟩,⟨Z536,(R u98 Z1736 98),Z3543,Z536⟩,⟨(R (R (R (R Z748 u7 7) u16 16) u31 31) u47 47),Z2106,Z3849,(R (R (R (R Z748 u7 7) u16 16) u31 31) u47 47)⟩,⟨Z1051,(R u126 Z2374 126),Z3997,Z1051⟩⟩,⟨⟨(R u65 Z129 65),Z1407,(R u63 (R u61 Z3136 61) 63),(R Z4110 u120 120)⟩,⟨Z558,Z1790,Z3619,Z558⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z2157 98),(R Z3925 u96 96),(R u82 (R u65 Z862 65) 82)⟩,⟨(R u82 Z1113 82),(R u98 (R u82 Z2586 82) 98),(R Z4030 u120 120),(R u82 Z1113 82)⟩⟩,⟨⟨Z345,Z1481,Z3318,(R Z4131 u124 124)⟩,⟨Z621,Z1892,Z3703,Z621⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z2222 u111 111) u123 123),Z3951,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1235,Z2647,(R Z4048 u124 124),Z1235⟩⟩,⟨⟨(R u65 Z450 65),(R (R (R Z1629 u16 16) u31 31) u64 64),Z3463,Z4153⟩,⟨Z658,(R (R (R Z2009 u104 104) u111 111) u119 119),Z3787,Z658⟩,⟨Z963,Z2311,Z3974,Z963⟩,⟨(R u18 Z1303 18),Z2753,(R Z4067 u96 96),(R u18 Z1303 18)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z1389 u95 95) u123 123),Z2965,Z4094⟩,⟨Z543,(R u98 Z1742 98),Z3575,Z543⟩,⟨(R (R Z773 u95 95) u111 111),Z2115,Z3861,(R (R Z773 u95 95) u111 111)⟩,⟨Z1063,Z2488,Z4002,Z1063⟩⟩,⟨⟨(R u1 Z211 1),Z1428,(R u63 (R u61 Z3140 61) 63),Z4117⟩,⟨Z564,Z1795,Z3635,Z564⟩,⟨(R u18 Z891 18),Z2170,Z3930,(R u18 Z891 18)⟩,⟨(R (R (R Z1151 u24 24) u31 31) u55 55),(R (R Z2615 u55 55) u59 59),Z4036,(R (R (R Z1151 u24 24) u31 31) u55 55)⟩⟩,⟨⟨(R Z350 u72 72),(R (R Z1497 u95 95) u125 125),Z3327,(R Z4136 u112 112)⟩,⟨Z632,Z1900,Z3722,Z632⟩,⟨Z935,Z2230,(R Z3959 u124 124),Z935⟩,⟨Z1267,(R (R Z2699 u120 120) u124 124),Z4053,Z1267⟩⟩,⟨⟨Z472,(R u34 (R u1 Z1666 1) 34),Z3488,Z4159⟩,⟨Z664,(R u40 (R u8 Z2020 8) 40),Z3794,Z664⟩,⟨Z969,(R (R Z2326 u111 111) u125 125),Z3978,Z969⟩,⟨(R u82 Z1322 82),(R Z2802 u120 120),(R Z4071 u96 96),(R u82 Z1322 82)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R (R Z1393 u95 95) u123 123),(R u126 Z2998 126),(R Z4100 u124 124)⟩,⟨Z547,(R Z1768 u36 36),Z3589,Z547⟩,⟨Z804,(R u34 Z2126 34),Z3866,Z804⟩,⟨Z1070,Z2538,(R Z4010 u120 120),Z1070⟩⟩,⟨⟨(R u65 Z237 65),(R u61 Z1456 61),(R u128 (R u126 Z3217 126) 128),(R Z4122 u124 124)⟩,⟨Z610,(R u98 Z1839 98),Z3642,Z610⟩,⟨(R u82 Z902 82),(R (R Z2195 u47 47) u59 59),Z3935,(R u82 Z902 82)⟩,⟨Z1156,Z2623,Z4040,Z1156⟩⟩,⟨⟨(R u1 Z420 1),Z1503,Z3337,Z4142⟩,⟨Z648,(R u40 (R u34 Z1917 34) 40),Z3758,Z648⟩,⟨Z949,Z2258,(R Z3966 u96 96),Z949⟩,⟨Z1277,Z2732,Z4057,Z1277⟩⟩,⟨⟨Z518,(R u98 (R u65 Z1692 65) 98),Z3498,Z518⟩,⟨Z677,(R u40 (R u8 Z2031 8) 40),Z3823,Z677⟩,⟨(R u82 Z997 82),Z2331,Z3984,(R u82 Z997 82)⟩,⟨(R u82 Z1329 82),(R u61 Z2918 61),(R (R Z4075 u96 96) u120 120),(R u82 Z1329 82)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1400,(R (R Z3094 u59 59) u64 64),Z4106⟩,⟨Z554,Z1779,Z3614,Z554⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z2145 98),Z3921,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u18 Z1094 18),(R u34 (R u18 Z2557 18) 34),Z4021,(R u18 Z1094 18)⟩⟩,⟨⟨Z341,(R u61 Z1467 61),(R u126 Z3222 126),Z4127⟩,⟨(R Z616 u68 68),Z1880,Z3684,(R Z616 u68 68)⟩,⟨(R u82 Z909 82),Z2211,Z3944,(R u82 Z909 82)⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2642 u119 119) u123 123),Z4044,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z443 65),(R u126 Z1535 126),Z3434,(R Z4146 u120 120)⟩,⟨Z653,Z1958,Z3764,Z653⟩,⟨Z953,(R u61 Z2282 61),Z3970,Z953⟩,⟨Z1286,(R (R Z2747 u119 119) u125 125),(R Z4061 u120 120),Z1286⟩⟩,⟨⟨Z525,(R u98 Z1730 98),Z3536,Z525⟩,⟨Z724,Z2093,Z3830,Z724⟩,⟨(R u82 Z1009 82),(R Z2354 u62 62),Z3992,(R u82 Z1009 82)⟩,⟨(R (R Z1363 u31 31) u59 59),Z2947,Z4083,(R (R Z1363 u31 31) u59 59)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
