import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s2568945 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 131953073193006) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 11879653543) (lf 15638143177) (lf 16712016057)) (node (node (lf 81605370723237347941498886) (lf 15369683030) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 62126769446959) (lf 14832804051) (lf 3408183)) (node (lf 963853893275631750) (lf 101717107957911) (lf 53332555800609) (lf 3506547)) (node (lf 35736342749201) (lf 35738221912093) (lf 139104127639725) (lf 10469769244))) (node (node (node (lf 4765048839) (lf 136351656640566) (lf 4765048839) (lf 4765048839)) (lf 129204227498123) (lf 14027432139) (lf 2072825)) (node (node (lf 7674566190327676371080) (lf 15436914790) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 132503030833297) (lf 118761685926038) (lf 3522881)) (node (lf 7969822190145161576596) (lf 66524279136281) (lf 958565) (lf 3506557)) (node (lf 105563922071704) (lf 9298023808193998979228) (lf 13503521123394619293742) (lf 14362001438))) (node (node (node (lf 900812294652502150) (lf 12885540928) (lf 900812294652502150) (lf 900812294652502150)) (lf 7315234829) (lf 62128917192783) (lf 3383707)) (node (node (lf 12013707411) (lf 131957099724906) (lf 12013707411) (lf 12013707411)) (lf 133602810945683) (lf 136903762043093) (lf 3359063)) (node (lf 12550627467) (lf 136901614280857) (lf 127558852821158) (lf 128652524994576)) (node (lf 1417385) (lf 630857) (lf 1666395641519816786) (lf 12886237248))) (node (node (node (lf 86321394720907) (lf 16107044931) (lf 86321394720907) (lf 86321394720907)) (lf 3154468903) (lf 16309199059) (lf 3178789)) (node (lf 30238650343447) (lf 12416622771) (lf 120960373571738) (lf 3342691)) (node (lf 8117414157133615939724) (lf 103916399648939) (lf 130307900334283) (lf 126454038577176)) (node (lf 100617059360903) (lf 127008023044231) (lf 136905641320661) (lf 16241680498)))) (node (node (node (node (lf 1204363) (lf 102266795671606) (lf 1204363) (lf 1204363)) (lf 12416589993) (lf 1663051) (lf 68727329235005)) (node (node (lf 95667109314694) (lf 133055269191766) (lf 95667109314694) (lf 95667109314694)) (lf 62126769446953) (lf 16443449557) (lf 3359035)) (node (lf 84628054252200188107210760) (lf 101167352135846) (lf 1585320401323032608) (lf 3375481)) (node (lf 53328528777241) (lf 106115557187757) (lf 9298226494919463764140) (lf 128653330300956))) (node (node (node (lf 13355786375) (lf 12482887738) (lf 13355786375) (lf 13355786375)) (lf 129205167022219) (lf 14832771277) (lf 2040001)) (node (node (lf 7674638256168252833928) (lf 16108003440) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8855301943827363070096) (lf 53332287348821) (lf 3227973)) (node (lf 1269787) (lf 66524816023593) (lf 2007269) (lf 85771570872336)) (node (lf 352291) (lf 1441187618913452080) (lf 7584194609) (lf 15704342558))) (node (node (node (lf 2885902347) (lf 15369502784) (lf 2885902347) (lf 2885902347)) (lf 15906218155) (lf 53331750363153) (lf 3424537)) (node (node (lf 12013756563) (lf 133057014022256) (lf 12013756563) (lf 12013756563)) (lf 133603213598867) (lf 136903762043033) (lf 3539287)) (node (lf 86322065875085) (lf 9150449853405433594024) (lf 66528037642343) (lf 138548129792016)) (node (lf 1876141) (lf 1745097) (lf 134706483716275) (lf 14362001443))) (node (node (node (lf 112710479126669) (lf 14362001486) (lf 112710479126669) (lf 112710479126669)) (lf 97318524477583) (lf 133605092909203) (lf 3326245)) (node (lf 47830836371475) (lf 12685090997) (lf 68725987057741) (lf 3309929)) (node (lf 1288047087694594070) (lf 103366643826858) (lf 129758144512202) (lf 136349643374616)) (node (lf 6715398561535624495238) (lf 5436416071) (lf 134706483601589) (lf 16912769148)))) (node (node (node (node (lf 1105927) (lf 117659958689846) (lf 1105927) (lf 1105927)) (lf 8560118009301034123400) (lf 128656552321162) (lf 1711436585126035516)) (node (node (lf 79724190736521) (lf 1876064) (lf 79724190736521) (lf 79724190736521)) (lf 132503030849709) (lf 9003002018649834406036) (lf 3506491)) (node (lf 101715094462601) (lf 100617260679318) (lf 106994141370980030466244642) (lf 3506553)) (node (lf 35736342700049) (lf 103916399599773) (lf 925775) (lf 138548935098396))) (node (node (node (lf 11208417415) (lf 15369453626) (lf 11208417415) (lf 11208417415)) (lf 3288703019) (lf 14832738445) (lf 3187075)) (node (node (lf 1812127763) (lf 16644874360) (lf 1812127763) (lf 1812127763)) (lf 63225610002451) (lf 53332287348761) (lf 3162439)) (node (lf 32437673615371) (lf 136901614297269) (lf 7047274535) (lf 100065222246416)) (node (lf 1400995) (lf 12953559225) (lf 16175177961) (lf 16912449566))) (node (node (node (lf 10403045515) (lf 133053792796736) (lf 10403045515) (lf 10403045515)) (lf 15906349229) (lf 114912656949392) (lf 3391773)) (node (node (lf 86321931657363) (lf 138554706460786) (lf 86321931657363) (lf 86321931657363)) (lf 8929061900174174208146) (lf 1117012018828214424) (lf 3408225)) (node (lf 103914654638221) (lf 9150449853405299277976) (lf 132506789404841) (lf 95667712540696)) (node (lf 30239724216359) (lf 1630279) (lf 134156727763122) (lf 1876131))) (node (node (node (lf 25840603766799) (lf 15435874382) (lf 25840603766799) (lf 25840603766799)) (lf 792729753094504590) (lf 5973385299) (lf 3309867)) (node (lf 100615582834835) (lf 16443220149) (lf 14832803997) (lf 3342701)) (node (lf 1318945) (lf 1548349) (lf 129207784521898) (lf 10940022812)) (node (lf 3288670247) (lf 5436416009) (lf 9298276040562678857908) (lf 11677491246)))) (node (node (node (node (lf 2617368583) (lf 126456051843126) (lf 2617368583) (lf 2617368583)) (lf 96218878664843) (lf 5436448781) (lf 16980353213)) (node (node (lf 97316510998665) (lf 16241279072) (lf 97316510998665) (lf 97316510998665)) (lf 106114751783057) (lf 1540279456911376406) (lf 3408193)) (node (lf 119309428007061) (lf 35737953558569) (lf 1089999767986790562) (lf 3375485)) (node (lf 88521223381137) (lf 106115557073053) (lf 876591) (lf 12482723870))) (node (node (node (lf 92919001391241) (lf 133053390143546) (lf 92919001391241) (lf 92919001391241)) (lf 3288702989) (lf 12322785372643846045710) (lf 3350935)) (node (node (lf 5570256915) (lf 131956831289446) (lf 5570256915) (lf 5570256915)) (lf 100617462112403) (lf 53332287332377) (lf 3162451)) (node (lf 102814874558603) (lf 101717107875993) (lf 128108608643239) (lf 9664315408)) (node (lf 10773348927599370633250) (lf 869298094524989600) (lf 16175145137) (lf 12215148598))) (node (node (node (lf 13624369291) (lf 14362001475) (lf 13624369291) (lf 13624369291)) (lf 3288719403) (lf 12470512450370236071954) (lf 3440927)) (node (lf 117110136348821) (lf 4094107701) (lf 14765670602) (lf 3539297)) (node (lf 121508719730829) (lf 1414163272303001626) (lf 9150666052578913616040) (lf 10201096216)) (node (lf 127005338443943) (lf 98531217785703672605851654) (lf 66528306159669) (lf 15704809578))) (node (node (node (lf 43432789794827) (lf 16643981390) (lf 43432789794827) (lf 43432789794827)) (lf 1450033) (lf 5973385237) (lf 3162419)) (node (lf 118209782161559) (lf 1396146674501828630) (lf 139103053717661) (lf 3482023)) (node (lf 53328528793629) (lf 68723839311931) (lf 139104396091627) (lf 105563585773596)) (node (lf 3288670217) (lf 14564270279) (lf 1693419988130136120) (lf 11677769774))))) (node (node (node (node (node (lf 1138823) (lf 133052584837166) (lf 1138823) (lf 1138823)) (lf 12416524455) (lf 14564270217) (lf 136904835801273)) (node (node (lf 96216999387275) (lf 126458199326806) (lf 96216999387275) (lf 96216999387275)) (lf 35737416605713) (lf 16443416787) (lf 3424567)) (node (lf 963870385950048390) (lf 101717107859607) (lf 53332555735073) (lf 3539315)) (node (lf 53328528793617) (lf 68723839311917) (lf 130307900154029) (lf 10469810204))) (node (node (node (lf 9597689991) (lf 138550679928886) (lf 9597689991) (lf 9597689991)) (lf 102816082649227) (lf 14832738507) (lf 2072817)) (node (node (lf 7674638247921714299016) (lf 15704342629) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 106114751733905) (lf 118761685827734) (lf 3547567)) (node (lf 7969822186296669536392) (lf 35737953542169) (lf 1876195) (lf 3539325)) (node (lf 105563922071696) (lf 1581121) (lf 1974385) (lf 786462))) (node (node (node (lf 1138699) (lf 117660629778496) (lf 1138699) (lf 1138699)) (lf 11879686315) (lf 53331750412305) (lf 3178765)) (node (node (lf 10403111059) (lf 133056611369066) (lf 10403111059) (lf 10403111059)) (lf 102816619585683) (lf 119311441764505) (lf 3408215)) (node (lf 837755303000948874) (lf 106115288604825) (lf 127558852591782) (lf 131951059927056)) (node (lf 1482921) (lf 696397) (lf 1666395641519816754) (lf 1335363))) (node (node (node (lf 95118293049483) (lf 16241279043) (lf 95118293049483) (lf 95118293049483)) (lf 3154468879) (lf 14295916691) (lf 3195173)) (node (lf 47830836387863) (lf 12685058227) (lf 14094516378) (lf 3178857)) (node (lf 8117414157133615890572) (lf 103916399648923) (lf 130307900334251) (lf 128653061865496)) (node (lf 127005875364007) (lf 117661167575174) (lf 136905641320629) (lf 16643981347)))) (node (node (node (node (lf 1335435) (lf 105565330604086) (lf 1335435) (lf 1335435)) (lf 15637815465) (lf 15772262603) (lf 1711436585663037532)) (node (node (lf 1187857) (lf 136353804124246) (lf 1187857) (lf 1187857)) (lf 91882494582086001678942224) (lf 14564368533) (lf 3391803)) (node (lf 84122774184073) (lf 101167352135830) (lf 1585320401054597152) (lf 3408249)) (node (lf 35736342732817) (lf 106115557187741) (lf 9298240007367613317292) (lf 131951865233436))) (node (node (node (lf 10134610055) (lf 117660227125306) (lf 10134610055) (lf 10134610055)) (lf 6862972516324592599178) (lf 15906513101) (lf 1974465)) (node (node (lf 1204243) (lf 16241279077) (lf 1204243) (lf 1204243)) (lf 1466419) (lf 66526426882133) (lf 3260741)) (node (lf 17044376608779) (lf 66524816023577) (lf 1892455) (lf 9663922192)) (node (lf 417827) (lf 1441187618913452064) (lf 7584161873) (lf 16107044894))) (node (node (node (lf 9597722763) (lf 126456722931776) (lf 9597722763) (lf 9597722763)) (lf 12685025453) (lf 62128917192721) (lf 3522841)) (node (node (lf 14161240211) (lf 136355548954736) (lf 14161240211) (lf 14161240211)) (lf 6863008549520194945170) (lf 136903762026649) (lf 3244381)) (node (lf 103914386186389) (lf 9150449853405433594008) (lf 108807456308923179341512744) (lf 85772107743256)) (node (lf 1876149) (lf 1876169) (lf 133605898215603) (lf 14362632278))) (node (node (node (lf 918828891648401546) (lf 786510) (lf 918828891648401546) (lf 918828891648401546)) (lf 96218744414351) (lf 16309182611) (lf 3162407)) (node (lf 30238650327047) (lf 12416622741) (lf 68725987057693) (lf 3342697)) (node (lf 1288047087694594062) (lf 103366643826842) (lf 129758144512170) (lf 138548666662936)) (node (lf 8486285992611741450374) (lf 7047028807) (lf 136905641074869) (lf 100067235512366)))) (node (node (node (node (lf 1006706695) (lf 12214599734) (lf 1006706695) (lf 1006706695)) (lf 1400875) (lf 1679437) (lf 16980549853)) (node (node (lf 97316511015053) (lf 15435874400) (lf 97316511015053) (lf 97316511015053)) (lf 106114751783081) (lf 1761367) (lf 3522875)) (node (lf 119309428007063) (lf 1515577) (lf 133606435250403) (lf 3539321)) (node (lf 53328528744465) (lf 139100906021037) (lf 925743) (lf 1335326))) (node (node (node (lf 13355901063) (lf 126456320278586) (lf 13355901063) (lf 13355901063)) (lf 3020251149) (lf 5436465223) (lf 3227907)) (node (node (lf 3422740499) (lf 16912449637) (lf 3422740499) (lf 3422740499)) (lf 92487031301390908245950482) (lf 66526426882121) (lf 3211591)) (node (lf 10404224881745549475850) (lf 106115288719529) (lf 57731273252903) (lf 102264245534736)) (node (lf 1466531) (lf 12953559217) (lf 132507057856689) (lf 11677319203))) (node (node (node (lf 11476787339) (lf 136352327729216) (lf 11476787339) (lf 11476787339)) (lf 15906218125) (lf 1728595) (lf 3490077)) (node (node (lf 117108257235091) (lf 138555109113976) (lf 117108257235091) (lf 117108257235091)) (lf 8929061901273685835922) (lf 14832787659) (lf 3440993)) (node (lf 121508719763613) (lf 1531963) (lf 136904835915977) (lf 100065759117336)) (node (lf 88859811084653856798556166) (lf 47834058006599) (lf 133605831098546) (lf 15435874339))) (node (node (node (lf 43432789811215) (lf 15704342606) (lf 43432789811215) (lf 43432789811215)) (lf 96768768688270) (lf 6241820755) (lf 3326251)) (node (lf 118207768879251) (lf 9002857885867424759956) (lf 16980353229) (lf 3244399)) (node (lf 18144022470681) (lf 35738222026805) (lf 1941613) (lf 95667980976156)) (node (lf 3825541159) (lf 7047159881) (lf 2039929) (lf 11677581358)))) (node (node (node (node (lf 4764852231) (lf 128655075131446) (lf 4764852231) (lf 4764852231)) (lf 129204361732267) (lf 7315628109) (lf 139104664527069)) (node (node (lf 114910844559501) (lf 16643981408) (lf 114910844559501) (lf 114910844559501)) (lf 132504104607919) (lf 1540278906820018198) (lf 3440961)) (node (lf 119309428007049) (lf 35737953558553) (lf 827491) (lf 3391869)) (node (lf 106113677893785) (lf 139101174472861) (lf 843855) (lf 12885426206))) (node (node (node (lf 110511187435657) (lf 136351925076026) (lf 110511187435657) (lf 110511187435657)) (lf 7315267629) (lf 1712209) (lf 3449251)) (node (node (lf 5570453523) (lf 133056342933606) (lf 5570453523) (lf 5570453523)) (lf 133602945179827) (lf 66526963769417) (lf 3277139)) (node (lf 10537361547) (lf 136901614297257) (lf 128108608413863) (lf 9664462864)) (node (lf 1384611) (lf 581699) (lf 16174948529) (lf 12482723875))) (node (node (node (lf 13624500363) (lf 786499) (lf 13624500363) (lf 13624500363)) (lf 26941189316623) (lf 14430150867) (lf 3473695)) (node (lf 954862087519248530) (lf 3825639445) (lf 120960373571738) (lf 3162467)) (node (lf 6936696433977169445004) (lf 1414163272302936090) (lf 1925227) (lf 10201186328)) (node (lf 100616656707719) (lf 127008023060679) (lf 68727597867093) (lf 16107044899))) (node (node (node (lf 25840603750407) (lf 16912449614) (lf 25840603750407) (lf 25840603750407)) (lf 35737416622125) (lf 6241820693) (lf 3309875)) (node (lf 118209782145171) (lf 1396146674501730326) (lf 139103053652125) (lf 3359091)) (node (lf 18144022437905) (lf 68723570860077) (lf 132507057873101) (lf 10469531676)) (node (lf 7046832169) (lf 15638012103) (lf 1693419987324829752) (lf 15369355310))))) (node (node (node (node (node (lf 1204359) (lf 136351119769646) (lf 1204359) (lf 1204359)) (lf 11342766217) (lf 15638012041) (lf 1121530463204868280)) (node (node (lf 96216999387271) (lf 128657222615126) (lf 96216999387271) (lf 96216999387271)) (lf 62126769446957) (lf 14295916693) (lf 3506487)) (node (lf 1253401) (lf 100617327796375) (lf 1585320401323098192) (lf 3309941)) (node (lf 53330676293663) (lf 68723839311901) (lf 9298240007368016167116) (lf 15369207836))) (node (node (node (lf 10134560903) (lf 105565599039546) (lf 10134560903) (lf 10134560903)) (lf 129205167055019) (lf 15906480331) (lf 2072769)) (node (node (lf 7674638256168252850316) (lf 15705350250) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 132503030800529) (lf 118211594469526) (lf 3178821)) (node (lf 7969822190145161576584) (lf 66524816023605) (lf 1908965) (lf 3383707)) (node (lf 1335331) (lf 35738222010417) (lf 7584194665) (lf 1875998))) (node (node (node (lf 1006739467) (lf 12885688384) (lf 1006739467) (lf 1006739467)) (lf 12684992683) (lf 62127843434513) (lf 3244303)) (node (node (lf 12013723795) (lf 136355146301546) (lf 12013723795) (lf 12013723795)) (lf 133603213631667) (lf 136903762043081) (lf 3424599)) (node (lf 85837127663781805736280084) (lf 136902151184537) (lf 127008761233574) (lf 133050571571216)) (node (lf 1876137) (lf 11953940565911115726914) (lf 1666395641519685682) (lf 639011))) (node (node (node (lf 112710479093899) (lf 16643981379) (lf 112710479093899) (lf 112710479093899)) (lf 3154436111) (lf 16309215443) (lf 3227941)) (node (lf 47832447000599) (lf 12148170901) (lf 1810525) (lf 3211625)) (node (lf 18144022454295) (lf 103916399583387) (lf 130307900137643) (lf 131951596797976)) (node (lf 127005338427527) (lf 126457260597382) (lf 139104664576213) (lf 16644333688)))) (node (node (node (node (lf 1335443) (lf 12214362166) (lf 1335443) (lf 1335443)) (lf 15637881001) (lf 13758980235) (lf 1711436585663037500)) (node (node (lf 82209907429036952849072140) (lf 138552827412566) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 106114751783085) (lf 16443482325) (lf 3440955)) (node (lf 101715094462613) (lf 828762948696850582) (lf 1859683) (lf 3424633)) (node (lf 53328528777233) (lf 103916399665309) (lf 925803) (lf 133051376877596))) (node (node (node (lf 11208351879) (lf 12483035194) (lf 11208351879) (lf 11208351879)) (lf 8633913990596238000266) (lf 14027432077) (lf 138555110064320)) (node (node (lf 1543675923) (lf 16242221170) (lf 1543675923) (lf 1543675923)) (lf 63225878454323) (lf 53332287348809) (lf 3293509)) (node (lf 32437673631771) (lf 106115288719541) (lf 7047274595) (lf 9663963152)) (node (lf 811043) (lf 1441187618913386528) (lf 7584161841) (lf 16241279006))) (node (node (node (lf 11476770955) (lf 128655746220096) (lf 11476770955) (lf 11476770955)) (lf 15906250925) (lf 132505178579089) (lf 3244315)) (node (node (lf 14161436819) (lf 138554572243056) (lf 14161436819) (lf 14161436819)) (lf 8929061901273753084066) (lf 136903761928345) (lf 3318163)) (node (lf 121506572230805) (lf 9150418326558640242840) (lf 136905372803303) (lf 10200793112)) (node (lf 1026919682631073954) (lf 1745101) (lf 134156727894226) (lf 786467))) (node (node (node (lf 1171471) (lf 827470) (lf 1171471) (lf 1171471)) (lf 792729753094504590) (lf 1089988771796639890) (lf 3309863)) (node (lf 47830836371463) (lf 16443187381) (lf 12839366271999003951132) (lf 3244397)) (node (lf 1288047087694561294) (lf 103366643761306) (lf 1062978719843958954) (lf 10469228572)) (node (lf 8486322021408760414342) (lf 5973352521) (lf 9298276040563618513108) (lf 102266258800686)))) (node (node (node (node (lf 1543577607) (lf 12214640694) (lf 1543577607) (lf 1543577607)) (lf 90068884478223274941366282) (lf 6241787981) (lf 16980549821)) (node (node (lf 114908697059469) (lf 15704342624) (lf 114908697059469) (lf 114908697059469)) (lf 97318524493969) (lf 1540279456911474758) (lf 3350935)) (node (lf 101715094446217) (lf 35737953558581) (lf 1053968771944571042) (lf 3187075)) (node (lf 53330676293657) (lf 139100906021021) (lf 876647) (lf 11677319198))) (node (node (node (lf 13356032135) (lf 128655343566906) (lf 13356032135) (lf 13356032135)) (lf 7315234859) (lf 5436465167) (lf 3293443)) (node (node (lf 5570224147) (lf 16913309820) (lf 5570224147) (lf 5570224147)) (lf 92487031319405306755432466) (lf 66526426882073) (lf 3359055)) (node (lf 102814874558611) (lf 106115288719513) (lf 6912794663) (lf 105562780467216)) (node (lf 1859747) (lf 12953526449) (lf 16175177905) (lf 11678277678))) (node (node (node (lf 13624270987) (lf 138551351017536) (lf 13624270987) (lf 13624270987)) (lf 8707709976289488486540) (lf 63227757764691) (lf 3359007)) (node (lf 99516339658901) (lf 1482805) (lf 14832787611) (lf 3490145)) (node (lf 103914386137229) (lf 32439015923739) (lf 136904835915945) (lf 102264782405656)) (node (lf 100617059377319) (lf 43435608825863) (lf 2007157) (lf 15436374118))) (node (node (node (lf 43433863553039) (lf 16107044942) (lf 43433863553039) (lf 43433863553039)) (lf 96768768655502) (lf 6241853525) (lf 3359023)) (node (lf 100615582834823) (lf 1499191) (lf 14832738461) (lf 3285391)) (node (lf 18144022470673) (lf 35738222026797) (lf 68726792233005) (lf 100066027552796)) (node (lf 7046766631) (lf 5973286921) (lf 1693419988130267224) (lf 117659421818926)))) (node (node (node (node (lf 2617434119) (lf 131953610063926) (lf 2617434119) (lf 2617434119)) (lf 102815948431499) (lf 6241755149) (lf 139104664395965)) (node (node (lf 114910844690577) (lf 16912449632) (lf 114910844690577) (lf 114910844690577)) (lf 132503030849681) (lf 119311441649815) (lf 3473729)) (node (lf 6789122479188201341064) (lf 66524816023607) (lf 860261) (lf 3416479)) (node (lf 106113677893777) (lf 9298023808194401697964) (lf 843823) (lf 548894))) (node (node (node (lf 110512261243017) (lf 138550948364346) (lf 110512261243017) (lf 110512261243017)) (lf 4094009357) (lf 53331750412365) (lf 3514795)) (node (node (lf 10134659219) (lf 136354877866086) (lf 10134659219) (lf 10134659219)) (lf 102816485367955) (lf 53332287234073) (lf 3293523)) (node (lf 12550643867) (lf 136901614297241) (lf 127008828350631) (lf 9664503824)) (node (lf 1417379) (lf 680003) (lf 1085497268139327664) (lf 12483584058))) (node (node (node (lf 7453250302387237781643) (lf 15435874371) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 3288719399) (lf 133605092925651) (lf 3490079)) (node (lf 1237015) (lf 7852204085) (lf 14765670554) (lf 3228003)) (node (lf 8117288054694580748428) (lf 11584825526706189451290) (lf 7315742763) (lf 117657945423896)) (node (lf 127005875314855) (lf 118210990497927) (lf 68727597867061) (lf 16107462768))) (node (node (node (lf 43432789794823) (lf 14362083414) (lf 43432789794823) (lf 43432789794823)) (lf 35737416622121) (lf 7852433429) (lf 3326259)) (node (lf 118209782145159) (lf 1396146124410372118) (lf 1135028616360984732) (lf 3391859)) (node (lf 35736342749209) (lf 68723570860061) (lf 132507057873069) (lf 10469621788)) (node (lf 3825541129) (lf 13490512009) (lf 16712114409) (lf 126455514972206))))) (node (node (node (node (node (lf 1335431) (lf 138550143057966) (lf 1335431) (lf 1335431)) (lf 15637749927) (lf 8560262142083443769480) (lf 2072701)) (node (node (lf 79174434898054) (lf 131955757547606) (lf 79174434898054) (lf 79174434898054)) (lf 35737416572945) (lf 14832836821) (lf 3522871)) (node (lf 84628054252200188107210772) (lf 828762948696850582) (lf 1585320401323098144) (lf 3252619)) (node (lf 35736342732825) (lf 106115557187765) (lf 9298240007368016167084) (lf 126454307012636))) (node (node (node (lf 11208302727) (lf 12482797626) (lf 11208302727) (lf 11208302727)) (lf 129204361715851) (lf 13758980237) (lf 2040049)) (node (node (lf 7674638256168252850312) (lf 16107044965) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 132504104607889) (lf 1777753) (lf 3195205)) (node (lf 7969822190145161560200) (lf 35737953443865) (lf 1941733) (lf 83572547584016)) (node (lf 319523) (lf 11806208974138999439392) (lf 7584194641) (lf 15435874334))) (node (node (node (lf 1812062219) (lf 12885729344) (lf 1812062219) (lf 1812062219)) (lf 11611234445) (lf 53331750395921) (lf 3457297)) (node (node (lf 14161207443) (lf 138554169589866) (lf 14161207443) (lf 14161207443)) (lf 133602945163411) (lf 119311441666201) (lf 3490135)) (node (lf 85837127663781805736280076) (lf 136901614182553) (lf 1908841) (lf 136349106503696)) (node (lf 1482925) (lf 1679561) (lf 1666395090623021106) (lf 1335374))) (node (node (node (lf 95118293082253) (lf 16912449603) (lf 95118293082253) (lf 95118293082253)) (lf 11142049619144025096206) (lf 14430134419) (lf 3309861)) (node (lf 30238650327059) (lf 16443154611) (lf 68725987057749) (lf 3228009)) (node (lf 17044242358287) (lf 102816351084699) (lf 129207851638955) (lf 133051108442136)) (node (lf 127005875298439) (lf 1646665) (lf 139104664576181) (lf 16912449571)))) (node (node (node (node (lf 89070240874630) (lf 12214452278) (lf 89070240874630) (lf 89070240874630)) (lf 15637749897) (lf 15772246155) (lf 1711436585662906428)) (node (node (lf 82209907429036952849072136) (lf 827488) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 97318524526737) (lf 14832803989) (lf 3473723)) (node (lf 119307280507029) (lf 101167352037526) (lf 106993846205060452603936802) (lf 3449251)) (node (lf 53330676293661) (lf 139100906021045) (lf 925799) (lf 136349911810076))) (node (node (node (lf 13355835527) (lf 12483076154) (lf 13355835527) (lf 13355835527)) (lf 1417261) (lf 15906611405) (lf 3162371)) (node (node (lf 1812111379) (lf 16643981413) (lf 1812111379) (lf 1812111379)) (lf 63225878470707) (lf 66526963769431) (lf 3342661)) (node (lf 32437673615379) (lf 101717107974297) (lf 7047274567) (lf 95667175669776)) (node (lf 1368227) (lf 1441187618644951072) (lf 7583965233) (lf 16643981342))) (node (node (node (lf 13624254603) (lf 131954281152576) (lf 13624254603) (lf 13624254603)) (lf 12684992653) (lf 132505178546321) (lf 3375389)) (node (node (lf 7748434236364146507923) (lf 136355683172466) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 8929043885775664726162) (lf 1117012018962530504) (lf 3375457)) (node (lf 103914386186381) (lf 9150449853405433495704) (lf 132506789404873) (lf 10939990040)) (node (lf 1368103) (lf 125358554317000) (lf 134156727894194) (lf 1335392))) (node (node (node (lf 17043571204103) (lf 1876046) (lf 17043571204103) (lf 17043571204103)) (lf 96768768688294) (lf 1744981) (lf 3244331)) (node (lf 47832447049751) (lf 12685058197) (lf 16980353237) (lf 3309933)) (node (lf 1288046537603203086) (lf 102816283967642) (lf 129758144315562) (lf 10469269532)) (node (lf 1384489) (lf 7047094345) (lf 9298262528114529304756) (lf 105564793733166)))) (node (node (node (node (lf 1543626759) (lf 15369420854) (lf 1543626759) (lf 1543626759)) (lf 102816082665643) (lf 7315529805) (lf 16980484285)) (node (node (lf 114910844559503) (lf 16107044960) (lf 114910844559503) (lf 114910844559503)) (lf 132503030849705) (lf 1540279456911474710) (lf 3375425)) (node (lf 119307280490633) (lf 66524279136309) (lf 1089997568963535010) (lf 3219847)) (node (lf 53330676293649) (lf 106115557138589) (lf 876623) (lf 12214255646))) (node (node (node (lf 84122371432583) (lf 131953878499386) (lf 84122371432583) (lf 84122371432583)) (lf 4094042157) (lf 5302181903) (lf 3326211)) (node (node (lf 3422773267) (lf 128658296356966) (lf 3422773267) (lf 3422773267)) (lf 102816619602099) (lf 66526963769429) (lf 3457359)) (node (lf 10537361555) (lf 136902151184567) (lf 128108608643271) (lf 9664225296)) (node (lf 368675) (lf 12953526433) (lf 16175145169) (lf 12214255651))) (node (node (node (lf 11476885643) (lf 639043) (lf 11476885643) (lf 11476885643)) (lf 1433647) (lf 12470386349580669698066) (lf 3408159)) (node (lf 117108525703317) (lf 3825639475) (lf 14161633435) (lf 3514795)) (node (lf 121508719730837) (lf 1414163272303001642) (lf 9150634525732254580904) (lf 105563317338136)) (node (lf 96218610196615) (lf 56630687948871) (lf 68727597867123) (lf 15704342563))) (node (node (node (lf 25840603750411) (lf 16241279054) (lf 25840603750411) (lf 25840603750411)) (lf 96218677297294) (lf 7852466261) (lf 3211569)) (node (lf 118207768879239) (lf 1396146674501828646) (lf 16980353181) (lf 3309935)) (node (lf 35736342749213) (lf 35738222026781) (lf 110016382146554406048989228) (lf 102265050841116)) (node (lf 3825606697) (lf 14027399367) (lf 1693419988130267192) (lf 11677728814)))) (node (node (node (node (lf 4764917767) (lf 133053121708086) (lf 4764917767) (lf 4764917767)) (lf 129205167038635) (lf 7315496973) (lf 1139544861982818492)) (node (node (lf 6493974569610265067656) (lf 15435874405) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 106114751766673) (lf 118761685926086) (lf 3506497)) (node (lf 7969714099905612644488) (lf 66524279136297) (lf 893029) (lf 3441021)) (node (lf 106113677861009) (lf 9298023808194401632412) (lf 647215) (lf 639006))) (node (node (node (lf 900812294115631238) (lf 12885450816) (lf 900812294115631238) (lf 900812294115631238)) (lf 7315365933) (lf 53331750412361) (lf 3547567)) (node (node (lf 10403094675) (lf 138553901154406) (lf 10403094675) (lf 10403094675)) (lf 133603213615283) (lf 66526963769369) (lf 3342675)) (node (lf 12550627475) (lf 106115288703129) (lf 127558852821190) (lf 126453501706256)) (node (lf 1482915) (lf 811075) (lf 1990771) (lf 12885426211))) (node (node (node (lf 9887797121271134789642) (lf 15704342595) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 3288719375) (lf 118211795902611) (lf 3522847)) (node (lf 17044108140563) (lf 4094074901) (lf 14765605018) (lf 3309923)) (node (lf 8117414157133615939732) (lf 1414162721943142426) (lf 7181459499) (lf 10201333784)) (node (lf 127004935774343) (lf 127007083520135) (lf 112434528969722038816768052) (lf 16241279011))) (node (node (node (lf 43433863667727) (lf 14362124374) (lf 43433863667727) (lf 43433863667727)) (lf 35737416622097) (lf 14564368595) (lf 3359031)) (node (lf 819738705199775878) (lf 101717107957927) (lf 53332555800657) (lf 3424627)) (node (lf 53328528793625) (lf 68723839311925) (lf 139104127639757) (lf 117658213859356)) (node (lf 7046897705) (lf 14564335817) (lf 16712016089) (lf 128654538260526))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x23562c7859110e1 0x1ff246bc3ff079d 0x200246cc8b90b26 0x236646c858f0b3a) (w 0x1a5c46dc7250ca9 0x1d8246fc16911bb 0x23741d648e1897e 0x225c25f876491c7)) (q (w 0x18fc35048e59196 0x224a473c3af0d43 0x1a7a470c8bd11c2 0x23a632e83af0c7a) (w 0x1a6c475c70f0e19 0x23be289853e91db 0x19d2478c4c7079d 0x1c3c36946758e4a))) (q (q (w 0x23d628588f38e1a 0x61428548f78bf2 0x23ee46d86ce91f3 0x1c9438448fd82da) (w 0x1a26392868891ff 0x156247fc8ff0cfd 0x108446b4901840e 0x174c29e83109207)) (q (w 0x18fc32f4905858e 0x15aa483c16b0cbf 0x89413b49098426 0x2436162830a9217) (w 0xeba487c2c506d1 0xddc3c549118502 0x1e5411287989227 0x245e07b84a2922b)))) (q (q (q (w 0x7742a1820d0611 0x6140c0873a9233 0x24760f285429237 0x247e0d982c9001d) (w 0xacc33087150cf1 0xc7417b42b38372 0x128424485cc8cf3 0xde41d4492188ba)) (q (w 0x249617685f09247 0x128a020c0270081 0x15ba493c3f707fe 0xa442be827300aa) (w 0x3840b649298436 0xb84165492b82fe 0x24be3448696925b 0x6141bc83ab06ae))) (q (q (w 0x1b2c38386a89263 0x1502276c4ed078a 0x24ce2a686cb83c6 0x24d61d688dd02d9) (w 0x24de38d871d0da1 0x1c6249cc7cb001d 0x1b5c36a493b8c82 0x142449ec69f0dab)) (q (w 0x1ade37c86b6927f 0x195231dc63b0d05 0x23ec28446559276 0x1c6c38e86988d07) (w 0x4dc09d800e9283 0x251638e868a9287 0x1ef44a149478cae 0x24fc1d64943827a))))) (q (q (q (q (w 0x25263f4800e927f 0x3a3e0c7c1001d 0x1ef400747cf8f9e 0xf1431c86ae8f7b) (w 0x130c478494b8cd2 0x2536232849e91e3 0x3a4a7c93d0759 0x1c9433f47d18fa2)) (q (w 0x254e47f82fa92a3 0x1a5a4aac8ed0bf1 0xaac1ac495792a2 0x256e31e868492b3) (w 0x1964362c70f0d89 0x1b024afc49912bb 0x258638486c18e4a 0xbf24b1c63b0cb1))) (q (q (w 0x3a4b2c65d12b6 0x86413947b98f72 0x204418e888a92cf 0x78c18849699086) (w 0x25b627983ce92d7 0x204c40884af1041 0x25c636086ce92df 0x49a38dc71d0e35)) (q (w 0x18f432e4973868a 0x211418e889a8c7b 0x1f2c0e6465d9026 0x1a941e247cb9102) (w 0x22d43f481cc92eb 0x1eac2c8879e8fd3 0x213c2c8884092ef 0x6e431c866892f3)))) (q (q (q (w 0xf1416d86af0c73 0x19a606384dc85b7 0x173a4bdc14106d9 0xda24bec5230a52) (w 0x12824bfc36b00ae 0x6cc188498188ce 0x8942b74983835e 0x261e064800e930b)) (q (w 0x1ad24c4c5130ad5 0x144c2e946b58e4a 0x22fc2a688cc9317 0x7642a885428a9b) (w 0x123c0ab80da931b 0x257c0b6498f85de 0x1eac2c687a89323 0x26560f185429327))) (q (q (w 0x1e7a4cbc1e304ed 0x1ea24ccc7a70b36 0x1e424cdc79f0b2e 0x21024cec37906ee) (w 0x26863f7899f8b3e 0x3a4d1c8e902d9 0x260c00749a58f6a 0x123c0a680da9307)) (q (w 0x166c44140bf817e 0x1f1c007414d90d2 0x36e17280da8f8f 0x17324d3c4f502b9) (w 0x9ca4d4c5230a52 0x117c25049ab8446 0x6bc0f549ad8986 0x3c4161830a83d7)))))) (q (q (q (q (q (w 0x23042cc8800935f 0x164c2c687fe9363 0x12bc40249b19362 0x153c20349b38fea) (w 0x914128856e936b 0xd3c0e1834a936f 0xd3e38786fe8697 0x14c04f46ff8d1a)) (q (w 0x1c9437d49b9809a 0x7040e383488e4b 0x26f64a083aa9377 0x1a024dfc45b079d) (w 0x1bea4e0c6fd0e3a 0x24ee30786fb9276 0x16224e1c20d080d 0xba41b545898a4e))) (q (q (w 0x1c6c38549c585c2 0xeac4978358938f 0x272e38a862e9393 0x27360dc80010cc2) (w 0x1eba4e7c4bf0bf1 0x1c7437e49d18bae 0x274e39287088dfb 0x1ec24eac403007d)) (q (w 0x18bc00049d193a2 0x19fc17c462f8c62 0x175c2e246318c82 0xbec47f85fa8c83) (w 0x23fe121822c8cff 0x1da24ebc48109f9 0xd6a4ecc31b063a 0xc743f749db925e)))) (q (q (q (w 0x18fc34949dd8fd6 0x1a4e19089ce8c7f 0x145e0da85230a2d 0xd644e7c6890e31) (w 0x15c02c857093bf 0x277e4ef860e93c3 0x278e02980550ae1 0x9d24f2c5790ad5)) (q (w 0x89413949e7806a 0x27ae18e879a93d3 0x1372277c4ef12d9 0x92c139496d827e) (w 0xabc1ac49ed848a 0x27c6151809e93df 0x1a9435cc7150d71 0x27d62eb887a93e7))) (q (q (w 0x214a4fbc5470bf5 0x119427149f98642 0x27f61be877893f7 0x12924a9c9530bed) (w 0xf3a4ffc031006a 0x71c1544a01890e 0x281602c84109407 0xc4c190830f1015)) (q (w 0x28260e08350940f 0x1a2e345871d0d85 0x7aa49dc93b0b89 0x7ae188830b0406) (w 0x1a923a7c74f001d 0x1a961e280011396 0x272e30e82f10be1 0x282e031839902b5))))) (q (q (q (q (w 0xc420ddc1bb001d 0xb141b74a0d858a 0x28461c4836c941f 0x14524a5c94b0371) (w 0xfe41f145158a46 0x253e4a785069427 0x128250ac44b0a15 0x23c448b4a1788ca)) (q (w 0x286e24685cc9433 0x128250ec46109ba 0x252a50fc4a507f2 0xca423e841f0482) (w 0x51c3078611064a 0x193c38c83ab028a 0x108c26e42418d2e 0x38c0b4464f89c6))) (q (q (w 0x288e16285d29443 0xc2a512c53d0a2d 0x251c0b54a278572 0x28a61bc818106b2) (w 0x1362515c94706b5 0x5b2502c4dd140a 0xeaa516c2f912c6 0x25541d54a2f870a)) (q (w 0x12644b8850a9463 0xb9c17883689467 0x28de47d850a946b 0x1cc2218a3982d6) (w 0x28f609681689477 0x15a251fc8f50bf5 0xb142e74a418afe 0x7342be85589487)))) (q (q (q (w 0x15c2522c5e90bc2 0x256c3634a47881e 0x29264b182f892b7 0x25740b64a4b82d2) (w 0x28dc0b44a4d892e 0x3bc4af8168949f 0x1ff42cd87f292bf 0x176030805c94a3)) (q (w 0x1502529c229141d 0x295e0ee8a558aa2 0x1ff252cc43f0a15 0xce41874a5b8b36) (w 0x1abc1e24a5d83b6 0x297e01b811c8d5f 0x7342c581df14a9 0x14fc01a854094ab))) (q (q (w 0x179452a81c1148a 0xf3428985cd0bd2 0x25064a08610948b 0x247a363c6d70d8d) (w 0x241154a618452 0xf9424f4a638596 0x1b643508a2e94cb 0x1a1e351868694cf)) (q (w 0x29a624f80330941 0x141a535c3790fdd 0x1644c34a6794ce 0x174c2468a1d09b2) (w 0x29442898a450b9a 0x29924c3c7fb0f6a 0x15ec46c4a4594d2 0x29963fd8987079e))))))) (q (q (q (q (q (q (w 0xd40ee8a6114c5 0x17c42aa853f0a82 0x174c2b882e7039a 0x160c53285130b9a) (w 0x261c1e784250afe 0x5a24c3c7fb0f6a 0x11841e74a6381de 0x29b6104830e94cb)) (q (w 0x29be36986c5092d 0xc2a532c57b14c9 0x7742a04a71818e 0x173a53ac55514e7) (w 0xf1253bc5e30576 0x16443f946a98d52 0xd41f14a799002 0x29f629f8a7b8a82))) (q (q (w 0x240629f89010a89 0x261c3fd8a6514f1 0x1ab635683c4930f 0x17342e982e70be1) (w 0x29fe47985f494cb 0x12fc25080f30ea1 0x6143ca4a81894e 0x27ce4f983c49507)) (q (w 0xbe2542c14109c5 0x151c2fa4a8781de 0x2a264028a7d1366 0x1a341ae862b14d5) (w 0x29a4544870d0e1e 0x3241b3800f0fda 0x84c3da8a1d0252 0x12242e982ab0baa)))) (q (q (q (w 0x17342f288070bc2 0x26243fb8a7900b6 0x29444c385130ad2 0x1c3620583ce86bb) (w 0x144c2b487fb06ba 0x5aa1aec98714a2 0x81402047b580e6 0x36e06080da8083)) (q (w 0xb4228ac1b50a29 0x6bc0f442d18366 0x17b629485ec83d3 0x14622f7c5290bdd) (w 0x6cc1674519836a 0x8ae0d8822a859f 0x7b2116c1b10459 0x6cc16941ed835e))) (q (q (w 0xb360d982cc85a7 0x2492165c1b30595 0x14a42f849258a52 0x156629285588be3) (w 0x16122c5c5270b15 0x149c2c345858a4e 0x155e29285568b0f 0x23fa496c1b31259)) (q (w 0x12344e548ff8362 0x8560d482149397 0x177a2a5c51d0a95 0x6ac15a45df8a42) (w 0x15de28f8576856b 0x115a22cc3bd08b1 0x69c0e94457877a 0xf661dd83d883a7))))) (q (q (q (q (w 0x1442287c1ad0a1d 0x3cc4d641ad835a 0x26b607a8a5c8a23 0x281a159c1ab0565) (w 0x1c52a4a078656 0x18d631a800094a3 0x231bc6370001 0x19840dc40018c66)) (q (w 0x198633181b88c67 0x6e2331c6650371 0x1a9c1e241b98cce 0xf1635583c48ccb) (w 0x1682333c6f30b41 0x1c7432845a18dee 0x192638786488ca3 0x194a323c6f90c8d))) (q (q (w 0x1a8c32546538dae 0x1a8e38a86da8c97 0x19aa353c7150d61 0x1c5c330466b8e2a) (w 0x199638b86648cc3 0x1b9a355c7070db9 0x1c1c00046b18e0e 0x198e38386628003)) (q (w 0xf12354c7070d51 0x1b3435e43c58dea 0x18d636686348d7b 0x19ca356c6cd0d59) (w 0x1a5433e46738d2a 0x18de34a86368cfb 0x3a0d7c1af001d 0x6d400741bf837e)))) (q (q (q (w 0x6960d2800e836b 0x3a0d8c1b1001d 0x6f400741b38366 0x1a563e1800e837b) (w 0x3a366c793001d 0x1f8400746d78faa 0x1b763ee800e8db7 0x3a373c771001d)) (q (w 0x1f6400746f38fca 0x1e00381cc801f 0x732005c00b0399 0xefc287400d801a) (w 0x6b61df81ac839b 0x6b20e6c51b0399 0x148c28c41ad8a36 0x146629489ca8a1f))) (q (q (w 0x294228dc1831475 0x12ac35646f58a4e 0x79c16544ab8966 0x1bde180892c8967) (w 0x1be600580070365 0x7aa383c3770755 0x19ea387c005018e 0x120450d467b8c6a)) (q (w 0x173c24185d28e2b 0x3b407486368e2f 0xe0c31c471d82da 0x195632a86108ee3) (w 0xebc3c9c8ed0bf5 0x1f560f389a48f87 0x12923ecc5d50b99 0x9242c547dd87c2)))))) (q (q (q (q (q (w 0x6ba3f2c5710fc3 0x1ab437749cb805a 0x28ee11f8a1b8aee 0x294633086e50a95) (w 0x128453480c31349 0x30c02c89a494ab 0x128453484d909ba 0x1832535c45b14bb)) (q (w 0x4a426e4a798e36 0x1c3e066870e9517 0x152a546c02f0949 0x13ec1e74a8f83fe) (w 0x14342e344f989f2 0x2a460ca83aa89f7 0x182c307823f0aed 0x15de37685769527))) (q (q (w 0x2a561ed854f0a7d 0x1bc42a583c11525 0x7fc16c86390dd6 0x183c2fa85f9047e) (w 0x1b4c38d88eb0c16 0x14fa1e0c5050da2 0x144c54a46f187b6 0x245e1f08916952f)) (q (w 0x2a0e3158a830fdd 0x15a254cc51314c9 0x11742e64a9b8a26 0xf6c2a14a9d8bca) (w 0x2a862f385ce953f 0x125424c80b508b1 0x261c2a788ee816b 0x2a9647c87949547)))) (q (q (q (w 0x2a9e09d840f09bd 0xf7c532846b134a 0x1fec4c38aa30792 0x165c3ff86230a26) (w 0x10fc4f980b4930f 0x11841ae49f38866 0x2692554c7fb079e 0x2994477846b07be)) (q (w 0x102c55483c90a9e 0x261c4c48a9b00b6 0x188c40384eb0ee6 0x1ffc27287fb0a26) (w 0x188c40349878b2e 0x17d454785f89557 0x1c4c4838794951f 0x1b9426e8a8f0252))) (q (q (w 0x140c24a866508a6 0x1fe42198435087e 0x1f52281c4e50fe2 0x1374187840f026e) (w 0x126422980dd09b2 0x1b9454747d5892a 0x1f541e986e58cca 0x1fe42fc831313ba)) (q (w 0x2a923eac7fd0fe2 0x140c3ea87110daa 0x1fd4272862b0fde 0x175c27485a31366) (w 0x13ac3b988051006 0x165c3ff89871556 0x2a92281c59b0ffa 0x18ac3f786e5087e))))) (q (q (q (q (w 0x1b1436086d30e12 0x2aac27485d70a06 0x1fc43fc89871006 0x1ff42d189b3100a) (w 0x139c55545038b36 0x164440045038a06 0x115a281c5030fab 0x241e2e185c10176)) (q (w 0x175c37287090e4a 0xd724c3c9750d72 0x7324eec465152e 0x261e35689870dbe) (w 0x103c20588f114a9 0x29563fd84d909ba 0x2a962bd840b0ad1 0x1c4436a8a830a15))) (q (q (w 0xf844ff8542955b 0x13742078137134a 0x11342de4aaf89b2 0x8ac28d82430e5e) (w 0x15c094813d0f2a 0x15ec205856f09be 0x151c557845b079e 0xf9c21f8aad0bea)) (q (w 0x13a42eb8773130e 0x1fc43fc87fb09d6 0x2774401849309ca 0x164440085970ffe) (w 0x201c273859b0ffa 0x20142c888010c46 0x4ec4d249878a06 0x2ab626c84df08ce)))) (q (q (q (w 0x1f72557c3970015 0xf6c50c4ab181fa 0x102c20783cf134a 0x245c5564ab38ff6) (w 0x295453584671566 0x166c2cb87fd0ffe 0x129c27284eb0ee6 0x200252ac4bf0ea2)) (q (w 0x295440385910c46 0x140e40289870a06 0x2a4a4c3c46514b9 0x1b94376870b0e36) (w 0x1bb2354c5d70d52 0x1ac65498a8f0d62 0x1b0c360871b0e12 0x10f43548455092a))) (q (q (w 0x165c2cd8433087e 0x166c2eb83c10bae 0x1fc43fc8aab0b2e 0x1fd440088050f66) (w 0x27ca1e0c5030b22 0x10fc2cd86e512c2 0x18e437546a9887a 0x2a3c11f82d903fe)) (q (w 0x182c30785f50bf2 0x1b0c360871b0e12 0x11bc54c8453092a 0x10fc219859b0d52) (w 0x1b0e54185068d53 0x176c4f986c50da6 0x1fe43fd843d0d52 0x1fd440287b30fe2)))))))) (q (q (q (q (q (q (q (w 0x165c3ff8623100e 0x200c28185911002 0x1aa62cd87fd0782 0xb640ff83e714a1) (w 0x17d42fc8a89047e 0x1ecc3fc860b0c1e 0x2aa24f9c7fd100a 0x2a8c2a78a9b0816)) (q (w 0x114c3ec4a5591de 0x1c6c475849513e6 0x1b3c36886d30d82 0x188c35488070a0a) (w 0x29541e885130fea 0x166c3fe85970ffe 0x164440083c11006 0x23ac35843c18a06))) (q (q (w 0x175c36886d30e36 0x200421f843d0d86 0x2a4c1e189068d53 0x1af435186ed039a) (w 0xb640dc86330cc6 0x17d42fc823f03fe 0x1c6c475860f0c16 0x1b3c36886d30e4a)) (q (w 0x1fe42eb86a90a0a 0x277440184930f66 0x166c3fe85970ffe 0x20044028aab1002) (w 0x27ec09d84fc83ff 0x140c2c881fe847f 0x24dc28341ff8782 0x141a1e0c60f05b3)))) (q (q (q (w 0x277a1e1c3ab127a 0x1dcc3f6837d055e 0x138c094813b0282 0x269407c840f0fd6) (w 0x129c54084a114d2 0x1aa62eb84bf0ea2 0x73454986fb120d 0x25d436f86ef0d72)) (q (w 0x60c39746b18d5a 0x101c2848795089e 0x7a4380803d0daa 0x128c2a185c101f2) (w 0xf6c2a7850d1432 0x104c21e83cf152a 0x1aa4229845b0d62 0x1fc43fc87fb0ab6))) (q (q (w 0x12dc25784bb094e 0x175c2d184bf0ea2 0x165c3ff44138a56 0x296c40184130d53) (w 0xf1c1e4823e8827 0x1aa4232835d081e 0x261c5408a69134a 0x140c303841308ca)) (q (w 0x20140ff89b3094e 0x125a0ffc7d51556 0xe4108423f81ba 0xd7633681d28423) (w 0x104e2a283fb0a81 0x17c2281ca6f0a0d 0xf8425146a985e2 0xdb417182ce8d63))))) (q (q (q (q (w 0x16c1b646bd86de 0x1bb609c836c8d87 0x34406746ef8452 0x137c065846c8e5f) (w 0x174409489588ea3 0x87c1b647b389ba 0x104426f47d98712 0x1fe616283088fdb)) (q (w 0xf3a0ffc1ff0fed 0x1f823fbc4f509e2 0x1f862b48571085e 0x19be331866f0429) (w 0x1fee28489370c21 0x150429f803503d1 0xc3c17082d08ffb 0x131425147ff8622))) (q (q (w 0x13041e7480187b6 0x15c11544c1898a 0x20162b485710b06 0x1ac2378c5530de1) (w 0x189c3ea480781fa 0xfe453e41ff83fe 0x132c1e747d58a7e 0x10a446b44cb899a)) (q (w 0x1d4426c48d7890e 0x15fe2bf83ce8ea3 0x13724acc3790755 0xde41d64987826e) (w 0xc36155830c934b 0xb3a4d9c40b1481 0x27761b4836d0192 0x17ba4efc2c30621)))) (q (q (q (w 0xe409249f385e2 0x29564de860e9483 0x296e162821f06d1 0x5a252ec46b0ba5) (w 0x109426c4a6b81c2 0x79c1874a6f885e 0x10a41e74a8181ea 0x2a26162836a9507)) (q (w 0x18ca549c067013d 0x8aa0d6c1ad0d46 0x198433b4aa38492 0x19c0ad428b8516) (w 0x2aa618986048cef 0x137a555c2f106d5 0x7c1ec4aad8fee 0x182a00fc497092a))) (q (q (w 0x23ac2eb85f50b4a 0x141436886d30e36 0x17ec2d683ae9567 0x34e06980ce8b5b) (w 0x141a55ac5d70c1d 0x250c26e4ab791e6 0xa1414486389573 0x182c4e385f49577)) (q (w 0x175c55985a70b56 0x2ace094816a938f 0x177a55ec0ef02d9 0x28022efc6ad0e0a) (w 0x3ec25044238846 0x11842e6470588d2 0x239e47386d8957f 0x2b061e383cd099d)))))) (q (q (q (q (q (w 0x142a561c2c906dd 0xfbc3724ac5895e 0x1b3c384850b0bea 0x2b262358986958f) (w 0x28c253fca7f0a15 0xe5c0ad4acb8bae 0x7fe0ff87f2959b 0xf023f9c0e11459)) (q (w 0xb643054acf89d6 0x1004105855885b3 0x1ae213806a95a3 0x6ba480c5131201) (w 0x1452569c031018e 0x2b56112827503ca 0x2b5e2b785b504e5 0x2b6640d8597101d))) (q (q (w 0x89c2b74adb881e 0x239e473850a95bb 0xb6a56fc22306d9 0x7dc11c841908f2) (w 0x1e5a11cc147028a 0x139426f42db830a 0x299e2758a6688f3 0x2b861c284eb129d)) (q (w 0xdba571c32b1041 0x144c2b84ae5844a 0x2ba614c827495cf 0x2692575c37d0c21) (w 0x16643f549419282 0x1bbc1b6881b0446 0xde43ba88090272 0x2b72576c371070a)))) (q (q (q (w 0x18443f5881b0ae6 0x1c6c576859f0b2e 0x203c16d85090da2 0xd6c344824095bb) (w 0x16242de4241825a 0x66402083c7080a 0x28c40482410eea 0x88c10c8227014a)) (q (w 0x9d44108213009a 0x20c313829d04e6 0x110421f8731103a 0x1edc406880f0886) (w 0xb6c3038797102a 0x10656e843b15da 0x90625f832b0785 0x11e4020859f0fd5))) (q (q (w 0x167c40743c3901e 0xf0e56d83c295bb 0x2bb6275813b0ee9 0x2bb40208add0fd5) (w 0x18da020c3c300b2 0xeaa1e1c12f0262 0x183a576c32506fe 0x2bbe1bf83ab05ba)) (q (w 0x2bc613d827d0c65 0x2bce1bc89db1349 0x7942a2856704ed 0x9ec13e81b895eb) (w 0xdb4171836e95ef 0x20642cd880e95f3 0x3400587b895f7 0x175c2e04afd902e))))) (q (q (q (q (w 0x1bac194863895ff 0x183c54785f90706 0x1a8438d88eb15da 0x141c36c86d10da6) (w 0x18ac3cb880b030a 0x129c40a87b70bae 0x2064477881f07ce 0x188c41183f90b36)) (q (w 0x165c40d8591103a 0xdb2580c8130802 0x189c4104b03827a 0x2c062c8881d1602) (w 0x2c162c886271039 0x65c22188f50dc9 0x16442cd84e909ce 0xa7440587311026))) (q (q (w 0x129c40a880d0536 0x2c042cf87eb07ce 0x208c58288210bae 0x207c2c8881d0c46) (w 0x20642cb881b11de 0x1b9620083f90b36 0x1dd40288137037d 0x13ac139847915fa)) (q (w 0x204c2b1856103b2 0x24742be853f0a86 0x208c58086e50b7a 0x206440e87eb0c46) (w 0x166c2c8859f1036 0xffc1fc84010b2e 0x1c57e4563901e 0x122423f85cc8dcb)))) (q (q (q (w 0x144c55283cf11eb 0x20742c8880e9603 0x13ac1898a54960f 0x1dd41cf899d05e6) (w 0x4dc0648afd1012 0x1ee410d822503b2 0x208c57a827304ea 0x2c2656d880b05b6)) (q (w 0x1b3c56384e90a0d 0x2c24036816b11b6 0x137440f81290bae 0x205c14e8b0109b2) (w 0x158c2538815101a 0x121c237879715b2 0x206423f84890916 0x20842cf87eb0b36))) (q (q (w 0xb6c31188230c4e 0x2074315880b1026 0x146a237c80f0b22 0x204c23787311516) (w 0x129c243847f101e 0x1043dc446f8f2e 0x2bfa545c0f301ee 0x2c04552881f0a1a)) (q (w 0x110c28586cf0e4a 0x20643cb84a70306 0x129422988210b36 0x1344315880b1516) (w 0x189c26786231046 0xf3c4078591103a 0x11bc2b18ad9102e 0x2c060428274958f))))))) (q (q (q (q (q (q (w 0x119c29c80410f72 0x1cc414e85bd154a 0x134454584a5158e 0x1fac2cd8819099e) (w 0x208c2bd86270b3e 0x2074315880b0c46 0x11bc1e7880f0b22 0x204c56c88170ac6)) (q (w 0x1ee423384a48083 0x202c48e82271516 0x15bc26784d11046 0x189c311862b0b6e) (w 0x1fac2cd88190ac6 0x108421583cd0b3e 0x1042c8881d1026 0x4a428d879688df))) (q (q (w 0x2b1e25384df1517 0x11fc02088d709b1 0x205c2b1846f079e 0x13740368ab29613) (w 0x159c36c82730cbe 0x202c29f818511f2 0x18ac2db87971026 0x235c21d84a70b76)) (q (w 0x20742cd88190082 0x11fc2cf87eb0b22 0x205c2b1846f079e 0x8941b640419612) (w 0x16de28988f488df 0x17d2020c041101d 0x10456c45bb8bae 0x2ace2ae860c8083)))) (q (q (q (w 0x23fe13a88ff04ed 0x1362584c2e90239 0x2642585c4df0196 0x2c14407499181c6) (w 0x894545836c960b 0xeb44d283711012 0x65c28586d90d42 0xa7440587310886)) (q (w 0xbca545c2790536 0x4dc09f80c9073e 0x7643dc8afd0696 0x29f42a083e111e2) (w 0x136426e8adb0ac2 0x2a2c2de862b0afa 0x10425386231046 0x166c40c85971036))) (q (q (w 0x167c3f58591103a 0x122c2438b05101e 0x158c1e7847f0912 0xbc4f3434b902e) (w 0xcac3a988f107c6 0x16dc40f85d70bf2 0x165c40d8041094e 0x2c14410859b1032)) (q (w 0xa7440b8563079e 0x164440e859f0fd6 0x129c47c88f3101e 0x164440e86231046) (w 0x158c228843b101e 0xe7c315880a873f 0x203c2c8881d0696 0xe7e0ec85408697))))) (q (q (q (q (w 0x2b2a1a5c34b0f2d 0x207c0bf845186f2 0x24843cb880b140e 0x23c424e87530c56) (w 0xbc1128a131012 0x14ec29b827504de 0x188c411834b1516 0x158c2538817079e)) (q (w 0x20642cb881b0082 0x1fac2c8881d0b36 0x2c14410880f0b3e 0x16f429b8aa48697) (w 0x20742bd859b1032 0x122e2cb881b0b22 0x2a2c29dc6231045 0x20742cf87eb0916))) (q (q (w 0x122e2cb881b0b22 0x10842268ac70e61 0x104245881711ae 0x203c2c8881d0696) (w 0x1372020c813094e 0xafc1b4434b88fe 0x158640b86e48917 0x158e3cb817f1025)) (q (w 0x1b961ca813502bd 0x24861cc83970ac1 0x152614085490f85 0x1f9654d85130fc9) (w 0x16dc3ea8401079d 0x247c52e47d58a26 0x178c2e749e78f72 0x7641374a07857e)))) (q (q (q (w 0xdb406483689517 0xcfc1a18560958f 0x6360c6876c95b7 0x1812277c4ef09b9) (w 0x2b4c2514afd8baa 0x73c33f4b05893e 0x19fe29f85450a8e 0x1702586c1cf04ed)) (q (w 0x121c26e49d393a6 0x276c1d64b0f879e 0x2c4e17183a09623 0x3140d94b158496) (w 0x137c2408a82962f 0xb9c1654a8389c6 0xf9258cc5d30b9a 0xf9625284a107f2))) (q (q (w 0x11942e94b1b88ce 0x173417385d2963b 0xb2c2e94b1f88ca 0x1af2590c465163e) (w 0x193c5874b238446 0x2c960f1830e961f 0x2c9e0d881af04ed 0x14fc2a2820703d1)) (q (w 0xddc0c583ac83d3 0xdbc1c382ce8317 0x2a8c2b44b2986da 0x10042a14aa38ae2) (w 0x2cb61ed83ce9657 0xbda597c6ff0b89 0xfec2514b31855e 0x254417b4b338802)))))) (q (q (q (q (q (w 0x18744f94b358d2e 0x27ce128858a8c3b 0x2cde016802f0a89 0x129425083db161d) (w 0x2ce61ed84a2961f 0x269259dc4a70945 0x120426f4b3d84fe 0x174259fca8508da)) (q (w 0x10942b84b41818e 0x1fc39544258ad6 0x1c439c407580ea 0x125a03ac0750f3e) (w 0x60c39a4b4381de 0x1df25a2c8450f36 0x2d1e414879f025a 0x20dc3d5812d0f15))) (q (q (w 0x225c2c8886a9693 0x2d3627585069697 0x15aa5a7c5911039 0x3bc5164b518afa) (w 0x2d5623285cc96a7 0xdb25abc4d70ae1 0x27ce212856b13e6 0x2d66420807f0f35)) (q (w 0x1b6a5adc22704ed 0x2d76456800b000e 0x2d7e149828d000d 0x2d86149828d0df1) (w 0x20c400580070f79 0x6c40d7826e96c7 0x2a5b2c00b000e 0x1e940034b678f4a)))) (q (q (q (w 0x2da45b386cc96d3 0x1c0636a870096cf 0x272a5b4c051010d 0x272e139826f00a2) (w 0x272a5b1c00d16c5 0x345b24b6b958e 0x2dae5b5836c96cb 0x1e945b28b6d842e)) (q (w 0x2dc609f89ca96df 0x2d9e3d2800d16cd 0x1c005800d0f81 0x1c5c4924b739092) (w 0x2adc2fc4b758b9e 0x2dde20983e2956f 0x15025bcc5130a89 0xba41b44b7b8a26))) (q (q (w 0x824101826e96fb 0x2e061c989dc96ff 0x23fe13b821b11fd 0xdb25c1c5810ad5) (w 0x2df25c2c21713da 0x112c43a4b7d85c2 0x12fc3a5444b8886 0x193c2084b878f1e)) (q (w 0x7841884b8989c6 0x2e36221850a9717 0x27ea5c7c9f510ed 0x3341b54b9180aa) (w 0x9d25c9c13f09c6 0x2c025cacb3703ca 0x6c45b38b9783ae 0x6ba5ccc2170446))))) (q (q (q (q (w 0x9cc13780850106 0x20c3664b999732 0x2cd41d44b9b810a 0xac0188274973b) (w 0x2d9a5d0cb17173f 0x2dba5d1c2970522 0x94412681c1038e 0x2e9e10d8b50974b)) (q (w 0x15a25d4c13b09bd 0x14225d5c56b00b6 0x14c1164bad8882 0x80c0e08b7f04ea) (w 0xec08f4baf8412 0x2c0a5d9c19f1763 0x167c3ca4b03872a 0x2ede2cf879e976b))) (q (q (w 0xf3a5dcc0590285 0x4f426e4bbb889e 0x2efe2008558977b 0x2f0620083f911dd) (w 0x76416580091545 0x15542a04bc383ba 0x15445e18540978b 0x1f941248a6116ce)) (q (w 0x29862898a9b0ae2 0x104c5e1cb0f07c5 0x1e945b3822b03b2 0x2f0a5e3c05b0a26) (w 0x70410d87fd07f6 0xb1c06480c5178e 0x1e9400280cd0582 0x83418747fd8a26)))) (q (q (q (w 0x2d9c10d8bb4978f 0x17342f482cb178e 0x29f420583cf08c2 0xf841ef80350066) (w 0x144c3d287fd0d9a 0xf3a3fec05b0f3e 0x144c3d2840b143a 0x1ff448f836707be)) (q (w 0x11a436647fd80b6 0x11ac3664bc787c2 0x174c38b870d07be 0x144c3d2805b0ffa) (w 0x11ac20786cc8ffb 0x29942bc89769793 0x1e941e483df1792 0x2f2e28987fd0ad6))) (q (q (w 0x1406480c51785 0x7045a885589787 0x1b341f086f514fa 0x17342f485e51786) (w 0x1c5c2b5840f08c2 0x1ff42128bcb079e 0x29823fec5130f4a 0x117454e85cd0bd2)) (q (w 0x298628983cd0e2e 0x2f1c530857f14c9 0x2a6c28987a507c2 0x179437a457f8ffa) (w 0xf3423085cd0bd2 0xf3c55289768bcb 0x9243d283e30bca 0x144c3fe85711536))))))))) (q (q (q (q (q (q (q (q (w 0x27ec02b857e8bcb 0x144c3fe85710bca 0x1e7c1138bb48aff 0x179628987fd0ae2) (w 0x2994064861b09c1 0x1b3423585cd0ba6 0x15fc1e483df0bca 0x144c3d287fd1536)) (q (w 0x1796300830e8aff 0x15fe2bf862712ed 0x186e2bd854f079d 0x186c2ac83c70fc9) (w 0x1c5c2f186f58bce 0x7a45b382bb0b9e 0x16c11382211536 0x151410387a50006))) (q (q (w 0x8862bf88ef0a26 0x8ac06681e50d99 0x178c50385cd0b9e 0x1b340f2822a8bc7) (w 0x17342e780cd057e 0x1f942f486f48fcb 0x9242b28b670bc6 0x144c2a282070f4a)) (q (w 0x1596110857f11de 0x2a6c11584d706d5 0x17a453282f10aca 0x1f9417385e70f4a) (w 0x151411081c70bc6 0x2f22178c5130afe 0x299417886f583ca 0x178c3f285e90bce)))) (q (q (q (w 0x144c2a287a5038e 0x159454d82210afe 0x12ce25986cc85e3 0x154c38645e3819a) (w 0x178c2e787170be2 0x159454d82210f4a 0xbc45b38607043e 0x23bc2898545040e)) (q (w 0xb1c0f445658afe 0x12ce2a284b3000a 0x1ec431185930f55 0x1e5425985d30aca) (w 0xbc45b3821b043e 0x144c2a282070442 0x1e52110c57f11de 0x179c2e685930dea))) (q (q (w 0x15e42c087ab16ce 0x15fc4778545040e 0x144c110856b0ae2 0x78c5d282ca85e3) (w 0x164c3ca44b3838e 0xf242f885cf0966 0x23bc2a282070ab2 0x162c0e387ab0afe)) (q (w 0x8842b582f1084a 0x178455f42f18a26 0x1e941788553079e 0x884212857f11de) (w 0x17a455f42f18a26 0xbc45a8861b16ce 0x23bc2a282070f4a 0x144c110856b0afe))))) (q (q (q (q (w 0x2d9c160871685e3 0x81c3d28b510c36 0x15ac2bf88ef0a8a 0x12ce17885130442) (w 0x15961e485e11201 0x15945328553079d 0xb042e68b670b02 0x151410387a5019a)) (q (w 0x10942b5857f11de 0x12cc17885130442 0x2d9c2c085f085e3 0x71c2f3858a8acb) (w 0x1c5c1e785530aca 0x109425982f10b9e 0x151410382210ad6 0x1e94289857f11de))) (q (q (w 0x12bc25a875e8443 0x1da4258889a85e3 0x12fc3ae42f185e2 0x12fc3a644b390fa) (w 0xbc4259888a8acb 0x1d6c258886885e3 0x15e637d860c8967 0x15fe24f83fb1489)) (q (w 0xb422c0c05304dd 0x17861878309018a 0x178e1cc839716cd 0x1eb22c0c58104e9) (w 0x81c13a46f58442 0x5cc53546fb8416 0x1f9627284dc8e1b 0x246c39581970f45)))) (q (q (q (w 0x24061128a348ffb 0x15ba48dc7f702c5 0x1582522c57b0816 0x204a530c29f0546) (w 0x3540934a6b8306 0x29ae5358796953b 0x24fe1bb818f127d 0xd0626583411539)) (q (w 0x1aa30ec48d0c39 0xcd456d406b809e 0x1ff63fe8b44957f 0x2e2a37cc00d0df1) (w 0x149c30d4adb81fa 0x29964d48a648c37 0x2b822efc5210bbd 0x72c1a04ae1831e))) (q (q (w 0x2c8e0048b228683 0x202120c1950481 0x2d8a040c0010c8a 0x17c42e746459062) (w 0xac5464b458e2e 0x2d8e0f087fe951b 0x2e2e00180050285 0x29ea5d2c38514a9)) (q (w 0x1d2253dc8ef0a26 0x1df25dac87b0886 0x2d925e1c7290886 0x22fa5e3c333065a) (w 0x1e8a5e4c87b07ae 0x8640de4bcb8a16 0x86615d82c716e6 0x2f362a084130ab1)))))) (q (q (q (q (q (w 0x8aa5e7c5cb0a2d 0x8ae2b5856900b6 0x111639d844510d5 0x162a5e8c033162d) (w 0x2c9a5e9c56b084a 0x343794bd5801a 0x2f5e45880070016 0x138a5bbcb770a89)) (q (w 0x22325ecc50f0b96 0x2daa5edc8890bae 0xac0434bdd844a 0x9ba5efc2750b02) (w 0xe1c5b24be18436 0x30c1b54be38712 0x2f9e07c830a97cb 0x14525f4c2c516e9))) (q (q (w 0xb143fc8b4503ba 0x2fb646b84dc97d7 0x22d25e3c523178d 0x22d645888ad0bae) (w 0x1bcc4a485d716b9 0x22d4003800b001a 0x2c00681b4916b 0x1be25f7c523000e)) (q (w 0x340d74bf1856e 0x120e24185ee97e7 0x2fd646685d71191 0x20825fbc073101d) (w 0x79428b4bf98bae 0x2ff62328a6897f7 0xdba5ffc13d09bd 0x103c5424c018282)))) (q (q (q (w 0x2fc41c8836c9807 0x301e14e8272980b 0x9da602cc0506dd 0x30c1b74c09810a) (w 0x1fe4018830a9817 0x2143664c0d858a 0x30c02886cc981f 0x2e7c3664c118056)) (q (w 0x12941fc8a009827 0xfe42684c158942 0xaac1b8836889a3 0xb4015830e982f) (w 0x306e02a84de9833 0x17be16282b70bdd 0x27b61b7805113d9 0xda260ec1e104ed))) (q (q (w 0x9342b549ed93da 0xc2a610cbd3183f 0x78c1844c2381f6 0x309e22987e4984b) (w 0xc2c18781dd17e1 0x141c49b8ab49853 0x1e9c5458794926f 0x264c2c78593122a)) (q (w 0x1e561d9862b0f56 0x1e52615c2931515 0xe241c38b6706a6 0x1eb411087a88f2b) (w 0x30be1128c2a985b 0x170a618c2af05f1 0x2dfc5f745798af2 0xcec5f74c3396fa))))) (q (q (q (q (w 0x2f441844c358662 0x2aae5558a4297a3 0x30de02b805b13f5 0x4a42298b2f06bd) (w 0x252a597c4df09b2 0x1c00741fd83fa 0x252e452800d0016 0x6c261cc217158d)) (q (w 0x2d1261dc00d000e 0xcde19b833317de 0x3400580070f8d 0xae41844c3d90de) (w 0x16742cc88b6987f 0x170c1a786589883 0x311622683ce9887 0x9ba623c59d0dad))) (q (q (w 0x1d72624c1cf0426 0x1f3a625c0ef01c2 0x3136005800d000e 0x312c3a980e31021) (w 0x5ec0bf873a9897 0x314625f8504989f 0x1b5a448c8911899 0x2284005800d000e)) (q (w 0x2d760068b5c989b 0x11943278c1509b9 0xfec200894c98a7 0xfdc1ff894c87f7) (w 0x253429b857e8803 0xfec1e784230e2a 0x119426e864f13f6 0x108e07782fa87f7)))) (q (q (q (w 0x259229bc12d0e19 0x5dc3d1457f81de 0x15c45e7836e8e1b 0x259654281410452) (w 0x2e0a542c2bf1541 0x1fc4354b83843e 0x27fc4854bcf8f46 0xeb262ac465151a)) (q (w 0x5f41d54c578502 0x16d46104c598636 0x12410a4c5b8ad6 0xc2a62ec35706b2) (w 0x2d0262fc2c71682 0x3dc0d84b41962e 0x273c62e4c6181e6 0x16342d482850c1a))) (q (q (w 0x16644394c5d86f2 0xb142e84c638b3e 0x28260e38a0898cb 0x94e129824d0149) (w 0x21f4633c1850f41 0x31ae295814c98d3 0x6b62eb85dd0359 0xdc41bc8bdd1055)) (q (w 0x18ac4218623111a 0x31be27386ac98db 0xbea548c32b1521 0x1a5c15a89510166) (w 0x2d12059c3a9173a 0x2e7405982ab05aa 0xea61bf87708167 0x20ac1128c5b16d5))))))) (q (q (q (q (q (q (w 0x1dc6303837106f2 0xeba581c2251605 0x9445b54b9d98ce 0x8942b58bd318b6) (w 0x17545218bda98e3 0x31d61648a5c98e7 0x1aba63bcc671349 0x28d263cc4e909ce)) (q (w 0x1fe45a28ad30452 0x290c1628a23121a 0x1644434490d97d2 0x189c521c8871447) (w 0x296625d8a5898f7 0x1ab2637c4e918dd 0x184430784170bb6 0x319c52c8c6f0a12))) (q (q (w 0x21f443f88590cce 0x167c4344c7d86f2 0x18b42d18c7d18ff 0x1c6c36a8c7b1116) (w 0x181c1d186990d3e 0x31ac0e686ab0dbe 0x20ac43e8c7718f7 0x2f6c2eb80b298ef)) (q (w 0x78c306881112d2 0x9bc4458573039e 0x894313856b18b6 0xe8c441850d18e2) (w 0x1b8433e88850c0e 0x31dc1a98c6b039a 0x19f663f87f48167 0x2ce34c871b0166)))) (q (q (q (w 0x182c20b8c670a11 0x12dc25d8c6f0d5a 0x21f443f88590bf2 0x74433c4c7d9116) (w 0x31cc2e788110556 0xca463e85d517b6 0x164c44386271116 0x1a5c4a886df0c0e)) (q (w 0x1a6c47586990e36 0x1dc43fa869f0daa 0x18e44428c770a1a 0x734370887f0706) (w 0x2cc1bf87c918d6 0x26bc54089388167 0xc6419388110eba 0xe0c3bf86390dde))) (q (q (w 0xeb41b8837f070a 0x1f2443f8b9d0626 0x21f463b80b318ce 0x73437088851106) (w 0xa043fa40b398d6 0x31ba0e8c88718e2 0x15cc333861114b2 0x21643fa82250ad6)) (q (w 0x1b7c442850d10fe 0x222c63581cd0d56 0x17dc25d854a864f 0x2bc40d683251462) (w 0x21fc193827d04f6 0x73435186e30f92 0x23ac34c871b18d6 0x168c34f86d50d36))))) (q (q (q (q (w 0x21f463386271116 0x181c44280b303a2 0x6b663d882b0a1a 0x31b41bf8af10fe9) (w 0x31ec41581d1035a 0x181c28687c910fe 0x31ac0e686a3110a 0x31720d6c0b304f2)) (q (w 0x319c1d582dd05ae 0x21f444382811576 0x19cc3e4887f0c4e 0x16045e842dd86f2) (w 0x25a40f18b250a8a 0x21f463383ab0626 0xe8c441850d0fea 0x6b416e837904f2))) (q (q (w 0x31ac0e686e10166 0x2bc46348aec864f 0x21fc16e888b064e 0x73435186e10f92) (w 0xb760d680b318d6 0x9bc1d581e312d1 0x2bc43fa822518da 0x21f44458c6715da)) (q (w 0xb7441581d10c4e 0x14343e4887f035a 0x221430383a31106 0x9e463581cd0d46) (w 0x16fc2f040b38166 0x7462cb8868835b 0x7c40e940b38166 0xc4c612896885bb)))) (q (q (q (w 0xc9e1d18c670756 0x78c5cf85811271 0x15441cf4667964a 0x4d415e836a873f) (w 0x22343118a428ce7 0x740e940b38166 0x150437d8bcc8d57 0x210c3158a428dc7)) (q (w 0xc5c31c40b38166 0x88c4f647c9863e 0xc240178b168feb 0x83437d8581164a) (w 0x78c2a28bcd0416 0x114c2e046fb8d96 0x290e113827293db 0x2b243bf49e393c6))) (q (q (w 0x18443bfc4e509d6 0x26ae04189aa97a3 0x259a62ec1e51271 0x1c042e149678106) (w 0x31a631b8c788e03 0x1aec4348a590789 0x2ec27484e708ae 0x2f6c2e085c30c1e)) (q (w 0x2cc43f88591112 0x222c311888d10fa 0xf7c1e740b38c4e 0x24e45528b3715ea) (w 0x173c2ea860f0efe 0x84c1ab82ab0e2e 0x22044c485691756 0x18ac421837910fa)))))) (q (q (q (q (q (w 0x288c4438623111a 0x15043bf8c5c8177 0x16d42d8861113c6 0xde443e80bb0ae6) (w 0x188c446862b1086 0x53405dca23110e 0x1a6438d86970d12 0x319c311888d134a)) (q (w 0x221c315884310fa 0x144c0a645b19446 0x1c6c36a80b30b62 0x1a5c34c869f0e4a) (w 0x188c4468379134a 0x18ac421887d18ce 0x2b922d8ca23110e 0xafc48085d109ae))) (q (q (w 0x16d414887cb0ade 0x259226bc225052e 0x2b0c49c877f881e 0x9bc1398b71005a) (w 0x288c443851309ae 0x135e2d8882b044a 0xb438d8bd11271 0x9bc13985730d32)) (q (w 0x15ac4b483a713c6 0x135c486877118b6 0x319c311888d0c4e 0x221c315884310fa) (w 0x16c441582251446 0x1540178086874f 0x2ca26bc90b0a86 0x1c6c36a8679182e)))) (q (q (q (w 0x1a6434f89510e4a 0x20444b48b9d0d2e 0x189c44581cf03c6 0x18ac421887d18ce) (w 0xe9c2d8882b044a 0x15ba408ca23110e 0x16e414e85b509ae 0x221c28b881104de)) (q (w 0x16c441582251446 0x29e434c44d7874e 0x1dc42b583ad0ae6 0x8941d38bdb09ae) (w 0x21f463385b11056 0x18ac4218623111a 0x288c44386271116 0x1c6c36a80b2874f))) (q (q (w 0x1a5c34c869f0e4a 0xe9e1d3867c8167 0xe9e1d381d11109 0x135e44285951105) (w 0x2ea2d8c1e104e9 0x1a5c34c86890e36 0xaec4b440bb8a26 0x1f2c05d83ab064e)) (q (w 0x22142898ba7073e 0x189c434814d0b2e 0x188c446882b06f2 0x18ac421887d18ce) (w 0x16c205dca23110e 0xde405945b19832 0x188c446862b1086 0x2c9406286668ee3))))) (q (q (q (q (w 0xc4c4b4814d064e 0x9e431387710756 0x188c4468379074e 0x18ac421887d18ce) (w 0x20ac05d8a23110e 0x31d449c40bb8cfa 0xb40a6851313c6 0x2214112826f04e6)) (q (w 0x74405d83a704f2 0x199c0a643278cfa 0x25a44d783a704f2 0x2a443ae83ab0626) (w 0x2ec63383270166 0x222c315884310fa 0x19f451188870c4e 0x2cc636867c8167))) (q (q (w 0x221c1d3888504f2 0x24c2059c1d11446 0x159c27140bb8556 0xc9e098862e83a3) (w 0x144c1d3c1d91789 0x15de33185768ccf 0x9d222bc4570b8d 0x31bc0dc466380da)) (q (w 0x1d764a3816e8cfb 0x9c23b8c0eb0c5d 0xec3fb42718426 0x5c1f686a48f97) (w 0x1064022847d015a 0x5a428385090c1e 0x1c640a3814502d6 0x1a24329863d0daa)))) (q (q (q (w 0x4b427583590d22 0x1b4138401786fa 0x2b66248356808b 0x51634b868913dd) (w 0x1dc2138c12f064d 0x17642e1432781ce 0x106636f81b9039a 0x11f603d80770c69)) (q (w 0x1e82329c0cd0595 0x2dd418547719896 0x20462898b768f43 0x21f6121824d0add) (w 0x29243fc44d1775 0x16045d0488180ce 0x22160f18b250612 0x24e2480c59d1105))) (q (q (w 0x834539490d81e2 0x25a601d812292cb 0xc22511c0d502bd 0x2972539c2e305d2) (w 0x7542f04a5d858e 0x2e761978a9c94f3 0x2e863c685d70f21 0x2eee462859710f1)) (q (w 0x21da5e2c31d0755 0x1dd25e8c8c30b2e 0x19ec15a4bdb863a 0x19ee2cb881a856b) (w 0x1c241d586090bf1 0x21042cb884c982f 0xe341c885609893 0x319e221887898bb)))))))) (q (q (q (q (q (q (q (w 0x7fa635c07310f1 0x88c3764c6d8b3e 0x31ce03689348ddb 0x301263bc59f10f1) (w 0x12bc6334c7b827a 0x4ca633c5070a12 0x1df2000c0010c9a 0x19360ff81338b3e)) (q (w 0x126a63ec8dd02d5 0x7fa63fc3bb077a 0x73c12d8c8184ea 0xad212dc27900da) (w 0x7fa05bc1ab016e 0xa1c1d741ab84de 0x16662cc81fe856b 0x29260778a4914c5))) (q (q (w 0x18c634b80ef0c61 0x15ba641c0711269 0xe143be45838b06 0x266c1108998990b) (w 0x16662cc87888443 0xdba643cb8503fd 0x2c4e112836d1626 0x1e1a644c4350a15)) (q (w 0x8946044c8b8a8a 0x32360e7890a9813 0xf4c256843f1465 0x320e13f8c8287a7) (w 0x319c28384af0e8d 0x165c2c6887498cf 0x1e3c5e18ac4991f 0x234c5da8ac49923)))) (q (q (q (w 0x319e6338c9109d6 0x112c39c84410e85 0x167c2ce88708897 0x2282649c1ff1923) (w 0x14944378a7d0b36 0x21aa53ec5230796 0x164444b4c958b36 0x32662aa8542992f)) (q (w 0x326e44a859710d5 0x167c64ec59310e9 0x23062c888c0993f 0x327c0ff4ca190e6) (w 0x276457187529947 0x27644fc875695c7 0x312c072874c93b3 0x87c5a849f98926))) (q (q (w 0x329663181fe96a3 0x38c653c07f02d9 0x30ee0058c3a9953 0x1be2655c1df0825) (w 0x22b2656c2a1054a 0x257455e49a99352 0x2d764568b5c995f 0xc22658c40f0add)) (q (w 0xe144664cb3835e 0x9641d64cb58f16 0x236c4a2869706b6 0x178265bc16b0cae) (w 0x14742fa4cb983ba 0xaac5f34cbb8a42 0x183c20b8a3a997b 0x255c21144178c16))))) (q (q (q (q (w 0x220615088809477 0xdb265fca3b075d 0xe404f4cc1843a 0x331621d80a89987) (w 0x331e0a0813f0f8d 0x1be2664c3a918f1 0x144c4d84ccb85ce 0xac08148d991b2)) (q (w 0x327664e81fe999b 0x333e27880d702b9 0x1f1a668c0d50239 0x32ca669c13b026e) (w 0xf0c63c4cb38366 0x290619c8a4099ab 0x2f9a66bc3e10a85 0x28266cc32f0576))) (q (q (w 0x15f412a4cdb80c2 0x17ea66ec067043e 0x16ea66fc31d095e 0x16ee43b8879095e) (w 0x33861c8838d16cd 0x21e25edcbdb0f1d 0x2f5a671c80f063a 0x21fa2b0c561063a)) (q (w 0x3436e4ce5999e 0x1df2673c00b000e 0x93c0ae4ce9831e 0xd24092424f873a) (w 0x33ae2ce87ee873b 0x1f02676c1790ef1 0x90c61d4cef8272 0x33c6096816a8487)))) (q (q (q (w 0x1ca60bc81830e51 0x636394818d0e55 0x28f2394c591106d 0x163c36e4cf382f2) (w 0x167c61e4cf58dae 0x5d60ba878099ef 0x33e63b28195109d 0x33ee0c2817f0ead)) (q (w 0x33f60c281950e99 0x33fe0bf81790e95 0x33fc3a681890ed9 0x339e4548ce68313) (w 0x33fe3ad84bf10f1 0x234a680c4bf1075 0x1d523b5c76b097e 0x13ac43d4d019a02))) (q (q (w 0x13ac3c54d038efa 0xa9c6734d05919a 0x64c3a64d07853e 0x5fc3934d098306) (w 0x327a684cd090e56 0xa7c1dc4d0b8c56 0xe5c5ae4d0d833a 0x344631589769a1f)) (q (w 0x2992689c02b1419 0x1be419b48f591ea 0xe646864337865a 0x3ec07e81b49a1b) (w 0x2abe1cc8aae9a2b 0x345e43b84430e89 0x15c265cc1c31971 0x1c5f94d198452)))))) (q (q (q (q (q (w 0x13442524bf38016 0x6740af44d18942 0x296c28a8be89a37 0xcc24e8a1294b7) (w 0x18409d815a893b 0x289e0788a269427 0x13ac68ec37d126d 0x48424280da9a3f)) (q (w 0x36e07c8be70942 0x87610e81391421 0x774242c20b0a81 0x102c3f087509a43) (w 0x66c1dc4d23879a 0x164c3c54d258716 0x1d9425888869a4f 0x161421582529a53))) (q (q (w 0x6f419b42538b0e 0xfea19bc7d10666 0xe3433943fb8a4a 0x161e14789668b0b) (w 0x341a339c2f513f1 0x3145f247d18546 0x27e615b8aaa92cf 0x3372555c0051681)) (q (w 0x147c50d42a18542 0x15de28f85769437 0x5a5a0c1811905 0x70c5f5401782f2) (w 0x2fae28985cc97cb 0x299a150c3910541 0x2a946914a67831e 0x16ee2dd887a9907)))) (q (q (q (w 0x11b424083cd0fd9 0x92461d446d9712 0x120611a83568493 0x137426c82c71771) (w 0xe1c5eb47ed8ba6 0xe5c1dc4bb98712 0x341e63f885899bb 0x6ca691c0c71711)) (q (w 0x78c5e64d2b8586 0x20ac257882c9a5b 0x22e42cd88749057 0x165445d48b991aa) (w 0x165445f48c39186 0x325444948d5918e 0x34be2cd887a992b 0x63439d81750f45))) (q (q (w 0x2274257888c82eb 0x20d42ca8832911b 0x1e1c2ca87889a63 0x1b540b68bca9a67) (w 0x2f2e38987110cbe 0x227269ac07310ed 0x70c53c4d378ed6 0x34e623284d894f3)) (q (w 0xdf469dc12d06b1 0x34f662081fe86fb 0x11943f6871514c9 0x34fe2cb88708fdb) (w 0x7fa697cd2f117d 0x12bc44b4d419a16 0x20ea6a1c8cb110e 0xb0c611482b9056))))) (q (q (q (q (w 0x28560c18a149a8b 0x30ea6a3c2a30771 0x18ac45c4d49842e 0x353602d82729a97) (w 0x308a6a7c1d50b01 0x272c5c84c23858e 0x290a5c8cc3704e6 0x16344624a438106)) (q (w 0x162c21784de9aa3 0x89c02880550ade 0xa343128cb316b6 0x148c5b082bb0a1e) (w 0xc244428b25018a 0x18ac6a081e30df6 0x16445fa4b5b9a96 0x16444654a7f94fe))) (q (q (w 0x23ac2dd8a7f1aa7 0x112c28585470da6 0x342417880b3132a 0x2d6c54080fd0066) (w 0x2d8415d82990c4a 0x221459280c50a46 0x35040f186fb0612 0x18ac5a58d4b0c56)) (q (w 0x29fe0d88bd28b77 0x3ec2e8848909a1 0x13462348705058e 0x2c6a4c0c0fb1301) (w 0x1f9455b4b1b81f6 0x2aac0ad85d50312 0xbc406380c3017a 0xc4c16384d10622)))) (q (q (q (w 0x16041d88335076e 0x2f1c10d850f048e 0x34b41da81e304de 0x16ec1998d411a96) (w 0xbc451f42478c56 0x26542e585471562 0xbc1888d090896 0x91c19b8b9f010a)) (q (w 0x160419a83130c4a 0x2f1c10d850f04ea 0x34b41da81e304de 0x16ec1998d411a96) (w 0x354446542478c56 0x9bc5e3821b048e 0x18ac6a581e31a5a 0x16ec19983b51a82))) (q (q (w 0x86c2c68894848f 0x22446a581e304de 0xed41998247112e 0x18ac6a085bb065a) (w 0xcb61958548848f 0xcce67d8cfd0f35 0x28a0c9c1930e69 0x2d120a8c0a702a2)) (q (w 0xb14529851513f2 0xb0c07d81ea866b 0xcde0c287aa83d7 0x32ca1dac0f91305) (w 0x1ffa1dbc1b517d2 0x2102268c311019a 0x88c60045498882 0x1de409a8cee8b77))))))) (q (q (q (q (q (q (w 0x6c24c1c79b02f2 0x28fe1b6836b0586 0x140a486c0f91219 0x138c26f845309ca) (w 0x64e0c987568a07 0x294e06881990239 0x2ca5adcced0f35 0x2d8625384af0942)) (q (w 0x2f1e061890d0e9d 0x291a600c07f10e9 0xed43a74ced844e 0x33be0cc815a876b) (w 0x33ee11282c306dd 0x1b4c35088eb0b59 0x16ac3e145ad8db2 0x16b62d6850b0b5e))) (q (q (w 0x6ec0df810506a1 0x1db21dac3b51966 0x1f0e5ad818f030a 0x1e7a5adc1850d99) (w 0x13726a0c841030a 0x6143d34d4b89ee 0x2d6c3e04d519096 0x4844ea811c9aab)) (q (w 0x260c09a8b5a93ab 0x4641a849838f86 0xc4406781d505d6 0xb1c2348c230e0a) (w 0x4fc379470581f6 0x308e0c287ae96b7 0x355e42585951099 0xed26acc083180d)))) (q (q (q (w 0x6cc1b741eb83d6 0x3a6adccfb044a 0xad26aec6d70b2a 0x16543b142b58652) (w 0xa5c6a748e191c2 0x89c62d89e29a9f 0x6cc4f28b4493c7 0x316e0da81b1037e)) (q (w 0x9ba382c7050769 0x2cfa6afc29703aa 0x28fa6b0c05b0012 0x91c6ab4adf95be) (w 0x35962078b3e9ac7 0x33ac67dccfb1ab6 0x1dfc6ad81ea99d7 0x212c6b18ceb1acf))) (q (q (w 0x29f45f84ceb848e 0x16c6a78b8506de 0x2cfe0048b3f00aa 0x31c56583130615) (w 0x13746ae88c30586 0x33ae56f837119d6 0x13941e085d71185 0x235456f837119d6)) (q (w 0x2cfe45c8d3d167e 0x33ae51f8d6106d9 0x13726b0c0091ac9 0x175c1e084e50e1e) (w 0xf042ce88ba8783 0x22fa1e0c1ff188e 0xdc46b083c10b3a 0x2cfc67d81ff19d6))))) (q (q (q (q (w 0x252c2ca8c4c8783 0x24dc46a470f970a 0xadc38748bf9186 0x353c111805506de) (w 0x137426f8467076a 0x2b7c1b888bf09ca 0xf0445c82471a7a 0xf0612383c11ace)) (q (w 0x139446185d71275 0x15427184df08a6 0xdbc15582b70e1e 0xed446a8d4f0446) (w 0x2b7c1b884d71302 0x129c45c82471a7a 0x240226bc3c1095e 0x1dfc0f5470f895e))) (q (q (w 0xf0426b81ff0e1e 0x89452341eb848e 0x145c26b81eb1ab6 0x1d3a0f5c8b90c46) (w 0x2d8427180f9081e 0x12bc0598981097e 0x139416c43c1894e 0xb662b484df0ae6)) (q (w 0x212c26bc59b1081 0x16542cd88728e1f 0x1d3c69f88b68e9f 0x20cc2cd88288e9f) (w 0x212e0668a709067 0x2a3a45fc59b0f8e 0x1b7c37481cd13a6 0x118c1e783e718de)))) (q (q (q (w 0x217444f88a10dae 0x175c2d18453117e 0x1f944198379126e 0xde449b8acb0626) (w 0x175c16c840f1066 0x21da16ccaa50ab6 0x240645d88bf8b36 0x1c3c3a7851705b2)) (q (w 0x91c45c81eb1a5e 0xed4676874e83d7 0x129c25780b31302 0x145c1238c9303d6) (w 0xeda0f5c8b90c46 0x103c36b42d9866a 0xcd60ff859d1882 0xaec360823f0f41))) (q (q (w 0xa444d2800b0d2e 0x14546ab88d504f2 0x103c139883314fa 0x2cc6a7805500b6) (w 0x1e8662d8d5c847f 0x2cc2578335047e 0x114c235846505b2 0x22e412384dd09be)) (q (w 0x1464632423f83d6 0xb1416c836b08d6 0xcd613c89a485b3 0x9cc4198d5711aa) (w 0x146602a805b081e 0x24ee297843710e1 0x24ec38284990299 0xc2c11080dd02da)))))) (q (q (q (q (q (w 0x175424685f5124a 0x14643d082c70ba2 0x1a8432f86c111d6 0x141c36c86cf0da6) (w 0x22e412384e505b2 0x3e4470451989c6 0x12fc1e08b610166 0x1d5a1e0c519095e)) (q (w 0x15cc197861106f2 0x2fbc2e5856f0616 0x1d3c49489e3044e 0x20cc1108bc901c6) (w 0x1b44360871b092a 0x140c28380dd0d9e 0x1e840598d4f095e 0x114c235846509a6))) (q (q (w 0x139416c8c930782 0x7ac45c8247047e 0x35720f5c8b90c46 0x1de211fc13f0282) (w 0x34ca16cc85509d6 0x9e446a8d5715c2 0x4ec62081ff1396 0x2b3a1e0c00900ae)) (q (w 0x355c69985d7133a 0x4dc46188d51a62 0x146611f83c11aba 0x29540d1831301b5) (w 0x175c1bc84eb1ab2 0x355c69988e103fe 0x310446188d51a62 0x2cc25f80570276)))) (q (q (q (w 0x35742538247095e 0x129c25780b31302 0x22e4123823f0a32 0x12bc49b40db83d6) (w 0x24e41c284eb047f 0xed436d89490f82 0x278409e813f0dce 0x36c28b81eb048e)) (q (w 0x1b5c2cd87c68a33 0x1de416c8d1c8daf 0x1c16412885110aa 0x1df2461c385159d) (w 0x230c46ac7870b36 0xacc118835a9187 0x1b6419480170c7e 0x218c3ef87ad1072))) (q (q (w 0xe145a68ae114ce 0x14845d085dd0bae 0x4dc3828d2f1186 0x278409486d70156) (w 0x6c45ab40ab8a2e 0x2cc5e3898116c2 0x2ac25384af097e 0xbd406d851913c2)) (q (w 0x2ae28b81eb048e 0x2aa06dc2791395 0x174a055c8b90c46 0xeda159c0c90196) (w 0xf043d043298282 0xacc12380b3095e 0x2ac31181eb0a2a 0x4ec3f643b79172))))) (q (q (q (q (w 0x188c19483b7076a 0x22e412385150566 0x2b5a194c0ab03d6 0xed602c805100ae) (w 0x15f447b843b0b79 0xf245f785570522 0xc4c176892503aa 0xc2c1888b610baa)) (q (w 0x30c06582b30ba2 0x188c1da8c5b0192 0x7ac05583291926 0x65439340ab9172) (w 0x4e44c141eb832e 0xec62243298f86 0x20c4dc8ccf014a 0xed614e8d5900c2))) (q (q (w 0x26621dbc24709ad 0x2ac6a883b7030a 0x2fa460640ab848e 0x9dc1048d48876f) (w 0x50426f43c184ea 0x119c4b644d7881a 0x281420784d88a33 0x155e4b28cb88a43)) (q (w 0x171a2bec9bd0c19 0x1f7236bc9ef0dfe 0x19cc3b846ff81ba 0x1c160de8a7e8ce7) (w 0x1c9e0d781bb1799 0x1dc61c285d714a9 0x2532382c1b50e09 0x73c59847a1965a)))) (q (q (q (w 0x1fb64ec880a8fbb 0x128a460cc8f1181 0x1d22461c02f0056 0x313c3d148e180e6) (w 0x21aa494cd090ebe 0x61442649399a82 0x1e6a426c7a9112a 0x5ce3bc875702e6)) (q (w 0x237a49dc17d0e95 0x1cea4b2cc5901c2 0x6460f5875f0322 0x7ae22186830f69) (w 0x1bda3dacc8f1941 0x5dc49d46f7818a 0x260e1ee8a189277 0x1f0c422870d0f01))) (q (q (w 0x26f614e82748e1b 0x274e06880f3023d 0x35524ecc3250c65 0x64c42249e38106) (w 0x24b454e41918322 0x33a442041938596 0x244e489884e8597 0x1db2502c44119f1)) (q (w 0x5cc49d874d030e 0x61e642887a82e7 0x24ee15f82170df1 0xdaa50ccb9f0d61) (w 0x2c0249dc36d1276 0x4d40d84a4783ca 0x243e4878a8900ae 0x2472538c1350369)))))))))) (q (q (q (w 0x76464c4a7d87c2 0xf840f2854494ff 0x29c609c8a70953b 0x2b3e09c81350f8d) (w 0x2daa56bc2230361 0x2c061d5827906e2 0x3452596c591109d 0x4340ad4b3f844e)) (q (w 0x2c0658083ae96af 0x63e3c5818f112d 0x204a5e3cc231135 0x268c3cf42db85b6) (w 0x2e3c43c4bc99082 0x21ec2cb88c6971f 0xd644e78ab4918f 0x2b6c07d81b0939f))) (q (q (w 0xaac4e44c238622 0x78c59283110626 0x6cc01582769393 0x3072620c2c3060a) (w 0x9cc0ff4c1d8056 0x312c3398796988b 0x311e14d81fe8ce7 0x1e7a625c95d0935)) (q (w 0x313e434880f16a6 0x5b20f6c02d03d9 0x12f43574c5980e6 0x22140ff44bd8972) (w 0xeac189827918b7 0x143a642c3ad18ae 0x291c1378b770436 0xc99851e)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,163425615864559321056148537350),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,1053922586415644778),(11,2535548817783202240660741470543901),(15,846849518089030855946956030024),(32,14564114486),(34,792729752825061391),(46,61057026490673648194666635),(53,111611974123661),(58,9664061455),(64,1582191371073917348503010435743750),(85,9150620989088540336225),(86,94907170881825260075106343),(89,1753174),(90,103375628089503363965288518),(91,282270278373146871828672757766),(93,443220316574990212290379595807),(95,121508115734677),(105,64383048328715367900954771),(109,788223403681267761),(153,10469367836),(162,11843327642267988451354),(166,15436791894),(168,62871116281940435107168392),(185,105563586494497),(186,10470162465),(195,1134992873239355453),(196,85772108308513),(197,11806208973588706598929),(198,85771571437601),(199,1080949679992610849),(200,105563317993505),(201,4381461043096104420541146531512456),(210,80273610948643),(213,96768433111086),(214,6863017558368784269427),(215,91819019944070),(216,94018043199622),(217,98416089710726),(218,124804368777350),(220,14905419600110310195234),(221,92918531571846),(222,95117554827398),(223,99515601338502),(230,194620672491619),(232,1058470721096081562),(233,10847144907794660253702),(244,8523413684433464967302),(245,29319845682366284873023505),(246,1035927981128999055),(254,16617053857906804222971016431100248073),(255,1425454),(264,70124486732194071539032209),(266,10994736874783114616842),(268,4929100957977402469016370397888576),(270,869297544030822539),(272,1990686),(277,8707921672960638042284),(278,1053944578930204810),(284,212523165492200682788326650029407069528578917757329434),(287,309521584070576447957741568032),(288,4464548965583463874585),(289,1026919682966642856),(291,16644579511),(292,1067478468093370536),(295,41875144472763757057525538908229812372),(297,76171182140358783877128334),(301,3288653839),(312,117570471193471488694116358),(325,2271877479334687806636249575604240),(336,8892389092256384262289),(345,133605830647955),(346,11806461178465904492561),(357,864776896872300577),(358,1089973376620331187),(359,1089971177462849682),(360,1089973376486105234),(361,1089973376620322962),(364,9298023790046486437952),(365,100059920646177),(366,10847144909444330348550),(376,136353804386393),(390,828762947891413043),(403,117570471175457090184601610),(404,7084391982655930638369),(406,299615645461891771488432029721),(409,105563317608481),(410,11806713413031996907552),(411,1080925489730166817),(416,75263159357832243644145800),(421,120960843423898),(423,3449203),(430,14905428604010761609222),(446,11585118260681968443421),(462,41210449345230768672792641907717226632),(463,1085494518957334697),(467,1121523315976298665),(468,123617277192009961460531234),(474,4888625268034374978970069171839115),(475,76171477315281164759916679),(480,68915671633582329186009230),(481,123615100291544634567647238),(482,14794739153262386675778),(489,3579060206902842753046),(492,12027736546106405347334),(498,1035946125889290374),(509,133606300901530),(512,133605092892873),(521,127008761258150),(523,517249969260297448407461202620828797698114),(524,549957784193497929607120731413282958934050),(529,11437373169657520111647),(530,129207784546474),(546,79172421288017),(549,131951059804241),(552,309521584070535900715809177632),(555,916177787546131376591931326482),(556,1522279351851835410),(566,8929278091646307811466),(567,1058449279075868826),(572,13557252189),(574,122406174417886809864421391),(576,11585046203638290464813),(577,1135041812513841332),(578,1040455770616176806),(581,1094478076094881962),(590,14564253847),(597,122408203798455938494070850),(601,963853889651286094),(606,123314123386405014953541657),(608,1121521666105204940),(613,1121521666105114777),(616,8929174493463661822102),(619,120960037904523),(630,247617025508219547944967749660),(631,1139536064144801946),(636,1139536064882999453),(637,1666456664415027250),(641,61056435924611024069853206),(647,16242262243),(648,118211795427475),(650,15705358563),(651,16242229475),(652,120960708993171),(653,3579064710499651502097),(656,120960373588107),(667,10551803352778528759833),(669,132503365976118),(676,864753257372328000),(677,13282160193960348811304),(678,9298280537558256320614),(683,8929264587446643253417),(684,1117024664621220008),(688,74960116241692341310070841),(689,100059182276633),(690,684613670324084766),(699,277331515939561726010775109666),(700,37783212025555599678210098),(702,37783211994006760236449824),(703,10588822941716789379103),(704,96768768655499),(705,1058458625931321514),(706,102816485187731),(707,96218878451851),(708,1135037413930401964),(709,1135039063399170220),(716,128654538670108),(720,14905473672996545216558),(726,36574175444400737622622240),(728,828762948562706567),(731,1094503917571219669),(733,102816284008587),(751,297140974714950986839901093940),(752,8929061902373466046630),(753,869298643206905886),(754,1121524412602171542),(758,1135043461982863572),(759,9298262511619103187123),(760,1135043461982617780),(781,8892398125847945208020),(782,134706416558269),(791,14351864145614343323654),(792,11843201539279130345503),(793,14315123789751604543522),(794,14942159955973048975366),(795,15089733908562725388294),(796,15089887040847405711394),(797,3449143),(798,3514655),(799,3547451),(800,13651153631026661179442),(802,837768498281513018),(803,3481873),(804,3449113),(805,3547417),(806,11678220316),(807,14094540954),(808,3416349),(809,950361788171845811),(810,1292601819780579388),(814,1116998272918749241),(815,3547423),(816,14499591230488700059682),(817,96768768655375),(818,14499591248083033849922),(819,9187573052624927580329),(820,120956615057555),(821,3186983),(823,2150183021712667094620374800023562),(825,117659959230487),(826,3383599),(827,56825896815999337094086801),(828,11437526296992653131814),(829,128655074910262),(830,20771215915288153484462606280588328994),(831,571996609764109550677930729494),(833,1292586425543950368),(835,3547447),(836,3383611),(837,2810171),(841,13872496542762679066649),(842,80273610948675),(848,3547457),(849,3187043),(850,2028448957264014187361744988487686),(851,3187015),(852,1135043461982617789),(853,10847144907794660253719),(854,14942313105852063088706),(855,15052993570294320398402),(856,1040450275608019079),(858,3383631),(859,3481935),(860,3187027),(862,8929066404872709161106),(864,3383639),(865,914334090999840907),(866,3449175),(867,3514711),(869,1044962122311065775),(870,80273610948638),(874,3514721),(875,284755830743754298146871984154),(877,1089951383434608754),(878,1080944184179867760),(881,74962256293718159898493070),(882,76472675500278829288685715),(883,702641815480746012),(886,846779546028187787),(887,1058449279075721355),(888,1121523315976626377),(889,1116972981198831736),(890,129208119345182),(891,102266997989527),(892,1026919683100868776),(893,9150666051479267631279),(894,3416435),(895,1040449725516537879),(896,1589834447854518322),(898,9298240006262598221958),(899,11806208973589243494429),(902,12886179873),(903,15436611648),(906,133605831188693),(907,133605831123122),(909,3416445),(910,8296213655892576140887563882840074),(914,3383667),(915,74962256293718157952106630),(916,131953878229050),(919,63475173277808086433841299),(935,1917158),(936,1089992070465749194),(942,1418650926796947470),(949,9298275989428407902297),(952,309521584070553915114117136413),(959,129208052834443),(969,1445722007819452472),(970,106115557187614),(976,73450766964290252902662348),(985,94909679945352030299062331),(986,1966314),(988,819735405792378934),(990,837749804301860922),(992,864771402066083904),(993,105563586043937),(995,80273610948686),(996,123617129618052973334986786),(997,8412710679451136041097),(999,80273610948704),(1000,869293696008462448),(1002,73450914551760238665187532),(1004,1058452027854921882),(1006,11437733490063571353655),(1008,9298240006267967611082),(1010,14094123101),(1012,1135006073687965820),(1014,9150449851754151936057),(1017,16926990841650492131713038),(1018,842270998598623371),(1019,125359158263965),(1020,1094477526137757862),(1021,37782916796576829731733536),(1022,12886081569),(1023,8929061901822569136274),(1024,1121523315238314134),(1026,71032730754029767500349595),(1027,1040450275608289415),(1032,8966176092743229816966),(1045,1117010367815032890),(1049,15436562490),(1061,116010826260627),(1062,128655746220065),(1086,129206173704365),(1087,1085492868750647441),(1088,72845455256526777952116878),(1090,1040432681274704047),(1094,1135024762164027481),(1096,98967590600800),(1114,76171477310752275358351477),(1116,1966310),(1119,16241279079),(1120,16108044367),(1121,118761685377159),(1123,16913350780),(1130,15436316700),(1131,125359158403281),(1132,133606770761902),(1133,3383583),(1134,2629919),(1135,1445673074652561430),(1136,9297807599670978142223),(1137,1292568831210160160),(1138,1117024659184681049),(1139,29319698112935438443741216),(1140,1292568830941724704),(1141,3449209),(1142,3088705),(1143,1094503917638443206),(1144,1026940026482163865),(1145,3088737),(1146,9298276039463033053394),(1147,36574286124865180886564896),(1148,12986944725439260139551),(1149,2892063),(1150,1589788262728384526),(1151,6862977020473640075402),(1152,16242229362),(1153,1026940026280878283),(1154,73450766883216111613165715),(1155,111838108835827811588161620),(1156,129758144512043),(1157,1058448728514674830),(1158,6752197464743073595478),(1159,8965964399369407144070),(1160,11806425149669892284448),(1161,8855301932278463569979),(1162,1058439924568932382),(1163,1040450275608043655),(1164,1040440377856114857),(1165,68916151262428048192077964),(1166,1044962120431952007),(1167,1094477525801844870),(1168,7121294492848293650486),(1169,11806479192865622130736),(1170,1135043461982617785),(1171,118211527385238),(1172,10201727009),(1173,10551974489564368805902),(1174,837771247731761298),(1175,2629947),(1176,309514328670813196232205615135),(1177,9187564043226314105007),(1178,19647258394216945615552526),(1179,309521584070576447957808676896),(1180,12885540897),(1181,73450656103665879947215002),(1182,2892097),(1183,29319845686888028321480733),(1184,309517654212968340240143351840),(1185,86322065752122),(1186,3416379),(1187,2580767),(1188,1134987379708313724),(1189,1053941280395296874),(1190,133605160050886),(1191,29319845722916825407553568),(1192,3383607),(1193,36574286156372784414244886),(1194,1445722008624758840),(1195,2629943),(1196,11806479192865622130720),(1197,2810167),(1198,2810143),(1199,26599578080272879938953242),(1200,3088727),(1201,2547999),(1202,19647258425742143007178777),(1203,103366643605651),(1204,65289410679054060817121425),(1205,1040432131183337622),(1206,120960373448851),(1207,1117010367546597430),(1208,2892119),(1209,75263602133733207933354120),(1210,14315123807345938333762),(1211,1966110),(1212,16107700288),(1213,103366643761291),(1214,16309330098),(1215,103366643826827),(1216,118761685704851),(1217,8412683683695116361863),(1218,1062978718233223343),(1219,120960373203091),(1220,1094504467595583658),(1221,1094503917571162290),(1222,1085494517078286505),(1223,121508719665298),(1224,26599578080260235488075790),(1225,16108044318),(1226,1044962120432017583),(1227,1040432130981970062),(1228,1884190),(1229,1916958),(1230,1134992872366907451),(1231,12885426223),(1232,12886327360),(1233,19647110820264355939139598),(1234,11806479192865622065184),(1235,7563885732483294199948),(1236,15369650290),(1237,842269899086766219),(1238,100616656593031),(1239,842274297670213779),(1240,16108044462),(1241,139103993348301),(1242,72846304000435343800713352),(1243,129206173802669),(1244,6494024117452704669832),(1245,1116998273120780461),(1246,1085463728604979342),(1247,1026938926702100680),(1248,3039543),(1249,65289669010057027776749704),(1250,102816753819802),(1251,37783396492999085485949016),(1252,4685689757393953241241532473016346),(1253,792729753094414482),(1254,2028404384168011861222355525255174),(1255,309521584070553912365539541018),(1256,1135043453391888414),(1257,65289927079803932852248712),(1258,455612715245090992391564951686),(1259,1135028616293875868),(1260,960678044181140015910979174434),(1261,1445688469694529562),(1262,8929070911221921120426),(1263,842273746773524627),(1264,129207784136843),(1265,475421870977296535680889659425),(1266,1139543212648317098),(1267,73450582312183234219262006),(1268,1058448728581857422),(1269,864757652734271518),(1270,1666447868389384290),(1271,11585073225236054728730),(1272,58336906516558436010918024),(1273,76171182131347188388020378),(1274,1134973634403524686),(1275,1693481561116835896),(1276,8966135536155247419546),(1277,133605092835482),(1278,7084252354570109820987),(1279,118211594215559),(1280,1026942225639637192),(1281,8855301946026721869968),(1282,72542633411202530060918817),(1283,1121529913046163637),(1284,1116998273120706712),(1285,58337054090517623562469515),(1286,1094477526070509718),(1287,1094477526070542490),(1288,869297544030929050),(1289,6936696433976766767243),(1290,12987016787981636984849),(1291,133605160050838),(1292,8523368657782637453447),(1293,277331515939597768003812868140),(1294,133605831123098),(1295,118211594494102),(1296,10551929440923711389721),(1297,66497856869815823421882521),(1298,133056142303399),(1299,828762948898070675),(1300,309504657042854804172140847118),(1301,1292566082363932698),(1302,16926990841650492131688462),(1303,11806479192865420607517),(1304,36574286084320138514333728),(1305,29319698144468883111936022),(1306,134702725243050),(1307,1292586425275514912),(1308,29319698112917294823981070),(1309,11843201539279130247199),(1310,10551803340134145040406),(1311,6936818045460759527558),(1312,65288746528717261354746001),(1313,1058442681200550027),(1314,132506923409578),(1315,1040428282691068039),(1316,26296202859679909463449626),(1317,16926990841650492131721238),(1318,26599578134303431016497166),(1319,29319698112917294823981078),(1320,2271889873848535090615370251567138),(1321,55616380669045303061651592),(1322,37783211921949166198521888),(1323,1085494518957400233),(1324,12987052816778052313120),(1325,5111781311830436386093232746324141),(1326,133605830877331),(1327,55616491349509745386070151),(1328,7121262966551994310710),(1329,10551929453568162258970),(1330,9298276039463033012434),(1331,4612122915974116999197),(1332,118761685926023),(1333,100059182276625),(1334,824256049930616982),(1335,15906521293),(1336,1022419930287661190),(1337,103916131229862),(1338,1121523315976364201),(1339,1121529913046130869),(1340,8929061902373466005673),(1341,8966176093294126874824),(1342,1044962121572802695),(1343,1121523314097250473),(1344,1040432681274515591),(1345,1026935627563204762),(1346,1139544311555645621),(1347,11437373169657520209951),(1348,1094478076094898330),(1349,1040428282691272873),(1350,118211594018951),(1351,931039717331005828323848421448),(1352,11806461196059701379097),(1353,53199119357155448965939336),(1354,1085494518957662409),(1355,8966203116541158547657),(1356,623996742166823858302160109778),(1357,1094504467595583690),(1358,1040455773166362759),(1359,1044962121573015718),(1360,1139544311555596466),(1361,8670987639222433071242),(1362,132506923581645),(1363,129207381500043),(1364,1121530463204868153),(1365,1099011909875818634),(1366,1026931779137937562),(1367,8412584596254762442891),(1368,1040449725516931207),(1369,14020088509751536091179),(1370,14020088512500852293692),(1371,36574286124867380446691360),(1372,990907377279615034),(1373,123616834470152191827386402),(1374,10551929453568162258958),(1375,869296444452053046),(1376,136354006221005),(1377,1094477525197996179),(1378,12987052816778589241376),(1379,103366643761299),(1380,133605428011155),(1381,309521584070535900715876286496),(1382,58337349238422802915295372),(1383,842259452384034894),(1384,1117024664621359281),(1385,116009685147786),(1386,68613440138143526198296711),(1387,842269349062525062),(1388,15704965174),(1389,968374537145409671),(1390,12214255663),(1391,6936818045462168944774),(1392,4612122915974116933661),(1393,1116992773347090489),(1394,1058448728716075162),(1395,1094503917571096746),(1396,869290946491195534),(1397,14020088505352482938909),(1398,11806479223652350337056),(1399,114859759342597481028821024),(1400,117269494144196338226946082),(1401,37781330205425513064038426),(1402,71032915212461105579409543),(1403,122105197422654854925770786),(1404,102816485294234),(1405,15436529718),(1406,1121523865061097589),(1407,13651153631026661310546),(1408,96720965439677298989531168),(1409,1139539910891790493),(1410,972895730300936330),(1411,16107618358),(1412,57128423418805974448898184),(1413,14765605011),(1414,96218677100583),(1415,8523422700980447428758),(1416,19647258443765338347929626),(1417,623992811276126011666770133146),(1418,9298023808193931911324),(1419,98416425255046),(1420,8966135548799832473746),(1421,1035946124077326470),(1422,133605831139506),(1423,133605831139509),(1424,8966135551548611543186),(1425,8929066404873044705419),(1426,1040432681274695830),(1427,788210208669253766),(1428,73147133372170714242826386),(1429,1040450824424702118),(1430,131954280882240),(1431,66498373085891165921099818),(1432,11437499272096421175334),(1433,128107534688406),(1434,1445686270402904102),(1435,127008760782983),(1436,1040450275608436886),(1437,118210788769881),(1438,96718677547955175890878481),(1439,71032767692543465094471831),(1440,2398346971400487747601),(1441,12617969311018801094687),(1442,9298276039463032750258),(1443,102265051004955),(1444,1080966175620202523),(1445,1966176),(1446,12987070831177165439005),(1447,131953609793590),(1448,1085496717980688557),(1449,26296202859679909463449614),(1450,134156727894231),(1451,465521373494125413362618785932),(1452,105557411618831),(1453,9150427318911669158008),(1454,1089970077414260850),(1455,8412584591307564245127),(1456,945838393240854617),(1457,73146875099735434166681735),(1458,8412526042313250930856),(1459,98967590600734),(1460,85221816000646),(1461,846779546095444138),(1462,846779546095444141),(1463,56826413414915840278855710),(1464,842269899086971035),(1465,864790096045736000),(1466,9298276039463032791218),(1467,1040455773099180166),(1468,1094503917571063974),(1469,1094503917638443174),(1470,102816753819818),(1471,101716571013289),(1472,76473487157030168680571050),(1473,1139539913509134509),(1474,842269349196808334),(1475,9150287705671201398812),(1476,128656954572938),(1477,102265051635847),(1478,12986944725439192760337),(1479,1135043461780512846),(1480,8966085990511495233675),(1481,111063292403859),(1482,1040455770549117063),(1483,792729753027223687),(1484,56523923687580200839815198),(1485,788210208870621214),(1486,65288746582760457151651976),(1487,96768768532615),(1488,9298248970029465772060),(1489,1085466478122491934),(1490,37783211921949165929889821),(1491,1085496717980590253),(1492,120959836332171),(1493,129758144512139),(1494,12987016787981905813536),(1495,1053944579802652841),(1496,65289410570967669760229521),(1497,65289410719586457463455889),(1498,1134986279256858705),(1499,385054),(1500,9150454359204419666040),(1501,16644915320),(1502,120960373448861),(1503,1117024664621359272),(1504,1094503917571219657),(1505,702640713217220636),(1506,11806461178467179749408),(1507,136347495440417),(1508,58031317285805668635426830),(1509,13909241392326823297038),(1510,9150666051479267508390),(1511,6442835983),(1512,16242262130),(1513,9298240006267967209642),(1514,564555066033151200969620537478),(1515,1116991675178483832),(1516,1053967120931905690),(1517,9150404801458388541468),(1518,1058449279075877039),(1519,792729752825946256),(1520,1058442681200779430),(1521,68915893012529460567990440),(1522,623996742166819330510323900585),(1523,968375087236792473),(1524,76171477315281164759933111),(1525,1099011915513651410),(1526,1026940026146660506),(1527,124806650757288),(1528,8412557571359201657000),(1529,1026919682631073959),(1530,9298249016208954138736),(1531,819684821075894287),(1532,9150404784419448447030),(1533,1089995916138832007),(1534,133605160050823),(1535,120959836577949),(1536,1080925486374445071),(1537,129206710657163),(1538,68915671624569631903293594),(1539,1085463728873414798),(1540,8670811983992216232071),(1541,842270998262898835),(1542,1094477526137757831),(1543,6457018031068129869854),(1544,85222285762590),(1545,6494042126903478927390),(1546,8412710711340798935190),(1547,8357145076113027251948350610014240),(1548,101167351849095),(1549,120956614992011),(1550,824254950485975175),(1551,1058470169125691562),(1552,9298240006267967250602),(1553,64986515114354248252702858),(1554,1040432681274720431),(1555,10335526995),(1556,69823878640316744065187990),(1557,1040437628540108969),(1558,127001244287006),(1559,8671010152272834715817),(1560,11437499272096421175318),(1561,8375664084311025746090),(1562,1121521114201645228),(1563,133605092581515),(1564,846779546028318867),(1565,1026919682631098536),(1566,98967590600782),(1567,828762948898177171),(1568,56524034381555443589898378),(1569,1292596872448065586),(1570,96768432914478),(1571,132504104607790),(1572,15705047104),(1573,1292580927314640918),(1574,1035926881885814886),(1575,64684246315537051739750414),(1576,12987052816778924785689),(1577,1094500068206264470),(1578,8966176083945324929159),(1579,11806425149670160719904),(1580,10551893412126692392977),(1581,1040432681274703918),(1582,6973711533059362496566),(1583,1099011912090706067),(1584,968367938397724810),(1585,1916975),(1586,1099011913835569335),(1587,871585959133831136440144814112),(1588,20771215915288153484462596383238602758),(1589,1116958680366063631),(1590,1425487),(1591,122408351372412926619615298),(1592,9298240006267967332527),(1593,43221496398194943306489878),(1594,133605830910099),(1595,16643981359),(1596,123315045737123898500644930),(1597,8412557571358597644445),(1598,1445673074652561422),(1599,188022327369750),(1600,96768164479022),(1601,9298249013467222294733),(1602,96722588789153246367678496),(1603,842268248410013742),(1604,12986944725439192760335),(1605,8338820125312871612444),(1606,1058448728514478119),(1607,1966187),(1608,1884207),(1609,1884334),(1610,1884256),(1611,16106913871),(1612,73148535446313658018480273),(1613,1917024),(1614,16107552846),(1615,1966127),(1616,16108044394),(1617,1966254),(1618,1917102),(1619,10551893420373096783894),(1620,86441406191725022686732313),(1621,1040455772226789511),(1622,8892357563211104788625),(1623,12654858277971051143182),(1624,129758144053387),(1625,828762946549137542),(1626,9298239962829606625341),(1627,160950341171321142648986877966),(1628,8929264565456276480169),(1629,206716307021912),(1630,968375087236587571),(1631,215421213946507966182341214239),(1632,846779545893945483),(1633,53198971783200660266270860),(1634,6493974569610130817105),(1635,102814740168782),(1636,20771215915288153484462613428554760226),(1637,1103507265045233832),(1638,963870385950048399),(1639,7859033637662647066764),(1640,55617266144289887205113992),(1641,86322065752142),(1642,170157800778040553344717702170278820536326),(1643,1044962121572728967),(1644,1094492919233421465),(1645,62870046285209169762017416),(1646,7121271974300937879709),(1647,113643491624268673533354039),(1648,851283145185796126),(1649,1116992768381034553),(1650,4888625278310244445694417156841612),(1651,1080962878159519856),(1654,129207784300683),(1655,56825306493165181198278796),(1656,10551803340134145040398),(1657,10551974491763392094230),(1658,1080990364205138054),(1659,98967590600751),(1662,83569393803297),(1663,1116976276981882958),(1664,9150422813660022513722),(1665,1134992874514653262),(1666,9298239962829606887517),(1667,188030850195478),(1669,1581103),(1670,869295894763380881),(1671,73147133381172415805235314),(1672,1581086),(1673,8965959893569615552647),(1675,1089950282312065105),(1676,1058470170803527819),(1677,66498041368780108440174737),(1679,309521584070576445756839034909),(1680,1040455771018895529),(1681,1053926985334677642),(1682,7121285486749087408281),(1683,131951864700956),(1684,8855401009271242760281),(1685,842273747645841542),(1686,74962256293718160435437736),(1687,16913318012),(1689,128658296766492),(1690,1089933784066957327),(1691,1135043455740772441),(1692,133605428486346),(1693,11584825526706189361181),(1697,1117024663345430617),(1698,968376736571383955),(1699,7121289990348245041297),(1701,139102315061402),(1702,914327493124669579),(1704,1035933474257379361),(1705,136355548954703),(1706,7084207325725359611937),(1708,1085463728873414795),(1709,71031291808897980798419078),(1711,1085468127255675049)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568945,get4 s2568945 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568945 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x62e0968c7d0315 0xc2c25082e70905 0x13e40b142e78c42 0x13e61048a788907) (w 0x40263ec1850f59 0x1a92080c0030012 0x1a9205cc4730172 0x842239c47b015e)) (q (w 0x8460ee85510672 0x37c08380af02d1 0x37e1738604815f 0xe5c0a789f116b9) (w 0xa8c5ae42e78732 0x43406a809f1a1a 0xcfc5ae410b8216 0xa7c151812708f7))) (q (q (w 0x28404f816311ae 0x17b2352c8ad0216 0xb4c17984890c4a 0xcfc1a08127027a) (w 0x19c17382a316ba 0xd063c6814900d2 0xee423dc34308f5 0xb9c35280670682)) (q (w 0x1b6c01580f5004a 0x1d9c42880c30276 0x133a173c78d0e8a 0x49c26583ff0696) (w 0x22b401280f7014e 0xd0633486da804b 0xee40aa8159004a 0x19c23d806900c2)))) (q (q (q (w 0x200c2c988c8804b 0x1e340128299054e 0x2d741518cc2804b 0x42c0ad8399072e) (w 0x49a012c78d004a 0x133e0ae810b91ae 0x2f44c78c1b0db5 0xac45680a9099e)) (q (w 0x12c0ac8340817b 0xe5c5ae8039017a 0x2f623d802b0772 0xa8c5ae80d51599) (w 0x3432049c0bd0126 0x24c033839916ae 0x1d143c682e7004a 0x5fc0c181790ece))) (q (q (w 0x31f442881710f5a 0x23242c88876804b 0x454054887f0127 0x34340b0815b091e) (w 0x22b414f80670732 0xffc4818a82817b 0xa8c01c81250152 0x22b406b80d516ba)) (q (w 0x343a173c0bd08f6 0xb9c08e815b0072 0x2d72173c0bd08f6 0x3540aa83419a8e) (w 0x33745ae448f88f6 0x123c08e80390132 0x1e3405e847b05ce 0x1eb40c181790e8a))))) (q (q (q (q (w 0x9463e885102e2 0xee404c811c817b 0x246a173c14f0292 0xe401d8b5d072e) (w 0x123e23d88ad023a 0x123c0a580d50681 0x200a173c47b05ce 0x14436d80850b26)) (q (w 0x232408a80d1013e 0x47c46b80a88683 0xd040b187cb08f7 0x19c1cc8d0d0c56) (w 0x1e3445682e7053e 0x5c40c181790e8a 0x2f40128c7d10a2 0x5fc3d640258f5a))) (q (q (w 0x58a012c0250ece 0x4a40b740bd8136 0xb9e215856e82df 0x2a2012c0251131) (w 0x2d7208bc15d022e 0x7c41d44341865e 0x302a215c3af0756 0xd9c236448f8586)) (q (w 0x4fc69146a58586 0x246e07e87c08f97 0xc2c0f082c3035d 0x12c442249f1861e) (w 0x2d5e0f18544959b 0x1262605c32f0615 0xa5c0ff4c7d92b6 0x2c0038bd49987)))) (q (q (q (w 0x258e4b18c3097ab 0x20da66ecb7d13b9 0x2b8c3f64ce9855e 0x2b8e06187c08fdb) (w 0x7fa675c6cb03fd 0x5f44224cf99216 0xa445b64cfb8666 0x25960be896496db)) (q (w 0x30ea580c2251601 0x338c4204d098436 0x1ed428988b89a1b 0x28860be8a209a1f) (w 0x2fee60482bf17f5 0x34560428037014d 0x52468ec02b023d 0x348e01b80a9014e))) (q (q (w 0x1136034844d0151 0x2daa698c13d1389 0x2dae10b8389051a 0x12160ec84851515) (w 0x7b613981ed04dd 0xb8c167c0cd059d 0x8944f24d3d86da 0x29460fd8a509a7f)) (q (w 0x2d925ffc40b17fd 0x1aba6a0c391071a 0x120a256c4a9095a 0x2732241c03b0132) (w 0x7e4009823705be 0x4241d780af020e 0xa1c4ec401382da 0x7e61d683ab0506)))))) (q (q (q (q (q (w 0x8de223844912e9 0x339a16fc1770e0d 0xeaa223c32f0672 0x20c15440138026) (w 0x88c224c58104ee 0x237e46f83aa8e0f 0xc1413b80511881 0x27660c28896939b)) (q (w 0x310607d80fd0db9 0x351e41d831d1049 0x352642981770f1d 0x207c3d680251579) (w 0x91e31482469a9f 0xd5a6abc41b0aed 0x2ace4a2871b1566 0x14dc6aec94706f9))) (q (q (w 0xa5c5454537855e 0x12644ad8c309ac3 0x1d726b1c4b501ca 0x25623aec37d025a) (w 0x11624abcc3112ae 0x116624c849b08e2 0x1262238c40b1559 0x189c4674d65886e)) (q (w 0x2ec26b4c31d1acf 0x12d41964bb18332 0x9cc100890a865b 0x3d44864d6b844a) (w 0xc6c0be87f2921b 0x4842018a008fe7 0x4d40ad4403823a 0x27604e80bc9403)))) (q (q (q (w 0xc2a05ec0d70245 0x2a26b6c32f056e 0x312c55e4d6f833e 0x275c2714d7181de) (w 0x357c45c49d789be 0xf342c54d738446 0x1274302856f0bde 0xe9c53f85550a1e)) (q (w 0xb140e08d5f1ae6 0x127602a82230602 0x2b7c2c0824b0e0d 0xac24e8627060a) (w 0x1be224ec24700a2 0x357c13785ef8522 0x33ec3d14707856e 0x327a56fc3330ebe))) (q (q (w 0x1a9460e4d738c4e 0xb146b981ff1216 0x3f41808c19060a 0x108417343019a56) (w 0x1a962ce81fe85cf 0x225a60ec2230e0d 0x32d41d64d2b9a52 0x127413b4d75909e)) (q (w 0x188418083050446 0x112c22288968603 0x189c1808ca2888b 0x112e112856a8603) (w 0x127641b85911051 0x35de465859110f1 0x30ea6bcc4af1699 0x12626bdc203138a))))) (q (q (q (q (w 0x6c26bec4b101ca 0x357451e4d7f8192 0xc06180830e9abb 0x2d141db8cc713f1) (w 0x16c28149f9858a 0xe3406e8cb30596 0x91c6b682e9144e 0x21e44358869095e)) (q (w 0x331c5448a0f0c4e 0x2fbc19c8be48597 0x283c54482450596 0x21ac0558cc70a26) (w 0x188c31389f910f2 0x1df41c88a5a8597 0xc445338bef03ce 0x303407a8313065e))) (q (q (w 0xb144fc82cb135a 0x188c43d82471082 0x21e44358869095e 0xe4448742cb8c4e) (w 0xce45338bef0efa 0x26b612388410626 0x27e61e884530929 0x175448c86c118ca)) (q (w 0x2a445188c3d0d2e 0x243c1b88391071a 0x1df40ca82c50156 0xb2c3ad832b14ce) (w 0x21e44358869095e 0x2104311887b0c4e 0x159c2814a5b848e 0x150c28a813d141e)))) (q (q (q (w 0x83450680dd0066 0x91c420819503b6 0x34c41a84195981a 0x296c60683b7032a) (w 0x1d6c1958a670efa 0x21ac43484af0596 0x188c43d82471082 0x27fa0cac62710f2)) (q (w 0xb1407e831108ca 0x11945de41db832a 0x243c1b8824109ca 0x12fc1958a670efa) (w 0x2cea165c2471082 0x2d1418889ad0a7a 0x1d6c66c8be701f2 0x6540ed80ab0596))) (q (q (w 0xb14435887b10f2 0xc420cac6270c46 0xb145558c5f1af6 0x32c5448a0f048a) (w 0xcc50641db98ca 0xb46894035806a 0x21c419688788597 0x91461e89190676)) (q (w 0x4a45078a89138a 0x244434b88db1442 0x5f43da890b03fe 0x3f43ad88690f3e) (w 0xd41628a0d01ea 0x21d41658c0d0626 0x22e2196c2471082 0xcb60ca832d03ce))))))) (q (q (q (q (q (q (w 0x243e0ca81e31939 0x315c1d680db03fd 0x5dc0b488db0d2e 0x4a4567877d0f3e) (w 0x2104162848f06de 0x22e206dc0dd048e 0x1f1a247c195121e 0x28c2487c97f12ce)) (q (w 0x1754434817d096a 0x1f1c0ed80fb0f3e 0xdc4123884110de 0x76e43c82c5121e) (w 0x1d6c0ed8c370201 0x91461e83390676 0x243c1b882e901b6 0x123c50687f90626))) (q (q (w 0xcb40ca82c510ea 0x6561b28b7081b7 0x104a0edc1c71701 0x12bc283432d83ca) (w 0xc06180830886cb 0x1c32124c5270491 0xd0c1dc43099a96 0x24555448f8546)) (q (w 0x24660828cfa921f 0x289a247c19f091d 0x1458d4967865e 0x8461528210935b) (w 0x1f2a4c1c3c71305 0x26cc64147cb8012 0x7ae0c181ea944f 0x62a337c1a90cdd)))) (q (q (q (w 0x1474528417782ee 0x29460cc8d228317 0x273252dc3211ac5 0xef405c436786ce) (w 0xed60cc83b48173 0x2aa215c1a70855 0xf2c4c140ab8be6 0x260e0048b908797)) (q (w 0x5aa1dac13b0769 0x1c413f88e391c6 0x27362648bfc80e3 0x2aae1a1833f000d) (w 0x2fba567c4af156d 0x1e5a1c7c393071e 0x24f41b249eb93d6 0x1e6c3d183ab127b))) (q (q (w 0x2cee12d84229637 0x1ec2331c2790cc5 0x250c3bb48e191c2 0x250e27284eb09be) (w 0x174a127c24f02bd 0x29b25c0c4690592 0x240434a6d8402 0xb5c05b4b91800a)) (q (w 0x2ef65e3885285af 0x20225e3c9eb0f5d 0xc744654be59a8e 0x17c25f3c81d109e) (w 0xc744ac44898912 0x30360798a528be3 0x1eaa4e9c8f113a5 0x3cc0674c019802))))) (q (q (q (q (w 0x1ddc1c2883c819f 0xa5c2f7499d933a 0x21e42cd88bc8bdf 0x25061bc894098af) (w 0x9262b482490ae1 0x256e17e895b0935 0x234262fc2ab12d5 0xd6c1af8379055e)) (q (w 0x141c502850486bf 0x15262a4884e940b 0x174a632c4c90941 0x137458b80c3036a) (w 0x1194534840f0942 0x89c2244c839a72 0x142c21f8c788893 0x8c43374c9d8a0e))) (q (q (w 0x19be1ac83570092 0x1d363a6832b0f5d 0x2ca11cc3ed0471 0xfb625384af17fa) (w 0x3366147829516cd 0x47267dc62515bd 0x314060836116fe 0x34427b86e49a27)) (q (w 0x33ec66c870d1732 0x123a372c62502e2 0x1f2c52947958f2a 0x2e6409a8ae50072) (w 0x25467247cb99b2 0x18b422685890b7a 0xd1c101820d0782 0x4d46898ae50f96)))) (q (q (q (w 0x1b940e087a51732 0x33643ca870d0072 0x163c3d5409582e2 0x1a42088b92868f) (w 0xca436680d102b6 0x1c343d180850106 0xca65ee81710f2a 0x344101810b02bd)) (q (w 0x1e945cc8275026a 0xca466c8039014e 0x33643ca870d012a 0x18ac4c9409582e2) (w 0x25466c8bdd15be 0x2b7c1c581888217 0x106c27643298f46 0x42e0e1810a8783))) (q (q (w 0x1e9c56f862b068d 0x18a42c2834c868f 0x1b3456f82470772 0x5c41a38a471356) (w 0x2b7a085c3290216 0x1e8a085c10b0532 0x2dba085c10b0312 0x2d9a0c4c3b9067e)) (q (w 0x1e540c483870712 0x70c04a41898532 0x62438640958216 0x30820c4c1710216) (w 0x33641b486cd17f6 0x2f743778ac7053a 0xca61a98257122a 0x62404a8ce11326)))))) (q (q (q (q (q (w 0xaf46098402868f 0xdac4e2815f00d2 0xd1c14e813d02b6 0x42c3d2817101aa) (w 0x2540c48ce10dda 0x2db46078252868f 0x85c03382551872 0x1bb41a38cd916ce)) (q (w 0x254670832902e2 0x34450042538312 0x4740188c0884ab 0x24545638b7d0d9a) (w 0x120c4c9835304ae 0x338437687a5053a 0x2f744c9432981aa 0xca667083290c46))) (q (q (w 0x2141a3c0371525 0x33645b38c390d9a 0x338412986ed0652 0x5c408580950312) (w 0x494175811e812b 0x1df41bb88408217 0x94e01a83e28313 0x7743fc820d0a85)) (q (w 0x1dd4123877885d7 0x2a02194c3210656 0x10cc47c434d867a 0x1b3c32c86c50932) (w 0x8e4283438991b6 0x1b3c1d683ab0a12 0x195c46d86510d2e 0xca43a5423986ee)))) (q (q (q (w 0xb1c061896a8653 0x120e28982b2889b 0x13b61bb89db05bd 0x16260368c8d1049) (w 0x30c400c80470001 0x24ac0b480af05f6 0x1c4c32f864b0d0e 0x21542eb8b4d0bf2)) (q (w 0x12fc3df883f0c46 0x16222c7c0e11232 0x1a1c49582fb1862 0x15222c4c0e10cbe) (w 0x162436c850b0b1e 0x1fb44058853097e 0x15222c4c7571232 0x1a4c2eb88550c46))) (q (q (w 0xfc4239458f8e26 0x41c17d801900ee 0x1a1c49581690212 0x10542c7865f0c96) (w 0x20fc423850b0a0e 0x38448c84bf0f7e 0x24ac13282fa820f 0x41c36c865f0d0e)) (q (w 0x1d5c070858903fe 0x41e3f6880b10a6 0x42607980f70f81 0x2b921f8c4651519) (w 0xe1c2454473923e 0x16dc5e083ce8917 0x118c3fb8986897f 0x163e30083008b13))))) (q (q (q (q (w 0x224a2dbc4af0929 0x1a4e44188bd158a 0xc3c188820d17e1 0x27643d546e58a4a) (w 0x1d2e0028b628ddb 0x16f23cac32f19a1 0x1df23d2c429085e 0x1f2e3c587a78b22)) (q (w 0x298c3b648838c4e 0x70c50148f98252 0x261e69c80b2922b 0x14457389970b31) (w 0x1e04055805900ae 0x264e00188830f1e 0x26ae3be85970f11 0x165c3be49d9881e))) (q (q (w 0x10bc54d89aa93b7 0x264c4ec84df13ae 0x1e2c3c080ab0c46 0xc441878f0f4e) (w 0x1fd453983a09327 0x188c0f18c1d12fe 0x1e04055864d0c56 0x1e2c00188830f1e)) (q (w 0x19323c2c7850f4e 0x11e402887f5932e 0x220c3c787810156 0x2894268497f8006) (w 0x15c407c84a30942 0x12bc5c387890166 0x25fc49b89db094e 0x1e443c088830f1e)))) (q (q (q (w 0x1e144ce89930f1a 0x1e2c311862b0ef2 0x32f41ab45718f4e 0x2e1c189863f0166) (w 0x24dc52a8723095e 0x84c02b84790c1e 0x1e143bb899d0ae2 0x1e3c4c9878d1742)) (q (w 0x188c3c887811106 0x1e9c3c5862b0ef2 0x16c02a87f480af 0x1e3c3c080ab00ae) (w 0x267202bc0031106 0x1e3202dc37106da 0x1db44f78a63130e 0x11e409481410eee))) (q (q (w 0x1a5c46d868913b2 0x15c5ed87750756 0x139431587791106 0x275a23cc7a70f16) (w 0x267426b81410d86 0x188c272847906e2 0x1e9c3c5862b0ef2 0x88c114859888f3)) (q (w 0x188c3158779133a 0x26744bd87a70f16 0x18ac3bc862306e2 0x1e2226bc7a70f16) (w 0x165c0418c07044e 0x4cc3b9877d1786 0xeac34f86d50a12 0x1de402b8bdb09ae)))))))) (q (q (q (q (q (q (q (w 0x1e0423c88830c56 0x18ac38687a70f16 0x2ca02bc7a70f16 0xb042e9447994d2) (w 0x16e42a044d788d6 0x79459b82750ae3 0x13743098a648b33 0xacc2358a1d0b9a)) (q (w 0xc4c4258bda8c27 0x220c30946c39106 0xfa42158c788f0b 0x114c15584950cf2) (w 0x1dec3c187e506d6 0x1e3c3c084af0f22 0x1a1c36088f91106 0x1c241b886a10cbe))) (q (q (w 0x17e451888f70e26 0xedc3ba8bdb159e 0x1b9c3bc870d0c46 0x12bc31580570f0a) (w 0x10ae441878f0f02 0xc3c3c381e10d49 0x2f6c352c0f51502 0x267451883130652)) (q (w 0x1de438686230856 0x18ac02b87850dce 0x220c3c78781095e 0xc4c35283288857) (w 0x31a2352c8830f1e 0x142c02483e90162 0xd5c24a849706ca 0x1a2436086d506b2)))) (q (q (q (w 0x2c625786970d3e 0x2c44ac86a517b5 0x1dbc3c18777133a 0x188c3c880110ef6) (w 0x1b9c3bc87810e1a 0x1e3c31580570f0a 0x114c2e782ab1106 0x2c621585d50b9a)) (q (w 0x73c29983d11915 0x23ac33c849519be 0x1a5c34d89510d82 0x1e04257862b0ef2) (w 0x62a352c8830f1e 0x125466f853307d6 0x1a1c36088eb0cf2 0x141c36c86cf0da6))) (q (q (w 0xeac1d783830c12 0xedc3ba8bdb0d4a 0x173415584530162 0x10ac2ea85dd0b9e) (w 0x220c3c7876f095e 0x1c3431187910b46 0x1e1437387790f02 0x29a2058c62b00ae)) (q (w 0x2c4059846511ea 0x1e1437388830c46 0x79437140b180ae 0x8345e643b7966e) (w 0x2c43e5442b8a82 0x101410785588163 0x2c428989aa841f 0xebc59d8abc8163))))) (q (q (q (q (w 0x1016350865f0d0e 0x1e3a299c0f50dcd 0x17363c088830b5a 0x11a623489050949) (w 0x11e2058c0b111a9 0x305a23cc4a7095e 0x182636486c10d42 0x1a9607980f70dcd)) (q (w 0x1b8e02b84670dcd 0x2d8437186b111a9 0x12bc5c380b30d4a 0x129c441878f00ae) (w 0x1dd45ed84048d4b 0x1a943c046e39106 0x1dbe31587ca8d4b 0x2ca2e6c6a50b99))) (q (q (w 0x78c37386e30a32 0x143c69982750b32 0x1a841d78b0104f2 0x2adc4ce871309ca) (w 0x1e445d08acb0bf2 0x17343c586230f02 0x1e3c058878d00ae 0x1db43bc86a51106)) (q (w 0x26bc29989f08a33 0x3d43a5453380ae 0x1dee05587808dc7 0x1b8c37380f1164a) (w 0xc4c1948bdb0a66 0x15c441878f0a32 0x24da28cc7790162 0x1e3c3c8899d0fca)))) (q (q (q (w 0x1a94058878d1106 0x188c69345338f02 0x3c418580c90a66 0xc4c02b86e70d86) (w 0x220c5ed878f0652 0x16743c345338ef2 0xc4c3b985331502 0x220c5ed878f0652)) (q (w 0x146432645338ef2 0x1a8458089aa8a33 0x2b2c2fc899d0e26 0x2c43c687911742) (w 0x1dcc35288830f1e 0x1e2a099c7790266 0x1de409986230b9a 0x14cc0f1877a8267))) (q (q (w 0x1b9c4b389af0bc2 0xc4c1948bdb1832 0x220c3c785190266 0x1c343bc80b100ae) (w 0x16bc3fd40578ede 0xe6400640b18b52 0x1bc1384133872e 0x21da037c16d02d2)) (q (w 0x66408b43298b3e 0xca61948802822f 0x232228cc3ad10a1 0xac4854533853a) (w 0xc8417d459d8062 0x1f9412087668b53 0x119c44c851106f2 0x1b6c1e78851119e)))))) (q (q (q (q (q (w 0x2a7454a862b0c4e 0x33b446888ad1176 0x22fc120caa50652 0x1eb2288c8891072) (w 0xaac4b580dd02da 0x1a5c46d868906ae 0xc4c03682130756 0x78c442827504de)) (q (w 0x33c22d7c3290a2e 0x14621bec37d128e 0x207a28cc2790536 0xeac18988851ad2) (w 0x166c34b88c91176 0x9e41ad86890b22 0x17361948af306f2 0x21442c8862b1191))) (q (q (w 0xca22e6c8770b9a 0x188c46845198a32 0x17ac24845cd8b9a 0xd0619c83408923) (w 0x20e457282e308dd 0x2a2c1718b5c8bd7 0x1936194822515ca 0x1d9c40f83411649)) (q (w 0xca406e80e301de 0x17362e688388683 0x25aa352c4af1acd 0x256441c46c385c2) (w 0x1b9e01283291602 0x207c44285b10155 0x21443738313063a 0x277a2d8c3290c56)))) (q (q (q (w 0x78c055476f83c6 0x1104299477383c2 0xaa2220c3291a2e 0x14ce12581c3070e) (w 0x10d446486a51465 0x353c43b8591086e 0x207c3d6802501de 0x20e451282408d4b)) (q (w 0x9d44f48a43160a 0x5b462c806d0e8a 0x188c29587ad004a 0xca443b85911192) (w 0x84c2e6424197a2 0x59c2e6c27313d2 0x1eb4012832900da 0x119c55386da8ef7))) (q (q (w 0x22b4096878d0fee 0x89469e8ae48db7 0x1dec0b586db1072 0x37425184a107b6) (w 0x21dc2c888c90482 0x1eb401283291432 0x906352888917a2 0x94429c85bd0c59)) (q (w 0x10941738b6b03b6 0x2f74112864d04de 0x1e32326cbd10652 0x193441c812d08e2) (w 0x1d9c47884c70992 0x94456816b1256 0x222440f8bd10f5a 0x16c2238c2410d4a))))) (q (q (q (q (w 0x188c36c88d10d42 0x164421a88c90a16 0x16444648d67004a 0x904253847110ee) (w 0x16c4467424197a2 0x11c631188d10c4e 0x1a5c43b85911192 0x9065e8824111b6)) (q (w 0x236c288834102d9 0x1b9c1bc86970b5e 0x1eb4012862311a2 0x2214189824710a2) (w 0x20e410d827500da 0x9040f1826f044a 0x2404049832917a2 0xd06219895e8483))) (q (q (w 0x5ac46d869708e1 0x942e6832888e3 0x144403684708a23 0x21dc5e885911192) (w 0x1eb401282410252 0x8f41fa81fc8483 0x2340478475083a 0x21dc68b81eb0a36)) (q (w 0x1d1445588630fbe 0xa5c5ae82d5053a 0x146432d86470522 0x5ac46d8697075e) (w 0xca414d88510f5a 0x34d41208279004a 0xca414e87450f5a 0x3352049c0930482)))) (q (q (q (w 0x142c28483f5002a 0x24d432386d5011e 0x26941bc869d0d3e 0x218c3ef862311a2) (w 0x24c13c80251156 0x1cc14d88510882 0x1644464829d0e8a 0x21dc3d682410652)) (q (w 0xa5c1488b5d0bd6 0x4a443b85911192 0x2f4412083290126 0x82c1008542802b) (w 0x23e0f28c08804b 0x2262049c24b1865 0x2df45b94015802a 0x1c1c6b08291184a))) (q (q (w 0x78c13782471092 0x3094049836883fb 0x25e2049c1e304de 0x7f6123822503fa) (w 0xaa211ec05115c5 0x91c2b7887d0b6a 0x30945bf81e304de 0x1f044cb80550106)) (q (w 0xa745964241848e 0x2442080870653 0x78c4cb826f0482 0x23f41b24241848e) (w 0x1384272884515be 0x2ddc61a856710a6 0x210c10d80dd184a 0x30c06381e31846))))))) (q (q (q (q (q (q (w 0x89c3cd87c101e2 0x906123896b0482 0xca439a43f580da 0x9d4120884100e6) (w 0x91c0f1879b07ea 0x1cd40bd816c8483 0x213c24c829d086e 0x1c242c8865f0d82)) (q (w 0x214c25a85fb0e26 0x210c2a38c351082 0x150c2a2879b0eae 0xac07a8adb11fe) (w 0x9040018b9f0066 0x25ac61280dd0626 0x9060fe81e3048e 0x26442fa84331795))) (q (q (w 0x2154039817b0bae 0x91c14e86230e6a 0x150c596854701c6 0x1f045cf80331082) (w 0x7f400a81e30ffe 0x2642194c2471086 0x265403683d11232 0xd44536820d04ea)) (q (w 0x91c15c80c50bc2 0x41412081fd03c6 0x1ffc080832887eb 0x210c0fe81e307ea) (w 0x1e6c2f98105048e 0x17bc4bc4101848e 0x214c31389788653 0x210c56682470202)))) (q (q (q (w 0xae41944101848e 0x91c3f782411092 0x197c0b88c588653 0x170c3bc870302b6) (w 0x215428685d70eba 0x8f4025873510a6 0x188c4208b7700da 0x1e6c4cb829d0c4e)) (q (w 0xb9406e82270892 0x1ffc0d981c705c6 0x78c27c832905a2 0x5412082ab104a) (w 0x7f408087570dc6 0x342211ec2470fde 0x221413782e10672 0x21240808757047a))) (q (q (w 0x91c3f7824103c6 0x2e5410682188203 0x78c123888504de 0x2dcc12689888433) (w 0xaec10c820b0486 0x91c4248b7b0a26 0x15b2105c24103c6 0x6fc22480550b66)) (q (w 0x2a7460f86f90572 0x78c12388490d96 0x7f410584f90482 0x175c6214219932e) (w 0x5ec429885502da 0x1d5c31386230e6a 0x2c5c07c84490106 0x1ffc60c879b01ba))))) (q (q (q (q (w 0x212437c82b905c2 0x5412082ab03c6 0x1b412381fd0416 0xa3c5c882d082f7) (w 0x864286817b038e 0x82c27c8241132e 0x246c3ff417b83fa 0x5ec11382430572)) (q (w 0x78c123884909f2 0x5ee105824103fa 0x13443ff80c9161d 0x4040bd88850dee) (w 0x21240fe82410416 0x40612387ef03c6 0x28220bdc2471892 0x91c11681bd01e2))) (q (q (w 0x221415d85ee83fb 0x16443b2420b984a 0x11943d942198eb6 0x2212116c0150baa) (w 0x2a943ea423d8626 0x2b459842418a26 0x2b615786870c7e 0x1d7a168cb790029)) (q (w 0x2c7400a432999fa 0xfd625f8c828673 0xca43ab862b0431 0x11065fb87308653) (w 0x21aa238cc6b0e8d 0x207225ac79f1472 0x215a270c76501ca 0x14a466544f98b3e)))) (q (q (q (w 0x146607780b28a23 0x2be46b58b8517ad 0x15fc55e4529844a 0x1ebc5878d491116) (w 0x78c58b8821059e 0x9bc4c481cf005a 0x92c128839100aa 0x22c45eb8bb9136e)) (q (w 0xaac57c836d18ae 0x14a4036822506de 0xb46b08d52805b 0xb6112887918ae) (w 0x21e445887071aa5 0x129c28d889a84a3 0x214c3f987690246 0xb942c888cb0c56))) (q (q (w 0x94441089dd19ba 0xaac112887916f2 0x315c3a387af0b3a 0x9a4042802f0046) (w 0xd8c0648bdd0de6 0xb4028812900da 0x214c0c088e28247 0x9e42998b5f04a3)) (q (w 0x1ebc0438b911396 0x14409488b100da 0x48c1b48371005a 0x2d6a134c747044a) (w 0xb40288269010a 0x89414e8b7084d3 0x9421b1c269005a 0x2e444e582790536)))))) (q (q (q (q (q (w 0x1b413483630e8e 0x48c1b483710252 0x2eec01687af044a 0x94656180148247) (w 0x49a134c6150d51 0x8361078559041a 0x197c3608d651579 0x83e07786d90d9e)) (q (w 0x7fa080c1010e1d 0x14dc3be436395ca 0x21ec3ad880f1052 0xe345f745298f3e) (w 0x2a642f48bea8a67 0x15fe3118d2e8adb 0xa7439f8181134a 0x22e42cf81ff04f2))) (q (q (w 0x15fa0c0c8330b36 0x19ba2bfc8b906f2 0x16be0fb82af062a 0x5b421b84351465) (w 0x38c25885b18712 0x2ac3138c568b67 0x167c0ff88b903c2 0x17861488be08b9b)) (q (w 0x1b6415b86a10301 0x110c1978693060e 0xa7414b873f189a 0x22f405580f50bc2) (w 0x7fc2cb88b70c4e 0x16cc3b088b90b3e 0x6062cd814d192a 0x9c436c86a103f1)))) (q (q (q (w 0x15fc221851b0d26 0x89404288330e7e 0x440c0826f04ea 0x189c45e80ab095e) (w 0x227c42e87d31172 0x32542cf81ff029a 0x17342cb859b116e 0x1a0c62c414d992a)) (q (w 0x20c02e41818886 0xade4c4801480bb 0x522b2c5650f5d 0xaec00a446588ca) (w 0xafe15f80148577 0x52160c2c10029 0x173c00a457f8bce 0x173e2e880148b9b))) (q (q (w 0x17b2289c5130029 0x247c00a45d18b7e 0x143e2df850e8bcf 0x522e4c5c90029) (w 0x117400a45cb8b96 0x1186230801488bb 0xb4a235c46b0029 0xb1400a42d38b7e)) (q (w 0xb362df82cc858b 0x52164c2c90029 0x27ec00a42c7858e 0x145e2df85168bd3) (w 0x522f5ca1d0029 0x283400a45ed94ca 0x185654c80148be7 0x52326ca970029))))) (q (q (q (q (w 0x1c5400a465b91de 0x1a4e38b80148d07 0x52352ca9b0029 0x1ecc00a46db929a) (w 0x1bce2df87508dcf 0x5238acac90029 0x2c7c00a47179642 0x1cfe2df87fe8e6b)) (q (w 0x2ca23a2ca070029 0x16fc59147518b7e 0x1d7e4f380148ebb 0x5230ec5bf0c39) (w 0x2fa400a476196ea 0x1dee5a280148ecf 0x523c0ca7b0029 0x2d5400a478397fa))) (q (q (w 0x1e1e2df8bf48f0b 0x523c6c5bf1169 0x2a8400a478f8ff2 0x1ece58c80148f5b) (w 0x523eacc370029 0xfec00a47df98aa 0x1006200801487f7 0x523f7cc530029)) (q (w 0x31d400a47f3950a 0x1fe648780148feb 0x523fdca770029 0x199c00a47ff95ce) (w 0x88611080148ccf 0x2772401c8d90029 0x2fac00a481f8b7e 0x210e2df8a269073)))) (q (q (q (w 0x29e2424c5bf1971 0x297400a484b8b7e 0x13462df84d090a3 0x155a431c9830029) (w 0xacc00a45578b7e 0x21de69c80148567 0x52441c93b0029 0x16fc5c747a18f42)) (q (w 0x226650780149113 0x37a236c5bf08d9 0x16fc66e40df8b7e 0x22b62df8c989157) (w 0x52458cb7b0029 0x36c00a48b59512 0x1af62df86bc81b7 0x5245bc9cd0029))) (q (q (w 0xb2c00a45d38ba6 0x22ee4be80148597 0x76a01ac0350029 0xbac00a41db8b7e) (w 0xd7e2df835e85d7 0x521f6c3ed0029 0x94c00a48bd9702 0x122e245801484a7)) (q (w 0x5226bc4d70029 0x11a400a44838906 0x12fe25f801488d3 0x1b8a3a5c5bf0e95) (w 0x11cc00a46e38b7e 0x22fe50b801488e7 0xb3a226c44d0029 0x184c00a42cf8b7e))))))))) (q (q (q (q (q (q (q (q (w 0xfc61f880148b7f 0x52105c20b0029 0x262c00a46139022 0x90612080149023) (w 0x521fac3f50029 0x15b400a48c99a1e 0x15b64898836802b 0x2b42266c4cd12d1)) (q (w 0x11945c448cf8b72 0x23662b9861091a3 0x2a3b8c31d0ee1 0x20d2471c295051e) (w 0x1ea2477c8290b2e 0x18323c4c78902f2 0xf062eb8ab50782 0x23d6306823b0c71))) (q (q (w 0x23e665484b1146d 0x204a2b1c5630ea5 0x1d4e3ba879702f2 0x1faa47eca6b0e61) (w 0xa9c14c881d0b26 0x202a3f5c2db1016 0x2416530890185b6 0x1fac053490b81aa)) (q (w 0xee448047eb82e2 0x243e3a9817102aa 0x202c1dc814f17d9 0xffc1e782db08fe) (w 0x5c440b890f024e 0x26e04d8753085a 0x274480839714c1 0x5c440b812711ae)))) (q (q (q (w 0x26c04f890b0ea6 0x2763a981710fd6 0x5c401580410249 0x11fc60d87b888ff) (w 0x202c1dc81570296 0x27404b80d105b6 0x1ee204bc1710ea6 0x11fe02880c30056)) (q (w 0x26c04b84cf023a 0x2743a98171102e 0x5c40208126812f 0x5c448780a88137) (w 0x354482809b012e 0x58a04bc7530136 0xd0c530892108f6 0x1d4c0b88817067e))) (q (q (w 0x2afc03381190226 0x26e04b87531202 0x1d4c0338abf1201 0x11fc0ad409d812e) (w 0xd0c5308921013e 0x4343a98171067e 0x25e04b809d1202 0x2984054887f160d)) (q (w 0x42c06b82db1016 0x26c04e8097023e 0x25e3a98171102e 0xd2204dc9211201) (w 0x26c3a9409d85d2 0x1d4a04dc0970072 0x25c01d88170fee 0x45453083b885d3))))) (q (q (q (q (w 0x11fe3a9817101aa 0x19c04c8abf0771 0x202c23f82e902c6 0x5c404b809b05b6) (w 0x25e2b188fd0ea6 0x31c204cc3131345 0x17ec5dd409b8a26 0x85c0f642db8e26)) (q (w 0x23b41d541ed8382 0x21e442082e98bee 0xc74174447f9a1a 0xdec2ba861085d3) (w 0xf6435986650cc2 0x7d60fa83eb0042 0xbde17c86ab05ed 0xf6619f83430015))) (q (q (w 0x2c1a1f5c3f91655 0x3143f743f98c46 0xace38b83390566 0x300c40d85951031) (w 0x13043c187a10f72 0xce416484650c9e 0x6822b1c8170566 0x110405080a314c2)) (q (w 0x37403684a50052 0x1e5c04b816902d6 0x129c28386cf11b6 0x10a42188783116e) (w 0x4f40a084fd0ebe 0x25c2f685630252 0x205c159873508ca 0x5a20d0c68309ca)))) (q (q (q (w 0x1b6460a865f01ba 0x204c0d0850709e6 0x1d7c3cb8783094e 0xacc23280970282) (w 0x17b20d0c4e5102e 0x1194341856307f2 0xfe409481a087f3 0x1d7c02087828343)) (q (w 0xacc0d084dd0282 0x105a0d0c465102e 0x14242838bad0972 0x20621fcc6cf0e32) (w 0x144c57d44298b36 0x686407867b0342 0x1e405a895d02d5 0x25d41e186370d72))) (q (q (w 0x3a607480ed0d5e 0x105407484e70a75 0x20541b28a590a16 0x2cc04b880d0f6e) (w 0xf243c040e98342 0x188c2fa85ed0a8e 0x125422988390baa 0x1b3c36986c111d6)) (q (w 0x189c410896f01d2 0x10a40d080b30a26 0x204c4048591103a 0x145d381e881d3) (w 0x1a4c41c87b30a22 0x2a942a783cf08c2 0xb4432d8207169e 0xf441eb88190a26)))))) (q (q (q (q (q (w 0x684059881701d2 0x2fe43748a8e81d3 0x2084406881518de 0xf5e17182cc840f) (w 0x2f9441486270e51 0x10c617e82fb055e 0x12e664d84af1775 0x2d2a279c4b310d5)) (q (w 0x14ee34f86d50a0e 0x158e12388ab0771 0x15d64ce89fd10a9 0x21ba330c93d1789) (w 0x166c437466598da 0x22a42c8886e8cf7 0x1a4e22581fe8d07 0x112c452859710dd))) (q (q (w 0x112e33285270a46 0x72c45d86531351 0x229448483568ca7 0x2cc43408ab3128a) (w 0x1584329878d055e 0x73c33286cb102e 0x189c33d88a10a82 0xde429385250a46)) (q (w 0x1fa45b9844b1062 0x188c0e581c9038a 0xc7425785ac838b 0x72e07e874a8393) (w 0x37a0e2c1c50d05 0x37e07c833d0992 0x7160e2862b0d05 0x1b406e816f1821)))) (q (q (q (w 0x112e6aa87ce82df 0x148e24b89610bf5 0x13e027805902b9 0x2092292c88d11a5) (w 0x1c32293c575133a 0x269a027c171009e 0x23c4032c0650336 0x40c087813b038a)) (q (w 0x43e123800301fe 0xf3c22d87f70a41 0x3fc0818065007a 0xf60e282470006) (w 0xbca032c1c5155d 0x1b6c16984f70ba2 0x18a42f482470ea2 0xfc1e483fd00d6))) (q (q (w 0x1840cd815f02b6 0x56c031804d0016 0x40c088803d00ca 0x91c00180ff0336) (w 0xf6201ec1c5021e 0x66c01e81271416 0x43c123800301fe 0xa34651403d838a)) (q (w 0x328a01fc19b0772 0xee406a800b0526 0xfc0e2819b021a 0xc07f803d021a) (w 0x1546a64003848e 0x194651829309be 0x4ec01e800302ae 0x33dc0ff40038c56))))) (q (q (q (q (w 0x17ec2eb8524807b 0x102c379403f8bee 0x7141e7404d879a 0x1ae0e2890280c7) (w 0x26fa087c1c511e1 0x71430a4111838a 0x360e2800c82af 0x1a005c1c50015)) (q (w 0x7142604007838a 0xf360e288d6851b 0x132a1e7c1c50fed 0x71454143d9838a) (w 0x13060e286f887fb 0x2c3a265c1c509dd 0x7145af44ef838a 0x14960e28b648a43))) (q (q (w 0x30122b0c1c517e1 0x7145f14575838a 0x18560e28c148ba3 0x1fba329c1c51851) (w 0x71461d4665838a 0x1a0e0e28aac8cf7 0x220a1dac1c50769 0x71465646ab838a)) (q (w 0x1b6e0e287a08d67 0x11ea379c1c510fd 0x7145ea447b838a 0x133e0e284ce8df3) (w 0x350238bc1c518f5 0x714121474b838a 0x100e0e284028487 0x1c1a3a8c1c517e5)))) (q (q (q (w 0x7145554707838a 0x17be0e285ee8ea7 0x4ca25fc1c5097d 0x7142c44133838a) (w 0xfd60e283f48b13 0x82a00ac1c50029 0x714120420b838a 0x1d7e0e288e28483)) (q (w 0xaca3d0c1c513a5 0x3942d441c5838a 0xa6e14d897681cb 0xace1de83bf15fd) (w 0x219a2d4c59710ad 0x4dc0af47eb8c46 0xe7c28847ef879e 0x144c41c8811174e))) (q (q (w 0x2564413451188ca 0xacc28847f79602 0xc743fb86970e4a 0x188c41f886510ce) (w 0x16a442f862b0c4e 0x25642d789a48567 0x18ac41f451186f2 0x189c4324811830a)) (q (w 0x18ac433883f0be2 0xa744f488270c46 0x1b403986a10e6e 0x3bc63f8d710d92) (w 0x216c40882b310b2 0x16a442f83bd0776 0x13e43f842b390ae 0xfd2159c2b31023))))))) (q (q (q (q (q (q (w 0x2a943c28063091a 0x1e721fac5130c9a 0x166c42b42b38566 0xace159864d90ba) (w 0x217a3c2c59b10b9 0xeec2db48178b2e 0x164443045b7877a 0x2f32159c8570566)) (q (w 0x1fcc5c184850ea2 0x144c04d82250c42 0x21842c888568137 0x21743ff885e8fe7) (w 0x209e02c859b0b2e 0x209c2f4840f102d 0x193240bc8570faa 0x28a413c7f307ea))) (q (q (w 0x108421387370d66 0xce439a851b0052 0x129c25288570822 0x2ac43c180fd0a2a) (w 0x216c159880d07e2 0x21dc3f9879d102e 0x209c23284dd0252 0x3ec23489ac8147)) (q (w 0x203405186950823 0x2032051c8170566 0x50a208c2b30822 0x19942f9861509ea) (w 0x203434a89ff01fa 0x28c40b84650566 0x25c41b240a38822 0x144c49941438b6e)))) (q (q (q (w 0x203440888570f0a 0x217a208c7f30566 0x1faa208c4110b52 0x2034123883f0c12) (w 0x16dc0a184af0566 0xc4c105864c8287 0x21640c287f30286 0x20fc42d879d0146)) (q (w 0x2044159880d048e 0x28c20888648147 0x50e14b82748147 0x218214bc4e50a09) (w 0x2c9431387f10b26 0x12c44328759067a 0x341c24a85b701ba 0x20341de83bb10b2))) (q (q (w 0xddc69d43bb8566 0x102c08884dc86ef 0x109e3778a3e8823 0x37414e8c590e6d) (w 0x1e740c28b25110a 0xacc4068247107e 0x1faa24ac64d10b6 0x218424a83130fee)) (q (w 0x20fc3ce81850b22 0x216c159880d048e 0x16a442f84f90fe2 0x1c0c350865f10ae) (w 0xef41df82ab0b8e 0x198c0b640a38146 0xef6350865f075e 0x265c13c806d1345))))) (q (q (q (q (w 0x3ec34a82270b02 0xef436483bb15b6 0x25ac61280dd0626 0x20fc3ce81850146) (w 0x20340f1885b048e 0x193427c87f10566 0x317a051c5a910be 0x4fc0d742b381ba)) (q (w 0x6be0f08ced1ab6 0x162c0e085590f01 0x50e0ec81428777 0x19ea1dfc5330d55) (w 0x28844344495865e 0x23a40b544b18eb6 0x17e42ec818a89f3 0x153c2a145338bf6))) (q (q (w 0xf843588ad30222 0x102c03145a994d2 0x79c1f5845b0d06 0x1be22dbc8071562) (w 0x8946b58b8515f2 0x19361e580628bb3 0x5a2069c45f01a5 0x11c16b445f9456)) (q (w 0x298c55e82fd0846 0x11e051865f0d0e 0x2ce216bc5130ef5 0x1292331c063097e) (w 0x20da34ac3e108ca 0x213c40e88cb0be2 0x117425046ef919a 0xce222ec4bf0cc6)))) (q (q (q (w 0x10943ea86651afe 0x1176289869508ba 0x5600a857f1071 0x196436284331af9) (w 0x142c10789768aff 0x1cd661f81ac8cc7 0x298c03681290bb1 0x2ccc54f4737957a)) (q (w 0xc41f082d08eb3 0x87c40f46958d2a 0x1644f947838722 0x16611487ff0a26) (w 0x63c65a865502d5 0x15da32ac8cd0f56 0x19540a38aef083e 0x1c6c3288cb50fb6))) (q (q (w 0x233451781f70cae 0x236c34b8d750f16 0x8ec1d187ab02d6 0x236c34b8d750caa) (w 0x51e3d583a302d6 0x1e2c3d58179112d 0x19464b581fe883f 0x1956427856d12c9)) (q (w 0x195429b86251199 0x14de41b878b0f56 0x18944668017112d 0x1e2c3d588a70fb6) (w 0x4fc09b8837055e 0x31945f346558146 0x1a5c53182df110e 0xddc34886890c7a)))))) (q (q (q (q (q (w 0x1d9432a884f031e 0x32c06181290a6e 0xabc09b878b0f56 0xb7e40e813f106e) (w 0x195645c84830f69 0x324061896b05bd 0xb7e32a8ca31172 0x2ada32ac6ed109d)) (q (w 0x232c44b832102fe 0x1e1627284a7098a 0x1e763d5817f112d 0x18c3c286db1171) (w 0x1d942e785d5091a 0x199407980c50f56 0x11ac16f84dd0c9e 0x1eac1078874891b))) (q (q (w 0x13742728d290a0e 0x1234443846b05be 0x10d443a46db903a 0x213a3f5c7ab157a) (w 0x1e2c5a482390c52 0x20dc27288a70fb6 0x213a3f8c0a3112e 0x1fce189834512b2)) (q (w 0x664466803b024e 0x1fc46a583cf01a2 0x20dc26e88db0d2e 0x11ac16f864f07b2) (w 0x49c35087f28fe3 0x66436c88cd0076 0x14246a583cf01a2 0x1fc453187eb1692)))) (q (q (q (w 0x1eac1ec883709ca 0x13742468887112e 0x1fae23582df0c9e 0x1d0c3f8c18110e9) (w 0x1b6c3d580ef0fd6 0xb7c26e84e5112e 0x2074246888708d6 0x1fae2ea860e8db7)) (q (w 0x1d0c427803b12e5 0xf640688183030a 0x1e741e78765112e 0x1b6c0b887ab083e) (w 0x11ac16f84dd0c9e 0x31449285ce87b3 0x3440ce8bb1024e 0x19c23d46db8076))) (q (q (w 0xd0c08987d119ce 0x173a089c19d067e 0xa6440144898912 0x12241cb83b90bda) (w 0x1b6c0898403018a 0x44e0ce80d10076 0x12642fd853503e9 0x1b0438d88eb01ca)) (q (w 0x83c2ed85dd0d0e 0x1b6436786d10da6 0x1e741908365159e 0x3bc27288a70fb6) (w 0x1fc2072c0a30f56 0x1d9408987430306 0x13c41e788cd01ca 0x1374272864f1a96))))) (q (q (q (q (w 0x232c41b846b05be 0x225c44387ab01de 0xd92072c48d1a86 0x1e2c20f8a3d11f6) (w 0x1374272889701ca 0x232c41b846b05be 0x123444387ab01de 0xde46a588cc81cb)) (q (w 0x213c0c286610ada 0x13943d5889701ca 0x20dc23582df09ba 0x396465848d110e) (w 0x1bbc3308d4b0ad9 0x1b64350881d109e 0x2142089c8cb06ca 0xf64072419d9192))) (q (q (w 0xdba072c19d103a 0x142f385d30ace 0xb7c23584e301ca 0xb7c0048b890012) (w 0x1bac2a540e588d6 0x221c2d98764833b 0x22e20fac897030a 0x107c2b68b491392)) (q (w 0xf66123884f106e 0xbfc22388ad1171 0x66412784f50806 0x2458b80c101ca) (w 0x352c15c8247000a 0x23fa17fc0cd05be 0x122600488b903c6 0x339c22388491171)))) (q (q (q (w 0xf6417f8b910912 0x3940028009162e 0x7aa17fcca30572 0x2d2426e889709ca) (w 0x7ae3a188750f56 0x60414182870cf9 0x1cc1bc893507a6 0x2334427889701de)) (q (w 0x7ac6a5819b0f56 0x143a189d502e2 0x20dc16f88a70fb6 0x7ae051881d10ea) (w 0x5c40cc8d5d0f15 0x1e2c20f8d5c87b3 0x47401d87ef088f 0x2c5c06082ab07b2))) (q (q (w 0xf663d580050012 0x1394201819f0225 0x1374266841f112e 0x23342658d4b0c9e) (w 0x7ac3d580ef07b2 0x2458b80c105be 0x207441b80cd000a 0xb8416a81c307ae)) (q (w 0x221c17f80e5059a 0x1b5462888968227 0x296c17c84330d0a 0x139431488cb0642) (w 0x221c43a883709ba 0x34ac502419f8eca 0x137436a84e5112e 0x213c18d82f90d0a)))))))) (q (q (q (q (q (q (q (w 0xb7c40e84e1033e 0x21d407280cd0556 0x67e0898765110e 0x2334695853b12b1) (w 0xd4414786210322 0x159c5bf826f19ce 0x13745bb831309ca 0x22e459281e309c6)) (q (w 0x91c42788751182 0x140048b1705be 0xae40898837019a 0x22e2089cca3033e) (w 0x140048b1709de 0xb7c089819f819a 0x70e22387aa8227 0x328a0f5c2df033d))) (q (q (w 0x245c482b9844a 0x145a166c2df019a 0xb34651856b185e 0x3943ec8ce70b16) (w 0x245c4864f057a 0xeaa166c2df019a 0x121c3028313166a 0x232c0e7853909fa)) (q (w 0x1e2c58a877104de 0x233440e84e50556 0xbfe28b8371109e 0x30cc20181f50f55) (w 0x31c417f878302a6 0x213c376864f08de 0x25b406080e51946 0x2e2443a82c3057a)))) (q (q (q (w 0x33408981eb059a 0xb7c0028009162e 0x3340048b890572 0x11ba0f5c11305be) (w 0x25b40f58ca30c32 0xb7c06680091712 0x327c1b141eb8226 0x1e1c46542b99182)) (q (w 0xb365a481468587 0xc6c070817d12ad 0xbfe079861482fb 0xb7c651846f0f69) (w 0xb7c15c88748637 0x7ac30e84dc8573 0xb7c18d82b9019a 0x44e08981eb81ca))) (q (q (w 0xae645c8c9f0ca1 0x198c2bf84351255 0x5fc4278247103a 0x21d43b281f51a56) (w 0xc6e44b88870f56 0x96c33789471579 0xde44d281f3062a 0x229c31088cd12b2)) (q (w 0x134231806286a3 0xdda1ebc3cf09ba 0x170a1ecccf3128e 0x255c392831315fa) (w 0x18841a888cd0d2e 0xf643c583d70aa6 0x1434314884f030a 0x142538d4316ee))))) (q (q (q (q (w 0x20dc157889705be 0x221c07780e503d6 0x327c3da8c8f1172 0x10d43314351839e) (w 0x3bc1c4818502da 0x10d4657849887b3 0x3bc33184038866 0xd0c19f8ce6888f)) (q (w 0xec1f5812688c7 0x107c06883d70336 0xa64137821b08c6 0x213c22381830e86) (w 0xb7c0e7835107b2 0x225c44387ab10ea 0x1ed445c80e50636 0x13720cdcc9f03fe))) (q (q (w 0x12642298433052e 0x6142884297892e 0x18a4310884f119a 0x251434b82971a86) (w 0x1a044a886c70daa 0x327c0cd82fd0d0a 0x229c15780ef191e 0x1eac41b887505be)) (q (w 0x3940f58897110e 0x207407882b88337 0x44e089831b0336 0x1e120cdcb490a6d) (w 0xf6c24f84c50586 0x20740cd8d4b079e 0x13bc17f8c410eca 0x119c45c84dd0c9e)))) (q (q (q (w 0x39416f80090226 0x2af2089c7ab03d6 0x12820cdcbc511ba 0x28c25541eb81e6) (w 0xb7e05186348573 0x1c721a8c0a30c6d 0x28c1e243d98146 0xfae05186ac878b)) (q (w 0x1aba20fc0a312e9 0x28c31744638146 0x123605185de8913 0x286a1e1c0a30785) (w 0x28c637449f8146 0x132e0518c788957 0x11f200bc0a3002d 0x28c193447d8146))) (q (q (w 0x9c60518270864f 0x105a000c0a30001 0x28c05b44178146 0x12f605184bc816f) (w 0x12b2009c0a30025 0x28c11b44ad8146 0x2060518080846f 0x8e2266c0a31939)) (q (w 0x28c03742398146 0x13860518cc880df 0xf021fcc0a307f1 0x4f444c40a38146) (w 0x144608986dc8783 0x1ed219bc337109d 0xa29ac8b90136 0x3ec23440038012)))))) (q (q (q (q (q (w 0x6060c1818081f7 0x23e2234c17f0b65 0x71c3c1453782fe 0x3bc6258a628a77) (w 0x2f1c58d87ae8ad7 0xac615882fc8aff 0xd422d9c59110f5 0x119426e45d380f2)) (q (w 0x177e45e81c48bbb 0x215431585911199 0x21ec3d8889d030a 0x14542e58ab08c2b) (w 0x186609d86828a2b 0x20f43c88135084d 0x91c42a83750702 0x65c473438186e2))) (q (q (w 0x26f20cbc08b176a 0x3084137462f810a 0xd5c02483588c6b 0x5160a283ac8093) (w 0x213c2b68b49031e 0x174154418f906e 0x141a02ec22710fa 0x1b0436a8497184e)) (q (w 0x1d6a2b6c6970d3e 0x2b7a190c8790642 0x4160bf81051a22 0x9cc0f282270361) (w 0x164436e427384ea 0x164439c46378f8e 0x18ac4bb81830e86 0x1eca337c7fd0cc7)))) (q (q (q (w 0x2144f1467d8a26 0x7fc14e8a428d5b 0x164419b866f0b3e 0xa745238d551272) (w 0x167c2c881ff066e 0x1e62337c66f1272 0x2152357c825030a 0x32363c7b1030a)) (q (w 0xb0616080c90cee 0x29468a80611aa9 0x1ab43e1833302e2 0xcce3fe86f30ffa) (w 0x32c233bc4af146d 0xa6452346ad844e 0x1b6e2ff8ad08da3 0xb0e44485910585))) (q (q (w 0x7fa375cce91039 0x16cc46646ed964a 0x1b0e3618b248b67 0x1bbe4f7892f1789) (w 0x7fa353c6a7083d 0xf842a2471d932a 0xdc085454583ce 0x35c031477181ee)) (q (w 0xcce14e83328f07 0xb8617682e10b9d 0x2d2a082c1050651 0x41608282ed8c56) (w 0x6ee07b80030375 0x131c087842107f9 0x4944c78155022e 0x30340dd811d0296))))) (q (q (q (q (w 0xa8c24780390686 0x1fa208bc171020a 0x230a0ddc3970732 0x19c0de81630232) (w 0x1bcc2158cf48653 0x58c06b81150152 0x3744b1816e87fb 0x2440a4810f023e)) (q (w 0x1d440e283fd00d2 0xca45f787530c8a 0xcfc1a28313048e 0x24609d81370772) (w 0x7fc2c9862b0db9 0x1d4c33d875104da 0x4ec09b8105067e 0x5241a381bc8293))) (q (q (w 0x25c09b813b0122 0xee42728117048e 0x222048c10502e2 0x128c1fb80a704de) (w 0x1d4c33d875100c6 0x35c08c8115021a 0x346c034806700c2 0xee419f809102c2)) (q (w 0x139408b8171020a 0x169411a85768123 0x183418b831f0aba 0x1c641ab85f90bea) (w 0x1c0c392863f0e12 0xabc5eb878d0c82 0x3132086c4530c52 0x170c2a3852d0a82)))) (q (q (q (w 0x18a45eb878d0bea 0x27bc34688eb069e 0x140408684dd0252 0x13a40e282af034a) (w 0x191400387511122 0x19409981bb17de 0xdc41cd83970732 0x91c04b84e50122)) (q (w 0x18ac31a4091822e 0x9842af81ff001e 0x1c9417e83570b86 0x1c640b286870c7e) (w 0x1e3455a89cf0e46 0x714157862917ae 0x191433d80070ea2 0x19409981bb17de))) (q (q (w 0xe6c1cb83990bc6 0x45c123809706e2 0x149401e40658122 0x1941dc833f022e) (w 0xca201ec10502e2 0xdc1e58a93079e 0x249c0544091837a 0x5840ad83cf022a)) (q (w 0x19c04880030276 0x1941dc8105007a 0x131c5d9403d82e2 0xf407980d10fde) (w 0xf60b8810500ca 0x19ec26085630ec1 0x954048406597de 0xcfc0328067043a))))))) (q (q (q (w 0x349431486250716 0x45c0b88105007a 0x19607b8a5e807b 0x354606803b0fdd) (w 0x24450981be8123 0x19619f80d500ca 0x194048c5930fa1 0xa640ff8171020a)) (q (w 0xe5c0484065807a 0xf414c81ff00ca 0x1960bc82ec807b 0x3444032803d00ad) (w 0x1961ed8062807b 0x198a048c40d0d05 0xf63158b4b007a 0x4160da81b30ef5))) (q (w 0x29e053842d013d 0x7fc086c59f1271 0x43c03480a1010a 0x1ff401b870d02e2) (w 0x8bc03d15be 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,17530678889124769464139782),(1,106113409409163),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,1053922586415644778),(9,29233222134314316329594321042099601097795785900042),(10,9150643533480057020530),(11,309515236545769524621889232925),(15,846849518089030855946956030024),(18,127006882013353),(22,9150643509288452178040),(26,896319142465953906),(30,14429986849),(31,931007081019790585770514645048),(32,14564114486),(34,792729752825061391),(35,71946777681972486200700469567958466566),(36,1414163272303001611),(38,1058466873074098291),(39,8117481728719608438817),(43,1277980),(44,76171182131349937166835826),(45,9297924710858509262909),(46,39881606739990145171234597069579829387),(49,14228750536),(50,1040449725651321031),(53,119311240405195),(55,963203790936997240536834424849),(56,19647258389713345988214801),(58,9664061455),(64,193132550029904561722414415878),(71,8671010148973494280327),(72,923347885311082635),(73,69823841746828046554751146),(74,842269347316768798),(75,12214255649),(76,55915217450096557952253966),(77,8855495628299160641650),(78,9150449855604658192552),(81,63140865400600210235890982374546571292),(83,7563957791725995540616),(85,1035928528602734689),(86,1072109273214080734491128037431),(87,708186330525489717430808944659),(88,37783101264017565484982304),(89,1753174),(90,103375628089503363965288518),(91,34456525915544701768908806),(92,2028471242300489109506482273075206),(93,443220316574990212290379595807),(94,65289853400914029070958728),(95,121508115734677),(103,64987511238522682488291475),(105,64987621918987124745617555),(109,102816619053134),(111,9187523502030688821363),(114,131951261270128),(116,581888040229869106081342677015),(125,1040449723704696946),(128,1058451477829779502),(130,76171477031510404481728626),(131,5030619471559233034823523358998559),(132,7932964726946336424000),(133,7969808679346279465096),(134,12885286945),(135,119311441690777),(136,118211661627592),(137,16107331696),(139,977399330599133217),(145,1116995523670302840),(153,869298643206906003),(161,1085494515534733454),(162,284745856294081232413839851546),(163,41875550031800872488483635652976656398),(166,69521130658506892114133023),(168,62871116281940435107168392),(171,76171477279255118197964914),(185,105563586494497),(186,10470162465),(187,19647221500728248306376718),(189,127005874454574),(190,37783174906860529969782809),(192,3579082724898160951313),(195,1134992873239355453),(196,864776895597092923),(197,277330306866150144393750085666),(198,85771571437601),(199,594269254159215454343223762992),(200,105563317993505),(201,4381461043096104420541146531512456),(202,851283145722814619),(203,623959260079304414858322509841),(205,299607786041985620508739362830),(206,15053047625036465766440),(207,1080982120082653331),(208,118209714733110),(213,96768433111086),(214,6863017558368784269427),(215,8670987630975894544551),(216,94018043199622),(217,98416089710726),(218,124804368777350),(220,14905419600110310195234),(222,95117554827398),(223,99515601338502),(225,72541305124040277894774806),(226,1017931725769457778),(228,36574175444400187866800160),(229,7932937721842857205875),(230,194620672491619),(232,1058470721096081562),(233,10847144907794660253702),(237,9334894774494520754291),(244,8523413684433464967302),(245,972895731106128019),(246,8486344547104082747565),(250,72543445067950019484065823),(252,7870367244415686452791706793541649),(254,5030616993865876554747850454548614),(255,1425454),(259,4192877687674215211631825992392432482469347382),(261,8892371076209278574706),(262,614090803631881119930512515220),(263,106690950599804599530684447),(264,8892371075658583056529),(266,10994736874783114616842),(268,16107372568),(272,933918),(277,8707921672960638042284),(278,94908794375479071382929467),(283,14315123814493300858897),(284,47688082829932397421023843468236267546),(286,1040432131049119801),(287,309521584070576447957741568032),(288,8892389116448593330290),(289,98967926169768),(291,1581239),(292,1058470170803470504),(295,5111711971772808855189187672096916),(296,842266599142613106),(297,7896107292887120011378),(298,56826413324833400894414988),(301,3288653839),(308,136355885252797),(312,14351832620417824284678),(313,8671010142926180335758),(325,2271877479334687806636249575604240),(326,136903762043084),(331,871613156496518836574168408086),(333,106114751782942),(336,8892389092256384262289),(344,11437499269896189689875),(345,1040432130980995095),(346,11806461178465904492561),(347,1062978720179241074),(348,14942407690241203429452),(349,100617462112370),(351,102816485367922),(352,3813536238801366294905024746233970),(353,1135043461646295155),(354,102816619585650),(355,100617327632498),(356,102816350888050),(357,842273745229897842),(358,41875550106090573251046207192765300750),(359,950359589014364275),(360,1058472919313989746),(361,837769598262722675),(363,76171477279255116050219122),(364,9298023790046486437952),(365,15939103901042480971832),(366,10847144909444330348550),(367,1823976541990764550),(368,115461137539186),(371,129206643695786),(372,36574286156377732552253472),(373,8523287577596651708530),(374,1581152),(376,136353804386393),(379,767611684168065468537604784168),(383,8154429269961918849171),(384,1121499123901980838),(388,1139526167331815457),(390,828762947891413043),(397,131955757875312),(400,1116976275706552375),(403,14351814606019314769930),(406,1040455772226838663),(409,596751179088330802360975368225),(410,11806713413031996907552),(411,1080969471202172961),(412,124259243802738),(416,217903744039531901117022855194),(421,120960843423898),(422,1121523313090437255),(423,3449203),(424,1841990940500246534),(430,14905428604010761609222),(431,777502511240898437642916806682),(433,1058448728715903022),(434,12987052816778924843040),(435,6899906540717217112215),(443,11584848044704326213661),(446,37781108803955435071840270),(448,623992810943904451811693010989),(452,710606902247952746125117874198),(455,1139535512979595432),(462,41210449345230768672792641907717226632),(463,1085494518957334697),(467,1121523315976298665),(468,123617277192009961460531234),(474,8892118859784725340299),(475,9150666051479267565703),(477,41875712499089411993539923866178617458),(478,1072108970650359255324858507286),(479,562081301574764766021884788850),(480,842273747042017394),(481,15089702383366206349318),(482,1805998431794724936),(485,118210990121095),(486,14832836817),(487,14832697501),(489,3579060206902842753046),(491,71032288009629259174928499),(492,1012721393541430119660534218762),(498,1035946125889290374),(501,1824012830304206920),(502,608052477799702617),(504,118207097659506),(506,1085496718316462194),(508,560806112226162714636802317919660936527897),(509,128107534303346),(512,118211527385202),(513,217903744039531901117022855190),(514,130869429999517199419834399),(520,8670960624772635492506),(521,127008761258150),(523,63140865388219903370051416335550390344),(524,549957784193497929607120731413282958934050),(527,1747451636638908488),(529,11437373169657520111647),(530,129207784546474),(531,71031328720404924974973062),(532,126456051654710),(533,9150666051479267647654),(536,767580859659285786415587442710),(544,819734300642762767),(546,16107307089),(547,594240538555127000283929116703),(548,594282250333222840224126910603),(549,864771402066083873),(550,8523220017003292156018),(552,309521584070535900715809177632),(555,916177787546131376591931326482),(556,103375628089502813068115986),(558,1058472920454709362),(559,18136064199188913963876374),(560,14295916658),(561,1837523629186318408),(562,14430134386),(564,3579060206902305873945),(565,14161174642),(566,8634040081488521805939),(567,1058449279075868826),(568,1116971880478400527),(569,71031291772857637833588850),(572,945830146903646297),(573,4482848325663525781442146834940040),(574,14942074387581001416719),(575,614076294640027436117242904608),(576,11585046203638290464813),(577,1058472916428152946),(578,1040455770481967273),(580,1751918947952836614),(581,869297544567799922),(582,36272091640008665385730100),(583,869298093518168209),(584,75263749811297729922900116),(586,6826119560573819879577),(590,16107651130),(591,33853944816845430664527916),(597,14942425704640249831496),(598,15052993577442018517068),(600,86446091993499562355712026),(601,963853889651286094),(602,3246987287826171904014),(604,136355146047575),(606,15052993577442018426905),(607,1058472920589369458),(608,98968060395688),(613,15053106169082507141192),(614,1010265462141132823407404638240),(615,4239479217460481894408915371786376),(616,7785363769252576936051),(619,124256961847410),(624,2535548817784198423395765091368994),(630,19647221536763092773609498),(631,1040449725516693654),(633,117657945448526),(636,19647110820264355939172366),(637,1666456664415027250),(641,61056435924611024069853206),(647,15705333875),(648,131950657454192),(649,129208120270962),(650,70730536237639808068935794),(651,15436898419),(652,117651435413527),(653,3579064710499651502097),(656,869293696008708231),(657,36573843362474465589395478),(659,1135012671697158205),(660,76169189644257962249576526),(665,511804786755282129721090455014657052999714),(666,131953946124402),(667,29319661219454987001913369),(669,8670811987840976789619),(674,1040455773166428295),(676,1080969470195408960),(677,13282160193960348811304),(678,9298280537558256320614),(683,8523413677836462268531),(684,1117024664621220008),(688,842273747646120104),(690,1116976276981882910),(693,26297162157928485549760538),(694,97021979058146242017361942),(696,1085494518957351078),(698,6899906535768945041562),(700,37783212025555599678210098),(702,37783211994006760236449824),(703,614076294639919340379128987678),(704,96768768655499),(705,1058458625931321514),(706,102816485187731),(707,96218878451851),(708,117111411417235),(709,1135039063399170220),(711,1121524412870746278),(716,1085494518957334663),(718,1058448728514551943),(720,14905473672996545216558),(724,72846304000439192292245639),(726,36574175444400737622622240),(727,427413762655321143917864083924467887513646),(728,240186967199484584104573526038),(729,16913399932),(731,71032915266496053562785927),(733,102816284008587),(735,136354609651826),(740,134705409581170),(741,124808731189362),(742,134155586650226),(743,134154512908402),(744,7121294495597609738408),(745,123615579794298910191771654),(748,1058448728514576526),(750,120960708722802),(751,1017931725500735602),(752,1085496714558021798),(754,1121524412602171542),(755,842271545871089778),(756,118211057238130),(757,124259109388402),(758,9298276030116244635762),(759,1085466478256726191),(760,96718677800160054364004384),(761,842273746773524594),(772,849264650346164774728439889952),(777,8671010163816297185394),(778,16912449569),(780,111064097464459),(781,8892398125847945208020),(782,134705007009907),(791,1085463728604979335),(792,11843201539279130345503),(793,14315123789751604543522),(795,131951194357894),(796,15089887040847405711394),(797,3449143),(798,3514655),(799,3547451),(800,13651153631026661179442),(803,3481873),(804,3449113),(805,3547417),(806,968390481808662663),(807,14094540954),(808,1040432131183132718),(809,8523238036351483216022),(810,131954281152545),(813,1058473471284658290),(814,1116998272918749241),(815,3547423),(816,299610809352780439751368302624),(817,106112536551457),(818,118207835979890),(819,9187537021625127215218),(820,120956615057555),(821,3186983),(823,8671010151720326799393),(825,117659959230487),(826,3383599),(827,10588976087196347531296),(828,11437526296992653131814),(829,98967590625448),(830,71032915243979706371031154),(831,571996609764109550677930729494),(833,111064097464474),(835,3547447),(836,3383611),(837,2810171),(841,1062978719843835950),(842,1058472920454586482),(848,3547457),(849,3187043),(850,1062978720179503218),(851,1472732059369308232),(852,1135043461982617789),(853,6936818041063652671602),(854,129758144094347),(855,864793389546553377),(856,1040450275608019079),(857,1085466478256726161),(858,3383631),(859,3481935),(860,3187027),(862,6899902032168378056819),(864,3383639),(865,1040432131384664214),(866,3449175),(867,1135012667535925281),(869,1044962122311065775),(870,80273610948638),(872,1040437628539904135),(874,3514721),(875,284755830743754298146871984154),(877,131957033476273),(878,1080944184179867760),(881,6863013050369298194547),(882,8597025012095827361942),(883,94909679841763734868951099),(885,8855274924974552252467),(886,1040432681274490926),(887,299616248522722925113529073690),(888,1121523315976626377),(889,132505379938449),(890,129208119345182),(891,102266997989527),(892,810744151738220686),(893,9150666051479267631279),(894,3416435),(895,1040449725516537879),(896,1589834447854518322),(898,9298240006262598221958),(899,72844680538322124993282214),(902,12886179873),(903,15436611648),(906,120956816351346),(907,842273747042107549),(909,3416445),(910,1044962120432017454),(914,3383667),(915,74962256293718157952106630),(916,131953878229050),(919,63475173277808086433841299),(922,6863017558367844589683),(923,708172733763010338040922243103),(927,6863013045421294633075),(930,1121520564580032626),(933,6973711529761297465501),(934,1116976274834137118),(935,1917158),(936,98967590600871),(940,1040449724912812182),(942,6899902034917157068915),(943,810745251450986635),(944,9298276030114432434290),(947,76171477238698530483658866),(949,9298275989428407902297),(951,8523238035801190350995),(952,65289927174381174294454407),(953,824254950284402785),(959,129208052834443),(960,8671014676764995158130),(961,918844285683703957),(964,1053928081825996833),(966,76171477031524700146016371),(967,842274297670320242),(969,1445722007819452472),(970,55315034689386229911437448),(976,64987289796530653948436616),(978,1085495068377850032),(979,10469908508),(982,1139534962686836850),(985,8338874179505261527154),(986,1966314),(988,819735405792378934),(990,837749804301860922),(992,864771402066083904),(995,80273610948686),(996,123617129618052973334986786),(997,16107405340),(999,80273610948704),(1002,118208976740466),(1006,11437733490063571353655),(1007,8670938091379456270450),(1008,9298240006267967611082),(1010,14094123101),(1012,1135006073687965820),(1013,1711502556964552764),(1014,1116998272919207993),(1018,124257364500594),(1020,134150553231474),(1021,1121520564311597170),(1022,12886081569),(1024,1121523315238314134),(1026,71032730754029767500349595),(1027,1040450275608289415),(1039,6936818044912748806259),(1045,1117010367815032890),(1049,15436562490),(1052,1099007517198532722),(1057,1058470171608981619),(1061,6863017558368448749683),(1062,128655746220065),(1064,124257096065138),(1073,968370688653090930),(1086,129206173704365),(1088,72845455256526777952116878),(1090,1040432681274704047),(1092,1135043453391888462),(1096,98967590600800),(1100,842273747041992818),(1110,69823362077433436214272115),(1112,1058473471284396146),(1114,846779546565034098),(1116,1966310),(1119,118761685434482),(1120,16108044367),(1121,118761685377159),(1123,16913350780),(1124,16107987058),(1127,136355079987377),(1128,1053960520640577650),(1130,15436316700),(1132,1711498158918041660),(1133,3383583),(1134,2629919),(1135,19647258430245742634549270),(1136,1134986279256711183),(1138,1117024659184681049),(1141,3449209),(1143,15704997946),(1145,3088737),(1146,67964488909673283996701188193312374818),(1147,36574286124865180886564896),(1155,111838108835827811588161620),(1158,824242854582894678),(1160,11806425149669892284448),(1161,8855301932278463569979),(1162,1080969475833340048),(1163,1040450275608043655),(1166,1044962120431952007),(1169,11806479192865622130736),(1172,10201727009),(1174,837771247731761298),(1176,309514328670813196232205615135),(1178,19647258394216945615552526),(1179,309521584070576447957808676896),(1180,12885540897),(1183,29319845686888028321480733),(1184,37782916774043986778521632),(1185,61057616682885269330567226),(1186,3416379),(1188,1134987379708313724),(1189,1053941280395296874),(1191,29319845722916825407553568),(1192,3383607),(1193,36574286156372784414244886),(1194,1445722008624758840),(1195,309519768837001462063827255318),(1196,11806479192865622130720),(1197,26297162157928486757777430),(1199,26599578080272879938953242),(1205,1040432131183337622),(1206,120960373448851),(1207,1117010367546597430),(1211,1966110),(1212,16107700288),(1216,118761685704851),(1218,1062978718233223343),(1222,1085494517078286505),(1223,121508719665298),(1226,1044962120432017583),(1227,1040432130981970062),(1228,1884190),(1229,1916958),(1231,12885426223),(1232,12886327360),(1233,19647110820264355939139598),(1234,11806479192865622065184),(1240,16108044462),(1241,139103993348301),(1242,72846304000435343800713352),(1244,6494024117452704669832),(1245,1116998273120780461),(1246,1085463728604979342),(1248,3039543),(1249,65289669010057027776749704),(1250,102816753819802),(1251,37783396492999085485949016),(1252,4685689757393953241241532473016346),(1253,792729753094414482),(1256,1135043453391888414),(1258,455612715245090992391564951686),(1259,1135019269840666778),(1264,129207784136843),(1266,1139543212648317098),(1269,864791192133902366),(1270,1666447868389384290),(1271,11585073225236054728730),(1273,76171182131347188388020378),(1274,1134973634403524686),(1275,1693481561116835896),(1276,1540347084392824919),(1288,869297544030929050),(1290,12987016787981636984849),(1295,118211594494102),(1297,66497856869815823421882521),(1300,309504657042854804172140847118),(1302,16926990841650492131688462),(1304,36574286084320138514333728),(1306,134702725243050),(1309,11843201539279130247199),(1310,10551803340134145040406),(1312,65288746528717261354746001),(1313,1058442681200550027),(1314,132506923409578),(1315,1040428282691068039),(1316,26296202859679909463449626),(1317,16926990841650492131721238),(1318,26599578134303431016497166),(1319,29319698112917294823981078),(1320,534852967607865303783185719431),(1321,55616380669045303061651592),(1322,37783211921949166198521888),(1323,1085494518957400233),(1324,12987052816778052313120),(1329,10551929453568162258970),(1331,4612122915974116999197),(1334,100617193595030),(1335,15906521293),(1336,1022419930287661190),(1338,1121523315976364201),(1342,1044962121572802695),(1343,1121523314097250473),(1344,1040432681274515591),(1347,11437373169657520209951),(1349,1040428282691272873),(1352,11806461196059701379097),(1353,53199119357155448965939336),(1354,1085494518957662409),(1358,1040455773166362759),(1361,8670987639222433071242),(1362,132506923581645),(1363,129207381500043),(1364,1121530463204868153),(1368,1040449725516931207),(1369,126035128903319903525101618),(1370,14020088512500852293692),(1371,36574286124867380446691360),(1372,990907377279615034),(1373,123616834470152191827386402),(1374,10551929453568162258958),(1376,136354006221005),(1378,12987052816778589241376),(1381,309521584070535900715876286496),(1385,116009685147786),(1386,68613440138143526198296711),(1387,842269349062525062),(1388,15704965174),(1389,968374537145409671),(1390,12214255663),(1391,12886147105),(1392,4612122915974116933661),(1396,869290946491195534),(1397,14020088505352482938909),(1398,11806479223652350337056),(1400,117269494144196338226946082),(1402,71032915212461105579409543),(1403,122105197422654854925770786),(1404,102816485294234),(1408,96722736381154319414001696),(1409,1139539910891790493),(1411,16107618358),(1412,57128423418805974448898184),(1413,14765605011),(1414,96218677100583),(1416,19647258443765338347929626),(1417,623992811276126011666770133146),(1418,9298023808193931911324),(1419,98416425255046),(1426,1040432681274695830),(1427,788210208669253766),(1430,131954280882240),(1431,66498373085891165921099818),(1432,11437499272096421175334),(1435,127008760782983),(1438,96718677547955175890878481),(1439,71032767692543465094471831),(1440,2398346971400487747601),(1441,12617969311018801094687),(1443,102265051004955),(1444,1080966175620202523),(1445,1966176),(1448,1085496717980688557),(1449,26296202859679909463449614),(1451,1040455772025577647),(1452,105557411618831),(1456,945838393240854617),(1460,85221816000646),(1461,106115422871725),(1464,842269899086971035),(1465,864790096045736000),(1467,1040455773099180166),(1470,102816753819818),(1476,128656954572938),(1477,102265051635847),(1478,12986944725439192760337),(1480,9866182799),(1482,1040455770549117063),(1483,792729753027223687),(1485,788210208870621214),(1486,65288746582760457151651976),(1487,96768768532615),(1489,1085466478122491934),(1490,37783211921949165929889821),(1491,1085496717980590253),(1492,120959836332171),(1493,129758144512139),(1495,1053944579802652841),(1496,65289410557456870878118033),(1498,1134986279256858705),(1499,385054),(1501,16644915320),(1502,136352327729185),(1503,1117024664621359272),(1506,11806461178467179749408),(1508,58031317285805668635426830),(1509,13909241392326823297038),(1510,9150666051479267508390),(1511,6442835983),(1513,9298240006267967209642),(1516,1053967120931905690),(1519,792729752825946256),(1522,9150449853955188408377),(1523,9150666030035837517881),(1527,124806650757288),(1535,1058466872469971101),(1536,131948911910927),(1537,129206710657163),(1539,1085463728873414798),(1541,824258249557745814),(1542,64986551913254707258335368),(1544,85222285762590),(1548,101167351849095),(1553,64986515114354248252702858),(1554,1040432681274720431),(1557,1040437628540108969),(1558,127001244287006),(1560,11437499272096421175318),(1561,8375664084311025746090),(1564,846779546028318867),(1566,98967590600782),(1568,8855405529915917942896),(1570,96768432914478),(1571,132504104607790),(1572,15705047104),(1575,64684246315537051739750414),(1579,16644882552),(1580,10551893412126692392977),(1581,1040432681274703918),(1582,6973711533059362496566),(1584,968367938397724810),(1585,1916975),(1587,871585959133831136440144814112),(1590,1425487),(1592,9298240006267967332527),(1593,43221496398194943306489878),(1595,16643981359),(1598,1400667868462891030),(1600,96768164479022),(1602,96722588789153246367678496),(1603,842268248410013742),(1604,12986944725439192760335),(1607,1966187),(1608,1884207),(1609,1884334),(1610,1884256),(1611,16106913871),(1613,1917024),(1615,1966127),(1616,16108044394),(1617,1966254),(1618,1917102),(1619,10551893420373096783894),(1621,1040455772226789511),(1625,828762946549137542),(1627,160950341171321142648986877966),(1629,206716307021912),(1631,215421213946507966182341214239),(1632,846779545893945483),(1633,132503030800430),(1634,6493974569610130817105),(1635,102814740168782),(1638,963870385950048399),(1639,7859033637662647066764),(1641,86322065752142),(1643,1044962121572728967),(1645,62870046285209169762017416),(1648,851283145185796126),(1649,1116992768381034553),(1653,1044962122311065646),(1654,129207784300683),(1655,56825306493165181198278796),(1656,10551803340134145040398),(1660,1058448727910498350),(1663,1116976276981882958),(1664,9150422813660022513722),(1665,1134992874514653262),(1666,9298239962829606887517),(1669,1581103),(1670,1116998272918601785),(1674,62870636662092568835793031),(1676,1058470170803527819),(1678,65287897906425678936473735),(1679,309521584070576445756839034909),(1680,1040455771018895529),(1686,74962256293718160435437736),(1687,16913318012),(1691,1135043455740772441),(1695,9335137998015013806255),(1698,968376736571383955),(1701,139102315061402),(1704,1035933474257379361),(1705,136355548954703),(1707,277331515939638287204440408098),(1708,1085463728873414795),(1710,37781108803955435071840278),(1711,1085468127255675049),(1712,1085494515534741673),(1718,842273747780182166),(1719,62871263855890825760309384),(1721,2039855),(1723,16644964472),(1724,106390084357094681826557981)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568945 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18c00383dd1385 0x28208cc06900ce 0x49406b81191186 0xdc08b8771023e) (w 0x2b7c38687fd01ee 0x224a08bc03d02e2 0x1abc41641199aa2 0x58601e87fc8293)) (q (w 0xf40b0803715bd 0x9dc104824282c3 0xb9c426416584ea 0x49410482430b1a) (w 0xf2c03180a70ee2 0x35c37986551186 0x2b7c0b080f7023e 0xf43fe81170e1a))) (q (q (w 0x163432a40a782e2 0x24e42c88654823f 0x29c26186f302c3 0xf408b8adf0ffa) (w 0x119c09b84da814f 0x45c5d4844a822f 0x45e01e870d014e 0x153c1ed86f3080d)) (q (w 0xec2c88c95112e 0xf449c87fd15be 0xcdc19981fe82df 0x1ff40b785910b3e) (w 0x43c278803d1272 0x45c56f83cf09ea 0x2ec20b7c03d0e1a 0x3cc06883cf021e)))) (q (q (q (w 0x2b7c08b84f502de 0x45e01e87fd0e1a 0x119c09b83090c29 0x22720b7c03d0e1a) (w 0x1d7c63641a58d8e 0x24e4031803b013e 0x15420680d501ae 0x112c27b8061009e)) (q (w 0x29c0b8816f034a 0xf43fe870d15be 0x1bcc08f404f822e 0x2134031803b0142) (w 0x103c02a840d199e 0x1c3456f817100c2 0x1e82050c03d0ffa 0x5be27a83cf0076))) (q (q (w 0x5bc0af82e3049d 0x112c0688467019e 0x2b7c05381710142 0x181c01e87fd0e1a) (w 0x4ec09b844a8143 0x1c3408b804f0142 0x3122027c0a7007a 0x35640ff40a18cde)) (q (w 0x45e14e81fe819f 0xec200805519b5 0x193c17f83cf0896 0x4f423285dd0bd2) (w 0x1c3456f80a702e2 0x5be027803d0ffa 0x6ee06a838d02b5 0x95422581391981))))) (q (q (q (q (w 0x29c0b880670722 0x1ff43868adf009e 0x244087421d807a 0x13c56f8139098e) (w 0x5ba12ac03d0e1a 0x1c3409c80090d7a 0x2902004c04f007a 0x874005800901f2)) (q (w 0x5c401e8adf0ffa 0x1c3409c81bb04aa 0xf40b8804f15be 0x2134152811e8013) (w 0xe400482291372 0x5c409c81bb0016 0x1ff43868adf009e 0x11ea004c21d007a))) (q (q (w 0x3401c8c0d0412 0x3cc06881bb02ba 0x5c4004844b026a 0x1c3456f804f014e) (w 0x2610e803d0ffa 0x18c00682bd01a5 0x3cc0688bb10072 0x112c08787a1026a)) (q (w 0x874004806100d2 0x5c456f870d0ffa 0x2602780a7007a 0xf63b1817f0f51) (w 0x34452980c3099d 0x52c03584de809f 0x49408e83cd01ae 0x27c054804f199a)))) (q (q (q (w 0xa8c01c8009048e 0xe641cb894b0686 0x18a027c171109a 0x33340a883ff0696) (w 0x252c15182470012 0x19a44268399072e 0x53c0348127023a 0xe4027815902aa)) (q (w 0xe5c1cc894b0686 0x26c201cc84d02e2 0xcfc1dc8299054e 0x123c0b880671296) (w 0x3282027c84d0072 0xe40b883b9054e 0x46c6b74061909a 0x1440074069879a))) (q (q (w 0x173a035c0a514a2 0x20d449680ef1862 0xc4c40d81390f52 0xdc68e8a92813f) (w 0x17e42ea809f001e 0x1b64369868711d6 0x1a4035843b0a0a 0x33bc0b184e509aa)) (q (w 0xc4c027824702e2 0x2cc1a288c5095e 0xcfc4a5829f0012 0x213401c848f00c2) (w 0x2a437987b4801f 0xa7c00780d7022a 0x5c4030833f1296 0x13c4268039091e)))))) (q (q (q (q (q (w 0x34409b8cee801f 0xf401c804f001e 0x1d040c187a8801f 0x142a007c789001e) (w 0x132c256849907d2 0x6417e403989d2 0x3bc46d8951157a 0x13e2ef80fe807b)) (q (w 0x7fa030c2af05f9 0x2dac0ff40698522 0x27e10b81fe80d7 0x1e6a052ca7f03fd) (w 0x1eba053c845020e 0x34e429887908d2 0x222a06bc3b703fd 0x237439b40d381a6))) (q (q (w 0x17640ff40ff9602 0xefc1c886aa820f 0x83c644816c822b 0x26c0ff411b8712) (w 0x47e2298a4c8137 0x52e0e982df0cd9 0x30c40a7c3a50b5d 0x6e41ba81f882a3)) (q (w 0x5b407682df0912 0x1b64350865f056a 0x146c285812f0262 0x205422087310886) (w 0x20920aac80f0f6e 0x3bc41588290236 0x83c2018ac482bb 0x1a5c01e83c282c7)))) (q (q (q (w 0xabc55d89a5028a 0x5444d2416f86f2 0x54635086870c7e 0x60e42685971271) (w 0x7b2030c0ef00c1 0x59459241bb8522 0xfa401080b883a7 0x12645a182fb0a16)) (q (w 0x13a409889510daa 0x237c34b869f0c12 0xc741bc85f10cc2 0x7e60d189d483db) (w 0x7f60fe82c712d5 0x2082104c33d1109 0x202c404896f02aa 0x28a43a341558166))) (q (q (w 0x7b210bc83b0f5e 0x3bc08d886d0f8a 0x31245dd8ad911de 0x331208dc2210972) (w 0x13941e785090076 0x3a440741ed8332 0x12bc2d840e981de 0x24e42cd8118843b)) (q (w 0x110c33b8c5884ab 0x9b665d88ae84c3 0x74e0f186c303a5 0x144c22e86f70ec1) (w 0x9d42cc83e284eb 0x78c1058b570826 0xde44f742758a26 0xa7e429882111a6))))) (q (q (q (q (w 0xa8e0e98b910e7d 0x78c399818101ba 0x3e42688b60854b 0xad61bc86ee854f) (w 0x221413788ad0929 0xb1e14e81e30422 0x576416815d0165 0x374077845d0165)) (q (w 0x9d40fe81b085c7 0x188c2c08a4704de 0x7f614e81e30416 0x21e440785f110f5) (w 0x33fa173c8411052 0x17d2153c879054e 0x2cfc4cb42ff91d6 0x74c0ff430983a6))) (q (q (w 0xc5e28986fa83a7 0xc7e2c987b503fe 0x22c420987830419 0xa8a106c4bf0a26) (w 0x2ec61142a383c6 0x9bc46983130426 0x78c31188851486 0x23642b740bb853a)) (q (w 0x14c553840f09ca 0x13a428440538112 0x12f42664329887a 0xca419186390667) (w 0x220466786f28647 0x7b219fc19900ce 0x14c55387210daa 0x43a025c0890096)))) (q (q (q (w 0xec09086830816 0x7bc3f4405381aa 0xdcc06e828b0d86 0xef41c087e71166) (w 0x6c44ac83af0756 0x290c2f0826f0626 0x78c31188850c5e 0x22c2d18257053a)) (q (w 0x340428540898d42 0x2a9c46d890d0d9e 0x3743bb816d04c2 0x1cc22184e509d6) (w 0x20a439982a50546 0x2d842fc40d59076 0x37434d84d111d6 0x20aa090c9a3075e))) (q (q (w 0x2ae20f6c4a71302 0x13941de80dd09a2 0x17e455b85270e26 0x6c418981ed1596) (w 0x18bc4428a4304de 0x20f42eb80d5053a 0x167c0ff81e30c46 0x356414883b105a)) (q (w 0x1a5c13c823d0755 0x31641bc88db126a 0x21e43a3847111a6 0x3e469b850a83db) (w 0x98446d80b30d9e 0x22743a48bb518b2 0x132a11ec0dd10f6 0x1cf40b48a590786))))))) (q (q (q (q (q (q (w 0x236c36a85090e5a 0x1a7c21a807d00e6 0xde44d289350d2e 0x30c06381d084c3) (w 0x1b40198b27132e 0x24d436589950d5a 0x2f7c13c85b90b6a 0x3740f6823d06f2)) (q (w 0x30e0f186230546 0x99c36f801d05bd 0x17142e08355039a 0x13940e8c4dd08a6) (w 0x19d4392871b156a 0x1a640948131025e 0x2cf40388b410d2e 0x188c444887b06f2))) (q (q (w 0x1f1443c873904fe 0x30c0ff859f00ea 0x1c606a855b0a56 0x2ec16380d30ed1) (w 0x159c2ab40759136 0x1b0c268878d09c6 0x13e409080dd0252 0x260205dc1e31346)) (q (w 0x62c299803f094e 0xd5a061c37506e6 0x236c344816d0566 0x2ea069c3ab0d2e) (w 0x22743f38a590186 0x1d4069837910f6 0x6c403683130426 0x1c4c4428a4304de)))) (q (q (q (w 0x18bc2f089bd0db2 0x78c3118089053a 0x1c406a85a30a56 0x4c409781d080eb) (w 0x156c0b589350252 0x1a5c392867511b6 0x7344834089875a 0x1b8435f80390177)) (q (w 0x98c1ad81670786 0x1394273808900f6 0x1c9438d86d50c1e 0x1a6434f86890d82) (w 0xde42ad83ad0d2e 0x183c5768d568113 0x236c38d86970c1a 0x14c3ca40c38cae))) (q (q (w 0x12c059833f187a 0x8440cc801101da 0x2bdc189875b05be 0x7fc57689591522) (w 0x9e41bc87c510da 0xab46ab404b81ba 0x1c6c1ab860d0c1e 0x12c34b86990d12)) (q (w 0x4a4098812f168e 0x964061816b02da 0x22413e827b04be 0x188c444887b06f2) (w 0x21b43e2887910d6 0x1c403a81ff0b3e 0x168c2ad852b01aa 0x10e420489428097))))) (q (q (q (q (w 0x1ad436a83d10a12 0x1a5c34f86b10946 0x14e4d183af01ba 0x62c28488f30bed) (w 0x23dc25d837f09c2 0x152c25586e880e3 0x1c41748a5500eb 0x12ec0298283050e)) (q (w 0x175c47b815d094e 0x1eec417852b107a 0x1cc5f288091076 0x188c41688290886) (w 0x14e02585a30e66 0x17a069c0eb05bd 0x23419486430466 0x191c36a832706ae))) (q (q (w 0x1a7434f81310d12 0x269410b89350d2e 0xabc221817706f2 0x20843a3847111a6) (w 0x1074284405f8fc6 0x191c36a8463011a 0x1a7c25d84b70786 0xebc0cb80eb0d3a)) (q (w 0x2ed418e84f91346 0x208c3f388b30e92 0xf6436f80ba811b 0x118c1f581b70d76) (w 0x139c28f849f078a 0x18341948a590262 0x1c6c36a816b156a 0x1a6434f88db0e4a)))) (q (q (q (w 0xde42eb89a50d2e 0x59c130408d811a 0x23422088e1056a 0x4bc069405f80be) (w 0x16843448049011b 0xabc15a895706f2 0x203c686887b0d2e 0x17c3e2887905ce)) (q (w 0xc9c03740498a56 0xc5434886330c7a 0x17e1438283029e 0x1be10a82df0ce1) (w 0x255c49880d381d6 0x85c098812f00be 0x11c446982af0506 0x22bc3f188210e8e))) (q (q (w 0x10644e082f680bf 0x119c4a440d58cda 0x146c25386b10942 0x35416f80430262) (w 0x2cc06e80e701d6 0xa0c1438b53145a 0x22cc3a482af063a 0x48629588230fce)) (q (w 0x119c1e78aa70f71 0x128c35884a107b6 0x25bc1928aca82ef 0x3743ba817702aa) (w 0xa1c0618c5919e2 0x1edc02087310506 0xde402585a30ab6 0x3520aac5d700a6)))))) (q (q (q (q (q (w 0xfcc0d482310956 0x2b2c52a851d03f6 0xabc18e82e91262 0x4841bc85d702aa) (w 0x168c024805f0a56 0x156c02580530c46 0xad40b389568243 0x48422088e1063a)) (q (w 0x188c2d1804900be 0x4862ad804b00a6 0x255c2d081310119 0x203c686887b056a) (w 0x12402f81210f8a 0x12c2d1855b0a56 0x28a024c62300a6 0x1a6423a83f30e36))) (q (q (w 0x2b2c52a82e900bf 0x175c15785f106fa 0x204c32e807306f2 0x226c435873b113a) (w 0x9fc0444073911e 0x1f1439c888910f6 0x1cc024859f10da 0x12c29580530c46)) (q (w 0x1b7c35c80ba8093 0x296425b83eb083e 0x23ac36a85f90652 0x1a6c34f84930e4a) (w 0x14ac1d7815d0d2e 0x175c4168829105e 0x1bcc68a40539076 0x13bc233845b0f7a)))) (q (q (q (w 0xe140cc80010086 0x4a441e87bb0a4e 0x12ec0fd807480e7 0x175c5658a5505d2) (w 0x226265850880eb 0x5ac03c843506a2 0x38452c875500e6 0x1b4c06e80e701d6)) (q (w 0x17dc47589530cb2 0x7fc14581fb03e2 0x1eec417808b0b46 0x20f41c1837f04f2) (w 0x14c0ae80750b3e 0x20b4311883d0bae 0x20a441d880917ca 0x168c2ad852b105e))) (q (q (w 0x10e2029c0490096 0x12ac03e843f07aa 0x171c0e686df05be 0x137426f84530812) (w 0x127a039c55b09ca 0x142423b8235087e 0x1cc4a7860f1282 0x1c6c36a83570652)) (q (w 0x4bc34486b50e4a 0x1a6434f81290262 0x156c4d281450d2e 0x1842046c379055e) (w 0xd3c38c823b00e6 0x1a34344828b0d6e 0x7dc0a783150d1e 0x4a41bc82af0ab6))))) (q (q (q (q (w 0x34a039c12f0262 0x1cc49889570462 0xabc2ad8131025e 0x73422b4073811a) (w 0x142437086bf09ce 0x1f421a80e706a2 0x5ac0b48a6300f2 0x1a3431e86d5069e)) (q (w 0x156c039829f0d22 0xabc46987e3115e 0x1ce43c859f1042 0x12bc36f86bb0175) (w 0x139c10384ab078a 0x1b5455a832914b2 0x1a7c392871b11d6 0x205434b86990d36))) (q (q (w 0xf0c04440a38bae 0xd92044c07d086a 0x5dc059896f040e 0x1dd4044816d01ba) (w 0x23ac1ad8a59025a 0x1c7c32f863f0daa 0x8c430687230e42 0x25640fb828b0476)) (q (w 0x175c0518aed134a 0x1edc020882306f2 0x1062ad852b102a 0xd7a051c4110d05) (w 0x28c09484f9008a 0x2cc3c88759079e 0x2a1c1bb81cf01ba 0x254434486791862)))) (q (q (q (w 0xc7415783af0d2e 0x1fa42728a22808b 0x1b421a833f0a12 0xf3c05140bb8332) (w 0x37425180d387b6 0x129c3b580bb145a 0x1c2452c8533007e 0x2cc434289510daa)) (q (w 0xa2c0f781fb03e2 0x14ac1b8837506e6 0xc74157808b0b46 0x1e4409488b30fce) (w 0xb7c06a40bb825a 0xd5c00e81f10462 0x254434486791862 0x4bc05d8bc50d2e))) (q (q (w 0xabc2ad852b0262 0x7645987e7063a 0x5ac1af807900dd 0x1a14340863d128a) (w 0x3ac14581f11662 0x292c1ba837301ce 0x22cc022801d0dde 0x22c2d1855b0fce)) (q (w 0xc7415781ff053a 0x14741a884ca803b 0x4bc0d480eb0976 0x2b2c1748a550262) (w 0x175c15a893112ae 0xc7400e804586f2 0x1cc2cf8041055e 0x12404580530c46)))))))) (q (q (q (q (q (q (q (w 0x7629585a30096 0x190425d84e90171 0x2b2c52a813101d6 0xde415a89570e4a) (w 0x222443d8697055e 0x1f14173880f1a1a 0x14ac039801d10da 0x14c311808b0b46)) (q (w 0x17a00ec04b0092 0x2b2c1748a55025a 0xde42eb82b50be2 0x226c44e88130cba) (w 0x14c311801d111e 0x10624e801d8096 0x16dc0fa86e31945 0x2d2427b8aa70dba))) (q (q (w 0x12600e81130252 0x2a9c6598a810ec9 0x244c189832b09ee 0x236c34b83ad075e) (w 0x78c39f80dd02d2 0x104024859f03fe 0x6c2024c01d0226 0x1cfc1378581173e)) (q (w 0x9e42cf81ff03c6 0x164400e81130092 0x150a024c01d1aa6 0x1ac41f084a713ee) (w 0x30c454380dd0166 0x7fc4a888eb03ca 0x327c34b869b0dba 0x63c1d784f7154e)))) (q (q (q (w 0x327c16e404b8226 0x171c38186870cf2 0xb7c370866d039a 0x114c36e80110786) (w 0x2d246a584f7154e 0x156c0948131025e 0x1d0a029c1130fb6 0x129c5df851b172e)) (q (w 0x7941f086b10a86 0x37427b8aa70dba 0x292c0ff89130166 0x14c2cf86ef1492) (w 0x20745f3804b04f2 0x14ac6a981130dd6 0x10400e80490b22 0x32cc371875a8093))) (q (q (w 0x12e189832b0e6a 0x21e425782a70165 0x17e0e3844880a7 0xc4c02581ad1096) (w 0x21d40f180530b5a 0x334c051406f90f2 0x1df4358875909ee 0x30c41bb81cf01ba)) (q (w 0xabc4a886891662 0x137423c8cd280e7 0x1a0437e85c708a6 0x1a8c33581cd05ee) (w 0xdcc0c4863309ee 0xebc5e282850512 0x2cc25380730d2e 0x343415781c90b5a))))) (q (q (q (q (w 0x327c0ff806f101e 0x21d443687c510f2 0x742ad852b0092 0x7431640418082) (w 0x7600e8b4b0082 0x2022020c27518d9 0xfd4311804102ba 0x102024c729003a)) (q (w 0x47c0ab40418c46 0x4a413885eb01da 0x74020406f8a26 0x1b540448a628083) (w 0x24d434b869f11b6 0x1ce1bc83d3134a 0xc54256848d11e9 0x1b3c1d5832903ee))) (q (q (w 0x195c46d871b0d2e 0x1b0422c40798952 0xf0c367808b8d7e 0x1f421b812f0112) (w 0x16c403c816d14c6 0x2084469837900e6 0x8741e988af0fc6 0xfd4059804101d2)) (q (w 0x106024801d0c46 0x10400e83171945 0x3a410e8d5280e7 0x10403981c50166) (w 0x22a020c01d0a26 0x1f421b812f0786 0x17c40cd88df0d2e 0x9d4409865d01d2)))) (q (q (q (w 0x2cc1bc859f03fe 0x7431183f5113a 0x10444d87cd0092 0x2c42020c041192e) (w 0xeb4131856d0252 0x1bc22f4049926a 0x12412f825915e2 0xa405e80628093)) (q (w 0x1f1c0f382d10826 0x253c3be84e5154e 0x144c42884bf15c2 0x2bc40378cb680e7) (w 0x12406e807304be 0xc4c19583250eb6 0x21e443d84af06f2 0x7a024c86d0f8a))) (q (q (w 0x114c1f784150d4e 0x20e42fd8ac506ca 0x176c36088eb0daa 0x1a5c34d869f0baa) (w 0xde429589591462 0x9d40ff401f895e 0x2cc00f8d0d0092 0x2a9431183f510f6)) (q (w 0x21e4414886d0a26 0x22c44f083fa803f 0x1a5419c8305162e 0x21d2024c51308ba) (w 0x104435801f063e 0x7240594073803a 0x21d4039880f038a 0x10443c886b003e)))))) (q (q (q (q (q (w 0x10c200ec01d0a26 0x3740e787030d0e 0x143425185430b86 0x153c2638a9507b6) (w 0x175c00b8779079e 0x211c3df862310aa 0x7e412880b055e 0x2a9c522864d0f81)) (q (w 0x5c59787790426 0x116c31188550bae 0x1efc00f8b0b09b2 0x202c1578853108e) (w 0xd04527401f904a 0x12bc07785030252 0x202c053801f0166 0x2114429899f02f6))) (q (q (w 0x1f0200fc01d1082 0x4242d484a108ce 0x3bc0b14041821e 0x29c02080b3095e) (w 0x103c4cf817b1016 0x2114429801f0816 0x257a00fc01d1082 0x10cc21a841f00de)) (q (w 0xd94562832909ce 0x202c07483d3041e 0x2cc257899f02f6 0x7c31183f510aa) (w 0x214c41288470f7e 0x2cb400e8841108a 0x8aa00ec01d1082 0x104c5e683bb0382)))) (q (q (q (w 0x2a8c382840b03ce 0xc5c28988510092 0x1184241867c803f 0x31b2020c5130bd6) (w 0x243fe8adf058e 0x61464b801d1272 0xae2024c01d1272 0x17e411880d50836)) (q (w 0x7ec55a83570c1a 0xfc1bc85d71246 0x1a5c3848623034a 0x254444b89450e36) (w 0x2a1c2c8859f0d02 0x12404b865d055e 0x2cc2ad852b1272 0x1f340048bbd0292))) (q (q (w 0xfe00e8185111e 0xf7c0ff8ced0895 0x1f8430d865b0b3e 0x55c23584d30d4a) (w 0x1c341e784f109ee 0x1acc54940498a26 0x8445ce82d71122 0x1be2898b37006e)) (q (w 0x18c37983df1369 0x904552806f0082 0x1be01b85130c46 0x7c0f389b30419) (w 0x1eb41ce401f8a26 0x8340c98ad303be 0x19f428989b3097e 0xdc037862d003e))))) (q (q (q (q (w 0x12455387150f9e 0x1c3456f81711272 0x7400481850ffa 0x167c0bd401f807e) (w 0x1b0436a8296806f 0x15cc30587190e42 0x268409b829d0b7a 0xdc04b80ef0142)) (q (w 0xcdc2eb854f089e 0xf3c27b859110aa 0x211425787fd09ca 0xde42080090166) (w 0x57c063803b1611 0x34426e83d7049e 0x5c431180a1026e 0x21143fe8adf0012))) (q (q (w 0x7c429870d006e 0x7c4208b2d003a 0x55c23580a0806f 0x28201fc4f109ee) (w 0x2114386803f0e2a 0x7601b801f003a 0x44200fcb5703fd 0xde09d84dd0122)) (q (w 0x272411c80dd1479 0xfe1bc812d09d6 0x2964273823b093d 0x269455a860d0652) (w 0x1c44350871b0daa 0x175c1bc87130e16 0x1d8c07c80b28093 0xc4c19584af164a)))) (q (q (q (w 0x165c02485f70bea 0x175c28786cb0a8e 0x30941558ab28093 0x11442fa83130e16) (w 0x175c024887300a6 0x188c2a388c706f2 0x2eec28786cb03c6 0x7fc3da85a311de)) (q (w 0x114463404998c6 0x2b64157831d0c46 0x2eec64d88ef0092 0x740c1801d0f6a) (w 0x118c25b84cc808b 0x3122024c32914b2 0x32ca022c01d008a 0x182029c1e30e6a))) (q (q (w 0x254401e82df06ba 0xeb40a286970262 0x745dd403d855e 0x84c094845e80df) (w 0x1e600e88ee80e7 0x41400582910b01 0x188c5d782e101f6 0x318c0ff820b03c6)) (q (w 0x1142328ab1003a 0x22e0fe81fe8017 0x13944ca89f90dcd 0x1b5416d83650a8e) (w 0x1a842ea86890d82 0x256451886970d3e 0x188c18988c706f2 0x12bc63181ff0416))))))) (q (q (q (q (q (q (w 0x2cc03c8045003a 0x7464d806f0016 0x740c1801d0f6a 0x25e075816c8017) (w 0x174a044c0890786 0x237c0b580eb01ce 0x228c3eb80490112 0xde418e859714b2)) (q (w 0x1a7c36a869711b6 0x157427640898be2 0x1df45a38d0315d6 0x15458682fa8143) (w 0x199446880dd0faa 0x1bfc46f40a78bd2 0x284053812919a6 0x254438d808910e6))) (q (q (w 0xde42f886970d32 0x119418e8623118e 0x46c46340898342 0x1e404480b30c46) (w 0x2c0378045003a 0x7464d801d194a 0x740c1801d0f6a 0x2c00e8c488017)) (q (w 0x2aa022c8330017 0x2c45c406f8396 0x2b2a044c62300f3 0x2cc0a684af0096) (w 0x7fc64a877300de 0x20cc69783791922 0x23418e80748097 0x166c44f87d31032)))) (q (q (q (w 0x254433c406f86f2 0x11fc34b82af0a62 0x1bc1738871101e 0x175c1bc8ced0096) (w 0x34bc62b8c9503fe 0x2c28b88331922 0x1d3c03c85a30112 0x12e005870f0016)) (q (w 0x1d6a037c773061d 0xc4c195806f01ea 0x1d63c983aa80df 0x2b6c18782bb02c9) (w 0x302a03cc0fd03c2 0xfc403c40a18576 0x21604281fe80f3 0x3432053c0f30e5d))) (q (q (w 0x15b205cc31d0852 0x22469740bb8252 0x1ae411b40898016 0x1b0436a80b5158a) (w 0x14bc34b869f0bb6 0x1ce403a89591462 0x534438886d00de 0xfb431780790166)) (q (w 0x32541bc80ab0ee6 0x173c27287ea80df 0xbe409482ab0bba 0x28c203ac46511be) (w 0x2e2c25383cf045a 0x199445f8a1f07ca 0x11940d0807501ba 0x1a5c344895106f2))))) (q (q (q (q (w 0x1d64ac86990e36 0x3a425780bb11bd 0x2e44ac80750166 0x315c1bc8c9500de) (w 0x2c02580450112 0x2c3a7800b1926 0x2c387800b1172 0x2c0c28c94808b)) (q (w 0x2e005870f008a 0x245403680990359 0x3745ef830904f2 0x1160f182a30d96) (w 0x116022850f0d95 0x25a025c30d06b1 0x79c66b406f80fa 0x13941e782cc80eb))) (q (q (w 0x2d24682814680f3 0x2514301804a8113 0x4a4403816b0cae 0xdc05185111882) (w 0x154c2ad80790112 0xde295854d06f2 0x1b403f830903fd 0x137a01bc539006e)) (q (w 0x103c4f0804b8fc2 0x44c01b85450e0a 0x14c02f81ac806f 0x17e2aa81cb0c02) (w 0x1b2c36e80830611 0x17541fc40798396 0xc0c653860511b6 0xf6c400854301ba)))) (q (q (q (w 0x156c27283cf098a 0x11603c80448107 0x2a9c30c83e70105 0x37c03f87650112) (w 0x1b74207804503fe 0x156c08988a7119a 0x2d1a022c00b00ea 0x7fa03ac1290146)) (q (w 0xcc2f2403f807e 0x1c140f388b105a2 0x92420786210c4e 0x144c53a88510ff6) (w 0x20e09d809080f3 0x212a044c4ff082d 0x120c26e40918676 0x69c0a540978f66))) (q (q (w 0x116c032409983e6 0xbf2032c4a10946 0xabc618812f0132 0x10541f5835c8133) (w 0x141c22a83e90042 0x293413684990a16 0x91c3158b068043 0x1840f980208147)) (q (w 0x23ac31d86c50d9e 0x2af4516865911b6 0x2852010c2af01de 0x26404086850daa) (w 0xbf2040c12f0262 0x6600c801b18fa 0x23ac31288890be9 0x298c52786590b56)))))) (q (q (q (q (q (w 0x111c3e288750102 0xabc29580210032 0x342c3158d7701de 0x164431588ca8033) (w 0x28c00c84af10f2 0x100c28540198166 0x2024415820f01de 0x2cc12380191052)) (q (w 0x16fc31b401985da 0x23240ff8ced076e 0x6e31587b5193e 0x1d41e183e708c5) (w 0x1962010c7c510da 0x12d40b585ab05fe 0x2ba434387dc8103 0x23dc2fc84450e26))) (q (q (w 0x4dc0cf80a68133 0x233c48e40a388ce 0x1f1c13983e10d62 0x84040806d0146) (w 0x139427484e7154e 0x1d6c68f89c70f96 0xb0c3da887510f6 0x6464f81ff0c4a)) (q (w 0x3ac06e8d770036 0x861238b0701c2 0x1b8402481cd0e01 0x1d0c36886dc8093) (w 0xf0c1a8851b0086 0x44c45388cd0092 0x3ac01085910fb6 0xb0c647852b01ce)))) (q (q (q (w 0xabc64f81ff0c4a 0x35dc00d8247160e 0x28c1e587c68043 0x28b4040832100ea) (w 0x1ed455388751aee 0x247414985588087 0x1f1c13983e10796 0x1b404c83210146)) (q (w 0x1f2c2728aa70086 0x21d443d8d1f138e 0x7fc31282c30f6a 0x2c1c1578019193e) (w 0x846bb801b048e 0xdec240860c8087 0x195c3e489450e36 0x293a03ac16d145a))) (q (q (w 0x1d403e84350786 0x1f6c45388cd0092 0x35dc01080430b22 0x18941618c8f0a56) (w 0x6c1238b07055e 0x18dc1e380828043 0x1f1a021c6b100ca 0x28c021800301ee)) (q (w 0x21ec67f80170f96 0xabc312886d0f8a 0x1262538247160e 0x10c00180f70db9) (w 0x233447280170f96 0x16443ed8113114e 0xabc01084a70092 0x2c1c00d80190c4a))))) (q (q (q (q (w 0x192001c49d048e 0x18ac0014017821e 0x2b0425f400385da 0xe31480028033) (w 0x57c06383b114a5 0x21ec4e384e509ba 0xf5c31280d10076 0x1df4669875b095e)) (q (w 0x18dc089859110f2 0x5fc14c8a471486 0x2d2c3da866302f2 0xc00480b302e2) (w 0x18ac3148c9f03fe 0x3e00788948037 0xee43b080c10581 0x184c31b81d90266))) (q (q (w 0x18945218b9500ae 0x198c0ff82990c52 0x2d2c3da8c9f02f2 0xc00481711192) (w 0xe45c862b0036 0xa00dcca7101d 0x7aa001c9770c56 0x13ec4f0402188ce)) (q (w 0x103c26c84df08a6 0x10e48b80210d9a 0x1c9a024c29903fd 0x7540ff4075836a) (w 0x20611381fe80fb 0x7fa041c21b03fd 0x7840ff4099844a 0x29e0f281fe8147)))) (q (q (q (w 0x7fa05ac1d703fd 0x9dc0ff40bb923a 0x31e11181fe817b 0x7fa068c1e303fd) (w 0xa540ff40d584d6 0x3a614781fe81bf 0x7fa075c2571009 0x26340ff40ed95ea)) (q (w 0x3de4c281fe81e7 0x7fa07dcad503fd 0x1d740ff40fd964e 0x42612b81e8820b) (w 0x7fa087c52103fd 0x2e8c0ff41119516 0x47e4e581fe8237 0x7fa090cba703fd))) (q (q (w 0x301c0ff412d8b02 0x4ce5cf81fe8263 0x7fa0a2c99703fd 0x1f7c0ff41478ba2) (w 0x52e58181fe8293 0x7fa0a6cc3903fd 0xe7c0ff41559866 0x5765b881fe82af)) (q (w 0x7fa0afc2570455 0x161c0ff41638cce 0x5de69681fe82cf 0x7fa0bfcd5f03fd) (w 0x33b40ff418390c6 0x62e1da81fe8313 0x7fa0c7c6ab03fd 0x2a740ff4193874e))))))))) (q (q (q (q (q (q (q (q (w 0x67e52381fe832f 0x7fa0d0ca7d03fd 0x1be40ff41a59846 0x6b623781fe834f) (w 0x7fa0dbc8ad03fd 0x34fc0ff41c18e96 0x71e1b381fe838b 0x7fa0e4cd6103fd)) (q (w 0x6540ff41d18b76 0x75661281fe832b 0x7fa0ebc70703fd 0x2540ff41d9865a) (w 0x77e5cd81fe812b 0x7fa0f0c5ef03fd 0x12140ff41e3972e 0x79e37181fe83cb))) (q (q (w 0x7fa0f4c47303fd 0x31c40ff41eb889a 0x7be58981fe83db 0x7fa0f8c59903fd) (w 0x23c0ff41f38b3a 0x7d63b781fe811f 0x7fa016c02d03fd 0x48c0ff40938126)) (q (w 0x2b605681fe8247 0x7fa0fbc20b03fd 0x1dcc0ff41fd8bc2 0x82e56b81fe840f) (w 0x7fa0ddc1bb03fd 0x6bc0ff420d8536 0x50e0a181fe835f 0x7fa08ac11503fd)))) (q (q (q (w 0x5940ff420f8a6a 0x85661581fe82cb 0x7fa10bc6ad03fd 0x1b0c0ff421b8c5e) (w 0x17602e81fe843b 0x7fa07fc0ff03fd 0x17c0ff42098412 0x88e15181fe80bf)) (q (w 0x7fa048c09103fd 0x14c0ff422597be 0x89e16381fe80a7 0x2ca0e5c1cb03fd) (w 0x18ac00141ff8012 0xc00589988007 0x18412d89a48457 0x18f431d8697157a))) (q (q (w 0x8b6348868d0d12 0x8c645c86270455 0x22e2119c6310755 0x3bc6ae42358c4e) (w 0x8c400e8976846f 0x139402142398006 0x295425385650e4a 0x17c41bc84510d2e)) (q (w 0x27ac31187b113a2 0xabc3cd82f50f5e 0x188c3d840438f46 0x12bc11ec4510477) (w 0x90402180b28483 0x1e6c17a87af13d6 0x2b438940438f46 0x1ec44e883790bf2))))) (q (q (q (q (w 0x1ff425781170c46 0x27ac3d1804303fe 0x1e643cd82f50f5e 0x8e40018231003a) (w 0x8c400e879e8087 0x10e021859f0006 0x1d42056c4e514a9 0x42c4dd81ff8406)) (q (w 0x10c37a410b824a 0x761188003003a 0x164429440438c42 0x1c1463081130b12) (w 0xa340cb806300ca 0x1a2c24d42038de2 0x114c1b883d106ae 0x12441798b3701da))) (q (q (w 0x162406c82d30e0a 0x154c2fe860100c6 0x4dc22984dc81b3 0x29c1e880fd12b6) (w 0x150429f81cf01aa 0x3b42ff80d881db 0x8c4313804305ea 0x3661578213003a)) (q (w 0x2514420837906ad 0x18408986810b22 0x104c0ec81cf0e0a 0x357402b80d9079e) (w 0x16cc109800301de 0x74313849d055e 0x2cc4bb80430462 0x7431382f50406)))) (q (q (q (w 0xcda030c0430462 0x2d2c03089390b22 0x15a45d581930cf6 0x189c5e9858b02be) (w 0x8c4021801d0006 0x3ac0cb81b080c3 0x12c3f08b0b13c2 0x2a9420584251086)) (q (w 0x186021823100c2 0x36601089170369 0x25dc4bc817d0432 0xc10b85b3093a) (w 0xa34021858b00c2 0x3ae64f8231003a 0x53c453859110d9 0xc640d4812f007a))) (q (q (w 0x8b4119835713de 0xde4157855b030a 0x16cc24e897912ee 0x10c29580031696) (w 0x3ac64f80b30462 0x36201ec01d0c4e 0x25dc0be82190992 0xc2d9849d12f2)) (q (w 0x3660218231003a 0x3bc11b87a70385 0x16cc24e8977055e 0x2cc02684f50e1a) (w 0x10c001821701b2 0x1b5a026c03d00c2 0x12744bc82af06f2 0x114c26f81290b66)))))) (q (q (q (q (q (w 0xc0268a6f085e 0x102c030850d0086 0x743138c9f007a 0x255c29c8aa8807b) (w 0x59c06e82250baa 0x160c2b980650af2 0x103c10b850d10fa 0x8448b81bd0312)) (q (w 0x25dc0be82190992 0x25e41bc82af0106 0xf424e85b3193e 0xc118801d0086) (w 0x14242d386108043 0x1b2436c87230072 0x21b43e2815102de 0x8cc18a80ef0b22))) (q (q (w 0x60201cc2af06f2 0x6e41e9828b0956 0x1f6c4538875011a 0x8cc18a83190072) (w 0xde4157855b01de 0x84059822f12ee 0x12744bc8b4b0b66 0x8c4021803d0a56)) (q (w 0x743138c9f0006 0xe600189788043 0xe45a5818512ed 0x8600e86270042) (w 0x102c21280730095 0x250405880e4807b 0x20c27282b70ae6 0x11ac26b800d012e)))) (q (q (q (w 0xf403181d90e0a 0x6245a585b306f2 0x25e40b185130082 0x156c61682e3093a) (w 0x8c4010801d0c42 0xf664f800305ea 0x30b401c81851695 0xf411880210ab6)) (q (w 0x274200ec01d0c4e 0x1ed2010c0030016 0x169c49f4039803a 0xde427580b11282) (w 0xc005899a807b 0x2c110401d803a 0xea40ce40418006 0xe4313801c8087))) (q (q (w 0x90c1988052803b 0x2440a28c810102 0x6cc2e6403981a2 0x2c4bb404d836a) (w 0x19631080618006 0x402039c01d160d 0x1c72040c0730006 0x72c02f8cd301a6)) (q (w 0x130202fc0d10006 0x88c328821d036e 0x79c259408381a2 0x1b409480390ada) (w 0x20c06e816d02d2 0x1a5c46d805f0166 0x164401e8c850f96 0x12744bb83790122))))) (q (q (q (q (w 0xdc02240399172 0x17201bc8750006 0xd34029813b081e 0xdc18d8209067a) (w 0x1f6c453803f0f96 0x25dc5a588b90072 0x24404085b3093a 0x194001806100e6)) (q (w 0x18b403c88b8806f 0xc032803700e6 0xc0b087b5193e 0xe6103821a806f) (w 0x19c06480c102b5 0x19ec12281a503be 0x89c640812d065e 0x81c08b8c5b0356))) (q (q (w 0x2c3cb82110f5e 0x167c01b801d0006 0x2c11587a30f3e 0x8f201ec0410006) (w 0x1ebc04587a30aca 0x1e5c3cd874d0f32 0xdc00e80030016 0x1e7c01e822b0b3e)) (q (w 0x22a01ec0030016 0x743cb87af047a 0x2c3cd874d0f32 0x8ac2cf80370006) (w 0xf40cc87a30aca 0xf6001800b0f3e 0x4b40d98515032d 0x88c08d8b910dea)))) (q (q (q (w 0x3e410e81d30ca2 0x743cb80d1006e 0x89419a87b0807f 0x1b6411186230d42) (w 0xfc0598ac50442 0x1e643d787a30886 0xf4395879f0f36 0x2c3cb80d1006e)) (q (w 0xfe115801d0006 0x1e6c3cc89590475 0x2e32020c0370006 0x1a7c36a87a30aca) (w 0x1e6c01f874d0082 0x2c01e872b0f3e 0xc0058bb70006 0x1e8c01c80aa807b))) (q (q (w 0xc4c07c86ec8073 0x13ac2578ba50166 0x188c3d880211a3e 0x1e643d780370442) (w 0xf43b6822b0f36 0x74001800b0f2e 0x86001800b0f46 0x1e8c3d8856514cd)) (q (w 0xdc010874d0c46 0x2c01e876d0f36 0x2c5db40218006 0x1ff2010c0210006) (w 0x1e5c3d780370072 0x8400e80030016 0xf60018ade8073 0x1ff401b82270115))))))) (q (q (q (q (q (q (w 0x2c3cb803d0072 0x84004801d0006 0xe001800b176e 0xe0018627006d) (w 0xa005c3290665 0x5e404a401d86a6 0x2e22010c003031a 0x2be41b78105059e)) (q (w 0xaf400140378006 0xf615f80028073 0xa01fc3870005 0x87c0014041871a) (w 0x14e1148002808b 0xa02ec0990005 0x504001405f8bce 0x19609f800280c3))) (q (q (w 0xa033c13d0005 0x4d400140738272 0x2061b4800280f3 0xa041c36d0005) (w 0xe54001408b86d6 0x2461b78002811b 0xa04ac2c50005 0x31c0014097813e)) (q (w 0x27e16480028133 0xa055c3610005 0xe4400140b18726 0x31e2f980028183) (w 0xa064ca350005 0x3ec00140d381ee 0x3964b6800281b3 0xa075c2510005)))) (q (q (q (w 0x1d1400140ed93e6 0x3ee082800281ef 0xa080ca110005 0x321c001410599f2) (w 0x4b64e280028237 0xa097cb7d0005 0x158400141358ece 0x4e62ba8002826f)) (q (w 0xa09dcc030005 0x51c001413d8f1e 0x5063bf8002827f 0xa0a2c6530005) (w 0x52c00141478292 0x52e0a680028293 0xa0a6c1550005 0x1fd4001414f8b0a))) (q (q (w 0x5560ae800282a3 0xa000c01d0001 0x7405b415b998e 0x5761508002816f) (w 0xa0afcce10005 0x29c400141619a8a 0x59e0c7800282c7 0xa0b7cd190005)) (q (w 0x207c00141799132 0x6060d6800282fb 0xa0c2c3630005 0x70400141898e2e) (w 0x63e62e8002831b 0xa0c9c6930005 0x22d40014199838a 0x1ae0358002833b))))) (q (q (q (q (w 0xa0d4c1c70005 0x74400140db81b6 0x6ce1c78002835b 0xa0cac1950005) (w 0x75c00141b58602 0x70635e80028373 0xa0e1cb510005 0xb2c00141c59ada)) (q (w 0xd601a8002838f 0xa0e5c1db0005 0x94c00141d185d6 0x75e245800283a7) (w 0xa0ecc6e50005 0x7b400141db83d2 0x79e0f7800283bf 0xa0f4c58f0005))) (q (q (w 0x23c00141ed83e6 0x7be0fa8002811f 0xa016c02d0005 0x2be400140938126) (w 0x48e091800283e7 0xa0fac20b0005 0x2ffc00141bb8376 0x26e04d80028407)) (q (w 0xa0d7c1af0005 0xf040014115822a 0x41e0838002840f 0xa00ec01d008d) (w 0x14ec0014047884e 0x16602c80028413 0xa105c20f0005 0x37c0f1400381fe)))) (q (q (q (w 0xcec03e81b481ff 0x78e02e874e80fb 0x15f2107c0cd1711 0x34bc38780b90bae) (w 0x65462380b998ae 0x664040809106e2 0x84e28b81930ae6 0xe840ac81530151)) (q (w 0x18ac0f340a98c56 0x81405486f309e2 0x78400680e50356 0x7040f98b91019a) (w 0x2e2054c1070302 0x34bc38788d5070a 0x2a40338155188e 0x64c0cc85730426))) (q (q (w 0x78c45c81bb0a2e 0x3960d989e48173 0xeb44058a630f35 0x21120a9c6a10cbe) (w 0x204c3d1865d0006 0x2cc0a986d918ce 0x3941d081bf028e 0x9e462381171986)) (q (w 0x4a40338065032a 0x20404881ad06e2 0x2d40a081da8007 0x78426081ab023e) (w 0x2e4001803d013e 0x1d3c0f188b90376 0x61405481da8007 0x5240c58131010a)))))) (q (q (q (q (q (w 0x2b7c38687fd00ce 0x22e40dd805d0c56 0x18ac2ca8118813f 0x22e4001809f001e) (w 0x145c0d74003846a 0x1740c281790372 0x7b40518306801f 0x3941d0812f037e)) (q (w 0x55403481370102 0x624007806100ca 0x1d3c123805d02fe 0x472001c0031172) (w 0x3e02e81ed025e 0x35433d83310369 0x52a04fc07d012e 0x69a051c00d0162))) (q (q (w 0x46c62280bd0402 0x1bc68640a983e6 0x3bc3438423003a 0x2ac35485cc803b) (w 0x2d648a83a080df 0x2e60b58a630881 0x9e01180270209 0x25c0fa80ff0cf5)) (q (w 0x37c074813681ab 0x7d40cb846c81cb 0x3a628780990006 0x2e2207fc1850f69) (w 0x1043a8411988d6 0x174074411b8182 0x26402e820f01d3 0x172c5c4412f81fe)))) (q (q (q (w 0xc097805f01ae 0x4be07f809900ba 0x7cc0e0806b0019 0x4bc006c003042a) (w 0x44406f8b908263 0x7cc08380030146 0x4c4316812f0382 0x37e06f81108147)) (q (w 0x4c60e581f30981 0x28e051812f006d 0x20c08080b10c59 0x1545ec40b1825e) (w 0x942e4802f009a 0x2c4260811103ca 0x3fc01e80eb0136 0xc09780a30152))) (q (q (w 0x8541d9813e809b 0x2c6315804c8147 0x1de442286cf1af1 0x2af40cd88db10aa) (w 0x211416c823e81ff 0xc7451d410190aa 0x24da088c101178a 0x1dd44b7881309d6)) (q (w 0x442097c8211046 0x143c5bb8bbb039e 0x1041b8899b025e 0x17428781570cf6) (w 0x1423380b3012e 0xc5c4862301d2 0x1740588099009a 0xe407440b18116))))) (q (q (q (q (w 0xc05881570cf6 0x1742878097009a 0x7d40a7867a8073 0x1ff408b819f02ae) (w 0x143c01c862b0e1a 0x134001805d012e 0x2c609880908073 0x2cc080819b0afd)) (q (w 0x129438687e5025e 0x8240fe81210a7a 0x33406283710982 0x7cc0e0800d00da) (w 0xb408381850302 0xc02681c90162 0x31cc5b9402d8072 0x1040778279017a))) (q (q (w 0x3040c6811b02be 0xda058c371031e 0x8ca016c02d0072 0x4ac05b8c490fda) (w 0xcc014856b023a 0x3642dc80bb07a2 0x188c31580ff00da 0x2b6402b801100ba)) (q (w 0x45416a82ef0346 0x266c04b867b013a 0x174315808b06e2 0x46053821b0166) (w 0xa60a1802f01e5 0x1bc01480111775 0x464229846103ea 0xc3118b8911a2)))) (q (q (q (w 0x22c02e8099009a 0xa40b34011805a 0x26400180ab00be 0x10408c80d48053) (w 0x22c008870d0ffa 0x18ac02e80990052 0x148a008c04d005a 0x151c3f6867305e2)) (q (w 0x114c4c787a503f2 0x137c4eb80b30206 0x15404e818309c6 0x6ac053805f019e) (w 0x13040f081230182 0x20c0f980910152 0x188c00881c901d6 0xc026802d0c56))) (q (q (w 0xa602e87b48023 0x7d2016c0670e19 0x143c008806503e2 0xe6001802900ba) (w 0x16e406c40418416 0x1360f883f10342 0x326c25c831d14cd 0x2b645dd8c49118e)) (q (w 0x15c0fa804d0166 0x174008806700ca 0xe402086230c56 0x8464d40398006) (w 0x2340be402180ae 0x1e403981bf0e0a 0x19403a80028083 0xaa2026c01100c2)))))))) (q (q (q (q (q (w 0x55431281cb004a 0x2f4017808f0022 0x1340018039014e 0x2ec012855880df) (w 0x22e0f680a70eb2 0x92c05a803f021d 0x1b3c6338b4a811b 0x245410680b911b6)) (q (w 0x22c059808d02fa 0x29c05e802f00de 0x19c0aa804d011e 0xe400881290006) (w 0x1ac01f8bee80df 0x1be03787b4807f 0xc03c807300e9 0x1d604380fc80e7))) (q (q (w 0xbc045c5b90175 0x1d4053808d817a 0x1940308155022e 0xc01c806f0022) (w 0x58c013800e80df 0x124172892902ea 0x53401f83b90102 0x85403581df17de)) (q (w 0xb40b880030c4a 0x1ed403780390022 0x45c03c811e801f 0x3c31587fd0e1a) (w 0x3e01c801100de 0x1ac05184c10101 0x9e001821503ae 0x19cc1788bcb0bf5)))) (q (q (q (w 0x2fc0d181270fda 0x18b430f844509ee 0x93446180810b92 0xd242a386db0496) (w 0x2454012854317de 0x48c042802f0046 0x35c08f80bd00da 0x440268005014e)) (q (w 0xc0078039004e 0xd2436d8124805b 0x64448a80250a86 0x214015802f0046) (w 0x1cc08f80a7017a 0xb40b8802100f2 0x9c00180110136 0x552010c039001e))) (q (q (w 0x1d2011c0110072 0x3242e780cb035a 0x1a45b481a7007a 0x840e48023022e) (w 0x4401c800f0006 0x29c046811e801f 0x840078003000a 0x316a002c0110072)) (q (w 0x3440bb842b1a42 0x34c30b862c801f 0x29b460c8b1700aa 0x20c1258bef029a) (w 0x91c0d580e5122a 0x143c082805d0126 0xc00280d1001e 0x1ff427c89768023))))) (q (q (q (q (w 0x4a40d4830f0626 0x1b413c80e50022 0x17408281ab0126 0x3440bd82470a1e) (w 0x460018005001e 0x6c41e482690ff1 0x5940e881c703a6 0x31c0ce812d0cf6)) (q (w 0x2540d28097027a 0x36a010c09901a2 0x3c00885131182 0x2dda007c003000a) (w 0x4dc0ec8033034a 0x143c52b8541003e 0x34402e80970132 0x460018005001e))) (q (q (w 0x1a40ea814d0ae1 0x34400881ab0372 0x460018005001e 0x6c401a808b0265) (w 0x24c04c802103d6 0x2540fb80c7026a 0x34400786230022 0x313a002c003000a)) (q (w 0x121c30283130b22 0x2c40db84fd0a72 0x21c0ef80df0982 0x13bc30e80b31712) (w 0xb3c03684dd0c9e 0x2a406281130556 0x70404880fb0106 0x14310800d03e6)))) (q (q (q (w 0xe82006c0290006 0x1840be81bd0c52 0x3e310806700ca 0x3c0328061037d) (w 0xa4002800d001f 0x2454125817c801b 0xbc05286290552 0x29c05e81ab010a)) (q (w 0x82406f84c08023 0x18a40c2870d0ffa 0xa4008800d006e 0x1c3200fc003000a) (w 0x4400686290082 0x3600180050052 0xa4008800f003d 0x7ca00fc003000a))) (w 0x3600f8029001a 0x3c0068029006d 0xc00280290022 0x3600286270416))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1254504712646430900230),(1,1884206),(2,2031662),(3,98967590600839),(4,1761313),(5,1010265462141132823406800273433),(6,1490990),(9,29233222134314316329594321042099601097795785900042),(10,9150643533480057020530),(11,1040449725114032278),(12,9150643533480527052914),(13,86444910960509036817276950),(14,589416584438427735152052024296547075489823),(33,20771459324013159049212607835098382370),(34,15772000427),(35,8670816491989286207622),(37,9298240006267967455386),(39,68312241727916948677771378),(41,15771984011),(43,1277980),(44,9298240006268302483570),(45,9297924710858509262909),(47,98415552807026),(49,14228750536),(51,1286299),(56,6277843550040196747335671491891840759009088443953099540021280),(62,136901479964718),(68,517249969260297448407461225141575915020360),(72,11946770586),(74,12282388594),(79,1121496924005982254),(80,824258247879999602),(86,66797763742179984220291104),(87,708186330525489717430808944659),(89,1753174),(96,12684992669),(97,3200327097279531363133591163359954430461231136),(99,100616455241842),(104,127005875298350),(109,12281856078),(118,9298240006267967193242),(123,136904365744242),(132,8523413684433464639535),(133,5030572429837740257951814373261448),(134,12885286945),(150,12416622746),(156,824252201572737178),(157,15772303499),(162,1040432681274671254),(168,15167807602),(173,10402971726),(174,1085496714423672977),(176,118209849516179),(178,833264898251276334),(183,129207784521867),(185,105563586494497),(188,100616723710066),(189,127005874454574),(192,129205233991726),(194,129204562903086),(195,1134992873239355453),(196,100616723824797),(213,96768433111086),(216,94018043199622),(218,136901547188390),(225,132506923581613),(226,100617461899414),(230,194620672491619),(244,136904835522726),(247,1040432129304059950),(255,101716906573991),(257,129207381893277),(259,100616723734642),(264,8892371075658583056529),(291,1581239),(298,15436611617),(344,11437499269896189689875),(376,136353804386393),(401,3925101312742167678799194081404364583195639833),(412,124259243802738),(468,123617277192009961460531234),(514,130869429999517199419834399),(521,127008761258150),(549,864771402066083873),(558,1058472920454709362),(562,14430134386),(574,14942074387581001416719),(600,86446091993499562355712026),(631,1040449725516693654),(633,117657945448526),(636,19647110820264355939172366),(647,15705333875),(649,129208120270962),(652,117651435413527),(667,29319661219454987001913369),(676,1080969470195408960),(694,97021979058146242017361942),(735,136354609651826),(757,124259109388402),(758,9298276030116244635762),(777,8671010163816297185394),(797,3449143),(800,13651153631026661179442),(804,3449113),(805,3547417),(810,131954281152545),(814,1116998272918749241),(815,3547423),(825,117659959230487),(829,98967590625448),(831,571996609764109550677930729494),(833,111064097464474),(842,1058472920454586482),(848,3547457),(870,80273610948638),(890,129208119345182),(902,12886179873),(909,3416445),(910,1044962120432017454),(914,3383667),(936,98967590600871),(960,8671014676764995158130),(995,80273610948686),(1014,1116998272919207993),(1022,12886081569),(1027,1040450275608289415),(1092,1135043453391888462),(1133,3383583),(1141,3449209),(1160,11806425149669892284448),(1179,309521584070576447957808676896),(1192,3383607),(1194,1445722008624758840),(1231,12885426223),(1233,19647110820264355939139598),(1270,1666447868389384290),(1274,1134973634403524686),(1318,26599578134303431016497166),(1331,4612122915974116999197),(1344,1040432681274515591),(1370,14020088512500852293692),(1374,10551929453568162258958),(1381,309521584070535900715876286496),(1390,12214255663),(1391,12886147105),(1392,4612122915974116933661),(1418,9298023808193931911324),(1452,105557411618831),(1499,385054),(1506,11806461178467179749408),(1508,58031317285805668635426830),(1511,6442835983),(1536,131948911910927),(1544,85222285762590),(1566,98967590600782),(1585,1916975),(1595,16643981359),(1608,1884207),(1615,1966127),(1621,1040455772226789511),(1631,215421213946507966182341214239),(1649,1116992768381034553),(1653,1044962122311065646),(1663,1116976276981882958),(1665,1134992874514653262),(1670,1116998272918601785),(1721,2039855)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568945 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x6140c081391629 0x7a4675400f848e 0x1f40d5800f0a1e 0x59404f81790c42) (w 0x1406881b50662 0x622007c00d0006 0xcc40b2809f00fa 0x340688005036a)) (q (w 0x7a438e40118006 0x30440f786cd005e 0x144008817309f2 0x5ec123800f0252) (w 0x9e4036833d0626 0xcc40b2809f0356 0x340688005036a 0x1664880038006))) (q (q (w 0x17dc2fc83f30085 0xc7434b8709178a 0x3e07382b0801b 0x32008c1fb075d) (w 0x2b74001400d8bae 0x97431d82fa803f 0x860b689a30cb2 0x8e20780530add)) (q (w 0x960018623193d 0x267a013cc9f0005 0xa601380030c56 0x2f2446d827d0019) (w 0x1f1443683a302da 0x3400885f68057 0x196446d88eb0d2e 0x137c0c380ac801b)))) (q (q (q (w 0x5c1e3840b0d06 0x4a4444801190f6 0x1d6c006851902d6 0x21e401580dd01c2) (w 0x1f1443d8ce31112 0x189c014859f10da 0x94002852b0006 0xc5db80270b46)) (q (w 0xae6b98002801b 0x1b7c25081cd13d9 0x17e423e80dd094e 0x1c94475800f05f6) (w 0xebc34b869b12a2 0x14ac31588411a1a 0x1fc43c87c50ab6 0x21046868cbe801f))) (q (q (w 0x97c00780b30c56 0xac444802704ca 0x34012800500fe 0x318c0018bb70006) (w 0x1d6a006c01f0006 0x2104189832b1502 0x1143a8400f848e 0xc44048812d03ba)) (q (w 0xea41d5401f8616 0x2c13d827d0646 0x13ba005c6970d9e 0x7c155864108a6) (w 0xb62cf8002803f 0x1c425d84b70111 0x1c6c47583a50bf2 0xbe32b86590186))))) (q (q (q (q (w 0x9f4017825f02d9 0x3e467f403384f6 0x1c94475801f0bf2 0x21041d786970d36) (w 0x8a01ac879048e 0x1f1c07c80170af6 0xcac00781610eb6 0x91c42080350626)) (q (w 0x188c43d887913ea 0x3c1b88046802f 0x2b841d783ad00ae 0x5c43484af0ada) (w 0x21ec43c82471082 0xcc09480238c46 0x188c4fa887b0ab6 0x1f14123884110f2))) (q (q (w 0xc2d1852b10da 0x8c007815a806b 0x5a446d8697075e 0x168c0018033006a) (w 0x21043e2886d0a56 0xac43c89f5048e 0x156c311802d10f6 0x33fa011c00d004e)) (q (w 0x4643c85f90022 0x51455a815d1a05 0x1c640088313074a 0x27d400f87250e12) (w 0x1ce4311887b10f2 0x91c420800304fe 0x16c68189368023 0x71461e804502ba)))) (q (q (q (w 0x38c257875b0422 0x188c43d82471082 0x44059401f81ba 0x37443c8129003e) (w 0x2104001827f0e72 0x97c0b54011848e 0x9ec13e802f0022 0x21b429585a30006)) (q (w 0x27d412388410f8a 0x156c311887b10f2 0x7e4aa83ae8023 0x3c0c384a71595) (w 0x5c0ad8067100e 0x21ec43c82471082 0x30402340178c46 0xc4c0078067028a))) (q (q (w 0x12bc570801f00ae 0x91c420801710d2 0x188c43d887913ea 0xac01180dd0022) (w 0x318c0068027005a 0x3244016886b0006 0x360018bb70006 0x432007c99f0005)) (q (w 0xc00680290746 0x144c027845c801b 0x197c00e801a8023 0x73c1e884990d92) (w 0x144c37a86130212 0x5e059800d0006 0x14da008c6950021 0x211442087570a92)))))) (q (q (q (q (w 0x2bc53380008037 0x1d6c279887b0962 0x2f3c46d86490f8a 0x1a6c03b807b00fe) (w 0xa0448889a30d2e 0x236c00540018ce6 0x233440e8abd1346 0x21d43b288a70fb6)) (q (w 0x2cc0008c01112e 0x2b7c059801b0ce6 0x1c2a887808003 0x70c2f680150792) (w 0x4c3ad40078a26 0x197c325886d0f8a 0x1b2403b807f0d42 0x1c2298497149a))) (q (q (w 0xbc400b8001001e 0xc56f802b0fda 0x19cc05986f5004a 0xc648800d0022) (w 0x2e2cf80da8003 0x318c0008003001a 0x32ac33d40018006 0x102c02281b100c6)) (q (w 0x3b407b81510bd6 0x3428980590096 0x463158026801f 0x4ec02f40018002) (w 0x144c23283390d2a 0x13d41014013801a 0x29342298006802b 0x2d6442984af002e)))) (q (q (q (w 0x3437a8003108a 0x1b2424c40078166 0x12bc33f840507a2 0xc63b80ef063a) (w 0x5e00685130c4e 0x5c32e8bcf0041 0x188c00180ef000e 0x4c059800d0dea)) (q (w 0x5ba003c0270c4e 0x1c56e4013881e 0xc00580050006 0x164c32a4005801a) (w 0x1e00280030c46 0x1c3868067001d 0x42a003c627000a 0x112c209803b0062))) (q (q (w 0x4c2f585bf00c6 0x5c40008067002a 0x6428987fd0e1a 0x1c00680050012) (w 0x6c2003c00504aa 0x2600080f101ea 0x31c18580a103fd 0x81c02980450012)) (w 0x1c000800d012a 0xc63180050e1a 0x22 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1.H4 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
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
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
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
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h55 h59 h79 h95 h97 h103 h109 h112 h125 h128
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u61 := (R u63 (R u55 Z3238 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568945 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4030,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z997 82),(R u98 Z1839 98),(R u128 Z3115 128)⟩,⟨⟨Z323,Z4117,Z323,Z323⟩,Z1191,(R u98 Z2148 98),Z3574⟩,⟨(R Z560 u79 79),Z1370,Z2448,Z3840⟩,⟨Z785,Z1514,Z2788,(R Z3952 u112 112)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4048,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1059,(R u98 Z1932 98),(R u128 (R u127 Z3291 127) 128)⟩,⟨⟨Z401,Z4142,Z401,Z401⟩,Z1224,(R (R Z2219 u111 111) u123 123),Z3619⟩,⟨Z614,Z1404,(R u34 (R u18 Z2561 18) 34),Z3878⟩,⟨(R (R Z826 u79 79) u112 112),Z1552,(R u55 Z2829 55),(R Z3970 u79 79)⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z4067 u103 103),(R Z191 u66 66),(R Z191 u66 66)⟩,(R u18 Z1095 18),Z2019,Z3341⟩,⟨⟨(R u65 Z440 65),Z4158,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1271,Z2252,Z3716⟩,⟨(R u109 Z664 109),Z1436,(R (R Z2642 u119 119) u123 123),Z3913⟩,⟨(R u82 Z906 82),(R u34 Z1719 34),(R (R Z2933 u59 59) u61 61),Z3988⟩⟩,⟨⟨⟨Z275,Z4095,Z275,Z275⟩,(R u55 Z1142 55),(R u109 Z2096 109),Z3488⟩,⟨Z518,(R u82 Z1316 82),(R (R u109 Z2327 109) u125 125),Z3774⟩,⟨Z721,Z1478,Z2732,Z3934⟩,⟨Z960,Z1792,Z2994,Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4034,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1007 82),Z1852,Z3196⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4121,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,Z1200,(R u98 Z2157 98),Z3589⟩,⟨Z590,(R (R Z1389 u95 95) u123 123),(R (R Z2459 u47 47) u64 64),Z3858⟩,⟨Z790,Z1528,Z2804,Z3956⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4053 u103 103),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1069,(R u98 Z1942 98),(R u128 (R u127 Z3297 127) 128)⟩,⟨⟨Z405,Z4146,Z405,Z405⟩,Z1234,Z2224,Z3635⟩,⟨Z618,Z1412,(R u98 (R u82 Z2587 82) 98),Z3896⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z1628 u31 31) u64 64),(R u55 Z2863 55),(R Z3976 u79 79)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4072,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1109 82),Z2029,Z3434⟩,⟨⟨(R u65 Z449 65),Z4162,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1280,Z2259,Z3724⟩,⟨Z702,Z1442,Z2652,Z3917⟩,⟨(R u82 Z912 82),(R u98 Z1736 98),Z2947,Z3995⟩⟩,⟨⟨⟨Z288,(R Z4103 u103 103),Z288,Z288⟩,Z1161,Z2106,Z3496⟩,⟨Z525,(R u82 Z1325 82),Z2343,Z3799⟩,⟨(R (R Z747 u31 31) u47 47),(R (R Z1495 u95 95) u125 125),(R (R Z2747 u119 119) u125 125),Z3938⟩,⟨Z964,(R u34 Z1800 34),Z3001,Z4016⟩⟩⟩,⟨⟨⟨⟨Z88,Z4039,Z88,Z88⟩,Z1021,(R (R Z1901 u97 97) u103 103),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z380,(R Z4134 u112 112),Z380,Z380⟩,Z1212,Z2166,Z3595⟩,⟨Z599,(R (R Z1393 u95 95) u123 123),Z2513,Z3863⟩,⟨Z794,Z1534,(R u63 (R u55 Z2814 55) 63),Z3960⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4058,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z1077 18),(R u98 Z1949 98),Z3318⟩,⟨⟨(R u1 Z417 1),Z4150,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1251,Z2230,Z3642⟩,⟨Z632,Z1424,(R u55 Z2601 55),Z3901⟩,⟨(R u82 (R u65 Z862 65) 82),(R u128 Z1645 128),(R u128 Z2896 128),(R Z3980 u79 79)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4076,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1120 82),(R (R Z2059 u103 103) u112 112),Z3452⟩,⟨⟨Z486,Z4166,Z486,Z486⟩,Z1286,(R Z2275 u112 112),Z3759⟩,⟨Z711,Z1446,Z2680,Z3922⟩,⟨Z922,Z1746,(R (R Z2961 u123 123) u125 125),Z4004⟩⟩,⟨⟨⟨Z308,(R Z4108 u103 103),Z308,Z308⟩,(R Z1178 u119 119),(R u34 Z2119 34),Z3524⟩,⟨Z541,(R u82 Z1332 82),(R u109 Z2362 109),Z3817⟩,⟨Z777,Z1500,(R (R Z2752 u119 119) u125 125),Z3942⟩,⟨(R u18 Z971 18),(R u34 Z1812 34),Z3017,Z4020⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4044,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1052,(R u34 Z1918 34),(R u128 Z3219 128)⟩,⟨⟨Z391,(R Z4138 u112 112),Z391,Z391⟩,Z1216,(R (R Z2195 u47 47) u59 59),Z3615⟩,⟨Z607,Z1399,(R Z2539 u97 97),Z3873⟩,⟨Z814,Z1540,(R u63 (R u55 Z2821 55) 63),(R Z3965 u79 79)⟩⟩,⟨⟨⟨Z184,Z4062,Z184,Z184⟩,(R u18 Z1088 18),(R Z1980 u47 47),Z3328⟩,⟨⟨(R u1 Z424 1),Z4154,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1264,Z2236,Z3697⟩,⟨Z652,Z1428,Z2624,(R Z3906 u103 103)⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z1653 u95 95),(R u128 Z2903 128),Z3984⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4081,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u55 Z1133 55),(R Z2089 u45 45),Z3463⟩,⟨Z504,(R u18 Z1299 18),(R (R (R u109 Z2323 109) u111 111) u125 125),Z3764⟩,⟨Z717,(R (R Z1470 u31 31) u61 61),Z2699,Z3926⟩,⟨Z950,Z1769,Z2969,Z4008⟩⟩,⟨⟨⟨Z315,(R Z4112 u103 103),Z315,Z315⟩,Z1182,(R u34 Z2132 34),Z3553⟩,⟨Z548,(R (R Z1364 u31 31) u59 59),Z2374,Z3830⟩,⟨Z781,Z1504,Z2781,Z3946⟩,⟨(R u18 Z982 18),(R u98 Z1827 98),(R (R Z3094 u59 59) u64 64),Z4026⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4031,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z998 82),(R u98 Z1840 98),Z3117⟩,⟨⟨Z329,Z4118,Z329,Z329⟩,Z1196,(R u98 Z2151 98),Z3575⟩,⟨(R Z564 u79 79),Z1375,Z2450,Z3841⟩,⟨Z786,Z1515,Z2789,Z3953⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4049,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1063,(R u98 Z1936 98),(R u128 (R u127 Z3292 127) 128)⟩,⟨⟨Z402,Z4143,Z402,Z402⟩,Z1225,(R (R Z2221 u111 111) u123 123),Z3620⟩,⟨Z615,Z1406,(R u98 (R u82 Z2577 82) 98),Z3879⟩,⟨(R (R Z827 u79 79) u112 112),Z1606,Z2859,(R (R Z3972 u79 79) u112 112)⟩⟩,⟨⟨⟨Z194,Z4068,Z194,Z194⟩,(R u82 Z1103 82),Z2020,Z3372⟩,⟨⟨(R u65 Z443 65),Z4159,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1273,Z2253,Z3718⟩,⟨(R Z665 u79 79),Z1437,(R (R Z2645 u119 119) u123 123),Z3914⟩,⟨(R u82 Z907 82),(R u34 Z1723 34),(R (R Z2934 u59 59) u61 61),Z3991⟩⟩,⟨⟨⟨Z281,Z4097,Z281,Z281⟩,(R u55 Z1145 55),(R u109 Z2097 109),Z3489⟩,⟨Z519,(R u82 Z1319 82),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3793⟩,⟨Z723,Z1479,Z2733,Z3935⟩,⟨Z961,(R (R Z1794 u97 97) u103 103),Z2995,Z4013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4035,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1009 82),(R u109 Z1886 109),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z353,Z4122,Z353,Z353⟩,Z1205,(R u98 Z2158 98),Z3591⟩,⟨Z593,(R (R Z1390 u95 95) u123 123),(R (R Z2460 u47 47) u64 64),Z3859⟩,⟨Z791,Z1529,Z2805,Z3957⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4054,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1070,(R u98 Z1943 98),(R u128 (R u127 Z3299 127) 128)⟩,⟨⟨Z406,Z4147,Z406,Z406⟩,Z1235,Z2226,Z3637⟩,⟨Z620,Z1413,Z2594,(R Z3897 u79 79)⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z1629 u31 31) u64 64),(R u55 Z2865 55),(R Z3977 u79 79)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4073,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z1113 82),Z2031,Z3439⟩,⟨⟨(R u65 Z450 65),Z4163,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1282,Z2265,Z3745⟩,⟨Z703,Z1443,Z2670,Z3918⟩,⟨(R u82 Z914 82),(R u98 Z1737 98),Z2958,Z3996⟩⟩,⟨⟨⟨(R Z296 u66 66),(R (R Z4105 u103 103) u112 112),(R Z296 u66 66),(R Z296 u66 66)⟩,Z1167,(R u109 Z2109 109),Z3498⟩,⟨Z529,(R u82 Z1328 82),Z2345,Z3800⟩,⟨(R (R Z748 u31 31) u47 47),(R (R Z1496 u95 95) u125 125),(R (R Z2748 u119 119) u125 125),Z3939⟩,⟨Z966,(R u34 Z1802 34),Z3007,Z4017⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z4041 u112 112),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1023,Z1905,(R u128 Z3215 128)⟩,⟨⟨Z382,(R Z4135 u112 112),Z382,Z382⟩,Z1213,Z2170,Z3596⟩,⟨Z601,Z1394,Z2525,Z3864⟩,⟨Z795,Z1535,(R u63 (R u55 Z2815 55) 63),(R Z3962 u79 79)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4059,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z1082 18),(R u55 Z1964 55),Z3321⟩,⟨⟨(R u1 Z420 1),Z4151,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1259,Z2231,Z3644⟩,⟨(R Z643 u45 45),Z1425,Z2604,Z3902⟩,⟨(R u82 (R u65 Z864 65) 82),(R u128 Z1647 128),Z2898,Z3981⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4077,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1121 82),Z2064,Z3456⟩,⟨⟨Z489,Z4167,Z489,Z489⟩,Z1287,(R u109 Z2307 109),Z3760⟩,⟨Z713,Z1447,Z2681,Z3923⟩,⟨Z940,Z1751,(R (R Z2964 u123 123) u125 125),Z4005⟩⟩,⟨⟨⟨Z309,(R Z4109 u103 103),Z309,Z309⟩,(R (R Z1179 u95 95) u119 119),(R u34 Z2122 34),Z3525⟩,⟨Z542,Z1337,(R u109 Z2363 109),Z3821⟩,⟨Z778,Z1501,Z2753,Z3943⟩,⟨(R u18 Z972 18),(R u34 Z1813 34),Z3071,(R Z4022 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4045,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1053,(R u34 Z1922 34),Z3220⟩,⟨⟨Z395,(R Z4139 u112 112),Z395,Z395⟩,Z1217,(R (R Z2196 u47 47) u59 59),Z3616⟩,⟨Z611,Z1400,(R u34 (R u18 Z2551 18) 34),Z3874⟩,⟨Z815,Z1542,(R u63 (R u55 Z2823 55) 63),(R Z3966 u79 79)⟩⟩,⟨⟨⟨Z185,Z4063,Z185,Z185⟩,(R u18 Z1089 18),Z2011,Z3333⟩,⟨⟨(R u1 Z426 1),Z4155,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1265,Z2240,Z3703⟩,⟨(R u109 Z653 109),Z1429,Z2630,(R Z3909 u112 112)⟩,⟨(R u82 Z901 82),(R u34 (R u1 Z1663 1) 34),(R u128 Z2905 128),Z3985⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4085 u112 112),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1135,(R u109 Z2091 109),Z3464⟩,⟨(R Z510 u66 66),(R u18 Z1302 18),(R (R u109 Z2324 109) u111 111),Z3765⟩,⟨Z718,(R (R Z1471 u31 31) u61 61),Z2700,(R Z3928 u103 103)⟩,⟨Z951,Z1780,Z2977,Z4009⟩⟩,⟨⟨⟨Z317,(R Z4113 u103 103),Z317,Z317⟩,Z1184,(R u34 Z2135 34),Z3560⟩,⟨Z554,(R (R Z1366 u31 31) u59 59),Z2375,Z3833⟩,⟨Z782,Z1509,Z2782,Z3947⟩,⟨(R u18 Z983 18),(R u98 Z1828 98),(R (R Z3096 u59 59) u64 64),Z4027⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4032,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z999 82),(R u98 Z1841 98),(R Z3121 u123 123)⟩,⟨⟨Z332,Z4119,Z332,Z332⟩,Z1197,(R u98 Z2152 98),Z3578⟩,⟨Z565,Z1381,(R (R Z2456 u47 47) u64 64),Z3848⟩,⟨Z787,Z1516,Z2800,Z3954⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4050,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1064,(R u98 Z1937 98),(R u128 (R u127 Z3294 127) 128)⟩,⟨⟨Z403,Z4144,Z403,Z403⟩,Z1227,(R (R Z2222 u111 111) u123 123),Z3632⟩,⟨Z616,Z1407,(R u98 (R u82 Z2583 82) 98),Z3881⟩,⟨Z830,Z1617,(R u55 Z2860 55),(R Z3974 u79 79)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4070 u112 112),(R u1 Z195 1),(R u1 Z195 1)⟩,(R u82 Z1107 82),Z2021,Z3385⟩,⟨⟨(R u65 Z446 65),Z4160,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1274,Z2257,Z3719⟩,⟨Z694,Z1439,(R (R Z2646 u119 119) u123 123),Z3915⟩,⟨(R u82 Z909 82),(R u34 (R Z1729 u2 2) 34),(R (R Z2935 u59 59) u61 61),(R Z3993 u103 103)⟩⟩,⟨⟨⟨Z282,Z4099,Z282,Z282⟩,(R u55 Z1148 55),(R u109 Z2102 109),Z3491⟩,⟨Z522,(R u82 Z1322 82),Z2329,Z3794⟩,⟨Z725,Z1481,Z2736,Z3936⟩,⟨Z962,(R (R Z1795 u97 97) u103 103),Z2997,Z4014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4036,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1011 82),(R u109 Z1887 109),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z377,Z4123,Z377,Z377⟩,Z1210,(R u98 Z2160 98),Z3593⟩,⟨Z594,(R Z1391 u123 123),Z2488,Z3860⟩,⟨Z792,Z1532,(R u63 (R u55 Z2808 55) 63),Z3958⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4056 u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1074,(R u98 Z1944 98),(R u128 (R Z3316 u112 112) 128)⟩,⟨⟨(R u1 Z408 1),Z4148,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1242,Z2228,Z3639⟩,⟨Z621,Z1421,(R u55 Z2595 55),Z3898⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z1630 u31 31) u64 64),(R u55 Z2866 55),(R Z3978 u79 79)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4074,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1115 82),Z2053,Z3445⟩,⟨⟨(R u65 Z452 65),Z4164,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1283,Z2269,Z3756⟩,⟨Z704,Z1444,Z2678,(R Z3919 u79 79)⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1739 98),(R (R Z2959 u123 123) u125 125),(R Z3999 u112 112)⟩⟩,⟨⟨⟨Z300,(R Z4106 u103 103),Z300,Z300⟩,(R Z1176 u95 95),(R Z2114 u97 97),Z3505⟩,⟨Z530,(R u82 Z1329 82),(R Z2351 u45 45),Z3813⟩,⟨(R (R Z749 u31 31) u47 47),(R (R Z1497 u95 95) u125 125),(R Z2749 u119 119),(R Z3940 u79 79)⟩,⟨Z967,(R u34 Z1810 34),Z3012,Z4018⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z4042,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1046,(R u34 Z1916 34),(R u128 Z3216 128)⟩,⟨⟨Z383,(R Z4136 u112 112),Z383,Z383⟩,Z1214,(R (R Z2191 u47 47) u59 59),Z3613⟩,⟨Z605,Z1395,(R Z2537 u97 97),Z3866⟩,⟨Z796,Z1536,(R u63 (R u55 Z2817 55) 63),(R Z3963 u79 79)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4060,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1083 18),(R u55 Z1968 55),Z3325⟩,⟨⟨(R u1 Z421 1),Z4152,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1260,Z2233,Z3680⟩,⟨Z650,Z1426,(R u55 Z2613 55),Z3903⟩,⟨(R u82 (R u65 Z866 65) 82),(R u128 Z1650 128),(R u128 Z2900 128),Z3982⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4078,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1126,Z2067,Z3460⟩,⟨Z497,Z1288,(R u109 Z2309 109),Z3762⟩,⟨Z714,Z1464,Z2682,Z3924⟩,⟨Z948,Z1753,Z2965,Z4006⟩⟩,⟨⟨⟨Z310,(R Z4110 u103 103),Z310,Z310⟩,(R (R Z1180 u95 95) u119 119),(R u34 Z2128 34),Z3536⟩,⟨Z546,Z1341,(R u109 Z2364 109),Z3823⟩,⟨Z779,Z1502,Z2773,Z3944⟩,⟨(R u18 Z974 18),(R u34 Z1814 34),(R (R Z3092 u59 59) u64 64),Z4023⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4046,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1057,(R u34 Z1923 34),Z3222⟩,⟨⟨Z399,(R Z4140 u112 112),Z399,Z399⟩,Z1218,Z2205,Z3617⟩,⟨Z612,Z1401,(R u34 (R u18 Z2557 18) 34),Z3875⟩,⟨Z817,Z1548,(R u63 (R u55 Z2824 55) 63),(R Z3967 u79 79)⟩⟩,⟨⟨⟨Z187,Z4064,Z187,Z187⟩,(R u18 Z1093 18),Z2013,Z3337⟩,⟨⟨(R u65 Z434 65),Z4156,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1267,Z2241,Z3704⟩,⟨(R u109 Z654 109),Z1430,Z2636,Z3910⟩,⟨(R u82 Z902 82),(R u34 (R u1 Z1668 1) 34),(R Z2908 u119 119),Z3986⟩⟩,⟨⟨⟨Z244,Z4091,Z244,Z244⟩,(R u55 Z1136 55),Z2093,Z3465⟩,⟨Z512,(R u18 Z1303 18),(R (R (R u109 Z2325 109) u111 111) u125 125),Z3769⟩,⟨Z719,(R Z1472 u61 61),(R u55 Z2704 55),Z3929⟩,⟨Z952,Z1781,Z2978,Z4010⟩⟩,⟨⟨⟨Z318,(R Z4115 u112 112),Z318,Z318⟩,Z1187,(R u34 Z2137 34),Z3561⟩,⟨Z558,(R (R Z1367 u31 31) u59 59),(R Z2381 u112 112),Z3835⟩,⟨Z783,Z1510,Z2783,(R Z3949 u103 103)⟩,⟨(R u18 Z984 18),(R u98 Z1829 98),(R u128 Z3108 128),Z4028⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4033,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1000 82),Z1850,Z3177⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z4120,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,Z1199,(R u98 Z2154 98),Z3579⟩,⟨Z588,(R Z1388 u95 95),(R (R Z2458 u47 47) u64 64),Z3854⟩,⟨Z789,Z1527,Z2801,Z3955⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4051,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1065,(R u98 Z1938 98),(R u128 (R u127 Z3295 127) 128)⟩,⟨⟨Z404,Z4145,Z404,Z404⟩,Z1228,Z2223,Z3633⟩,⟨Z617,Z1411,(R u98 (R u82 Z2586 82) 98),Z3895⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1627 u31 31),(R u55 Z2862 55),(R Z3975 u79 79)⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4071,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1108 82),Z2026,Z3395⟩,⟨⟨(R u65 Z447 65),Z4161,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1277,Z2258,Z3722⟩,⟨Z695,Z1440,Z2647,Z3916⟩,⟨(R u82 Z910 82),(R u98 Z1735 98),(R (R Z2938 u59 59) u61 61),(R Z3994 u103 103)⟩⟩,⟨⟨⟨Z287,Z4101,Z287,Z287⟩,(R Z1150 u31 31),(R u109 Z2103 109),Z3495⟩,⟨Z524,(R u82 Z1323 82),Z2341,Z3795⟩,⟨Z735,Z1490,Z2745,Z3937⟩,⟨Z963,Z1799,Z2998,Z4015⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z4038 u103 103),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z1012 82),(R u109 Z1898 109),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z378,(R Z4133 u112 112),Z378,Z378⟩,Z1211,(R u98 Z2161 98),Z3594⟩,⟨Z595,(R (R Z1392 u95 95) u123 123),Z2511,Z3861⟩,⟨Z793,Z1533,(R u63 (R u55 Z2811 55) 63),Z3959⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4057,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1076,(R u98 Z1948 98),Z3317⟩,⟨⟨(R u1 Z411 1),Z4149,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1248,Z2229,Z3641⟩,⟨Z630,Z1423,(R u55 Z2600 55),Z3900⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z1631 u31 31) u64 64),(R u55 Z2869 55),(R Z3979 u79 79)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4075,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1119 82),Z2056,Z3451⟩,⟨⟨Z455,Z4165,Z455,Z455⟩,Z1285,(R Z2270 u112 112),Z3758⟩,⟨Z705,Z1445,Z2679,Z3921⟩,⟨Z917,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2960 u123 123) u125 125),(R Z4000 u112 112)⟩⟩,⟨⟨⟨Z305,(R Z4107 u103 103),Z305,Z305⟩,(R (R Z1177 u95 95) u119 119),Z2117,Z3521⟩,⟨Z531,(R u82 Z1331 82),(R u109 Z2361 109),Z3816⟩,⟨(R (R Z750 u31 31) u47 47),(R (R Z1499 u95 95) u125 125),(R (R Z2750 u119 119) u125 125),Z3941⟩,⟨Z970,(R u34 Z1811 34),Z3016,Z4019⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4043,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1051,(R u34 Z1917 34),(R u128 Z3218 128)⟩,⟨⟨Z389,(R Z4137 u112 112),Z389,Z389⟩,Z1215,(R (R Z2193 u47 47) u59 59),Z3614⟩,⟨Z606,Z1398,(R Z2538 u97 97),Z3868⟩,⟨Z797,Z1538,(R u63 (R u55 Z2820 55) 63),(R Z3964 u79 79)⟩⟩,⟨⟨⟨Z172,Z4061,Z172,Z172⟩,(R u18 Z1087 18),(R u55 Z1977 55),Z3327⟩,⟨⟨(R u1 Z423 1),Z4153,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1262,Z2235,Z3684⟩,⟨(R u109 Z651 109),Z1427,Z2623,Z3904⟩,⟨(R u18 Z886 18),(R u128 Z1651 128),(R u128 Z2902 128),Z3983⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4079 u103 103),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1129,(R Z2086 u45 45),Z3462⟩,⟨Z498,(R u18 Z1290 18),(R u109 Z2320 109),Z3763⟩,⟨Z716,(R (R Z1469 u31 31) u61 61),Z2697,Z3925⟩,⟨Z949,Z1763,Z2966,Z4007⟩⟩,⟨⟨⟨Z314,(R Z4111 u103 103),Z314,Z314⟩,(R (R Z1181 u95 95) u119 119),(R u34 Z2131 34),Z3546⟩,⟨Z547,(R (R Z1363 u31 31) u59 59),(R u109 Z2365 109),Z3824⟩,⟨Z780,Z1503,Z2776,Z3945⟩,⟨(R u18 Z981 18),(R u98 Z1826 98),(R (R Z3093 u59 59) u64 64),(R Z4025 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4047,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1058,(R u34 Z1924 34),(R Z3228 u125 125)⟩,⟨⟨Z400,Z4141,Z400,Z400⟩,Z1222,(R (R Z2217 u111 111) u123 123),Z3618⟩,⟨Z613,Z1403,(R u34 (R u18 Z2560 18) 34),Z3876⟩,⟨Z820,Z1550,(R u63 (R u55 Z2826 55) 63),(R (R Z3969 u79 79) u103 103)⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4065,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 Z1094 18),Z2016,Z3339⟩,⟨⟨(R u65 Z437 65),Z4157,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1268,Z2242,Z3706⟩,⟨(R u109 Z663 109),Z1432,(R (R Z2641 u119 119) u123 123),Z3912⟩,⟨(R u82 Z903 82),(R u34 (R u1 Z1669 1) 34),Z2912,Z3987⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4093,(R Z272 u2 2),(R Z272 u2 2)⟩,(R u55 Z1139 55),Z2094,Z3467⟩,⟨Z513,(R u18 Z1305 18),(R (R (R u109 Z2326 109) u111 111) u125 125),Z3773⟩,⟨Z720,(R (R Z1473 u31 31) u61 61),(R u55 Z2713 55),(R Z3931 u112 112)⟩,⟨Z953,Z1782,Z2989,Z4011⟩⟩,⟨⟨⟨Z320,Z4116,Z320,Z320⟩,Z1190,(R u98 Z2145 98),Z3572⟩,⟨(R Z559 u79 79),Z1369,Z2446,Z3837⟩,⟨Z784,Z1513,Z2787,Z3950⟩,⟨(R u18 Z985 18),(R u98 Z1836 98),(R u128 Z3114 128),Z4029⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
