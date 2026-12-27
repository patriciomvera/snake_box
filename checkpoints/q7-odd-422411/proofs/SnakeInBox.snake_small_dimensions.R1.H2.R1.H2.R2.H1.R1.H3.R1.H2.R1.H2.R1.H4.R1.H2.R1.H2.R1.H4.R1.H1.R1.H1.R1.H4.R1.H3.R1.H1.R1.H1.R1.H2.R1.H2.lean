import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s2574029 : Store4 := (node (node (node (node (node (lf 155655) (lf 12416589993) (lf 62128917192783) (lf 139104664395965)) (node (lf 43432789794827) (lf 106114751733905) (lf 1540279456911474758) (lf 3375425)) (node (lf 30238650327047) (lf 106115288604825) (lf 123709890977949) (lf 3219847)) (node (lf 990895282651873420) (lf 56630687948871) (lf 132506990543024) (lf 105565599039546))) (node (node (lf 10134560903) (lf 4094009387) (lf 132505178595473) (lf 3326211)) (node (lf 113810124955783) (lf 1482805) (lf 66526963769429) (lf 3162443)) (node (lf 7896026205551489900690) (lf 103366643826842) (lf 1585320401323032608) (lf 136349106503696)) (node (lf 18144022470673) (lf 5436416009) (lf 66528306159669) (lf 136352327729216))) (node (node (lf 92919001391241) (lf 1360113478899417102) (lf 120410953392339) (lf 3391773)) (node (lf 1812127763) (lf 16443220149) (lf 123709622395033) (lf 3539291)) (node (lf 17044376608787) (lf 103916399599773) (lf 15503777959) (lf 100066027552796)) (node (lf 53328528744465) (lf 120410416455883) (lf 2039991) (lf 1785946))) (node (node (lf 13624369291) (lf 62126769446957) (lf 6241820693) (lf 3440943)) (node (lf 7748434236364146507923) (lf 35737953558553) (lf 120960977617098) (lf 3285391)) (node (lf 102815008776339) (lf 1441187618913386528) (lf 1639378441399271468) (lf 131951999451166)) (node (lf 96218610196615) (lf 1695823) (lf 16712016057) (lf 138554706460786)))) (node (node (node (lf 1204363) (lf 15637749897) (lf 53331750395921) (lf 139104597278908)) (node (lf 87420906365067) (lf 7084346957107568115856) (lf 14564384979) (lf 3506497)) (node (lf 87421443301523) (lf 9150449853405433594024) (lf 139103322218709) (lf 85771570872336)) (node (lf 17044242358287) (lf 113812943986823) (lf 7852679267) (lf 126456320278586))) (node (node (lf 11208351879) (lf 7315234829) (lf 132506252353737) (lf 3514795)) (node (lf 44533509398543) (lf 4094107701) (lf 136903762043093) (lf 3457359)) (node (lf 1253401) (lf 1548349) (lf 15101296856) (lf 100065759117336)) (node (lf 35736342749209) (lf 14027399367) (lf 139104664576213) (lf 126457662455886))) (node (node (lf 1138699) (lf 792729753094504590) (lf 120410953375891) (lf 3490079)) (node (lf 5570256915) (lf 30239992635415) (lf 9150593986187843240088) (lf 3440993)) (node (lf 32437673615371) (lf 139101174472885) (lf 66527500755017) (lf 119857237147676)) (node (lf 434221) (lf 119860459298954) (lf 1892567) (lf 131956428636256))) (node (node (lf 86321394720907) (lf 106114751783085) (lf 16443416787) (lf 3162419)) (node (lf 117108257235091) (lf 66524816023605) (lf 990912328639266970) (lf 3482023)) (node (lf 120409073901723) (lf 106115490054320) (lf 131957301805228) (lf 131953073193006)) (node (lf 1035923583082487942) (lf 1504246261309030414) (lf 1024115) (lf 1035923583082487942)))) (node (node (node (lf 2617319431) (lf 102816082665643) (lf 123709085573325) (lf 3162371)) (node (lf 113809185431687) (lf 102816619602099) (lf 1777753) (lf 3195205)) (node (lf 100615985504407) (lf 4094124059) (lf 139103322218653) (lf 102264245534736)) (node (lf 1288046537603203086) (lf 127007486173319) (lf 7718199347) (lf 138550948364346))) (node (node (lf 13356032135) (lf 15906218155) (lf 8855378520966094717072) (lf 3326217)) (node (lf 936828446616682632) (lf 12416622771) (lf 123709622509721) (lf 3162451)) (node (lf 101715094446217) (lf 68723839311901) (lf 1884387) (lf 117657945423896)) (node (lf 53330676293663) (lf 15638077641) (lf 139104664330421) (lf 138552290541646))) (node (node (lf 9597722763) (lf 96218677297294) (lf 1089990970819895442) (lf 3260709)) (node (lf 12013707411) (lf 1396146124410372118) (lf 6241869907) (lf 3539297)) (node (lf 87421711769739) (lf 139100905971869) (lf 136905372803303) (lf 136349911810076)) (node (lf 1482925) (lf 14027432139) (lf 2039929) (lf 133056342933606))) (node (node (lf 918828892453707914) (lf 97318524493969) (lf 14564368533) (lf 3424565)) (node (lf 1237015) (lf 101717107974297) (lf 51133398229021) (lf 3342709)) (node (lf 1286173) (lf 696397) (lf 1657386792527921200) (lf 117659958689846)) (node (lf 3825541159) (lf 114363102478534) (lf 942139) (lf 3825541159)))) (node (node (node (lf 2617434119) (lf 102266259734699) (lf 132505178595529) (lf 3227907)) (node (lf 96217938911371) (lf 133603213631667) (lf 66526963769431) (lf 3342661)) (node (lf 100615985488019) (lf 103916399648923) (lf 9298154428528259072156) (lf 123154966773776)) (node (lf 10671571086) (lf 5436416071) (lf 16309182643) (lf 123158187999296))) (node (node (lf 84122371432583) (lf 15906218125) (lf 47834460741651) (lf 3424537)) (node (lf 936845489248239752) (lf 12685090997) (lf 136904298930389) (lf 3424599)) (node (lf 7969822186296669536392) (lf 106115557187741) (lf 1612345848116297798) (lf 1245208)) (node (lf 35736342732817) (lf 8560262142083443769480) (lf 1135043461982617780) (lf 131955757547606))) (node (node (lf 10403045515) (lf 35737416622097) (lf 7852433491) (lf 3309863)) (node (lf 14161207443) (lf 828762948696850582) (lf 121510733439179) (lf 3457383)) (node (lf 120407060603027) (lf 1581121) (lf 136905372803241) (lf 119857371365406)) (node (lf 56628540203047) (lf 14832771277) (lf 1693419987324829752) (lf 1982578))) (node (node (lf 25840603766799) (lf 132503030849681) (lf 9003002018649834406036) (lf 3506487)) (node (lf 47832447000599) (lf 136901614297241) (lf 105181121517887267174711324) (lf 3449251)) (node (lf 85835946946058649289785356) (lf 1745101) (lf 132507057856689) (lf 1490998)) (node (lf 7046766601) (lf 113813011087502) (lf 8389566525) (lf 7046766601))))) (node (node (node (node (lf 141838208024582) (lf 11879653513) (lf 53331750412305) (lf 139104127525053)) (node (lf 25840603750407) (lf 132504104607913) (lf 1540279456911474710) (lf 3408193)) (node (lf 47830836371463) (lf 136902151184553) (lf 139103053766869) (lf 3416479)) (node (lf 8117414155484147122316) (lf 47834057990151) (lf 132506722107568) (lf 117660227125306))) (node (node (lf 11208302727) (lf 3020251149) (lf 132506252353741) (lf 3350935)) (node (lf 113811198697607) (lf 3825639475) (lf 66526963769417) (lf 3342667)) (node (lf 7896026202252887867526) (lf 103366643761306) (lf 1585320401054597152) (lf 138548129792016)) (node (lf 35736342749213) (lf 7047159881) (lf 66528305913909) (lf 138551351017536))) (node (node (lf 110512261177481) (lf 1360113478899384334) (lf 133605361361107) (lf 3359007)) (node (lf 3422740499) (lf 16443154581) (lf 136904298930329) (lf 3244381)) (node (lf 17044376608779) (lf 139100906021037) (lf 1044962122311188646) (lf 102265050841116)) (node (lf 53330676293657) (lf 120410282221707) (lf 1990887) (lf 133055537627226))) (node (node (lf 13624500363) (lf 35737416572945) (lf 7852433429) (lf 3457327)) (node (lf 29139004497941) (lf 66524816023607) (lf 990912328639266970) (lf 3375473)) (node (lf 120407194820755) (lf 1441187618644951072) (lf 139104396091597) (lf 136350046027806)) (node (lf 127005338443943) (lf 44535523106831) (lf 136905641238745) (lf 138555109113976)))) (node (node (node (lf 9799024774) (lf 8560118009301034123400) (lf 62128917192777) (lf 139104060407996)) (node (lf 113809185431691) (lf 8855301943827363070096) (lf 118211661586583) (lf 3522881)) (node (lf 100615582834835) (lf 9150418326558640242840) (lf 123709890928797) (lf 86871082516496)) (node (lf 1288047087694594070) (lf 118210990497927) (lf 7852679251) (lf 1523770))) (node (node (lf 13355835527) (lf 11879686315) (lf 123709085524113) (lf 3547567)) (node (lf 82208726765350394861289480) (lf 7852204085) (lf 119311441764505) (lf 3490127)) (node (lf 84628054252200188107210772) (lf 35738222026781) (lf 15101296848) (lf 102264782405656)) (node (lf 53328528793625) (lf 14564270279) (lf 139104664576181) (lf 1687630))) (node (node (lf 1812062219) (lf 96768768688294) (lf 133605361344659) (lf 3522847)) (node (lf 5570453523) (lf 1396146674501828646) (lf 9150562459341049888920) (lf 3473761)) (node (lf 50031738740763) (lf 106115557073053) (lf 66527500754985) (lf 123155772080156)) (node (lf 160532187676712) (lf 1679437) (lf 1892535) (lf 136354475212896))) (node (node (lf 95118293082253) (lf 97318524526737) (lf 14295916693) (lf 3277107)) (node (lf 99516339658901) (lf 66524816023593) (lf 120410617757850) (lf 3506545)) (node (lf 120409073868947) (lf 12953551032) (lf 138554371571884) (lf 102266795671606)) (node (lf 1035927981128999046) (lf 1504245711217672206) (lf 1024091) (lf 1035927981128999046)))) (node (node (node (lf 1543626759) (lf 96218878664843) (lf 132505178595533) (lf 3187075)) (node (lf 96217938927759) (lf 102816485367955) (lf 53332287348821) (lf 3227973)) (node (lf 118208171548823) (lf 3959840811) (lf 139103053717661) (lf 105562780467216)) (node (lf 87421577519247) (lf 963883583378350214) (lf 16443662547) (lf 113262583201856))) (node (node (lf 7305658333200028598407) (lf 12685025453) (lf 8855446076609772716176) (lf 3457297)) (node (lf 7674638247921714299016) (lf 12685058227) (lf 136903762043081) (lf 3277139)) (node (lf 828746454143238280) (lf 95509714816837451367415836) (lf 16242229475) (lf 119856968712216)) (node (lf 18143888220177) (lf 14027399305) (lf 1135043461982863540) (lf 123159664394326))) (node (node (lf 10403029131) (lf 1450033) (lf 1744981) (lf 3309861)) (node (lf 14161191059) (lf 12416639155) (lf 6241869851) (lf 3342691)) (node (lf 102815008792731) (lf 139100905906333) (lf 132506789404873) (lf 100066161770526)) (node (lf 12081004712) (lf 14832738507) (lf 1693419988130267224) (lf 136354877866086))) (node (node (lf 1171471) (lf 132503030849705) (lf 16443482325) (lf 3359031)) (node (lf 17044108140563) (lf 136901614297269) (lf 53332555767837) (lf 3252619)) (node (lf 15944730714125) (lf 178126521466952) (lf 1657386792527724592) (lf 119858981978166)) (node (lf 2751782921) (lf 936862535504150670) (lf 745531) (lf 2751782921)))) (node (node (node (lf 4764917767) (lf 95669055742090) (lf 114912858284177) (lf 3260675)) (node (lf 113810124955787) (lf 133603213598867) (lf 53332287348761) (lf 3162439)) (node (lf 118208171532435) (lf 103916399583387) (lf 1843297) (lf 126453501706256)) (node (lf 10671538318) (lf 7047028807) (lf 1099011914909499570) (lf 126456722931776))) (node (node (lf 110510650499207) (lf 1433647) (lf 50033618214931) (lf 3490073)) (node (lf 1204243) (lf 12416622741) (lf 123709622493337) (lf 3473751)) (node (lf 972878684850667656) (lf 139101174472891) (lf 1612345848116297766) (lf 131951596797976)) (node (lf 53328528777233) (lf 1663051) (lf 2040051) (lf 136353804124246))) (node (node (lf 11476787339) (lf 62126769446959) (lf 6241853525) (lf 3326247)) (node (lf 12013756563) (lf 1515577) (lf 121510733439131) (lf 3211625)) (node (lf 102814874558603) (lf 35737953509409) (lf 132506789159081) (lf 123155906297886)) (node (lf 10846928735012546469894) (lf 15906513101) (lf 16712114393) (lf 2031736))) (node (node (lf 43432789811215) (lf 106114751766673) (lf 1761367) (lf 3522871)) (node (lf 30238650327059) (lf 106115288703129) (lf 123709890978005) (lf 3506553)) (node (lf 121506572230805) (lf 14228750536) (lf 132507057660081) (lf 131953610063926)) (node (lf 11879653543) (lf 1712209) (lf 8389369917) (lf 11879653543))))) (node (node (node (node (lf 1138823) (lf 15637815465) (lf 62127843434513) (lf 139104597410012)) (node (lf 43432789794823) (lf 132503030800529) (lf 1540279456911376406) (lf 3440961)) (node (lf 47832447049751) (lf 136902151184537) (lf 139103053766861) (lf 3383707)) (node (lf 990895282651824268) (lf 12027736546106405347334) (lf 1085497268139327664) (lf 119859250413626))) (node (node (lf 13355786375) (lf 4094042157) (lf 123709085556881) (lf 3449251)) (node (lf 113811198828687) (lf 4094074931) (lf 66526963769369) (lf 3359055)) (node (lf 7896026205551489900678) (lf 846779546229620890) (lf 12986944727638820388896) (lf 85772107743256)) (node (lf 53328528793629) (lf 5973286921) (lf 13724936101522781667380) (lf 119860592590926))) (node (node (lf 110512261243017) (lf 1360112928808026126) (lf 120410819158163) (lf 3440927)) (node (lf 5570224147) (lf 1499191) (lf 136903761928345) (lf 3318163)) (node (lf 32437673631771) (lf 139100906021021) (lf 1908841) (lf 105563585773596)) (node (lf 53330676293649) (lf 120410416439435) (lf 1990871) (lf 126458870415456))) (node (node (lf 24740957888523) (lf 62126769446953) (lf 14564368595) (lf 3506479)) (node (lf 46731190542357) (lf 66524279136297) (lf 120960977617050) (lf 3441009)) (node (lf 102815008776331) (lf 106115557171377) (lf 139104396091565) (lf 105564793733166)) (node (lf 100616656707719) (lf 1504246261309063238) (lf 136905641238713) (lf 100616656707719)))) (node (node (node (lf 1105927) (lf 1400875) (lf 62128917192721) (lf 1139544861982818492)) (node (lf 87420906365063) (lf 1466419) (lf 14430134423) (lf 3547567)) (node (lf 118207768879251) (lf 1531963) (lf 139103322218701) (lf 95667175669776)) (node (lf 1288047087694594062) (lf 127008023109831) (lf 7852679219) (lf 133053390143546))) (node (node (lf 11208417415) (lf 12684992683) (lf 132505178546321) (lf 3211529)) (node (lf 82209907429036952849072140) (lf 7852236853) (lf 123709622509769) (lf 3539279)) (node (lf 84628054252200188107210760) (lf 35738221977629) (lf 15101264080) (lf 105563317338136)) (node (lf 35736342749201) (lf 15638012103) (lf 139104933028053) (lf 131955220676686))) (node (node (lf 5033287691) (lf 96768768688270) (lf 981902380739747986) (lf 3178789)) (node (lf 10134659219) (lf 1396146674501828630) (lf 9150593986187843141784) (lf 3490145)) (node (lf 85232590957988797898440714) (lf 139101174472877) (lf 13282160193960348811304) (lf 1277980)) (node (lf 1417385) (lf 6241787981) (lf 1761463) (lf 1884262))) (node (node (lf 112710479126669) (lf 132503030849709) (lf 14832836821) (lf 3309875)) (node (lf 954862087250813074) (lf 66524816023577) (lf 1810525) (lf 3539313)) (node (lf 120409073868939) (lf 12953551024) (lf 1974385) (lf 105565330604086)) (node (lf 1384489) (lf 114912858300559) (lf 1024059) (lf 1384489)))) (node (node (node (lf 2617368583) (lf 102815948431499) (lf 114912858316945) (lf 3195139)) (node (lf 113810124972175) (lf 133603213615283) (lf 66526426882133) (lf 3260741)) (node (lf 100615582834823) (lf 3959840795) (lf 139103053652125) (lf 113259361976336)) (node (lf 87421510402190) (lf 1035945575462789254) (lf 16443662515) (lf 117660629778496))) (node (node (lf 1122313) (lf 15906250925) (lf 1728595) (lf 3490065)) (node (lf 936845489248256140) (lf 12148170901) (lf 119311441666201) (lf 3342675)) (node (lf 972861642219094152) (lf 106115557187765) (lf 1982691) (lf 123155503644696)) (node (lf 35736342732825) (lf 15638143177) (lf 1117027414004367540) (lf 126458199326806))) (node (node (lf 11476770955) (lf 35737416622125) (lf 5973385299) (lf 3326245)) (node (lf 10403111059) (lf 12282388647) (lf 6107586587) (lf 3359079)) (node (lf 120407194837147) (lf 7084401006900703232156) (lf 132506789404841) (lf 105563719991326)) (node (lf 1368103) (lf 15906480331) (lf 1693419988130267192) (lf 138553901154406))) (node (node (lf 17043571204107) (lf 106114751783057) (lf 14832803989) (lf 3424567)) (node (lf 30238650343447) (lf 106115288719529) (lf 53332555702301) (lf 3375481)) (node (lf 51129237069845) (lf 1679561) (lf 1657386792259289136) (lf 123157516910646)) (node (lf 3825606697) (lf 114363102478478) (lf 2072701) (lf 3825606697)))) (node (node (node (lf 4765048839) (lf 102266125508746) (lf 132506252353743) (lf 3285391)) (node (lf 113811198697611) (lf 837769598330101906) (lf 66526426882121) (lf 3293511)) (node (lf 100615985488007) (lf 102816351084699) (lf 1585320401323098192) (lf 1179664)) (node (lf 87421510402190) (lf 4899528713) (lf 2007157) (lf 1572928))) (node (node (lf 92919001325703) (lf 26941189316623) (lf 63227757748243) (lf 3522841)) (node (lf 1812111379) (lf 16443187381) (lf 136903762026649) (lf 3490135)) (node (lf 972878684850651272) (lf 103916399665309) (lf 1612345848116068390) (lf 136349643374616)) (node (lf 53330676293661) (lf 50033081294923) (lf 2040039) (lf 123159932829786))) (node (node (lf 13624270987) (lf 62125695688721) (lf 7852466261) (lf 3244331)) (node (lf 14161240211) (lf 35737953558581) (lf 121510733373595) (lf 3309929)) (node (lf 120407060603019) (lf 1441187618913452080) (lf 1117020816129196200) (lf 126454441230366)) (node (lf 10847144907794660253702) (lf 15906611405) (lf 16712114361) (lf 2064508))) (node (node (lf 43433863553039) (lf 132504104607917) (lf 48934106587207) (lf 3277117)) (node (lf 47830836371475) (lf 136902151184565) (lf 123709890977997) (lf 3539321)) (node (lf 990878240020267148) (lf 1630279) (lf 132506990739664) (lf 136351656640566)) (node (lf 12416524455) (lf 53331750412365) (lf 139104664527069) (lf 12416524455))))) (node (node (node (node (lf 1204359) (lf 15637881001) (lf 62128917192781) (lf 139104597409980)) (node (lf 43433863667727) (lf 132504104607889) (lf 1540278906820018198) (lf 3473729)) (node (lf 47832446984199) (lf 136901614182553) (lf 139103053766813) (lf 83572547584016)) (node (lf 1302559) (lf 118211393167559) (lf 1990771) (lf 123157785346106))) (node (node (lf 10134610055) (lf 7315267629) (lf 132505178579089) (lf 3482023)) (node (lf 7600842263877932630150) (lf 7852171315) (lf 123709622509781) (lf 3440975)) (node (lf 7896026205551422750854) (lf 102816283967642) (lf 123709823844560) (lf 86871619387416)) (node (lf 18144022437905) (lf 7047028745) (lf 139104933028083) (lf 123159127523406))) (node (node (lf 900812294115631238) (lf 97318524510351) (lf 133605361377491) (lf 3473695)) (node (lf 3422773267) (lf 31339772698647) (lf 9150593986187843240136) (lf 3375457)) (node (lf 50029859676187) (lf 106115557138589) (lf 66528037642343) (lf 113260167282716)) (node (lf 434217) (lf 113263389532298) (lf 1990839) (lf 1835104))) (node (node (lf 42333143965709) (lf 62126769446929) (lf 14832804051) (lf 3522863)) (node (lf 10182981059645284720658) (lf 66524279136281) (lf 120960977551514) (lf 3457393)) (node (lf 120407194820747) (lf 106115490054320) (lf 139104127393965) (lf 1425454)) (node (lf 100617059360903) (lf 1504246261309063182) (lf 1121530463204868280) (lf 100617059360903)))) (node (node (node (lf 1006706695) (lf 1342104577746755594) (lf 101553901283135817486237712) (lf 1139544861982818492)) (node (lf 96216999387271) (lf 11289920815357093109778) (lf 972895731106496662) (lf 3178821)) (node (lf 87421443301511) (lf 4094124083) (lf 123709890863261) (lf 100065222246416)) (node (lf 1288047087694561294) (lf 118211393151111) (lf 7718330451) (lf 136351925076026))) (node (node (lf 13355901063) (lf 11611234445) (lf 132506252353681) (lf 3293449)) (node (lf 82209907429036952849072136) (lf 93091568025198314593337364) (lf 136904298930391) (lf 3211601)) (node (lf 101715094462613) (lf 35738221912093) (lf 23757471843) (lf 113259898847256)) (node (lf 53328528793617) (lf 14564335817) (lf 139104933028021) (lf 136353267253326))) (node (node (lf 2885902347) (lf 96768768655502) (lf 1089988771796639890) (lf 3195173)) (node (lf 10403094675) (lf 1396146674501730326) (lf 1794139) (lf 3514795)) (node (lf 87421711769747) (lf 139101174472861) (lf 13282196222757367775272) (lf 131951865233436)) (node (lf 1482921) (lf 7315628109) (lf 1117025763931635894) (lf 131956831289446))) (node (node (lf 918828891648401546) (lf 106114751783081) (lf 16443449557) (lf 3326259)) (node (lf 954862087519248530) (lf 106115288719541) (lf 53332555816989) (lf 3309941)) (node (lf 8043492070650799079562) (lf 12953518256) (lf 1657386792527921232) (lf 113261912113206)) (node (lf 3288670247) (lf 113813078204559) (lf 942171) (lf 3288670247)))) (node (node (node (lf 4764852231) (lf 102816082649227) (lf 123709085573321) (lf 3219847)) (node (lf 113811198713999) (lf 102816619585683) (lf 53332287348809) (lf 3293509)) (node (lf 118207768879239) (lf 103916399648939) (lf 8265136760400524181660) (lf 119856431841296)) (node (lf 10671571094) (lf 1646665) (lf 134706483585203) (lf 119859653066816))) (node (node (lf 9740205152083657170950) (lf 15906349229) (lf 63227757764691) (lf 3326229)) (node (lf 936845489248256136) (lf 16443154611) (lf 136903762043033) (lf 3359063)) (node (lf 972878684850667668) (lf 106115557187757) (lf 57731273252903) (lf 126454038577176)) (node (lf 53328528777241) (lf 14564270217) (lf 1135041812513849524) (lf 1753174))) (node (node (lf 13624254603) (lf 35737416622121) (lf 6241820755) (lf 3211559)) (node (lf 12013723795) (lf 12282388631) (lf 12765561280206010400794) (lf 3424615)) (node (lf 102814874558611) (lf 9298023808193998979228) (lf 136905372803273) (lf 113260301500446)) (node (lf 30239724216359) (lf 13758980237) (lf 1693419988130136120) (lf 1966192))) (node (node (lf 17043571204103) (lf 132504104607919) (lf 16443416725) (lf 3473719)) (node (lf 47830836387863) (lf 101717107875993) (lf 68725987057693) (lf 3424633)) (node (lf 51131384569877) (lf 1745097) (lf 132507057856721) (lf 126456051843126)) (node (lf 7046832169) (lf 114363102445710) (lf 8389566557) (lf 7046832169)))) (node (node (node (lf 9597689991) (lf 1417261) (lf 123709085573265) (lf 3293443)) (node (lf 96217938911367) (lf 1089971177462849682) (lf 66526426882073) (lf 3342663)) (node (lf 118208171532423) (lf 103366643826858) (lf 1585320401323098144) (lf 131951059927056)) (node (lf 18144022470681) (lf 7047094345) (lf 66528306159701) (lf 131954281152576))) (node (node (lf 110511187370119) (lf 1360113478899417126) (lf 12470512453668838203410) (lf 3244315)) (node (lf 3422724115) (lf 12685058197) (lf 136904298930377) (lf 3539287)) (node (lf 1269787) (lf 139100906021045) (lf 128108608413863) (lf 86871887822876)) (node (lf 35736342700049) (lf 1486237360156401674) (lf 2040023) (lf 126458467762266))) (node (node (lf 11476885643) (lf 35737416605713) (lf 7852499029) (lf 3359023)) (node (lf 14161436819) (lf 35737953558569) (lf 120410684874907) (lf 3244397)) (node (lf 120409073885339) (lf 1441187618913452064) (lf 1941613) (lf 1294366)) (node (lf 100617059377319) (lf 15906480269) (lf 16712016089) (lf 136355548954736))) (node (node (lf 25840603750411) (lf 132503030833297) (lf 48934106488855) (lf 3350935)) (node (lf 47832446984211) (lf 136901614280857) (lf 139103322218715) (lf 3187075)) (node (lf 990895282651873428) (lf 47834058006599) (lf 132506990739632) (lf 138550679928886)) (node (lf 15637749927) (lf 53331750412361) (lf 139104664527037) (lf 15637749927))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1d9612e82670ec9 0x1d94386825b0e25 0x1d961d7837a8e1b 0xfd23f2c3fb07e9) (w 0x15d23f3c3f90752 0x1c1436a47e98e1a 0x190e38286428dab 0x1fb60c587eb8d02)) (q (w 0x1f2a330c6f90cc1 0x1a023f7c7c50a8e 0x1fac1b047f18e0a 0x1a2e315868a8fe7) (w 0x19241b186290d11 0x1fde09f83208feb 0x1a143fcc6f90ded 0x1ff61b185d50ff7))) (q (q (w 0x1b9637b86f90dc9 0x192c2eb862b0df9 0x12d625a837a8fff 0x1bd2400c7050cbd) (w 0x1be436448038c86 0x175c29186f78dee 0x201e0d88522900b 0x1b1a404c5470ba5)) (q (w 0x1c1437a480b8c86 0x1d84206870a901b 0x1b6631386d8901f 0x19ca32fc7f10cbd) (w 0xf443b247f1901a 0x1b8a408c3f7101b 0x106c1bd48138e0a 0x1bdc2eb4415882a)))) (q (q (q (w 0x192e315864a902b 0x158434986f30dbd 0x1b3c31a456186e6 0x1b7e0ec823e8c6b) (w 0x191a40bc25b06c5 0xfda40cc6630dd2 0x43c0cd481b86fa 0x204640883f8903b)) (q (w 0x1c623f4c5470fd1 0x2a40fc1b1035a 0x1bfc33448218536 0x208e17182ca8cd3) (w 0x20960d580f5031d 0x181a413c2b10539 0x72a414c22d0462 0x1e8a415c61d0ca2))) (q (q (w 0x20b63cb879909fe 0x14a429584651019 0x13fc417c4e709ca 0x20ce3f5818e9063) (w 0x1a541b9483586c2 0xbec0e946958c3a 0x20e610b800a906f 0x20ee1908323052e)) (q (w 0x65a41ec1130335 0x2940cc483f8226 0x210e04c800a9083 0x1b32422c2f70265) (w 0x212634488478d9e 0x14b2354c6e90d51 0x1b3c355484b8852 0xd240e946ab8cca))))) (q (q (q (q (w 0x18963128674909b 0x2a427c80b0a41 0x2a428c15902ba 0x1e12429c15702b6) (w 0x1a62428c85310a2 0x19541b988558c46 0x216620b837a90af 0x14a4296850d0a12)) (q (w 0x216627e885890b7 0xdec28684110a55 0x217642d84c10976 0x217e286850906f5) (w 0xd34305823506d9 0x20de180883690c3 0x218e28283c109cd 0x198a255c4ab0969))) (q (q (w 0x1a1c12184b58c4e 0x2196208837a8cc7 0x14a429584c10976 0x19ce382867290cf) (w 0x1a02434c7fb0bad 0x21b6167886b8ce6 0xb3c437c6290cf1 0x203427048718c92)) (q (w 0x1ae2439c4ff0a56 0x21d632286b98df2 0x1c1435b4877890a 0x191243cc6f50d6f) (w 0x18ac376487b8c4a 0x21bc168487d8aea 0x18ac333487f8c92 0xd34134836c8c57)))) (q (q (q (w 0x220e282837a9103 0x1dd43b884990ef9 0x221e35b86c6910b 0x1f2a314c6290c91) (w 0x19263ba879905c6 0x662444c26f03a5 0x74a445c1650136 0x294126488d84d2)) (q (w 0xa3c30e866a911f 0x1a3c1b9461d8ca2 0x72c31186548ca3 0x19560b0800a8c47) (w 0x364272489182ca 0x225604c81989127 0x58444bc109032d 0x2236137888c9133))) (q (q (w 0x72a44dc33503a5 0xd8230bc6170c9e 0x5a40ce464f9092 0x227e1e983c6913b) (w 0x22860b280990339 0xda2451c0a50339 0xa5c00548a584ee 0x22a63318360914f)) (q (w 0x1a92455c1630015 0x22b636387058e0a 0x191a457c42910bd 0x22ce1f488b18d52) (w 0xdb2330c6610ce9 0x63a33ac34d04fa 0x17cc3e048b590ee 0xf1427048b78f16)))))) (q (q (q (q (q (w 0x1fd63fa818e9173 0x33c23a817b01dd 0x22ee15a80ee82f7 0x22f61218819031d) (w 0x16042bf83b10ab9 0xcd4148831e917f 0xebc1da85829183 0x230e31386e6876b)) (q (w 0xc2a1c8c39107ed 0xd8a462c1cd03a2 0x36c14f48c784b2 0xf22464c31f0646) (w 0x23361fc88cb87a2 0x15aa467c57f0f91 0x23462c1857f07b6 0xc22469c55d0b05))) (q (q (w 0x13aa46ac1cd03a2 0x29444fc4e5113e 0x236602d819891af 0xca46dc2010511) (w 0x46c0cb48dd871e 0x2386255848e91bf 0x43427583c107de 0x11041bd43ef8892)) (q (w 0x23961fd83f691c7 0x1edc473c5c50fb1 0xac415c832091d3 0x66408f889091d7) (w 0x8b410d48ed8336 0x23c6190832711df 0x1842477c05b11dd 0xc32688f38dfe)))) (q (q (q (w 0x23438b48f58396 0x175a47bc1691122 0xca419048f9894a 0x23f6052876691f7) (w 0x1e7247fc47101dd 0x240e3ed890185c6 0x2416120865f06c1 0x184630986110005)) (q (w 0x662309c3a90729 0x9dc2c1490782aa 0x58c449819c9213 0xb3c3f885d89127) (w 0xfe430983f49217 0x93c115821c8c27 0xca41af490d84a2 0x24461908681121f))) (q (q (w 0x244e17082e30e79 0xdea48ac16909c9 0xb9c2eb49178832 0x23e617388f89233) (w 0x176248dc2e306c5 0x1762292c5250dee 0x204c352491d8a8e 0x189e31386868d4b)) (q (w 0x2372409c59d0c09 0x1b9a101c1fb0406 0x12ac09d46278c4e 0x167419486088dcf) (w 0x247e171875491bb 0x14ce2e385cb0a65 0x1384441c5031105 0x248e06c81969243))))) (q (q (q (q (w 0x24960e885b51051 0xb32493c46f0b69 0x24ae1af892990d6 0x24b6255810d091d) (w 0x204a497c21b0645 0x249410d48138abe 0x24c60b584e4924b 0x24ce30582c10c09)) (q (w 0x24d611682330499 0x9420fdc1fb0499 0xb042da493780be 0x1d9a49cc60b0c0a) (w 0x11a4227493b849a 0x24fe20c83f6927b 0x15a24a0c2b7053d 0x42400549438af6))) (q (q (w 0x154c2be4945821e 0x25260b48326928f 0xa7a4a5c4730c15 0x2843d5494d83a2) (w 0x1ac637f86b0929f 0x151c29249518d1e 0x1bfc3504525881a 0x216627d88588d43)) (q (w 0x2a4a9c41d0a4d 0x28440e4955813e 0x243e4878320903b 0x1c7a4abc33b0c11) (w 0x8ec12d876904b2 0x256610683268ed3 0x6724adc2e70f41 0x111c275495d89be)))) (q (q (q (w 0x1b5e37c86d692bf 0xdea1c6c38d07f1 0x11b41bd496189fa 0x25961c383f092c7) (w 0x15f42c082050ab9 0x25a6237837a92cf 0x12b625384ad06f5 0xdea4b5c4bf06f5)) (q (w 0x16c005496d8756 0x258627d896092df 0x15a24b8c49f0bad 0x18144b9c609046e) (w 0x219620b886492eb 0xdb2333c87d0ccd 0x1a3a43ec36f0572 0x1a3e1b9800311e6))) (q (q (w 0x209c14e82b306d5 0x180416085b8904f 0xdac100830a91e7 0x10a41bd430b86da) (w 0x25e6044819892ef 0x132c29683d90a51 0xc8a4bdc37506f2 0x215c0e5497d866e)) (q (w 0xdbc119836a90af 0x14ac1d7852892ff 0x260e23786049303 0x147a021c04306f5) (w 0x1034291464f8c9e 0x1bae36786ea930b 0x18224c3c49b0a3d 0x21ac1b1498989fe))))))) (q (q (q (q (q (q (w 0x187630e81ca9317 0x120a4c6c2a70b1a 0x215a4c7c18b10ea 0x202c28f42298452) (w 0x13ac1e984e49323 0x265607b818a9327 0x14aa4cbc2ef1119 0x8dc3024999884a)) (q (w 0x138403083c69337 0x21ec0c7499d89ca 0xcc41af499f859a 0xadc2cb85b49343) (w 0x2696434835e9347 0xc824d3c3dd0ad5 0x221c29149a982d2 0x62a4d5c485110f))) (q (q (w 0x12ec1bd414b8296 0x15142c149ad8982 0xbb41b185d904a6 0x25ae25c896a935f) (w 0x148a4bbc42312ed 0x5140c5480b9016 0x1c1c0d087249363 0x7ee0fd82509367)) (q (w 0x26d6030805907e9 0xf92366c6eb0d99 0x1af2375c523115a 0x21ec166486f90de) (w 0x26e6405818a936f 0x21de08288770315 0xdaa4ddc3ff0a45 0x1a641b949bd869e)))) (q (q (q (w 0x1af636786bc8d33 0xfc233dc68d0cf5 0xdba4dfc3f50056 0x27061418583040e) (w 0x4d24e1c41d137d 0x2716087819b003e 0x271e1f889bf0729 0x62a4e4c4010ae5)) (q (w 0xf6c29349cb820a 0x1b1437749cd87ba 0x273e1b985a50d2e 0x274636486b90905) (w 0x1812349c69306e5 0x1a5c1b949d38b4e 0xdcc42a865a8d2f 0x89e113856090ab))) (q (q (w 0xdca2b0c08d0015 0x275621f895192a2 0xb324ebc16d09d5 0x140c30249d9820a) (w 0x27763fd835e93b7 0x142430249df8bb2 0x14b24f1c5a913c3 0xc824f2c52b08da)) (q (w 0x35c0cb49e78672 0x27ae42f860493d3 0xd8a4f6c07b0319 0x22cc0c649ef85c2) (w 0x34445d48b380f6 0x23ce23988f29177 0xa30fc61f0005 0x185400146218c42))))) (q (q (q (q (w 0x186630c80028c2b 0x72a001c61b0005 0x194c0e5461b8c9a 0xabe33882ae8397) (w 0x19021b9c69106e5 0x1be431c46418e06 0xabe37c82ae8c73 0x18ea319c6e90c65)) (q (w 0x1a3431e463b8d9e 0x193637f869a8c7b 0xdca30ac7010c29 0x1bcc30c43738e02) (w 0x194e37986928c33 0x18ba001c6e10005 0x1b1434e462f8d8a 0x187e362861e8ce3))) (q (q (w 0x18c2346c6c50d2d 0x19fc31b46318cfe 0x196e33f865a8c6f 0x1882337c67f0cdd) (w 0x11a44d146218cfe 0x1a461ed89428cff 0x1a4e24e84950d19 0x15ac11a81cd11a5)) (q (w 0x1a6e195835e8d2f 0x15262a4854b10ad 0x86a2a5c0270245 0x5bc190469d80be) (w 0x2406e88f08d8b 0x1b8634583608d9f 0x120a374c61f0cd9 0x271a379c5d710f2)))) (q (q (q (w 0x1a4c0e546f98782 0x1c060a389ca8dff 0x632381c56312cd 0x250e1f588d39162) (w 0xfdc1f8805d0791 0x160c11a856a9347 0x25cc4f0456b8afa 0x27c60a9832092e7)) (q (w 0x63c08180fd0c41 0x27d6017819a93e7 0x15ca1a5c34b06d9 0x143c4cc49f79186) (w 0x27ee02d821a93f3 0x1fee1b187fb0bb1 0x16042be82530a8a 0x101446983e693fb))) (q (q (w 0x10d427248d380f6 0x280607b898e93ff 0x74a379c0f90de5 0xf92501c2fd0606) (w 0x1822352c56f0d4a 0xd143044a0588d2 0x282607c8482940f 0x1bca505c0290015)) (q (w 0x1a3436e46f385ce 0xd7c46e85d6941b 0x1a2c507c6f511bb 0x1532508c6bf0d6e) (w 0x66a36dc6170db6 0x1cc40d4a13811a 0x9f419b836c9037 0x285e2d68974942b)))))) (q (q (q (q (q (w 0x181250cc13f09c9 0xeec2704a1b8b5a 0x189c2ba4a1d886a 0x14541bd462786c6) (w 0x11b44c145158a26 0xec42bf49839272 0xb0c09c4a1f8b02 0x288e12983629443)) (q (w 0xe0c242801307d5 0x176415585a48707 0x4c31042ab8ba6 0x28961f483e5009a) (w 0x120424280c5087d 0x10fc51286b4944f 0x3162408485018a 0x2a514c3d5078d))) (q (q (w 0x1b0c27c4a2b81b2 0x1341df44f98ca6 0x89a026c3e907ca 0x151c2b78575079e) (w 0xd7c424851e844f 0x15be0248610877f 0x194e19383430435 0x147a361c6010641)) (q (w 0x57c19049d193a2 0x28be159829e945b 0x62a518c3270646 0x56c1914a33909e) (w 0x45c086800a946b 0x139c06e844e821b 0x28e64bb852a946f 0x120251dc1ef0c45)))) (q (q (q (w 0x37c3674a3d886a 0x28fe1e384e68d9f 0x2674227800901ba 0x4f406680ee9483) (w 0x188c37840cd8276 0x13435086509487 0x153e506854e8d43 0xdea506c5630c09)) (q (w 0xdea254c4b30952 0x272a25ec4c5097a 0xdba262c4351432 0xf643b24a19860a) (w 0x28dc270476588da 0x5660ac84e4946f 0x29162d7833f0c11 0x291e0d580f71355))) (q (q (w 0x160a160c2c10b6d 0x3d40c545b787f6 0xf741ea84e09493 0x29361ec837a9497) (w 0xda2527c5650c0d 0x2540cc4a51866e 0xfc41d589c694a7 0x29561e08a36938f)) (q (w 0x295e048808b0015 0xdea504c49b1411 0xde452a4a17942e 0x220c50d837a94ab) (w 0x296606b83209437 0x27ca52dc10f0015 0xe124f9c18d0286 0x6e24184810036))))) (q (q (q (q (w 0x213237bc6f70a3d 0xddc28b484d869a 0x984132862294bb 0x63a132c36304c3) (w 0x13540c54a5f820a 0x36c27244d58906 0x112c0b584ea94c3 0x245e209891694c7)) (q (w 0x131a4b2c41912c9 0x1a5a532c37506f2 0xacc14e469787aa 0x1a5e34b896694cf) (w 0x1392534c29b064d 0x110c304859b0632 0x1a343774a6b8b52 0x23961be88e494db))) (q (q (w 0x562537c44509c9 0x158c49c41598896 0x15940e9493986f2 0x29ce1bc856894e3) (w 0x10344c286cd0ae9 0xdd41d589a294eb 0x29e6410832094ef 0x28da08cc119032d)) (q (w 0x29ee4b584af09fa 0x14b429584bf10bd 0x29f607a899e897f 0x15f253fc5ab0c11) (w 0x280a540c37b07ba 0x37c2274a838aca 0x2a1e208896a950b 0x15f2544c4ff12a5)))) (q (q (q (w 0x178e2b186050bc6 0x1ba545c2350c0d 0x8ac10d43d787ae 0x28ae0168a2a951b) (w 0x1df2297c5890a5d 0x137c1fc458985da 0x2a3e2f6876a89bf 0x2a4625282ed077d)) (q (w 0x2a4e287850b06f5 0x2a5612a82570395 0xc9a54bc16909d5 0xc8a54cc3230566) (w 0x23c1274a9b82be 0x2a7e04e83f8953b 0x942550c4650899 0x1822551c1fb03d6))) (q (q (w 0x37427042b38566 0x3dc45a4aa589ce 0x2a9e0a98198916b 0x173a554c0a507ed) (w 0x2aa2555c5310b36 0x260426548cd919a 0x2ab614a831e8997 0x1332521ca430b49)) (q (w 0xaaa264c4c906ee 0x9c4b742ab94da 0x664190832301ae 0x107c29544cd832e) (w 0x29b6180836e92df 0xbec1b54aaf8502 0xd2a1a3c3471563 0xa6c190434b84f6)))))))) (q (q (q (q (q (q (q (w 0xfdc1e9896c9567 0x151c3fd496d87ea 0x15040f547fb84b6 0x2ade0ff81ea956b) (w 0x226a55cc1e30495 0x36c18f489b866e 0x180c4d34abb8646 0x2af60a3818c934f)) (q (w 0x2afe2c984690b69 0x1bbc14785ed0b49 0x1392336c2a70cda 0x9b445f4ac19106) (w 0x199c1214ac3839a 0x46c0b1819c8ccf 0x21b643683628237 0x293206bc0d70015))) (q (q (w 0x293627584e708ce 0x2a8c0f581cd0439 0x2436551805f121a 0x74a465c8cb07ed) (w 0x88447a4ac58462 0x2b1e10b8a308443 0x1c62436c2e110d9 0x96c12c87c90842)) (q (w 0xfd41d48a4c9593 0x59c0cc4a4d87f2 0x2b3628381809597 0x8fa4f7c25b13dd) (w 0x9f45284acf8cbe 0x1a0433982ca95a3 0xb0630082c08597 0xc82569c35f0f39)))) (q (q (q (w 0x218c1bd48ef91de 0x55428384e695ab 0x194e329832095af 0x275c227846709cd) (w 0x14004812295b3 0x2b6e233844e8247 0x2a56ec1d90f89 0xe2449f4adf8d9e)) (q (w 0xdec2218ac0927f 0x15ac1d683f695c3 0x2814560456b8832 0x2192502c3770a06) (w 0x2b8e294852d0a16 0x182a572c0a10721 0xeac1ca4ae78ace 0x2aae2e18aaa95d3))) (q (q (w 0x22ca575c5570af9 0x21c38548b3880a 0x1e438a4aed80fa 0x1dd2576caed0eae) (w 0x4142414add95ba 0x1d540d7871295df 0x13dc28f4af18f32 0x2bd6082899e95e7)) (q (w 0xfaa57bc40107cd 0x2be63d687cf0702 0x14e6240858f0a71 0x163e087809f0335) (w 0x282a57dc163112d 0x282e126824b00b2 0xc8c1088abb0422 0x2644aa4afd8422))))) (q (q (q (q (w 0x210e421819895ff 0xc8a580c21103a5 0x2aec5054b039072 0x119c2284b058646) (w 0x5840ce4b0789b6 0x84c4aa4b098212 0x84e136824b049e 0x1e5237bc6f70bad)) (q (w 0x170c2e2879b0702 0x255615c831e8f2b 0x2c2e10081fd0495 0x16d2586c3431191) (w 0x1594561494b9296 0x2c3e04f819c9587 0x24d610889350645 0x2552588c30703a5))) (q (q (w 0x252c2d949558562 0x100c20687ac8b67 0x2c4e44887869297 0x237a58ac2110ecd) (w 0x47c58748df82c2 0x112446b811a962f 0x85c0b48b170016 0x237c57f88ec8237)) (q (w 0x1586044856091af 0xc8246fc1690645 0x74a476c8eb053e 0x1ce258bc2f505de) (w 0x16c1914b19894a 0xc9a58dc1650332 0x8ac0e94b1d853e 0x181a590c201163f)))) (q (q (q (w 0xe043b74b238b4e 0x4ec47f8132964b 0xdaa593c10f007a 0xf742b44b29866a) (w 0xaf4595c6090c0e 0x2cbe0b28198965b 0x1f62598c1fd049d 0x248c44f4b338b86)) (q (w 0xddc28c49238012 0xdba28cc98106ea 0x2cb41b543038606 0x78454e4b35866a) (w 0x7840478248953b 0x10ac1bd424984e2 0xb41274425884a 0x9b40e94b37804e))) (q (q (w 0x220c28b4b3984e6 0x11cc28a83d910be 0xe9400880369677 0xe9431781ca874b) (w 0x18be05680af0446 0x87259ec4010a41 0x734585824f00b6 0x15c259fc20103fa)) (q (w 0x2d0612d85718a8e 0x182a5a1c33b06d1 0x23aa59dc6071676 0x25dc2934b458d3a) (w 0x2d262bb8604968f 0x13925a5c42d06f5 0x1aac1214b4d82be 0x1bce24f86f28d57)))))) (q (q (q (q (q (w 0x1eda5a7c4ed0c15 0x127c3944b518b9a 0x127c39a4b538efa 0x126c3e54b558932) (w 0x1cc25aacb550e7a 0xdba3d9c7b3094a 0x10c25abc26f05ea 0x1eea5acc37706f2)) (q (w 0x1ce23d9cb550f66 0x1eee3db87c70936 0x183a5aac05b0495 0x183e1bc85090ad2) (w 0x93a023c3b3008d 0xf7c0374b5596aa 0x5fc0c2860b00a6 0xdd44d6884a80a7))) (q (q (w 0x10742178aec9097 0x8140ff824e96b7 0x15ae1ba856a83ff 0x2d761ba83c90fcd) (w 0x29225afc55911a1 0x85c06b4a49833e 0x153a5b0c3210646 0x7143ad454f86fe)) (q (w 0x20ba40fc81f0e16 0x12b42964b638a02 0x16c62d8837a96cb 0x1a42566c1551599) (w 0x11cc1604691846a 0x2c1e06e8b068583 0x2bc21ebc05707ad 0xc455a481f903e)))) (q (q (q (w 0x7ce0f983a4956b 0x19b21d2c5a913b5 0x1064575466d8b1a 0x284e0878a1293b7) (w 0x291a53bc3af14ed 0x11b44b64a478936 0x2bae0e88b3492db 0x248a578c1cf164d)) (q (w 0x7345af492382c6 0x153e1c0854e964f 0x29aa37cc3750df1 0x12e453d4a6b8a06) (w 0x484003812494f7 0x4963b2896c8243 0x2bc2563c009158d 0x70c5484af1800e))) (q (q (w 0x233605288cc9523 0xfa259ac2310ad1 0x2d7e1c0840300fa 0x16e619d83350b71) (w 0xf22528c8c514a1 0x13925b3c06109ba 0x23141b44b6989da 0xc429f8ab696d7)) (q (w 0x2ade1c0853c8a7f 0x184a1cacb5d0729 0x6dc3a24b6d80c6 0x2dc657f819a96df) (w 0x25ec29589630a59 0x2dd61c087aa96e7 0x181a5bbc111032d 0x28449f436586ca))))) (q (q (q (q (w 0x2dee049819a96f3 0x101638c84050f4d 0x1f6a5bec09d0015 0x60a5bfc7cd0a8e) (w 0xf7c0384b818a2a 0x2e0e04b80b287bf 0xc825c2c1570015 0xcd40e888c10d3a)) (q (w 0x3540f482d89183 0x159430541e9800e 0x15942d98a4e970f 0x2e2e27f860a9713) (w 0xdbc1b68337162d 0x2e3614881d2962f 0x1dc233ec82b0cf9 0x151c2ea4b8f96a6))) (q (q (w 0x50c0a086209723 0x2e560af84e69727 0x181a596c1d11659 0x29cc2da45b38b66) (w 0xc7a539cb2b0b66 0x2410d4b97852e 0x2da621a8b689733 0x1d5a5cdc16b1415)) (q (w 0xe040624b9d8702 0x127c07c890a818b 0xcfc190490b85ce 0x2e86331835c973f) (w 0x2aea4cdc99b0c11 0x7643b74ba38422 0x2cec2c04ba58f52 0x21341b54ba78ac6)))) (q (q (q (w 0x2ea414183029753 0x15fa541ca830607 0x17842ee8a8306ca 0xcec18f43038606) (w 0x178606f889e86cb 0x1cc2541c5f10f15 0x1c1a398c10501ea 0x2ea63a681bb036e)) (q (w 0x1dc25d5c1470e85 0x1cc6398872901ee 0xd241b547718ebe 0x1df40ec87d2975b) (w 0x2ec62108582975f 0x208a5d9c105059d 0x9c0cb4bb5851a 0x2ee612d8360976f))) (q (q (w 0x2eee17081a906bd 0x1fd22a8c55111a1 0x1bc25dec25900f2 0x1c343cf466f8cde) (w 0x7643e6470d8ed2 0x26b25dfc7790ed3 0x9d41b64bc18a1e 0xb8449489ee9787)) (q (w 0x2f1e13d836c978b 0x1d9a5e4c38107d1 0x7841274bcb83f6 0x2f3e13881d2979b) (w 0x225a4ddc4a31375 0x112c498414f829e 0x24e0498198912f 0xfd25e8c917137d))))))) (q (q (q (q (q (q (w 0x2f560458bd3878a 0x2f5e294850b0849 0x2f664fc89ad0a5a 0x1be25edc073049d) (w 0x7544114bdd8822 0x2f86080861097bf 0x2d3a2f0c5e10015 0x15cc2908b4f8abe)) (q (w 0x1a1c34488c3108e 0x2f9650f888297c7 0x179a5f3c3db1359 0x14a25f4c3070ab2) (w 0x61225cca390972 0x12ec212447188e2 0x18225f5c5290a56 0xf741bd4bed8b4e))) (q (q (w 0x2f821dac581076a 0x25ac2964be181f6 0x142c287886517df 0x14b4287896a97e3) (w 0x16b448b450f8a56 0x20c03f861e97e7 0x2fde2d4860897eb 0x2fe640086e31681)) (q (w 0x260a5fdc42f0a55 0x13fc295852917ce 0x2ff640c824097cf 0x181a213c4271695) (w 0x2cea5a5c2bd0572 0x16925ffc581143e 0x11762ea85d908ba 0x154c600c42d0b05)))) (q (q (q (w 0x27941da852c8aa7 0x2796234899c876b 0x1d02601c5eb0f81 0x12643ed4c0585c6) (w 0x1ba6374828e980f 0x28d2604c2591235 0x5ac0054a35842e 0x303617187789817)) (q (w 0xc84193822d06ad 0x186431f814c86af 0x63c40c8244829b 0x20661fd80b28c7f) (w 0xda607c0a3049d 0xde05580ad0742 0x75411e824f0ecd 0x1ba2055c25300e6))) (q (q (w 0x4143bc46e9818e 0x304e12587669823 0xb7c60ac26306c5 0x1adc51e84e8982f) (w 0x148c37586c70776 0x4144db89ca89d3 0xcce33e83329833 0x7ea33ec4d1131d)) (q (w 0x1e441a4c1b813a 0x2a5616e8a94983b 0x1d9a60fc5e90fb1 0x24d43b348399072) (w 0x308e35b8aee9843 0x3072612c0a304a1 0x1c043a64c1d84b2 0x252e4a5871c984f))))) (q (q (q (q (w 0x1d9a601cc030fb9 0x297c3bc488d911a 0xb8407c892a9853 0x30b614285829857) (w 0x9ae108826b0499 0x162648985890e51 0x244e489895b0e59 0x2e4a4adc087031d)) (q (w 0x2e6414f4c2f8106 0x1c0427789909733 0x10418381389323 0x30ce2f787d89863) (w 0x14541bd85630c15 0x30de15386e8986b 0x2e1a61ccc330f81 0xb8c3874b878686))) (q (q (w 0xd7c12c8c3b8e42 0x27dc3234c3d86c2 0x30fe12d89c893ef 0x33e067847701dd) (w 0x4e2620c4771175 0x13cc34c4c43808a 0x19844114c4589ea 0x1aac5e44245848a)) (q (w 0x1fac4d0466183b2 0x1fae065898c8d57 0x1c72623c5bb0fb1 0x172c3e64c4984b2) (w 0x31364358bb29897 0x186a269c4d30cf9 0x2e7c0e9467d865e 0x6c46268362989f)))) (q (q (q (w 0x17ec2fb89a498a3 0x192c35b84d48bef 0x147a26ac6d10d8e 0x313a269c4d509a6) (w 0x1ac0c044d5971a 0x14003816e8bf7 0x31560b68c0a98a7 0x17ea62bc0490015)) (q (w 0xd440bf45fb86a6 0x2a541af40eb81d6 0xa142ad8bb0952b 0x2ec615286e8850b) (w 0x31660de81c50e11 0x31638286b70189 0x176255bc1d9156d 0xc8262dc2e30932))) (q (q (w 0x30143a84c5d852a 0x1dbc17187ae8ea3 0x10de21b868e980b 0x1f6262fc1a50e89) (w 0xd345c44c619506 0x1f5c18187da98c7 0xd245954c658fba 0x6ec38e4c6783a2)) (q (w 0x31ae2f6878a98d3 0x26c2636cc070f6d 0x17b43f04c6f834a 0x17a43c647e18be2) (w 0x1c5a2f4c7e10f22 0x26423f0c7230bd6 0x16ac5954991834a 0x31ce19b8bc698e3)))))) (q (q (q (q (q (w 0x1e362f785f30f19 0x31d60d881ab0e59 0x1e343c285f10f85 0x6c40e187268f1b) (w 0x1ccc2f9872a8f87 0x3dc24d84d28e57 0xd361a68bc689a7 0x1e963d2807d0e2d)) (q (w 0x318a5e3c1530645 0x171c6304c6383a2 0x31e660f87dc98ef 0xbbc1b54c7b8b8e) (w 0xcec1818c6303a6 0x2e344608a7298c7 0x2cd418f48c18676 0xdac2d982d30ace))) (q (q (w 0x318c2e088c103a2 0x31ec2e3833b0476 0x31ac3ee48c198ee 0xc845028a84971b) (w 0x2a160af8507169a 0x31dc63d833b06d5 0x2caa17ac8c105ea 0x16ec3ed48c19516)) (q (w 0x318e2a387a89517 0x29d21a3c34703a5 0x52c3a44c7d84ba 0x17043ed49b19362) (w 0x320619c836698ff 0x2b2a641c46b0271 0x58c08c40898112 0xf4e1e98b669597)))) (q (q (q (w 0x33a1efc23907bd 0x8ec38640cf8586 0x1c3615c8b2c8587 0x2e22284c50912e5) (w 0x36c0f4497383a2 0x2cb60d68c1c83d3 0x2a125b3c1ad1779 0x16a42844a85868a)) (q (w 0x2e2602e8ad88a13 0x113c2338379147d 0x13bc3844a3f913e 0x100c3d54bbd8e2e) (w 0xbbe1778bac983b 0x1d725d6c49f0e71 0x17cc38b4b9d973a 0x25e40054c858e22))) (q (q (w 0x142c2388528990f 0x142e0d3870888e3 0x1c9a644c8090fad 0x203451b49b39366) (w 0xce454d480d8a56 0x322e4d6852c9537 0x2fac27d84fd084a 0x26cc0cf850a991b)) (q (w 0x14a425d8a388a17 0x28e65d687b68977 0x1d9a5d6c4ff0a55 0x1b944044c8f84de) (w 0x42c36245718ae2 0x45416c46c585b2 0x1e0c24c87868dcb 0x1ed424f87368f07))))) (q (q (q (q (w 0x226c4cb836a8f6b 0xbd43b38b1704de 0xbd43b345e98bd2 0x14b4023813c85eb) (w 0x17a62e385e8808f 0x138244dc4990f8d 0x4fc2734447888e 0x1cfc0d9870a932f)) (q (w 0x1f22285c50b1366 0x1ee63ef87b90932 0x1f1c1c084011355 0x1e0c3c749b38f56) (w 0x226e44d87b68f07 0xdba58bca390fb5 0x2d5c0e94c9184de 0x17a417782f51102))) (q (q (w 0xdb4348860a85df 0xbd6288834f0a56 0x2d522f4c1af1309 0x1f0c3aa488183be) (w 0x70438947c398ea 0x324e0b0811896af 0x1f0c0058099165d 0x1ce204cc7c31926)) (q (w 0x22640054b2f85da 0x2dc60888b709927 0x2dc264acb770ebd 0x12645a84c979132) (w 0xc8c1a184d49933 0x3276177879c9937 0x194a04ccc970131 0x85426a4c97852e)))) (q (q (q (w 0x157c30644d59936 0x1f3459787fa9937 0x2a597cc9d0ece 0x17bc3e84c9f992e) (w 0xe1c56a45ef8f7e 0x2b5658c8b2e8fa3 0xd14597c1530999 0x70c3e187251943)) (q (w 0x31ec1778ad5037a 0xe043754ad5993a 0xf143db87ab0802 0x17340048ad90776) (w 0x1bae3e685c71872 0x2d02453c8a70641 0x1fe446188091026 0x193c342868709da))) (q (q (w 0x229c409c32906c2 0x171c2f7876704b6 0x13b456f84e49947 0x328c45383290c9e) (w 0x327412d8c7b0dd6 0x5b461c46eb8ece 0x328e3758adf8b8e 0x16cc11f855f17f1)) (q (w 0x1b1410681cf03aa 0x5bc14b8b9703d2 0x30cc428416f84b6 0x1d9c3fd82db02de) (w 0x17bc40985c7061a 0x1d9c12d85c71122 0x31ec3758ca31816 0x2b620b7cad5193a))))))))) (q (q (q (q (q (q (q (q (w 0x32640b741e98b9a 0x6c464a8ad482df 0x1cfa2f7cc9d02de 0x1cfa362c16502b6) (w 0x17bc3628655170a 0x32740b781bd0362 0x2b3c1b0416f8fae 0x10d427689d08bdf)) (q (w 0x1e5a32ac4eb09ce 0x1e32362c7810be6 0x2d5c39646eb8b8e 0x21465bb89791027) (w 0x1cb20b7c16f18ed 0x66c3a28111036e 0x1d524e8c05902a2 0x4443924acf98be))) (q (q (w 0x22ac3754ad582a2 0x2d5e44a816e8dd7 0xca41b0825316a9 0x9425cbc2170646) (w 0x2cf427684e700ba 0x1eac5cb8689108e 0x30e426a81df1836 0x85c19382990f3a)) (q (w 0xf144d94b9785de 0x14ea4d9c51b0caa 0x195c36981db0a5e 0x176430a862105d6) (w 0x1b2436a87f91012 0x1eaa0edc5470d8e 0x100427684e7078a 0x76a297c5230a3e)))) (q (q (q (w 0x1244d9810301fa 0x8ec1628b510a5e 0x1e7445b875f0f9a 0xbbc5ab8b971932) (w 0x30e20edc16f18f6 0x2b7c63b452f8b8e 0x2a4439c41db83b6 0x42c06c893109da)) (q (w 0xb6416d89de8a77 0x1e7424c82970a76 0x30e43db81d303be 0x2e7c19483430b8e) (w 0x31dc29dc297114e 0x2c2e687cd0a8e 0x76c0b78c7b05de 0x31dc0b5852e8da7))) (q (q (w 0x76e0ed86d30016 0x2b3c0de81b10e7d 0x26ce0d8879c8da7 0x141c2724acf8ebe) (w 0x6f40e1872495bf 0x245b889d102a2 0x2d5e5c286d282a3 0x1baa421c1191085)) (q (w 0x2b3c04c884302a2 0x1f5c0b782ef03b6 0xad40c140998fb6 0x42e08582d882a3) (w 0x5be3af8b770e71 0xdea0edc2eb1829 0x9cc44042b58e06 0xdd41ea89668dd7))))) (q (q (q (q (w 0xad2381c9a307e2 0x2b62421c3790826 0x229c19180630012 0x229e3018be49103) (w 0xca4276864f04a6 0x2dde220891696e3 0x1942159c2b70565 0x124227861108a6)) (q (w 0x10b438e40498012 0x193c12982590b0a 0xc8c2ad83290c06 0x3264276806309aa) (w 0x1d9c3ce837b193e 0x13944c984eb0a06 0x26463c852f05de 0x8f42a4853c856f))) (q (q (w 0xba41b083eb04aa 0x284434586a90db2 0x12041fe86bf0d76 0x113c1c0845309d2) (w 0xeec2e684350f6e 0x32643d5879d09ce 0xf1419183290f9a 0xbbc64f86cf00c6)) (q (w 0x14bc27382b70ece 0x1b3c0f4423d98f2 0x8f426c8c79193e 0x7a6630852f056e) (w 0x160a11ec6eb09a9 0x74c48b854504e6 0x2c1e3853b088a 0x13942738939047a)))) (q (q (q (w 0x20ec24c833f16e2 0xbbc630879d0f6e 0x7a463c85cd1586 0xee204cc52f0132) (w 0x2620f4c55b0086 0x245c1f840998b8e 0x26462a8c38847b 0x164309409998c2)) (q (w 0x171c04c406180c2 0x7140e187068133 0x21440888979056f 0x44608c81970016) (w 0x66c0de81c315a9 0x466005805913a2 0x56e369815b16ad 0x4421f8c2ef159d))) (q (q (w 0x14bc1f88acb0232 0x1c4a04cc2ef0132 0x44662c87450376 0x1f6a08cc42107ed) (w 0x10f421b43f18132 0x10de2108bd4885b 0x1cba21ec4170a4d 0x5b456c44d58352)) (q (w 0xf0c27044e98012 0x14ee0b18a6e8a5f 0x14f61bc83d5146d 0xf4452045498ad2) (w 0xb5e16b83268d77 0x1b661e1816d09cd 0x1bae1e289b509cd 0x2672224c4491261)))))) (q (q (q (q (q (w 0xf6c4c1452f8a5e 0x2192257c4af095a 0x3d439c483b8882 0x24c61e284e890a3) (w 0x260e208850910c9 0x13324c9c5bf0fb5 0x6e438344cd82d2 0x29be08d832693a3)) (q (w 0x2b2e1bc84431339 0x2b3e0da81bf0e11 0x1c9256ac8f306d5 0x141e449d193a2) (w 0x48e091819c95b3 0x1f325abc81d0015 0x85c5514b718b92 0x274e1ed89d2972f))) (q (q (w 0x3b25eac417142d 0x2b3c4e840ed81a6 0x244e489876c93a3 0x2b3e0d681a30e11) (w 0x1d7c4d9c9b30f8d 0x1e640d4873497cb 0x302e10381d297f3 0x1e9c3c981c50e29)) (q (w 0x306e0e2871c982b 0x315639c81b50e99 0x68c3a44c598f3a 0x67c3aa4c5f8eb2) (w 0x1d3263bc7450e5a 0x31dc63dc75f0346 0x1c960d4872498ef 0x32563ce81c30e71)))) (q (q (q (w 0x2eee5dd80f50fd9 0x1c6260dcc1b0f8d 0xade15b8735037e 0x213e201884f13d9) (w 0x1c9264cc0870ecd 0xc0464847258346 0x10ae215852c9923 0x1f1a296cc950f8d)) (q (w 0x21c40c546d38da6 0x29761ba8a5c992b 0xd7264ec2e90c35 0x204c3cc4c9f84b6) (w 0x16241b142b7856e 0x31ee63d879c9027 0x1c3a651c1d91151 0x2c02652c71b03b2))) (q (q (w 0x28d453c4b01852a 0xc8c580832094f3 0x329e41088f09603 0x2cba654c2731799) (w 0x8341924cab8672 0x2e1453c4cad8652 0xc046404a35946a 0x94c1948b0494f3)) (q (w 0x7643bd4b8586be 0x21c44ad4c818f9e 0x1ec13387f490e3 0x1d340de879c995f) (w 0x2e165c283629963 0xcec59588c114a1 0x1dec459870e9183 0x14843e348b38ea6))))) (q (q (q (q (w 0x9dc57e883694a3 0x25aa57ec33b114a 0x76445e45e38bc6 0x2dd43e64cb380f2) (w 0x32d643a848696eb 0xee265bc381090d 0x2bd265cc02b003e 0xde44f24cbb95da)) (q (w 0x32fe5e487cc997b 0x2eaa0f5c02903d5 0x23220a5c18b0296 0x2eae5a1833b05fa) (w 0x2eac1088a031685 0x2eae03d818e9407 0x20d2660cb7b0ecd 0x1c141f44cc384ce))) (q (q (w 0xf3c2b94cc58d02 0x101c36386e30a42 0x331e20680ae879f 0x63a5f1cbe306c5) (w 0x10044054bfd97fa 0x2f4347480b92b6 0x7c4110446188c2 0x904060804f0032)) (q (w 0x18ac0c7818d0486 0xd8c1b082a90c96 0x2f40c540198d16 0x2c2027c0f30256) (w 0x43c02340b18ac2 0x5ec09a4047826e 0x1a0446e40bd8a52 0x3ce32286430ff2)))) (q (q (q (w 0xfa20f8c681141d 0x8862008523115a 0xd8461f83291935 0x1b44365868b1186) (w 0x1586200825b0a46 0x19be2d2866f051d 0x1a3e32286251765 0x139a46ec0190dd9)) (q (w 0x30945be4a0f82d2 0x30fe0d3872c96fb 0x3092465c8cb07f1 0xb5614b800b05aa) (w 0x74a169c2d3064d 0xf4c1f94c2583f6 0x3326451889e9937 0x1822665c86f0909))) (q (q (w 0x9cc3b34ccd8572 0x76408288bc999f 0x2745b64cd180f2 0x334e10c821d000a) (w 0x86c4fd800516d9 0x33564aa88c896db 0x335e2f385771675 0x179c2ac82010b05)) (q (w 0xbfc2f34cd98ab2 0x32e665c893e99b7 0x271a66ec7710315 0x268c2548ae915b2) (w 0x86c03184e89347 0x166c2998aaa938f 0x16262c489128a67 0x14aa489c4ff1481))))))) (q (q (q (q (q (q (w 0x4fc4c74aab884a 0xf5452584e7086a 0x2ba6288852895b3 0x4d235dc6bb146d) (w 0x17941dc4cdf81de 0x33862b1899c8bcb 0x2c7600480631639 0x278259ccb390ecd)) (q (w 0x1ec38e49e18b5a 0x2cc659881d299c7 0x15ec30485e70572 0x1d9c2d685650aee) (w 0x10a45ad89771436 0x1cc27f85270846 0x8664e382188853 0x1aa42438a1d07d5))) (q (q (w 0x41432286470d72 0x4fc4a149c794be 0x250e2708ac10776 0x74c2d78ccd0bcd) (w 0x2d242f34a1d8aee 0x2d6e44186089693 0x2fe2666c7f50f39 0x30e25fcc7c310b6)) (q (w 0x17f466c4ce58b76 0x3362449c1d31126 0x24fc0e9837b0b5a 0xfd41e288930016) (w 0x3182449c5bf0df2 0x33642ff8ce79192 0x224c0528b6d03a6 0x16f42df85c10b76)))) (q (q (q (w 0x220c29d489399ca 0x23ac630453b86f6 0x58c29d85570bce 0x339437c85bb0016) (w 0x224c2d785bd0b7e 0x2f4e04d8bd299d3 0xafc017895d08f1 0xdec4418b5b07ee)) (q (w 0x33a45bc89bf0142 0x16fc37c88930b5e 0xafe2de8ce517a6 0x318223cc9db1435) (w 0x16b466c81d3148a 0x16ec1bd88830aca 0x224e2df86f908f2 0x15942ff8cd903a5))) (q (q (w 0x9cc5b68ce692bb 0x16fc2dd895d03a6 0x25762c185650b82 0x38626c83d301c1) (w 0x3841fa80731999 0x26d41e284ea81c3 0x2fe4070800b089e 0xbfc30487710242)) (q (w 0xb6c15882bb0572 0x94c4ae85af0bce 0xddc2ab8cb90b06 0x159415f875f1126) (w 0x16fc67286f908f2 0x3862de85bb0b82 0x2b4c344884714a1 0x15943018a1c8243))))) (q (q (q (q (w 0xafe50d878c8577 0x104c20c81d30686 0xaee07085bb0576 0x74c20c85651675) (w 0x14542d6860888f3 0x11e228ac419122e 0x30e215dc0e10576 0x16b42dd841916b6)) (q (w 0xca40904479922e 0x16b42f382db08f2 0xfec15d8559122e 0x384210841d103e) (w 0x52e0a587848243 0x16ec2f38577057d 0x104c20c82b9067e 0x26c40a542bb8b5e))) (q (q (w 0x192c519813f11d6 0x52e1fd85210da2 0x1f1a15fc5bf0ee1 0xbfc17982bf0296) (w 0xaec28a8b5b19ae 0x106409085af0ebe 0x384210841d103e 0x126c58887388243)) (q (w 0xd7c3448847100e 0x1f1c16d879d0f6e 0xfec4cd875f0b7e 0xca4210841d103e) (w 0x2fcc3048b490572 0x486070812109da 0x30e20a5c5bb18c1 0xaee2dd84191106)))) (q (q (q (w 0x318215fcbf30c11 0x30e429d8a2f1292 0x2db42dd82bf0826 0x18142b2823b0b7e) (w 0xaec20c85c117e6 0x15942bd8b3085e7 0x2d2415c85dd0c0a 0x1d9a15cc0a517e6)) (q (w 0xaec15f82b905e6 0x3862de80e10242 0x338430241218f56 0x3d40d4886c8573) (w 0x180c18d84e68577 0x1fc5f0818a857f 0x6a45dd407f8346 0xbfe602879285e7))) (q (q (w 0x104e24f80f70905 0x12ea23cc4210b01 0x211228ac84b1526 0x1d9a29dc03d022a) (w 0xd2c1a34577979a 0xd2e2aa8582868f 0x20d22bdc47501dd 0x63c3218681152a)) (q (w 0xddc1d78cde8c07 0x86c4fd81228f0b 0xe4e01583928247 0x9ac5c280731065) (w 0x78c127478d8422 0x9340f5824a9067 0xe9c22d822883d7 0x15cc29080ad03f2)))))) (q (q (q (q (q (w 0xf3c66389850cce 0x19944238635081a 0x97412188010dc6 0x8a60b4883083f3) (w 0x1482125c0df053d 0x1304215424d881a 0x33521e7cbeb10be 0x10ae11582351646)) (q (w 0xdea260c4010a45 0x25bc4cc8acb1302 0x7442d78b2a8c6b 0x25d41ed86f88ccb) (w 0x2d2c2d946678c0a 0x1b6e0fb86da8df3 0x93c2a183a90725 0xe4e2aa81e30696))) (q (q (w 0x15f412985450ff9 0x2d144aa43a98b02 0x63c0808b928a87 0x18c46224555831a) (w 0x18c634e831e8b03 0xc8234ec33f173e 0x109c2c246318c62 0x136c06e844c8ffb)) (q (w 0x1cc0c640dd88ce 0x124c24b8698889b 0x1df448e87769063 0x1a0437a89ae908b) (w 0x289c2f585a49127 0x1ad424084590b16 0x2c841b5491d8de2 0x2894351495586da)))) (q (q (q (w 0x12041b88439009a 0x17cc38286b7018a 0x1361c085230d8e 0xd7c12f82631939) (w 0x1fb41af40c586c2 0xdc662f879684bf 0x10e63a681a30f39 0x1a8e3c782e30f01)) (q (w 0x1e623f6c8770ebd 0x23cc272495d98ea 0x16ec2ca85930642 0x8de11b89a691e7) (w 0x22fe0e68565117d 0x2ae211fc25b047d 0x23cc299499984e6 0x121c22a843e9337))) (q (q (w 0x8e43054455890a 0x2e40288070934f 0x26be02080b7816e 0x26c628380710169) (w 0x227a4dac7d107ed 0x276e004816b0d9e 0x120a06ac0d514b1 0xfc09c4887910e)) (q (w 0x28961288766943b 0x113c06c80d30271 0x11425e83070b7e 0x255206cc37706ea) (w 0xd1419189bd11d6 0x3d43fa4a2f82a6 0x14442954a5185c2 0xb8c4c5882294b3))))) (q (q (q (q (w 0x2a4e1a28bc69317 0x255254ac83706d5 0x15ca55cc36b0562 0x6a453e4ad3969e) (w 0x2c862a386269623 0xb1e41a82c71151 0x258a588c2e11621 0xede0998137076e)) (q (w 0x7ca4b1c0f91789 0x1484291839d0b02 0x211c12183e9015e 0x1a2440087050c66) (w 0x7ce20186810d0e 0x27c22c0c2d90ee5 0xb842c049f1868a 0x2004340836305b6))) (q (q (w 0x83401482590482 0xc7c44888f70326 0xe42014c0730642 0x148c3d287bf07f6) (w 0x200442382410dbe 0x1bca1c8c6810d12 0x8fa2c0c58d0b22 0xfaa11fc9ef0cbe)) (q (w 0x1e445e43eb810e 0x3d417082ce8cbf 0x1e433188c68f4b 0x16342eb466384b2) (w 0x297a463c9d90932 0x257247bc105196a 0x1f0c39a875b0352 0xdfe1bf842c8e6b)))) (q (q (q (w 0x1f0e286834315cd 0xfae4ad88b107d5 0x22c64a584050f91 0x17b63c485ed0fa9) (w 0x1ef23c4c54714e9 0x3e424247d58be6 0x232a573c49b12bb 0x140304b318062)) (q (w 0xfd43488b3a80c3 0xf441fb4b3b8fce 0x29dc42f4b4587f2 0x107442d8bad0a56) (w 0x135626a87569697 0x1e725a7c0d50015 0x5ba567c75f159e 0x28720b7c1a3036a))) (q (q (w 0x244a17cc2f9097a 0xdec27f896b087a 0x2d6e2828a54887b 0x24e44ce84691481) (w 0x2eee0798a4888d3 0x2c2c5aa8a29057d 0x29042328b4903fa 0x181430485bf0572)) (q (w 0x15641398583141a 0xafe18d8b9a8573 0xc6c12783ed09cd 0xd2c4cc839303c6) (w 0x28c51f41e384e6 0xe4e0b48a6e8697 0xa7a1f6c0f31395 0x18c32989998566)))))))) (q (q (q (q (q (q (q (w 0x283c3678a311453 0x28a2537c91502d2 0x28a627284e70d9e 0xfb2585c1d11619) (w 0x2d6a1f6c2e30932 0x1eac09084bd096e 0x12de63c83031872 0x276c1e380631461)) (q (w 0x2d262568b46961b 0x220c49c88e31339 0x24e627f8b4891c7 0xcec50186f906d1) (w 0x2cd458585689407 0x16cc5108606966b 0x253410d46f98df2 0x253600380050ca6))) (q (q (w 0x288600381691462 0x28c1c783c107f1 0x2d260b58c9687f3 0x18c4ba867f064d) (w 0x13fc27284e70db2 0xb2c40b4b5582da 0x125c2a786a08597 0x148c2ba845b09ea)) (q (w 0x1b443568401167a 0x278435d445b8dda 0x149c1fd85730abe 0x153e63c8c3909fe) (w 0x1214241814306fd 0x1ce41c180f7132a 0x29ec26183cb0776 0x1f1c2a7849112d6)))) (q (q (q (w 0x1d34340864308b6 0x30e4194834506c2 0x1f646308c3318f2 0x1afc35683e108f6) (w 0x10f21bfc5d10dda 0xe0e27f860b0a7a 0x1f1c2008ad31679 0xdfc59585ad0706)) (q (w 0x11ec63c8c390fae 0x29021bfc6ed0da2 0x182c30485630b5a 0xf8423d8c791872) (w 0x100c616871c887b 0x13b4290845b87f6 0xf442be454f8ab2 0x16b42ff8a41146e))) (q (q (w 0x156424887bb17d2 0x15cc22d85228ae7 0x30e428d854f087a 0x1b441f0847b18f2) (w 0x10a465f443d8ab2 0xfec211896b0b7a 0x149a211cc3918f2 0x1f1c27f84230bc6)) (q (w 0x74c0f6837f087a 0x1ab40c38c791872 0x26242d6838286ff 0x13b459e87d68707) (w 0x1c72211c609149e 0x100c2ab858504fe 0x2cf429087d707f6 0x10a627688830bfa))))) (q (q (q (q (w 0x157c2b289c90fad 0x1f1c21184290c16 0x31e461c83430706 0x1bb4368847b18c2) (w 0x1ce42488cda8847 0x155c3e389870a3e 0x19941c184ed1106 0xdfc19f8a450b5e)) (q (w 0x318463c8c390846 0x147a1bfc6d108f6 0x10a627684238932 0x30e44c486090f8e) (w 0x11a43eb443d98f2 0x147c22dc40109da 0x31e461c84990a46 0x1f6c36883e108f6))) (q (q (w 0x182c23485488a9f 0x10f42a787c709fe 0xf8423d8c791872 0x16d2234c7db0da2) (w 0xf8461c82c1197a 0x15266308c79067e 0xe740338049147d 0x4fc06083e90206)) (q (w 0x1ec5d580af015a 0xfec217871d13da 0x267422284650a4e 0x181429e891312ea) (w 0x11ec63c8c3909fe 0x10b4240404987c2 0x27cc040808507c6 0x148c28f83fd188a)))) (q (q (q (w 0x1243e389bb0932 0x1a1c32186330a92 0xd141b0874d0d02 0x1ab46308c790652) (w 0xdfc3ed86d10d7e 0x1f0c4f240498fb2 0x7443e385b509fe 0x12421e84690a9e)) (q (w 0x31e461c837f0fb6 0x12636883e118c2 0x312a033c4990a45 0x62040c5750a8e) (w 0x2f2462540af810e 0x93c0f380988183 0x1ec38e82790b96 0x2043eb80c100e6))) (q (q (w 0xb8c3bc80af0ece 0x12434583630fb6 0x1b2c46186c70e0a 0x15141c085388103) (w 0x9e42e585830f9a 0x100420187d70e3a 0x1adc36a808107f6 0x126405787670d8e)) (q (w 0x1f643ed82e30ef2 0x206024868b06c6 0x148c28f845b0879 0x31e461c84990102) (w 0xd8419483e108f6 0x206024868b0fb6 0x204060cbe70f8d 0x30e43ed82ed0e72)))))) (q (q (q (q (q (w 0x124345836318f2 0xdfe2de87cc8103 0x297c32386a91792 0x1f5c3fe871c87c7) (w 0x2d221f4c25b04b2 0x162c500442d8012 0x4fc3af82ed134a 0xb5c08e87391472)) (q (w 0xcec3ce8329022a 0x17043ed8c6118f2 0x11162e687b70fb2 0xda22dc0a10339) (w 0x18b432e820f0446 0x6340a186150c32 0x1a0434386430c66 0xd8448280fd01ee))) (q (q (w 0x24438e8259165a 0x1e74194830d00e6 0x7b41a2874d0676 0x31e419f834303a6) (w 0x320a01bc00d18c2 0xe241bd8ac108ca 0x3de431803d0066 0x104c51c858b1349)) (q (w 0xbb41af86810d6e 0x1d7c01b80f70e72 0xb6418c8a3f08b6 0xcec3ce8329088a) (w 0x1edc3b385c10fb6 0x2c0f285cd0432 0xd0c0e98c39085a 0x318463c833f0fb2)))) (q (q (q (w 0x68c0b4875e806f 0xcec3ce8c3902de 0x318463c83450e9a 0x964217871c81ef) (w 0x1d7c23280810a4e 0x13fc5aa84e51226 0xf0c3d587c7033a 0x24c404c8b8905ae)) (q (w 0xdc002816d09d2 0x172c3db821901ee 0xcec3ce83430b9a 0x10b43b385c10fb6) (w 0xde61c8c7918c2 0x2062e6821905a5 0x2661bb84411581 0x13b427f8a910f8d))) (q (q (w 0xd0c040803682df 0x30e4630816d18f2 0x5a422d8a3e8103 0x104c241875f01e2) (w 0x1edc51c89710b16 0x1ce43ec8c611872 0x20400585cd041f 0x1a0434286b70ff2)) (q (w 0xbdc39c81b506be 0x30e4216803705b6 0x74c19d879d0652 0xd143a6833f0686) (w 0x17043ed8c6118f2 0x20614b810a806f 0xc6418b82d5147d 0x204005811505b2))))) (q (q (q (q (w 0x942085c1df05ee 0x42c10b816d1712 0x77c61c82f70102 0xcfc1a181d3006e) (w 0x2062e68c6118f2 0x5a445185cb16e9 0x120c20980f10ebe 0x162c34086b70902)) (q (w 0x28e417689a506be 0x17343db80810e72 0x1e741948c3901ee 0x1f6c6308c790676) (w 0xde01b87d90b82 0x1eac0908a5517a9 0xdfa040c4ff0a4e 0x12443dd80810702))) (q (q (w 0x160424184870fb6 0x1edc61580f90b22 0x1a0435b81291872 0xdc3bc82e106be) (w 0x1f641a2874d036a 0x31e419d879d0652 0x3de2df808198c2 0x151c3e38b470fad)) (q (w 0x175447c81dd0922 0x18542c68657134a 0x50449580150132 0x3d40c7813f0286) (w 0xe4c3af87a505e6 0x1f6c0b78449053e 0x30e411d808101ee 0xcfc1a181d303da)))) (q (q (q (w 0x1fe434086730c86 0x1de4170835f0d0a 0xd143a681b5006e 0xcec3ce83290fb2) (w 0x1f1a040cc6118f2 0x5bc252810b8a52 0xcec3ce83291872 0x77e2488c7918c2)) (q (w 0x1eea111c4ff0a51 0x77c3ed82230b7e 0x31e40948c390922 0x3d4537875e83bf) (w 0x5bc4d2858d1256 0x2040ef80f70fb6 0xca461c82e1036a 0xd143a6833b0f3a))) (q (q (w 0xdc3bc8c7918c2 0x2c7400540818fb2 0x288448a8a0f0d9e 0x7645b840f782d2) (w 0x19cc08288230f6e 0xd7c2c686811256 0x1d3419481a3134a 0xdc3bc82e3068a)) (q (w 0x31e419d879d0fb2 0x6f41df416f98c2 0x30e427684ff0f8e 0x1d3419d879d0652) (w 0x77e63c8c61068a 0x1d9c0b780f70ebd 0xb8c0ef833f1872 0xcec3ce80370ef2))))))) (q (q (q (q (q (q (w 0x65a0b7cc6118f2 0x26942c6892b01e2 0xb8c61c81690652 0x1e743ec80370ef2) (w 0xb4e6308c790676 0x262060c1bd0181 0x1a442b48939057e 0x12c43028527139a)) (q (w 0x1940bc42d58686 0x188c5c9862101ce 0x147c1cf8c450c6e 0x1edc16a87c7100e) (w 0x40407d81050bb2 0x24ac32087f9108e 0x1a0c34286890ebe 0x16742c685a10b3e))) (q (q (w 0x3044d2835f05a6 0x1f6c17181df02de 0xcec3ce83291872 0x74c0f683450e9a) (w 0x318463c833f0686 0x20439c80370ef2 0xe0451e40658fb2 0x30661c87ab113e)) (q (w 0x1c450d841b1705 0x1040608b5b0ad2 0x99c15f871d158e 0x1a2c35b836104a6) (w 0xd1419486d10d8e 0xd0c0e9833b0f3a 0x16fc3db8037067e 0x3184040873900ca)))) (q (q (q (w 0x3063eb8c3918f2 0x10449880711705 0x1c743d58a5504e2 0x261426084ed07f6) (w 0x1f5c060851f0a46 0x6f419f834303a6 0xcec3ce83450e9a 0x318404087390b7e)) (q (w 0x16f43e68c3918f2 0x17fc15c40c180ca 0x12dc453857f07c2 0x30e4060855904e6) (w 0x318419f834303a6 0x31e403280810e72 0x4fc0b487ec8183 0x276c3e68a310702))) (q (q (w 0xf843db82190b7a 0x1de461c84b70b7e 0x6f41a18065006e 0xcec3ce83450e9a) (w 0x1ce40608c6118f2 0x30bc03f40e78102 0x102c62286510aaa 0x211c07b85230ebe)) (q (w 0x13b427984f50c86 0x2ee432786810d12 0x1d9c07387d704b6 0xca461c81bd0182) (w 0x1d3419d879d067e 0x1de463c8c61068a 0x1e465140c1806e 0x130c29440e784b2))))) (q (q (q (q (w 0x19406087c709fe 0x20439c8c791872 0x3061c089c680cb 0x16d41bb88e316b1) (w 0x3043db82d50b7e 0x1de4630833f07c2 0x149c0408739006e 0x31e427f80650922)) (q (w 0xb8c59040c19872 0x15a450d82670fb6 0x2a2420884170fae 0x149c1fd80c10f56) (w 0x1e741a18c3909fe 0x1de46308c790676 0x1c740328491006e 0x1a6420485208183))) (q (q (w 0x190c4238555188a 0x12841af86810d12 0xf8a07dc2e30946 0x99c3eb84b70806) (w 0x16fc3db8105106a 0x3043e380fb0fb6 0xcec3ce83290e3a 0x31e463083450e9a)) (q (w 0x20439c80370ef2 0x15642c140c180ca 0x98420388308203 0x4061fd81010fae) (w 0x311409082610fad 0xb74080852107c6 0x190c34086c706be 0x125c0828a5f106a)))) (q (q (q (w 0x1e7419485bf0f6e 0xcfc1a181d30676 0x31e463083450e9a 0x19424880370ef2) (w 0xe1c0f4416f8f8e 0xdec1fd87ab0fae 0x14841e583fd080e 0x4fc62286990132)) (q (w 0x190c423818d0aaa 0xd7c3db86810d12 0xb8c24c84a30942 0x30e43e3816f0fb6) (w 0x1d3419d879d0652 0x124401b8779068a 0xd0c0e9827100ca 0xf3c6308c79067e))) (q (q (w 0x5be040873918f2 0x1edc3eb81051985 0x14d427f85c903c6 0xcec3ce83291872) (w 0x31e419f834303a6 0x1c7463080370ef2 0x5e60b780c10f9a 0x3ec0efc5bd0fb5)) (q (w 0x3043e681790f8e 0x1e74194816f0e3a 0x31841a2874d0676 0x19401b877918f2) (w 0x16f42e48c6c8183 0x1364247416f80ca 0x1f4448b897502f3 0x43404c89b50b6a)))))) (q (q (q (q (q (w 0x1392086c8630b9e 0x15a41608a1b01b2 0x43418381210bce 0x85c4318a4d02de) (w 0x1eac0fd81ff0636 0xd0c0e9833b1872 0x1ce401b8c79067e 0x318403284910102)) (q (w 0x28ac0698c3081b3 0xafc2728ac7089e 0x82c2f382c10b5a 0x7fc183804104e2) (w 0xd0c0e98c390b7e 0x1ce401b8c79067e 0x318403284910102 0x1cc06c807b0e3a))) (q (q (w 0x89c59e40d38182 0x3004471410d8802 0x211c0ff810d0fae 0x1edc34386891186) (w 0x126425184a106be 0x1f3406987db05c6 0x1e741948c1f1872 0x19401b87790676)) (q (w 0x1ec38e827107c2 0x74c060807301b2 0x318463c833f0686 0x1ec38e82711066) (w 0xcfc1a181d301b2 0x3040398c6118f2 0x285c55f84e481a7 0x104420b831b12ea)))) (q (q (q (w 0x1ec3d58a8903f6 0x13fc29383cf0e3a 0x30403980d30f8e 0xcfc1a181d31872) (w 0x1244040873918f2 0x296a060cc6100ca 0x324a069c19d1612 0x5a456380d3013e)) (q (w 0xdc61c80c10ebe 0x30663080810e72 0x1f1c069c3cf0e39 0x3663a681bd0372) (w 0x18bc0b985a1055d 0x18cc3ed818d015a 0x1a1434385bd0c86 0xb1c16487cd0d02))) (q (q (w 0x39c1b088a9120a 0x1d7c12c8b2d00f2 0xf3c07b83fb0e3a 0x1d3419484ff0a4e) (w 0x1d9c01b877903da 0x19424880d90182 0xd0c0e980810e72 0xd1419d879d067e)) (q (w 0x30e463c87d918c2 0x3ee03c80fa815b 0x1f5c5d089470ed1 0x1484126807307f6) (w 0x13b44418237033a 0x1d7c0b48a6f0226 0x1d9c3a6825901f6 0x1f1c24c87b70182))))) (q (q (q (q (w 0xd7c3448847015a 0x36401b877905c6 0xd14040873900ca 0xcec3ce83291872) (w 0x20fa07dcc6118f2 0x24329410d82d2 0x24b20b7c0ef1176 0x276c36788630fa2)) (q (w 0x122c1dc41738132 0x2cc10082050272 0x220c4eb852107f6 0x28a402a8b1d09da) (w 0xa7c518865313f6 0x30404c816f02e6 0x2b43e384990f6e 0xb8c1af8689108e))) (q (q (w 0x124406c80370ef2 0xca461c834500ca 0x1c74020833b0f3a 0xcfc1a181d301f6) (w 0x20439c8c6118f2 0x1c440c85208133 0x1eac1e584f50406 0x1cc04380f10ca2)) (q (w 0x6340c5807f0016 0x1d3409f816b02da 0x3043b380370ef2 0xd1419d879d01b2) (w 0xd0c0e980411872 0x1ce46308c79067e 0x4343af80990102 0x190c42380fb0e3a)))) (q (q (q (w 0xd7c3db86810d12 0xb8c24c84a30942 0x1f1c01b87790652 0x1ce403280d9015a) (w 0xd1419d879d0102 0x1c661c8c7918c2 0x5ac193407f9326 0x285a04cc0ef1176)) (q (w 0xde428185ad17d2 0xc1c09b40fb86ee 0x1eac043860282df 0xf2c5ad875f0d1a) (w 0xca4441837b01ee 0x124c24b87670ef2 0x5bc07887c70f6e 0x1fc10c80fb0132))) (q (q (w 0x30405680710fb6 0x194248879d01b2 0x74c01b80810e72 0xcec1a2833f0686) (w 0xde61c8c7918c2 0x3ec01b80450199 0x124403887db060e 0x74c040873900ca)) (q (w 0x31841a2833f0686 0x25c201bcc3918f2 0x26542c586450ff2 0x1ce451c82ed1402) (w 0x5a43af813f0fb2 0x1163db8c3918c2 0x1f6c02282f10dc9 0x18c40f385cd0b82)))))))))) (q (q (q (q (q (w 0x5b40b5800b03a2 0x30e463080370642 0x79417b82d880cb 0xbe44414071822a) (w 0x182c2d980cf0a0a 0x1c40e98ac51052 0x2c0af831f022a 0x1c6190816d02d6)) (q (w 0x17042e680450fb5 0xdc03280710642 0x19661c8c7918c2 0x1c6095817706bd) (w 0x29cc2e6834b1951 0xc8c56282310436 0x16cc00282971872 0x31e401b8c610522))) (q (q (w 0x1fc2e6804480ff 0x1162e080650fb6 0x10f203fc5c100fd 0x1d9c2ce8b410d9a) (w 0x8d43eb8b051012 0xdc6308c7912e6 0x4ea040c55f0fb6 0x74c01e853b11fe)) (q (w 0x1fe42e587cd0102 0x1fc18e8115052e 0x17042d98a850f6e 0xa4461c804505b6) (w 0x31e401b8c6100ca 0x310449381368103 0x1f6c04086c9087a 0xa4401b82db0b82)))) (q (q (q (w 0x1edc022811500ca 0x31e461c8c61150a 0x1c7401c80b28103 0x94c054807307f6) (w 0x1b241b1818d0a46 0x1d9a04cc6850c8a 0x72c0198bf503ce 0x63411281f700e6)) (q (w 0x1a2c325836306be 0x1b441be80fd007e 0x10f4240898f1106 0x16742c585a10c12) (w 0x1fe435c85d70bb2 0x1f6c2d983df0132 0xdc3ec8c791872 0x2042e08115000a))) (q (q (w 0x4fc02282910f8e 0x2a143db806500fe 0x20663c8c3918c2 0x1f5c3e682670ae1) (w 0x1c744ce8a890b96 0x167433f89270fb6 0xe0c1e7853d0abe 0x20427f860b1312)) (q (w 0xa4401b8c791872 0x2060228c6100ca 0x1d9c3f4807911b9 0x1f5c3e68b0504ce) (w 0x1a444ce8a890b96 0x19fc3ed871d07f6 0xe0c1e789cd0a4e 0x30e427f860b1312))))) (q (w 0x1141ac803718f2 0x194630807f063a 0x31fa022c0810922 0x20402287c70932) (w 0x5a43af85cd0f6e 0x31840328c3900fe 0x8b 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,220453289410566),(12,130868618266211813188427790),(13,846849518089030855946956030024),(20,296757464606210636260001365648712919154713),(27,1982653),(33,954875282531164297),(34,1089971724197830688),(35,557138306461838824963996549264),(36,1069653337164744531511286693919),(38,18943588268311194510422012578471608343),(39,708186330525489717430808944659),(41,76472675504789025985822864),(48,1035945575932190859),(50,1089971727083511840),(51,12987052816778589241376),(56,53174799136369103457312189370161373206),(68,120407194738827),(73,96217939001489),(85,3288653839),(87,130869134851607621483626527),(88,7674561687278006141064),(91,62871669684270893469147272),(94,68010047157495888950247560),(98,117277610963797497126060049),(102,65289816507438526236926088),(103,134700644655253),(105,139103321661456),(106,103366643605651),(107,98416425255046),(110,121510397894811),(112,9335174030109896728768),(115,255035295351214087018631127057),(117,9335043392731394293913),(118,954879131560116373),(121,710654055225011279457386168352),(128,41375791491348802251622099963307524145),(133,14765719648),(134,986406528444784793),(136,864776900026572833),(140,1085481322938507406),(141,8080642281020750913695),(144,9335174030109896605774),(145,529893349359176874090021732504),(146,121510599188622),(165,2039994),(166,27202970889757340920266758),(167,87421711753363),(168,66497856869826268782346380),(172,1094495670428213395),(173,58035339135439730027274273),(188,66801232180508277322858646),(189,121508115734677),(229,222104838832168),(237,11806461178465904492561),(239,1892472),(245,8486322025807343861928),(248,1020139065046356348182167224352),(249,53337240920210338663359914222584733710),(252,279803767248294670625837031438),(263,62480652985203157051705157333801705528),(265,8892118868581690892434),(272,34155733468823776454246414),(273,139103322202328),(276,1139534415481233567),(283,15906611389),(286,1085484072322023622),(287,279794095952418220234122723353),(290,299601136580997818180438376462),(292,788223404620783751),(293,1089987120515678387),(303,19647258430245742634549270),(304,1842034374364004401),(306,123624471480745503006031904),(309,842269349196734606),(322,1085481323140030609),(341,7626493056676983223126425174900808),(345,139102986346675),(346,76473708761179823500034248),(347,1008911879848984609),(349,2398324453952576544793),(351,8080525187430506422427),(353,1080969473349263407),(357,279794095989347741577211330592),(375,1581239),(378,139103321989277),(383,9150512907648506642489),(385,139104932995265),(389,9150454358654328406168),(409,37478951172067865624117276),(419,869287097596584081),(422,139101174341777),(427,76169411027718040785748122),(434,1139516821147631786),(440,8043645194137707954209),(441,216059672625224),(454,1040449725315760270),(456,29323807576204119516135075625984650225979369013280),(458,569518312424582741825109966982),(466,1139544312226996437),(468,596758433233301089616807788576),(474,1085491220087177392),(475,8154379716068944035988),(487,139103321661585),(489,14832722075),(491,111611974123661),(495,130302598029450),(500,71335183601373204927881263),(501,23879015370789649801011222),(502,42041297796421577016290080999682072602),(503,66196621656182437952249999),(504,1117019163707097185),(508,8080642292017880490119),(514,8265069165717538734161),(522,116562259992721),(529,12987052816778924843040),(530,123709286916241),(531,132505379938449),(532,12987503189936136970272),(533,626472922447491476327232839853),(539,1085487920612253835),(540,105563585519647),(547,1094495670428688586),(550,1288108110657085466),(554,846853145309220564801958363154),(557,932332544376094855),(558,931043344219167655751412285492),(560,28110329535413350150782982),(568,1013427026764472460),(572,1085497266461343889),(596,136903762043084),(597,119311441690777),(598,123709622509772),(599,76473487328187847724949713),(602,3481903),(603,1121529364296704078),(604,136905372737756),(605,132506252443801),(606,136903761952921),(607,139104932864208),(608,12987016787981637378080),(610,708168201471382084932696539167),(612,1117015867454570648),(613,74961702841851407526166680),(614,120409141239967),(617,3579078225696647274521),(618,7600770210677578539041),(623,8080624277618901082254),(628,8929210537655118815371),(636,37480131907821365445066780),(644,9335147007962980720844),(645,711654513233231905),(647,136904298856605),(650,132506251927705),(652,1135030815786868892),(658,2454451367624149555046293497446417),(662,123158188458017),(663,990912328639299723),(665,9150684072474041794738),(670,8929291605748087439565),(671,128106460790951),(673,842274847291981996),(677,7896026202252887867535),(680,9298280541963484004524),(681,1085494517279621265),(688,42041784819369028507202486142413168672),(693,1135039611141693582),(695,213864339881990),(699,792726452680319022),(701,995394484165582994),(708,1116998272919207993),(711,96217938993287),(728,1139545409590984885),(729,9335169527061367193780),(731,132506721845329),(732,9150688559029829476539),(752,8080601744224648511622),(754,616568194240501072015941640328),(756,12987016787981636984849),(758,138553901662310),(759,19647258394225192691089440),(763,37783396393906147640672288),(765,9335043388333347782801),(775,76473561182720885484126380),(776,213856219643910),(777,8486466158039661658246),(779,216057524879400),(781,213308745809960),(782,34456525915544702910005266),(783,222652312666118),(784,224851335921670),(785,224853617901608),(786,3449143),(787,34155991687204313848217632),(788,3514655),(789,3547439),(792,846779546229653676),(794,1094498419274899601),(796,3449113),(797,3514649),(798,3547417),(799,14206428078128464511811598),(801,3383583),(804,9150593972441799458873),(805,3547423),(806,3187015),(807,29319845722916825407553568),(808,213310893555784),(809,9334894772295564476554),(810,542278793642921171429886263318),(813,3350823),(815,14508844000472858901004305),(816,255041945181199821217651351566),(817,19647110815764054913835025),(819,626471413208872015734471573711),(820,3186995),(822,1819518576525467666),(823,307044495029234019142147137554),(824,3318087),(825,3383607),(826,139104395731117),(829,3547447),(830,14314966168712985772061),(837,3547457),(838,222656742391880),(839,10588822942266880737311),(840,15906513073),(841,1824024375511933004),(842,220457719136328),(843,76171477306276165937881288),(844,224306009833544),(845,11806208973589243494429),(846,9334894773945100517548),(849,9150449853946866901047),(850,34156139369251542462447686),(852,3481935),(853,10588994084000590200861),(856,3187027),(859,3383639),(860,3449175),(862,3514711),(865,9335156004714324574362),(866,119859653853248),(873,1008911880251736097),(875,3449191),(876,990912328303599755),(877,33853797224871843798065196),(879,11142297321521979711530),(880,1950094376806252576),(883,7933018787184429416584),(884,34456525915544701768908806),(885,990912328505090187),(889,4464634531228745654297),(891,36574286124867380446691360),(892,5132063721132078088643744392986760),(895,36573289955642605348159528),(896,86441553801710807428620317),(897,74962293182698311858643142),(898,3383631),(902,139104328556725),(914,702645109115854879),(917,119859250921496),(920,963870386016215063),(922,1008911880251703329),(936,9150404801458388541468),(946,14832836817),(948,126447528566823),(952,963870386419859479),(961,9150593984536695742522),(962,517519691585255102223878340744),(964,299615645461932316529529192465),(966,3793243927188003799253202512371734),(970,1094480267869478976),(985,1117015867252736089),(986,8486466127797655748697),(988,9150666047630171045977),(989,123159664853081),(993,1139534414541709485),(1002,123159932829755),(1008,138553096011792),(1010,113813010628689),(1011,113813011112078),(1013,4316911943906366947368),(1015,9150621011627119288416),(1016,3088695),(1017,1292568831210160160),(1018,19647110820264355939139598),(1019,103366643826715),(1020,3449209),(1021,299615645461891771489036132384),(1023,1292599621294161976),(1024,3383599),(1025,3088671),(1026,36574286124865180886564896),(1028,13872496542763753201752),(1029,279803768576604364068803043350),(1030,73148314112430563477078228),(1031,8855148803293056737310),(1032,977397681265098894),(1033,96723215973969593341706272),(1034,1589837196700614712),(1035,11806425149669892284448),(1037,114363101405199),(1038,113810125037703),(1039,1008911880251637793),(1040,1094477525801844870),(1041,11437526296992653131814),(1042,10551974489564368805902),(1043,869296994879168658),(1044,139104596893867),(1045,220455571390504),(1046,8154325639884241059904),(1047,123709823869082),(1050,19647258394216945615552526),(1051,106115288629401),(1052,842267148361449518),(1053,8302021239699354034383),(1054,118208171548814),(1055,118208171557017),(1056,113811198828698),(1057,76473708761179823164465352),(1058,931005871429744064899861381174),(1059,3514721),(1060,2892097),(1061,132506252288153),(1062,139101174472872),(1063,29319845682366284873023505),(1064,83566574952471),(1065,102814874558598),(1066,162183602864200),(1067,3099395317540793450536),(1068,1013431426891784399),(1069,139103322177743),(1070,139103322103961),(1071,139103322218696),(1072,139102986444973),(1073,1139531116141191322),(1074,123709286916303),(1075,123709823770777),(1076,1445722008624758840),(1077,2629943),(1078,19647073926779507122053142),(1079,2810167),(1080,195611453197918226425913270294),(1081,9335065931624279081170),(1082,2810143),(1083,26599578080272879938953242),(1084,3088727),(1085,2547999),(1086,12953493680),(1087,1292563332980850710),(1088,599229175598801197092744413318),(1089,139103053766856),(1090,9150593984536427307062),(1091,29319698144469983294652438),(1092,869293696008708268),(1093,113812004135051),(1094,106114953125934),(1095,932341891634380959),(1096,102815008776326),(1097,1020135437826175646525613670425),(1098,96217939001483),(1099,1094495670428459155),(1100,102815008759955),(1101,123159664599129),(1102,986391133402873998),(1103,986403780940742794),(1104,842269348257251467),(1106,1085473625686343855),(1107,9335137990317962666160),(1109,986375739971551366),(1110,2892111),(1111,1139543211977187537),(1112,1080987069696835665),(1113,4868228962808583673061341435002906),(1114,26599578080260235488075790),(1115,1786042),(1116,990912328639307915),(1117,116560246309013),(1118,14508844000472858901004302),(1119,9335169526511208628397),(1120,626472622282310604104041676952),(1122,1116994424628682904),(1123,7626953570371634246551086041587743),(1124,8929070911221921120426),(1125,981898531508961418),(1126,8043712770123626700938),(1127,8707908161061572706400),(1128,1135039612819210412),(1129,34155069322960886986653713),(1130,1116998273120780461),(1131,118210050777247),(1132,94018915745931),(1133,7084382987553988771984),(1135,986391685037899935),(1136,7933045819780329840790),(1138,113808983597127),(1139,1761394),(1140,933974),(1141,102816753819802),(1142,73146948904731627220058258),(1143,6899884019970032746639),(1144,842270998531358858),(1145,1103515514066919578),(1146,1918659564040838266886),(1147,26297162157928485549760526),(1148,13872496542762679066649),(1149,102816283836477),(1150,113810124955694),(1152,105561236906039),(1153,136352327213111),(1155,120407194837134),(1156,1085495067505336495),(1157,4464580488031405129753),(1158,69520097636387947350704262),(1159,96720965453179301778620448),(1160,124526259304315772796862496),(1162,990912328639144095),(1163,132505379938511),(1164,13872496542762075086873),(1165,11806461178466844147744),(1166,123323051700608133906350132),(1167,7084261359569871495198),(1168,1139531116342493384),(1169,120410348970131),(1170,76473708765673524972314762),(1172,1445686270402904086),(1173,19647258430258388293386262),(1175,6936818040514165293194),(1176,8929210537655454359691),(1177,139104060407989),(1178,842269349196808334),(1179,788221204657979531),(1181,96768432914478),(1182,1103514963975757970),(1183,1085481323139809415),(1184,1103514961828012178),(1185,42041298039091981039655947453574930446),(1186,87421443301514),(1187,1085497268072218825),(1188,986391134678106271),(1189,1080977169931051089),(1190,626470806790391138532568809607),(1191,87420772081742),(1192,186372858675272),(1193,1085491220020134095),(1194,106115490021547),(1195,1139544860908855483),(1196,102816283836459),(1197,10551893420373096783894),(1198,12617969311017995788313),(1199,1094495120404332698),(1200,123709890977992),(1201,279800745413397015364444094489),(1202,1085485721589465289),(1203,9150670557827942711496),(1204,134704738697416),(1205,136904298930380),(1206,995414828620832910),(1207,123709823770769),(1208,13872496542762007986201),(1209,9335169527061702738093),(1210,1139544862251253964),(1211,132506252378321),(1212,87421510361227),(1213,1117016417008984216),(1214,869297544030929050),(1215,12953518253),(1216,15101296841),(1217,9335147007962980688079),(1218,12987016787981636993041),(1219,12986944727638752886809),(1220,1139544861244612796),(1221,36572404367797585294180384),(1222,4316799350066922192914),(1223,26599578134303431016529942),(1224,29319808829440772280672285),(1225,1761400),(1227,120960977551387),(1228,9335142493365351112850),(1229,614091709809727995138641641626),(1230,990912328639299788),(1231,16926990841650492131688462),(1232,11806479192865420607517),(1233,75264118755188602257924300),(1234,36574286084320138514333728),(1235,1139531664621674637),(1236,986391685037965471),(1237,29319698144468883111936022),(1238,123709622419609),(1239,515044718053547166446818369681),(1240,42041318321500980376427421922447442058),(1241,123158187483167),(1243,1292563883072307222),(1244,29319698112917294823981078),(1246,139101174431901),(1247,114363102478471),(1248,132505111371945),(1249,1085491219147604103),(1250,972864940955304071),(1253,10551929453568162258970),(1255,37481017459623294560436276),(1256,702645114417717281),(1257,9335174031209676808397),(1258,34457706651298202730954770),(1259,986403780672577675),(1260,11437373169657520209951),(1261,986401580642582675),(1262,1697892797673570336),(1263,36573843362462369485094944),(1265,1139544312227045589),(1267,869297544366366874),(1268,98416962257043),(1269,1139544861982859464),(1270,10551893412126692425745),(1271,96718234826095207838384153),(1272,1139513522008613021),(1273,123623216985036756825120782),(1274,109412078436487),(1275,1292595222710714416),(1276,123708816728209),(1277,95669055742095),(1278,596758433233301074223644999712),(1279,120960977158227),(1281,626470808598221604499569901743),(1282,1139531116543705242),(1283,1139544860908806301),(1284,12618009843415447429145),(1285,792729753094414482),(1286,1139544862318362829),(1287,990912328102273183),(1288,849303339624973870246088081440),(1289,87421443252359),(1290,132504104689837),(1292,136902151110809),(1294,65289410679054060817121415),(1295,132506990485680),(1296,626470807971005281646364844167),(1297,1441249191900151840),(1298,93469629595694),(1299,846853145309220565352855535686),(1302,986391685037965469),(1303,1139516821147476125),(1304,8929066404872709161106),(1305,29319845686869884500394006),(1306,8965964399368870273158),(1308,117657945710681),(1309,1842000838185549863),(1311,73148092724472930144239754),(1313,37481017459623292949594152),(1315,3579060207452397232153),(1316,10551785325185745502233),(1317,130306826453197),(1318,986402131404865678),(1319,1139544862318100653),(1320,19647073926776208520060942),(1321,113810125045905),(1323,113809252556943),(1324,139103322112157),(1326,1008927827197239452),(1327,10551929453568162258958),(1328,990912328639078547),(1329,1094495119531794579),(1330,1117015867454570701),(1331,851282596369686674),(1332,1094477525197996179),(1333,9335147000265996673211),(1334,106114684625049),(1336,1139543212782157992),(1338,34155991763778151360233489),(1339,119861331747017),(1340,7121285482350571135129),(1342,16926990841650492131713038),(1343,1139544311153000629),(1344,8892375600151817486536),(1345,1523827),(1347,1121520016837714127),(1349,1990776),(1350,97318457401482),(1351,102266796220470),(1353,1139513521471742109),(1354,106115489955993),(1355,986403780672577695),(1356,102816485294234),(1357,986394433816969373),(1358,792729753027223687),(1359,932356186829086859),(1360,981904030141407378),(1361,8486322025257252274310),(1362,120960977551507),(1363,102815008792718),(1364,936862535235526815),(1365,123709823811729),(1366,1094478076094881962),(1367,106114214731921),(1368,106115490029721),(1369,1094478076094660755),(1370,109413622153383),(1371,108202698242195238399959087),(1372,106115490013355),(1373,103366643761299),(1374,10551947455322220896270),(1375,136355885244596),(1377,9335169526511208620205),(1379,8929066404873044705419),(1380,67707557569739948162424879),(1381,1094495670428672206),(1382,9335038892980191862924),(1383,864778000343892001),(1384,1085473625619234989),(1386,1117027412594925752),(1387,1139531115805270173),(1388,4807475835878983643132220512919574),(1389,1089992620221554834),(1390,8486511180284925698087),(1391,1139531116342124698),(1392,9335146996416699236506),(1393,123709555335325),(1394,1040445877024710791),(1395,12618009843414642122777),(1396,139103322177693),(1397,1139542660073611445),(1398,927828394320977935),(1399,12617969311018801094687),(1400,6789163014883785252999),(1401,12987070831177165439005),(1402,26296202859679909463449614),(1403,12322934001327489499150),(1404,827016490278240978391219650574),(1405,120407194804371),(1406,9335137974922652278937),(1407,96217938935951),(1408,8965964399368870363290),(1409,6936818041062713081990),(1411,133055739748507),(1412,842260551761551502),(1413,9335142475223409205418),(1414,4908885404088118135224657530699930),(1415,788217356300238983),(1416,2398324455051618361358),(1417,8264857502583775559738),(1418,102815948431406),(1419,136353804386393),(1420,83571004678233),(1421,103366643671179),(1423,98967926169768),(1425,1139547611231781052),(1426,7600878270131204579382),(1427,1135044011469701289),(1428,106115422945461),(1429,1139544862250991788),(1431,103366643671197),(1432,8043712753078981705863),(1433,1892466),(1434,76473487395751187111698614),(1435,96768768532615),(1436,132503232192558),(1437,9334984857483191132302),(1439,102266997956777),(1441,1139516821147680944),(1442,113813212414094),(1443,1085491220020134100),(1445,139104395993295),(1446,990912328639144093),(1447,846779544417419398),(1448,1499222),(1449,9150404799260976144438),(1451,932332544308953226),(1454,981898531710288010),(1455,100949106403997718168330257),(1456,6936818041062713122950),(1457,123709756252314),(1458,123709488234700),(1459,2398328957001978265617),(1460,120406858768467),(1461,74960522106096258035064984),(1462,8486466158037782855851),(1463,7084252339176946802713),(1465,9150598488137800417432),(1466,126457662332999),(1467,8892317050058059686095),(1468,1085481323139948679),(1469,96217938968721),(1470,7637740269920173834383),(1471,136354877808745),(1472,76471937635017831065223308),(1474,96720965439677298989531168),(1475,1139543211641364653),(1477,1139540463198101692),(1478,2064570),(1479,9150548930945954291766),(1480,13872496542763753201720),(1481,1841989291971141638),(1482,990912328102273181),(1483,69520134529876093897367686),(1484,73146727512274246242238635),(1485,8080516174183870578843),(1486,8486430102296889712670),(1487,1139513522210095258),(1489,846779546028318867),(1490,8486430115490425069607),(1491,9335137981520594567344),(1492,702645114417979425),(1493,10551893412126692392977),(1494,139103322202320),(1495,9150620988537844391975),(1496,34456636623030741790441478),(1497,11437373169657520111647),(1498,11437787536558037327910),(1499,87421510344839),(1500,11806425149670160719904),(1501,2821343736203372702493222153671967717221154841),(1502,8043483056850581823504),(1503,126456051392551),(1504,1013431426757140633),(1505,106115489980561),(1506,279794095952431733781381193750),(1509,93469830922286),(1510,792729753027199111),(1511,810745251451207825),(1512,1085484072322023559),(1515,1013428677441200273),(1516,123705595469969),(1517,96768768655375),(1518,8486515704233438339277),(1519,11437733493362508881970),(1521,5131915129334377353029298560565280),(1522,123158188507169),(1525,123709823328401),(1526,1139547611231649980),(1527,136904298856652),(1528,1121520017106133149),(1530,1823983689688825871),(1531,1139544311153205436),(1533,132506252443793),(1534,14508844018487257410486286),(1535,1139543212715114672),(1537,2064602),(1538,9150512902143969075257),(1539,136345952133207),(1540,96718529974000387191210001),(1541,128105521250476),(1542,100063678832697),(1543,932341891634348167),(1544,100061396852759),(1545,96768433111086),(1546,8265069192107898028065),(1547,11806208971389213605905),(1548,26296202859679909463449626),(1549,123154966519841),(1550,113256207884305),(1551,1982589),(1552,842268248410013742),(1553,15237406969485557424159),(1554,810744151738237070),(1555,86443951896472381909368863),(1556,10552357313124948500494),(1557,26296534923593984359268377),(1562,9335137985368885264541),(1563,35365286342613526883942406),(1564,1982682),(1565,9150404794861318774800),(1566,792356585258722879859044245536),(1567,7084234306634415071249),(1569,65289410679062857111486612),(1570,1837521980522823709),(1571,2039922),(1572,79169199677487),(1574,11843201539279130247199),(1575,9334894772295430373530),(1576,240186664156269352916145717279),(1577,981871590655615111),(1578,85772108046369),(1579,9798991883),(1580,105563586494497),(1581,113643491624268673533354039),(1582,1094478076094881946),(1584,1982650),(1585,8486430081957669707854),(1586,106111194562672),(1587,1139544862251032757),(1588,79171347030045),(1589,1523837),(1591,10551974491763392094230),(1592,9335147007960497430700),(1593,106115422855313),(1595,864778000343957537),(1596,2064626),(1597,105563720744993),(1598,34155991763778151293124625),(1600,8855473083357954695207),(1602,119859250855952),(1603,716157012946329734),(1604,13873032473868390686808),(1605,123709018439833),(1606,123709756219537),(1607,106114751733806),(1608,106114617516185),(1610,16926990787607296603275286),(1612,95662813470735),(1613,8154397743114857177230),(1615,11806425149670160793647),(1616,139100771573917),(1618,8486322008206566809616),(1619,8965959888621007880326),(1620,1085463728806281351),(1621,106115422740637),(1622,842270997188419627),(1623,279798327561762279809043578897),(1624,105563586043937),(1625,255032272593907155633241767953),(1627,12618036865013211848726),(1628,72846340893923491622494343),(1629,34230825868731988208249214549339930655),(1632,87421241925678),(1634,1445699466153213966),(1636,66196437044629261627080842),(1637,1400667868462891030),(1639,132503030800430),(1640,255041944258723001544604901393),(1641,8486466158038588162219),(1646,708166386717913395039578611738),(1648,76473450488742895968469198),(1649,79170139054095),(1650,2040026)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574029,get4 s2574029 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574029 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c0b685cd1101 0x30e40328297008a 0x1d32022c03718c2 0x68c27f882f02be) (w 0x114266875f1366 0x31e461c82ef0f3a 0x2032022c03718c2 0x14a45d6846f095e)) (q (w 0x16245dd87da80cb 0x194304407f8e72 0x19661c8c79006e 0x2066308b3518f1) (w 0x1eec1708071130d 0x1b1c04084b70e72 0x190c1f086390d02 0x272c4ce87db0c8a))) (q (q (w 0x24f429e83ed020a 0x4fc02287790f6e 0x57c3a681a302d6 0x182c61c81690ebe) (w 0x31e401b860918c2 0x382040c0650f8e 0x2ddc24740998952 0x1ce42a281170b06)) (q (w 0x1de461c88f90baa 0x123a054c38f008a 0x634078807309be 0x2a2056c13f0316) (w 0x190c3fc86811446 0x1d340d180ad0c8a 0x16740b4875f02be 0x1f1c63c80370c12)))) (q (q (q (w 0x5b4005838f00ca 0x20461c8c6102d6 0x2a6022877905c6 0x12ac0798a490e71) (w 0x1f6c17180a90922 0x1143bc8c790132 0x1d340d1813f06b2 0x31840b4875f02be)) (q (w 0x1fa04cc0811872 0x31e424884b30956 0x4fc1ac80450ef2 0x1d7c0af874d0346) (w 0x20461c8c6102d2 0x1ce408b8a1c80ff 0x1f6c2da88f9057a 0x3c450e40a98b3a))) (q (q (w 0x192c524818b0e72 0x16d405482bd0dfa 0x11041bd807f0b7e 0x1143bc809919c2) (w 0x5ac0b6800b027e 0x5a43af874d0346 0xdc30480cf0c16 0x318461c815f18f2)) (q (w 0x2cd404080650f8e 0x31e401b860b008a 0x27dc4f6407f98c2 0xb8c4c9409984ce) (w 0x23c05a825317c6 0x1eac20080990e3a 0x158c3eb863107f2 0x20403f856707b6))))) (q (q (q (q (w 0xf7c4a080650f8e 0x31e430586090abe 0x4fc0228779006e 0x68c0b5816d0016) (w 0x5a43af815f0e9a 0x2cd2032cc3918c2 0x141463080450ada 0x1fe63c8c3900ca)) (q (w 0xee2040c091127d 0x147c3db84910716 0x1d9c05786d10092 0xec129857904f2) (w 0x151455b87b68093 0x147c24883b9091e 0x191432186d70d8e 0x9c3e6818d0ece))) (q (q (w 0x154c039808f0056 0x2043d580491362 0x1fc3eb8a4f084e 0x1143bc80370076) (w 0x5ac0b6800b027e 0x1d7c0af874d0346 0x14142768c6102d2 0x1f1c58385031106)) (q (w 0x31e42fe8c3909fe 0x8f459a403b80ca 0x1c7442787ab0712 0x2c09f80450076) (w 0x1d340d1816b02da 0x31840b4875f02be 0x140c441850509da 0x19427f87c709ba)))) (q (q (q (w 0x238201dcc791872 0x41439c87b70716 0x1263bc80f101ea 0xfc37c85e50271) (w 0x1244303848f0f76 0x1f6c17185d480ff 0x1eac20087d70aae 0x9c1dc8c9b0a8a)) (q (w 0x16743bc807f0042 0xdc01d8607019e 0x19143fc8a3307f6 0x190c363851f0922) (w 0x220c58380490316 0x5ac0b6800b0a0a 0x1d340d1813f008a 0x31840b4875f02be))) (q (q (w 0x19427f87c709da 0x1eea010cc791872 0xbc1c58025026a 0x1b1c28f84910042) (w 0x33c024818b0c86 0x2c1c3e3803b0c0e 0x13b4282888309fe 0x1d3400581a300ca)) (q (w 0x5a40af816d0ebe 0x31e461c813f02d6 0x86022803718c2 0x25cc04782791361) (w 0x14142df8323129a 0x100c3eb871d000a 0x11463083fb0802 0x31e427f87c7006e)))))) (q (q (q (q (q (w 0x30e40038a3f0f56 0x237a012c0050042 0x29f2017ca210236 0x208c39c88130156) (w 0x12243ed8a1d05c6 0x23b414688bb0b7e 0x220c50287790642 0x28fc017875f113e)) (q (w 0x1140108005000e 0x19ec3458c61006e 0x6f401285210da2 0x141c3a684ff0f8e) (w 0x12342768c3918f2 0x30e40108a3f113e 0x181a012c007000a 0x24fc1908b351282))) (q (q (w 0x220c00385050077 0xb6c373873880cb 0x76412c866314a2 0x17243b3871d0f9a) (w 0x7c05180270122 0xbc3af806500e6 0x84022877918c2 0x1f1c0de8505006e)) (q (w 0x31e4283874d09fe 0xeda017c0251872 0xb6c39c83251176 0x2ff45b38a51041a) (w 0x1d7c38e810504b2 0x9c05080910ece 0xdc63080730146 0x13fc3e381bd0a0a)))) (q (q (q (w 0x30e463c85070e9a 0x9401787b70076 0x1143bc8c61000e 0x141401b8021140a) (w 0x9661c8c791106 0x2fd40e5821f125d 0x41412d81d9117a 0x16f43af87d70f9a)) (q (w 0x1f6c58484bd01c2 0xb7c16e82e30e72 0xd64022877905c2 0x6f428280370042) (w 0x141c3a684ff0f8e 0x2c05d87b718f2 0x9461c8c611262 0x231c0ef402f8ece))) (q (q (w 0x76433987f90f9a 0xd8c62886810d0a 0x1f1c0de80450ef2 0x31e4283874d09fe) (w 0xee3b387d91872 0x26c43eb856508f1 0x105401d825304b6 0x1d7c0828b670e3a)) (q (w 0x8450280450ef2 0x1edc63c8505006e 0x1d9c61c8c611262 0x3540ce402f805e) (w 0x94c08087da8077 0x147c29083630932 0x19cc19688470d02 0x6f44ec892b0cf2))))) (q (q (q (q (w 0x310c39c4065820a 0x74c03282db05c2 0xa340688293024a 0xbc5b08ba30642) (w 0x24c4005803b0ebe 0x1de401b8c610f6e 0x220c2768021008a 0x141c3a684ff0f8e)) (q (w 0xbe0128c3918f2 0xe1c3f3881102f1 0x2d3a01dc883140a 0xbc01d87e7078a) (w 0x220c01b802118c2 0xbe0128c791872 0x1f5c073832d03f1 0x26c11e871d0ebe))) (q (q (w 0x8450283c50116 0x13fc3e381bd006e 0x30e463c85070e9a 0x1de40ec802f00e6) (w 0x2494191403b808a 0x17243e6803b0b7e 0x845028c610ece 0x30e44418387006e)) (q (w 0x2c4439c403b98f2 0x2c3af828d07de 0xec56380a50642 0x1de401b8c611872) (w 0x1cc0128021008a 0xedc39c403b805e 0x34457a8b1105b6 0x294190875f051a)))) (q (q (q (w 0x141401b8c6116c2 0x1d3427f87c7037a 0x1cc61c8c790a0e 0x8fc09b873880cb) (w 0x16f42ee87cd03b2 0x287c2d987d70bb6 0x8c441480d10526 0x3541068a8d0436)) (q (w 0x220c01b83230642 0x1d3427f87c7037a 0x1943b38c790a0e 0x30e463089310016) (w 0x94017803b0f6e 0xbe02287790042 0xee56385e10641 0x84012802f13b6))) (q (q (w 0x30e46308037008a 0xdc010832080cb 0x2c6428f407f98c2 0x19e43af8847021a) (w 0x13b41228823010e 0x1d3427f87c7037a 0x83414687ab0a0e 0x17243e681d90646)) (q (w 0x2c2828b0d09d2 0x1d9c032807f18f2 0x84012802f0076 0x1de461c8c61006e) (w 0x2c342748993008a 0xbc01d80650016 0x31e461c8505004a 0x84022803718c2))))))) (q (q (q (q (q (q (w 0xc8406f8998804b 0x30e4010802509ca 0x11401b8c6118f2 0x964aa88c88043) (w 0x255c01282bd06d5 0x1e74022803718f2 0x123a017cc610042 0x319416d820f075a)) (q (w 0x2bf413b8583166e 0x307c59a856d114a 0xfec010879d006e 0x191435c87f91466) (w 0x190c363851f0922 0x220c58380490316 0x5ac0b6800b0a0a 0x1d7c0d2813f008a))) (q (q (w 0x141c3a68c6102d2 0xbc27f87c709da 0x252a01dcc791872 0x9dc12382751676) (w 0xd94318803b1406 0x1374010879d006e 0x220c58380491466 0x5ac0b6800b0a0a)) (q (w 0x1d7c0d284ed008a 0x13fc3e38c6102d2 0x31e401785070e9a 0x307201dc13f1872) (w 0x2d0c143871d137e 0xec4a082b118ce 0x1240d28a3307f6 0x2c1c26e875f0016)))) (q (q (q (w 0x4fc0b5816902da 0x843ce804518c2 0x1f1c441850509da 0xbc283874d09fe) (w 0xbe0e88c3918f2 0xdc01788eb06d5 0x9463080210f3a 0x318402280210f3a)) (q (w 0x28e42414021806e 0xdc412f40258f6e 0x147a017c7590f2e 0x226c443403789da) (w 0x8201dc7b70f8e 0x129c29940458b8e 0x2e3401085a90886 0x2bc40054049916e))) (q (q (w 0xb8c3ce884d00cb 0x27aa03fcb8d05b6 0xdec1ed8933157e 0x14a44c0804910e6) (w 0x1265c688b709fe 0x14a402489d312d5 0x22dc5c6802109fe 0x2462dd80208093)) (q (w 0x16a422185c50a65 0x26645b8b8d0042 0x1e7439c8a6d1099 0x109c38e81c50382) (w 0xf6c5c6860912ea 0x164c4ce40a98d22 0xdec45b80210832 0x33439c40ad87b6))))) (q (q (q (q (w 0x21843ce88d50386 0x2be45b8b8d159a 0x1bd405ac4351845 0xb6c20a85d7133a) (w 0x26cc0d783670e3a 0x15a411c80af0ebe 0x16742d585ff015a 0x17143db84990152)) (q (w 0x1a441bd83af0766 0x1de445b802107b6 0x2a65c687db0f8e 0x1ce4056c3010199) (w 0x26cc0d5884d069e 0x2672057c7c7171a 0x2ea43798415086a 0xd3c05688b70e72))) (q (q (w 0xecc1d78b8d109a 0xfa43b340ad86f6 0x94c24180f116f6 0x1adc4ce835d086a) (w 0x1bf437a84150d16 0xb8c0e285d70e3a 0x2bc3af80ad0f3a 0xec42e287b70932)) (q (w 0x841bd83af0766 0x24cc3e38779116e 0x18142ce860b0652 0x213418440ad971a) (w 0x3c409a81370082 0x175c37a86b70906 0x2b5c0b380ef00fe 0x1bcc39c88b7171a)))) (q (q (q (w 0x213203fc7db0ef2 0x1d7c4d980af0082 0x1f1c24c8b8d00fe 0x1f6c3bc86f30e72) (w 0xc040b3806480ff 0x1e743af884d069e 0x1fc38e81c5035e 0x131c21a86f30e72)) (q (w 0x138455284e70f6e 0x2b41ba83d1088e 0x24cc30586050b3a 0x22dc5c680210152) (w 0x1fe3ed87c70ef2 0x284c054c0890015 0x24404c807e815b 0x2b203fc049008a))) (q (q (w 0x2be45b80ad95f6 0x6ec38e81b70e72 0x1fa060c1a50ebe 0x2e34060874d0a0e) (w 0x1fe02487c7116e 0x336140830106cd 0x25fc05c81310309 0x3340e9827b0472)) (q (w 0xd3c30586090b56 0x22dc5c685070042 0x1a452983c6819b 0x104058806980da) (w 0x2b5c2fd80eb03a6 0x3344d9875f02aa 0x141c01081590a36 0x22dc5c680c10e9a)))))) (q (q (q (q (q (w 0x14c09781968083 0xd3c4de886102aa 0x7140d7879d0ebe 0x1d3428380410e3a) (w 0x10645b8b8d0182 0x18245f682bd0615 0x70c3ce834f137a 0x1d3428380410e72)) (q (w 0x22dc5c680210182 0x1045d687c68083 0x1145c688b700fe 0x14e1a28a2c8083) (w 0x146c65889f117c9 0x34c39c406d8082 0x1d7c0d481ad00ff 0x1fa058c04113e2))) (q (q (w 0x2c43a681b50372 0x1b603687c70f3a 0x255403fc27715d5 0xdb4190805f151a) (w 0x104036833b06ca 0x18c45e1850a80bf 0x8ac0af816905f6 0xdb4190831f12aa)) (q (w 0x5a4049406d86d6 0x67c0d9875f0e3a 0x1d340e983010e72 0xce419b83351806) (w 0xcdc19a888906de 0x5a404488f08163 0x67c0d9875f0e3a 0x1d340e983010e72)))) (q (q (q (w 0xcdc19a805f1806 0x662060c0410672 0x3360b4832711de 0xa0438e81a10ebe) (w 0x17c601874d03a6 0x2c4060836f0082 0x17c19a83370672 0x17c601806d0082)) (q (w 0x6943e3406d8082 0x2a058c75f0e9a 0x16c060c0271246 0x241c0cb89fb014a) (w 0x1d7c5b189b281a3 0x57c1a0832701a2 0x1b402f8c030082 0x1ce4056871c81a3))) (q (q (w 0x68c0da81b90ebe 0x300c3ce80d10e9a 0x482056c06d00be 0xde428440d18606) (w 0x36645c852e81a7 0x1e12070c1d10a85 0x8cc21540e78766 0x3de0d584d281d7)) (q (w 0xa2038c1b500e1 0x6c41f640299352 0x4061ee8ad881f7 0x32ba086c07d03e5) (w 0x6ec0864115835a 0x1040568320821b 0x45c0af8438822f 0x2b460189a90ebe))))) (q (q (q (q (w 0x106020805f00da 0x1e412c87f30319 0x1b62e287b680bf 0x2b602080211396) (w 0xd7c08bc2e31515 0x2b408dc6430d02 0x1f743a687790662 0x10402280210f3a)) (q (w 0x300c5c6815f027e 0x49656a85288243 0x7742a6880b0709 0x10fc06582d10a6e) (w 0x196c36e86b30c9a 0x311434686950ca2 0xe6c28f84f508ae 0xdac23785b8825f))) (q (q (w 0x1fac2eb4131824a 0x255418f41378906 0x14ca0b3c1d1066e 0x10d44b8816f8b3a) (w 0x20dc0b9c0250e72 0x11ec01082db02ce 0x820b3c7db020a 0x5ce3ed847b02e6)) (q (w 0x124424c81250f8d 0x124424c810a824b 0x42e21a84db15de 0x1f1a092c1250fb5) (w 0x14cc0928af30262 0x2443ed81670216 0x1ae436387dd0e9a 0x2b432286430ff2)))) (q (q (q (w 0x57c09f80410042 0x11ec5c681211806 0x175c00a8c36815b 0x42e0258bb313b2) (w 0x190c0a6804b14bd 0xd7c4958681018e 0x32b45fe4121820a 0x18c5264125906a)) (q (w 0x21c3d5832711e2 0x2e34020812500e6 0x1de408280ad1806 0x1f6a092c23b008a) (w 0xd7c3e682e30aa2 0x190c31f868103b2 0x10dc3d5895b010e 0x23c4194820d045a))) (q (q (w 0x2e340208321064e 0x1de408280ad1806 0x1f5c129823b008a 0x4963ce812504b6) (w 0x1ae4241843509d5 0x29b451c41318c8a 0x1f3409885bd0fb6 0x11ec0c7863f03b2)) (q (w 0x29343d54131820a 0x74c1408131010e 0xcd4106805b00c6 0xc8419388f1066e) (w 0x300c5c68041024a 0x8ec0228779015a 0x4c62e187cc824b 0x1e4010863f03b2)))))))) (q (q (q (q (q (q (q (w 0x1de408281250e3a 0x2e344ac8041008a 0x4960228779015a 0x46e010811b031d) (w 0x1a0437486431395 0x1d3417189a11256 0xa842dd833d0fb6 0x41418680210b0e)) (q (w 0x45c09041678652 0x300c267830d0042 0x414194811b00ee 0x1de405683210082) (w 0x1f5a08bcb8d008a 0x94c13387db164e 0x1a041af836105c6 0x5c408b89cb0c86))) (q (q (w 0x1d40b3835703a6 0x8b43ce811b00ee 0x2b41908329064e 0x1143bc8105171a) (w 0x8203bc7dd0082 0x23cc2cd41178b86 0x23c1388bcc8237 0x8408d844b0016)) (q (w 0x2e3419382171806 0x272c17186aa811f 0x16ec3a681430fb6 0x23c0e9833d02ce) (w 0x46c225800b001a 0x1dc38e81170a62 0x300c02080210f3a 0x85c190822d0fba)))) (q (q (q (w 0x1143bc80ad064e 0x1de0928767171a 0x23da047c8891539 0x2f32090c38100f6) (w 0x23c38e41678146 0x2c0b387ab0242 0x1f3408d84350896 0x300c02080210a62)) (q (w 0xcd444481d3042e 0x2b41938321045a 0x1d9c5c680450ef2 0x842e18077024a) (w 0x2c3a03bc02100da 0x294060408f821e 0x300c0b48199032e 0x1d7c0b488f1171a))) (q (q (w 0x23646018b8d00ee 0x1dc3af8169064e 0x1de203bcb8d1806 0x14cc21a848301f2) (w 0x127c23d80450042 0x1a042ce86b70fb6 0x127c3ce835f134a 0xca402087390fb6)) (q (w 0xc8419d80450b12 0x2b601085bb00ee 0xa9c23180bf0cdd 0xb9c48c812b059a) (w 0x19ec31e849f01f2 0x30635b86f50d7e 0x1eac1c081310041 0x304242837d119a))))) (q (q (q (q (w 0x161c2dd87db093e 0xc3403b85f50082 0x1de407c802102ca 0x2b439c804502d2) (w 0x1fe42dd8172815b 0xd7c34086850d6e 0xc7c3ce832905c2 0x1dc020802106ca)) (q (w 0x1ce4022877901f2 0x1f1c4bb80b8824b 0x261c3eb871d006a 0x16a44f78c09025a) (w 0x14cc345863d108e 0x13443ce86fd0df6 0x945a18173086a 0x231424f82e70182))) (q (q (w 0x8bc1188b230fb6 0x49418d8a8d0436 0x17d402080210b0e 0x1d9c186847b00ee) (w 0x1143bc80f9015a 0x2ca012c1650e72 0x1c5c01a87bd12ee 0x4b403889870fae)) (q (w 0x18f442389ef1812 0x175c37e86fb0d16 0xa4299859d0b52 0x2d0c241879d086a) (w 0x231424f82e70182 0x8bc1188b230fb6 0x161c18d8a8d0436 0x11ec2fa80410042)))) (q (q (q (w 0x3e40568767061a 0x59439c80450ef2 0x9403b89f10e92 0x7642e187be8053) (w 0xd7c3408673059e 0xc7c3ce832905c2 0x84012802906ca 0x2b43b380770082)) (q (w 0x1ce4022877901f2 0xc9c10a8122804b 0x1dc02280250ca6 0x48a012c0ad08f6) (w 0x5a44d483270686 0x1dc02280ad004a 0x170c3e2402588f6 0x20b424c86548053))) (q (q (w 0x66201ac4cf0f42 0x112c66440ad93f6 0x85c047800b0212 0x840b48327019a) (w 0x37430440b3804a 0x13bc37b859d0a66 0x1dc02080210e9a 0x1f6c022877905c6)) (q (w 0x65c2c788908173 0x9410b8945004a 0xcfc04f8c24819b 0xc9c18f88910686) (w 0x16dc3eb410980ee 0x316c26085230a8a 0x1a1434487f9108e 0x48e171849906be)))))) (q (q (q (q (q (w 0x253a066c0cd0211 0x9646048391021a 0x126405c87490e2e 0x1dc4f8847b0082) (w 0x1d9c02287790252 0x33419088911426 0x2e605987db004a 0x182c4d6817b008d)) (q (w 0x235405c87c70f86 0x18c40e6804506b2 0x33419088911426 0x1dc0108b23004a) (w 0x11c1b6879c808f 0x83406686310462 0xd0c18d80ac808f 0x11e0668077008e))) (q (q (w 0x1e742e187690bdd 0x8ac31883290676 0x1dc020802104a6 0x3343b380450ef2) (w 0x74434e40b9841a 0x2e4023410980ee 0x2692023c0cd0212 0x2e62488aa102de)) (q (w 0x1eac09187c7017a 0xb8c0cd80a1003e 0x10401085bb0fb6 0x424022877908f6) (w 0x1dc1b2879d02c2 0x43c18f83290166 0x33402383271122 0x2e4010410d804a)))) (q (q (q (w 0x14ca05cc7db0082 0x4e407780cf08d6 0xa24171803d0172 0x16ec08687db11b6) (w 0xca41a1810f1426 0xc7c0b088910f3a 0x424023832706ca 0x940598779019a)) (q (w 0x1dc022802113e2 0xdc3e3402588f6 0xde45b89890c12 0x4e424885d70b3a) (w 0x11e087800701de 0x2b5c0c0806907ad 0x11c034c1550a0e 0xf1a023c1cd116e))) (q (q (w 0x4ec41780a114ca 0x5542838ad7032a 0x1fe4423804706aa 0x8041b186850d12) (w 0x141ac88b704a6 0x11e0e687db021e 0x1c74059c4030a45 0x2343e3889b0f56)) (q (w 0x654423882f0142 0xd7c0aa85070d12 0xd6445b832906aa 0x1a2046c1cd021e) (w 0x211c0594069839a 0x302405086890f56 0x26bc1d5871d0066 0x2eb43e38a65098e))))) (q (q (q (q (w 0x1d9c0e687db021e 0x2bc40fe88b70b1e 0xebc26340b38922 0x10409a80b30092) (w 0x43c022877900ee 0x23403480ef0132 0x22dc03b8041008e 0x1f6c1718099000e)) (q (w 0x2b32023c0450ef2 0x4cc0778507134e 0x1a60878007116e 0x1a41a980ef0265) (w 0x1dc023830903a6 0x43c003835908f6 0x11e02280250132 0x28343e389850fad))) (q (q (w 0x220c2eb859d13d6 0x211c34287f9116e 0x88c44d40698d12 0x1f5a046c8b70922) (w 0xd8c3b382670426 0xdec2b380691812 0xe401e871d03a6 0x1040238023007e)) (q (w 0x1de41718099000e 0x943ed808d008a 0xd7a011c07708f6 0x284c194871d00d2) (w 0x220c01085ab0c1a 0x2b943d54039916e 0xf63fd85610f9a 0x1d9c5bd828b1415)))) (q (q (q (w 0x139c5d687c7007a 0x1f5c01c83db07aa 0x104441837b141a 0x43c0038359116e) (w 0x73c022877905c6 0x87403b80210b56 0x4c201cc00503a2 0x23450884810702)) (q (w 0x1b6a01ec02108f6 0x12042ec832f0702 0x1adc3fc835f06c6 0x1b4436386c90d16) (w 0xf411b8037008f 0x1eac1e38ad70e9a 0x22dc2b4856d16f2 0x74423d808d000a))) (q (q (w 0xdd401085ab0542 0x11c28f4037872e 0x13b427f874d0f8e 0x181c30287ab06a2) (w 0xa8445b856d16f2 0xf61cb80210b56 0x1c42023c4ff1301 0x1a6c133876716f6)) (q (w 0x1b443458363102e 0xf1c56b874d0982 0x1d9a034c8b70f56 0xd8c40b8253111e) (w 0x2e6346866c8167 0x148c061845f079a 0x208c16785d70a3e 0x1a2433987f9108e))))))) (q (q (q (q (q (q (w 0x75405986810d0a 0x1a405083890066 0xf43eb80470f8e 0xdd41cb803f006e) (w 0x87429984350072 0x23401181d10b56 0x843ed809905c6 0x1de423d80770082)) (q (w 0x1401288b7008a 0x8e01085bb021e 0x1a2c3358c171055 0xcbc19586fd051e) (w 0x1d344b889a5065a 0x14cc06581550b3a 0x1c7421a82cd09ca 0x7c455584830ce6))) (q (q (w 0x842c384ff1422 0x3e445b80770082 0x1143bc873905c2 0x24458b80990fb6) (w 0xce23d8023004a 0x139403881550e99 0x10d4276868b0c7a 0x25c437986f70dfa)) (q (w 0xde17080f9116e 0x19ec1af830f0599 0x120c35f80c10d16 0xdc2ce8533086a) (w 0x1f6c58b80330f8e 0x1ce407c82e10122 0x10401085870046 0x1de423d80770bea)))) (q (q (q (w 0x215a011c045004a 0xa941e6845f073e 0x147c2eb85d903de 0x1b1c37a82cf059a) (w 0x120c35f86b70cf6 0x126428d847b0076 0x15bc30d4033844a 0x330438e40378016)) (q (w 0x65201cc26304ae 0x1d340ae8ad700ba 0xee45b832d0016 0x1a2c1af803306c5) (w 0x126417184830d7e 0xf3422f89ce8067 0x175c28f85230732 0x1adc3fc88470902))) (q (q (w 0x126434086850d12 0x89401c8036807b 0x161c01e835f06c6 0x315c31040378042) (w 0x148c1cc83cd0d32 0x1adc42384810a3e 0x269434086890b46 0x41c01b803b06be)) (q (w 0x112c01980f101fe 0x22dc2fa8021086a 0x139201bc49905c6 0x1bdc27680d91156) (w 0x126401b85330b3a 0x11ec03b80410042 0x1f6c1718023116e 0x8e02280250ef2))))) (q (q (q (q (w 0x1dc01bc0491759 0x28442414039916e 0xf601c87c68077 0x842dd80250046) (w 0xe7c05f80b88047 0x176409582cd08be 0x2443ed82e70de6 0x1bd428f8523079a)) (q (w 0x1adc31e867b0d8e 0x3e40208a090d7e 0xfe24d80450ef2 0x2b9c1ce80bf13a9) (w 0x1adc096812b059a 0x1bf437a863d0cf6 0x1bdc2eb83cd08ae 0x14cc173859d100a))) (q (q (w 0x10401085870fb6 0x3e445b84cf08f6 0x10d424d80450ef2 0x94010803f0b76) (w 0x1f5c2a38c7c807f 0x213464882830ece 0x1f5a023c36b06de 0x218433a84ed0a4a)) (q (w 0x1f3402382db106e 0x2443ed84990b86 0xfc39c80af0e3a 0x1e7403b80410042) (w 0x1f1a011c0250046 0x9445b8023006e 0x18041b5402380ee 0x167440282db09ca)))) (q (q (q (w 0x1adc57784350a66 0x26e4291813f0d8e 0xfec04887db0932 0x1dc23d80410042) (w 0x8c3af8105116e 0xe43e380450ef2 0x1c743c487d6804b 0x213412982810506)) (q (w 0x242a01bc36b06de 0x1f5c01fc1d90a8e 0xc044e087670e72 0x1f6c2e187cd167e) (w 0x1c72023c0210b76 0x151c0e98a75069a 0x1f6c01b87d70e1a 0x842e187cd0b76))) (q (q (w 0x126426836d04a6 0xa1c3b38cb30e39 0xdb4129804904ee 0x126401b8047109a) (w 0x170c2dd87cd0fb6 0x1f1c01281050042 0x1143bc875f0072 0x9601180770082)) (q (w 0x18c42d5827718cd 0xd941b6822b12aa 0x1dc01080250676 0xde24c86f6804b) (w 0xf201cc7db0f8e 0x41402084350066 0x1143bc80230ebe 0x2672019c0250f3a)))))) (q (q (q (q (q (w 0x138429383d110ca 0x22dc248889b09fe 0x11ec01985330b52 0xf601080770ba2) (w 0x12c00b82a511e9 0x121411281ef0192 0x297c16782cd15de 0x19ec35b83631396)) (q (w 0x1bf437a868b0c96 0x167401e89a50bae 0x174417180330a66 0x1e7423d80410042) (w 0x8c3af8105004a 0x8454580450ef2 0xf604887da8067 0x263c345813f121d))) (q (q (w 0x11e57781050d7e 0xfac57c8bb90f29 0x1262e183e1010e 0x1243b38bcf057d) (w 0xf441948343056a 0x292c490860b0776 0x191c35485c30a0a 0x4fc0c586430d02)) (q (w 0x1e7c469871280d3 0x1d9c15f825306c2 0x1aa434080690092 0x4fc0c586470c86) (w 0x292c30583290776 0x24841e882b50a0a 0x92464c40498b86 0x234c1c0870f1286)))) (q (q (q (w 0x1dec3bb81d30016 0xc6c15a8049020a 0x182c1dd83d10686 0xdec2828a4b1242) (w 0x5b409f85c30ba2 0x151c467404982d6 0xd8c2ea82530a8a 0x108c3cc87c50c92)) (q (w 0x190c3fc86810d8e 0x13fc3bc89cb0c8a 0xdd44ce84ed0bfa 0x9402080450092) (w 0x16a42d5859d07c2 0x23cc09f85c300ee 0xf42e8847b0a66 0x8c3af80330042))) (q (q (w 0x1a648f87528093 0xd7c1d182a50db5 0x1fe434085d50bae 0x1914321825504b6) (w 0x21c4ad87f515ea 0x41401a4071820a 0x212421140358eda 0x1d543ad835f011b)) (q (w 0x2be0828cb68133 0x211c21187750f8a 0x2ce34086890d6e 0x264059835f0069) (w 0x170c47d84ed0ba2 0x17d402080450042 0xf401980250046 0x13fc23d80dd086a))))) (q (q (q (q (w 0xd602484d900ee 0x2661c085c30eed 0x41435b80b38902 0x126421186550d8e) (w 0x8401a864900d2 0x940118041008a 0x13b421a803d0ba2 0x1dc27f847b01ba)) (q (w 0x1bfa01ac04909b2 0x1c41af8225055a 0x21c40eb80870fea 0x4144ad86430d02) (w 0x2fe0858a5e8173 0x1adc325867b0dea 0x30e241898f0d7e 0x121c32c838103b9))) (q (q (w 0x1adc30f81c71766 0x1a0406386e90ce6 0xc84194835f1256 0x272c0258085027e) (w 0x414186895b14be 0x2e442a81dc818f 0xe040f7837b0796 0x2ecc2438363003a)) (q (w 0x190c31286b90d02 0x125408280c70c8a 0x161c3ce8047093a 0xf401980250082) (w 0x840248443086a 0xf444cb88b2803b 0x2d4c2938b4717d6 0x2e623d8491110a)))) (q (q (q (w 0x174405c8a110901 0x743b6837b0132 0x8c03b8041008a 0x110c21a803d004a) (w 0x7601a80210092 0x1040108a110165 0x12421a803d00ee 0x94022876d006a)) (q (w 0xd8c23f8cc48133 0x1dec133811500f6 0x149c5a3870f07f6 0x12444428b53079e) (w 0x104022876d0132 0x1744012847b00ee 0x840248443007a 0x164c4ba407b806a))) (q (q (w 0xd402480770042 0xa200ec01d06ea 0x192c06340298702 0x1e6401484870d7e) (w 0x1042c3801d168e 0x110c21a8033004a 0x41401a80210092 0xf424c849100f6)) (q (w 0x161c03d81050186 0xcc18680410042 0x1d7c0248435007a 0x11401e8c0d0046) (w 0x149a00ec0250f3a 0x26b2014c9531306 0x30409f872d10c6 0x4142fa8aef131e))))))))) (q (q (q (q (q (q (q (w 0x16a443940358922 0xa401a84350a66 0x104010858709fe 0xcc186847b00ee) (w 0x1143b6803d0ba2 0xd6012801d0f26 0x175c2e982e5025d 0x190c3fc86250d8e)) (q (w 0x272c43b800d0c8a 0x16743a2813f0016 0x14cc5a684e501b2 0x11ec0208587086a) (w 0x1db408284cf0ba2 0x225c01e8499008a 0x12601080250066 0x2c49f886315c1))) (q (q (w 0x17a41e280730f3e 0x192c36384e714be 0x263c35f86b7027e 0x8444b804915de) (w 0x41401980770082 0x743c980450eda 0xd43cc84990e26 0x266a03dc03d004a)) (q (w 0x272c577813f086a 0x1b44363864b0d6e 0x126403d84ed0846 0x10401080350f32) (w 0xf42e8803308f6 0xd601280450eda 0x1adc52f881b0909 0x126436886c70c96)))) (q (q (q (w 0x140c4168423082a 0x1dc2fa804109da 0x1db408284cf007a 0x9400e8793008a) (w 0x12443ff407b806a 0xf3c01489cb0b12 0x13943cc859d027e 0x8421a80490a66)) (q (w 0x174423d80770082 0x1e4c022876d007a 0x1ec01a8025003a 0x2661c483f68093) (w 0xf1420d80730016 0x218c2738ae114be 0x263c35f813f0c96 0x41403b804115de))) (q (q (w 0x225c01a80450eda 0x743c9803300f6 0xd60248021004a 0x124424c80290f31) (w 0x843c9807b006a 0x7401e802500ee 0x189c2e187ee806b 0xfec20a871904ce)) (q (w 0x1cc49f87b90132 0x1924020802114be 0x1144428499004a 0x12623d803d0ba2) (w 0x2c02486431221 0x139c5708443078a 0xd4020886309ca 0xa43248033112e))))) (q (q (q (q (w 0x9401080770922 0xf42e880450932 0x1ee29b83848093 0x1ee03d80cb090d) (w 0x1bc4334845d051e 0x72c311861b0ce2 0xd8c152832f03de 0x1fe435c868106be)) (q (w 0x1d2c3228643001a 0x272c60c8c950016 0x12409f816d02be 0xa44428649020a) (w 0x17d40208587008a 0xc34012847b00ee 0x124401a801d0ba2 0x225c01e849d0932))) (q (q (w 0x318a024c0210066 0x1eb413386270b86 0x2b2c1fd89770e2a 0x1cbc6028527079e) (w 0x127c24c80490f4e 0x10402280210922 0x7401e85d100ee 0x3cc2624049806a)) (q (w 0x2692059c1050076 0x12c2ce86e9054a 0x297c4ec80170a66 0x3cc3398485086a) (w 0x3ec0f88a110076 0x1dc02080210b0e 0x1744019830d08f6 0x2ca01dc105007a)))) (q (q (q (w 0x104022876f180a 0x7401e85d100ee 0x272a059c049006a 0x167409f85d71006) (w 0x11c21a853309ca 0xcc23d80410042 0x12401a803d0ba2 0x31143458264808f)) (q (w 0xdc37e832d0816 0x2e62eb89a5100a 0x188c37e832f0dc1 0x102c34c82ab04c2) (w 0x108c29183cd09e6 0x20242ce86668187 0x151c06186c90ff2 0x10401085870eee))) (q (q (w 0xbac174847b0bea 0x1dc01980530ea2 0xb8c022877b0ba2 0x2cc02485c3007a) (w 0x17a061c0350042 0x188c5c98767065e 0x24fc6228c3b0146 0x33600683970102)) (q (w 0x842d484430a65 0xf42e8847b00ee 0x18141ed89be819f 0x30c05c40d980ee) (w 0x1d0402480410ef6 0x2c06c859d00a6 0xd4431813f01f6 0x225c36c8077007a)))))) (q (q (q (q (q (w 0xf0402280210066 0x1b640058bd10166 0x2cc44b80cf0782 0x33206cc0210066) (w 0x17c07982a905d6 0x108c6228b9313e6 0x1d9c12c80190da2 0x24fc38780730146)) (q (w 0x1bac005800d0102 0x361cb85d1122e 0x30c4ba859d0171 0x1143a0800d0ef6) (w 0x12401a803d0082 0xcc0298021112e 0x1dc06780d906f6 0xb8c01d400d8166))) (q (q (w 0x12401a803d001a 0xf41718046801b 0x26b466e4019806a 0x138427283c1027e) (w 0xfcc09f844c8077 0x1cc44d683c110c6 0x10d4240848306fa 0x11ec50880f30076)) (q (w 0x1b644df800a8077 0xec2c489ad0782 0x643ba802910ca 0x1240598897001a) (w 0x1dc02080450042 0x174401980250046 0x3601a80cf007a 0x8426c84dd1335)))) (q (q (q (w 0x11ec2e8800d0066 0xcb433e4019807a 0x50c0ed8611018a 0x634387810301fa) (w 0x298c0398a57031e 0x1a2c32580190fce 0x1d0444184230da2 0x114010876f0eea)) (q (w 0x7401e80330082 0x141c27f84ed006a 0x2fa00cc077001a 0x263c35f864b0cf6) (w 0x1674299843515de 0x10401085870bae 0x1744019830d08f6 0xd400c82e3020a))) (q (q (w 0x5c5d8403b807a 0x272c4ec84850096 0x19ec35b835f14be 0x1bf437a868b0c96) (w 0x10401085870076 0xb8c0828033061a 0xee01e80350032 0xcb402580150dd1)) (q (w 0x297c4e58bb313b2 0x1a2c325867b06be 0x13643618532808f 0x272c039813f0fce) (w 0x11ec020802114be 0x220c00c85d10066 0x1260068077007a 0x1174147800100f5))))) (q (q (q (q (w 0x186c33886f10cd2 0xa9419781cb0c46 0x27641af836303de 0x190c31286811766) (w 0x17e17181050c8a 0x11c35f86fd0092 0xec24c849d0e96 0x17d402080210b0e)) (q (w 0x13fc00e8033061a 0xb8c03b800d0a0e 0xee01e80350032 0x1d1c21180470da1) (w 0x64171803b0f4e 0x3427684ff0a0e 0x1040108587006a 0xf4019830d00ee))) (q (q (w 0x21ac411400d803a 0xcb4153853706be 0x10d451385a50036 0x14cc32686b10dde) (w 0x1674328868d09f2 0x175c1e6845f073e 0x1bf421185230bb2 0x842c386bf0da2)) (q (w 0x11ec03b85f50082 0x1d4c00e84cf0ba2 0x9400680690eaa 0xf424c80450046) (w 0x1abc60b840e8033 0x31141b982610c46 0xad201ac4f3079a 0xe5c20587610b86)))) (q (q (q (w 0x108c29183fb006a 0x208a01ac4990ba2 0x6c07f8537131a 0x247421a839b0906) (w 0x167431185330d3e 0x1fe42ec85d703ee 0xd436386c90d6e 0x11ec03b8021065a)) (q (w 0x33c2e88033061a 0x19ec24c801d0ea6 0x1a2c1af8363044a 0x3403487550032) (w 0x1140118025007a 0x21945d640198082 0x14c39f80190eb6 0x74067800d0eae))) (q (q (w 0x36019802300ee 0xcbc00cc1ef026d 0x17c1af8363093a 0x190c35f86fd0d02) (w 0x1c040238c19192a 0x6e08282e3028e 0xa9411281ef0665 0x190c340835f06c6)) (q (w 0x41460c8c951396 0x1d3400ec3450fee 0x842c3801b006b 0xc3403b85f50082) (w 0x1143bc82e30066 0x1d7c01e80250f3a 0x10401a401b8046 0xcc18680770bea))))))) (q (q (q (q (q (q (w 0xf4012879d05c6 0x1143bc80230ebe 0xef421d84d6806b 0x19ac349828f09e2) (w 0x7bc41581cb026e 0xd7c1b1832d065e 0x1afc36086fd0d02 0x11c60c8c950c86)) (q (w 0x6c01a81470e02 0xc3402080210b0e 0x943ce82e30066 0x8c3af8105007a) (w 0x77200dc0450ef2 0x32c243838100e2 0x12542d2828f0002 0x4dc378866b0cae))) (q (q (w 0x7bc311882b0c2e 0xcbc321868106c6 0x306464a89cb065a 0x1afc0b88105005e) (w 0x617180470dfa 0x190c5d583cf0e2d 0x1874196835f0d02 0x25c424c87330f8e)) (q (w 0x1afc082898d026e 0xc3417180470dfa 0x23d201dc0210b0e 0x24ac0428049865a) (w 0x414171803b133e 0x1d9c3c68c4e8077 0x7b413182570e2e 0xb8c01980770082)))) (q (q (q (w 0x41401e80250f3a 0x1143bc80230ebe 0x297a029c00d0036 0x1a043748643010a) (w 0x724197835f1256 0x1152034c143020a 0x1ad408580c708fa 0x1a045c986430ce6)) (q (w 0x4143fa8363010a 0xb8c02386fd0d7e 0xea038c141061a 0x50c034807100a6) (w 0x161c000813f0282 0x1dc2fa80410042 0x1de41718033061a 0xf4012879d008a))) (q (q (w 0x3400d80230ebe 0x400e87488003 0xc3403b85f50082 0x943ce82e30066) (w 0x1de4011875f007a 0x6006801b008a 0xfec20f80670f8d 0xc9c0318652803b)) (q (w 0xdf400e83f300ee 0x1c5c5c986b508aa 0x41411d8b670106 0x1b4435f80010f56) (w 0xf4171801b008e 0x943ce80450ef2 0x161c0208033061a 0xd40a0813f0042))))) (q (q (q (q (w 0x1cc011800d0ebe 0x34c5ae837a803b 0x1a643e382730796 0x126424e824f1726) (w 0x42c0ea8015092a 0xd7c34086731766 0x24d419481d3042e 0x1d9c1908b9f064e)) (q (w 0x1eac03b8073003a 0xd402386fd0002 0x1143bc803d05c6 0x343af80250f3a) (w 0x104019830d0046 0x5609f80210b0e 0x12741af832f026d 0x190c02f80530d02))) (q (q (w 0x5452f87f515ea 0x41403b85f5027e 0x11c37e86bf0002 0x1de401e82e3006a) (w 0x1d7c012879d008a 0x104019830d0046 0xd8a00ac0210b0e 0x17c340849d0032)) (q (w 0x32544e5832f0c86 0x1bf400a802f1832 0xd40b880470d7e 0x1d7c082801b0002) (w 0x343bc879d05c6 0x94019830d007a 0x842c380450046 0x603b85f50082)))) (q (q (q (w 0x2f6a006c02100da 0x1714010401584a6 0x6e0b4882e8033 0x29fa00ec5c70fb1) (w 0xd1451a40238692 0xbe1358766804b 0xce3cb85eb0f45 0x1daa01ac2a30dd1)) (q (w 0x2bdc202403b8d46 0x6ac39c403d87ce 0x32020c75f0f8e 0x171461c4047852a) (w 0x17e078892a80a7 0x1d7a034c2e31255 0x22dc65881b1165e 0x22dc65883450f3a))) (q (q (w 0x2df4128406d9806 0x3414c8bbe80e3 0x7c203bc8b71872 0x1ee41182e30ce6) (w 0x2162738adb09d5 0x2ce168886f090d 0x2e63bb81050eb9 0x2a0205fca8f0efd)) (q (w 0x1c62061c46d0eca 0x4443a587990372 0x1eb433087ce818b 0x2bbc59280b8818f) (w 0x12045ce84830902 0xcec1a28c768173 0x2ba44c089688197 0x12b45eb40cd8a22)))))) (q (q (q (q (q (w 0x2112067c9f916ca 0x1446540d3971e 0x1de448d87da81b3 0x2c8c3ec40dd8f3a) (w 0x3ce17183a881df 0x1d3207dc0771315 0x2da07ec71d0342 0x32021c2810086)) (q (w 0xecc09e40b7851a 0x40e24f889281ff 0x41e177834f0615 0x4263b081a30e9d) (w 0x1e4a085c87b0321 0xa544aa410d89aa 0x82088c3210646 0x144c5fb4047808e))) (q (q (w 0x48e0da874a822b 0x4963ba8c190eb5 0x944551803101b1 0xe8423040a5814a) (w 0x4a619a8c5c81b3 0x1d82097c3351559 0x4c63cf871f035a 0x4ce3898515187d)) (q (w 0x6a40d685150e0d 0x2edc48341338266 0x119409a413b82aa 0x2fc45438528826b) (w 0x6a43b1413d8a1e 0x245c38141418e7a 0x4d623581348287 0x2e5a0aec7d50f0d)))) (q (q (q (w 0x5420b5c005013a 0x1eea0a8c29d14ce 0x302a0b7c4a51326 0x5c61b7887d142a) (w 0x334238806b0c1d 0x144429589f9084a 0x292417389b680d7 0x57c4f340cd81ea)) (q (w 0x212c4b084ba82e7 0x5e61da852a82ef 0x6161c084990909 0x25720c8c2e7059d) (w 0x14fc1fb4195893e 0x148a0cfc583049e 0x1ae4363848511ca 0x15d20d0c6450c86))) (q (q (w 0xdb20d1c5d506b6 0x31c40e941a58676 0x69413b826f04d2 0x1fc0e941a58676) (w 0x1fe19d836d04de 0x69403f82111615 0x1774414407f85de 0xda40e882310b66)) (q (w 0xcec1778b0b0456 0x8ac2d38b6a834b 0x6ce19d82ef1052 0x1d7c3ed80cd0e99) (w 0x3362d387390ef2 0xbbc06685bb1181 0xbd418f828d027e 0x6940d9897d0676))))) (q (q (q (w 0xdb4075830a819b 0x74419d82ef06d6 0x26b41d980bc81d7 0x314c0938c8b10be) (w 0x255428884ff1576 0xcec177811110c2 0x2f63e181a503a2 0x33418188c515a1)) (q (w 0x39a05ec2ef017a 0x584410885f021e 0x2554075831f1916 0x28bc4308b1b0222) (w 0x74419d87c3017a 0x271441040bd834a 0x181c52e85a9098e 0x8d40bd8169063e))) (q (w 0x2c6c0888955060a 0x28bc430836b06da 0x2f40d281d10676 0x1df460c8762819b) (w 0x92c125006e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1458263),(1,220453289410566),(6,178),(10,96218407903247),(12,215),(13,1013430877135790239),(14,1499250),(16,242),(17,1139544311153041589),(18,9335146978822566682758),(20,9335146999716307992783),(23,842268247806033966),(25,138553096405056),(26,34456525938062699905761286),(27,36574286124867380379582496),(28,74961665479920170859692064),(29,9150449853955188408377),(30,827011653689239581708784320526),(31,36574175471421784959868953),(32,123155906756641),(33,524949448326762068645235622033),(34,183),(35,1532085),(36,160950642849342197247462424582),(38,18943588268311194510422012578471608343),(39,708186330525489717430808944659),(41,1786071),(47,45639348037428601246072864),(48,1035945575932190859),(50,55616823417927968792658058),(51,12987052816778589241376),(52,36572404390318332344270870),(53,9335133488915277914257),(54,119859653124129),(56,932341341542989970),(59,126458467311655),(61,5131994359914411147643331310567456),(63,139101174456495),(64,1085481323139833991),(66,8929210537655118545042),(68,120407194738827),(70,11843354684208932642848),(71,788217356300263559),(72,249),(73,96217939001489),(76,936862535436583047),(82,69521278340602505079373983),(84,986375739367628934),(85,3288653839),(86,783720904639373466),(87,103366957998188231465033759),(88,123155906789409),(89,26297162157928486757777430),(90,15237960912789815353375),(91,51),(92,846820507706706249576388157522),(94,9335065928873889194157),(95,138550948839478),(96,6957173539756478022558477596229657),(97,1085495068377948360),(98,1008911880117420065),(99,39881505337821465389931389586980069390),(101,9334903784441547784225),(102,76472454166386387019096217),(103,123709487816849),(104,1139547611097399374),(105,7626800098753644282063944331755574),(106,103366643605651),(107,98416425255046),(108,230281330858954635311359008774),(110,11807033205447031390240),(112,102816753819822),(115,63173790476715710720688274),(117,1139516821147590808),(118,954879131560116373),(119,1139547610761625714),(121,596758433233301089616807780384),(123,436899197472727065),(125,4665493987269416991105309108199456),(126,85771570913311),(127,7969934802677914607764),(128,586849774873455586068528357398),(129,1020135437826175645975857856537),(131,9335169500119573962904),(132,8855148809891133005857),(133,1400636528287465486),(134,7600923336368410181665),(136,1094480824941109402),(138,1139544310683238557),(139,231),(140,1085481322938507406),(141,73450582456313818746601626),(144,255041945254986797511415685137),(145,8264843959344669401113),(146,337597330061242705379370476073035659214874),(148,1094480824873951386),(151,1094480824873951402),(152,8855301933380123099169),(153,72846082531392026856136735),(154,959382729375531144),(155,511841506800300719987525046715560516452374),(157,120407194837127),(158,136904298848413),(160,9150296712871999447073),(161,74962293182698312127078598),(165,2039994),(166,27202970889757340920266758),(167,87421711753363),(168,544749839051600474697813344396),(172,1094495670428213395),(173,58035339135439730027274273),(174,123159933567072),(179,932341891634372743),(181,8486434621845811880075),(183,1008889885924991001),(184,1085495616254468272),(185,986394433817034909),(187,132506252435609),(188,132506252345520),(194,103367622153040725921095702),(200,11437526291493953937430),(202,12618117929805699014681),(207,72845455409661261185933454),(208,710640149700285549333606301718),(209,7627097171416228316218063256559649),(210,1139543759585239213),(245,8486322025807343861928),(248,1020139065046356348182167224352),(272,34155733468823776454246414),(276,1139534415481233567),(286,1085484072322023622),(293,1089987120515678387),(322,1085481323140030609),(345,139102986346675),(346,76473708761179823500034248),(347,1008911879848984609),(349,2398324453952576544793),(353,1080969473349263407),(357,279794095989347741577211330592),(375,1581239),(383,9150512907648506642489),(385,139104932995265),(389,9150454358654328406168),(419,869287097596584081),(454,1040449725315760270),(458,569518312424582741825109966982),(466,1139544312226996437),(487,139103321661585),(489,14832722075),(491,111611974123661),(504,1117019163707097185),(529,12987052816778924843040),(530,123709286916241),(532,12987503189936136970272),(557,932332544376094855),(602,3481903),(604,136905372737756),(607,139104932864208),(612,1117015867454570648),(613,74961702841851407526166680),(614,120409141239967),(645,711654513233231905),(650,132506251927705),(652,1135030815786868892),(662,123158188458017),(665,9150684072474041794738),(677,7896026202252887867535),(693,1135039611141693582),(699,792726452680319022),(701,995394484165582994),(708,1116998272919207993),(711,96217938993287),(728,1139545409590984885),(758,138553901662310),(763,37783396393906147640672288),(777,8486466158039661658246),(786,3449143),(787,34155991687204313848217632),(788,3514655),(789,3547439),(792,846779546229653676),(794,1094498419274899601),(796,3449113),(797,3514649),(798,3547417),(801,3383583),(804,9150593972441799458873),(805,3547423),(807,29319845722916825407553568),(810,542278793642921171429886263318),(815,14508844000472858901004305),(816,255041945181199821217651351566),(822,1819518576525467666),(825,3383607),(826,139104395731117),(829,3547447),(837,3547457),(839,10588822942266880737311),(840,15906513073),(843,76171477306276165937881288),(850,34156139369251542462447686),(859,3383639),(860,3449175),(862,3514711),(866,119859653853248),(873,1008911880251736097),(879,11142297321521979711530),(898,3383631),(914,702645109115854879),(917,119859250921496),(922,1008911880251703329),(936,9150404801458388541468),(952,963870386419859479),(961,9150593984536695742522),(985,1117015867252736089),(986,8486466127797655748697),(1008,138553096011792),(1010,113813010628689),(1016,3088695),(1018,19647110820264355939139598),(1020,3449209),(1021,299615645461891771489036132384),(1024,3383599),(1031,8855148803293056737310),(1034,1589837196700614712),(1035,11806425149669892284448),(1038,113810125037703),(1039,1008911880251637793),(1040,1094477525801844870),(1041,11437526296992653131814),(1042,10551974489564368805902),(1043,869296994879168658),(1047,123709823869082),(1051,106115288629401),(1052,842267148361449518),(1053,8302021239699354034383),(1054,118208171548814),(1055,118208171557017),(1056,113811198828698),(1057,76473708761179823164465352),(1059,3514721),(1061,132506252288153),(1064,83566574952471),(1065,102814874558598),(1068,1013431426891784399),(1069,139103322177743),(1070,139103322103961),(1071,139103322218696),(1072,139102986444973),(1073,1139531116141191322),(1074,123709286916303),(1075,123709823770777),(1076,1445722008624758840),(1077,2629943),(1078,19647073926779507122053142),(1082,2810143),(1083,26599578080272879938953242),(1084,3088727),(1085,2547999),(1087,1292563332980850710),(1089,139103053766856),(1090,9150593984536427307062),(1093,113812004135051),(1094,106114953125934),(1096,102815008776326),(1098,96217939001483),(1100,102815008759955),(1101,123159664599129),(1102,986391133402873998),(1103,986403780940742794),(1104,842269348257251467),(1107,9335137990317962666160),(1110,2892111),(1111,1139543211977187537),(1112,1080987069696835665),(1114,26599578080260235488075790),(1115,1786042),(1118,14508844000472858901004302),(1119,9335169526511208628397),(1124,8929070911221921120426),(1125,981898531508961418),(1126,8043712770123626700938),(1128,1135039612819210412),(1131,118210050777247),(1135,986391685037899935),(1139,1761394),(1140,933974),(1147,26297162157928485549760526),(1150,113810124955694),(1152,105561236906039),(1153,136352327213111),(1155,120407194837134),(1156,1085495067505336495),(1157,4464580488031405129753),(1158,69520097636387947350704262),(1162,990912328639144095),(1163,132505379938511),(1164,13872496542762075086873),(1166,123323051700608133906350132),(1169,120410348970131),(1172,1445686270402904086),(1173,19647258430258388293386262),(1179,788221204657979531),(1181,96768432914478),(1183,1085481323139809415),(1187,1085497268072218825),(1188,986391134678106271),(1192,186372858675272),(1194,106115490021547),(1197,10551893420373096783894),(1199,1094495120404332698),(1200,123709890977992),(1201,279800745413397015364444094489),(1202,1085485721589465289),(1203,9150670557827942711496),(1205,136904298930380),(1206,995414828620832910),(1207,123709823770769),(1211,132506252378321),(1212,87421510361227),(1213,1117016417008984216),(1216,15101296841),(1221,36572404367797585294180384),(1224,29319808829440772280672285),(1231,16926990841650492131688462),(1233,75264118755188602257924300),(1234,36574286084320138514333728),(1236,986391685037965471),(1237,29319698144468883111936022),(1238,123709622419609),(1249,1085491219147604103),(1253,10551929453568162258970),(1255,37481017459623294560436276),(1256,702645114417717281),(1259,986403780672577675),(1260,11437373169657520209951),(1261,986401580642582675),(1262,1697892797673570336),(1263,36573843362462369485094944),(1265,1139544312227045589),(1268,98416962257043),(1274,109412078436487),(1276,123708816728209),(1277,95669055742095),(1278,596758433233301074223644999712),(1279,120960977158227),(1282,1139531116543705242),(1283,1139544860908806301),(1286,1139544862318362829),(1287,990912328102273183),(1288,849303339624973870246088081440),(1289,87421443252359),(1290,132504104689837),(1292,136902151110809),(1295,132506990485680),(1298,93469629595694),(1299,846853145309220565352855535686),(1304,8929066404872709161106),(1309,1842000838185549863),(1311,73148092724472930144239754),(1313,37481017459623292949594152),(1315,3579060207452397232153),(1318,986402131404865678),(1319,1139544862318100653),(1321,113810125045905),(1324,139103322112157),(1326,1008927827197239452),(1327,10551929453568162258958),(1328,990912328639078547),(1332,1094477525197996179),(1333,9335147000265996673211),(1336,1139543212782157992),(1339,119861331747017),(1340,7121285482350571135129),(1342,16926990841650492131713038),(1345,1523827),(1353,1139513521471742109),(1354,106115489955993),(1355,986403780672577695),(1356,102816485294234),(1357,986394433816969373),(1358,792729753027223687),(1359,932356186829086859),(1363,102815008792718),(1364,936862535235526815),(1367,106114214731921),(1368,106115490029721),(1369,1094478076094660755),(1370,109413622153383),(1372,106115490013355),(1373,103366643761299),(1374,10551947455322220896270),(1377,9335169526511208620205),(1379,8929066404873044705419),(1380,67707557569739948162424879),(1383,864778000343892001),(1387,1139531115805270173),(1390,8486511180284925698087),(1391,1139531116342124698),(1392,9335146996416699236506),(1393,123709555335325),(1395,12618009843414642122777),(1396,139103322177693),(1398,927828394320977935),(1399,12617969311018801094687),(1401,12987070831177165439005),(1402,26296202859679909463449614),(1405,120407194804371),(1407,96217938935951),(1408,8965964399368870363290),(1409,6936818041062713081990),(1416,2398324455051618361358),(1417,8264857502583775559738),(1418,102815948431406),(1423,98967926169768),(1428,106115422945461),(1429,1139544862250991788),(1431,103366643671197),(1432,8043712753078981705863),(1433,1892466),(1436,132503232192558),(1442,113813212414094),(1443,1085491220020134100),(1445,139104395993295),(1448,1499222),(1451,932332544308953226),(1454,981898531710288010),(1455,100949106403997718168330257),(1457,123709756252314),(1459,2398328957001978265617),(1460,120406858768467),(1462,8486466158037782855851),(1463,7084252339176946802713),(1465,9150598488137800417432),(1466,126457662332999),(1471,136354877808745),(1472,76471937635017831065223308),(1474,96720965439677298989531168),(1475,1139543211641364653),(1477,1139540463198101692),(1478,2064570),(1480,13872496542763753201720),(1482,990912328102273181),(1484,73146727512274246242238635),(1485,8080516174183870578843),(1487,1139513522210095258),(1490,8486430115490425069607),(1491,9335137981520594567344),(1494,139103322202320),(1495,9150620988537844391975),(1497,11437373169657520111647),(1498,11437787536558037327910),(1500,11806425149670160719904),(1502,8043483056850581823504),(1504,1013431426757140633),(1505,106115489980561),(1506,279794095952431733781381193750),(1509,93469830922286),(1516,123705595469969),(1518,8486515704233438339277),(1519,11437733493362508881970),(1522,123158188507169),(1527,136904298856652),(1530,1823983689688825871),(1533,132506252443793),(1535,1139543212715114672),(1537,2064602),(1539,136345952133207),(1543,932341891634348167),(1544,100061396852759),(1545,96768433111086),(1546,8265069192107898028065),(1548,26296202859679909463449626),(1549,123154966519841),(1552,842268248410013742),(1555,86443951896472381909368863),(1556,10552357313124948500494),(1557,26296534923593984359268377),(1562,9335137985368885264541),(1564,1982682),(1565,9150404794861318774800),(1566,792356585258722879859044245536),(1571,2039922),(1572,79169199677487),(1574,11843201539279130247199),(1578,85772108046369),(1580,105563586494497),(1581,113643491624268673533354039),(1588,79171347030045),(1589,1523837),(1591,10551974491763392094230),(1593,106115422855313),(1595,864778000343957537),(1597,105563720744993),(1600,8855473083357954695207),(1602,119859250855952),(1603,716157012946329734),(1604,13873032473868390686808),(1605,123709018439833),(1606,123709756219537),(1607,106114751733806),(1608,106114617516185),(1610,16926990787607296603275286),(1615,11806425149670160793647),(1616,139100771573917),(1618,8486322008206566809616),(1619,8965959888621007880326),(1620,1085463728806281351),(1621,106115422740637),(1628,72846340893923491622494343),(1629,34230825868731988208249214549339930655),(1637,1400667868462891030),(1639,132503030800430),(1640,255041944258723001544604901393),(1641,8486466158038588162219),(1649,79170139054095),(1650,2040026)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574029 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d8c39081af0f95 0x175c3f889d8824f 0x5ee0d784990e1e 0x276408280790215) (w 0x42e0bd87750e32 0x203c24c88150a39 0x494093810b0eb6 0xc7c303828d0b3a)) (q (w 0xc1411a813f09da 0x31cc430895505b6 0xdac1b68a150222 0x6940e8833b0f6e) (w 0x1fc1778767017a 0x2caa05ec0eb019a 0xc0c05e833b0b4e 0x23245cc8630819b))) (q (q (w 0x1fc19d82ef0b5e 0x2f459580cd017a 0xc2a066c3030676 0xbbc066836b01c2) (w 0x2f454a807f0676 0x37c272407f8676 0x13fc159829d01b6 0x90a05ec8b7001a)) (q (w 0x18940eb8bb303ea 0x33632384b50c8a 0x1dec38f807d018d 0xfdc57640c787c2) (w 0xdd45d340db80e6 0x3860a38c9481bf 0x50a075c41d07e9 0x42e2ae8377075a)))) (q (q (q (w 0x82063c0c70f59 0x24003800d1042 0x49e53487d8824b 0x50e38581a90e0d) (w 0x50c0df81ad0e4d 0x9dc0b888d08287 0x2dfc3eb4147942a 0x5ee17e8b2882e3)) (q (w 0x1f620d2c2950fb1 0x161c22841b39042 0x6ee2d487d8836b 0x1f620dfc4430fb1) (w 0x16643ec41c18896 0x7262cb87d8838f 0x1f620e5c5870b9d 0xa6c3ec41cf8b2a))) (q (q (w 0x75e4af87d883ab 0x1f620edc9e30fb1 0x29ac3ec41dd874a 0x5660ac87d883bf) (w 0x2b1a0f1cae10fb1 0x2acc3ec41e58b0e 0x7a658087d883cf 0x28fa0f6cca70fb1)) (q (w 0x14cc3ec41ef8b0e 0x7d631a87d883e7 0x28c2014c0290fb1 0x161c61c41f78b0e) (w 0x862c3802083f3 0x21208dc11b0fb1 0x943ec40858b0e 0x8e01187d8804b))))) (q (q (q (q (w 0x1f62088c1110fb1 0x4a43ec4115822a 0x4be09787d88253 0x1c4a0fdc5870495) (w 0x79c58141fd9876 0x18242b185b083cf 0x64c4b641ff8c16 0x27e04f87668327)) (q (w 0xd1452c83db0c15 0x80e19c81108403 0x3ce3ce80f30fb5 0x1f6c3e38901006d) (w 0x8cc06286070b3a 0x13b42b2827f04fa 0x1edc50f84ff0a0e 0x81647388830aca))) (q (q (w 0x8cc105cb33117d 0x1594102860b041f 0x7e4102c021188e 0x5740e28c848427) (w 0x2a4c102827d0d8a 0x2ffc0e681d1163e 0x19d4062881f0aca 0x57413f820a82bb)) (q (w 0x14341bd415d8426 0x82c4258c588417 0x6ec33a815d0a22 0x84c2b2860b0c0e) (w 0x1e1a0aec213041e 0x6ee3c08743037a 0xc0c0dd85f1188d 0x6ee0ae834306a6)))) (q (q (q (w 0x6ec25c88af097d 0x7e407741bb82ba 0x8140ae81bb0417 0x1594105415d8aca) (w 0xda0ddc353040a 0x1f1c3ce87b705c6 0x574102820b80a6 0x1674305851109da)) (q (w 0x1f6c2b283530c0e 0x7aa0ddc6750376 0x17520f5c1cd0422 0x1f6c3ce82e313ba) (w 0x15fc2a2867502ba 0x8461098c470aca 0x3bc1ec8b3312cd 0x11cc28b821314ba))) (q (q (w 0x8cc30582050c0e 0x6ee0dd85650422 0x6ec2ce820f149d 0x6ee1098c470426) (w 0xc340dd82c50179 0x2d1c24889a4841f 0x1e3c01d87810b3a 0x15940ed8b870c0a)) (q (w 0x19cc5da4211988e 0xd7c340800d00ee 0x1d9c102879d05c6 0x84442f89471586) (w 0x76c4bb815d041e 0x84c0dd8c470aca 0x311c3ed8675058a 0x57407941bb8426)))))) (q (q (q (q (q (w 0x181c23989770b3a 0x6ec19480ef0c16 0x3ce33a82130aca 0xca407786751205) (w 0x76e10985650376 0x13b447380390f6d 0x3bc2ce80f303b6 0x6ec194860b0c0e)) (q (w 0xe62b2815d0426 0x1e62077c1c30245 0x3be39c80ef16de 0x7da079cc690e99) (w 0x2b60b281e5015a 0x234091c2e306bd 0x576645850a811b 0x219a0ddc8790bb1))) (q (q (w 0x216429441c38a02 0x1c740d787c683b7 0x97432f41f78ebe 0x1de438e87cd03b2) (w 0x1cc1fb42058fae 0x8461e28a4c841f 0xa72109c8410ecd 0x8560068b8d0566)) (q (w 0x1d9a10ccaaf068d 0x11c5c6421d9786 0x64607c8190843f 0x9dc1b6833b028d) (w 0x4ac06c812c828f 0x540c740d9879a 0x56345864b06c6 0x80429585150861)))) (q (q (q (w 0x14444c083cf10ba 0x1e740d487388403 0x47e08f845a8447 0x1d52113c87b14bd) (w 0x50c3968713034e 0x69e6558b8c8287 0x8ae31280b70599 0x1d9a118c2590fc1)) (q (w 0x126c291423591ae 0xb3443d818a846f 0x13fc21187c88473 0x1fc42eb423f89da) (w 0x9260ec8190848b 0x92e5718bc110cd 0x209a126c28d0599 0x22440ad424f85de))) (q (q (w 0xf61f0803c82b7 0x212021c1cd0085 0xf14004847b00c2 0x4cc5674061803a) (w 0x1845a84133903e 0x243452640618b96 0xf14002838d02d6 0x29320e6c09d00c2)) (q (w 0x184c54f8541126e 0xf14002809d039a 0x26c04581f6813b 0x11ac26541cd8422) (w 0x138c0be8529027a 0x1441e281c30a02 0x322a028c1cd0422 0x142c433885909fa))))) (q (q (q (q (w 0x26c04581cd00a2 0x13f40ae40518422 0x14aa09ec50110b2 0x73409e84e31076) (w 0x26c04583c500a2 0x304410240518422 0xf1401081d6827b 0x5f6614875e82bb)) (q (w 0x8f41be88f70ef1 0x8440458073027a 0x10d40ae87b700a2 0xf1427584e708ce) (w 0x2ccc04e876700c2 0xf140ae8009010a 0x26108809b0ebe 0x143098a8311cd))) (q (q (w 0x240b68059078a 0x240b68a8280a3 0x2459980508013 0x14617380d88013) (w 0x6a43e48bd90e75 0x1d8408481310362 0x2da428f40598f3e 0x1a2435b88470906)) (q (w 0x3c0a640618d02 0x3e025812d009e 0x8e2042c14f0015 0x1d7a045c2e701ea) (w 0x2bfc3b3409b81fa 0x36609a81b4813b 0x1e6c38d81c50f89 0x4260d887c681fb)))) (q (q (q (w 0x1d9a098c1410f41 0x224079413584f2 0x43c39c40899956 0x5a40db800b032e) (w 0x32ac601874d0112 0x3400c807f03aa 0x58c4f440898042 0x3404488b7049e)) (q (w 0x1c7410c87388113 0x1d7c05881af0356 0x852044c51b0112 0x3ce28380b182b2) (w 0x2bec054c13b0151 0x2a4036413d916e 0x6f43a6813d03aa 0x1e745f2852d1836))) (q (q (w 0x146c00680210112 0x14c03f8c0280db 0x2263e085f30f16 0x3445b8afb049d) (w 0x1940e940a9861a 0x311c1b58233015a 0xbbc1828a1902f6 0x123a032ccab1132)) (q (w 0x2c015801f01b2 0x20fc473816502d2 0x12643db883d0226 0x124444c80650fb6) (w 0x65c0b48088803f 0xae08780a90f16 0x1edc03f86551805 0x66441f80f100ba))))))) (q (q (q (q (q (q (w 0x22640058165032e 0x2a43c5801f0056 0x311c3ed401f80da 0x9bc53c402b8932) (w 0x8bc02a81d30436 0x57c0d283230302 0x1d345c681730672 0x8404485f509ee)) (q (w 0xbbc058405589da 0x1f74010808900fe 0x19600c84ed00aa 0x10d40068a610429) (w 0x1ae427680890906 0x1943a68c6f0c8a 0x1543ee807f0f16 0x1de400c87b7020a))) (q (q (w 0xac00f875f05de 0x15601080190f6e 0xfdc3ed89171911 0xdf41c087ab188e) (w 0x19459987cc80cb 0x114c03986c90ff2 0xc359843f08b2 0x121452f80170096)) (q (w 0x192c4e580c90042 0x120c04484cf0da2 0x1b428f86c70d6e 0xbbc3bc810500aa) (w 0x643db801f0ebe 0x643db80210056 0x1ce428d816e8007 0x9340f940178006)))) (q (q (q (w 0xdc368859d0cf6 0x24240b8401f8a3e 0x8dc2ec83fb0a8a 0x19e433988470dea) (w 0x239c3db80f9059a 0x1f6c173801700da 0x1de400187390122 0x34146802105de)) (q (w 0x1f7200bc0211666 0xc04881070bd6 0x2dc11c402b8e9a 0x2e3202ac0f505ce) (w 0x3b40bf4065861a 0xd3c56f8507140a 0x1b402a813f00ca 0x1f043a680910fb6))) (q (q (w 0xbbc3bc875f0056 0x53202ac0030e72 0x20c31d8629009e 0xb3453e86790096) (w 0x1e2c0b9828d0116 0x1b43af80f500aa 0x1de417380170ece 0x2443ed84a505de)) (q (w 0x1f043a680030e72 0x41c0d340178056 0x1d340018091002e 0x87c2838022802f) (w 0x1d3400b80210112 0x8e00c87b6802f 0x1ce4177877901f2 0xf344e7402b8006))))) (q (q (q (q (w 0x176407280e3074e 0x148c28f8af31232 0x211c37a812b025a 0xb3433c86730c76) (w 0xb9c0068021051a 0x1f6c00b802b094a 0x1de400187390122 0x2842001c06d05de)) (q (w 0x1344d5401789da 0x147c00880508057 0x19ec363812d059e 0x1afc35b81490c7a) (w 0x465738877148e 0x147a026cb850ecd 0x1b1c095800f02ea 0x1afc35b864b0c7a))) (q (q (w 0x2b9c43b88b50022 0xb9c115400f85ce 0x146044879c8023 0x289a02ac68b06bd) (w 0x9b40f5406592a2 0x2a605582ce8117 0x2b600f80b50d8d 0x1d3460389910f81)) (q (w 0x2d63478a5e8163 0x4ca064cbbd0e31 0x108a06cc18717f6 0x2b60828499015a) (w 0x2e32071c10511d1 0x25bc0a140e5817a 0x26045b940ed8496 0x14441e780cf084a)))) (q (q (q (w 0x41e4738782819f 0x26aa089c91707ed 0x126420082210312 0x18240e484e48257) (w 0x34056832909da 0x41424c80610246 0x2b405e8786815b 0xec3b587b70f1e)) (q (w 0x843c888e7008a 0x24aa056c13f116e 0x1d443a080bd81c6 0x2fc17180bc81c7) (w 0x11407180f30fc6 0x2b40a283150622 0x189a056c021116e 0x1c6a05ec40d04ce))) (q (q (w 0x2fe3e28737079e 0xa341718c190f6d 0x343bc88e701c7 0x8405680450fb6) (w 0x15ac34b80ea815b 0x31ac05640eb883a 0x3ce08480ad8f3a 0x61c42e80ed0e49)) (q (w 0x32145ec872a81db 0x6b40c38c7b01e6 0x68a084c0ad0352 0x1fe437186050b3a) (w 0x1a9435387050abe 0x2fc2f6412d87ca 0x13841dd812c817f 0x4340df85470702)))))) (q (q (q (q (q (w 0x33c02c83fb0262 0x643db8bad079e 0x1c745c68c7b0a02 0x8463d850101b2) (w 0x61c08480f3017e 0x2b40d681a90362 0x3b45c64059822e 0x31ec079850100b2)) (q (w 0x1e7408480ad030e 0xe00187c680b3 0x67a036c06d0f8d 0xb3a04bc421012e) (w 0x76404182d1006a 0xe044d540358096 0x62c01a818e8097 0xa01ac64b0cf6))) (q (q (w 0x8da041c2ef01ca 0x10c0e940ad87f6 0x3660398198817f 0x1d9a051c0a30ecd) (w 0x8ec05340ed83c2 0x3ce11d821a814f 0x1d9a084c2170ecd 0x9c43b3410d848e)) (q (w 0x4c64668766825b 0x1d9a099c1e50ecd 0x2aa43b3413d8b1e 0x5165cd87668283) (w 0x1d9a0a4c23b13f5 0x22843b3414d912a 0x5760f48766829f 0x1d9a0b1c23b03d9)))) (q (q (q (w 0x8ec5b640938126 0x5be648876682db 0x276a0bac23b0c61 0x32a43b3417b8476) (w 0x23e047876682ff 0x1d9a0b3c1670ecd 0x2a743b3407180e2 0x2960528766830f)) (q (w 0x1d9a0b5c16b0ecd 0x67c3b34189981e 0x960128766831f 0x1d9a045c08b0ecd) (w 0x51c3b3419f83ce 0x5600a8766828f 0x66204bc0970ecd 0x68e00c81970a96))) (q (q (w 0x2fe212897b017d 0xec3c081070ff5 0xee3c78083058a 0xec36f83130595) (w 0x1a04400825b03b2 0x1adc032403b902e 0x2344d2868108be 0x31ea032c2e30246)) (q (w 0x127c0dd410795d2 0x31da0d3c381032a 0x130c4b5814313f2 0x76c5f74107820e) (w 0x25a0d4cbdd12d6 0x21ac4ec4097826a 0x20c3ce41ab86be 0x20c02c875e835b))))) (q (q (q (q (w 0x1d340aa8092835f 0x226c38e89df0656 0x1b4473803b017a 0x1f343af82e302e2) (w 0x1f6c3e387d7116e 0x164541878b0f3a 0xee5418b330106 0x54414e81d107ad)) (q (w 0x55456b81590126 0x52c01d40598a0e 0xec16280e48077 0x1c740dc874c8077) (w 0x44c34881dc8107 0x28940528ab50282 0x23f4669893b1796 0x239c5998039058a))) (q (q (w 0x16445b403b8076 0x2a0c0d782c5001a 0xff41ff806480b3 0x1d341c0802b0656) (w 0x17cc3e6889b0f56 0x1643ed87b70f8e 0x239c59981ad0f16 0x1b454181af0076)) (q (w 0x108a015c2c501ca 0x1ec33c84ed108e 0x7643db889b1046 0xac0d687cd11ce) (w 0x341468a830f8e 0xac5418b328057 0xb14072806d0fb6 0x30c506402b8122)))) (q (q (q (w 0xac5c6403b86ea 0x1661fd818e8057 0x196217813502f1 0x1de2049c515159d) (w 0x232a015c0450056 0x148c3e340a5872a 0x66a05ec6430d8e 0x39604e800b023a)) (q (w 0x4ec273805d014d 0x44e2808155120e 0x1fa09ac30d0055 0xaa09dc02b11ce) (w 0x7ec44f41419536 0xac54c83270266 0x52e0d2802a8267 0xaa0a8c3350055))) (q (q (w 0x6cc0154155867e 0x57e0af802a82b3 0xaa0b4c1690055 0xc74015416582ca) (w 0x5e618c802a82e3 0xaa0a9c1530055 0xce4015416182c2 0x55e0ab802a831f)) (q (w 0xaa0d2c31f0055 0xc8401541ad8646 0x6c61a2802a835f 0xaa0d9c3270055) (w 0x42401541b5962a 0x6de19b802a8213 0xaa0dcc1d50055 0xd0c01541bb862e)))))))) (q (q (q (q (q (q (q (w 0x70e1a0802a837b 0xaa0e2c31b0055 0x224401541c99132 0x746553802a839b) (w 0xaa0eac89d0055 0x49c01541d783be 0x76e55d802a824f 0xaa0eec9d70055)) (q (w 0x4d458941df91be 0x796610802a83c3 0xaa0f3cb9f0055 0xbc0154145828a) (w 0x7a6429802a805f 0xaa0f5cc730055 0x2cbc015414f829e 0x136026802a83db))) (q (q (w 0xaa0aec15d0055 0x58c01541f39956 0x7de5ca802a82c7 0xaa0fdc9150055) (w 0x13340154205941e 0x856114802a8423 0xaa0bac1750055 0x354015417b82f6)) (q (w 0x4de09a813681ab 0xaa10bca970055 0x6c01542199352 0x30609a80c08037) (w 0xaa08dc11b0055 0x4440154047808e 0x32e065802a8223 0xaa10dca070055)))) (q (q (q (w 0x4bc01541298252 0x5ae0b5802a825f 0xaa0b9c1730055 0x494015407f80fe) (w 0x87e54c802a824b 0xaa110cca10055 0x56c01542299292 0x96012802a82b7)) (q (w 0xaa119c8390055 0x22c01542038406 0x67e0cf802a8117 0xaa11ac2350055) (w 0x51c01542379116 0xae100802a828f 0x74a01ac1350069 0x8060f281359796))) (q (q (w 0x4fc0398239843e 0x46a11dc9cb14be 0x46e11981590382 0x4a40e98c8f02ce) (w 0x3720e0c109036a 0x1edc082849900c2 0x59c0e0825311ce 0x1f6c00581d302e2)) (q (w 0x1de43e3875f001a 0x842988125008e 0x846238109036a 0x376096818680c3) (w 0x2dd424c812b10ed 0x1f1c3d5875f0fb6 0x4ae3db87790fae 0x311c010806111ce))))) (q (q (q (q (w 0x126c0d040618042 0x39c11d81050e72 0x10cc0af88e70f6e 0x2d141fb81e5005e) (w 0x28c018802d026a 0x1f1c3af800b00e2 0x2409280470ef2 0x4aa016c0610042)) (q (w 0x840168019188e 0x59a016c04500da 0x2bc3d7402f999e 0x221424c87630fa6) (w 0x5f2018c7b70172 0x1c62030c6bf0c96 0x1d6c3e287a70242 0x1edc03080310eea))) (q (q (w 0x227c4738073086a 0x2ce406e802f0aee 0x840ac814b02ba 0x42400681710376) (w 0x71c0ee402f805a 0x24ec076800b00ba 0x6e459c81d31826 0xbc010800d0296)) (q (w 0x244036802d0116 0x2cc40c4402d808a 0xb40fc402f8146 0x316c00a86fc8063) (w 0x1edc2a380ed020a 0x1f3411981d305c6 0x1de4028875f00a6 0x6d409280470fae)))) (q (q (q (w 0x3740ae40158fb6 0x1b4c40f80250362 0x543e340618276 0x560108061005a) (w 0x1c40de80ed03a5 0x49c10f81ad0016 0x56010816b002a 0x1edc24c81050095)) (q (w 0x1eac02987cd0802 0x1f5c3bc875f0fb6 0x1f1c0368015005a 0xb8c0d587b6802b) (w 0x1de4028875f00a6 0xb400a8c028097 0x2c0518200802b 0x32030c127043e))) (q (q (w 0x5e400640af82e2 0x1d7c02980e28173 0x1f6c00680510ef2 0x5409f802d01c7) (w 0x560168ce500da 0x2ac55e8b810e99 0x192c0d7828d1046 0x1d402440ab8cf6)) (q (w 0x6340c5874d0026 0x3a4055813f02ae 0xca438e873904c6 0x4e32580bb044a) (w 0x4c07a80a91049 0x4e171864b0cf6 0x182423a81390e71 0x81c10485d50b3a)))))) (q (q (q (q (q (w 0x12942c185450216 0x148428f83fb0922 0x11dc0f481828093 0x13b427786090e9a) (w 0x1b4437e80498092 0x259406a837b0026 0xbc1e4806f0466 0xd8c194825301be)) (q (w 0x162009c2e30246 0x2af4667852100e6 0x5543a681d309de 0xdea02cc08b0362) (w 0x1bc06a89650092 0xbc06f82330792 0xf243f28520805f 0x2d740ff884309da))) (q (q (w 0xbc667810d03a6 0x190c3fc884700b2 0x4c34086850d12 0x25c0b5879d05c6) (w 0x1f6c3e081cb0116 0x4d40398abc8027 0xbe0d881550e9a 0x76c1468bdf00e1)) (q (w 0x190c339802f034a 0x1e74171804d0d02 0x22c3e080130fb6 0xc016875f0ef2) (w 0x24fc61a4013802a 0x6c401281150146 0x1edc3bc875f0162 0x54016801311ce)))) (q (q (q (w 0x2f461387c08027 0x1edc10d89a307f6 0x176c2ef80c30076 0x16fc248877914ee) (w 0x961f0875f01a2 0xb401280130f8d 0x4e0168c03002a 0x25c0098147103d)) (q (w 0x5c00f4013802a 0x41424c82e3030a 0x1eac3e687db038e 0x1edc00680510ef2) (w 0xb4018875f11ce 0x1f1c0168c030026 0x114036802d19ca 0x5611a81ca8027))) (q (q (w 0x27d405240178026 0x8d447e816b0262 0x664491809c804b 0x4c0b48213005b) (w 0xc60098025005f 0x53a01dc0c10329 0x67c0ac832900be 0x2472024c28d011e)) (q (w 0x1adc1b188231476 0xcbc196868b0cf6 0x23410586d10d8e 0xb8c006828d0846) (w 0x12643e6838100a2 0x16609e81cc809b 0xe0401d87390092 0x1eac3e687db05c6))))) (q (q (q (q (w 0x1edc00680510ef2 0xc40178017046a 0xbc60180130bea 0xbe0ad81e0802f) (w 0x67200bc06d002d 0xc61f8811d013e 0xc40b2816101c9 0x5e00b80130f8e)) (q (w 0xc600981690425 0x5a409989230465 0x5c62380310026 0x1c0f78c4680bf) (w 0x5c018805f000a 0x4e0098169046a 0x17040098ce5002d 0x2641bd4013802e))) (q (q (w 0x6fc272401790ca 0x28c00b403189f6 0x14c4473811b17ba 0x4c018800900c2) (w 0x17e084811a802f 0x17c030c1c70365 0x8e2036c0210a62 0x2c03684eb00ba)) (q (w 0x84298805f024e 0x1de467188f68017 0x3743af87ab16ea 0x10d4006814b03a6) (w 0x2c00281b5113e 0x8400b88e70f6e 0x2c002889f00c2 0x2ac2002c021002e)))) (q (q (q (w 0x17e446800b82a2 0x2e42030c14b03cd 0x2cac339859d0dea 0xa340dd82e313b2) (w 0x1f343eb87790f6e 0x1d7c3ed800d00a2 0x300c0da800500a6 0x1cc0bf406d800a)) (q (w 0xb8c119828d15ea 0x49400680510ef2 0x1d7c47387b70fb6 0x6d4002806103a6) (w 0x14601802100da 0x6b4194804a80c3 0x1f6c00281b3051a 0x12e057800580c2))) (q (q (w 0x4bc4468005028a 0x3062030c04b0042 0x69414687791206 0x1843db813f0172) (w 0x1401088e70096 0x1409f80e30ebe 0x12e00c81ca800b 0x18603280930285)) (q (w 0x5bc28584250085 0xc441784fd03a6 0x4440db82030252 0x64009807f1806) (w 0x31ec5b180128063 0x10e002804b0062 0xac0d8806b0285 0x18402180659806))))))) (q (q (q (q (q (q (w 0x14009803118f6 0x17c28540318096 0x57c0e2836d043a 0x5e4446836c8087) (w 0x14021812f001a 0x10e04480310096 0x31ec030815f00c9 0x4c00280310086)) (q (w 0x5600a80058122 0x5c016c1690059 0x5e0028169002a 0xc600b80250009) (w 0x1ce2021c0d30ef5 0xb8c2a38049034e 0x1f343d587d70ef2 0x1edc3ed800d00a2))) (q (q (w 0x5c00a8005046a 0x27c0bf404b8062 0x1860cf815d00bf 0xb8c61580490e71) (w 0x1f6c0068051051a 0x12c3bc80610652 0x5400282350f6e 0x1640024015802e)) (q (w 0x69c09e87388093 0x1f5c3bc82e30a8e 0x1443e687ab039a 0x5c11a87b70fb6) (w 0x5e00280150062 0x734023805f03a5 0x1400a80170116 0x27c06b800c802b)))) (q (q (q (w 0x140a681970332 0x142018c049002f 0x5a40a9803118aa 0x560028015002e) (w 0x9200bc02d0009 0x1411a80130352 0x546728017002a 0xd7a002c117008a)) (q (w 0xb8c05a4013989a 0x5e11382d0802b 0x912012c0730231 0xb60c8849f05ce) (w 0x612018c86906c5 0x2ae2024c95b10ea 0x12e0b98141031e 0x6640cb8027014d))) (q (q (w 0x17e0e68c8680b3 0x77a030c0a10331 0x2ee41208329041a 0xada032c68b0c56) (w 0x9c04a80c5010a 0x9e11b81970332 0x50c0658115019d 0x2f12035c02118f6)) (q (w 0x2dc588406d816e 0x1e743bc87ab010e 0x1143af8739000a 0x68c003816280df) (w 0x3bc15b815312f2 0x812003c021000a 0x332c166407189da 0x30ac194821080eb))))) (q (q (q (q (w 0x1fe0008739051a 0x1e7201dc3810075 0x6400387b700fe 0x1ce203fc77900de) (w 0x1f343ed87ab0076 0x842fa8b330077 0x1c03f87791806 0x1bc04880190f6e)) (q (w 0x1ce41468962800f 0x68a03fc0010fae 0x14037817b02d2 0x1edc03f8778810b) (w 0x2143ce800500a6 0x1bc1108c548117 0x300c045808d8f3a 0xec3bc408b810a))) (q (q (w 0x2ccc2fa80190f6e 0x21460180910042 0x2dca046c08d0077 0x644e88519085e) (w 0x68c0a48126811f 0x54c0e881ed0386 0x22c01d808d011e 0x1400380850122)) (q (w 0x1143ce806f0042 0x6641168148800f 0xee0b482290432 0x1e7c3cd803f0f41) (w 0x19b201fc72d0eda 0x11643fa804f17ea 0xc43ae87370906 0xb3c5d781d90f6a)))) (q (q (q (w 0x1fe431c8043059a 0x1a1432186730d6e 0x1dc412d88170d02 0xc63db8589007e) (w 0x1cb43cc80f70f2d 0xab452140438eaa 0x95412b8aef08b2 0x4c24f80c1005a)) (q (w 0x1cec3ef8c810576 0xfc01887610ef6 0x1408b80910b12 0x7400c87b70bea) (w 0x83c05a40138042 0x1e8400781d906fa 0x1cb43b687990f36 0x32e2007c5890eaa))) (q (q (w 0x11c0e981590ab6 0xb601080390002 0x27f4142804714e1 0x2d9c016877d0e1e) (w 0x24010801d000a 0x40c3398248805b 0x1c9c3a9875d0ec6 0x245c15a800f005a)) (q (w 0x1dc43db84cf03ae 0x45c29880050026 0x84003801d0b12 0x24400c84c90f66) (w 0x1ec3688428801f 0x1f1c1468035005b 0x43e680770fb6 0x1dd2018c0050042)))))) (q (q (q (q (q (w 0xc4394877301ee 0x1ecc00780430ebe 0x6408b87710f6e 0x2d2c010801d0122) (w 0x1aa007c013000e 0x3e0078735020e 0x1ce4002806d0fad 0x1ae424f81368027)) (q (w 0x3345d782550ff2 0x2bd405a87f50c8a 0x2b41fb403194be 0x19e41be87c7108e) (w 0x1cc4ec807501d6 0x4018849f051a 0x1400987db0e72 0x1dc43bc8021003a))) (q (q (w 0x162400780190f6e 0x7404881170f3a 0x88c3af8021000e 0x47c0b140018ebe) (w 0x1402981690012 0x1fc3db400f8042 0x1c0008005001e 0x270c564400f8f3a)) (q (w 0x40c24f886d003e 0x1dc27683d3039a 0x18240d686730fb6 0x3e419482cd03be) (w 0xe40b687b71856 0x71c14688e7000a 0x1ce4010800d039e 0x7404885890002)))) (q (q (q (w 0x45c3ce8021000e 0x743bc400f801e 0x562007c00f0042 0x340b4800900c2) (w 0x8400380011806 0x3ba007c00f0027 0x66a00fc02702a6 0x294c4b7841f0326)) (q (w 0x88442d89d1012a 0x4007801f0f3a 0x68a000c013000e 0x140b4803b0372) (w 0x3e010801d000f 0x1f6a009c0030001 0x256c32287390022 0x2443d58851000a))) (q (q (w 0x1d7c00082ef0ef2 0x4010813a8023 0x151c07587d6803f 0x76405a890b00e6) (w 0x1f6c39c87cd05ce 0x1400980190f6e 0x24400f81170022 0x417787790ebe)) (q (w 0xbbc00380888023 0x1e00080210022 0x24405f40118082 0x12c28581eb0032) (w 0x4e0008011000e 0x4c0a5815102e9 0x142c0f581f509f6 0x1c01080050096))))) (q (q (q (q (w 0x404480010022 0x60008089001e 0xdc36885f900a9 0x1e24c85f70a3e) (w 0x22f4007c2e3175d 0x38438440118fea 0x4e38b8ca503fa 0x96c00fc92906c5)) (q (w 0x343eb82e3051a 0xbfc65d40318fb6 0x211c21481f0806f 0x276424c86790ce6) (w 0x1f1c17187b7051a 0xee3ed8053001a 0x267a01fc87f12b5 0x3e043803f001e))) (q (q (w 0x1e9c01a84990059 0x3c3d48ba50f5e 0x84002800d051a 0x8fc4ff402d820a) (w 0x96c35e884715de 0x306400f8679027e 0x1f6c171849913b2 0x341468105000a)) (q (w 0x36c1298010806b 0x156c1c480810b06 0x75c0e98917056a 0x11c0ac80350072) (w 0x142988021001a 0x1f22008c009020a 0x218c16581e30102 0x1c6409f828d02b2)))) (q (q (q (w 0x19245b38c95001a 0xb4004801115ba 0x643db81050f3a 0x24408b8021000a) (w 0xdf401240118ef2 0x1d457a87b10e46 0xa34024800716ce 0x1f3448180310932)) (q (w 0x4143ed800d0f8e 0x1edc3bc80050f3a 0x45c010801111ce 0xec3ce40118122) (w 0x300c3bc80110122 0x8400e875f0022 0xac000401197ca 0x1edc0828016804b))) (q (q (w 0x1c4c0ec80790032 0xa34002876d0f36 0x45c00083cf001a 0x5e45c540178022) (w 0x12444d688630202 0x41400780370052 0xf3c006828d000a 0x643db80170002)) (q (w 0x13fc04881170042 0x52014c7790022 0x4143ed801300f2 0x1dc3bc8ce50f6e) (w 0x45c00b802900a6 0x400283cf004a 0x3ac3d540138022 0x41400a800f00e6))))))))) (q (q (q (q (q (w 0x239c16587b70fae 0x76404887db1206 0x1de43ce81170f9a 0x4401080050026) (w 0x3e3af800d051a 0x6b402b822f01e5 0x1a1464f83290302 0x240c3eb879d0456)) (q (w 0x14040af81f7000a 0x3c63d85150ef2 0x24460180110002 0xac0118779020a) (w 0x44000800f18f6 0x3e010801d0ebe 0xf429083bb00e1 0x96c03286ad0da2))) (q (q (w 0x4e087845a8023 0x7a008c0110f8d 0x75438781fd01e2 0xa34008807300fa) (w 0x58a008c25b001a 0x17a004c0090026 0x2d5a009c1c91426 0x4c0004015846e)) (q (w 0x140b480088027 0xba004c0010042 0x321a00bc027103a 0x3a00fca13005e) (w 0x2e944c540278026 0x3ec3ed40298f5e 0x31c3bc80290022 0x34473828d0f6e)))) (q (q (q (w 0x3c01088b10f3a 0x24401382c3022e 0xa344c54011800a 0x343ed80770ef2) (w 0x4400480510053 0x3c04880270586 0x7a008c117000a 0x3c00080110392)) (q (w 0x19840a980d8803f 0xb0c0628c151162 0x1de400b801f01fa 0x400280110046) (w 0x19a008c117001e 0x1e842018b5f115a 0x1e643cd87130f26 0x19cc5d782d0803f))) (q (q (w 0x193c34088850932 0x1f2a015c7b7187a 0x94c015877500d2 0x67419488a701e2) (w 0x18c02e84ed03be 0x71c44f821703f6 0x44007802102d2 0x24400c87b7003e)) (q (w 0xa340028117004e 0x3240264011801a 0xa43e3874d04b2 0x443ed87ab0ef2) (w 0x1edc00f800f0442 0x45c01380910032 0x1c3db4011800a 0x239c3bc89030fba))))) (q (q (q (q (w 0x443ed87c70f3a 0xa2003c0210122 0x2402880119892 0x3c0108005188e) (w 0x1e0038027022e 0x85c12182310065 0x2cc33b8435096a 0x16c0d9828d05a2)) (q (w 0xe04078807300ba 0x30540cb80590332 0x5c0a9822103b2 0x3f406280230ef2) (w 0x1408b8027000e 0x1e72003c00f0002 0x85404881170022 0x3c0038005079e))) (q (q (w 0x96c4c540098002 0x1de43ed81d9051a 0x311c3e6800d0fae 0x45c01080050f3a) (w 0x340bb8c02801b 0x260048001000e 0xf3c00480830f39 0x360038001004a)) (q (w 0x300c00281130105 0x2400680130f3a 0x72400a800f000e 0x8400e800f0002) (w 0x1a001c003000f 0x97466840098096 0x1d7c3e687d70ef2 0x1c17780050e3a)))) (q (q (w 0x239c3db8177022e 0x40108003191a 0x14646809a800b 0x22400080030012) (w 0x26b407f4005800e 0x15ec0db88371916 0x6c10884fd12c2 0x72400381f30016)) (q (w 0x60008003000a 0x8089000d 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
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
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h53 h59 h61 h80 h95 h117 h123 h128
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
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
  have u17 := (R (R Z4007 u53 53) u117 117)
  have u81 := (R (R Z4008 u53 53) u117 117)
  have u33 := (R (R Z4093 u53 53) u117 117)
  have u97 := (R (R Z4094 u53 53) u117 117)
  have u50 := (R (R Z4143 u53 53) u117 117)
  have u114 := (R (R Z4144 u53 53) u117 117)
  have good : Claims4 f s2574029 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u82 Z1007 82),Z2019,Z3222⟩,⟨Z315,Z1225,(R (R Z2191 u47 47) u59 59),Z3614⟩,⟨Z529,Z1437,Z2359,Z3868⟩,⟨(R Z721 u80 80),Z1763,(R (R Z2909 u119 119) u128 128),Z4050⟩⟩,⟨⟨(R u65 Z116 65),(R u18 Z1081 18),Z2047,Z3327⟩,⟨Z344,Z1288,Z2235,Z3661⟩,⟨Z561,(R (R Z1496 u95 95) u125 125),(R (R Z2459 u47 47) u64 64),Z3916⟩,⟨Z779,(R u34 Z1812 34),Z2969,Z4077⟩⟩,⟨⟨Z184,(R (R Z1153 u31 31) u55 55),Z2091,Z3452⟩,⟨(R u1 Z417 1),(R u82 Z1332 82),Z2267,Z3741⟩,⟨Z619,Z1534,(R u123 Z2640 123),Z3944⟩,⟨Z795,Z1880,(R u127 (R u123 Z3051 123) 127),(R (R Z4128 u53 53) u117 117)⟩⟩,⟨⟨(R u65 Z238 65),Z1197,(R u34 Z2135 34),Z3539⟩,⟨Z455,Z1400,(R (R Z2323 u111 111) u125 125),Z3823⟩,⟨Z656,(R (R Z1630 u31 31) u64 64),(R (R Z2778 u50 50) u53 53),Z3977⟩,⟨Z949,Z1958,(R u123 Z3106 123),Z4166⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z1012 82),Z2026,(R (R Z3226 u125 125) u128 128)⟩,⟨Z328,Z1229,(R u123 Z2199 123),Z3618⟩,⟨Z539,Z1442,Z2367,Z3896⟩,⟨Z735,Z1779,(R u61 Z2917 61),Z4059⟩⟩,⟨⟨(R u65 Z126 65),(R u18 Z1095 18),Z2054,Z3337⟩,⟨Z363,(R u18 Z1299 18),Z2252,Z3684⟩,⟨Z565,Z1500,(R (R (R Z2484 u80 80) u111 111) u128 128),Z3923⟩,⟨Z783,(R u98 Z1826 98),Z2997,Z4108⟩⟩,⟨⟨Z194,(R Z1176 u95 95),Z2103,Z3465⟩,⟨(R u1 Z424 1),Z1355,Z2272,Z3760⟩,⟨Z632,Z1539,Z2655,Z3951⟩,⟨(R u18 Z894 18),(R (R Z1903 u97 97) u117 117),(R u127 (R u123 Z3061 123) 127),Z4137⟩⟩,⟨⟨Z275,Z1210,(R u98 Z2151 98),Z3553⟩,⟨Z489,Z1407,(R Z2327 u125 125),Z3830⟩,⟨Z660,(R (R Z1654 u95 95) u128 128),(R (R Z2802 u114 114) u117 117),Z4030⟩,⟨(R Z966 u81 81),(R (R Z1983 u47 47) u55 55),(R u63 (R u61 Z3125 61) 63),(R Z966 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1051,Z2039,Z3317⟩,⟨Z333,Z1262,Z2223,Z3633⟩,⟨Z544,(R u61 Z1457 61),Z2371,Z3902⟩,⟨(R (R Z750 u31 31) u47 47),Z1791,(R u61 Z2931 61),Z4064⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1109 82),Z2060,Z3359⟩,⟨(R Z401 u80 80),(R u82 Z1316 82),Z2256,Z3697⟩,⟨Z605,Z1516,(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),Z3929⟩,⟨Z787,(R u98 Z1837 98),Z3010,Z4113⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z1181 u95 95) u119 119),(R Z2115 u97 97),Z3493⟩,⟨(R u65 Z440 65),(R (R Z1367 u31 31) u59 59),(R u61 Z2282 61),Z3764⟩,⟨Z646,Z1545,Z2678,Z3959⟩,⟨(R u82 Z910 82),(R u98 Z1932 98),Z3071,Z4155⟩⟩,⟨⟨(R Z298 u66 66),Z1214,(R u98 Z2158 98),Z3566⟩,⟨Z512,Z1423,Z2338,Z3849⟩,⟨Z671,(R u34 Z1723 34),(R (R Z2881 u55 55) u64 64),Z4039⟩,⟨(R u18 Z972 18),(R (R Z2005 u111 111) u119 119),(R u63 (R u61 Z3137 61) 63),(R u18 Z972 18)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z1071 u81 81) u117 117),Z2043,Z3321⟩,⟨Z340,Z1274,Z2229,Z3641⟩,⟨Z550,Z1479,Z2380,Z3909⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R u34 Z1800 34),(R u123 Z2954 123),Z4070⟩⟩,⟨⟨Z172,(R u82 Z1121 82),Z2068,Z3434⟩,⟨(R Z405 u80 80),(R u82 Z1325 82),Z2261,Z3719⟩,⟨Z615,Z1529,(R (R Z2615 u55 55) u59 59),(R (R Z3935 u53 53) u117 117)⟩,⟨Z791,Z1850,(R Z3017 u114 114),Z4120⟩⟩,⟨⟨(R u65 Z231 65),Z1190,(R u34 Z2125 34),Z3505⟩,⟨(R u65 Z447 65),(R Z1388 u95 95),Z2307,Z3789⟩,⟨Z651,Z1606,Z2691,Z3971⟩,⟨Z935,(R u98 Z1942 98),(R (R Z3096 u59 59) u64 64),(R (R Z4159 u53 53) u117 117)⟩⟩,⟨⟨Z308,Z1218,Z2166,Z3578⟩,⟨Z522,Z1430,Z2354,Z3861⟩,⟨Z692,(R u98 Z1739 98),Z2898,(R (R Z4045 u53 53) u117 117)⟩,⟨(R u18 Z986 18),(R (R Z2010 u111 111) u119 119),(R u61 Z3184 61),(R u18 Z986 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u82 Z1008 82),Z2020,Z3223⟩,⟨Z317,Z1226,(R (R Z2193 u47 47) u59 59),Z3615⟩,⟨Z530,Z1438,Z2361,Z3875⟩,⟨Z722,Z1764,(R (R Z2910 u119 119) u128 128),Z4054⟩⟩,⟨⟨(R u65 Z117 65),(R u18 Z1082 18),Z2051,Z3328⟩,⟨Z345,(R u18 Z1290 18),Z2240,Z3670⟩,⟨Z562,(R (R Z1497 u95 95) u125 125),(R (R Z2460 u47 47) u64 64),Z3917⟩,⟨Z780,(R u34 Z1813 34),Z2981,Z4078⟩⟩,⟨⟨Z186,(R (R Z1154 u31 31) u55 55),Z2096,Z3460⟩,⟨(R u1 Z420 1),(R u82 Z1334 82),Z2268,Z3745⟩,⟨Z620,Z1535,(R Z2643 u119 119),Z3945⟩,⟨Z796,Z1887,(R u127 (R u123 Z3055 123) 127),Z4130⟩⟩,⟨⟨(R u65 Z239 65),Z1199,(R u34 Z2137 34),Z3540⟩,⟨Z471,Z1401,(R Z2324 u111 111),Z3826⟩,⟨Z657,(R (R Z1631 u31 31) u64 64),Z2793,Z3979⟩,⟨Z950,Z1965,Z3111,Z4167⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1021,Z2028,(R (R Z3227 u125 125) u128 128)⟩,⟨Z330,Z1234,Z2211,Z3619⟩,⟨Z541,Z1444,Z2368,Z3897⟩,⟨(R (R Z747 u31 31) u47 47),Z1781,(R u61 Z2918 61),(R (R Z4060 u53 53) u117 117)⟩⟩,⟨⟨(R u65 Z127 65),(R u82 Z1103 82),Z2055,Z3339⟩,⟨Z374,(R u18 Z1303 18),Z2253,Z3686⟩,⟨Z588,Z1503,(R (R (R Z2485 u80 80) u111 111) u128 128),Z3924⟩,⟨Z784,(R u98 Z1827 98),Z2998,(R (R Z4109 u53 53) u117 117)⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1177 u95 95) u119 119),Z2109,Z3467⟩,⟨(R u1 Z426 1),(R (R Z1363 u31 31) u59 59),Z2273,Z3761⟩,⟨Z634,Z1540,Z2656,Z3952⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1905,(R u127 (R u123 Z3062 123) 127),Z4139⟩⟩,⟨⟨Z287,Z1211,(R u98 Z2152 98),Z3559⟩,⟨Z497,Z1412,(R (R Z2328 u111 111) u125 125),Z3831⟩,⟨Z663,(R (R (R Z1655 u80 80) u95 95) u128 128),(R (R Z2804 u114 114) u117 117),Z4034⟩,⟨(R Z967 u81 81),(R (R Z1984 u47 47) u55 55),(R u63 (R u61 Z3127 61) 63),(R Z967 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1052,Z2040,Z3318⟩,⟨Z334,Z1267,Z2224,Z3635⟩,⟨Z545,(R u61 Z1465 61),Z2374,Z3903⟩,⟨Z761,(R Z1794 u97 97),(R u123 Z2941 123),Z4067⟩⟩,⟨⟨Z139,(R u82 Z1113 82),Z2063,Z3395⟩,⟨Z402,(R u82 Z1319 82),Z2257,Z3703⟩,⟨(R Z612 u80 80),Z1525,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3930⟩,⟨Z788,(R u98 Z1838 98),(R Z3013 u114 114),Z4115⟩⟩,⟨⟨(R u65 Z225 65),Z1182,Z2117,Z3495⟩,⟨(R u65 Z441 65),(R u123 Z1371 123),(R u61 Z2286 61),Z3774⟩,⟨Z647,Z1546,Z2679,Z3964⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1936 98),(R (R Z3092 u59 59) u64 64),Z4156⟩⟩,⟨⟨Z300,Z1215,(R u98 Z2160 98),Z3572⟩,⟨Z513,Z1424,Z2342,Z3854⟩,⟨Z676,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2883 u55 55) u64 64),Z4040⟩,⟨(R u18 Z973 18),(R Z2006 u111 111),(R u63 (R u61 Z3140 61) 63),(R u18 Z973 18)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1072 u81 81) u117 117),Z2044,Z3323⟩,⟨Z341,Z1280,Z2230,Z3642⟩,⟨Z551,Z1481,Z2435,Z3912⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R u34 Z1802 34),(R Z2963 u125 125),Z4073⟩⟩,⟨⟨Z174,Z1129,Z2077,Z3437⟩,⟨Z406,(R u82 Z1328 82),Z2262,Z3721⟩,⟨(R Z616 u80 80),Z1530,(R (R Z2616 u55 55) u59 59),Z3936⟩,⟨Z792,Z1852,(R u127 (R u123 Z3045 123) 127),Z4122⟩⟩,⟨⟨(R u65 Z232 65),Z1191,(R u34 Z2128 34),Z3506⟩,⟨(R u65 Z449 65),Z1394,Z2309,Z3794⟩,⟨Z652,Z1623,Z2692,Z3972⟩,⟨(R Z938 u17 17),(R u98 Z1943 98),(R u123 Z3100 123),(R (R Z4160 u53 53) u117 117)⟩⟩,⟨⟨Z309,Z1222,Z2170,Z3579⟩,⟨Z524,Z1432,Z2356,Z3863⟩,⟨Z704,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2901,Z4046⟩,⟨(R u82 Z997 82),Z2011,(R u61 Z3187 61),(R u82 Z997 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1009 82),Z2021,(R (R Z3224 u125 125) u128 128)⟩,⟨Z318,Z1227,(R (R Z2195 u47 47) u59 59),Z3616⟩,⟨Z531,Z1439,Z2363,Z3881⟩,⟨(R Z723 u80 80),(R Z1769 u33 33),(R Z2911 u128 128),Z4055⟩⟩,⟨⟨(R u65 Z118 65),(R u18 Z1087 18),Z2052,Z3333⟩,⟨Z346,(R u18 Z1293 18),Z2242,Z3680⟩,⟨Z563,(R Z1498 u125 125),(R Z2461 u64 64),Z3918⟩,⟨Z781,(R u34 Z1814 34),(R Z2990 u50 50),Z4104⟩⟩,⟨⟨Z187,(R (R Z1155 u31 31) u55 55),Z2097,Z3463⟩,⟨(R u1 Z421 1),Z1341,Z2269,Z3756⟩,⟨Z621,Z1536,Z2647,Z3946⟩,⟨Z797,Z1893,(R u127 (R u123 Z3056 123) 127),Z4135⟩⟩,⟨⟨Z255,Z1200,(R u98 Z2145 98),Z3542⟩,⟨Z472,Z1403,(R (R Z2325 u111 111) u125 125),Z3828⟩,⟨Z658,Z1643,Z2794,Z4019⟩,⟨Z951,(R (R Z1979 u47 47) u55 55),Z3112,Z951⟩⟩⟩,⟨⟨⟨Z88,Z1023,Z2031,(R Z3228 u125 125)⟩,⟨Z331,Z1235,(R u123 Z2212 123),Z3620⟩,⟨Z542,Z1447,Z2369,Z3900⟩,⟨(R (R Z748 u31 31) u47 47),Z1789,(R u61 Z2919 61),Z4062⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1107 82),Z2056,Z3352⟩,⟨Z377,(R u18 Z1306 18),Z2254,Z3688⟩,⟨Z590,Z1512,(R (R (R Z2486 u80 80) u111 111) u128 128),Z3925⟩,⟨Z785,(R u98 Z1828 98),Z3003,Z4110⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1179 u95 95) u119 119),(R Z2112 u97 97),Z3488⟩,⟨(R u65 Z434 65),(R (R Z1364 u31 31) u59 59),Z2274,Z3762⟩,⟨Z643,Z1541,(R Z2670 u50 50),(R (R Z3956 u53 53) u117 117)⟩,⟨(R u82 Z906 82),(R u34 Z1916 34),(R u127 (R u123 Z3063 123) 127),(R (R Z4153 u53 53) u117 117)⟩⟩,⟨⟨Z288,Z1212,(R u98 Z2154 98),Z3560⟩,⟨(R Z509 u66 66),Z1413,Z2329,Z3832⟩,⟨Z664,(R (R (R Z1656 u80 80) u95 95) u128 128),Z2859,Z4035⟩,⟨Z970,Z1988,(R u63 (R u61 Z3128 61) 63),Z970⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1057,Z2041,Z3319⟩,⟨Z335,Z1268,Z2226,Z3637⟩,⟨Z546,(R u61 Z1466 61),Z2375,Z3906⟩,⟨(R (R Z772 u80 80) u111 111),(R Z1796 u97 97),(R u123 Z2942 123),Z4068⟩⟩,⟨⟨Z141,(R u82 Z1115 82),Z2064,Z3397⟩,⟨(R Z403 u80 80),(R u82 Z1322 82),Z2258,Z3706⟩,⟨(R Z613 u80 80),Z1527,(R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117),Z3931⟩,⟨Z789,(R u98 Z1839 98),(R Z3015 u114 114),Z4118⟩⟩,⟨⟨(R u65 Z226 65),Z1184,(R u34 Z2119 34),Z3496⟩,⟨(R u65 Z443 65),(R u123 Z1382 123),(R u61 Z2295 61),Z3784⟩,⟨Z648,Z1547,Z2680,Z3966⟩,⟨Z917,(R u98 Z1937 98),(R (R Z3093 u59 59) u64 64),Z4157⟩⟩,⟨⟨Z302,Z1216,(R u98 Z2161 98),Z3575⟩,⟨Z518,Z1425,Z2344,Z3858⟩,⟨Z678,(R u98 Z1735 98),(R (R Z2884 u55 55) u64 64),Z4041⟩,⟨(R u18 Z981 18),(R (R Z2008 u111 111) u119 119),Z3177,(R u18 Z981 18)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z1074 u81 81) u117 117),Z2045,Z3324⟩,⟨Z342,(R Z1282 u81 81),Z2231,Z3649⟩,⟨Z555,Z1490,(R (R Z2456 u47 47) u64 64),(R (R Z3913 u53 53) u117 117)⟩,⟨(R (R Z776 u95 95) u111 111),(R u34 Z1803 34),Z2965,(R (R Z4074 u53 53) u117 117)⟩⟩,⟨⟨Z175,Z1135,Z2080,Z3439⟩,⟨(R u1 Z411 1),(R u82 Z1329 82),Z2265,Z3722⟩,⟨(R Z617 u80 80),Z1532,(R (R Z2619 u55 55) u59 59),Z3938⟩,⟨Z793,Z1854,(R u127 (R u123 Z3049 123) 127),Z4124⟩⟩,⟨⟨(R u65 Z233 65),Z1192,(R u34 Z2131 34),Z3521⟩,⟨(R u65 Z450 65),Z1395,Z2311,Z3799⟩,⟨Z653,(R (R Z1628 u31 31) u64 64),(R Z2697 u114 114),Z3975⟩,⟨(R Z940 u17 17),(R u98 Z1948 98),(R u123 Z3101 123),(R (R Z4161 u53 53) u117 117)⟩⟩,⟨⟨Z310,Z1223,Z2172,Z3602⟩,⟨Z525,Z1433,Z2357,Z3864⟩,⟨(R Z719 u80 80),Z1746,(R (R Z2906 u119 119) u128 128),Z4048⟩,⟨(R u82 Z998 82),Z2013,Z3220,(R u82 Z998 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1011 82),Z2025,(R (R Z3225 u125 125) u128 128)⟩,⟨Z320,Z1228,(R (R Z2196 u47 47) u59 59),Z3617⟩,⟨Z532,Z1440,Z2365,Z3895⟩,⟨Z724,Z1777,Z2912,Z4056⟩⟩,⟨⟨(R u65 Z125 65),(R u18 Z1089 18),Z2053,Z3335⟩,⟨Z349,(R u18 Z1297 18),Z2250,Z3683⟩,⟨Z564,(R (R Z1499 u95 95) u125 125),(R (R Z2482 u111 111) u128 128),Z3919⟩,⟨Z782,(R u34 Z1815 34),Z2992,Z4105⟩⟩,⟨⟨(R Z190 u66 66),Z1158,Z2102,Z3464⟩,⟨(R u1 Z423 1),Z1349,Z2270,Z3758⟩,⟨Z622,Z1538,Z2652,Z3949⟩,⟨(R u18 Z891 18),(R (R Z1901 u97 97) u117 117),(R u127 (R u123 Z3057 123) 127),(R (R Z4136 u53 53) u117 117)⟩⟩,⟨⟨Z262,Z1202,(R u98 Z2148 98),Z3543⟩,⟨(R Z483 u2 2),Z1404,(R (R Z2326 u111 111) u125 125),Z3829⟩,⟨Z659,(R (R Z1653 u80 80) u95 95),Z2799,(R (R Z4029 u53 53) u117 117)⟩,⟨Z960,(R (R Z1982 u47 47) u55 55),(R Z3123 u128 128),Z960⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z1048 u17 17) u53 53),Z2034,(R Z3229 u128 128)⟩,⟨Z332,(R Z1260 u17 17),(R Z2218 u111 111),Z3632⟩,⟨Z543,(R u61 Z1454 61),Z2370,Z3901⟩,⟨(R (R Z749 u31 31) u47 47),Z1790,(R u61 Z2929 61),Z4063⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1108 82),Z2057,Z3357⟩,⟨Z378,Z1311,Z2255,Z3690⟩,⟨Z594,Z1514,(R (R (R (R Z2513 u17 17) u33 33) u50 50) u53 53),Z3928⟩,⟨Z786,(R u98 Z1836 98),Z3004,Z4112⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1180 u95 95) u119 119),(R Z2114 u97 97),Z3489⟩,⟨(R u65 Z437 65),(R (R Z1366 u31 31) u59 59),Z2276,Z3763⟩,⟨Z645,Z1542,(R Z2671 u50 50),Z3957⟩,⟨(R u82 Z907 82),(R u34 Z1922 34),(R u123 Z3068 123),Z4154⟩⟩,⟨⟨(R Z296 u66 66),Z1213,(R u98 Z2157 98),Z3561⟩,⟨(R Z510 u66 66),Z1421,Z2333,Z3848⟩,⟨Z666,(R (R (R Z1657 u80 80) u95 95) u128 128),(R (R Z2880 u55 55) u64 64),Z4038⟩,⟨(R u18 Z971 18),Z1997,(R u63 (R u61 Z3136 61) 63),(R u18 Z971 18)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1063,Z2042,Z3320⟩,⟨Z336,Z1273,Z2228,Z3639⟩,⟨Z547,Z1478,Z2377,Z3908⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),Z1799,Z2948,Z4069⟩⟩,⟨⟨(R Z165 u2 2),(R u82 Z1120 82),Z2067,Z3420⟩,⟨(R Z404 u80 80),(R u82 Z1323 82),Z2259,Z3716⟩,⟨(R Z614 u80 80),Z1528,Z2604,Z3934⟩,⟨Z790,(R u98 Z1840 98),(R Z3016 u114 114),(R (R Z4119 u53 53) u117 117)⟩⟩,⟨⟨(R u65 Z227 65),Z1187,(R u34 Z2122 34),Z3500⟩,⟨(R u65 Z446 65),(R u123 Z1383 123),(R Z2298 u47 47),Z3787⟩,⟨Z650,Z1552,Z2690,Z3969⟩,⟨Z922,(R u98 Z1938 98),(R (R Z3094 u59 59) u64 64),(R (R Z4158 u53 53) u117 117)⟩⟩,⟨⟨Z305,Z1217,(R u98 Z2163 98),Z3577⟩,⟨Z519,Z1428,Z2345,Z3860⟩,⟨Z690,(R u98 Z1736 98),Z2897,Z4044⟩,⟨(R u18 Z983 18),(R (R Z2009 u111 111) u119 119),(R u61 Z3183 61),(R u18 Z983 18)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1076,Z2046,Z3325⟩,⟨Z343,(R Z1285 u81 81),Z2233,Z3651⟩,⟨Z556,(R (R Z1495 u95 95) u125 125),(R (R Z2458 u47 47) u64 64),Z3914⟩,⟨Z778,(R u34 Z1811 34),Z2968,Z4075⟩⟩,⟨⟨Z176,(R (R Z1151 u31 31) u55 55),(R Z2089 u33 33),Z3445⟩,⟨(R u1 Z414 1),(R u82 Z1331 82),Z2266,Z3724⟩,⟨Z618,Z1533,Z2630,Z3940⟩,⟨Z794,(R (R Z1877 u33 33) u53 53),(R u127 (R u123 Z3050 123) 127),Z4127⟩⟩,⟨⟨(R u65 Z237 65),Z1196,(R u34 Z2134 34),Z3536⟩,⟨(R u65 Z452 65),Z1399,Z2320,Z3813⟩,⟨Z654,(R (R Z1629 u31 31) u64 64),Z2753,(R (R Z3976 u53 53) u117 117)⟩,⟨Z948,(R u98 Z1950 98),(R u123 Z3105 123),Z4163⟩⟩,⟨⟨Z314,Z1224,Z2179,Z3613⟩,⟨Z528,Z1436,Z2358,Z3866⟩,⟨(R Z720 u80 80),Z1751,(R (R Z2907 u119 119) u128 128),Z4049⟩,⟨(R u82 Z1000 82),Z2016,Z3221,(R u82 Z1000 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
