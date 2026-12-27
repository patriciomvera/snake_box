import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s2573637 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 126453501706256) (lf 141838208024582) (lf 141838208024582)) (lf 53328528793629) (lf 9298023808194401697948) (lf 1884387)) (node (node (lf 43432789794827) (lf 131953878499386) (lf 43432789794827) (lf 43432789794827)) (lf 11342766217) (lf 119860459298954) (lf 1666395090623021106)) (node (lf 117110136316053) (lf 106114751783081) (lf 12470512451469814947858) (lf 3227907)) (node (lf 50029859659787) (lf 35737953558569) (lf 136903762043081) (lf 3162439))) (node (node (node (lf 13355786375) (lf 131951596797976) (lf 13355786375) (lf 13355786375)) (lf 53330676293649) (lf 869298094524989600) (lf 1908841)) (node (node (lf 113810124955783) (lf 1687630) (lf 113810124955783) (lf 113810124955783)) (lf 95669055742090) (lf 8707854109071898132620) (lf 136905641320661)) (node (lf 118207768879251) (lf 63225610002451) (lf 1089990970954113170) (lf 3211543)) (node (lf 120409073901723) (lf 136901614297241) (lf 121510733439179) (lf 3539291))) (node (node (node (lf 900812294652502150) (lf 102265185058846) (lf 900812294652502150) (lf 900812294652502150)) (lf 123705863905425) (lf 127008023109831) (lf 68727060930605)) (node (node (lf 114910844559497) (lf 138553095848026) (lf 114910844559497) (lf 114910844559497)) (lf 15906218125) (lf 114363102445710) (lf 16712016057)) (node (lf 7896026202252887867526) (lf 1089973376620322962) (lf 9003002018649834406036) (lf 3211559)) (node (lf 121506572230805) (lf 1414162721943142426) (lf 68725987057741) (lf 3359091))) (node (node (node (lf 13624500363) (lf 113261912113206) (lf 13624500363) (lf 13624500363)) (lf 100617059360903) (lf 15638012103) (lf 7584194609)) (node (node (lf 10134659219) (lf 136355548954736) (lf 10134659219) (lf 10134659219)) (lf 96768768655502) (lf 114912858284177) (lf 1139544861982818492)) (node (lf 6789122479188201341064) (lf 1499191) (lf 1777753) (lf 3391803)) (node (lf 1302559) (lf 68723839311925) (lf 9298154428528259072156) (lf 3391869)))) (node (node (node (node (lf 9799024774) (lf 138548129792016) (lf 9799024774) (lf 9799024774)) (lf 35736342749201) (lf 1581121) (lf 7047274567)) (node (node (lf 96216999387275) (lf 113262583201856) (lf 96216999387275) (lf 96216999387275)) (lf 15637815465) (lf 6241787981) (lf 133605898215603)) (node (lf 1237015) (lf 132504104607919) (lf 118211795902611) (lf 3318163)) (node (lf 87421711769739) (lf 66524279136281) (lf 136903762026649) (lf 3342667))) (node (node (node (lf 11208417415) (lf 86871887822876) (lf 11208417415) (lf 11208417415)) (lf 88521357598865) (lf 1679561) (lf 13282160193960348811304)) (node (node (lf 7600770206283894702214) (lf 138552290541646) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 4094009387) (lf 44535523106831) (lf 134706483601589)) (node (lf 100615582834823) (lf 100617462112403) (lf 7852499029) (lf 3490077)) (node (lf 8043492070650799079562) (lf 136902151184537) (lf 120960977617098) (lf 3440993))) (node (node (node (lf 2885902347) (lf 123155906297886) (lf 2885902347) (lf 2885902347)) (lf 160532187676712) (lf 963883583378350214) (lf 138554573168844)) (node (node (lf 7674638247921714299016) (lf 133055940280416) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 26941189316623) (lf 53331750412361) (lf 2072701)) (node (lf 84628054252200188107210760) (lf 4094107701) (lf 12617969311018801217558) (lf 3359023)) (node (lf 103914654638221) (lf 102816351084699) (lf 123709890977949) (lf 3539315))) (node (node (node (lf 112709673787531) (lf 126456051843126) (lf 112709673787531) (lf 112709673787531)) (lf 819750800968704134) (lf 14027399305) (lf 62129722695729)) (node (lf 10403111059) (lf 35737416622121) (lf 123709085556881) (lf 2072769)) (node (lf 7969822190145161576584) (lf 1396146124410372118) (lf 53332287348761) (lf 3350935)) (node (lf 88521357615255) (lf 106115557187757) (lf 1585320401323098144) (lf 3539325)))) (node (node (node (node (lf 1543626759) (lf 102264782405656) (lf 1543626759) (lf 1543626759)) (lf 35736342732825) (lf 1441187618913386528) (lf 128108608643239)) (node (node (lf 113809185431687) (lf 1572928) (lf 113809185431687) (lf 113809185431687)) (lf 8560118009301034123400) (lf 14027432139) (lf 1099011914909499570)) (node (lf 30238650327059) (lf 106114751733905) (lf 133605361377491) (lf 3482023)) (node (lf 120407060603027) (lf 94300641436780481642561560) (lf 9150593986187843240136) (lf 3408215))) (node (node (node (lf 84122371432583) (lf 113260167282716) (lf 84122371432583) (lf 84122371432583)) (lf 123705863954577) (lf 1630279) (lf 136904835915977)) (node (node (lf 82209907429036952849072140) (lf 131955757547606) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 11879686315) (lf 5302181903) (lf 2039929)) (node (lf 118208171532435) (lf 133602810945683) (lf 14832804051) (lf 3490079)) (node (lf 8043618172539877081226) (lf 9150449853405433594008) (lf 120410617757850) (lf 3539297))) (node (node (node (lf 10403029131) (lf 136350046027806) (lf 10403029131) (lf 10403029131)) (lf 12081004712) (lf 1646665) (lf 925775)) (node (node (lf 1204243) (lf 131956831289446) (lf 1204243) (lf 1204243)) (lf 3154436111) (lf 53331750395921) (lf 1711436585662906428)) (node (lf 119307280507017) (lf 12148170901) (lf 119311441748119) (lf 3359031)) (node (lf 121508719730837) (lf 103366643761306) (lf 121510733389981) (lf 3408249))) (node (node (node (lf 112710479126669) (lf 138550679928886) (lf 112710479126669) (lf 112710479126669)) (lf 1384489) (lf 8560262142083443769480) (lf 132506789224625)) (node (lf 14161240211) (lf 35737416605713) (lf 132506252353681) (lf 1974497)) (node (lf 32437673631771) (lf 828762948696850582) (lf 66526963769417) (lf 3506497)) (node (lf 87971601793174) (lf 103916399599773) (lf 15101305041) (lf 86871082516496)))) (node (node (node (node (lf 4765048839) (lf 119856968712216) (lf 4765048839) (lf 4765048839)) (lf 53330676293661) (lf 12953559201) (lf 127558852821158)) (node (node (lf 96217938911371) (lf 138551351017536) (lf 96217938911371) (lf 96217938911371)) (lf 96218878664843) (lf 14832771277) (lf 66528306159701)) (node (lf 47832447049751) (lf 8855301943827497287824) (lf 1089990970954121427) (lf 3244303)) (node (lf 102815008776339) (lf 106115288719529) (lf 1558296054712647754) (lf 3359067))) (node (node (node (lf 110511187370119) (lf 131951865233436) (lf 110511187370119) (lf 110511187370119)) (lf 123705863938201) (lf 127007486189767) (lf 1117020816129196200)) (node (node (lf 97316510998665) (lf 126458467762266) (lf 97316510998665) (lf 97316510998665)) (lf 11879686285) (lf 113813078204559) (lf 1693419987324829752)) (node (lf 118209782210711) (lf 133603213598867) (lf 16443449557) (lf 3260709)) (node (lf 85837127663781805736280076) (lf 32439015923739) (lf 68725987057755) (lf 3309929))) (node (node (node (lf 11476787339) (lf 1425454) (lf 11476787339) (lf 11476787339)) (lf 96218610196615) (lf 5436416009) (lf 647215)) (node (node (lf 1812127763) (lf 1982578) (lf 1812127763) (lf 1812127763)) (lf 97318524477583) (lf 132505178595533) (lf 16980549821)) (node (lf 119307280490633) (lf 16443187381) (lf 118761685926038) (lf 3522871)) (node (lf 8117414157133615939732) (lf 68723839311931) (lf 139103053652125) (lf 3539321))) (node (node (node (lf 1171471) (lf 119859250413626) (lf 1171471) (lf 1171471)) (lf 7046897705) (lf 113813212455051) (lf 64329148424243)) (node (lf 86321931657363) (lf 62126769446929) (lf 1728595) (lf 3162371)) (node (lf 50031738724379) (lf 100617260679318) (lf 119311441764505) (lf 3195205)) (node (lf 1318945) (lf 106115557073053) (lf 15101206689) (lf 105562780467216))))) (node (node (node (node (node (lf 1138823) (lf 1179664) (lf 1138823) (lf 1138823)) (lf 18144022437905) (lf 9298023808194401632412) (lf 1982691)) (node (node (lf 43432789794823) (lf 133053390143546) (lf 43432789794823) (lf 43432789794823)) (lf 15637749927) (lf 119860593516682) (lf 134706483716307)) (node (lf 117110136348821) (lf 97318524493969) (lf 12470512453668838203410) (lf 3260675)) (node (lf 50031738740763) (lf 35737953558553) (lf 119311441666201) (lf 3211591))) (node (node (node (lf 10134610055) (lf 133051108442136) (lf 10134610055) (lf 10134610055)) (lf 88521357631641) (lf 630857) (lf 66528037642343)) (node (node (lf 113811198697607) (lf 131955220676686) (lf 113811198697607) (lf 113811198697607)) (lf 102266125508746) (lf 1695823) (lf 136905641320629)) (node (lf 87421443301511) (lf 11289920813158069854226) (lf 1744981) (lf 3375385)) (node (lf 120409073868947) (lf 106115288703129) (lf 121510733439131) (lf 3318163))) (node (node (node (lf 1138699) (lf 105563719991326) (lf 1138699) (lf 1138699)) (lf 8265006124671624773776) (lf 118211393151111) (lf 68726792233005)) (node (node (lf 114910844690577) (lf 126458870415456) (lf 114910844690577) (lf 114910844690577)) (lf 8707709976289488486540) (lf 113813011087502) (lf 16711884985)) (node (lf 7896026205551422750854) (lf 1482805) (lf 1761367) (lf 3309863)) (node (lf 103914386186381) (lf 103916399648939) (lf 68725987057693) (lf 3391859))) (node (node (node (lf 7453250302387237781643) (lf 117659958689846) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 127005875364007) (lf 13490512009) (lf 7584161873)) (node (node (lf 10403094675) (lf 138554572243056) (lf 10403094675) (lf 10403094675)) (lf 96218677297294) (lf 132506252353743) (lf 2072825)) (node (lf 7969714099905612644488) (lf 1396146674501828646) (lf 53332287348821) (lf 3440955)) (node (lf 1288047087694594070) (lf 68723839311917) (lf 9298167940976408625308) (lf 3416479)))) (node (node (node (node (lf 1105927) (lf 85772107743256) (lf 1105927) (lf 1105927)) (lf 53328528793617) (lf 35738222010417) (lf 7047274535)) (node (node (lf 113809185431691) (lf 119859653066816) (lf 113809185431691) (lf 113809185431691)) (lf 12416524425) (lf 7315529805) (lf 134156727894226)) (node (lf 30238650343447) (lf 132503030849681) (lf 133605361361107) (lf 3326211)) (node (lf 102815008792731) (lf 66524816023605) (lf 123709622395033) (lf 3162451))) (node (node (node (lf 13355901063) (lf 100066027552796) (lf 13355901063) (lf 13355901063)) (lf 106113677910169) (lf 1745097) (lf 136905372803303)) (node (node (lf 7600842263877932630150) (lf 119861129461846) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 7315234859) (lf 5436465167) (lf 1135043461982863572)) (node (lf 118207768879239) (lf 133602945179827) (lf 6241820693) (lf 3359007)) (node (lf 8043618172539944263826) (lf 136901614182553) (lf 990912328639266970) (lf 3473761))) (node (node (node (lf 5033385995) (lf 126454441230366) (lf 5033385995) (lf 5033385995)) (lf 1417385) (lf 1035941177416278150) (lf 138554573168812)) (node (node (lf 7674638256168252850316) (lf 136354475212896) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 3288719399) (lf 62128917192783) (lf 68727329235005)) (node (lf 101715094462613) (lf 7852204085) (lf 1540279456911474710) (lf 3162419)) (node (lf 121508719763613) (lf 846779546229620890) (lf 139103053766869) (lf 3309941))) (node (node (node (lf 95118293049483) (lf 1490998) (lf 95118293049483) (lf 95118293049483)) (lf 1035923583082487942) (lf 15638143177) (lf 16175177961)) (node (lf 12013723795) (lf 35737416622097) (lf 132505178579089) (lf 2040049)) (node (lf 7969822190145161560200) (lf 101717107957911) (lf 66526426882121) (lf 3375425)) (node (lf 87421577519247) (lf 106115557187741) (lf 1585320401323032608) (lf 3383707)))) (node (node (node (node (lf 2617368583) (lf 105563317338136) (lf 2617368583) (lf 2617368583)) (lf 53328528777241) (lf 1441187618644951072) (lf 128108608413863)) (node (node (lf 96217938927759) (lf 131954281152576) (lf 96217938927759) (lf 96217938927759)) (lf 1400875) (lf 14832738507) (lf 133605831098546)) (node (lf 47830836371475) (lf 132504104607889) (lf 120410953375891) (lf 3514795)) (node (lf 102814874558603) (lf 106115288719541) (lf 9150593986187708924056) (lf 3424599))) (node (node (node (lf 92918464454791) (lf 119857237147676) (lf 92918464454791) (lf 92918464454791)) (lf 123708011454623) (lf 56630687948871) (lf 136904835915945)) (node (node (lf 88520417992841) (lf 136353804124246) (lf 88520417992841) (lf 88520417992841)) (lf 12684992683) (lf 114912858300615) (lf 1693419988130267224)) (node (lf 118209782145171) (lf 102816619585683) (lf 16443416787) (lf 3522847)) (node (lf 1286173) (lf 9150449853405433495704) (lf 1810525) (lf 3228003))) (node (node (node (lf 11476770955) (lf 138549069316126) (lf 11476770955) (lf 11476770955)) (lf 1368103) (lf 5436416071) (lf 925743)) (node (node (lf 1543675923) (lf 136354877866086) (lf 1543675923) (lf 1543675923)) (lf 11142049619144025096206) (lf 53331750363153) (lf 1711436585126035516)) (node (lf 119309428007063) (lf 16443154611) (lf 119311441649815) (lf 3408183)) (node (lf 121508719730829) (lf 102816283967642) (lf 123709890928797) (lf 3424633))) (node (node (node (lf 774704907479523466) (lf 105565599039546) (lf 774704907479523466) (lf 774704907479523466)) (lf 3825541159) (lf 1663051) (lf 16174948529)) (node (lf 14161436819) (lf 62126769446957) (lf 8265082710607389065360) (lf 1974465)) (node (lf 50029859676187) (lf 101167352135846) (lf 66526963769369) (lf 3522881)) (node (lf 87971601793166) (lf 139100906021037) (lf 15101304993) (lf 95667175669776)))) (node (node (node (node (lf 9597689991) (lf 123155503644696) (lf 9597689991) (lf 9597689991)) (lf 35736342700049) (lf 12953526449) (lf 1044962122311188646)) (node (node (lf 113810124955787) (lf 119860592590926) (lf 113810124955787) (lf 113810124955787)) (lf 102815948431499) (lf 15906513101) (lf 68727329415253)) (node (lf 84022336846697872777953286) (lf 8855301943827363070096) (lf 981902380739747986) (lf 3457297)) (node (lf 120407194820755) (lf 106115288719513) (lf 1558296054712647706) (lf 3391835))) (node (node (node (lf 92919001391241) (lf 136349911810076) (lf 92919001391241) (lf 92919001391241)) (lf 106113677893777) (lf 113812943986823) (lf 1117024664621220008)) (node (node (lf 114908697043081) (lf 1785946) (lf 114908697043081) (lf 114908697043081)) (lf 15906250925) (lf 114363102478534) (lf 16712114393)) (node (lf 118209782145159) (lf 837769598330101906) (lf 14564368533) (lf 3309861)) (node (lf 121506840682651) (lf 1414163272303001642) (lf 53332555816989) (lf 3244397))) (node (node (node (lf 13624270987) (lf 131953073193006) (lf 13624270987) (lf 13624270987)) (lf 127005338443943) (lf 7047028745) (lf 1974385)) (node (node (lf 5570224147) (lf 2031736) (lf 5570224147) (lf 5570224147)) (lf 96218744414351) (lf 114912858316945) (lf 16980353213)) (node (lf 119309428007061) (lf 12685058197) (lf 972895731106496662) (lf 3211577)) (node (lf 8117414157133615939724) (lf 68723570860085) (lf 9298167940976811344076) (lf 3187075))) (node (node (node (lf 17043571204103) (lf 123157785346106) (lf 17043571204103) (lf 17043571204103)) (lf 7046766601) (lf 120410282221707) (lf 1666395641519816786)) (node (lf 99516071190675) (lf 106114751783085) (lf 50033618231379) (lf 3187075)) (node (lf 32437673615379) (lf 1515577) (lf 123709622509769) (lf 3260741)) (node (lf 18144022470681) (lf 139101174472861) (lf 1013430876934635680) (lf 113259361976336))))) (node (node (node (node (node (lf 1204359) (lf 131951059927056) (lf 1204359) (lf 1204359)) (lf 35736342749209) (lf 9298010295745849426076) (lf 1892455)) (node (node (lf 81605370723237347941498886) (lf 136351925076026) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 12416589993) (lf 1679437) (lf 134706483716275)) (node (lf 954862087250813074) (lf 132503030849705) (lf 120410953392339) (lf 3285391)) (node (lf 50031738707979) (lf 66524816023607) (lf 136903762043033) (lf 3342663))) (node (node (node (lf 11208351879) (lf 136349643374616) (lf 11208351879) (lf 11208351879)) (lf 88521357631633) (lf 696393) (lf 66527500755017)) (node (node (lf 113811198828687) (lf 133054732320846) (lf 113811198828687) (lf 113811198828687)) (lf 1417261) (lf 5436465227) (lf 139104664576213)) (node (lf 100615985504407) (lf 11289920815357093109778) (lf 6241820755) (lf 3490073)) (node (lf 120409073868939) (lf 136901614280857) (lf 121510733373595) (lf 3375457))) (node (node (node (lf 1006739467) (lf 113260301500446) (lf 1006739467) (lf 1006739467)) (lf 8265006124671624741008) (lf 127007486173319) (lf 1639371844329504812)) (node (node (lf 6493974569610265067656) (lf 1835104) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1433647) (lf 1712209) (lf 136904835801273)) (node (lf 1253401) (lf 3825639475) (lf 48934106587159) (lf 3162411)) (node (lf 121506572230797) (lf 103916399648923) (lf 123709890978005) (lf 3424627))) (node (node (node (lf 1155085) (lf 119858981978166) (lf 1155085) (lf 1155085)) (lf 127005338427527) (lf 14564335817) (lf 7584161841)) (node (node (lf 12013707411) (lf 138554706460786) (lf 12013707411) (lf 12013707411)) (lf 1450033) (lf 123709085573265) (lf 2072817)) (node (lf 7969822190145161576596) (lf 1396146674501828630) (lf 53332287348809) (lf 3506491)) (node (lf 1288047087694594062) (lf 68723839311901) (lf 1843297) (lf 3441021)))) (node (node (node (node (lf 1006706695) (lf 86871619387416) (lf 1006706695) (lf 1006706695)) (lf 53330676293663) (lf 1441187618913452080) (lf 6913024071)) (node (node (lf 87420906365063) (lf 123158187999296) (lf 87420906365063) (lf 87420906365063)) (lf 15637881001) (lf 5436448781) (lf 134156727894194)) (node (lf 47830836387863) (lf 106114751766673) (lf 120410819158163) (lf 3350935)) (node (lf 120407194837147) (lf 66524816023593) (lf 136904298930329) (lf 3277139))) (node (node (node (lf 13356032135) (lf 102265050841116) (lf 13356032135) (lf 13356032135)) (lf 123705863954585) (lf 1745101) (lf 132506789404873)) (node (node (lf 7600842271574514024582) (lf 123159664394326) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 7315267629) (lf 5302214727) (lf 1117027414004367540)) (node (lf 118209782161559) (lf 102816485367955) (lf 7852433429) (lf 3408159)) (node (lf 8043618172539944263818) (lf 7084382990303170461848) (lf 120960977617050) (lf 3490145))) (node (node (node (lf 5033517067) (lf 1294366) (lf 5033517067) (lf 5033517067)) (lf 1482921) (lf 1035945575462789254) (lf 138554371571884)) (node (node (lf 7674638256168252850312) (lf 138553498501216) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 3288719375) (lf 53331750412305) (lf 1711436585663037532)) (node (lf 119307280507029) (lf 12416622771) (lf 1540279456911376406) (lf 3277107)) (node (lf 103914386137229) (lf 103366643826858) (lf 121510733455517) (lf 3252619))) (node (node (node (lf 112710479093899) (lf 131953610063926) (lf 112710479093899) (lf 112710479093899)) (lf 1035927981128999046) (lf 14564270217) (lf 16175145169)) (node (lf 14161207443) (lf 62126769446959) (lf 123709085524113) (lf 2040033)) (node (lf 1269787) (lf 101717107859607) (lf 66526426882073) (lf 3408193)) (node (lf 720663361889681550) (lf 103916399665309) (lf 1585320401054597152) (lf 83572547584016)))) (node (node (node (node (lf 4764852231) (lf 113259898847256) (lf 4764852231) (lf 4764852231)) (lf 35736342732817) (lf 12953559225) (lf 127008828350631)) (node (node (lf 113810124972175) (lf 133053792796736) (lf 113810124972175) (lf 113810124972175)) (lf 1342097980676988938) (lf 15906480331) (lf 2007157)) (node (lf 30238650327047) (lf 8855301943827497320616) (lf 133605092909203) (lf 3547567)) (node (lf 120407060603019) (lf 101717107974297) (lf 1794139) (lf 3490135))) (node (node (node (lf 110510650499207) (lf 123155772080156) (lf 110510650499207) (lf 110510650499207)) (lf 88521223381137) (lf 12027736546106405347334) (lf 1117024664621465768)) (node (node (lf 97316511015049) (lf 138552827412566) (lf 97316511015049) (lf 97316511015049)) (lf 11611234445) (lf 114912858300559) (lf 1693419988130267192)) (node (lf 100615985488007) (lf 133603213631667) (lf 14295916693) (lf 3178789)) (node (lf 51129505521691) (lf 9150449853405299277976) (lf 53332555817045) (lf 3342691))) (node (node (node (lf 13624254603) (lf 105564793733166) (lf 13624254603) (lf 13624254603)) (lf 10847144907794660253702) (lf 5973352521) (lf 843855)) (node (node (lf 1812111379) (lf 138553901154406) (lf 1812111379) (lf 1812111379)) (lf 97318524510375) (lf 62128917192721) (lf 16980549869)) (node (lf 119307817394325) (lf 12685090997) (lf 118211661586583) (lf 3424567)) (node (lf 6936696433977169445004) (lf 1548349) (lf 123709890863261) (lf 3449251))) (node (node (node (lf 918828891648401546) (lf 113262180548666) (lf 918828891648401546) (lf 918828891648401546)) (lf 3825606697) (lf 1486230763086635018) (lf 1085497268139327664)) (node (lf 7748434236364146507923) (lf 35737416572945) (lf 8855378520966094717072) (lf 1843393)) (node (lf 50029725442067) (lf 101167352135830) (lf 123709622509781) (lf 3547567)) (node (lf 87971601760398) (lf 139100906021021) (lf 15101272273) (lf 100065222246416)))) (node (node (node (node (lf 10134560903) (lf 126454038577176) (lf 10134560903) (lf 10134560903)) (lf 53328528744465) (lf 12953526433) (lf 127558852591782)) (node (node (lf 113811198697611) (lf 123159127523406) (lf 113811198697611) (lf 113811198697611)) (lf 102816082649227) (lf 15906611405) (lf 68727597867061)) (node (lf 87421443301523) (lf 1466419) (lf 1089988771796639890) (lf 3178773)) (node (lf 102815008776331) (lf 101717107875993) (lf 1558296054712582170) (lf 3440987))) (node (node (node (lf 110511187435657) (lf 138548935098396) (lf 110511187435657) (lf 110511187435657)) (lf 123705863938193) (lf 127008023060679) (lf 1941613)) (node (node (lf 114910844559501) (lf 131956025983066) (lf 114910844559501) (lf 114910844559501)) (lf 12684992653) (lf 936862535504150670) (lf 16712114361)) (node (lf 6715326495144419672198) (lf 1089971177462849682) (lf 16443482325) (lf 3326245)) (node (lf 86322065875085) (lf 1414163272303001626) (lf 68725718605853) (lf 3309933))) (node (node (node (lf 11476885643) (lf 102266795671606) (lf 11476885643) (lf 11476885643)) (lf 100616656707719) (lf 14027399367) (lf 7584194665)) (node (node (lf 3422773267) (lf 2064508) (lf 3422773267) (lf 3422773267)) (lf 96768768688294) (lf 123709085573321) (lf 139104664395965)) (node (lf 119309428072601) (lf 16443220149) (lf 118761685827734) (lf 3277113)) (node (lf 8117414155484147122316) (lf 68723570860077) (lf 9298167940976811344028) (lf 3219847))) (node (node (node (lf 25840603766799) (lf 126456320278586) (lf 25840603766799) (lf 25840603766799)) (lf 11879653543) (lf 120410416439435) (lf 1666395641519816754)) (node (lf 99516339658901) (lf 97318524526737) (lf 63227757764691) (lf 3195139)) (node (lf 50029859659795) (lf 35737953558581) (lf 136904298930391) (lf 3293509)) (node (lf 18144022470673) (lf 139100905971869) (lf 1859683) (lf 119856431841296))))) (node (node (node (node (node (lf 1204363) (lf 136349106503696) (lf 1204363) (lf 1204363)) (lf 53328528793625) (lf 9298023808193998979228) (lf 7047274595)) (node (node (lf 87420906365067) (lf 138550948364346) (lf 87420906365067) (lf 87420906365067)) (lf 11879653513) (lf 6241755211) (lf 134706483585203)) (node (lf 954862087519248530) (lf 106114751783057) (lf 133605092925651) (lf 3293443)) (node (lf 87421711769747) (lf 66524279136297) (lf 123709622493337) (lf 3162443))) (node (node (node (lf 13355835527) (lf 138548666662936) (lf 13355835527) (lf 13355835527)) (lf 123705863954589) (lf 178126521466952) (lf 66528037642313)) (node (node (lf 6420178585566483398790) (lf 136353267253326) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 3288703019) (lf 5436465223) (lf 139104664576181)) (node (lf 118208171548823) (lf 102816619602099) (lf 7852433491) (lf 3522841)) (node (lf 6862900449933387776138) (lf 106115288604825) (lf 120410684874907) (lf 3408225))) (node (node (node (lf 1812062219) (lf 119857371365406) (lf 1812062219) (lf 1812062219)) (lf 8265006124671490523280) (lf 127008023044231) (lf 132507057627309)) (node (node (lf 7674566190327676371080) (lf 131956428636256) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 3288719403) (lf 53331750412365) (lf 1121530463204868280)) (node (lf 84628054252200188107210772) (lf 7852171315) (lf 1540279456911474758) (lf 3326251)) (node (lf 103914654638229) (lf 103916399583387) (lf 123709890977997) (lf 3506547))) (node (node (node (lf 86321394720907) (lf 123157516910646) (lf 86321394720907) (lf 86321394720907)) (lf 127005875298439) (lf 15638077641) (lf 7583965233)) (node (node (lf 14161191059) (lf 138555109113976) (lf 14161191059) (lf 14161191059)) (lf 35737416622125) (lf 132505178595473) (lf 2072801)) (node (lf 7969822186296669536392) (lf 1396146674501730326) (lf 66526963769431) (lf 3522875)) (node (lf 1288047087694561294) (lf 106115557187765) (lf 1585320401323098192) (lf 3506557)))) (node (node (node (node (lf 2617319431) (lf 100065759117336) (lf 2617319431) (lf 2617319431)) (lf 18143888220177) (lf 1441187618913452064) (lf 128108608643271)) (node (node (lf 96216999387271) (lf 126456722931776) (lf 96216999387271) (lf 96216999387271)) (lf 15637749897) (lf 7315628109) (lf 134156727763122)) (node (lf 47832447000599) (lf 132503030833297) (lf 133604958691475) (lf 3449251)) (node (lf 102814874558611) (lf 66524816023577) (lf 136903761928345) (lf 3359063))) (node (node (node (lf 7305658333200028598407) (lf 105563585773596) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 106113677910161) (lf 14228750536) (lf 132506789404841)) (node (node (lf 1187857) (lf 1753174) (lf 1187857) (lf 1187857)) (lf 7315365933) (lf 5302214671) (lf 1135043461982617780)) (node (lf 100615985488019) (lf 133603213615283) (lf 14564368595) (lf 3440927)) (node (lf 8043618171440365453450) (lf 9150449853405433594024) (lf 120960977551514) (lf 3514795))) (node (node (node (lf 9597722763) (lf 131951999451166) (lf 9597722763) (lf 9597722763)) (lf 1482925) (lf 1035945575865442438) (lf 925799)) (node (node (lf 7674638256168252833928) (lf 1884262) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3154468879) (lf 62127843434513) (lf 1711436585663037500)) (node (lf 119307817394327) (lf 12685058227) (lf 1540278906820018198) (lf 3309875)) (node (lf 121506572181645) (lf 103366643826842) (lf 139103053766861) (lf 3375481))) (node (node (node (lf 95118293082253) (lf 136351656640566) (lf 95118293082253) (lf 95118293082253)) (lf 1035927981531652230) (lf 15638012041) (lf 16175145137)) (node (lf 12013756563) (lf 62125695688721) (lf 132505178546321) (lf 2040001)) (node (lf 17044376608779) (lf 100617327796375) (lf 66526963769429) (lf 3440961)) (node (lf 720663361889681550) (lf 139100906021045) (lf 15101305049) (lf 85771570872336)))) (node (node (node (node (lf 4764917767) (lf 117657945423896) (lf 4764917767) (lf 4764917767)) (lf 53328528777233) (lf 12953559217) (lf 127558852821190)) (node (node (lf 113811198713999) (lf 136352327729216) (lf 113811198713999) (lf 113811198713999)) (lf 102816082665643) (lf 13758980237) (lf 68727597867123)) (node (lf 47830836371463) (lf 8855301943827497320592) (lf 133605361344659) (lf 3383707)) (node (lf 120409073885339) (lf 136901614297269) (lf 51133398278171) (lf 3539287))) (node (node (node (lf 92919001325703) (lf 1277980) (lf 92919001325703) (lf 92919001325703)) (lf 106113677893785) (lf 118211393167559) (lf 1080992019110232232)) (node (node (lf 114908697059465) (lf 123159932829786) (lf 114908697059465) (lf 114908697059465)) (lf 12685025453) (lf 114912858267791) (lf 1693419988130136120)) (node (lf 118208171532423) (lf 133602945163411) (lf 14832836821) (lf 3195173)) (node (lf 85837127663781805736280084) (lf 1531963) (lf 53332555817037) (lf 3211625))) (node (node (node (lf 10403045515) (lf 126455514972206) (lf 10403045515) (lf 10403045515)) (lf 100617059377319) (lf 7047094345) (lf 843823)) (node (node (lf 3422724115) (lf 1966192) (lf 3422724115) (lf 3422724115)) (lf 97318524510351) (lf 123709085573325) (lf 16980549853)) (node (lf 101715094446217) (lf 12416622741) (lf 118761685926086) (lf 3506487)) (node (lf 8117288054694580748428) (lf 35738222026781) (lf 139103053717661) (lf 3506553))) (node (node (node (lf 918828892453707914) (lf 117660227125306) (lf 918828892453707914) (lf 918828892453707914)) (lf 7046832169) (lf 120410416455883) (lf 1990771)) (node (lf 10182981059645553156114) (lf 62126769446953) (lf 8855446076609772716176) (lf 1135043461647171776)) (node (lf 50029725442059) (lf 101167352037526) (lf 136903762043093) (lf 3178821)) (node (lf 87421510402190) (lf 106115557138589) (lf 15101272225) (lf 102264245534736)))) (node (node (node (node (lf 11208302727) (lf 1245208) (lf 11208302727) (lf 11208302727)) (lf 53330676293657) (lf 12953460897) (lf 127008761233574)) (node (node (lf 96217938911367) (lf 126457662455886) (lf 96217938911367) (lf 96217938911367)) (lf 102266259734699) (lf 14832738445) (lf 13724936101522781667380)) (node (lf 100615582834835) (lf 63225878470707) (lf 1089990970819895442) (lf 3277077)) (node (lf 120407194820747) (lf 136901614297257) (lf 1558295504352788506) (lf 3490139))) (node (node (node (lf 900812294115631238) (lf 100066161770526) (lf 900812294115631238) (lf 900812294115631238)) (lf 106113677861009) (lf 118210990497927) (lf 68727060930637)) (node (node (lf 97317584773257) (lf 136354072559706) (lf 97317584773257) (lf 97317584773257)) (lf 15906349229) (lf 114363102478478) (lf 16712016089)) (node (lf 7895918115861830975622) (lf 1089973376486105234) (lf 14832803989) (lf 3162407)) (node (lf 103914386186389) (lf 1414163272302936090) (lf 68725987057749) (lf 3285391))) (node (node (node (lf 13624369291) (lf 105565330604086) (lf 13624369291) (lf 13624369291)) (lf 127005875314855) (lf 14564270279) (lf 7584194641)) (node (node (lf 5570256915) (lf 133057014022256) (lf 5570256915) (lf 5570256915)) (lf 96768768688270) (lf 132505178595529) (lf 139104127525053)) (node (lf 119309428007049) (lf 9002857885867424759956) (lf 118211594469526) (lf 3359035)) (node (lf 8117414157133615890572) (lf 68723570860061) (lf 9298167940976811278492) (lf 3375485))) (node (node (node (lf 43432789811215) (lf 1523770) (lf 43432789811215) (lf 43432789811215)) (lf 12416524455) (lf 113263389532298) (lf 1666395641519685682)) (node (lf 117108525703317) (lf 132503030849709) (lf 63228026216531) (lf 3219847)) (node (lf 32437673615371) (lf 66524279136309) (lf 123709622509721) (lf 3342661)) (node (lf 35736342749213) (lf 9298023808194401697964) (lf 23757373539) (lf 123154966773776))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xbbe17782f910a9 0xbbc3f982ed0ff1 0x193c328889e85df 0x23a6232842e8fe7) (w 0x12fa475c4c5097d 0x215a476c4c308ba 0x216a42bc8d10ca6 0x215e42b864f0cae)) (q (w 0x1dac477c7eb0e55 0x2072479c1e311e3 0x1fac3b548f58ae6 0x23e6478841091ef) (w 0x238446385731041 0x23f60c181e291f7 0x1dca47fc4db097d 0x23d446147738e2a))) (q (q (w 0x1c4c3b848f591a6 0x1f4a480c7310826 0x24163b789038faa 0x1d22483c583085d) (w 0x1f543d447498fd6 0x17b4485c7d31213 0x243e10685ec921b 0x1ea4487864f1095)) (q (w 0x244e31186b29223 0x79c48ac8ef0f49 0x1fac3e74917921e 0x244448189129233) (w 0x246e3f587a49223 0x1e943afc7eb0ebd 0x213c26a87f0923b 0x1adc4828412923f)))) (q (q (q (w 0x246648c87509243 0x18ea491c37b06e9 0xa0c31d492588ce 0x185c25d8467124f) (w 0x1b9437184410c3e 0x24ae32788ce9253 0x1b9446b88af1252 0x24b628885a89253)) (q (w 0x22497c0230981 0x24ce011893180b6 0x130449ac49111d1 0x157c0758933126f) (w 0x110449549398aae 0x235c35286931272 0x24e649488af0dca 0x24ee21784790011))) (q (q (w 0x233a49ec4370886 0x187c2b084d51222 0x284012855d1006 0x2426080230122) (w 0x24aa488c4790922 0x16c26084670c2e 0x24f44888481085e 0x24a449c85110a2a)) (q (w 0x1b9446b86a50d2a 0x1b9c46286e311b6 0x10a42404911915e 0x48407485930b5a) (w 0x24d4260805b1266 0x245a494c55f0aae 0x49c401884d0442 0x1194217859309b6))))) (q (q (q (q (w 0x130c25d8079098a 0x157c2b081091252 0x180434184410aae 0x1b8c46288af1222) (w 0x244635286d70dce 0x98c48bc65310b1 0xe14310886b0c3a 0x244c35b86b3119e)) (q (w 0x17b43d4870f0fa6 0x138421749298442 0x24a4401892b89b6 0x24ce34a84bb098a) (w 0x1cec12882a50491 0x1df41bb870904be 0xe2c313842710d6 0x233c13c837b070a))) (q (q (w 0x1adc35984fb0212 0x1f4c2a3854d1226 0x1ea438b870f0f1e 0x200c11085ed0f4a) (w 0x1174217848509b6 0x10c42b38695098a 0xa96250842e84f3 0x2c446780650872)) (q (w 0x1c443e9871b1226 0x17b43d487ab0e1e 0x19634a822105f2 0x200c058c097122d) (w 0x1e42b38065090b 0x13ee19b837480cb 0x207c4358627823e 0x1c261bd838f070a)))) (q (q (q (w 0x12fc03284d50909 0x16a445d893304f2 0x1a9c35286d70daa 0x236c2b386e511ae) (w 0x244437388c50dc6 0x2407c81de80cb 0x8d42178479092e 0x20dc21c8445103e)) (q (w 0x16ec467838f1006 0x17a448986b709aa 0x1a543d287cf0bda 0xe1427d886a84f3) (w 0x18541bc448586f6 0x1b5619b869309f7 0x1c3c3b786670825 0x2424286b70fa6))) (q (q (w 0x10e4222842f08f2 0x1c4634a864f119e 0x24ea38dc479085d 0x233c2428439088a) (w 0x1c3c3e989130d6e 0x42438885ed0f52 0x9e438b878f0a9a 0x1a9436c86d70d2a)) (q (w 0x236c2b386e511ae 0x244437388c50dc6 0x1a4a13cc43100ca 0x10ec300800901de) (w 0x11f423b842f0872 0x17c00447118b5a 0x7d40f981870056 0x83410c884d106e)))))) (q (q (q (q (q (w 0x1c4445d827903f2 0x231435286d70972 0x24a213cc0650dce 0x1c46048880309aa) (w 0xe1430e826710d5 0x1f4c48986b7119e 0x8842f687a90e1e 0x10bc27084671006)) (q (w 0x1c4426084c50922 0x98c43547118d2a 0x233c1c288590c3a 0x1f4c48986b70ca6) (w 0x8842f687a90e1e 0x131427084671006 0x16c23c84c1085e 0x242c35b47ab8d2a))) (q (q (w 0x3a44268485121e 0x124424085ad0336 0x4242424939898a 0x1cac3e981e70d6e) (w 0x1e943d487170e1e 0x254426820d121e 0x121603c89291006 0xbb410687091241)) (q (w 0x25c04a8859109a 0x130424284d51006 0x1c443d580091272 0x1b5c34a806504f2) (w 0x159c37288d70d4a 0x1b9c46286e311b6 0x10a431d40659222 0x120430b861f04b6)))) (q (q (q (w 0x194c49988cf10b2 0x1e3c2a384310c9e 0x1c2435b87cf0e2e 0x1a9434a80070a2e) (w 0x236c2b386e511ae 0x244437388c50dc6 0x9e6032868309f2 0x1f5a242c7111265)) (q (w 0x1e5448987098e26 0x10c42228547119e 0x12162b38695090a 0x131438b87a50bd9) (w 0x213425f878f041a 0x10c40cf80570a8e 0x2423e89330b5e 0x13e413c851b090a))) (q (q (w 0x236c462856700ca 0x1b9c37286e311ae 0x24442a186a50dae 0x9e638a873280cb) (w 0x20e2242c2ed0825 0x23f2352c8bd0b76 0x1c4610686d78232 0x2242395c3d71071)) (q (w 0x1572032c6e900ca 0x66c2d647338256 0x1f4e0c181e48f57 0x16ba487c9370985) (w 0x244623e84c300ae 0x97c30e828d06e5 0x83410487fe9253 0x24de132861c9267))))) (q (q (q (q (w 0x130249cc3390011 0x8c40fa493b89ca 0x1d2e3ed874a927b 0xc8e12483230e6a) (w 0xd8a49fc13903ed 0x184c31c4941870a 0xf64206494388c2 0x251e1ac86ae928b)) (q (w 0x157200fc01f0081 0x10ba4a4c45d08ca 0x252e22e844b09b2 0x2536103810b03cd) (w 0x1daa4a7c34d0675 0x8cc0fa49518ebe 0x1c1439c82488467 0x24d6297893492a7))) (q (q (w 0xa524aac2630c31 0x79a3a2c6fb0e8a 0x109a4abc41111e2 0x223bdc7050ef6) (w 0xf441998959853a 0x1f8c3d3495b879e 0xfd41e7495d8fc2 0x258609381f492bf)) (q (w 0x7ca4b1c12703e1 0x1c5c3ef4965814a 0x259e1ce81608e2f 0x1dc43d6c7af0f59) (w 0x1d524b5c5eb12d3 0x1d561b3870f8e1e 0x1db24b6c9150bd5 0x10444b7c7e10fc6)))) (q (q (q (w 0x63c0c9800892e3 0x25d63f5879892e7 0x1c4c3b249778f4a 0x1d863f1876092f3) (w 0x25e43cf497b8e5a 0x25f64b5841092f3 0x61c4bfc1890011 0x9243a287349303)) (q (w 0x109c386877e8e8b 0x137421749838e7a 0x261e22084ba930b 0x16ba4c2c5c71309) (w 0x241a4c4c5cf08ee 0x14442ab49078af2 0x263604d80089317 0x6ae0d680070355))) (q (q (w 0x220d6c4d7085d 0x1d4226bc19b033e 0x1c2435b498f8fd6 0x264648286b68e13) (w 0xd9c4c9c98f0ed5 0x265e18e83bc932b 0xd9c4ccc7130ead 0x1f543c9499b8e62)) (q (w 0x15344cfc72f133b 0x1e3e3f5878e9343 0x1c3c39749a38f9e 0x269e0748142934b) (w 0xb7a384c7090f29 0x98c1bc49a98532 0x173e2e7842e9357 0x219c431856710dd))))))) (q (q (q (q (q (q (w 0x26be3c787a4935b 0x1cc23f0c7e30fc1 0xe1446547138e26 0x1cda398c867111a) (w 0x1d6e124875b0fba 0x6744d8c09b03e5 0x26d617d82509367 0x224dbc0a505bd)) (q (w 0x224dcc1f3033a 0x1c143a649bb9366 0x109a382c739064a 0x194442247398eee) (w 0x195c314474d909e 0x1c3439e49bd8ca6 0x664004470d8492 0x11f42d7473d833a))) (q (q (w 0x270604c81f2937f 0x6644e1c11d03e1 0x26d618089b4938b 0x1bfe37f87370491) (w 0xf3239bc75b0721 0x10423adc3cf00ba 0x144c2ac49c792d2 0x272e249847e9393)) (q (w 0x6744e6c09903ed 0x274605281f6939f 0xda41de87610ea5 0x275623e800893a7) (w 0x224ebc05d0011 0x66c0f849d98666 0x27763f1879a93b7 0x18ac47149df8f22)))) (q (q (q (w 0x18bc30e49e191aa 0xa0c4a149e384b6 0x14fc0e881069287 0x16c05341d186b6) (w 0x16a24f2c4c10976 0x98c30e49e788fa 0x27ae13182e293d3 0x130425f844d00c2)) (q (w 0x195442249ed813a 0xf5c41e49ef9096 0xa7417149f187b2 0x20dc1f288dc93e7) (w 0x215432c888893eb 0x27de48081e690ab 0x75a4fcc351020d 0x5cc45b49fb8ba2))) (q (q (w 0xa7416f49fd906a 0x19d2500c09d13ff 0x1562323c4d90c8e 0x28162bc8a038a12) (w 0xdd2503c64f11ad 0x13da504c11f0666 0x130426184650922 0x283648b88d69417)) (q (w 0x20d446685bd116d 0x10ac21684f6941f 0x284e22284c09423 0xec61d9824d0761) (w 0xcf21d9c2eb0825 0x28561e683d101de 0x1d8c3e2c7d50f89 0x1f5624884808ec7))))) (q (q (q (q (w 0x7c23f5c7eb0f81 0x28660938a178446 0x286e125824f075d 0x272e2d689cb0b61) (w 0x110c0174a1d814a 0x28860508008943f 0x10ba511c96f081d 0x1f8c3a94a258a0a)) (q (w 0x1f02514c7c3144f 0x1f0636887178e2e 0x11c2515c0a11319 0x4c40044a2d851a) (w 0x13142604a2f826e 0xd341aa83ce9463 0x28d63f087d09467 0x28de20789510779))) (q (q (w 0xb8c14b828504a1 0xacc1504a3985c2 0x1be251dc3cf07a6 0x188435a4a3d8fb6) (w 0x1a6634c86b6947f 0x1f0a520c5730d6d 0x29442c47c38fc6 0x291629d81069487)) (q (w 0x2242236c46d007d 0x2523c8db070a 0x113237cc6fb0df2 0x4bc00446fb88ba) (w 0xac2604a49826a 0x293634b867e9497 0x293e1b389190d71 0x1bee26186fb097d)))) (q (q (q (w 0xb8c17082b10545 0xe0c1c2882494a3 0x29564a883be94a7 0x2252bc4df085d) (w 0x1c543b34a5981d2 0x1d9e1c48a408e2b 0x104a520c0a103e9 0x242c35c4a5b870a)) (q (w 0x9f41438a1e94bb 0x29861c2884294bf 0x16a42e5c5cb0b9d 0x68c28985b08b9f) (w 0x2996015800894c7 0x16b2533c0ed03e1 0x110c0044a698346 0xacc15b82de94d7))) (q (q (w 0x29be13e82de94db 0x2162538c31f0779 0x137c2604a7385be 0x29de08e800894eb) (w 0x1f6c3c54a798246 0x1f6c3c3478b8eee 0x29ee34b88a88f0f 0x224c2c5c51309)) (q (w 0x188430d4a7d813e 0x216c175880494ff 0x2a0616282ed10b7 0x225a42dc2ef10b5) (w 0x15d42174a838712 0x2a162af8559086e 0x157c2ac845f0895 0x2a260788008950f)))))) (q (q (q (q (q (w 0x2a2e2bd84370ab9 0x16c2546c3590769 0xcfc1ba4a8f8a22 0x2a4e22084c29523) (w 0x7ca54ac5c7085d 0x157a54bc2df00ba 0x10ba54cc029005a 0x25242ac8a9b8a6e)) (q (w 0x29425f4a9d8932 0x2a8621b84ba953f 0xc6a551c6030c2d 0x24d42ae4aa5849e) (w 0x15d42bd842e926b 0x2aa6221855e954f 0x1e6a555c0f1035d 0x92c1da4a27944e))) (q (q (w 0x2abe298842e955b 0x1ada558c5c51529 0x92c18b4ab38ada 0x17cc0f943178632) (w 0x17ce3e0867e8633 0x1f0618c805f097d 0x130a0d6c4dd0359 0x138c25d44dd814a)) (q (w 0x2ade13f826a956b 0x2aee1bc8ab986ea 0x109c0008a3d0eed 0x28f61ae86ae8eef) (w 0x21c0f946dd8dba 0x2afe19a8378957b 0xf4a560c0230011 0xfa41e84ac3866a)))) (q (q (q (w 0x260e4c18248958b 0x177a4e3c9c70bd1 0x17b22eec5dd085a 0x17c26145df89aa) (w 0x1cce4838732958f 0x2712564c53d0d15 0x1c141244acb845a 0xb9416f885a8e0b)) (q (w 0x2b3e48a85e8959b 0x124c2d64ad183c6 0x4340f14ad38b62 0x2b5e19a869295ab) (w 0x1cb256cc32906e9 0x289c1b247e38fc6 0x289e27f831f0b36 0x2b6e233845d0c39))) (q (q (w 0x16b42d4805f08fd 0xd944d281e695bb 0x2b861f2840e95bf 0x1a1e1a986870d59) (w 0x1932356c991081d 0x6841e74991893a 0x84231804095c7 0x2b9e4d785ec95cb)) (q (w 0x1f8c3cd4ae98a9a 0x162c2c3842e8f37 0xd4c1ae83cc8fc7 0x2bb648a85ec95d7) (w 0x1ae2577c17103c5 0x188c2b9890d921a 0x1fb40fe880a8c47 0x32c00d804095e3))))) (q (q (q (q (w 0x11042af4af3819e 0x2bde2dc859c95eb 0xb8a57cc0650d1d 0x1b9c2034a6f94de) (w 0x15c25f4afb8dea 0x25dc2f44afd80be 0x1da43c44aff8b36 0x2c0600084750e16)) (q (w 0x254581c22903e9 0x23fe23b88fe960b 0x1e52583c3350d19 0x26941b249999332) (w 0x1e4c48485e89613 0x242657681e28f27 0x4644d0c9a103c5 0x97c317861895db))) (q (q (w 0x2c3626485ec9617 0x5823bfc77f084d 0x246c3a84b0f8062 0x246e4b786d28ea3) (w 0x12fc3d284c50bd5 0x1e563d787949623 0x2b82589c22d0281 0x7ca570c7b10ee6)) (q (w 0x1dd43ac4b1583f2 0x2c5e02d81f28eb3 0x2c662ab802b0ab1 0x2c6e25f80270975) (w 0x2c7658c844b0aad 0x2c6e25d8b1b0899 0x2c7e2f5891503c9 0xdcc1ba802904d5)))) (q (q (q (w 0x2c8e08c81e29643 0x1a7c3be87a30f95 0xa141bb469f884e 0x1ea44ce854a8f97) (w 0x2c9e0768374964b 0x1862594c02b06f1 0xcac3464b2b84be 0x111430f4b2d8d46)) (q (w 0x185c493861e965f 0x18de1418636924f 0x179a598c1830b39 0x109a599c54d135e) (w 0xd4c357477d8efa 0x2259ac68b0d26 0x1e2c2134b37811a 0x1e7e3d7879e8f17))) (q (q (w 0x1e6259cc1a50b61 0x4641b2479991ee 0x150607f854091ef 0x103a570cae10bd1) (w 0xfac1e74b3b920a 0x2cfe2208556967b 0x7a5a0c07f03c9 0x3944fc401f8502)) (q (w 0x216e204885a93f3 0x281236ec53d0db9 0x10245664a058242 0x1f0604d87c0959b) (w 0x2383c7070001 0x1bf4000470b8e16 0x1c0638080008dfb 0x922000c7030001)))))))) (q (q (q (q (q (q (q (w 0x1cec12447038e6a 0x109e3bc84268493 0x1ca2392c7af0e49 0x1dd439347298f5e) (w 0x1cd63ed87808e4f 0x1bf239dc7db0e7d 0x1f7421346fd8fba 0x1cfe3e687b2884f)) (q (w 0x2380c7cd0e01 0x1e8c38340018f7e 0x1dd63d1877c8e0f 0x1c2a3a3c7690e8d) (w 0x14cc343470b8ed2 0x1da600189ec8d0f 0xa821b5c36b129d 0x3b455d477980ba))) (q (q (w 0x3c451d477d800a 0x1c1c3a74781800e 0x1adc4d1854a8e9f 0x1ebe23b8b1a8f47) (w 0x2b223d9c1731645 0x14cc34947bf8a62 0x16c24047cd8d1a 0x1f7626084bb0fb7)) (q (w 0x79c08b81130e15 0x268e1f1870c8227 0x4124f6c0f30a35 0x75c0ed80e106b6) (w 0x241435c4ac983e2 0x13e434749058826 0x1884129861c9637 0x4bc1ba4b438862)))) (q (q (q (w 0x4ec0044b45866e 0x111c0044b478266 0x2d2e223855e9693 0x1b423d1c10f0f45) (w 0x16f41f2897192e2 0x43c2a54b4d8d2e 0x2d460128008969f 0x1ef23d1c3890f45)) (q (w 0xabc3dec6450eea 0x1bfc3db862896a7 0x1bfe306867a8c53 0x59a3dbc08d03e9) (w 0x8b44b04b55807e 0x2d661fb825096af 0x18fe320863f1305 0x1e72320c0f30ef9))) (q (q (w 0x38c082477d8f8a 0x157a3cec1df03b6 0x8644e34983804e 0x2d7615b825096b7) (w 0x2d7e31082530c31 0x10ba5b0c1270ab1 0x103a5b1c5d70bb2 0x3b428f4b65843e)) (q (w 0x185a5b3c55d0aae 0x19f25b4c43d0c5a 0x4b42ae4b6b8bfe 0x2dbe353868c96db) (w 0x151c2a680db0a05 0x2dce076800896e3 0x31a5bac31104a1 0x4ec5a54b77892e))))) (q (q (q (q (w 0x2de64ae85e89697 0x25a42f44b7b8da2 0x4242a54b7d881e 0x1d0e3a1825496ff) (w 0x2e0630f84610c31 0x2b5a592cb250bd1 0xf5c5ad4b838c02 0x2e16223855c96b7)) (q (w 0xf4c1e8834f0679 0x2e264b681e2970f 0xf425c5c27f04a1 0x4840044b8d8326) (w 0x3d25c8c12b171f 0x3c428e4b9381f2 0x5b44cb4b958b5e 0x2e662d6868f172f))) (q (q (w 0x2d9a3c0c0f30f01 0x2d9a5cdc42b08ba 0x16ba5cec42b087a 0xd545c5447f88fe) (w 0x2e8619a8372973f 0x5a40b580e1020d 0x2e961f982509747 0x17462e885cd085d)) (q (w 0x15725d3c1370ab9 0x25743694ba9887e 0xddc1a6833e9757 0x4d41338bad86f2) (w 0x16042bb842e975f 0x18c631886168b03 0x163e2c78589085d 0x23a629b849911d1)))) (q (q (q (w 0x103a5cacb950b51 0x6442d64bb187b2 0x2ed61ec84109767 0x9425dbc33306f1) (w 0xec0b44bb9873e 0x2ef61ec89c69777 0x78a511ca230da1 0x12642174bbf8216)) (q (w 0x2f0e19a83ce9783 0x2f16351832f0d1d 0x1a325e3c06f0189 0x7ca4f6c68b13da) (w 0x185a5e4c095044a 0x11dc5ca4bcb8882 0x1e142118434972b 0x12c06c870b1602))) (q (q (w 0x151c2cc859b002e 0x24bc2ae40d98a96 0x22c00444238886 0x2d3a580c091125f) (w 0x10b45ca4b4f8ad2 0x2f3649884c0972b 0x225e7c0eb079d 0xd741e74bd18246)) (q (w 0x2f562e885ae97a7 0x152c2a380170869 0x1acc32e86cc97af 0x13fc06c4bd98d2e) (w 0x2f6e02c84be81b3 0x1ea43f0890317b1 0x104a5ecc5e70f4e 0xdd2332c6b90cca)))))) (q (q (q (q (q (w 0x1b425eec67d063a 0x242c2f44bdf8d2e 0x109e21387829217 0xbce17982f70e19) (w 0x198c3668a350d65 0xbde34b8bd90cbe 0xc8a51ac11903cd 0x941344323868a)) (q (w 0x2f662498a9a868b 0x2f8628a81330ab1 0x2a8252bc4d914ad 0x14542ac4aa189be) (w 0x261c3ed84c097c7 0x17c0f947db8882 0x19d25f3c4c317cb 0x1f725f4c6d30c7a))) (q (q (w 0xd3c19d4beb886e 0x2fbe19c83d297db 0x362557c493155d 0x17a43d2878f12ea) (w 0x28c62188a3081b3 0x2cba5f8c50d0b59 0x145c5d94bf384ce 0x2fde222861c97eb)) (q (w 0x14bc28f4bf984ce 0x15740768b3e97f7 0x3a457a4bfd8882 0x11ac4934bff81e2) (w 0x1e543e34c018c2e 0x18c621c86309807 0x152a602c27d04d1 0x13fc2a34c0789fe)))) (q (q (q (w 0x302e34b86ac9813 0x7c2606c939079d 0x277c2a74c0f825e 0x25e41df4c118b32) (w 0x304e0858ade92f3 0x2dea60ac04f00e5 0x4940fa4c178b86 0x306e04a81f49833)) (q (w 0x307623582890c75 0x2dca60fc0290011 0x9943004c218052 0x110c2ae4c2385c2) (w 0x309e4bf81f2984b 0x2ef2614c0870011 0x15fc2ae4bbd8b72 0x2b862e18ae09857))) (q (q (w 0x30b61f285c3138d 0x203a617c38f10dd 0x25ac5da4c31824e 0x15cc6184c338b72) (w 0x30c62f2886f135a 0x30d626184db0901 0x110c2ae852f121d 0x246c5da4c379552)) (q (w 0x30e604e84be9237 0x2df62b9838f16f9 0xfc461dc3ed04a1 0x5ec0bf870a987b) (w 0xe2c1f0840e987f 0xd2e1a586d09883 0x1c0a621c3e1081e 0x2ed2622c2e705d2))))) (q (q (q (q (w 0x10ba52ac3d914aa 0x2d6a623c5d50ba6 0xd3c1e94b5b8b76 0x3012625c3d11893) (w 0xb8216cc02505b2 0xf645ef4c05811e 0x313e17f82de989b 0x146a628c09d0985)) (q (w 0x9b41714c538a5e 0x14dc54a4c5594de 0x16bc07885a8952b 0x316612d861898af) (w 0x62c62dc22703e5 0x317e05284c098bb 0x1662630c0ed1395 0x151a4bbc5e912ee))) (q (q (w 0x318e2cf89df93be 0x2d62632c32f0799 0xce41e74b5987f2 0x32c1438ae498cf) (w 0x38c0ef4c69818e 0xa0c1364c6b83b6 0xcbc351868c98db 0x31c612d82dc98df)) (q (w 0x31ce1e880ef0799 0x1d236fc6df1321 0x1d60eb81d9057a 0x10ba63ac17303c9) (w 0x15c0044c778872 0x20a263dc0e918f3 0x24425e4c7d842e 0x188433a4c7f8886)))) (q (q (q (w 0x2442604c8185ca 0x172c2d64c838886 0x23a402b85aa990b 0x321e23e84bb0986) (w 0x322604e80a30011 0x1572645ca590ab1 0x293a646c5571842 0x185c30f862104a6)) (q (w 0x323e3008692949f 0x3246098819b03ed 0xadc649c34f080d 0x26564ca8412992b) (w 0x2264bcbfb0ab9 0x14c45e04c9981d6 0xa8a5e0c5b10b5e 0x294462a826d0496))) (q (q (w 0x284264dcc5500ba 0x1f542604c9d8ce6 0x294264fc4dd0fab 0x24d42604ca180ba) (w 0x110c55484dd126b 0x276e09889da9947 0x1a4a652c513150d 0xd4c3494ca78a22)) (q (w 0x1a4a1a9c5110d16 0xd4e28883530676 0xdda654c29d170d 0x11745e04cab84c6) (w 0x32be4f8887e995b 0x328e05281371945 0x12fc220806118a9 0xe0c4ca4cb18982))))))) (q (q (q (q (q (q (w 0x2f9e04d8be6932b 0x185c30f828304d1 0xf5c10a841084d3 0x2aa4297855c9967) (w 0x139c3ff4aa98886 0x32d617682eb118e 0x187a65bc13103e1 0x32b425f4cb98882)) (q (w 0x67c0f94cad8986 0x32f621e842e9977 0x2a42134c44104d1 0x2eb4135824d04fe) (w 0x32fe18f867e9523 0xd8a660c49909ed 0x24d457a4363863e 0x187249ac4411526))) (q (q (w 0x9c30f4cc38882 0xc745264cc5804a 0x33264c4842e998f 0x2fae214894917d5) (w 0x7da665c2eb1769 0x187a666c19b01da 0x14c42d74ccf8056 0x502668cb390a3a)) (q (w 0x1472669c003000e 0x11f46564cd58a62 0x3366076868e99af 0x186253ac43b14e9) (w 0x2845094cdb8c56 0x337e24084c299bb 0x1132670c6770c05 0x1a543564ce388be)))) (q (q (q (w 0x339e08c854a99cb 0x33a674c3e51069 0x82c3fc4ceb80e2 0x17a2676c88d1086) (w 0x46456f4cef8b86 0x119423386c695bf 0x33ce0d083d299e3 0x33d6091809f03e9)) (q (w 0x2d4267bc19b1385 0x33e616f82dd00ae 0x94267dc09914f9 0x25641e84cfd852e) (w 0xf446398cf899ff 0x168c298851e9a03 0x341617f8cf89a07 0x341e34687cd128d))) (q (q (w 0x342608e819903ed 0xb74170829914f9 0x3c467d4a7d85fe 0x242e48586b69a17) (w 0xba686c0f30b61 0x2e042244d0f888a 0x344e1aa83cc9a23 0x3456142827f05b9)) (q (w 0xb8a68bc2290f6d 0xfcc50a4ca19942 0x346e298851a9a33 0xde268ec03902c5) (w 0x27c0fb4d1f81de 0xa5c53683d09a43 0x942692c2511a47 0xd346894d278756))))) (q (q (q (q (w 0x133426a88a29a27 0x16e42dd883c9a53 0x34b611681f49a57 0x942697c39504a1) (w 0xa5c42c4d31873a 0x20ec2b9880a9a67 0x22fc2b988189a6b 0x21ec2dd882c9a6f)) (q (w 0x34ee0c38cb69a73 0x348265bc199196d 0x28746484d3d826e 0x68469e80090a26) (w 0x1a5c4854a1d853a 0x34fe13083789923 0x35065fe86c51795 0x2cda6a1c509085d))) (q (q (w 0x7741234b37810e 0x351e0d083d09a8b 0xe4e1cc839304a1 0x34ac41985c31181) (w 0x229653d88a49a57 0x94253dc69711b1 0x352e1428d498562 0x301a6a6c43310c1)) (q (w 0x16c54747938f26 0x5a452281609a9f 0x35465198b8a948b 0x2c6a6a9ccfb03e5) (w 0x299c4e54b1b8d2a 0x10ac2f04a67800e 0x34ac5074d558852 0x319c078868e941f)))) (q (q (q (w 0x156458c813c9aaf 0x356e13282e09ab3 0x10ba6aec2591809 0xb826afc4e909da) (w 0x9426b0c0230052 0x35961828d6385fe 0x17aa279c42d09e5 0x1641514d678996)) (q (w 0x92c68a8d6985c2 0x58a6b5c28504fe 0x35be11f8d6d807a 0x10ba6b8c05f034d) (w 0x65c2d644ef89de 0xa34235863a9ae7 0x16e442346c58d8a 0x193c57a884a9aeb))) (q (q (w 0x18623a6c84f0e9a 0x15b43d14d778c66 0x139404b84be8f47 0x100412784029af3) (w 0x100e24987dc8803 0x206a608c4ff1821 0x232a6bdc5670ada 0x35ee6bd88250ad2)) (q (w 0x35f64568573102d 0x347e0978d1f181d 0x13d6215842d09e9 0x22ce6bd8d7d1165) (w 0x2c726bec1330011 0x207a58ec55708c2 0x35fe45788c50ad2 0xcfa6c0c05905b9)))))) (q (q (q (q (q (w 0x360e1bb837301d6 0xb82658c09d1961 0x300c3404d819b02 0xb826c2c4ff180e) (w 0xb7a6c3c2890506 0x362657e805d0ce6 0x362e214848111d9 0x27fa5dfc1fb177d)) (q (w 0x96c12849ff8132 0xa7464c4d8d8c02 0x283a6c7c3cf07a2 0x1e226c8c5b30b5a) (w 0x118c01f47478e8e 0x1fc411088488f13 0x15403b49339266 0x2dd61868b749b27))) (q (q (w 0x164a6cac0fd02d5 0x25f26cbc53b01fa 0x2a526ccc3d70432 0x3c46814a958af6) (w 0x33b64998cec9a07 0x345a3e0c5f10f81 0x4ec69f4d178246 0x2e6e2328b9a9a7f)) (q (w 0x32c25d7c005175d 0x8646164cb18006 0x299e0cd8a66985b 0x272a3d7c4290f5d) (w 0xce46ab4d9b95ea 0x32a60038ca89aaf 0x327a5bec21f16f9 0x1c640424c9f814a)))) (q (q (q (w 0x16942404d9d8e02 0x1abc3464d9f80be 0x8c4c14da18f9a 0x368e1308bac9307) (w 0x1c226d2c3e51445 0x7d2384cc090d2e 0x16cc2d64da78052 0x36ae6c382509b53)) (q (w 0x36b6016861318d9 0x36be45484cd1011 0x9aa200c40106bd 0x1a42135c33f000a) (w 0x15726d8c69509f2 0x35a416e444b8896 0x2ee61cb8bb89ad3 0xde26d9c187181d))) (q (q (w 0x11326dac12f066e 0x18437d4d8b9b16 0x275e4eb8cf89b6f 0x12fc218847318c5) (w 0x36ee109882e9b73 0x18ea6dec05d19f1 0x7ca6dfc6191702 0x26454b4dc18312)) (q (w 0x370e09281f0952f 0x133e3ff84cf1139 0x226e2c0931279 0x28c5254dc7813a) (w 0x372e19586029b93 0x2262688cd110c3d 0x3a40d44dcd8b72 0x374624a864c9b9f))))) (q (q (q (q (w 0x226e9cd810011 0x4b41ba4dd5831e 0x376619a8d069baf 0x9426edc5d5154d) (w 0x34341e74ddd864e 0x144458c4d0d8346 0x1bf4390811a9633 0x1c8618582de8237)) (q (w 0xf2e1f683270795 0xdda6efc3350799 0xa41ba4de18056 0x31ea6f1c3351742) (w 0x117c54d4c7b8046 0x35f254dc5590abe 0x10c453f4d7d9a7e 0x94011837694ff))) (q (q (w 0x12f621d84bc9bcb 0x29b2601cc030cfd 0xf2a6f3c3d300ae 0x379c1e64de98326) (w 0x37ae1f78ba49bcf 0xdca6f6c13306e9 0x13e46d44def84c6 0x1c5e38b8bde9b53)) (q (w 0x2c6e2cd8b1b0da1 0x33e26f8c30118e1 0x10cc4224df38346 0x37de09c8caa9beb) (w 0x9426fcc31f06c9 0xf3a6fdcd131a2a 0x2f4c5834dfd87de 0x1740308a8e97a7)))) (q (q (q (w 0x38065fe80089bff 0x31ca3c0c7810d1d 0xca41b94e03852e 0x381632b88ce8653) (w 0x1cba703c1711065 0x5c441b47c58f8a 0x381e0c18e069c13 0x205e08c810b102d)) (q (w 0x1fb2705c5bb106d 0x383641b82170426 0x383e40f857311b5 0x38460bc81831051) (w 0x21aa709c1731059 0x4344314e1586ce 0x213440bc817101e 0x80c10387fe90c7))) (q (q (w 0x2b4c54d85ac9c2f 0x11ac4c54e198a22 0x11f458e446188c2 0x1a3c30780eb0012) (w 0x14f43df8b191316 0x2a3c230842f17b2 0x14442d68ad31c32 0x2c7617584109633)) (q (w 0x2dba70dc11906cd 0x1af45834b6f865e 0xbb42084e1d9bb2 0xe0c102840e9c3f) (w 0xcdc66c83749c43 0x336664c8cd89c47 0x1aaa712c12b0011 0x1c42ed46ab8a72))))))))) (q (q (q (q (q (q (q (q (w 0x32fa713c1d903aa 0x2dc01f4cbf89fe 0xbbc4494e2988d2 0x251444842ef9502) (w 0x1964450494591ba 0x31c14383149503 0xe946934e2b8196 0x38b619a868e9a4f)) (q (w 0x38be07980eb0ab1 0x1672556c24f1559 0xaec065497992f2 0x16cc0ed42c18582) (w 0x38ce53788589c63 0x1dd271ac25905c1 0xe3c5b247758b7e 0xf861f089a29c6f))) (q (q (w 0x268e17e830304a1 0x38e62e085bf0efd 0x1dd2586c5711619 0x19dc6c147758b82) (w 0x38f61328b2e9c77 0x32ac1318d611ba5 0x38fe0d280089ba7 0xf3a720c62f18b1)) (q (w 0xdca721c18f065a 0x374e6e98cab01d6 0x98c6df8289051a 0x361c6df4e4592aa) (w 0xa746f34e478c32 0x270e0c389c29bcf 0x284a724c51714d1 0x24c0f94e4b8122)))) (q (q (q (w 0x1cee39d82549c9b 0xb7a4d4c0891351 0x33146884e4f813a 0x394e3858e389ca3) (w 0x2af272ac0a314a1 0x11f46104e578312 0x396e23e84be9cb3 0xab43de4e5d8116)) (q (w 0x397e0bf86f88f7b 0x9426bbc25b1aed 0x61c0f64e6180de 0x1f3428d41ed823a) (w 0x277458d4e638d26 0x1e41704b1b8fc2 0x94c08489d29ccb 0x399e129894093a7))) (q (q (w 0x311a734c1150df1 0x11543bb4e6b807a 0x11429680d30022 0x17a42f586d1091a) (w 0x6e40db81e503c6 0x1ca438987ad0fbe 0x170c1de87650ebe 0x2e22008c3df02e2)) (q (w 0x31b2022c1830b72 0xa9c3a240d3804a 0x7b467a8c26836f 0x1d7c53841b9814a) (w 0x330425f41ed8ed6 0x9e43e9445591da 0x1ca60bd8e5e891b 0x1c0e38181111cd1))))) (q (q (q (q (w 0x309e2dc81831635 0x309a636cd0706e9 0x13ba4cbc183132e 0x37419144eb89d6) (w 0x32a191c3bf0776 0x98c6e944ef80de 0x330608f8008984f 0xdca595c28d1655)) (q (w 0x360a683c34f06aa 0xe546ca4dd384ae 0x39a650388ce9cbf 0xc92736c56711b5) (w 0x16e445f474f8e9e 0x368446c4e6f91ce 0x103c36586b69ce3 0xbac52d46cb8f9e))) (q (q (w 0x19fe27f867e94b7 0x2e32739c6570869 0x68c0044b8d853a 0x39de1c2886a9ceb) (w 0x101a73ccc2d106d 0x39ee1e783d30566 0xb8273ec33511b1 0x36ac42c4e7f8146)) (q (w 0x3a0e17088589d03 0xb9403c82530592 0x37606e874e8593 0x21aa3a7c0a31ab5) (w 0x33e442c4d5b8232 0x3a1e16e88589d0b 0xbd61c082f50825 0x2c2608c8b091645)))) (q (q (q (w 0x2162213c4270869 0x2745374e899402 0x3a362dc86d09d17 0x2162747c07d12ad) (w 0x348c42c4e9192b2 0x3a563c78ce69d27 0xb8a74bc3e5106d 0xbac7474e998146)) (q (w 0x2cbe3018b2e9d1f 0xfa694cd291005 0x195c44f4e9b88de 0x5cc568489f8cb2) (w 0x3a7651a886a95a3 0x236a74fc6330c39 0x9e474e4ea1870a 0x133444d4ea38f62))) (q (q (w 0x3a962f485ed0b72 0x3a9e14b82fd05bd 0x30be5298c2f101d 0x294e5298a831025) (w 0x2162541c383103d 0x95c1704ea993d6 0x16ec5674eab8606 0x16ec56847b38f66)) (q (w 0x196432988a295a3 0x201c1c287f49d5b 0x20242dc87fc9d5f 0x35d66ba88529d63) (w 0x200a759c1e51099 0xb1c2084eb580fa 0x23bc3b0876b077e 0x97c6c14eb78e5a)))))) (q (q (q (q (q (w 0xb341678a549d73 0xf640c18eb70fa6 0x29565408858859f 0x219275aceb510b1) (w 0x2d4a455c8ab0232 0x1b3636686d10916 0x13ba5a9c9931c35 0x37f4128430f861e)) (q (w 0x3aee0b9883689df 0x3af61068b530825 0xb2e39782cb0ea9 0x343a277cddd09dd) (w 0xc4094809104ce 0x343e0d28e748eab 0x75a187c4e7061d 0x163c0b54e7580e2))) (q (q (w 0x3b0607e81609d7f 0x375a5ddc39d1775 0x31a761c3950656 0x8843f74ec580ce) (w 0x159c35c4ec78432 0xcbc1e74ec9870a 0x3b3661d88309d97 0x3b3e4308385114d)) (q (w 0x3b4646e85b91175 0xaf61ff82bd03ad 0x31d2769c201105d 0x200a63ac5bb12da) (w 0x82c3f74ed58416 0x85c4014ed78402 0x3b6e30e86009db3 0x1fc276ece6d115d)))) (q (q (q (w 0x20d263eced718fa 0x8043d94ed783fa 0x83410388128f67 0x83410f880c9dbf) (w 0x81c100880a9dc3 0x203410988289dc7 0xb145064ee39dc6 0x20542b988a69dcb)) (q (w 0x3ba62b988849dcf 0x133440385730fd9 0x3bae2f485eb1dce 0x209e413857311cd) (w 0x36ba774cee91021 0x36be2f685e90b72 0x209a25ec4810979 0x3bb66d78eeb0b72))) (q (q (w 0x17ac77384cb11f5 0x203247dc5e50bd2 0x1fb2777c20b043a 0x3bbe77787f1040e) (w 0x20c640a82131061 0x2b3e2dc8acf11f9 0x226a778c6ef11b5 0x2372567c875159e)) (q (w 0x267c47e4ef38dd2 0x8c55f4ef5980e 0x3be63798a0c9def 0x3a9277dc4c51c95) (w 0x3bb475888c11a6e 0x3b9c5674ea59dd6 0x30042ae4acf9152 0x2bd422086891dd7))))) (q (q (q (q (w 0x3bf624c85da9ddb 0x1fda77fc091186d 0x78c03e87fd0306 0x10b42c94f0183ce) (w 0x3c160ca85aa9e07 0x1302775c4411dd5 0x39644c34f07924a 0x249c4928b3f173a)) (q (w 0x36fc2208bcb1802 0x39661268eb8924f 0x3bc275cc6f310ad 0x180c65c4f098ae6) (w 0x3c3616288569e17 0x164a787c4410ab9 0x3c462ac855f08be 0x21e2789c441121d))) (q (q (w 0x1bcc46b4d399a72 0x2b6608f8ad89e2b 0x27e278bc567115d 0x375c2ac81650a6a) (w 0x9ac6c14f19825a 0x23f4419426b9642 0x64c5624b2195de 0xa2430c4ac58536)) (q (w 0x8dc2104d8384be 0x15a44584f1b87d6 0x6244d84f1d9042 0x3c7e0438cba9363) (w 0x192c324849b0581 0x126e0438be48583 0x24d25f2cdb30011 0x67c70c4f218136)))) (q (q (q (w 0x3c9628889829e47 0x7da793c7a51d49 0x124c6cf4f298136 0x38a600d8e289b3f) (w 0x390a177c2c505dd 0xbf44d44e4387da 0x270e11189c29353 0x2f4a72bc2251cad)) (q (w 0x1466c4bd3864e 0x1e0619c878099b3 0x42747c2091d1d 0x8ac4b040118402) (w 0x362604e8d889e57 0x2b82568c20115a1 0x80463a4ae18432 0x13ce21584f298eb))) (q (q (w 0x1474298842d08fd 0x1354401447f9396 0x260c0138c969e5b 0x1ff42dd87ee992f) (w 0x3cc672b80089e5f 0x207a799c69711b9 0x37d44254f358ada 0x16a419b8d709beb)) (q (w 0x290279bc6930b5a 0x80c3f74f39826a 0x244e48988d69e77 0x2312578caf11019) (w 0x7ec79d4f3d8dea 0x3cd44574f3b95e2 0x3cfe18088589e6b 0x36fa7a0c5b90f25))))))) (q (q (q (q (q (q (w 0x159c43d4f4384c6 0x1954451487790ee 0x2162451c7f311a2 0x309c42c48d19e86) (w 0x230c32a889c9e8b 0x94412b8d689e8f 0x1fc32a88009e93 0x1ffc76b88489003)) (q (w 0x159c4624c7d98fa 0x23342b388b49daf 0x3d2e0fd8834916b 0x12fa7a6cd351069) (w 0x9346e94f4f85ae 0x3bac14189269ba7 0xef2493cbcb1972 0x7c2775c3df02e2))) (q (q (w 0x166c45d497f92fe 0x2cd27a9c9dd1ea3 0x2cd62888f370f7e 0x1fc275dcebb1175) (w 0x3cec5788829041e 0x22c42b388c695e3 0x21dc4424f3791c2 0x3cee1998dec90ef)) (q (w 0x39a27aac20b0bbd 0x18416f4f578de6 0x3d6e12b8d809eb3 0x353a7aec3371bd9) (w 0x353e6ff82df19f2 0x39146138dcb1369 0x1bcc7ab826306e6 0x14e47884dcb9df2)))) (q (q (q (w 0x2f8419b81330d1e 0x4cc4e44dff8a2a 0x3b8c6c8890a9393 0x38466c81d50d2a) (w 0xde445980ed01d2 0x1ba419b8dff1a3e 0xe6c20e837b0dea 0x180c15a8d81082a)) (q (w 0x106c13182dd0726 0xe6477c8f571e86 0x24321c9c6f31b96 0x1a243108b4b1166) (w 0xde47778d2913d2 0x23c04f80a3004e 0x1bd41c980091ac2 0xb846c0839b06f6))) (q (q (w 0x3d0c20d82630c06 0x372c1cc8ef91eae 0xe4e79e88db0de6 0xe6676f8ee11085) (w 0x3221cdc21d0ff1 0x36820e4c0cd0392 0x105619a860117a6 0x106e19a8ab9157d)) (q (w 0x107619981331575 0x2c0a486c2291389 0x2de47464ab98126 0x3cc5d64b038b72) (w 0x6545ea4b7986f2 0xf441f984ee97ab 0x37fe1c988909b97 0x2132788c5bb0f25))))) (q (q (q (q (w 0xa6c2774f5f8402 0x10dc66444ef9b96 0x372e4ec83ce9993 0x3d860ce81931051) (w 0x16bc27c85b31649 0xe6c4094b258b62 0x7e46e18abd0737 0x3e411a81609ec7)) (q (w 0x159c2ac88ae9ecb 0x84c4094f678ac2 0x6240fa882f024a 0x210a7b4c05703f2) (w 0x4b440f4ed39da6 0x29645448f669ed7 0x624092880a94b3 0x3ba447e8d369edb))) (q (q (w 0x3ba6084812d101a 0x19927b7c23503a9 0x1ec43d487731206 0x199c33189048ccb) (w 0x20a2331c6650bda 0x19967698219041a 0x2134482c20d1121 0x223c106884a9da7)) (q (w 0x3dce1fa8dca9ee3 0x11b60b2846d02c1 0x31a7bac20d1099 0x11e45884f77807a) (w 0x10dc2cd842f12ea 0x15642ae84f90a0e 0x3de604c893e9623 0xed27bdc12f13a1)))) (q (q (q (w 0x3d412b835702b6 0x14547ae8be106f2 0x21627aec133066e 0x88c6e14f7d9c0a) (w 0x10ac297844a9b87 0x3144450444b8a3e 0x16642188473095a 0x1e943c789751812)) (q (w 0x2372256c4ff0bd2 0x3a2c17284ef169a 0xa7432a88a11402 0x236441b8891119e) (w 0x2f6a7bfc3931efa 0x2243904bdb80c2 0x28047458d628e43 0x233c14e86551142))) (q (q (w 0x39a47be829d1bd2 0x1b9420a4de99efe 0x22ec7348de91eff 0x19ec30688ce9bd3) (w 0x1e943c787eb1812 0x16e434b84ff0bd2 0x183645788dd11b2 0x38dc08d4f819e2e)) (q (w 0x5d400b8dcb07aa 0x2bfc604817702e6 0x1e4c27f87730f1e 0x236441b87b10f4a) (w 0x382c1b085e9115e 0x3dcc1c98de91122 0x5e78b8de91f02 0x237446c85b91921)))))) (q (q (q (q (q (w 0x103c1ea8dca8237 0x1a5c36685ea82eb 0x1eb446e88d90b72 0x5d43b687710fc2) (w 0x46c2b785711122 0x1b9479d837b0cb6 0x39a41c980170012 0x22ec7348f7f1bd2)) (q (w 0x5d609c8ee8802f 0x23720bbc44b150d 0x12b42dc844b8dca 0x1b36457856711b2) (w 0x207c1c786e50235 0x772543c891025a 0x23741fe81030bae 0x2d6c5de8251106e))) (q (q (w 0x11e417282ff085e 0x2f6c25f82df00aa 0x3b446264103813a 0x1e9c3f086e511ba) (w 0x2fac08184c50bda 0x2a1c0bb8bad04ae 0x3df473486cd000e 0xe4c448801710fe)) (q (w 0x34bc0b3410391b2 0x1c8416f803f05fe 0x139c1ca8b5482cf 0x59c14c8bdb04a2) (w 0x2eb428f853504ae 0x4b404e8beb1ece 0x1c32a881f1142 0x40c46785730ac2)))) (q (q (q (w 0x39a47be80170d9a 0x9e440081e68207 0x36bc4f787b1159e 0xff6182825082cf) (w 0xe3415687450645 0x1f8420786d31882 0x2ef41ec87730e2a 0x17a444887b10f4e)) (q (w 0x1b3646e85d78b72 0x1b323a2c3610ace 0x2c42366c2c50086 0x19540c188a1013a) (w 0x207c09688cf109a 0x15cc2b08f790b72 0x1d1445786cd11ba 0x10c1c9836110fe))) (q (q (w 0x3df437282c50cee 0x40e08180171cd2 0x22366c3051eb5 0xf6458148018a12) (w 0x3e02543c8dd0d2e 0x2f72567ce690dca 0x1acc35b860706f6 0x1e943d487eb1206)) (q (w 0x221c2dc86970bd2 0x2242303c87d1106 0x4cc1c98607150e 0x39a400486e511b2) (w 0x181e00b8103159e 0x16e434b83d91445 0xdec1c988dd1122 0xbfc3f08be8950f))))) (q (q (q (q (w 0xe5420782510eda 0x208c4a585b907b2 0xe4c543889511ca 0x15842ae85731cd2) (w 0x21fc372837b0266 0x2de46f682571286 0x3d9c2ae850901e6 0x2409986070ac2)) (q (w 0x3df40818017159e 0x11cc37d46079cd2 0x25d43e98b3100f2 0x1ec43d2884304f2) (w 0x16e444485e91ef6 0x223e44788990caa 0x6145818db115fd 0x23743a28ed107b2))) (q (q (w 0x22bc16286770c02 0x21fc0048337111e 0x181c37280170206 0x5e1c98f7d1cd2) (w 0x5a0c2cf5d0011 0x181c0c288af0ace 0x5e1c981031efa 0x40e182825705b9)) (q (w 0xf4a00bc0171175 0x1843668d231bba 0x1c668818580b6 0x3b44918c0a8c0f) (w 0x16b400488d90666 0x5c4ad83d51bfe 0x16cc53d8b7a8e8b 0x23744ad83d50e8a)))) (q (q (q (w 0x5c7348f7d0c0e 0x1d1634b8b7a8c0f 0x22447c8d911ba 0x16b42d78513030a) (w 0x256c1ea888f0b66 0x181c00b8e691efa 0x236434b85f2830b 0x16c42d784f90b66)) (q (w 0xc741938d2500b6 0x2374366829d07a6 0xf5445789c90012 0x5c7348f7d12b6) (w 0x1b940c285670ac2 0x3cc59341859cd2 0x228423e80090be7 0x16b42d788cf0caa))) (q (q (w 0x223c60585b306f6 0x237446c887f07b2 0x21f432a88748c0f 0x181e303889090fb) (w 0x1bec25f850514ad 0x233c32a88a1013a 0x181a472c009112b 0x181e1c98017030a)) (q (w 0xe543f58cc71bad 0xbfc5da82510ed6 0x16c03082df05ca 0x3d9c27c88950d9a) (w 0x236446e881f025a 0x22bc4e4800910fe 0x181c2b085670ae6 0x39a41c98f7d1122)))))))) (q (q (q (q (q (q (q (w 0x2a420c2c185002e 0x1b940c246078c82 0x2dfc63641859cd2 0x9443b5832b0f1e) (w 0x237417282ff176a 0xb7c43e86011122 0x1b3402d806108fa 0x159c7be8009115e)) (q (w 0x145c2888415115e 0xe4c2d685af09f2 0x190600b81851cd2 0x2d14347853d128d) (w 0xb945da4895866e 0xb7c43e889111ba 0x21f602d806108fa 0x21f40048337191d))) (q (q (w 0x10542f487b10ee6 0x5c2d883930b66 0x21f67b588ae882b 0x10542b385731ece) (w 0x145c2d088e4882b 0x39a43208f7d082a 0x39a43728017030a 0x6163728e68802f)) (q (w 0x224220aca570975 0x223c320c8dd1d2e 0x5c1c981931a56 0x23967c088ba911f) (w 0x3cec1bd811b1175 0x223e44788e50012 0x208c7a68b4d1025 0x15640968819104e)))) (q (q (q (w 0x64c67c82e51e2e 0x17941c9800700ba 0x15cc2b08f7d002e 0x322c4724823911e) (w 0x223c2b080171046 0x23745a688369047 0xb9444888bb11b2 0x15c02e819305be)) (q (w 0xe4c41180f10012 0x2362411cf7d002e 0x22ec46e85b9095a 0x211a256cf7d115e) (w 0x1ec413c81e302ce 0x42409c812d1d4a 0x5b42568d8902ee 0x3df439080071046))) (q (q (w 0x59e734801700ba 0x5d409688ef1e4d 0x15cc4578d8902ee 0x17439081670ace) (w 0x39a47be8017000e 0xdec6f641679046 0x3bc45d811b0c1a 0x29640b380170012)) (q (w 0x20ba08dc01702ce 0x2bf20b3c8990b86 0x39e44484175898a 0x216467c82e511ba) (w 0x1c02e81951c0a 0x1a5c4f88c16895b 0x237443f8891106e 0x12b4004819111b2))))) (q (q (q (q (w 0xdec78c44ad9a1e 0x170c3908a230486 0x207c42c869707b2 0x237443f8891106e) (w 0x67c0ca8e0511b2 0x22bc2b985e500ba 0x242b083930ace 0x15842b388af1392)) (q (w 0xe4c08d8d0f095a 0x46e0c280171cd2 0x12b646786551141 0x183602f80570df5) (w 0x17457586e51b41 0x2b5c58380f10012 0x46c00b8e69066a 0x183425647218c02))) (q (q (w 0x3a463648238012 0x39a4372882301de 0x208e300811b002e 0x22ec46e85d710fd) (w 0x3b0c41345d78086 0x5d4619482784a2 0x22ec43f8891095a 0x341417285d7104e)) (q (w 0x15c02e86cd05be 0x19dc00b83610012 0x3df437282c51046 0xe4c3908e690236) (w 0x3bc078869282eb 0x46c00b81750baf 0x65459a41758c02 0x38fc41184d70012)))) (q (q (q (w 0x18040ba85d70dca 0x5e08d80171cd2 0x46e110821f0fd9 0x7e47b18125157a) (w 0x7e460781f10012 0x86410f8f6c82eb 0x7e402b8f6903ea 0x240778aba8e43)) (q (w 0x208e1c987211492 0x5d4413c3931da5 0x5a0bac393002e 0x5c0ba8823104e) (w 0x20bc10b87f89047 0x7d404988279d8e 0x1c8400480e9030e 0x25c187472183f2))) (q (q (w 0x2244106825113de 0xde41ba8257072a 0xc2c4eb80ef01d2 0x1c841cc8ced0cca) (w 0x7e42f2839302ea 0x5e7348823002e 0x236a0bac4e70981 0x139c72e430f802e)) (q (w 0x1d841ec89968e43 0x223e1308e549047 0x200a472cdd91bc5 0x250e42689238412) (w 0x325a4a5c2051029 0x67c79449c9800a 0x27be14e83d293af 0x213252cc05b0981)))))) (q (q (q (q (q (w 0x6946684a87840a 0x350c5424a91800e 0x11ec2d44a859516 0x2af629a816288f7) (w 0x32924dfc19f137d 0x2bf42d74acf8266 0x2c5c2d74b0788fa 0x2c5e2898a689623)) (q (w 0x31e223dc47b15b9 0x14140d64add81e2 0x2cae5958e58964f 0x29c23b1c76314e1) (w 0x11dc5534b3582da 0x2d36085881e968b 0x2bd2548c47d1521 0x124c3ed4b558212))) (q (q (w 0x8543f64b5b930e 0x1ede09b87b696ff 0x2f76108821b0fdd 0x2f8a5f4ccb70011) (w 0x2dfc4054be38262 0x2dfe0918a409017 0x288a5f5c5170f55 0x1da607c3e50d2e)) (q (w 0xae606380cd0572 0x262a60bcb7f0011 0xa7462a498b997a 0x313607381049883) (w 0x58c0b48357020d 0x1dac4ba8f50820f 0x32464a4842e9917 0x217a405cbdd1015)))) (q (q (q (w 0x194446b4c9794a6 0x1d7c3b5840e994b 0x9d44a94cbd877e 0x2ed462182a70f1a) (w 0x103c36885270a02 0x9c011855c854f 0x8240ff87ee8a03 0x254e0c1859a8fdf)) (q (w 0x236c40f83d916f9 0x3bf25bec8c51122 0x385c42444f389e6 0x2312668ceef1036) (w 0x34164268905920a 0x227444482210ff5 0x349611088029a1f 0x350e4628d2f9122))) (q (q (w 0x368640f8211106d 0x36c642381ff1065 0x20bc40981fb1085 0x21340ff883683f7) (w 0x207a0fdc1fb1b97 0xa9a6ecc891043e 0x254c1ec83bf01b6 0x2134448818311fa)) (q (w 0x9e438a89750fc2 0x1ec43d287a70ee6 0x179445d8d050bd2 0xa9e3cc841281b7) (w 0x23ca3ccc389149d 0x176a527ce210216 0x23122edc4290856 0x33d44bf4d259a4a))))) (q (q (q (q (w 0x2f8c2ee897f824e 0x16cc5be85dd0446 0x2df652a86eb0de2 0x46c40d821b0ffd) (w 0x23743798b7c8237 0x37a63b68bb096fb 0x200c411872d1681 0xc8a6f6c183118a)) (q (w 0xe146f443238e2a 0x231443588db1046 0xb741498cbc9bd3 0x37a4613826306f6) (w 0xf645408859095a 0x25b45a04cbd8306 0x208c44e4b41899a 0xc2c5da8ded0eda))) (q (q (w 0x2a0442c8cbd05ca 0x208e4268891120a 0x22ec37586f116fa 0x22425bec8dd0de6) (w 0x32944504cbd87b2 0x7ba5becb7d1bd3 0x3ac1b541ef9852 0x265e3b0899686d7)) (q (w 0x23126f6c5ef16f9 0x88c4bf40db81b6 0x196441188591386 0x164c2ee86f71142) (w 0x2df46f685db0a6e 0x87c61945939176 0x207c265889105da 0x2d922edc8c511ae)))) (q (q (q (w 0x1ec43b988910706 0x235c40f84cb0bce 0x1b0c6fb886b118a 0x22ec65e85db10b2) (w 0x161437588a101b6 0x19dc2d985430b26 0x12b46f68b7d0ac2 0x164e3798de881b7)) (q (w 0x228465286f301b5 0x8243fd40db91ba 0x1cca2edc889108a 0x376446246c3887e) (w 0x37a437280da9047 0x25fe33288c481b7 0x78a5b2c30b05c1 0x4840b1499b9336))) (q (q (w 0x4ec5d44b7d81f2 0x46c1cd888c9753 0x1cae39588928737 0x177265ecc2f0825) (w 0x22426eccde90de2 0x7fc44c4ded9b96 0x36c43f483d907a 0x33f61978cfc9bff)) (q (w 0xf3c5c88b851271 0x35845c24e0b971a 0x30365c68c0c9c2f 0xcbc22389e304a1) (w 0xf441e78c0d052e 0x6ec0e580db10fe 0x354a06dca551bb2 0x29720ddc18b196e))))))) (q (q (q (q (q (q (w 0x29764538ea51dce 0xb842cd82e5054d 0x58c2ad801b09f2 0x2422382650256) (w 0x5b40c9818f0382 0x33f41e741c18b66 0xfc476642a787a2 0x18bc52e81c1054e)) (q (w 0x79a0d9c1b30c42 0x1d641b384130592 0x1ec4085877304f2 0x19d22adcea5102a) (w 0xfc44c88251060a 0x156c0e08e0b07da 0x13cc76788610366 0x1c0a0d9cdd90de2))) (q (q (w 0xbd420981e705e2 0x1dcc13c87e11886 0x17ac0c087b10f4e 0xe14266807f1682) (w 0x70646d880310d6 0x240c2098c810d71 0x12743d887a90ee6 0x156c2b089071b5e)) (q (w 0x229c76788610366 0x224442688c50382 0x36c6ff81bb0b66 0x6ce6ec86f109e6) (w 0x24556829d1bf5 0xde45d08133025a 0x70619a82631a7e 0x37fc0e081b311b9)))) (q (q (q (w 0x99460241b38dd6 0x2428a868e8383 0x96c6388d810786 0xfc41f686dd04a2) (w 0x7043758973181a 0x37fc0d982f18616 0xbc467641b39bb2 0x36c6ff81bb0366)) (q (w 0x295445d8dd90de2 0x6ce49c8a3a81b7 0x377c5e1805d1ba9 0xbc637888c48377) (w 0x12b217ac18b1431 0x303206dc6f301b6 0x37a2266cb8d1baa 0x111c49b40db81b6))) (q (q (w 0x156e12d8e9e89e7 0x111e22382650c3d 0x34f2381c2791d65 0xe9c78d48158316) (w 0xb941ea8d009323 0x4443854a5d881e 0x36a040c0810106 0x86444840db8dca)) (q (w 0x194445e4111906e 0x36e06d8de89683 0x2e3641482150fe1 0x1eea52eca5d0825) (w 0x1746ef473f8e7e 0x1fbc5c647bb9786 0x229645288a6971b 0x2e766238ddb1739))))) (q (q (q (q (w 0x12be25784a5163d 0x1e940f284ab0bd5 0x16743d0897504f2 0x35f41bc44af895e) (w 0xdec18e8a36963f 0x28de1318cab06f2 0x3782184c30910b1 0x267c2a74c05805a)) (q (w 0x310e219854e981b 0x2132136c02504d9 0x27742cd4c8183ce 0x34c16f4cfd8e5a) (w 0x23f470940d385ba 0x1f40f34d3f83c6 0x35f623b89869aa7 0x75a4e4c0231391))) (q (q (w 0xbe44ab4daf80ce 0x17245ce4dd580fe 0x37664b485ec973b 0x23c45d84ddf8826) (w 0x1dac5da4de18fa6 0xdec1728f449bff 0x382e2088e1f081e 0x792597c267165d)) (q (w 0x32ce0b88cb311e2 0x3092709c08b0981 0x5c40f24c258276 0xa161428dd29c43) (w 0x38fe0018007027d 0x149629280df0eed 0x35629580d50eed 0xeca295c51315e9)))) (q (q (q (w 0xdec5704e599bb2 0x75c474816a9cbb 0x58c47480ce9cf3 0x3a7e0e980ce9d2f) (w 0x313a05ec0bd03bd 0x38a40b14c4f8132 0x3a960458ec49c53 0x36f2325c2bf0c95)) (q (w 0x5640674dbd800e 0x1f8c0388eb383ae 0x9e40f34ec58bf6 0x542924ec78f2e) (w 0x3b3611581f08a4b 0xf4a6e3ce991b8d 0x130a767c33301d2 0x68c6304ed38faa))) (q (q (w 0x98c6108b8298c3 0x17b44464b839742 0x3ba600b88969dcf 0x1a3a777c78f0a99) (w 0x29bc1284efd8d7a 0x1662691c29d1a46 0x120a793c79113ba 0x98c30f4f4d80b6)) (q (w 0xdd41598b9e9ea3 0xcd455f8ac31786 0x3d6e06184f6973f 0x21623b1c763197d) (w 0x1e6c2cf4f5d860a 0x3d8e65888588f37 0x2f6c2408f4f0541 0x2746db42b18562)))))) (q (q (q (q (q (w 0xa7e14f82a30006 0x152a50acd131429 0xaac1df499f933e 0x30bc64b42ab855e) (w 0x30be4aa8858855f 0x166a64bcd6510b1 0x1e6c3e9477d8efa 0x35ac42c4db78306)) (q (w 0x3d9e27f859a9e9f 0x220e4418c1110f1 0x396a1dfc97b077d 0x34fc43c4e5b8136) (w 0x27f45274b219642 0x293e44688671036 0x152a69fc00319bd 0xa527b4c56d021a))) (q (q (w 0x13424384750e8e 0xef44a9859f0552 0x1f1c38a879f0782 0x1360c186810f92) (w 0x2b5214ac5bd1635 0x5cc5df42a9840a 0x121e2ea8e748783 0x259a27ac4f51591)) (q (w 0x17a201bc0370252 0x38d442c47478b72 0x254e01181628f8f 0xc406780cd037a) (w 0x259e07f8d5e837b 0xc5256aca891789 0x34025dfc24d049e 0xfa614b83e905f6)))) (q (q (q (w 0x9b616f826d05b9 0x31da4dccd171371 0x24ac25f84c108ee 0x39d6079833c98ef) (w 0x167226ac4d50bd5 0x99474c459d8b76 0x18a613b86289ed7 0x130216cc2d90981)) (q (w 0x1de41e64f6d812a 0x3c428d4779879e 0x2d427b9c5310b46 0x2f042d88adb0a2e) (w 0x1a3c29e892a96a3 0x240cd80ef014e 0x12ec2618b510b46 0x187433684f6814f))) (q (q (w 0x244012898515b6 0x12ec24c84c3014e 0x2f0426f8a0c814f 0x130c25d80a700ae) (w 0x158c2b2877e814f 0x17b44d78c0689bf 0x5e42ce4b518ad2 0x1344269873882f3)) (q (w 0x130422f8bd889a3 0x35c42d6445f897e 0x22418d44d38b52 0x22614e8d8105c6) (w 0x2e0a2cec8f3081d 0x39ac0664b83853a 0xf644bc4bc19d8a 0x315472182931102))))) (q (q (q (q (w 0x10ec72f8ea50012 0x172401e8439117a 0x1f8c2fd85b3188e 0xbf412880fd090e) (w 0x11cc4718bc10606 0x35e404b86e70982 0x2014410883909ca 0x7e4104820503fe)) (q (w 0x60c519888091c7 0x172401e88bd1b2a 0x121c3f185fb188e 0x7fc471883901fa) (w 0x1394427889304a2 0x193c45c48e392ca 0xd6466c88d91822 0x3a9400488af0212))) (q (q (w 0x10ec21b81631b2a 0x311c2e4803d0872 0x121c3f185fb0b66 0x35e4239825101fa) (w 0x139404b84c10862 0x11f403b80c692f3 0x2f062498d55007a 0x50a200c3d30801)) (q (w 0x594200836f1962 0x36c44454401800e 0x1dcc4a2887e9823 0x304427f85990f42) (w 0x32c434788af11b2 0xdec5198395069a 0x120403082e30802 0x9446c980c70042)))) (q (q (q (w 0x2abc217853d0a7e 0x124c22f8bc11562 0x35e423986e70b66 0x259427280970982) (w 0x3c9a4a2c8e312f2 0x16626b8cc0909fe 0xcc407a84f913be 0x20da4efcd7111b2)) (q (w 0x23620dacc63036a 0x13fc07a83318662 0x244ef81b509f2 0x31c010815902a2) (w 0x11e424b82511822 0x15fc3f188af11fe 0x25e44a285fb0ac2 0x35e4239896511c6))) (q (q (w 0x139404b84c10862 0x23742de8836836b 0x7d468b8a7691c7 0x25163f185fa91ff) (w 0x211a2d2c5a508ee 0x22ae604854d1156 0x25e6442838510e5 0x21344358a711c36)) (q (w 0x22ac3cb87590e2a 0x3c4129868f11b2 0xfb40048ad914a2 0x57c1ea834f06ba) (w 0x1c406381df0042 0x17bc2bf87e3115e 0x25c26084310ac2 0x35e42d28afd02da)))))))))) (q (q (q (q (q (q (w 0x169607e84e50dda 0x17ec0e28f77188d 0x23fc6f682510b4a 0x25c27281b515fa) (w 0x35e46cf85fa836b 0x2bb442641c589ca 0x2456c886b0b4b 0x22bc010815f04a2)) (q (w 0x15fc3f18497018e 0x5b457e81c50ac2 0x25c26084311af2 0x21320e2c1b509ca) (w 0x121c43585a51d76 0x564128800915b2 0x31c457802102be 0x15fc3f18479092e))) (q (q (w 0x13042188d790ac2 0x7140da84e5012e 0x220c703899a8b4b 0x1a3c426886b0232) (w 0xe541a68cb1115e 0x14fc200837b1466 0x311c557842f0a7a 0xb8c0638253007a)) (q (w 0x1204158800300aa 0x130421884730dce 0x124c2d981c5036a 0x9446bc84e50bf6) (w 0xb94183830b0b4a 0x6d6181809705fa 0x17ec2e48bc11561 0x1b9c27284770fc6)))) (q (q (q (w 0x6d424d88fe838b 0x35e404b82fd038a 0x6d43788a0c836b 0x225c0ff883a836b) (w 0xac63778392838b 0x3d6217ecedf1119 0x32c45e58a930ce2 0x1b7a1c9c0990272)) (q (w 0x25ec7754401857e 0x16961828c708a7f 0x1b7e2a689991bf1 0x220e6fc89931761) (w 0x78a47fc46509ed 0x12445bb499b981a 0x29de0748bce93bf 0x35b2557cae70a95))) (q (q (w 0xb8c42c4b77846a 0x2f3e6ec8e369783 0x304a631c1291981 0x752658c383040a) (w 0x132c3114cc1831e 0x2f606180bc8997 0x3a0a311c2091aa5 0x242a176c2e505da)) (q (w 0x8fc0674d538b66 0x4646068a349adb 0x364e1048dd49ae3 0xa74081809d1145) (w 0x36543018d769b2b 0xadc0444d95866a 0x2261b7895b1b02 0x2244adcd6305b9))))) (q (q (q (q (w 0x8c1b783271b2a 0x2261588057053a 0x40e193810312b5 0xbf24adcc030a95) (w 0xe6440d8849040a 0x22b46c288b685fb 0x25bc74643999192 0x15a43f648ad8822)) (q (w 0x25be329884e9193 0x180c375861f1cd1 0x2764015836f066a 0x27ce04d89f29807) (w 0x231a6b1c6eb1cd1 0x35d44244d859e3a 0xa7404482e29aeb 0x2312044cc0306de))) (q (q (w 0x33a44464c039ee2 0x34a426788c699d3 0x34a67568858899f 0x36560d28193141d) (w 0x22637580891419 0xb826d8c10f0a99 0x3a40fa4dd5883e 0x221a6ecc0a512ca)) (q (w 0xc3064e379e82 0xc1c6de89649cbf 0x27ac3064e8d845e 0x30c57e460d80ba) (w 0x98c42c4ebb9b7a 0x130c24884c09d8b 0x14fe29f8aee8923 0x151a044c08906ed)))) (q (q (q (w 0x105276fc43109f2 0x2cfc2838a5714b2 0x379c55d4f1d8882 0x375c096839d04a2) (w 0x3c7400b88251d86 0x3b7419a8be10012 0x2ba2412c6eb0ac2 0x9441ce88130236)) (q (w 0x2afc5d08d070212 0x1f342188615115e 0x139c52b84c31526 0xacc02c8061098a) (w 0x46e3dd833517b6 0x185455f81091665 0x130c3e688af0862 0x15c2628a571526))) (q (q (w 0xf4c57e8d9500be 0x46e37283350236 0xdec34a890b11b5 0xdd469586651c5a) (w 0x68c4b9819901e2 0xe76004833501d2 0xdec4098ee119c9 0x3dec5d0811f19b2)) (q (w 0xf5419a82631356 0x199619a8a3b1786 0x110428a81330abd 0xe7433288da9577) (w 0x1bac372811b0012 0x46e375830f104a 0x19965ed8afd07a5 0x38b208dc11b1189)))))) (q (q (q (q (q (w 0x3c7452b85390a5e 0xcd455d80090cca 0xf542628bce904b 0x87c19a87bb0cca) (w 0x35441bc4b338ae6 0x1a545e7ccd91c46 0x2f0c15983d50d5a 0x2ccc004839d1586)) (q (w 0x87c19a8573071e 0xacc19a8bce9667 0x22fa5e7cbc31586 0x1a5436e8b031c92) (w 0x2f0c1ea8bcf19cb 0xe764738009073a 0x1ec442c87731639 0x19cc2f688071402))) (q (q (w 0x19941ea84c509ce 0x87c599839d0f76 0x224437286eb066a 0x51437588251166) (w 0x33921cec8c50236 0x3c45e7482587aa 0x39741ba4b1d9c5a 0x20940dd8a771076)) (q (w 0x2f8445941bb866a 0x2458e81bb0ac2 0x18043e641bb91ce 0x87c0dd866514ae) (w 0x23141ce8ee9002e 0x1b9419a811b028a 0x19b4509411b8dd6 0x111455f861d0046)))) (q (q (q (w 0x292452041bb84ce 0xe760fc800319da 0x2096016802b157d 0x46c47281bb0c01) (w 0x1bc437286eb1142 0x1b0431d411b8562 0x6ee494861d15b6 0x38742d386d91785)) (q (w 0x12043008ad70d1a 0x23966f18003066a 0x130424884c30376 0x378c19a80290046) (w 0x239426141bb904a 0xde401282670922 0x6ee41283350376 0x1de2472c0251ded))) (q (q (w 0x1a9c36c8aad1472 0xcd43468e1d0d7a 0x46c0dd8de88d4f 0x3b3c1598a768377) (w 0x24a64a588448ef3 0x3b9a4a5ca770011 0x1e3c3b987a51c16 0x38b427c85490f2e)) (q (w 0xf546bd86f70db2 0x2ccc62e8afa9667 0x180454988af1c7e 0x1eec68381090d4e) (w 0x235c599cba11772 0x2ee458a8e3e9773 0x34c435386011526 0x16403084c30862))))) (w 0x199426283c70566 0x1eec6838ba1066a 0xd4f 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(8,4612122900030191558685),(11,9150620989088540336225),(15,109962371203209),(27,6752269527285920596103),(34,309514329630138465305336471574),(38,2332719768173730046861926101008415),(50,139104664576207),(58,544755278406032920444406988938),(64,15089792466903625818127),(68,9187320823005027131558),(83,601708682713224841146840694958),(88,113809185431665),(94,66498631664601462463430801),(105,8597218666330316988586),(106,28110329535413350150782982),(108,2332729673507802052770283804803104),(109,1094496220117393614),(110,34456525915544701768908806),(129,72844680538322124993282214),(131,534854175943384603354314457224),(136,105563586043937),(137,123623216985036756824997898),(141,1094507213153034318),(179,9298023790046486437952),(186,1085481322938507406),(187,599232500292500697545736077446),(188,12765583798203610259485),(194,2072806),(213,981886983952629915),(214,123709286916303),(217,8965959888621007880326),(218,8301967175609681649809),(219,1918682085339187970058),(220,7637740264422146023577),(221,1094477526070255694),(222,4381515510643743258064598974210183),(224,1040428282691068039),(226,9150449837458353037343),(228,62871116281940435107168392),(232,121508719665298),(246,11843327642267988451354),(247,48362899542837422411882630),(253,864778000343957537),(281,1013416029701980302),(292,222104838832168),(308,69823804979453883109982342),(309,599232499111769452597506064552),(310,8486322025807343861928),(316,3547423),(322,8929061901823307538601),(330,1032515441575152628214060523546),(335,8486466158038588162219),(338,71334740879533037279838348),(339,8965964399368870363290),(340,10551929459065653248025),(341,1414190210337841178),(343,1116998272919207993),(344,1581239),(348,515044717463179285298995609736),(350,41875144472763757057525538908229812372),(352,9298240007363049431182),(356,3288653839),(357,10588683330128273858582),(359,37782289463144991374442527),(364,7674777888649905578151),(374,747675611052908593),(375,1080969473349263407),(376,1974368),(377,1842034374364004401),(378,968376734893449369),(379,37783396492999085485949016),(382,1008911880251703329),(388,132504104607790),(391,1117019163707097185),(395,1080969475564880016),(396,1013431422864801934),(401,8782565626846194627026840682053672),(404,828762948898177171),(408,99517816004722),(418,819750800968704143),(421,14020088496554242416693),(425,73450582456316567458594962),(433,11437499272096421175334),(437,102266997989527),(457,4888632711090444258377875238084747),(460,4908897787115656909824773274877974),(461,1008911879848984609),(462,67707483715257492971773985),(472,1116998273120780440),(473,11806208971939372072977),(479,1292566082363932698),(480,10551947467966604615705),(485,6899906541816393212058),(496,1842040971433844776),(500,106115422871725),(510,1085466478122492076),(512,15906611389),(513,8154442779661491069126),(522,1085484072322023622),(525,73450729886136376067539078),(526,69521167570066619963170950),(529,972895730972352647),(531,30830707804499984368852998),(547,1040455773166362759),(549,1974396),(554,72543814313632103021019278),(559,995414828620832910),(560,1094502817254269129),(566,455612715245090992391564951686),(573,990912328639299723),(575,73148092724472930144239754),(578,11806425149669892284448),(579,68009641239055374371422353),(582,15975290227836303171598),(584,113813212414094),(589,914318695957930123),(598,1884366),(599,29319845736435318991872026),(606,539804728908916651923290013831),(613,299615645461932311582263738393),(614,8965964399368870273158),(615,1080987069696835665),(616,1747449987371507729),(617,66499000698567076326113426),(618,12987016787981905428497),(619,120407194820742),(622,932356186829086879),(623,1837521980254511180),(629,132505379938449),(631,9334894775043940892811),(633,1044962121572802695),(634,326707630253518696933628729457309870325900),(637,8523418188582915293334),(640,118761685377159),(658,230281935322067132098109628426),(661,8523382168583599734931),(671,37781108803955435071840278),(672,73752592536779443454320793),(685,1121523314097250473),(704,136903762043084),(711,136903761952921),(713,1687745),(718,19647258430245742634549270),(722,1085494515534741673),(741,139103053766856),(743,1139531116342493384),(744,121510733349021),(747,133605830647955),(749,7600923336367873310753),(750,1135030266232520860),(751,12987016787981636993041),(761,116010826260627),(771,599232500034115663481835536518),(774,529900905477604360850783690886),(785,10551830369978246414353),(787,1094475876802961555),(788,33853797224871843798065196),(792,1121523315976560841),(795,1080992019110232231),(799,37783101318056363772248104),(800,138551351279677),(803,8892375592454766067885),(805,138554573168829),(817,36574175444400737622622240),(818,936862534497353867),(831,13651113095329869389874),(835,136355885244595),(844,13872496542212319518776),(847,37481017459623294560436276),(850,8855419025868775497821),(851,40380168662836907643750359123514024075),(853,1135043461982863577),(854,36574286084320138514333728),(865,968386083560824967),(866,131957033476281),(869,8357145076113027251948350610014240),(870,1085468127255666827),(874,73450766883216111613165715),(875,86441553801713007995387935),(878,136355885326525),(879,284752808613717738307371589654),(892,213856219643910),(893,8486466158039661658246),(894,216055242899462),(895,13651113095330674655303),(896,218254266155014),(897,1950145502217715726),(898,34456525915544702910005266),(899,222652312666118),(900,309521584070549424160954171448),(901,224851335921670),(902,224853617901608),(903,3449143),(904,708131022280062442320593084447),(905,3514655),(906,3547451),(907,13688047119174080364604),(909,954876934080757899),(912,1085487920612253835),(914,3514649),(915,3547417),(916,1751932692720738310),(917,8855301932278463569979),(920,9150593972441799458873),(921,968386083359498375),(922,3187015),(923,36270136028414079079350296),(924,213310893555784),(925,14352026281799475060742),(926,102815008776326),(927,2990435),(929,14905428604010761609222),(930,309521584070576447957808676896),(931,12987070831177367224352),(932,3383599),(933,3186995),(934,8855405544759794778142),(935,1040445325188653191),(936,2892087),(938,8523328107792261324935),(940,3547447),(941,103366643826827),(943,3383611),(944,3416379),(945,287236849089221411937397956634),(947,13872496542762679066649),(948,64685206127272410331078795),(953,3547457),(954,1824026575072108616),(955,3099395317538511470598),(956,842273747243294867),(957,220457719136328),(958,1670886045396910106),(959,224306009833544),(960,1099011912291958931),(963,3187019),(964,896308694488260742),(965,186372858675272),(967,3383639),(969,284755528881373903497283764246),(970,3514711),(972,571996609764109550677863374870),(973,1292583126337929242),(974,544757697290793403921059741836),(975,3514715),(977,4464634531228745654297),(981,990912328638914707),(982,3514721),(983,8486488679886492393677),(985,29319808829440772280672285),(987,968361891486376071),(989,1094478076094898315),(990,4132561611054912176177),(991,133605831188693),(992,1013431426086068363),(993,3416435),(994,3039519),(995,792726452680319022),(997,824256049930616982),(998,133605831123122),(1001,10551947470165694996494),(1002,8043712772873949134986),(1005,8523377664984039940300),(1006,981899081869263046),(1008,3416445),(1009,123709622419609),(1013,3383667),(1015,702640711069343775),(1017,15436726385),(1024,968391032034115718),(1029,702645114417717281),(1034,7932942221043364503687),(1035,963870386016215063),(1041,123158188458017),(1042,1094484123408851079),(1043,864776900026572833),(1048,7600761203479598972961),(1054,9298023790048297885727),(1066,113262583988288),(1067,16108011694),(1069,1080959577744744497),(1073,963870386419859479),(1083,9150593984536695742522),(1086,100615448084504),(1089,309519768837001462063827255318),(1095,7637789816663504404615),(1098,623996742166760796359484498067),(1103,15436726319),(1105,16108011726),(1106,9298276038911934242894),(1109,6937123890990246386647276030976070),(1110,309520072249192106574746091552),(1113,1117015867252736089),(1114,9298167937122211668057),(1124,5608458770086332391440),(1128,74962256293718160435380270),(1137,138548934844507),(1138,1094477526070321287),(1140,14832836817),(1141,113813010628689),(1142,113813011112078),(1143,3383583),(1144,2629919),(1145,1445673074652561430),(1146,9150621011629736509529),(1147,11437373169657520209951),(1148,1292568831210160160),(1149,871584749913088801011032358944),(1150,10551947470165694996502),(1151,8855446081008154804368),(1152,1292568830941724704),(1153,3449209),(1154,123158187483167),(1155,119311441690777),(1156,29319698112917294823981078),(1157,36574286124867380446691360),(1158,842260551761551505),(1159,977397681265098894),(1160,990912328437907595),(1161,13873032473868390686808),(1162,2892063),(1163,1425521),(1164,3088695),(1165,309517654212968340240143351840),(1166,2892091),(1167,8855148803293056737310),(1168,36574286084320138245832736),(1169,79169199546399),(1170,1117024664621293736),(1171,74962330121229603585056975),(1172,7600770210677578539041),(1173,116562259992721),(1174,1094495670428688586),(1175,932325396946477190),(1176,111610229284998),(1177,1008893187613794337),(1178,1040449725315334286),(1179,1044962120431952007),(1180,1094477525801844870),(1181,1013423728900579470),(1182,1013397337400287374),(1183,968374535870169230),(1184,11437526296992653131814),(1185,86871082803233),(1186,8302025739450220544153),(1187,1135043461982617785),(1188,118211527385238),(1189,846779544417419398),(1190,10551974489564368805902),(1191,837771247731761298),(1192,2629947),(1193,65287897906425678936473735),(1194,1044962122311065775),(1195,19647258394216945615552526),(1196,842269349062525062),(1197,35063091916325800731099158),(1198,3121505),(1199,1139513522008596634),(1200,968361891486441614),(1201,968361891486449817),(1202,932341340871843994),(1203,8301976171813350318225),(1204,2892097),(1205,1445708812874547232),(1206,1292586425543950368),(1207,131951998918686),(1208,37783211921949166198456352),(1209,102814874558598),(1210,3383643),(1211,29319845736440270149992480),(1212,9150449853946866901047),(1213,2580767),(1214,29319845686888028388589600),(1215,1008911880251736097),(1216,87421711769734),(1217,118211594018951),(1218,1013431426891784399),(1219,1040449725382910154),(1220,1139531116141191322),(1221,73450766923757856256327884),(1222,932332543839166598),(1223,3383607),(1224,7121285482350571135129),(1225,2629943),(1226,19647073926779507122053142),(1227,1032515439619671655611281924127),(1228,2810167),(1229,26297162157915841098891286),(1230,3449175),(1231,1292581477406097430),(1232,26599578080260235488083990),(1233,98967926202513),(1234,2547999),(1235,7896026205551691227270),(1236,96218878451851),(1237,1040432131183337622),(1238,9150593984536427307062),(1239,2892119),(1240,932333094467510411),(1241,932347937941610635),(1242,106114953126063),(1243,932341891634380959),(1244,56523185741243964164546702),(1245,7637794307617674379398),(1246,1621353595046060072),(1247,990912328437588107),(1248,788217906391629963),(1249,87421711753363),(1250,842261101920067731),(1251,29319845722916825407553568),(1252,1089990971020664967),(1253,986403780940742794),(1254,788217356300238987),(1255,842269348257251467),(1256,932341340804694166),(1257,50478224155869445255217178),(1258,986402131471908998),(1259,986402128519151755),(1260,842273747645841542),(1261,986406526632845459),(1262,3416411),(1263,7564079388915934544008),(1264,9298280537558256320614),(1265,1085494517078286505),(1266,62871780463815627174445190),(1267,990912328639307915),(1268,1044962120432017583),(1269,1040432130981970062),(1270,9003105606939157643476),(1271,842270998598467723),(1272,1134992872366907451),(1273,7637794315864481456267),(1274,138548934615101),(1275,19647110820264355939139598),(1276,116560246309013),(1277,66196252509633430609363084),(1278,8265123215508995563547),(1279,842269899086880907),(1280,932347939015483531),(1281,972895731307430035),(1282,118211795427475),(1283,1966183),(1284,842274297670213779),(1285,72543814295617704243101838),(1286,1966254),(1287,1135030266030686301),(1288,1080987070167130256),(1289,1040445877024571527),(1290,8929070911222122463402),(1291,716158662750707862),(1292,968361341596418201),(1293,1116998273120780461),(1294,8080642281020750913695),(1295,64987400504012844940984455),(1296,932332543839166602),(1297,37783211921949166198521888),(1298,986406530055766216),(1299,2332704912893443004169322554933270),(1300,3039543),(1301,113810124980367),(1302,65289669010057027776749704),(1303,118208171532426),(1304,113808983597127),(1305,102816753819802),(1306,10551929453568162258958),(1307,4685689757393953241241532473016346),(1308,6899915548466227757198),(1309,842270998531358858),(1310,1135043461982617789),(1311,1693481561117065272),(1312,932333094467453063),(1313,113810124955694),(1314,455616342022563348727372857480),(1315,136352327213111),(1316,100615985488010),(1317,936862532081139847),(1318,13651153631026661179442),(1319,37222805922695227471906260298668179487),(1320,837765749099577482),(1321,1116998270905163831),(1322,1687726),(1323,132505379938511),(1324,936862535571259531),(1325,96718529974000387191210001),(1326,96720965439677298989531168),(1327,64987400553562886739443847),(1328,7084261359569871495198),(1329,986406529451647123),(1330,109411541598346),(1331,986401578830520467),(1332,990912328639144083),(1333,968387732693991562),(1334,103915594293390),(1335,96218677321870),(1336,11585073225236054728730),(1337,96768432914478),(1338,1085481323139809415),(1339,103366643605651),(1340,87421443301514),(1341,133049296560245),(1342,8892118868581690892434),(1343,1040455769877454919),(1344,1687599),(1345,83567246254135),(1346,8302003220902327795859),(1347,86865780940825),(1348,116008879734918),(1349,1013428127551529110),(1350,9150688548034176155800),(1351,1094495120404332698),(1352,8929210537655454359691),(1353,1040449725315760270),(1354,1013431426891849943),(1355,792729752423358603),(1356,118211594215559),(1357,995413729243398294),(1358,995413729243439254),(1359,936862535503962271),(1360,1085485721589465289),(1361,133056478109894),(1362,8855301946026721869968),(1363,123709622509772),(1364,968391031765778567),(1365,8043730777923791315082),(1366,1116998273120706712),(1367,29319698144469983294652438),(1368,123709890977992),(1369,13872496542762007986201),(1370,1085491219147604166),(1371,1035929630799093894),(1372,788217356233130129),(1373,8966158069548157690003),(1374,65289853522512868277403784),(1375,1094477526070509718),(1376,83022926962826),(1377,1094477526070542490),(1378,869297544030822539),(1379,932353984919879819),(1380,544757696257681158551681302668),(1381,1013412731167121555),(1382,8855202846491604951089),(1383,69521315270132644193656966),(1384,3579078226246335963158),(1385,120410617782426),(1386,75264598230903135491145862),(1387,1094498968359362743),(1388,828762948898070675),(1389,127007620407462),(1390,116008879775878),(1391,26296202859679909463449614),(1392,4612122915974116999197),(1393,986391685037965471),(1394,109412682498185),(1395,1544788004408262688),(1396,29319698144468883111936022),(1397,134702725243050),(1398,26599578080272879938953242),(1399,10551803340134145040406),(1400,711654513233231905),(1401,515043509127709532471063355532),(1402,1040449725517127830),(1403,12765709902292852490266),(1404,1139544310482067634),(1405,1013413832088191132),(1406,114363102093451),(1407,29319845736440270149648410),(1408,113809252556943),(1409,37783211944481459865616416),(1410,932332544308986001),(1411,990912328505090187),(1412,26296202859679909463449626),(1413,1085494518957400233),(1414,12987052816778052313120),(1415,55616491349509745386070151),(1416,8117553768722198642827),(1417,557137701925110516157045162118),(1419,990912328974688403),(1420,1094502817254269082),(1421,1032515441575152628765896966170),(1422,9003105585496331542666),(1423,7932924208295196278922),(1424,86446239720617418101612566),(1425,10551929453568162258970),(1426,542278793642921171429886263318),(1427,8302021239699354034383),(1428,896316943107408007),(1429,8929264587446643253417),(1430,1121529913046130869),(1431,1089998117309702279),(1432,12765561280205473407007),(1433,99976455161652689210381245342347225278471122271805395976283799584),(1434,11585253399457786454071),(1435,87420973490319),(1436,986403780672577675),(1437,1697892797673570336),(1438,869297544366366874),(1439,1040450275608510671),(1440,131956025802831),(1441,127000640020519),(1442,8302021240799134081227),(1443,118209782145162),(1444,1040449724778430602),(1445,1040449725516931207),(1446,83566574952471),(1447,12618009843415447429145),(1448,284755528844462396549617623062),(1449,11843201539279130247199),(1450,1040449725517127703),(1451,1013428124329910414),(1452,106115557032093),(1453,8523391177432659263695),(1454,103915929870504),(1455,127008760471591),(1456,972895731106177177),(1457,139103053611165),(1458,1085463728604979342),(1459,8929206035155875692742),(1460,1085494518957662409),(1461,13652184952592550117426),(1462,972895730301067417),(1463,1139544311555645621),(1464,846853145309220565352855535686),(1465,116008611299462),(1466,106114953126033),(1467,65289410557456870878118033),(1468,8929174493463661822102),(1469,37783211944482009621430304),(1470,65289927079803932852248712),(1471,932333094467477639),(1472,127008761258150),(1473,73449143452635238231269527),(1474,1040450275608019079),(1475,8929066404872709161106),(1476,29319845686869884500394006),(1477,101716906573991),(1478,711654512695713825),(1479,968358042658750598),(1480,118207768879242),(1481,63475173277808086433841299),(1482,8929215044004330725581),(1483,1414228699687387195),(1484,777500098112323837167787278395),(1485,1089990971021205705),(1486,8929264586899236511901),(1487,1094477526070411414),(1488,1094477526137757862),(1489,534854176828936409132123234440),(1490,1139514622124392616),(1491,972895730300870791),(1492,972895730502393991),(1493,1589839395187032124),(1494,8929061901822569136274),(1495,8929264565456209174663),(1496,11806479192865622130720),(1497,990912328638898323),(1498,11806479192865622065184),(1499,842273746773524627),(1501,65288746528717261354746001),(1502,309514329630174497402702397472),(1503,1080969475833340078),(1504,93469629595694),(1505,1094478076094898330),(1506,1121529911972421813),(1507,53199119357155448965939336),(1508,932332544577454225),(1509,1044962122311327951),(1510,7674777891399758135430),(1512,716156463526068362),(1513,8966135536155247419546),(1514,986399382491603083),(1515,846849518089030855946956030024),(1516,121510599155912),(1517,114363102224523),(1518,702640711069343769),(1519,14020088512500852293692),(1521,1094493471136538771),(1522,6752228994339786801286),(1523,932353985255563403),(1524,7932942212797027139718),(1525,1094495670428229779),(1526,851282596369686674),(1527,1094477525197996179),(1528,990912328840200339),(1529,1040455772629557383),(1530,1094495670428213395),(1531,1044962121035858055),(1532,1044962121035997319),(1533,1089990971155439762),(1534,1040450275608486035),(1535,1040449725315375251),(1536,9150666051479267909830),(1537,8486511185786645037089),(1538,109413756493959),(1539,12618090910408166268950),(1540,12618090910408166268998),(1541,309521584070535900715876286496),(1542,1292580927314640918),(1543,309521584070553915114117136413),(1544,8043645194137707954209),(1545,16926990841650492131713038),(1546,774704907479539853),(1547,7637672709877576908938),(1548,824246703410585742),(1549,932333094467453073),(1550,1117024664621359281),(1551,91819355553930),(1552,116009685147786),(1553,1022413884181561479),(1554,972895730905047175),(1555,1040432681274704047),(1556,716152614832693382),(1557,1013428126947156118),(1558,4612122915974116933661),(1559,1044962122311065646),(1560,74960116147105199498666038),(1561,309514329630138468605683433504),(1562,65894168840374084862853258),(1563,968387729405624455),(1564,936862535503962251),(1565,851283145454321821),(1566,103916399558813),(1567,1842004685268148230),(1568,69520134529876093897367686),(1569,12618036865013211848726),(1570,1747432393037717551),(1571,123709890822301),(1572,851283146058317978),(1573,102816485294234),(1574,954879131560116373),(1575,8892118868581959327883),(1576,932356186829086859),(1577,981904030141407378),(1578,8486322025257252274310),(1579,120960977551507),(1580,1044962122311000233),(1581,1013397337870123150),(1582,1013412731167154318),(1583,936862535235526815),(1584,8080601748622493769866),(1585,100615582834826),(1586,1094478076094881962),(1587,1094478076094660755),(1588,62871485144761566481203340),(1589,8117414157133615882380),(1590,76171477315281164491440278),(1591,1121529913046163637),(1592,1040428282691272873),(1593,103366643761299),(1594,3579078221848289452046),(1595,8523382166934332252302),(1596,85221950218374),(1597,10403111055),(1598,1008893188419747873),(1599,7933036814230610911367),(1600,1288116356994220046),(1601,968388282986668167),(1602,1139531116342476954),(1603,8080651300866537078923),(1604,113811198722191),(1605,1445775333328044058),(1606,972895730300936330),(1607,133606099534002),(1608,968390482144624790),(1609,9298023808193931870364),(1610,9298023808193931911324),(1611,132503232192558),(1612,98416425255046),(1613,69520097636387947350704262),(1614,1008923428546551952),(1615,8043712770123626700938),(1616,837765749099683982),(1617,968387731083485319),(1618,1966159),(1619,1094498968963571890),(1620,8929066404873044705419),(1621,1040432681274695830),(1622,986402131404865678),(1623,1135009371148263485),(1624,2398324455051618361358),(1625,160950038533970314825782403086),(1626,67707557569739948162424879),(1627,968376734960574611),(1628,1040455773166624934),(1629,986376289995833483),(1630,96723215973969593341706272),(1631,111829918476942290041921591),(1632,56826413324833400558870668),(1633,1044962121573064870),(1634,127008760782983),(1635,13651396827605965365330),(1636,76472638732920062094139546),(1637,96718677547955175890878481),(1638,986404327542382734),(1639,1040455769877831815),(1640,1008893188151312417),(1641,963870386017198219),(1642,1089992620221554834),(1643,986402128183541899),(1644,1099011909875818634),(1645,1121528813870399654),(1646,1040445877024710791),(1647,8043712773423704948874),(1648,1859699),(1649,1035947225669755014),(1651,12617969311018801094687),(1652,8265006121920630620221),(1653,62871706577752443885592712),(1654,1008911880251637793),(1655,12987070831177165439005),(1656,1121530461661241528),(1657,986391134678106271),(1658,788217906391621767),(1659,986376289995923603),(1660,792729753094414482),(1661,96217938935951),(1662,1292583676697788442),(1663,6936818041062713081990),(1664,846779546095444138),(1665,133055739748507),(1666,123158188507169),(1667,103916131229862),(1668,842260551761551502),(1669,950355739314184335),(1670,986399381686542483),(1671,8265069192107898028065),(1672,8523413693231168536710),(1673,102816753819818),(1674,101716571013289),(1675,87421443252359),(1676,76473487157030168680571050),(1677,995415378779332754),(1678,65289410570967669760229511),(1679,824250002012627091),(1680,788217356300238983),(1681,6899893027717902352523),(1682,123154966519841),(1683,136901614207129),(1684,16107815086),(1686,1013397337601654926),(1687,105562780737569),(1688,833266548458487961),(1689,102815948431406),(1690,9150287705671201398812),(1691,9150566928848098377817),(1692,8265123232005697019962),(1693,968361891486474387),(1694,968370137823658119),(1695,8043712773423704948871),(1696,75264155684704447117074579),(1697,123158188392481),(1698,37222846487516248348453008865515143308),(1699,986391685037899935),(1700,98967926169768),(1701,101716906614955),(1702,7600878270131204579382),(1703,73450324183863695800156299),(1704,842274846687944858),(1705,66797616168244988608970784),(1706,1135028616763613340),(1707,1099011912359174291),(1708,65289927304997658451706002),(1709,100061396852759),(1710,792729753027223687),(1711,123709286916241),(1712,96768768532615),(1713,2040038),(1714,132503232192687),(1715,12987016787981905813536),(1716,837766299459616934),(1717,102266997956777),(1718,62871263855890825760309384),(1719,65289410719586457463455889),(1720,26297162157928485549760526),(1721,990912328639144093),(1722,9298167939323516395550),(1723,1121523315976298665),(1724,1013423729169260689),(1725,1117015863091470423),(1726,8523382168583667310797),(1727,123159664853081),(1728,96768768655499),(1729,1040455771018895529),(1730,8855446079355061403737),(1731,128104850071694),(1732,1085481321395085451),(1733,569518312424582741825109966982),(1734,1022416083205062823),(1735,6936818041062713122950),(1736,9298167934925336166493),(1737,34155069282443883503075345),(1738,9298167922280885215325),(1739,74961665934843113161072789),(1740,29319845686888028321480733),(1741,69823546725038498564456586),(1742,23575750664013640577925126),(1743,14832722075),(1744,85772108046369),(1745,73146875099735434166681735),(1746,37783211921949165929889821),(1747,752189109372567687),(1748,120406858768467),(1749,1049437680969285774),(1750,128106460790951),(1751,66496823744058005491163275),(1752,12617969311017995788313),(1753,824246703410618515),(1754,1094475325906346131),(1755,27506087995559712257204238),(1756,4219253764885110406635521900691482),(1757,7084252339176946802713),(1758,96768768565387),(1759,9150666051479267508390),(1760,720663362090942603),(1761,824246153520562329),(1762,1013406134097330321),(1763,7637740269920173834383),(1764,936862533691826311),(1765,86871888109601),(1766,9298023757610624966720),(1767,8043492070650799120522),(1768,138554371563692),(1769,8929061902373466005673),(1770,869290946491326606),(1772,932341340871843987),(1773,1013431426757615773),(1774,842273747646120104),(1775,29319698112935438443741216),(1776,309512515282083774287235506190),(1778,101167351849095),(1779,842270998598623371),(1780,1966286),(1781,139100906021032),(1782,105563720744993),(1783,1040432681274720431),(1784,1040437628540108969),(1785,8080516174183870578843),(1786,8486430102296889712670),(1787,8523364137141049614495),(1788,11437499272096421175318),(1789,842274846889312426),(1790,1139513522210095258),(1791,15200680102428179562528),(1792,8523368657784717525126),(1793,846779546028318867),(1794,1884207),(1795,981870484633411611),(1796,85765866643483),(1797,96722588789153246367678496),(1798,702645114417979425),(1799,136349643186265),(1800,711654509138894875),(1801,936862535235281035),(1802,1396215943801389078),(1803,8523368657782637453447),(1804,1094495120403939478),(1805,11437373169657520111647),(1806,9298253512116429856951),(1807,11806425149670160719904),(1808,10551803340134145040398),(1809,1099011912090706067),(1810,968358042658816138),(1811,41875225666782005104206695762565955729),(1812,534853269544185811960295751823),(1813,4868293345967603203088656224075916),(1815,118761685672083),(1816,6936696433977169379421),(1817,93469830922286),(1818,792729753027199111),(1819,41874454680166658051635680586850631702),(1820,1837537373954220104),(1821,6863017558368784269427),(1822,1040455772629491847),(1823,963857191877664907),(1824,1085494518957334697),(1825,102816485187731),(1826,9150666051479267631279),(1827,74962256293718159898493070),(1828,1094495670428459155),(1829,1040445877024596103),(1830,788217906391629969),(1831,932341891634380939),(1832,8523413693231168536719),(1833,37782510950181810334679046),(1834,7637789812264853913735),(1835,87421711687819),(1836,240186966941167111731060932625),(1837,986402681496264843),(1839,1035945575932190859),(1840,810740302440702093),(1841,8966135553199758000274),(1842,96768768655375),(1843,11437733493362508881970),(1844,1966310),(1845,8302030215008878731401),(1846,136345952133207),(1847,9298276025712023183453),(1848,9298276030114096889970),(1849,12027628456416746266630),(1850,1089987120515678387),(1851,100063678832697),(1852,4239479217460481894408915371786376),(1853,76169411027718040785748122),(1854,102816619585650),(1855,932341891634348167),(1856,1049437680767713326),(1857,96768164479022),(1858,792727003308638254),(1859,96768433111086),(1860,932347939015188526),(1861,932341341543014539),(1862,7637821337461775802507),(1863,2398346971400487747601),(1864,842267148361449518),(1865,842268248410013742),(1866,15237406969485557424159),(1867,4482848325663525781442146834940040),(1868,932341341542989959),(1869,1049431081818857606),(1870,10552357313124948500494),(1871,547232368480420023590592848008),(1872,136343804387383),(1873,13024221019002028417038),(1874,62871780292669494613074056),(1875,842269349196734606),(1876,1040432130646196270),(1877,824254950418817166),(1878,16107814959),(1879,9150404794861318774800),(1880,9298140877039728304144),(1881,36558171682005433899783182154179158156),(1882,95667175546895),(1883,86742825904327641916506138),(1884,15436619950),(1885,7637740264971633303691),(1886,240186664156269352916145717279),(1887,75263159371343042257780872),(1888,55617266144289887205113992),(1890,127005875298350),(1891,1544752266454679566),(1892,113643491624268673533354039),(1893,1094478076094881946),(1894,869282149592932502),(1895,842273747041968275),(1896,138553095626845),(1897,981898531508961418),(1898,79171347030047),(1899,123153423212631),(1900,79171347030045),(1901,127558584156326),(1903,1540347084392824919),(1905,711654513232846881),(1906,1966127),(1909,11585118260681968443421),(1910,614091710584567810178229362838),(1911,1860035030454681622),(1912,1581176),(1913,1581180),(1914,284753715345052498618726211606),(1916,1581230),(1917,1040445323107950673),(1918,1121529911972405426),(1919,968387729405649031),(1920,708167595791243854139286085654),(1921,9150593986187239162008),(1922,8117553796212875042955),(1923,74962256302714915336290446),(1924,106109382369305),(1925,1089998117846769830),(1926,16108011567),(1927,1040450275608486038),(1928,284755528844466903997535723542),(1929,8523373161384681005198),(1930,1581168),(1931,117655865139289),(1932,65289927187904618030137497),(1933,7121285486749087408281),(1935,986376289995858059),(1936,8523364149783822516363),(1937,8966104026349407748235),(1938,1094495120403849351),(1940,932332544376094859),(1941,968380033428299918),(1942,79172421296209),(1943,8043483056850581823504),(1944,716158662213771398),(1945,138546586230899),(1946,117657945710681),(1947,9150666047630171045977),(1948,932345738918355079),(1949,968376736571383955),(1950,1581152),(1951,106114751733806),(1953,74962256293718160435437736),(1954,1040432681274703918),(1955,126458871267424),(1956,6863013053119621095596),(1957,8264843959342521901081),(1958,119860593516687),(1959,102266997907502),(1960,1040455772025577647),(1961,1878120897555611674),(1962,12987016787981636984849),(1963,1884353),(1965,72543814259587258091184289),(1966,132503030800430),(1967,86867928424477),(1968,842258351797813276),(1969,7933036814229268684846),(1970,55616380669045303061651592),(1971,12765664863547799822362),(1972,12618117929806504124441),(1973,1040445325121503367),(1974,936862535235395729),(1975,56825306493165181198278796),(1977,121510397894811),(1978,86867928686625),(1982,1884334)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573637,get4 s2573637 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573637 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fbe42687ef1121 0x2ee64bf8b1589ca 0x1b9c44685bb1711 0x78c39682951132) (w 0x2f3e421888b105e 0x214c1f98d311665 0x78c7b08847052a 0x12143b5876d11de)) (q (w 0x2f3c218805f1a0e 0x1eec1ea8193034a 0x21640ce810902da 0xcd41e9805705c6) (w 0x213a242cba106f6 0x2f3c242840f11e6 0x17c02b84c31772 0x5b40c9819d034a))) (q (q (w 0x2e841bd86a707a6 0x199426287bb07aa 0x17aa242c109066a 0x216465a8e1f0d4a) (w 0xb945668dbd09ca 0x15c02e84c50822 0x2e32352c7a50ed6 0x17aa353c97f09ca)) (q (w 0x214c37388490b76 0x1db43b882950f5a 0x2b366de885891e7 0x23cc2088e1f05ca) (w 0x78c4278f61108e 0xcd435386a511de 0x5b426287bb07aa 0x1a960d2819d0326)))) (q (q (q (w 0x7f44bf84e50ff1 0x1a94421882f179e 0x5b40c9819d034a 0x199426287bb07aa) (w 0x2b5a0fec109066a 0x130c37d86010aaa 0x18545e982508ccb 0x184261866504be)) (q (w 0x7f456182b300b2 0x35420fec7bb090a 0x3872159cac30566 0x121619a868d0db2) (w 0x18541288de7156d 0x17c02b84c3090a 0xdd413f83550566 0xcd43dd81fd06f2))) (q (q (w 0x106c30a8cde83fb 0x9fc1ac825114da 0x10b41bc82b30346 0x2c7435e86d9128e) (w 0x106e19a83750012 0x211c414829510a5 0x1dac3b688ef03ca 0x79414a872c8ccb)) (q (w 0x210c417888b1132 0x17ea332c665081e 0x1e433281f91c52 0x1bdc4a385390836) (w 0x5b40d1819901c6 0xacc36c86dd07e2 0x1af41da837b07aa 0x2458e835904a2))))) (q (q (q (q (w 0xde41ba827f03fa 0x380c50642b3866a 0x2c741ac82510566 0xdd413f81fd0012) (w 0x2213fc33506f2 0x9fc2428bc30bae 0x9fe0fe833506ea 0x1de47678b830541)) (q (w 0xace0fe827f0012 0x103c44b8ab31025 0x1cbc47789030ed6 0x1e403a81f91902) (w 0x10b41508a39012e 0xdb435e86dd0d5e 0x1b6473d82b306f6 0x3843bc869506ba))) (q (q (w 0x2c7476780e9025e 0x2d1c00488af023e 0x9fc084894b07aa 0xac40dd88a103fa) (w 0x231203ac11b066a 0x346208dc8db002e 0x159c2f441bb849e 0x9fe2b385ec83fb)) (q (w 0x7da044c08906e5 0x141464242b38142 0x34245e8441b8856 0x4d40fb448583ee) (w 0x7da332c1a1013e 0x32c440f46a594ee 0x1de670989e48d4f 0x223ddc4f91d29)))) (q (q (q (w 0x20a667b8d171e3e 0x23ce18883a70841 0x33624a3c2011189 0x8fc479494b800e) (w 0x23ce1ca8ad8847f 0x2b3a20ec0050839 0xa6462749e5800a 0x121e11e84869567)) (q (w 0x1b0a23dc9e708f5 0x1c63046c38852 0x6d612081b493cf 0x6f255bc1ff1965) (w 0x15c30641bd846a 0x1de600187788c1b 0x22aa567c19d1a45 0x25425f48ab8a86))) (q (q (w 0x1ac400b4ad989ca 0x1836001860c802f 0x2b3a58ec0071a9d 0x23e40f24acf8132) (w 0x236a47cc07d05d6 0xafc3264b338dd6 0x10cc03f8d70857f 0x2ee60518e349707)) (q (w 0x33bc5e7c5671de1 0x2f4e0918d2097a3 0x18725f0c38315c1 0x63450b4c4f851a) (w 0xb944db8858942f 0x32062b3890a98c3 0x3c1a4f7c1a513dd 0x24dc3a782890146)))))) (q (q (q (q (q (w 0x298441f4cb1888a 0x29864b481fc907f 0x32ce4218849081e 0x2162621c1191885) (w 0x264c4a049e393c6 0xb261648e1a99b3 0x2d22672c2e51cc9 0x3c8c70c855f0336)) (q (w 0x23a44c3419b8a22 0x33de27f8a4c9693 0x167c2cc816d1c61 0x95e12b88589a33) (w 0x206a1b5c36b0d1d 0x77a690cee31e96 0x1460d881ab00a2 0x133215ec2bd03b1))) (q (q (w 0xa246384d2387ea 0x3a9c42c4d2b98b2 0x214c61988429a63 0x21d2619c8471082) (w 0x2116422889b0306 0x27c643f89f11121 0x353e28a83390d25 0x6c23e5c27d0f95)) (q (w 0x1c0544d5180ae 0x25344264dd7800a 0x20fe41f88509bc7 0x23824bcc97910b9) (w 0x384e4368893070a 0x2ec270ec5390d5d 0xbe43f84e1f870a 0x30ce6198843109e)))) (q (q (q (w 0x2912714c1211ec9 0xe242654a458486 0x35440ee44cb917e 0x1440ec4e2d809e) (w 0x229c32a88d280a3 0x371e6e382e28cab 0x16c2718c7510bd5 0x246a66ac5af19aa)) (q (w 0x11f45ea491b87b2 0x32411a8ae497ab 0x138c5ed4e358196 0xda44cc854e9cbb) (w 0x96c18282909333 0x21a408c884a9ccb 0x223410a87fe9097 0x212a413c827106a))) (q (q (w 0x152c2a38ce71a9a 0x38e2425c5471bea 0x13262f485ed0992 0xef41dd8049036d) (w 0x295c52c8aa08093 0x3e466041b7886e 0x145455d8c8e94b3 0x13fc3d14c8f866e)) (q (w 0x33060018ed28f47 0xd5e0b4835702c5 0x21e40b98e111059 0x33f40f1482d9c0e) (w 0x113e227847099fb 0x1ff26a6c2051121 0x21626fac88b0412 0x20942244d879b0e))))) (q (q (q (q (w 0x97c6278ba09c0f 0x21442b6880c989f 0x130402d8e009c23 0x222274ac423130e) (w 0x2a3c06d49299252 0xcdc07489aa951f 0x141c2bc85589d4f 0x20d610888349d87)) (q (w 0x3b3e4338b091091 0xb8c62a802d1981 0x116406a4cc1814a 0x3b2e1f38eca9dbb) (w 0x3a6a1f3c3e718c9 0x8244274c65851e 0x32fa74dc893100a 0x1afc6004cbf8d2e))) (q (q (w 0x17445d94c018c2e 0xd6c0ed4ee18a1a 0x3b8e0038067020a 0xbf2773c2b11121) (w 0x3ba615881f91e72 0x207a77bc3951a91 0x1dac47782a98552 0x65c5c68413109a)) (q (w 0x28e4519839502da 0x2e3617082e506f6 0x207c462838f1bbd 0x138c4998d7b11b6) (w 0xdc40948dc9098a 0xac412683270636 0xb841728e99052e 0xdc613080890146)))) (q (q (q (w 0xdc412883051cd1 0x28c1708e99052e 0x128c03a860317e6 0x9843328b8d04c2) (w 0x38121b8c8af0146 0x216403a860317e6 0xdc62518ee706e2 0xc414583270769)) (q (w 0xac4017837906ee 0x24ce29781628ccb 0x2fcc5c6c4e71cd1 0x372625180750c06) (w 0xaa645782a91099 0x1d43018bf31cd1 0x2d947be4ddf8946 0x2446ef84c1005a))) (q (q (w 0x128c03a860317e6 0x2221b8c3711b92 0x1d459746c18d82 0x12f26e4c4a3165f) (w 0x12f6001842908ce 0x1ff44038cf71011 0x37946028ed29013 0x3202602c3710006)) (q (w 0xc9c5944a7b94f6 0x28c1308a391da6 0x29ec46943278006 0xe7251cc5b90cae) (w 0x195c46a439d8562 0x28e432b88b891ab 0x21641ce88c511aa 0x1bc437286eb064e))))))) (q (q (q (q (q (q (w 0x23561bd84a300ea 0x215a51ccdf5108d 0x22bc60288d5064e 0x213a193cdc906e2) (w 0x377246ac80500fa 0x29ee1bb8379051a 0x904594c1b50199 0x2d4445e4c0589ca)) (q (w 0xe6446f88211162 0x313c1b9831d0ca6 0x249477488b3051a 0xdc426284e709ca) (w 0x17f43aa8bf910b2 0x99c332810917e6 0xc9c7be84450122 0xc9c0488f7d1426))) (q (q (w 0xe6625e863a86e7 0x2d941cc8bf91cd1 0x2441b982611d56 0x215a1b8c371064e) (w 0x128c59783710dd6 0x2241cb89a286e7 0xdc41b9826105c2 0x3954193c3270122)) (q (w 0x2fe21b8c00304c2 0x216432988d70c56 0xc25180751caa 0xdce5f9860304ce) (w 0xe665d888f111f9 0x223a25ec0051b45 0x8c52546038006 0x199609d8c368c57)))) (q (q (q (w 0xdce37583731e19 0x282c01780c10981 0xdc4612813b0886 0x1bb4051826105c2) (w 0xdcc42c43718dd6 0x277c63f437186e2 0x24422187331256 0x4a455481f90062)) (q (w 0x1cce1ca8ec086e7 0x3fc0b185370179 0x1bc15b80c71256 0x10ec2c840bd978e) (w 0xdc5dd802f01fe 0x1ccc05e825104ba 0xc41b98f3912fe 0xac40fc839d0122))) (q (q (w 0x24ca01bc12906e2 0xdc77440bd8a6a 0x3c40768b9e806f 0x4a619a8ad71cc6) (w 0x976001809d1881 0xcd624c849d0ce9 0x2412889a91a51 0x10bc50280bd0042)) (q (w 0x30ac27284ed09d2 0x1bc42ac87ef1776 0x7e40968f19072a 0xac40fd897f0afe) (w 0x39a45ad8de886e7 0xdcc2fd8ab10de2 0x25fc0fc81fb0afe 0x2794083439d8562))))) (q (q (q (q (w 0x10dc2318d55087a 0x15643738531073a 0x4b4615857f0bf6 0x7ec4bf81f906e6) (w 0x18d422743738562 0x28321cec0ad04c6 0xae41ce843b812e 0x27e4002800706f2)) (q (w 0x1bb45dd8163020e 0x10ac378858b007a 0x7ec4bf81f90852 0xae61b982b10fde) (w 0x17ec55884030975 0xac44bf81f90572 0x2934416877c873b 0x2832199c31d0666))) (q (q (w 0x236427f83331356 0x20f445785310daa 0x7142d986f10dce 0x17ec5588c110dda) (w 0x113415881f912fe 0xdcc00282b9073a 0xac421d87ee873b 0xe742178493097e)) (q (w 0xae40fc85fb0de2 0xdd21cec2b112fe 0x1f8c24f80cf02be 0x13940fc8337073a) (w 0x25fc3f781b5023e 0x6aa201c2b103f6 0x57c19980f51412 0x304406784ff02b2)))) (q (q (q (w 0x2ac424f8519038a 0xae43f185870b1a 0xdcc45781f9073a 0x20f40da811f09ca) (w 0x1fbc0fd897f0dce 0x100c46c85b30562 0x1f0c663837482b3 0x3024384879106f6)) (q (w 0x23645ca8c1109fe 0x31b20d5c8af0562 0x11340d5833709f6 0x14373811f0862) (w 0x6ae158897f03f6 0x189c5048aa304d5 0x33c01d815f0c76 0x12ec49d8497012e))) (q (q (w 0x1bc40e288f30356 0x5642b087e30b1a 0x6d441e839d0572 0x7ec0fc811f0dce) (w 0x1fbc4bf84e506e6 0x2f6c03141598562 0x22c57e847900d2 0x2440188b2880c7)) (q (w 0x15425f406989ca 0x2404581b50196 0x7e4272815900d2 0xac43f781fb12fe) (w 0x246047885880d3 0x2a920accd6110b1 0x19bc30c41ab849a 0x99466282e1038b)))))) (q (q (q (q (q (w 0xae60148cce84d7 0xcce66282651c8d 0xa3630c828d1b7d 0xa3e237828f0c75) (w 0x1d6420982c91469 0x283a164c77304f2 0x157a1b9c5b318ae 0x1b2a1cec5150daa)) (q (w 0x100e3cb878f0ee6 0x59221dc7eb1499 0x3c40738e7b1466 0x3d407d8e7a889f) (w 0x19a436740fb889e 0xf24171444f881a 0x27c13081f706f2 0x1b4c4ae85ea88df))) (q (q (w 0x2ec2249c6610cce 0xa74624449d92d2 0x3b3224fcd8f159e 0xbe444844ed824e) (w 0x19c416c44fb9006 0xb662208bcb1972 0x9a41a28029186d 0x124421745879972)) (q (w 0x16360988af48b17 0x128231ac9cd0011 0x1632330cf4d182a 0x28404d80090a2a) (w 0x11042c5458d9e26 0x199e59f85070b17 0x157a1b5c36b0d8d 0x1a2c347860f01d6)))) (q (q (q (w 0xac2378bae8cd3 0x1a2e1318f511a22 0x398a365c56912ed 0x1a4446c46d58656) (w 0x78c03d87288d23 0x34ec004470983ce 0x33ba399c7b71cae 0x2cdc4dc477d8ace)) (q (w 0x65c59e4791938a 0xe3c2b98e588f87 0x8d475947e3843e 0x223e1688ebc907b) (w 0xd9a458c1891381 0x25ec71048df8712 0x15b46d848f39dd6 0x3f41d2835e8adb))) (q (q (w 0x24961a689aa874b 0x3b4a499c1251955 0x2eda4aec4c300c2 0x98c00b49a984c6) (w 0x36b4260426184c2 0x28c42f649b985c2 0x23bc4ce87a50a9a 0x13442f649df8e5e)) (q (w 0x1dc44e387ad0b7e 0x37ea504cbb507b2 0xb746f783cd056e 0x47c5564a3184c6) (w 0xa8e15882a30012 0x37bc613832b1ac9 0x1a3c35e8a8c9497 0x23642888b98949b))))) (q (q (q (q (w 0x2a8e21581b6951b 0x37ba552c4411d29 0x67424f4aa9863a 0x2ac5fe841c95af) (w 0x3562055c5010012 0x16dc39c4b298a3e 0x1c46344b2f8b6a 0x3db259bc4db0922)) (q (w 0x2d46495842f086e 0x23625adcca711b1 0x1fc4304997932e 0x8bc60d407f8fea) (w 0x2ff627184be9777 0x2ac2349c69311b1 0x2702230c0db08c2 0xac7694c15833e))) (q (q (w 0x14e629c8a3c984f 0x2e966258ba507a1 0x28f25f7cbef11b1 0x1f346338c418db2) (w 0x1f3619c85d70d1a 0x22a444d82cf10e9 0x87c4484c498cb2 0x1fc410287ec98db)) (q (w 0x86c104880c8fdb 0xf641de47ed8fda 0xdf402447f18306 0x3c12024c275063e) (w 0x16a213ac47d0ba2 0x203623e8b07164e 0x1f0421b8c390ef1 0x11f44068ab1130a)))) (q (q (q (w 0x203634a8d528f83 0xcfa288c51111b1 0xcac46c433f8cee 0xcbe19788d88657) (w 0x2362351c6a311b1 0x1a3446c46a98d52 0x1a3e34788d88d1b 0x236249cc93911b1)) (q (w 0x1a2446c46858d0a 0x1a0e34188d88d13 0x147a19ec6770679 0x19446c451f8cee) (w 0x141e28388d880cb 0x2362285c50b11b1 0x19dc28c450f8a1e 0x147633b851c8a33))) (q (q (w 0x2362290c6770a41 0x145446c45178a2e 0xd0633b83408a2b 0x2362350c6a111b1) (w 0xcdc46c43398672 0x2afe55f88d8866f 0x2d9a57ccaf911b1 0x1efc46c4b078cee)) (q (w 0x2d9e33b8bae8f7f 0x2e6a5cccb9911b1 0x27b446c4b9b8cee 0x2ebe5fa88d893db) (w 0x2eb21a9c35311b1 0x31bc46c4bad8cee 0x30e633b8ca897eb 0x2362637c6771a05)))))))) (q (q (q (q (q (q (q (w 0x355c46c4c6798ce 0x2e865d088d898ff 0x2362653ce2311b1 0x2c6446c4bc5978a) (w 0x32a670c88d89633 0x23625b7cb6f11b1 0x252c46c47818f02 0x2cb659688d89297)) (q (w 0x2362663ce6311b1 0x392446c4b1b9636 0x189e31388d8999f 0x2362493c677124d) (w 0x19dc6e94cef9dda 0x225644a88d899ef 0x2722303c6770c0d 0x19dc5bc49c98cee))) (q (q (w 0x5de33b817696f3 0x2caa58ecb1d11b1 0x19dc5484b2b8cee 0x175e2eb88d89523) (w 0x236206dc0db11b1 0x24b446c44cd899a 0xa9e15388d8925b 0x23624c5c98b11b1)) (q (w 0x6cc46c4be397c6 0x229633b88a48367 0x23625f5cbeb11b1 0x19dc1424ac39586) (w 0x11fe33b847e850b 0x236250ac6771429 0x2b5446c4d039dfa 0x29e05388d895ab)))) (q (q (q (w 0x2e525e1cbc311b1 0x1d446c4b958cee 0x1aae33b86aa80eb 0x236214ac29511b1) (w 0x19dc5c34b9f973e 0x2fee33b8bfa970f 0x3c2a0cdc19b11b1 0x239446c4d538cee)) (q (w 0x2aee55d88d891cb 0x6ea412c82511b1 0x19dc66a41bb8cee 0x313e62788d899ab) (w 0x2362691cd2311b1 0x323c46c4a8f951e 0x353e6a788d8991f 0x23626aace0711b1))) (q (q (w 0xf9c46c4d579d96 0x1b5636a88d887cf 0x2362334c66911b1 0x163446c439d873a) (w 0x12f633b84bc8b1b 0x1a2a1b5c36b11b1 0x199c46c468b8cee 0x356676188d88ccf)) (q (w 0x39d26b0cea711b1 0x4a446c4d658cee 0x368e6da88d88253 0x2e726d6cf2511b1) (w 0x292c46c4b9d8cee 0x293652688d89497 0x236233bc6771651 0x1f3446c446188c2))))) (q (q (q (q (w 0x236675787f88f9b 0x327a395c72b1101 0xc7a38b298886 0x22e426588bc9b63) (w 0x25d42cd88651032 0x11ba265c8fb0f4a 0x287c6f448b9826e 0x37a205fc31b017e)) (q (w 0xb8414b80bf14be 0x1bac09b81f505c6 0x317c45140bf813e 0xf2434648fb8186) (w 0x91c47d8cf90c02 0x2a642c286bb17f6 0x2fc132802d191a 0x1400186eb0dda))) (q (q (w 0x7d469e81a1102a 0x94205fc09f026e 0x33e4300829716de 0x287e6f583cc91f7) (w 0x5b46d88aff1175 0x17dc2b0826503f2 0x13e404f813703ea 0x323469e81a11532)) (q (w 0x1b8252fc003005a 0xcbc34382510576 0x23ec16a8a1f078a 0x2fec52f85b3141e) (w 0x9646468a990bee 0x140018265005a 0x7d469e81a1102a 0x2fe05f809f026e)))) (q (q (q (w 0x13ca15dc0031651 0xaec6f484ad0cde 0x34f40d080bf05c2 0x17de37980bf813e) (w 0x145d38bfb1531 0x226a343c02d0342 0x15844628aff0996 0x1ba464684f9141e)) (q (w 0x33e41e486870d26 0x22e40fc816d0006 0x99430088151e56 0x17dc002802d0dde) (w 0x34f40d082bb03ea 0x27c09b80bf0466 0x4dc0fa80bf083e 0x7d405f8dd5013e))) (q (q (w 0x237205fc09f026e 0x8ce3d387e117be 0x106415dcc6719fd 0x249c6f444cb817e) (w 0x1bcc2658ce11eae 0x132c4e08be88997 0x2fc39e86ef017e 0x17de05f873c8997)) (q (w 0x22343c5111395 0x1d1446d46e1817e 0x36442b088dd118a 0x156437286f10dd6) (w 0x37a425685a5187a 0x17dc65b81f913a2 0x35940988c7307aa 0x17dc1b08c4b07a6)))))) (q (q (q (q (q (w 0x390425647a78dc2 0x274419682511bd2 0xa5c2fb86e10262 0x91a40ac7a719c2) (w 0x71c57d855902aa 0xf3c0aac0f506b6 0xa5c0498cb7102a 0x17dc370813103ee)) (q (w 0x19820e3c4cb0f4e 0x19ac3368c3d0bba 0x1bc430c8e41085e 0x37a42568b690dca) (w 0x71c28480f3079e 0xa5c50e82db19c2 0x7dc04989d10f4e 0x71e2fb86e10262))) (q (q (w 0x319c28a829702a9 0x132c0e38bef0672 0x4c40fb8093196e 0x303a0aac5f70dc2) (w 0x26a425641c7870a 0x2409889d110d6 0x5562fb80bf02aa 0x273c2fb80bf093d)) (q (w 0x265440f40bf82aa 0x127e0c489cc82ab 0x22265c1271b41 0x4c409b84cb1162) (w 0x34ec67d44cb83f2 0x342c2ac45dd83f2 0x209c5ee881f0afe 0x7c40fa80930bba)))) (q (q (q (w 0x18d2265c1f90996 0x1844db45dd9a7a 0x17de0528a930012 0x360430c866f1bd1) (w 0x204434b87668c6b 0x23743758bb1110a 0x32bc62d88c51bd2 0x263c3b587cf081e)) (q (w 0x26431a825306ce 0x94c17281548c6b 0x49c31a8cb90bee 0xc05f89cd0212) (w 0x21fa31ac4cb000e 0x94c3b5898f06c6 0x17465782e3081e 0x2fc26586350312))) (q (q (w 0x1b946f444cb8132 0x1b9c27b46358996 0x2f9c23e8b9b0186 0x317c24885f70726) (w 0xc2208a931e42 0x132c31a8099000e 0xe4e0938a828133 0x111c1c980990011)) (q (w 0x76a04cc4090262 0x236a0d8cc6b0362 0x29442643939dae 0x18d632888748997) (w 0x3c0a330cf5f106d 0x27c42c46e18852 0xc0c04982e08f4f 0xadc1ff481584b6))))) (q (q (q (q (w 0xd561aa83ae9173 0x311c03880bb1289 0x3c3c43140bb807a 0x1f8436748fb8212) (w 0x2ec06549458eda 0x2ee0da8c0509ca 0x12fc4dc8dd10ce9 0x22424dcc09709ce)) (q (w 0x6240f8480b9016 0x287e17f8858943b 0x297e3ec86b911b5 0x9b2541c2991c9d) (w 0x1ad214bc24b052e 0x1b4a594c3851676 0x87c41a46438c86 0x20d46dd888c906b))) (q (q (w 0x3b6441b4835903e 0x267e4cf81e69677 0x2d6c2eb80eb1951 0x39419e435386a6) (w 0x2da61e781d906a2 0x344228cc52f0a31 0x1c5c65f4b6f99c2 0x2e6e0ce8c388e2f)) (q (w 0x14128826514f9 0x27c13282e294fb 0x232646487fe974f 0x232a5eec3330011) (w 0x338472248cb9cde 0x2f725f4c6e50dc6 0x2946884bdd99c2 0x2f740028ce11c8e)))) (q (q (q (w 0x1b8c3728be91736 0x6645d24bdd90b2 0xb6c6f586a4974b 0x9940048199174a) (w 0x2fa45cd8bdd04b6 0xb6c3524ba590b2 0x37a25eec19918e6 0xe1420743fd87fa)) (q (w 0x1e3c6bf854c97d3 0x27d4602c4110ed6 0xc6c1188bc91122 0x42433781f905ca) (w 0x6646848dd903ee 0x187c00482890862 0x2944f982e10c32 0x91a118cce11c7a))) (q (q (w 0x1dc25982d50192 0x33cc57183190396 0x1c3d58ad30b62 0x96c6848ae51bb2) (w 0x2940cc81f701da 0x22ec78888c480ef 0x28cc1ae86c70ac2 0x30f43768e7b106e)) (q (w 0x66412d8bdd03f2 0x7dc0848c9900ee 0x29400381991bb2 0x1de3098ce11c7a) (w 0x1dc064cb9b0011 0x8c46708e3d11b6 0x19c406181aa80ef 0x1eae62f89ff17ce))))))) (q (q (q (q (q (q (w 0x303e46e84931189 0x27844108be1118d 0x303c0aa48219b0a 0x1bdc41b81091042) (w 0x21ac33685b307aa 0x171477081f703f2 0x22446668a6915c6 0x6646848dd9065a)) (q (w 0x10bc3d580091da6 0x317c2488dab08ce 0x8c412980770c2e 0x2943028ce11c7a) (w 0x29244d4895880ef 0x98c19389eb13e6 0x7147234155814a 0x8c667080a505c2))) (q (q (w 0x1eae3cb87591c29 0x1dac410cbe91121 0x1a941b383d5131e 0xabc118825310d6) (w 0x37640fc86b11a12 0x2940cc81f70212 0x1de0aa88af00ee 0x324118cce11c79)) (q (w 0x270203bc15500ee 0x273c0ce8cd30456 0x66420c86a48193 0x1a963d5854c8833) (w 0x8c400484191bb1 0x29403b81550192 0x2e943798de900ef 0xac450a84208193)))) (q (q (q (w 0x2e9403b8b6e82ab 0x1a5c51f4231813e 0x94439e8c4a8833 0x27c118825b05b6) (w 0xabc68480088463 0x1bc41c98c0a8f57 0xf544488de911ba 0x7cc0fc87ab11b6)) (q (w 0x27fc16f8265078e 0x2e9c00442df85c2 0x1eae0cc819d078e 0x22ec4f789e708fd) (w 0x1db43f08bdf11c6 0x224446d88dd0822 0xfb41a782df05ca 0x7cc0fc81f707aa))) (q (q (w 0xb7e03b88af0f56 0xff612d83fd05c1 0xb7e03b82df04a2 0xff6128807707f9) (w 0xc7427f8ae31175 0xe4a33ec67d0cf6 0x240c3d5c6b70de2 0x37a446d86cf0fca)) (q (w 0x1eac6f4495991ba 0x19123d5c8db0d2e 0x19f415685ff0e7e 0x1f3c3b987eb081a) (w 0x196c24787ab0fb2 0x123e46d86971bd2 0x1ad4156856b0c51 0x1dcc481840d0d6e))))) (q (q (q (q (w 0x123c5ef87e90fca 0x1a5c4358a4712b2 0x37a446e88910cb6 0xff41a1860511b6) (w 0xab616f88af00ee 0xff61328bdd0011 0x22ec46283930f25 0x7e4111822d141e)) (q (w 0x27046698d470212 0xff414e89cf033a 0x29fc35a43fd915e 0x1dbc3c789030a9e) (w 0xaba206c4130ed6 0x272c45d448f94f2 0x7a420684f909fe 0x123c0848ce103f2))) (q (q (w 0x27d40c581f703e6 0x236c46e88910d2e 0xb8c170829d05ca 0xb7c15688af07fa) (w 0x2e94064823100ee 0x3243758de88193 0x1a2a0f4cba500ee 0x2e9403b81e919c2)) (q (w 0x16f47b3407790b2 0x8c65308be883d3 0x35ca156c57f16c1 0x180c00b42df8b92) (w 0xe142b3866287fb 0x4ee09d84bc881b 0x1482247c92f19d9 0x12f625180751522)))) (q (q (q (w 0x1052314c6eb1421 0x130a322caa30e36 0x2d1a33ec0ed1602 0x1c6e20a8a0d013a) (w 0x22ec41b8c751189 0xac412281d70e7f 0x1bb44704793898a 0x2ad444989f7071e)) (q (w 0x194c25d8793103e 0x216409682b10212 0x223463a882e8f27 0x13c3c947ab9116) (w 0x141429a853100ae 0x2134628867d0e36 0x75c3f7479380f2 0x3cbc2f547e583f2))) (q (q (w 0x75c3d58cb505d6 0x2ad425d8245098a 0x1e4c47782ef0f4a 0x13c42c87e503ce) (w 0xac40848c5100ae 0x1e4426867d025a 0x1c6c29885350a0a 0x154461280ed0012)) (q (w 0x60c3cd467d8986 0x1ff43fb8f010e37 0x354c56d86668f27 0x91468c873e8f37) (w 0x277450684e31176 0x1f4747872d07aa 0x200c16284c50c46 0x380423e80551dce)))))) (q (q (q (q (q (w 0xac423984f91c0a 0x3094096867d0982 0x188e084884d0aa2 0x46a38dc71b11f9) (w 0x39a4271873f8dd6 0x2164004806113d6 0x309433e84c10c46 0x3b449880ed0aa2)) (q (w 0x188e33e8551184a 0x3b42a88c250011 0x222c38d88728f57 0x24be3cd88568ffb) (w 0x154426082e309ce 0x1eac311808b06da 0xdb633e87ab00c2 0x1eae2a882e3125d))) (q (q (w 0x18de31b86c70235 0x194c45e871b1101 0x18dc4f5885907a6 0x13e408487ab06de) (w 0xbf42998551184a 0x139449584e709c2 0x4b442682b10982 0x188c045836d08e6)) (q (w 0x19f402f806108fa 0x3b42a88c250012 0xc9c3018f7c86db 0x318c1b680ed027e) (w 0x146c2168cde89c3 0x2b6c285842e8c47 0x187c315849119c2 0x8c31186378046)))) (q (q (q (w 0xdb407684e10012 0x172448844e19842 0x188c24784c28c47 0xc158847d00d2) (w 0x19c56381d68cfb 0x7e4001848f19da 0x1f923d5c2b11bda 0x75a3f2c057009e)) (q (w 0x130a497c05500be 0x1eac2fd84e50fca 0x7e41588ded125e 0x314c68d851b0a6a) (w 0x1c6c43d467d8cfa 0xdbc66347ab916e 0x14844f582e30c02 0x16c03080ed06da))) (q (q (w 0x167c45d436f89c2 0x2c84416872d13ba 0x1e4c74787fc8b3f 0x24bc0ee823507aa) (w 0x17c1b788590b3e 0x13e4084847300aa 0x213471f867d0562 0x12f428d85351a36)) (q (w 0xdbe076836d09c2 0x21fc2cfc71b1175 0xf5471684c28e37 0x314442c88911d1e) (w 0x130a3c9c2b11006 0x3ada3c9c7930116 0x224443f883707ae 0x21643c98b21105a))))) (q (q (q (q (w 0x14d425e836f18a2 0xac40848d1b0a36 0x21341b684e10cfa 0x1054506436f81da) (w 0xdbc23e8c510a16 0x14c448843d789c2 0x13841b783d70a3a 0x3b1a1b6c36d01da)) (q (w 0x13e4656854f00f2 0x168c457847d0862 0x118c7528cec86df 0x1a45ea85c908ba) (w 0xdbe158836f03f2 0x5b40ca8ded1335 0xac427c836f0b5e 0x424457847d0862))) (q (q (w 0xdbe1b68555109a 0x2c8211ac2351b5d 0x78c0b6823500ea 0x128c03a43d78946) (w 0x139412085fa88bb 0x9e448283d68483 0x904158854f0f2e 0x314c21884f9115e)) (q (w 0x146c29085351a36 0x200c1048ee68483 0x75c02989ea87af 0x5b403c88590472) (w 0x78c0f38f011642 0x12f445783d7181a 0x146c29a8d1b09f2 0x13863b4891687af)))) (q (q (q (w 0x216479b88d5133d 0x13e4508876909c2 0x22bc1588ced0856 0x21646068f0089c3) (w 0x3bdc52545a3915e 0x27ac13182e10d9a 0x13e427085a3013a 0x13861588ced0862)) (q (w 0x1dac448885b0821 0x1ac16188ef07aa 0x90c12886491e02 0x5ac36a8859062e) (w 0x183c319876917b6 0x1bac363862918ca 0x117427083a10dc6 0x113412083d719da))) (q (q (w 0x10ac21685350a66 0xdbc629851b0a42 0x10c442682b10212 0x1554076802b027e) (w 0xdb4015800906da 0x138c315413f81da 0x39fc42c42419cd2 0x3b412081428587)) (q (w 0xac0148637027e 0x90609f80ed0286 0x18ac12086eb09ed 0x50c01580230922) (w 0x3b428e842b027e 0x3b40a1862b171a 0x295c7344317827e 0x50c31583170a16))))))))) (q (q (q (q (q (q (q (q (w 0x239a18bc13f01da 0x159c557436d916a 0x4241b7c8db118a 0x131412088af09f2) (w 0x4fc07681430c56 0x82c4624317862e 0xf5e426820b9006 0x18ac5c68241062e)) (q (w 0x18dc09f80ed0286 0x3b40a1802b0052 0xac69f4241827e 0x10b409f81430046) (w 0x90607682410a36 0x17aa18bc56712ed 0x2e2222ec7ff1d62 0x2b02270c7ab105a))) (q (q (w 0x9042aa84c301da 0x13dc6288a0c89ef 0x9042828555082a 0x308465c8e6889ef) (w 0x144467084f708fa 0x18ac004451d8482 0x1414076851d14ae 0x13de12084f708fa)) (q (w 0xb6404e895d1c9d 0x315216ccce104d2 0xb64137809d12ba 0x167c69c42d9991a) (w 0x9a413744e189c2 0x14760148c3904df 0x13844bf83071c9d 0x17c11a826f0a3a)))) (q (q (q (w 0x22c261847300c2 0x1f7426282d91422 0x4246468029027a 0x3b4426813f09f2) (w 0x14c429a842d19c2 0x9042a88555160e 0x2574171426f89ee 0x15547be809d05b3)) (q (w 0x9041378cb909ee 0x8c261426f99c2 0x2c1c21684810012 0x9bc12085510aaa) (w 0xf4a137c4f701da 0x119c5e584e18d12 0x3a54261866700c2 0x16427082688a3b))) (q (q (w 0x138628e8003013a 0x39a42708057158d 0x9bc28386450aa2 0x138609f82410aaa) (w 0x1c6a28ecaa51cd1 0x283427c8c5108e6 0x213427b810909c2 0x155413785070c8a)) (q (w 0x24ac10544e18482 0x9041378507109a 0x19142a8851d09c2 0x9042aa826f0a0e) (w 0x240118ed28417 0x90410584f70aaa 0x295c315420b81da 0x3b4c59384c084df))))) (q (q (q (q (w 0x9042aa80ed1582 0x138c50644e18416 0x9042aa877909ef 0x315228ec4e10416) (w 0x141c67086ed124e 0x130403081ad09c6 0xc28e809d18a2 0x9042aa820b09c2)) (q (w 0x17e45f3413f827e 0x3b409b85550012 0xac261420b827e 0x26fc4b280090b4e) (w 0x3b410585210bf2 0x4fc05281ad0a62 0x3b461380088417 0x39c2120c13f014a))) (q (q (w 0x6ac171833b0c2a 0x2f9c54b805d1cbe 0x17e44b28241033a 0x3b437a86e70dda) (w 0x4fc05284e309ca 0x6b4105850b0a0e 0x1554589420b89ee 0x26c57e84c103e6)) (q (w 0x4fc076862b16e6 0x1da4506420b8416 0x2472d851b0856 0x4e409a80ed0de2) (w 0x2832120c13f0416 0x2404d81f30c1a 0x22ba270c4e30bf2 0xa7a27bc13f0272)))) (q (q (q (w 0xa7e1708a8304c6 0x4d409c84e10481 0x82e09f80ed0416 0x906052829f136d) (w 0x1da214fccd70a35 0xa7c215842d1eb6 0x12f430681f30482 0x82c07680a50012)) (q (w 0x138609f8139026a 0x283228ec20b1189 0x292409f44e189c2 0x17b44d785488b3f) (w 0x18a637588b28b47 0x192611084c50bda 0x130421886290a91 0x1dc43c787ad0c92))) (q (q (w 0x19f604d84f90ed6 0x7cc02a85351a89 0x2bf425f851b1a36 0x152a344c09b1cb6) (w 0x1e3c27c86eb1af6 0xf5434486490f4a 0x884175867d0822 0x2aba324c2b1015e)) (q (w 0x1314273839b1192 0x2f24758467d89f2 0x1e3c3d285e9141e 0x7e43758d7b0a92) (w 0x13040f984310dca 0x42433e8e5b15fa 0x494158820b09f2 0x167c04d84e109ee)))))) (q (q (q (q (q (w 0x14845964549827e 0x27a423e8601061e 0x18a42d1430f8986 0x1314338830f0862) (w 0x94414f842b0ed2 0x1b343068ab30482 0x424110864910b2 0x4d4092820b09f2)) (q (w 0x12f404d84e109ee 0x3b409f81390b3e 0x373436542218a92 0x11cc23e888b0dca) (w 0x168a120c2b109f2 0x12fc26184c50862 0xe6c40985690482 0x26c2a480af0442))) (q (q (w 0x82c27c81090b3e 0x13dc09f81250562 0x2be10588c509c2 0x4fc09b809904d1) (w 0x13145734099815e 0x22cc110c62b0a96 0x13e408488af0282 0x906057820b01da)) (q (w 0x34dc2dd81dd1a69 0x103c2f685eb07aa 0x2f0214fc76b0f4a 0x263c1b38e0504a6) (w 0x17c02a8061053e 0x14d429885050902 0x131452b84d9096a 0x4246708099179a)))) (q (q (q (w 0x9042aa813701da 0x19140044099827e 0x4dc2aa80990a0e 0x1bac09f80ed0482) (w 0x1b8c43840998a3a 0x16642f685b91862 0x318214fc79f0f5a 0xa7c3b884130766)) (q (w 0x219426284e70fea 0x26c23e80610982 0x13e409b85550012 0x11cc057813f01da) (w 0x5042b48220853f 0x264407829f115e 0x2bc07684f90212 0x1bac15740998a3a))) (q (q (w 0x26644880af0132 0x88609f813716e5 0x119c2fb8f5b1381 0xd9a14fcbcb04d2) (w 0x77452985b31c62 0xeb46268a6d19e2 0x6ac18d824710d6 0x26c2fb8a6f1382)) (q (w 0x2d445068507098a 0x338434185070cce 0x2a943cd8253053e 0x82c07681091cd2) (w 0x26c2a88137015e 0x154030813f0442 0x1474110805f08f2 0x18dc3ea40558132))))) (q (q (q (q (w 0xac09f80a10052 0x3b4057814119a6 0xa604c8e6900aa 0x15621684770a35) (w 0x1bac10582411189 0x26450884c08133 0xac09f80a10416 0x26607680af0282)) (q (w 0x3cb42b48ae7169d 0x231446b886b103e 0x8bc04c826f115e 0x28424085a703e6) (w 0x13e40a08cd300aa 0xa4057820b01da 0x26dc5064099827e 0x17c03081f3083e))) (q (q (w 0x26437982210136 0x3df2014c13f0052 0x1204030809b18aa 0x266418e868c8133) (w 0x50612984310c2a 0x21ac0a08c9d0fb9 0x14cc27c82e3136e 0x88624080610136)) (q (w 0x20dc46d85bb062d 0x283446286eb1176 0x8a411180990442 0x82c27c810903e6) (w 0x2bc457812308e6 0x17c04d851b0a42 0xa409380550902 0x48c4ea80ed027e)))) (q (q (q (w 0xa609f80ed0052 0x4fc0768a2b195a 0x15542a788ae8133 0x88627c81090862) (w 0x8be26180231319 0x4fc0f580290985 0x2640cf8a650132 0x23aa04cc13f01da)) (q (w 0x1bac004836f0136 0x1b8c76841eb941a 0x1314462836f0bd6 0x13e408481eb153e) (w 0x22bc014820b027e 0xac2aa80ed0132 0x266110878f0f4a 0xa404c80ed045d))) (q (q (w 0x169c0f94029827e 0xac26184910902 0x7e409f8b730142 0x15545f340998052) (w 0xa40fc80af19a6 0x2f9a0f5c13f0132 0x504171422183f2 0x139c0f9805d141a)) (q (w 0x1bcc6a141418136 0x88422681411422 0x148428d842b0a66 0x82c07684f90212) (w 0x22bc04c800303f2 0x21ac09f81eb024e 0x32ea057c0af0052 0x4fc04d802903f2))))))) (q (q (q (q (q (q (w 0x2bc57e81f28283 0x4fc04c809b0282 0x39a2014c02903f2 0x243a04cc029167e) (w 0x262057c5530af2 0x26604e80af0de6 0x215a09fc0290aad 0x4f40148b3f0132)) (q (w 0x1bcc15880030286 0x39e44c388568283 0x7ae0368479046e 0x19140f58057015d) (w 0x54c0a889070af2 0x2640a08553029a 0xac4001813d0286 0x50651e868e8133))) (q (q (w 0x37a20a8cd8110b1 0x147c06d40998132 0x266379809882a7 0x3f40ea41eb9c4a) (w 0x88608788de8417 0x12240a38edd0291 0x2cfc0148f0e845f 0x284a137c5810483)) (q (w 0xa7e051874f0ce6 0x762187c6dd0d1d 0x2e2218bc5d10322 0x252a1b7ca9d0212) (w 0x13141b743ad8d2a 0x26bc0fe436f8b66 0x122618282e08903 0x79a25ecb490481)))) (q (q (q (w 0x1dcc13c841319ca 0x9042ba890e89c3 0x96c24444f78882 0x146e48a87468913) (w 0xc5228ecc3b054d 0x3b6a18acaf3056e 0x9c73880cf183a 0x244e480250036)) (q (w 0x63c0cb8193078a 0x93412583ff1c56 0x1c421482c5062a 0x1bc4373823d0afa) (w 0x9345df8af2804b 0x8f437880250f3a 0x1c42168429058a 0x2244102881e804b))) (q (q (w 0x147e48081e4847b 0x69a290c5c90bf5 0x2a6a0d3c5af18ae 0x4dc15945338b42) (w 0x15465128a9a8a93 0x210a1dfc3bf03c5 0x1fb440987f90406 0x154e77184868407)) (q (w 0xf5446684cd19d1 0x15f648f8c328ad3 0x37a417b89271e2d 0xbde670865b1cd2) (w 0x16062db85b50d3d 0x11ae120846b1795 0xeca2cfc1330a55 0x16e457f43b38436))))) (q (q (q (q (w 0x24d22d0c88d1116 0xd9c2d3c8af0212 0x104c3b5898f1c36 0x16d603c82d1059a) (w 0x16d44fb82cb1469 0x37bc42c45b58232 0x18a605f88588bef 0x18de2e183df0e89)) (q (w 0xc1433a86e50c99 0xca471d43058496 0xd944d281e28653 0x22c55388fe8c93) (w 0x193626184bb0aae 0x249a333c7d51525 0x592339c2410b0a 0x15fc11c8b7d0516))) (q (q (w 0x26ac42c428b81f2 0x37b437a88c68cfb 0x80641c884f0402 0x1b42268c70909a1) (w 0x1f84344c68f0d2a 0x2bbc29f872d063a 0x7f229fc3df0232 0x98c6d1469f922a)) (q (w 0xece1c183b28d97 0x1b462dc896b1761 0x1b565f488f11469 0x95236ecb1b0ed9) (w 0x17c474f4255940e 0x1d3e18f86488e37 0x17a43a383470b01 0x114c48187a50d6e)))) (q (q (q (w 0x2424584872f11de 0x1e4e08c8b2315da 0x1abe29e8b630d5d 0x224c709820d0f25) (w 0x16023cdc8e110da 0x17a43a3834708ae 0x240c3d286b70d72 0x2424324872f11de)) (q (w 0x4842ac458183c6 0x1e7e18e83648f3b 0x243d5c09d1419 0x1f5649a8af50a2a) (w 0x34823eec19918cd 0x78441647e583c2 0x26600380988fdb 0x1a2099c1330739))) (q (q (w 0x4d4237406983c2 0x54e0a98d1a873b 0x2b5a237c7e5149d 0x2fc06447e58006) (w 0x9045fd8af48193 0x39a41318a0c8ffb 0x275c01485b0901f 0x2bf2416c47d033e)) (q (w 0x1cac47c88051256 0x5b41588893109e 0x37b4329860d10b2 0x20b428581950562) (w 0x183442c84a300ea 0x295c25f472b8a22 0x142c23e80570e56 0x200c1758ab68e57)))))) (q (q (q (q (q (w 0x2164426887f106e 0xac421c8bd51122 0x1c8441684a300ea 0x1e42d8850b082a) (w 0x3df423e8cad013a 0x216e23e8cad013a 0x1eae42d87ab19ad 0x23b242dc4390ef1)) (q (w 0x22d63d5805708fa 0x1c269849915f9 0x128c03a872b105a 0x1efa464c7ab032a) (w 0x22d4464842f0c02 0x1cac003819509a6 0x20b425180750f56 0x17ac705888c8f7f))) (q (q (w 0x1d943af87ad0ed6 0x5b446b887f077a 0x27c455885b31bda 0xc7426282b10b9e) (w 0x1264217853d0d1e 0x11f402b87bf097e 0x1c0ca84d3116a 0x1cac41684a300ea)) (q (w 0x23e444843bd8f56 0x1c84269c84d1006 0x1efc4f58859077a 0x37b445a85cf13e2) (w 0x1740ca80570e56 0x1d441687ab02da 0xef6158847d0946 0x25546c08671097d)))) (q (q (q (w 0x2cca395c263013a 0x1eb42f687ab8ace 0x13144578ccb0ee2 0x12fc5498d25118a) (w 0x1efe158889117fa 0x28241dc85450d01 0x17fc12988c505a6 0x1ca43da8bad0de2)) (q (w 0x23e445781170226 0xf64747810905d6 0x1dac3f5874911de 0xac444882091996) (w 0x2bd428286448227 0x3a3c08481130882 0x1efc03c809b109a 0x1c46e889107b2))) (q (q (w 0x181439082b10086 0xef4670872b10b2 0x1c84401887f08fa 0x19142978c868087) (w 0x10a089c4410482 0x10e1de81131522 0x1c2a18e5f19a9 0x33b2089c3bd08fa)) (q (w 0x2747be42d38de2 0x5c41b743b98086 0x36f449f85ab109a 0x23142e18d9905ca) (w 0x381446e883710b2 0x9d4413887f1122 0x12fc2628a570a0a 0x2a8439082b117fa))))) (q (q (q (q (w 0x11f40218113115e 0x18e432341138772 0xf4c6498c950496 0x174402c855107a2) (w 0x16bc5508cad0052 0x2a440d28b390dd6 0xac423e80430226 0x27ac7344043877a)) (q (w 0x44e02b805d0086 0x44e08980431419 0x220441c8ab71009 0xbbc4b786531126) (w 0x22c04d809d10b2 0xbbe158804300f2 0xa1615882850635 0x44e08982ef19ad))) (q (q (w 0x65423e809d1959 0x10dc32642ef8226 0x9d623e82750852 0x181a18dc9490975) (w 0xef400182750052 0xef423e800719aa 0x1c66a436f832a 0x44c0ca83bd08fa)) (q (w 0x76c1a7833e8773 0x19cc362824506ea 0x6b40148ce11796 0x22c027809b0a5e) (w 0x90425e898704ea 0xbbc1b783b91526 0x11f40038113032a 0x44e02183bd0562)))) (q (q (q (w 0x2a4425e80431cd1 0x69423e85af077a 0x6dc42b40438226 0x1f2c21784bd1402) (w 0x262420d85af0052 0x2a440d28b3909de 0x44e02183bd08fa 0xa42e58cc90635)) (q (w 0x33542d885af0836 0x10c1de847d000e 0x1b944078b78836f 0x44c02185a90052) (w 0x172a089c47d077a 0x6dc02b811311da 0x3152021c04308fa 0x11f4549804300ba))) (q (q (w 0x11f4656809d0006 0x35ec2d14113813a 0x23142c8835710c6 0x22bc377841f136a) (w 0x23bc0b482a8836f 0x10443b586bb0d7a 0x31f44f888910dee 0x35ec4d042458486)) (q (w 0xebc4268a45102e 0xcec34682450dc6 0x2e5427c81b70356 0x126463e803f0b52) (w 0x10c4476842f1256 0x5b445784bf098a 0x67c0a181a5032a 0x36245378043000e)))))))) (q (q (q (q (q (q (q (w 0xb8c30a8dbd05ca 0x44c37d8c5100ba 0x6de23e8003013a 0x218c6bd82af0d49) (w 0x22bc37b85cf017a 0x22bc4318c04848b 0x9d42c7835684eb 0x91437189f11122)) (q (w 0x3044d1830712fe 0x6dc2168a111d76 0x69425f843111da 0x10c003819f0286) (w 0x36f417281951b12 0x314402e82e304a6 0x11f4001809d0226 0x205c157859c836f))) (q (q (w 0x1fbc42680bd1122 0x17e401f85a913e2 0x2ac40d686e70dea 0x29bc0db8d790dda) (w 0x11f404e84bf11da 0x6940ca805d02da 0xc003819f0286 0x2c8a05ec1130086)) (q (w 0x21ac089c119181a 0x20fc6598850836f 0x9d66ad884c848b 0x11f404e80bd1959) (w 0x219c26a87f4817b 0x387c46d42a990da 0x2374435889110fe 0xc7c75a88f285df)))) (q (q (q (w 0x21ac43f884d106e 0x3ae4247431b91ba 0x26c0018007017a 0x41c578433b99ae) (w 0x148419d433f83f2 0x338c2158463067e 0x7e404584b7089a 0x10c00180070286)) (q (w 0xf5a19dccd70136 0xcfe66b809b0116 0x188a1a7c4690ef1 0x1fba19dc33f0676) (w 0x22c19f833b0dea 0x216a19dccd70136 0x16bc05e8ab1130a 0xdbe66b809b08fa))) (q (q (w 0x5a41d3834515b5 0x10e425d834f08ca 0x123c6688c7d17aa 0xc0a1833b06de) (w 0x2f4021847d000e 0x7e466b809b0116 0x22c3e0833e8117 0x16bc25e8e048117)) (q (w 0xcee05e885908fa 0x213219fc0bd1ef9 0x35c4435434f9d3a 0x2f419f80a70862) (w 0x22bc0458cd700f2 0xcec0038cd50086 0x11f42d885af09f2 0x22e66b809b109a))))) (q (q (q (q (w 0x11f43908bfd18f9 0x22c0cf8057032a 0x29c3298200814f 0x2f442c8195033e) (w 0x67c42640a78116 0x295c50642018116 0x15c23e84bf017a 0x14fc41b433b8116)) (q (w 0x16cc43f886b11ba 0xcec28585cf08f6 0x22bc47681a5032a 0x29c02180571526) (w 0xcfc045847d0402 0xdbe76b8aec8677 0x5b42e784f9036d 0x29c261843111da))) (q (q (w 0xcfc54988af0402 0x22c021805708fa 0x2834390831a836f 0x6940ca80bd036e) (w 0x22c19d80a7033e 0x4240f340438086 0x29e28885ac8117 0xd9434c83210eed)) (q (w 0x6de0518c36833f 0xe1435b867906c9 0xc6e52888588403 0x2d92190c10912ad) (w 0x7b4208433b811e 0xf7415586d283db 0x152c6d485e88557 0x1dac3b8878f0f5a)))) (q (q (q (w 0x342db80d4867f 0x51c2f485ed08b2 0x1d5c39287ad0292 0x304c1b28649008e) (w 0x8ba06ac10b040e 0x17a42f6800d0302 0x1eb40a481e3129a 0x42c10387250e26)) (q (w 0x16dc33c8afe801b 0x1be43bd83250302 0x3dc38e871f0e96 0x116c00780d70a5a) (w 0xd1c1038149028e 0x115c0cf80dc81af 0x17b40c080130b6e 0x1ec40f1894d0bd2))) (q (q (w 0x35c391872711de 0x1d9c35c8367068e 0x35400687d70eae 0x3562b982070216) (w 0x35e04980a50ff5 0x26c407bcda70011 0x51e06b87fb1bb2 0x51c32886f31009)) (q (w 0x17940fc839b1c1a 0x32920a3c21d028a 0x67e63681818de6 0x3a34117cc1f1775) (w 0x7e441788311bb2 0xc9610f8213028a 0x8be6ec89b1045d 0x8bc13286f31145)))))) (q (q (q (q (q (w 0x8bc4c081f2845f 0x67c19288910126 0x51e10f81f9028e 0x24c17083071045) (w 0x5142f281471006 0x3be4103884d043a 0x24e2f281451046 0x207c0a3c9c30011)) (q (w 0x67e0fc89b10126 0x7e40cf8b7f103d 0x21320cfc5930126 0x34bc59d819f1daa) (w 0x81e1d58ebe833f 0x8762dc896d0fa5 0x1f3c1108b5f0d71 0x15343cb878f0eb2))) (q (q (w 0x43c67087990862 0x3ccc35b421f8712 0x164a117c98f0f9e 0x87c45787990882) (w 0x14ac004432599c2 0xc940848593017a 0x87c4578ce1088e 0xc9635f8c1c817b)) (q (w 0x226a1a3ce6510b1 0x42c32443659682 0x249465543ab8712 0xeae18f83aa8773) (w 0xef6538895117d1 0xd5a20dc9e910b1 0x2f7a20fc12b0062 0x1a8c347444d8b72)))) (q (q (q (w 0x24c40f43318662 0xd641a6868e8127 0xd666588858869b 0x2b2222dc0931189) (w 0x2592234c5751bb6 0x116a23dc0a51936 0x330c461445b8dea 0x123e32c8657113a)) (q (w 0x19c0ea83510eb5 0x13ac6f4435187ee 0x20f448384db097b 0x5a407f81d1039a) (w 0x38a40f58161037e 0xc4411f803b074e 0x32420dfc1f908b6 0x52c06280cd00e2))) (q (q (w 0x108402880ff02ae 0x77c0ad8500819b 0x76a0a5c06f0012 0x6fc5ac41d19cc2) (w 0xe8c0df82508987 0x116c0fc84c30842 0x2f1c2e8814a89d7 0x13be00480310d86)) (q (w 0x17440ab8949019d 0x2640ca81db03aa 0x116c275806f09de 0x13ae0fc84c30842) (w 0x3e418b85831add 0x116c26184eb0242 0x57c2ac44c383f2 0x6c47b78e9701e2))))) (q (q (q (q (w 0x48407c825100de 0x354471a44eb800e 0x2d8c49580711c4e 0x2ddc2988153085e) (w 0x148602885590aba 0x241c0af88e919d5 0x33a028c0510a42 0x14860e781531256)) (q (w 0x14840668d5103a1 0x3fc0ad81570ab2 0x10841d184eb00a2 0x10841d184eb03d6) (w 0x6fc0fc845b0dea 0x1460df8b590986 0x2401889c9178d 0x3361f581550536))) (q (q (w 0x3bfc5e380db0295 0x334004812b0062 0x13bc1f58ac51e36 0x9440378ac514b2) (w 0x14478d83eb0746 0x1460df81f908b6 0xd42066c12b161d 0x3f406680090326)) (q (w 0x1440fc8b750746 0x390c128414b88b6 0x14418681bf0296 0x1aac22f80da8297) (w 0x7542ec80ef06be 0x1614483831718d6 0xf405a80b90182 0x3f40908e2902ca)))) (q (q (q (w 0x23a457e80da816b 0xd04355835e8173 0x160c0ca8b630172 0x5940ea81df0b0a) (w 0x2d4004809900ce 0xac41d180fd019a 0x7e422d814b04a2 0x2d64028830d037e)) (q (w 0x2af42ac4051837e 0x1bd44a34099820e 0x2d40288836816b 0x2d43308848816b) (w 0x902028c6f500a2 0x11b2057c935015e 0xf5a05ac24d171e 0x1082028c6f500a2))) (q (q (w 0x2e61d38161050e 0x3472066c19f091d 0x34a2083c5830256 0x2584093809f1482) (w 0xd14066409f8de6 0xac437a896110b2 0x116c1d381f900a2 0x35a066c6f30d8a)) (q (w 0x231441b8651042e 0x33400489c311ae 0x1bcc276896100ae 0x7e4028809f0dea) (w 0x25469440cd88b6 0x156406680d79572 0x13b44b080571512 0x14404f81270de6))))))) (w 0x66c1f908b6 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289410566),(6,1062181873515685699593299025945),(8,4612122900030191558685),(11,1035928528602734689),(15,109962371203209),(18,2509133319377256148046265112214714566136963119),(20,14161666199),(27,1008920128266493985),(33,14698537099),(34,309514329630138465305336471574),(36,6368961361402918594352950725189678),(38,2332719768173730046861926101008415),(40,118210453291041),(42,7896156836882275721362),(49,936862535705043083),(50,139104664281202),(52,932345738648887327),(58,102816619053134),(59,69823362131476081516896302),(63,7600878292668978028559),(64,15089792466903625818127),(68,1121499123901980838),(69,1288112508703596558),(72,79724190687278),(73,10201341985),(76,534855082637749314326195486856),(79,7932969234394791485575),(83,990912328974418034),(85,534855083633995103040919691402),(87,1040449725315358862),(88,113809185431665),(90,4361173681429363145887495629127814),(92,58337607533373880695701652),(93,68009715026031669142495374),(94,4685778894517870566322659622576153),(95,118210050777247),(100,5030609566527761580877169369702446),(102,118210453512225),(105,8597218666330316988586),(106,2454411749914675955848129651376153),(107,8855153311844043726991),(108,2332729673507802052770283804803104),(109,995415378846400626),(110,34456525915544701768908806),(123,6161933183980342984842),(125,343040518906877851178566094303334310789267),(129,72844680538322124993282214),(131,7933005263191407755399),(136,105563586043937),(137,26297162157928485549760538),(141,1117019166458962054),(148,8338910223695779127410),(153,1040449723704696946),(157,7932937721842857205875),(159,972895730905170071),(160,76171477175660780352585842),(163,716158662683476102),(168,96768164454446),(169,8154442781860782784658),(172,96767157788718),(179,9298023790046486437952),(186,1085481322938507406),(187,569518312461471699435135221875),(188,12765583798203610259485),(192,1581135),(194,2072806),(205,8523382168580378509426),(207,9664471073),(211,66499000662538279307149450),(213,1080969475833340048),(214,123709286916303),(216,4462669911486872350414054800588938),(217,6899865994574192230514),(218,1013423727491358865),(219,968387731083411591),(220,7637740264422146023577),(221,9334894774494520754291),(222,534852967607865303783185719431),(224,1040428282691068039),(226,1085494518957351078),(227,309521584070553915114050027549),(228,62871116281940435107168392),(244,104576695600647841765367834),(246,284745856294081232413839851546),(247,48362899542837422411882630),(253,864778000343957537),(254,12987052816778924843040),(256,7626953570371634206016490975977494),(257,864778000075456545),(259,75263159303789047847223432),(261,56826191963904516446953612),(270,309514329630138465305336471566),(271,69819930712773014048923673),(272,11437526309087280939033),(279,11475009787481610190904),(280,299610809352780439751368302624),(281,13024536289673212559420),(282,66496713050082214595928203),(286,105563317084191),(287,869298093518168209),(288,127008090284239),(290,41210611604507597074156980532410581022),(292,222104838832168),(298,10847766404543237382150),(299,100616656707630),(302,8486434621845811880075),(304,824254950284402785),(308,69823804979453883109982342),(309,1085494518957334663),(310,8486322025807343861928),(311,1121523315238363340),(314,100066162040855),(316,3547423),(319,12987052816778589241376),(322,594267440659900176538755268723),(325,68010010214469245141696659),(326,9150666051479267647654),(327,136355549880457),(330,1032495794575179479080858001434),(331,8486344547104082747565),(335,1085494517682266247),(337,614074481362280256629311094918),(338,71334740879533037279838348),(339,6936818041063652671602),(340,871582331471045670604538036256),(341,114859537981668596111482906),(342,1013428127752511641),(343,1116998272919207993),(344,1581239),(345,932332544376094855),(348,127008760848519),(349,6936818041062712983666),(350,5111711971772808855189187672096916),(351,138554371571901),(352,9298240007363049431182),(353,932341891030114350),(356,130869429999517199419834399),(357,10588683330128273858582),(359,37782289463144991374442527),(361,1085473073916936225),(364,8043712770123626758286),(367,1013430326775996573),(374,747675611052908593),(375,96723363845181756778397728),(376,1974368),(377,1842034374364004401),(378,968376734893449369),(379,74958013047124220634210396),(382,1008911880251703329),(386,8892375593004454764713),(388,132504104607790),(391,9150580471538992431218),(394,326705636228948679571119993354664251891852),(396,1013431422864801934),(397,837760799686606894),(400,45639348037424201655902222),(401,8782565626846194627026840682053672),(402,131957033476273),(403,963884132261617799),(404,6863017558367844589683),(405,100617462112370),(407,102816485367922),(408,1121511768084078706),(409,9150666051479267565703),(410,1085495068377850032),(411,100617327632498),(412,102816350888050),(413,1085463728604979335),(414,819754100241612915),(415,794823699591872109683300106262),(419,72846340961464289342849070),(421,14020088496554242416693),(422,115461137539186),(423,10552357352161302282254),(425,8338914727845095194738),(426,9150449855604658192552),(427,7969808679346279465096),(428,9150666051477992169518),(433,11437499272096421175334),(434,131956026753114),(437,616567892599378012461369319538),(438,9298276029016866521177),(439,554633710815942456725437931546),(440,136903090692231),(441,9298167930527289598045),(457,136354474958935),(460,309512515282083774287235506198),(461,1008911879848984609),(462,842273747377578119),(466,75264635128894884081279129),(469,299616248301339463385859964953),(470,83022993858674),(472,1116998273120780440),(473,11806208971389616201745),(476,1040432131384664214),(478,299616248522722925113529073690),(479,18136064199188913963876374),(480,10551947467966604615705),(485,6899906541816393212058),(496,1842040971433844776),(499,869297544567799922),(500,106115422871725),(510,69520872417657841049870433),(512,15906611389),(513,849264650346164774728439889952),(518,36574175444400187866800160),(522,1085484072322023622),(524,13873000950870357991480),(525,1044962120432017454),(526,8486470650642897944723),(527,65289927174381174294454407),(529,972895730972352647),(531,30830707804499984368852998),(541,15237573621365682618418),(547,1040455773166362759),(549,1974396),(550,114852565094406982325723196),(551,7708107968795989421022639869624376),(554,72543814313632103021019278),(557,12953255969),(558,871585958248666644077842006032),(559,995414828620832910),(560,8597196169775274377330),(564,4564079491784342178976005706940556),(565,1040455773166624969),(566,455612715245090992391564951686),(567,4543799551110257259754182165364767),(573,569514986845448530283528970374),(575,66196584758190690435940467),(576,12655011423452152913952),(578,6899798440580788371594),(579,8301958157414907936913),(580,1085494515534733454),(582,15975290227836303171598),(584,113813212414094),(585,37783101264017565484982304),(589,914318695957930123),(590,13023964301730452537376),(591,788217356501565579),(598,1884366),(599,29319845736435318991872026),(606,116562259984529),(612,123323420671523352985853984),(613,113811198697502),(614,6936818041062914310258),(615,1080987069696835665),(616,5801009332402429955199370195550225),(617,58034269161180827448770586),(618,12987016787981905428497),(619,120407194820742),(622,932356186829086879),(623,1837521980254511180),(624,1072108970650359255324858507286),(630,968380033428308121),(633,1044962121572802695),(634,326707630253518696933628729457309870325900),(635,1040455223410811022),(637,105562780868657),(640,118761685377159),(643,118211795902578),(645,120410819158130),(647,117112149532786),(648,120410953375858),(650,118211661160562),(651,120410684416114),(652,981904030141407347),(653,10588994101595125514272),(654,56523739202121217682391154),(655,19647110820264355939172366),(658,230281935322067132098109628426),(661,8523382168583599734931),(665,8154447287109207810198),(668,1135043461982658749),(672,73752592536779443454320793),(676,968387730009702535),(681,37389000036512102301834581669250736267),(685,1121523314097250473),(692,5111721875293160009187239610023997),(694,12618117929805699014681),(702,41875550185329618828039415127968317470),(704,164715609056293214607258474154170909933590),(707,69823804979453883109982376),(709,8523364152535823220878),(710,69823472938063306794721394),(713,1687745),(718,19647258430245742634549270),(719,8523382168583600005267),(720,4543799551108154024646519560601626),(722,1085494515534741673),(723,1040445322906222615),(730,4685749151916334920945208932958239),(744,121510733349021),(747,124255217016946),(749,7600923336367873310753),(750,7932888169051407433874),(751,12987016787981636993041),(761,116010826260627),(763,1040432681274720302),(769,932347389729431687),(774,7896138809287613046923),(787,828762947018973298),(788,118210050646062),(789,114363102060679),(792,1121523315976560841),(794,113262180835386),(795,309521584070576445756839034909),(799,37783101318056363772248104),(800,138551351279677),(801,14020088496555383291949),(802,8892299034010014236811),(804,16926990841650492131721238),(805,138554573168829),(810,136354878570616),(816,86871888371745),(817,36574175444400737622622240),(818,968387731620216967),(819,69823509831548704830636170),(820,73753072219680453824766066),(825,72544072590571531473723507),(827,4422100148680620480214831994126451),(830,1040432131183132718),(831,13651113095329869389874),(833,134705409843314),(834,134705409581170),(835,8080642291464701821042),(836,114855701297610190408613948),(837,571996610354788219239751999603),(838,134155586650226),(839,134154512908402),(840,1099002567986659442),(841,124258908258418),(847,10588976087196683132960),(848,136905641074802),(849,136905640812658),(851,5608102962623408234510),(852,134704470073458),(854,36574286084320138514333728),(855,9150688563978101489821),(864,1121524412870746278),(865,118210990121095),(869,8523220017003560591474),(870,1085468127255666827),(872,309514329630138468605683499040),(874,299607786041985620508739362830),(875,86441553801713007995387935),(878,794811307032386466852062593050),(879,284752808613717738307371589654),(880,1117015867454496920),(894,216055242899462),(895,13651113095330674655303),(896,218254266155014),(897,1950145502217715726),(898,34456525915544702910005266),(899,222652312666118),(900,117578587760862821385158673),(901,224851335921670),(902,224853617901608),(903,3449143),(904,708131022280062442320593084447),(905,3514655),(906,3547451),(907,2535600816705977789725482202652727),(909,557139817803616813334603636872),(915,3547417),(916,1751932692720738310),(920,9150593972441799458873),(921,968361891486474385),(922,3187015),(923,36270136028414079079350296),(924,213310893555784),(925,14352026281799475060742),(926,102815008776326),(927,1085493969067368582),(929,14905428604010761609222),(930,309521584070576447957808676896),(931,12987070831177367224352),(934,8855405544759794778142),(935,284744042757759830836367278102),(936,2892087),(938,8523328107792261324935),(940,3547447),(941,103366643826827),(943,3383611),(944,3416379),(945,287236849089221411937397956634),(948,64685206127272410331078795),(953,3547457),(954,1824026575072108616),(957,220457719136328),(958,106390084357094681826557981),(959,224306009833544),(960,1098981125093744754),(963,3187019),(964,896308694488260742),(965,186372858675272),(967,3383639),(968,842261101920067729),(969,164715609056293214608402176802984980373530),(970,3514711),(973,2765619107595204950145381918234197714673066010),(974,972895731106128019),(975,1396214294534086678),(977,36574286205931623916429337),(979,87420772081710),(981,132497661435991),(982,3514721),(983,8486488679886492393677),(985,29319808829440772280672285),(987,968361891486376071),(989,15237960912789815353375),(990,4132561611054912176177),(993,986394433817034909),(994,3039519),(995,792726452680319022),(998,1117016964952383602),(1001,10551947470165694996494),(1002,72544072541027533700776050),(1005,8523377664984039940300),(1006,846779544954364018),(1008,3416445),(1009,36573585072016539659739153),(1010,842269348257259659),(1013,3383667),(1014,981886983817388059),(1015,864778000343892001),(1016,94905288935630121780789279),(1017,15436726385),(1022,69823509831548701609443443),(1024,968391032034115718),(1028,7505115550092362133623752429551632),(1029,864776900563828769),(1030,74054860457265503704383520),(1034,1040427732532715665),(1040,11806780964827048632352),(1041,123158188458017),(1042,896319142465953906),(1043,1008911880117420065),(1044,986376289995923601),(1050,1008911880117485601),(1055,9150449851754554531870),(1058,8043708259925788049435),(1061,846820507706706249576388157522),(1066,113262583988288),(1073,963870386419859479),(1083,9150593984536695742522),(1086,100615448084504),(1089,309519768837001462063827255318),(1095,1967609152768158539089066319929359),(1098,623996741355054502675345465458),(1103,15436726319),(1105,16108011726),(1106,9298276019114752237646),(1109,846816880043695580120248672326),(1110,309520072249192106574746091552),(1112,788217906391654539),(1113,1117015867252736089),(1116,9298023808194401697969),(1125,9298276029017134923869),(1128,74962256293718160435380270),(1132,9150449851753615007760),(1137,138548934844507),(1138,842273745229897842),(1140,14832836817),(1143,3383583),(1144,2629919),(1146,9150621011629736509529),(1147,11437373169657520209951),(1149,69823436008529866393845783),(1150,10551947470165694996502),(1153,3449209),(1154,123158187483167),(1155,119311441690777),(1156,29319698112917294823981078),(1157,36574286124867380446691360),(1158,842260551761551505),(1159,977397681265098894),(1161,13873032473868390686808),(1163,1425521),(1164,3088695),(1165,37782916774043986778521632),(1166,2892091),(1168,36574286084320138245832736),(1169,79169199546399),(1171,74962256293718162583183475),(1172,7600923336368410181665),(1173,116562259992721),(1174,990912328974811250),(1175,8117481711128026448011),(1177,8523224525002308313241),(1178,1040449725315334286),(1179,1044962120431952007),(1180,842271545871089778),(1181,1013423728900579470),(1182,1013397337400287374),(1183,968374535870169230),(1184,11437526296992653131814),(1185,86871082803233),(1186,1445724207648178236),(1189,134150553231474),(1191,837771247731761298),(1193,65287897906425678936473735),(1194,1044962122311065775),(1195,19647258394216945615552526),(1197,35063091916325800731099158),(1198,981898531509198990),(1199,1139513522008596634),(1200,968361891486441614),(1201,968361891486449817),(1202,932341340871843994),(1203,8301976171813350318225),(1204,2892097),(1208,37783211921949166198456352),(1209,102814874558598),(1210,3383643),(1211,29319845736440270149992480),(1212,9150449853955188408377),(1213,2580767),(1214,29319845686888028388589600),(1215,1008911880251736097),(1216,87421711769734),(1217,118211594018951),(1218,1013431426891784399),(1219,1040449725382910154),(1221,69823546729544850863652978),(1223,3383607),(1224,7121285482350571135129),(1225,2629943),(1226,19647073926779507122053142),(1227,1032479775902164654429017956383),(1228,26297162157928486757777430),(1230,3449175),(1231,26599578134303431016497166),(1232,26599578080260235488083990),(1233,98967926202513),(1235,7896026205551691227270),(1236,8523238035801190350995),(1237,1040432131183337622),(1238,9150593984536427307062),(1240,932333094467510411),(1241,932347937941610635),(1244,623994625218235238373639159953),(1245,7637794307617674379398),(1246,1621353595046060072),(1248,788217906391629963),(1249,87421711753363),(1250,842261101920067731),(1251,29319845722916825407553568),(1253,986403780940742794),(1254,788217356300238987),(1256,932341340804694166),(1257,50478224155869445255217178),(1260,842273747645841542),(1261,986406526632845459),(1262,3416411),(1263,710640149700285549333606301718),(1265,1085494517078237230),(1266,8486488680436113793171),(1268,1044962120432017583),(1269,1040432130981970062),(1270,9003029041347177382002),(1271,986391134678147211),(1272,1135012671697158205),(1274,138548934615101),(1275,19647110820264355939139598),(1276,116560246309013),(1277,66196252509633430609363084),(1278,8265123215508995563547),(1281,972895731307430035),(1282,118211795427475),(1284,7869884440546367514938403241328657),(1285,72543814295617704243101838),(1286,1966254),(1287,1135030266030686301),(1288,1080987070167130256),(1289,1040445877024571527),(1291,986375740105891990),(1292,968361341596418201),(1293,1116998273120780461),(1294,720663362091008139),(1295,132503030833198),(1296,932332543839166602),(1297,37783211921949166198521888),(1299,2332704912893443004169322554933270),(1300,3039543),(1302,65289669010057027776749704),(1303,118208171532426),(1304,8523238035801391882410),(1305,102816753819802),(1306,10551929453568162258958),(1307,4685689757393953241241532473016346),(1308,8043645194136902647841),(1309,842270998531358858),(1310,1135043461982617789),(1313,113810124955694),(1315,136352327213111),(1317,8892371076209278574706),(1318,63475689912756135013843058),(1320,837765749099577482),(1322,1687726),(1323,132505379938511),(1324,56826413324833400894414988),(1325,96718529974000387191210001),(1326,96720965439677298989531168),(1327,1945691385445941304),(1329,986406529451647123),(1331,986401578830520467),(1332,990912328639144083),(1333,968387732693991562),(1334,103915594293390),(1336,11585073225236054728730),(1337,96768432914478),(1338,1085481323139809415),(1339,103366643605651),(1341,8597025012095827361942),(1342,72846303838287613058605191),(1344,1687599),(1345,932341891634405515),(1346,8302003220902327795859),(1347,86865780940825),(1349,1013428127551529110),(1350,777500097263769103972054827067),(1351,8154429267762761384050),(1353,1040449725315760270),(1354,1013431426891849943),(1356,118211594215559),(1363,123709622509772),(1364,1040432681274695731),(1365,8043730777923791315082),(1366,1116998273120706712),(1368,123709890977992),(1369,1085463729074856075),(1372,788217356233130129),(1373,8523364149785433104498),(1375,842273746773524594),(1377,842273747041992818),(1381,1013412731167121555),(1382,96767426256942),(1383,842272098110136459),(1384,3579078226246335963158),(1385,120410617782426),(1386,75262532168530987465097330),(1388,1013423729169129617),(1389,127007620407462),(1390,116008879775878),(1391,26296202859679909463449614),(1392,4612122915974116999197),(1394,109412682498185),(1396,29319698144468883111936022),(1397,134702725243050),(1398,26599578080272879938953242),(1402,1040449725517127830),(1403,12765709902292852490266),(1404,1139526168338645106),(1405,1013413832088191132),(1406,114363102093451),(1407,29319845736440270149648410),(1409,37783211944481459865616416),(1410,932332544308986001),(1412,26296202859679909463449626),(1413,1085494518957400233),(1414,12987052816778052313120),(1416,8117553768722198642827),(1418,68009789024696388256235553),(1419,990912328974688403),(1420,1049459124130234482),(1421,1032495794575179479632694444058),(1422,8080642274973436698738),(1423,7932924208295196278922),(1425,10551929453568162258970),(1426,542278793642921171429886263318),(1428,36574286156377732552253472),(1429,8523413677836462268531),(1431,1747449987975569480),(1432,12765561280205473407007),(1433,1974392),(1434,11585253399457786454071),(1435,62569475050789542951002254),(1436,986403780672577675),(1438,869297544366366874),(1441,127000640020519),(1442,8302021240799134081227),(1443,118209782145162),(1445,1040449725516931207),(1446,83566574952471),(1449,11843201539279130247199),(1450,1040449725517127703),(1451,1013428124329910414),(1453,1017933926738837618),(1454,103915929870504),(1456,972895731106177177),(1459,8523233532200489115763),(1460,544750443698991235197847158899),(1461,13652184952592550117426),(1462,972895730301067417),(1464,846853145309220565352855535686),(1467,65289410557456870878118033),(1468,7785363769252576936051),(1469,37783211944482009621430304),(1470,65289927079803932852248712),(1471,932333094467477639),(1472,127008761258150),(1473,255041945254986797511415685137),(1474,1040450275608019079),(1475,6899902032168378056819),(1476,29319845686869884500394006),(1477,101716906573991),(1479,968358042658750598),(1480,118207768879242),(1481,63475173277808086433841299),(1483,1414228699687387195),(1484,777500097263769101223275757627),(1485,6899902034917492613235),(1486,8523409193480435769459),(1487,842273745968218226),(1488,842274297670320242),(1489,534854176828936409132123234440),(1491,1040427732599824519),(1492,972895730502393991),(1493,1589839395187032124),(1494,6863013045421294633075),(1495,990912325082046578),(1496,11806479192865622130720),(1497,990912328638898323),(1498,11806479192865622065184),(1499,842273746773524627),(1500,932341891634372743),(1501,932351236409311377),(1502,309514329630174497402702397472),(1503,1080969475833340078),(1504,93469629595694),(1505,846779546565034098),(1506,1121511768487010418),(1507,53199119357155448965939336),(1508,932332544577454225),(1509,1044962122311327951),(1511,106109382369367),(1512,106392593132303104835059741),(1513,788217356300263559),(1515,846849518089030855946956030024),(1516,121510599155912),(1517,114363102224523),(1519,14020088512500852293692),(1521,972895727683526770),(1522,6752228994339786801286),(1523,932353985255563403),(1524,11806461178467179749408),(1525,990912325216264306),(1526,851282596369686674),(1527,842266599142613106),(1528,990912328840200339),(1529,1040455772629557383),(1530,1121520564580032626),(1531,1044962121035858055),(1532,1044962121035997319),(1535,1040449725315375251),(1536,1080990919330308294),(1537,8486511185786645037089),(1539,12618090910408166268950),(1540,12618090910408166268998),(1541,309521584070535900715876286496),(1543,76170591286023999340290080),(1544,8043645194137707954209),(1546,986384536400289931),(1547,7637672709877576908938),(1548,824246703410585742),(1549,932333094467453073),(1553,1022413884181561479),(1556,716152614832693382),(1557,1013428126947156118),(1558,4612122915974116933661),(1559,1044962122311065646),(1562,65894168840374084862853258),(1564,6899902034917157068915),(1566,103916399558813),(1567,1842004685268148230),(1568,136355885252797),(1569,103366957998188231465033759),(1570,1747432393037717551),(1571,123709890822301),(1572,623987673857896919475488555039),(1573,102816485294234),(1575,8523287577596651708530),(1576,932356186829086859),(1580,1044962122311000233),(1582,1013412731167154318),(1585,100615582834826),(1588,62871485144761566481203340),(1589,8117414157133615882380),(1591,121510196109427),(1592,1040428282691272873),(1593,103366643761299),(1595,8523382166934332252302),(1596,85221950218374),(1597,10403111055),(1599,1098981675721973874),(1600,36574286124867380379582496),(1601,968388282986668167),(1602,1139531116342476954),(1604,113811198722191),(1605,1445775333328044058),(1607,968387731620257906),(1611,132503232192558),(1612,98416425255046),(1615,8043712770123626700938),(1616,837765749099683982),(1617,968387731083485319),(1618,1966159),(1619,1098979476430282866),(1620,986406526230118514),(1621,1040432681274695830),(1622,986402131404865678),(1624,9150666051477992497287),(1627,968376734960574611),(1628,1040455773166624934),(1630,96723215973969593341706272),(1631,916113412467674390415538610231),(1632,69521278340602505079373983),(1633,1044962121573064870),(1634,127008760782983),(1635,8338910223695174844530),(1639,990912327095312498),(1641,963870386017198219),(1644,11843354666614263267366),(1645,1121528813870399654),(1646,1040445877024710791),(1647,8043712773423704948874),(1648,1859699),(1651,12617969311018801094687),(1654,1008911880251637793),(1655,614090803558089643885612679282),(1658,788217906391621767),(1659,6863017558368448749683),(1661,96217938935951),(1662,27808651527870649867649046),(1664,846779546095444138),(1665,1121511768352768114),(1666,123158188507169),(1667,103916131229862),(1670,986399381686542483),(1671,8265069192107898028065),(1672,8523413693231168536710),(1673,102816753819818),(1674,101716571013289),(1675,87421443252359),(1679,824250002012627091),(1681,9334894770645156020338),(1682,123154966519841),(1683,136901614207129),(1684,16107815086),(1685,1040455770481967273),(1686,1013397337601654926),(1688,842268247806033966),(1689,102815948431406),(1693,968361891486474387),(1696,75264155684704447117074579),(1700,98967926169768),(1701,101716906614955),(1702,105555331112985),(1703,1017931725836279922),(1706,64685132308770368613965938),(1707,869297544567668850),(1708,968391028141899890),(1710,792729753027223687),(1711,123709286916241),(1712,8523220017003292156018),(1713,2040038),(1714,950359589014364275),(1715,12987016787981905813536),(1716,837766299459616934),(1717,102266997956777),(1718,62871263855890825760309384),(1720,26297162157928485549760526),(1721,990912328639144093),(1722,9298167939323516395550),(1723,1121523315976298665),(1724,1013423729169260689),(1726,8523382168583667310797),(1727,123159664853081),(1728,96768768655499),(1729,1040455771018895529),(1731,128104447197230),(1733,569518312424582741825109966982),(1734,1022416083205062823),(1735,6936818041062713122950),(1736,9298167934925336166493),(1737,34155069282443883503075345),(1738,9298167922280885215325),(1739,74961665934843113161072789),(1740,29319845686888028321480733),(1741,69823546725038498564456586),(1742,23575750664013640577925126),(1743,14832722075),(1744,85772108046369),(1746,37783211921949165929889821),(1750,986406525491798130),(1753,824246703410618515),(1755,27506087995559712257204238),(1756,4219253764885110406635521900691482),(1760,720663362090942603),(1761,824246153520562329),(1762,1013406134097330321),(1763,932341341542989970),(1765,86871888109601),(1767,8043492070650799120522),(1771,927828394523099279),(1772,932341340871843987),(1773,1013431426757615773),(1776,309512515282083774287235506190),(1777,10552249232232993202190),(1779,842270998598623371),(1780,1966286),(1782,105563720744993),(1783,1040432681274720431),(1784,1040437628540108969),(1785,8080516174183870578843),(1787,8523364137141049614495),(1788,11437499272096421175318),(1789,842274846889312426),(1790,1139513522210095258),(1791,15200680102428179562528),(1793,846779546028318867),(1794,1884207),(1796,85765866643483),(1797,96722588789153246367678496),(1799,136349643186265),(1800,9150296712869919252510),(1801,9150666030035837517881),(1803,8523368657782637453447),(1805,11437373169657520111647),(1806,1135043461982658740),(1807,96718677800160054364004384),(1808,10551803340134145040398),(1815,118761685672083),(1817,93469830922286),(1819,41874454680166658051635680586850631702),(1820,1837537373954220104),(1822,1040455772629491847),(1823,963857191877664907),(1824,1085494518957334697),(1825,102816485187731),(1827,74962256293718159898493070),(1829,1040445877024596103),(1830,788217906391629969),(1832,8523413693231168536719),(1833,37782510950181810334679046),(1834,7637789812264853913735),(1835,87421711687819),(1838,1085491219147350155),(1843,11437733493362508881970),(1844,1966310),(1845,8302030215008878731401),(1846,136345952133207),(1848,9298276030114096889970),(1849,12027628456416746266630),(1851,100063678832697),(1852,4239479217460481894408915371786376),(1853,76169411027718040785748122),(1854,102816619585650),(1856,1049437680767713326),(1857,96768164479022),(1858,792727003308638254),(1859,96768433111086),(1860,932347939015188526),(1861,932341341543014539),(1862,7637821337461775802507),(1863,2398346971400487747601),(1864,842267148361449518),(1865,842268248410013742),(1869,8855301933380123099169),(1872,136343804387383),(1873,13024221019002028417038),(1876,1040432130646196270),(1878,16107814959),(1882,95667175546895),(1886,240186664156269352916145717279),(1890,127005875298350),(1892,113643491624268673533354039),(1895,4543710409148386094868209466605594),(1896,138553095626845),(1897,981898531508961418),(1903,1540347084392824919),(1905,4462655047742850250367179798225035),(1906,1966127),(1907,1499200),(1911,1860035030454681622),(1912,1581176),(1913,1581180),(1914,284753715345052498618726211606),(1916,1581230),(1917,1040445323107950673),(1924,106109382369305),(1930,1581168),(1935,986376289995858059),(1936,8523364149783822516363),(1940,932332544376094859),(1942,79172421296209),(1944,716158662213771398),(1946,117657945710681),(1947,9150666047630171045977),(1948,932345738918355079),(1949,968376736571383955),(1950,1581152),(1951,106114751733806),(1953,74962256293718160435437736),(1954,1040432681274703918),(1955,126458871267424),(1956,6863013053119621095596),(1959,102266997907502),(1960,1040455772025577647),(1961,1878120897555611674),(1962,12987016787981636984849),(1963,1884353),(1966,132503030800430),(1967,86867928424477),(1969,7933036814229268684846),(1970,55616380669045303061651592),(1972,12618117929806504124441),(1973,1040445325121503367),(1975,56825306493165181198278796),(1977,121510397894811),(1978,86867928686625)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573637 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x258407180d708d9 0x27c37984ed024e 0x13b44b080570012 0x101405c414b813e) (w 0x2465b89c301c6 0x258402b81270496 0x27c066814b09da 0x7e422d80510dd2)) (q (w 0x38c06b80b48173 0x27c05c83a30012 0x258402b81270de6 0x116c02884ed03f2) (w 0x27e67d885880a3 0x14461586591a1d 0x7e467a8859026e 0x7d40508027011a))) (q (q (w 0x200a046c13703f2 0x1edc40f88910436 0x236046805103f2 0x174205acc6f03e1) (w 0x14417e897f0d86 0x4ac61540b9811a 0x172455881fb087e 0x2e604680510172)) (q (w 0x2164082802513f5 0x31c067808f177e 0x1c42ba86f1000a 0x15fc0fd8203154e) (w 0x1440fc80b90bf6 0x187445140cd811a 0xcc00f828f15ca 0x15ec1018c83019a)))) (q (q (q (w 0x1bc437685fb0afe 0x2e4046805103f2 0x1440468d04803f 0x10fc516401f803e) (w 0x1c4037842f04a2 0x2e628080c68067 0x311a066c1f90062 0x33467685fb0d86)) (q (w 0x336046805103f2 0x17ec62380350171 0x7e406682fd0406 0x118205cc08d00a2) (w 0xd423884230cee 0x174c6238ba9087e 0x7e417e82030bf6 0x7c046800500a2))) (q (q (w 0x311c0e78106806b 0x3fc01940cd8bf6 0xc420f816902c6 0xd409580cd19da) (w 0x23402881f90172 0x4ac01880988067 0x7e401981fb0fde 0xce046800500a2)) (q (w 0x15fc01ac0511a09 0x33604680330173 0x2efc0128105090d 0x31c067808f10b2) (w 0x1c46ed8575000a 0xcc55386f10406 0x3340fd81f905fa 0x1282012c08d00a2))))) (q (q (q (q (w 0x9400d84830582 0x376c03886f11906 0x7ec10186e7154e 0x7c01980cd05fa) (w 0x234001805103f2 0x80c6158cec803f 0x74010808d00a2 0x357c2ba855c804b)) (q (w 0x74012803105fa 0x7c04680510042 0x1446a6884c803b 0xb8a012c81f011a) (w 0x228a019c2e11a96 0x58c07f8b85035a 0x740fc857f0256 0x26401286f1003e))) (q (q (w 0x7e4012812b0afe 0x23401a801d000a 0x37a200fc009003b 0x7c02180258de2) (w 0x15fc3ce408d806a 0x23e289805103f6 0x144c04785c91765 0x135a046c035011a)) (q (w 0x276c00f408f803a 0x258c6d0401f83f2 0x3c7c3fc409983f2 0x244b1881f041e) (w 0x740288099105e 0x2c4204cc1f913b6 0x23c04c80090b92 0x23e0fc89db003a)))) (q (q (q (w 0x285a00fc01f0119 0x3c7c1cd4099824e 0x14400f809903f2 0x7ba00fc08d011e) (w 0x7c41a8827024e 0x7e44ed801d00a2 0x23426b808d011e 0x144088401f803a)) (q (w 0x24ac25f408d918a 0x2662b08240811f 0x33604681f90e65 0x10206bc0511121) (w 0x10606380cb050e 0x7400481f91a75 0x49c0fc8a1d020f 0x23406680510736))) (q (q (w 0x14c4156880a819b 0x34a2088c0510bc2 0x7400488b11362 0x17ec08881f91a76) (w 0x7e43738aa70de2 0x62403684688223 0x34ec2fd80090afe 0x1b600e81f90baa)) (q (w 0x2aaa09bc0511015 0xab45ab81f100ae 0x7e409bc137024e 0x52c03681108297) (w 0x286437884f480db 0x26c46e0804f0be2 0x1b40fc81070312 0x33400f81f9026e)))))) (q (q (q (q (q (w 0x357c4008b60809f 0xab2036c57f003a 0x17ec58280db016a 0x7e4093857f00da) (w 0x20dc108889080db 0x21643788eac816b 0x102083ca2f1b8a 0x7e42bd8aa7092e)) (q (w 0x367c18c4111803a 0x25456c81110bf6 0x1b603681f9020e 0x357c00481311405) (w 0x1b42748aa7003a 0x1b602780cd003e 0x395c40f80510169 0x24f205ac04f00da))) (q (q (w 0x21c06680b5024e 0x37a2027c04f00da 0x1b9c46e406d89e2 0x1bc43288e9a810f) (w 0x144027806d0bb6 0x1b6028804f1a0a 0x231a05ac2730e6d 0x300c06b8f750c9e)) (q (w 0x136c27389070482 0x13c02882fd19da 0x139449140cd80da 0x13c42680cd00da) (w 0x4fa036c0511122 0x311c066ca8b086e 0x1fbc2bf81078bf6 0x1440fc820319da)))) (q (q (q (w 0x3346238dec8223 0x1b402881f90bf6 0x1440278d05009e 0x4de04b88588263) (w 0x4c602780b90261 0xc54126824b07fd 0x2cdc03181b1012e 0x18e21485d500e2)) (q (w 0x1bc40318aa7020d 0x4c417e81fb0dce 0x7c02881f90222 0x228a083c06d009e) (w 0x3b8c0eb41118de2 0xd408381108263 0x1bb46824107809e 0x36c5ce8dec8223))) (q (q (w 0x7c02881f90bf6 0x41c120806d009e 0x1440278d05020f 0x52e4d18858827f) (w 0x4fa0aac30b10b1 0x4c205cc04f0172 0x192c250413180ae 0x18c09881b10906)) (q (w 0x376c03886f10082 0x41c55385750af6 0xbf40fd82030dce 0x7c027806d0172) (w 0x7e00e805103f2 0x17ec0b18e6b01f5 0x357c07880f301ce 0x7e40908a050ab2))))) (q (q (q (q (w 0x15fc373801f00a2 0x10601a801d0012 0x2df414587891855 0x1043f780090242) (w 0x7402881f90afe 0x2e743f94041806a 0x357c24385fb150a 0x156428a850901ce)) (q (w 0x2b2027c6f111ae 0x118c634871b05ae 0x17ec62381d3019a 0x3b42ab83d3003a) (w 0x63c71783cf009e 0x80c01a81f9003e 0x13e028804103f6 0x24a2031c44f0d69))) (q (q (w 0x1bc402784e5194a 0xd402080510406 0x1bc4102874c809f 0x2a9c24380e701c2) (w 0x2400f818f009e 0xd40fd881f003a 0x224402880410406 0x14d46af404180a2)) (q (w 0x54a027c5fb03ae 0x311c2e485d3019a 0x259c2fd404f809e 0x1645c3406d846a) (w 0xf406680c701b6 0x4b403685f1188e 0x19c02782df0ab2 0x1c00f81f90326)))) (q (q (q (w 0xf601a857f0082 0x14c1288e8b122d 0x7640eb83f107da 0x6b41018e9b01fe) (w 0x7e462385fb09ca 0x7c02880cd1bda 0x80a027c0350082 0x17bc55381fb0aa6)) (q (w 0x7e4027857f0aea 0x13e020803500a2 0x13c0c98b1515f9 0x10401a801f00a2) (w 0x20fa020c0350de2 0x176a027c8d90412 0x1040288e9b0ca2 0x207a01ac0350de2))) (q (q (w 0x35c01a803d150e 0x34a201ac0511bda 0x1bc400f8035017e 0x7c01a8cb71376) (w 0x23400ec01d03f2 0xbd4399839a807b 0x7c01a801d007a 0x3cc200ec1f900a2)) (q (w 0x345c4c081f1023a 0x392c2228c34803f 0x7c41b40358006 0x34144118d250432) (w 0x7e0fc85e51122 0x3e47b280e91cf1 0x8c6148142807b 0x14649584bc8083))))))) (q (q (q (q (q (q (w 0xf4020816101fe 0x7415880c5019e 0x9441d383110076 0x7e400f83f907ee) (w 0x22ec7688716807b 0x14bc02cc5ad0d1e 0x1040e48465085e 0x21ac00e88af17da)) (q (w 0xfac43f83d50562 0x94418883fb11ba 0x10600f83f907ee 0x10407580ed00b1) (w 0x58410388db1c3a 0x7340e1807102d6 0xe9c01d803d03a6 0xfe443f88dd04a2))) (q (q (w 0xf541f583fb07ee 0x21ac00e88af03f2 0x228201dc01f0562 0xc4c506403d8982) (w 0xe8c020c421060e 0x8fc0fc806f04a2 0x228202cc01f0076 0x7e4020406d8ca2)) (q (w 0x35b2037c01f0076 0x31e2046c8e902be 0x1a3a056c0cb037a 0x21fc4a781191bf2) (w 0x21ac0c48193109a 0x254c5e340b986f6 0x1a5405c80090062 0x1ea43ac89030d6e)))) (q (q (q (w 0x2b426285e70f62 0x77c2d98f73011a 0x16415881f91ede 0xea446d856706f6) (w 0x944186801d115e 0xec11f806f0746 0x14406740ad803e 0xc3405680ff02ae)) (q (w 0x7e403783a304a2 0x16400f803b047e 0x1a3c5bb86ae80a3 0x289c128830d011a) (w 0x21ac1bd83a90746 0x3dcc2d9823f0562 0x4640208f6f02da 0x3bc074884d1176))) (q (q (w 0x3dbc43f81870322 0x14407c8a5918d6 0x22bc0fc803b00b2 0x7c158886b003a) (w 0xa2430e403b8126 0xec0cf404184fa 0x22847468a0c8077 0x85c40188d70ca2)) (q (w 0xec41b801f0cc2 0x2952028c01f0de6 0x2408e8bbb1572 0x84c40f8d1700a2) (w 0x198400f82171006 0x3cc201dc03b106e 0x6ba028cd171386 0x37a47268dd91d1a))))) (q (q (q (q (w 0x1e4402886f3141a 0x1a3a028c22b1052 0x37a434a8965172e 0x18dc2e183df16f6) (w 0x1bbc37488db11ba 0x177c3d887150456 0x144401803b11ae 0x20dc0dc8de880a3)) (q (w 0x1bcc506822b00a2 0x9043d588ae80a3 0x1662b08a811c0a 0x7d2037cbcf115d) (w 0x28346f480a50052 0x14611580510de6 0x12b442c8b7f08f5 0x2e1456e408d9c0a))) (q (q (w 0x25840938b6109da 0x2342b0806f0456 0xedc11582b100a2 0x2dfc67a8a5480a3) (w 0x270452a408d8456 0x271400489b3033a 0x8ac028887f011a 0x235c339806c80a3)) (q (w 0x2367ab86f319c2 0x32c457a8043171d 0x14443798a0d1bd2 0x2374796821c8127) (w 0x2bc3748079012e 0xec46b8a0d1bd2 0x1bcc7ab8051109a 0x23437780931176)))) (q (q (q (w 0x1b2049c87f1eae 0x4ac09080090086 0x1b2056c6f311ae 0x235c28880ad15ea) (w 0x1b67ab808d0de6 0x5b40b98b3d106d 0x2bd467784f915fe 0x9042b086f30076)) (q (w 0x17a43d882790116 0x1ba42b080791da2 0x22ec6f48241015e 0x3d5c04986f300da) (w 0x213401d86ef011a 0x25741e8406d80a2 0x153403c816d0862 0x9e43c78a351646))) (q (q (w 0x23743a387b10f4a 0x20dc01d86e907d6 0x22bc08c88bb15a2 0x2134158886b00da) (w 0x1ba4768408b80a2 0x23bc3d285e9011b 0xec045887f0dae 0xac4435806d115e)) (q (w 0x2f3c45d8051109a 0x22e2c9806d115e 0xda40fe83db0169 0x1c3c3d28a710556) (w 0x1cbc47787610fc2 0x4645918b090e5a 0x190c3bd4093863e 0xe4439b875d07ba)))))) (q (q (q (q (q (w 0x2b41a4834a815b 0x17a413985630aca 0x1e946fc836903fa 0x1cbc47787e10e1e) (w 0x256a056c31f0e5a 0x2d627e869b0ac6 0x4c25584d11b39 0x1eb41b485eb05a2)) (q (w 0x2e63f487e70eb2 0x9241b480130e0d 0x2f7c3d883dd0eb2 0x3bc40fe838706fe) (w 0x5fc0568a350172 0x10240a2809302f6 0xc7c37488dd016a 0x1b4457811910fe))) (q (q (w 0xac44358051109a 0x7f477840938076 0x24c47b87570f5a 0x21ac43f831f0076) (w 0x22bc028884d0562 0x114c292409380da 0x1b7c67380ad8bda 0x2c2456f80470232)) (q (w 0x23dc3ab87ad0f2a 0x21fc01d8bcf063e 0x14442682b110d6 0x24c2e0806d115e) (w 0x1ba05ac6e911ba 0x131401e406f80da 0x15342f684310952 0x1cbc477899d0f4a)))) (q (q (q (w 0x95201ec0790076 0x4c37e86f30e82 0x1d5c1b4827305a2 0x339c056854c8173) (w 0x5fc05c87950f5a 0x1bc01e8b2302f6 0x1b445781190076 0x21fc18f8051109a)) (q (w 0x24c2e082b110d6 0x1be05a86e911ba 0x137c2a684530bd9 0x1532056c5c11c72) (w 0x22bc08c8019179e 0x2134158886b00da 0xf6c386401980a2 0x6461f8a7107ba))) (q (q (w 0x1e941b48273015a 0x23bc3b0870f133a 0x1bc51a872d0e5e 0x1ba446e8093016a) (w 0x46401d887f063e 0xac4435806d115e 0x7f200cc051109a 0x65c46d8b690b66)) (q (w 0xec11b86ef07d6 0x6403688af0562 0x2f4441b406f8116 0x2c8c47787a500de) (w 0xac443588af0076 0x1ba446e8051109a 0x4c1b4406f80da 0x464477898f146a))))) (q (q (q (q (w 0x2d634b8c808127 0x237435882f71e29 0x2da205ccef10dd2 0x170c41b823707d6) (w 0x1bc0b680b90b66 0xac400c86e911ba 0xa8418089908033 0x76c15a805304a2)) (q (w 0xfac0cb832f07a2 0x1082037c2370f86 0xb7205cc3a70602 0xad4004826d04ca) (w 0x2e412882fb00d6 0x44a035c2370562 0x1ce461f87351ce6 0x10bc00584511c72))) (q (q (w 0x13e423e80550012 0x19642d685af1142 0x3fc07c806b10b2 0xec0ec81db01fa) (w 0xac4435806d115e 0x16fc2e08051109a 0x20dc037887f046e 0x22c00c85b30b86)) (q (w 0x267c01e8b2280d7 0x5a471c8561187e 0x10bc005803908a2 0xa423e80550012) (w 0x16bc45084f90a16 0x216432c8baf0b5a 0x16cc45781190076 0x39c201cc5c3106e)))) (q (q (q (w 0x35a45d78d8d17da 0xe9c01c83010dde 0x1ac1fc83f704a2 0x14442682b110d6) (w 0x1bc43f823700da 0x642d985c3106e 0x395201cc6c90116 0x1bcc6f48e6904ca)) (q (w 0x2bb4229842680ab 0x196432b80591212 0x2c02a8859141a 0x5b40ca81910012) (w 0x16fc41b806f0072 0x46401d85c30b82 0xac4435806d115e 0x640458051109a))) (q (q (w 0x244a01ccef30b66 0x1bbc26088db14ae 0x15621884331142 0x240c02a84b10869) (w 0x1bf43c180790f52 0x140c29384250a46 0x5402380010f1a 0x37c00c854d146a)) (q (w 0x16543d882791646 0x1e943c7854b0116 0x46401c803b0bd2 0x14442682b110d6) (w 0x22bc5e7806d115e 0x3c2440f400180da 0x10c2c940158002 0x29c406894a8033)))))))) (q (q (q (q (q (q (q (w 0x2f40048bff0a56 0x193c45088cf1962 0xec37988d70ca2 0x236c1c48019002a) (w 0x21ac000881f0dde 0x1e7c34740398562 0x32043d886950eb2 0x2ebc41b40478bd2)) (q (w 0x145c02385b30b86 0x19444508cb10012 0x1ba410f88d711ba 0x6400a803b0de6) (w 0x43c37788db0712 0x440f8039115e 0x667ab82b110d6 0x1374669805f1399))) (q (q (w 0x182c39d4039993e 0x1164007827b165e 0x52411081fd0d72 0x1c9c3ac87a50f9e) (w 0x15b457487970f1e 0x1e4a007c389021e 0x3543ab8df90306 0xe442687b3001a)) (q (w 0x3bc41c4800f0862 0x6445d82c50076 0x440f88af021e 0x60445082b110d6) (w 0x3e00c808c801b 0x21ac03c80a51bc5 0xe6000881f0562 0xe426084411ead)))) (q (q (q (w 0x3c2f487b104f2 0x2284006803b098a 0x3b4c11d892e801f 0x243c50585370a76) (w 0x39a412084411526 0x1ec413c80390de6 0xec2f2800f0bda 0x3e450800d0032)) (q (w 0x5e42398a931ead 0xe442680bf10fe 0x1e9413c89750782 0x20dc2dd85e90f62) (w 0x21ac01d88a1001e 0x22ec000881f0562 0x540c0800d0032 0x220c22540019df2))) (q (q (w 0x224401d866311ae 0x1a5c225400d8002 0x1dbc48186b7001f 0x224401d866311ae) (w 0xc7421d40158002 0x1adc1e784f90f9e 0xbbc34b81971ae6 0x1b9446e8ed113ea)) (q (w 0xd8400a8be907aa 0x198c46b86b10b66 0x5600088910076 0x22da00cc31f06d1) (w 0x20cc44588c1185a 0x1461f488588073 0x15636b87c5197d 0x22fa02cc55b10b1))))) (q (q (q (q (w 0x16e4485406b980e 0x1be1ec8c0a80db 0x2162045c49d0e8d 0x60c2c0408d8666) (w 0x2f652e88588173 0x2fe28e83f1054d 0x1a5c06c86ff1811 0x1fac3c785b909fe)) (q (w 0x152a062c7470f4a 0x240c387899d0402 0x32e71b8878818f 0x33642c8c4910a9) (w 0x2dc2067c25306cd 0x32c43d40d78f16 0x12620580488197 0x24c61f40d99bf2))) (q (q (w 0xbcc5da81ed0ed6 0x32a06fc3d9063e 0x5cc67e40cb90ee 0x2674063806a81cf) (w 0x3be5958f4280d7 0x3645da40fb99c2 0x3663b987590e2a 0x188435c891906c5)) (q (w 0x6608c801881ff 0x213a062c5670189 0x210c428883f0cc6 0x47608c8ef4820f) (w 0x21fa090c2ff052d 0x22ec43588910e22 0x4b662385fa8257 0x4c61ec83bd10d5)))) (q (q (q (w 0x32aa09fc3d90ec5 0x1eec3d241458066 0x1a7c36b4047808e 0xe143c941498b72) (w 0xe84499415390e2 0x56e121846c82af 0x2415183371355 0x58e5d581fc82bf)) (q (w 0xcdc08f81911725 0xee40a241798a2e 0xf64538414584c6 0x60644b886f11ce) (w 0x2aa20c3c109146d 0x1d841cc87f106f6 0x12ba0c4c8fd0e5a 0x60c37288c51da2))) (q (q (w 0xf641de419190fe 0xf640c38188832b 0x1bc40c841878306 0x7040af82dc8313) (w 0xc2c1318a4b1b02 0x62400f82f082bf 0x626450801f9176 0x3ad204cc099115d)) (q (w 0x3b3a0bac07902ea 0x26b42b3831f070a 0x67e6dc84c08323 0xf640c383bd10c1) (w 0x211445388a9019a 0x3360f0888910ea 0x61e167818710b1 0x1b9443f889111ba)))))) (q (q (q (q (q (w 0x1bc4036887a835b 0x1b644282410ac2 0x22bc08c86f10195 0x25e4443869700da) (w 0x1b94066888510ba 0x169a036c1ad003e 0x1f4c47e86d700f2 0x21bc0c087650e26)) (q (w 0xe1458440cb8306 0x60c0988871063e 0x217c02a88988263 0x250202ac8af0262) (w 0x1f62098c385045e 0x2bc3598079091a 0x4c444c88130d2e 0x32e45e582530c42))) (q (q (w 0x21ac670831f0756 0x32c02a82410ac2 0x3340d6806d0306 0x21aa00fc01f0dca) (w 0x15621888db06de 0x1b604e895d13d5 0x33643d88770e8d 0x1b6301806d0011)) (q (w 0x295c20a84950ce9 0x15e448382e50c42 0x240c40884130d72 0x1ec43d480d50ee6) (w 0x3562b0874715c2 0x25e406a86f110f5 0x21cc442888710ba 0x13e45c88af481ab)))) (q (q (q (w 0x11e423980791b6e 0x1f6c4c384c10dc2 0x2332098c4410482 0x2bd408489090732) (w 0x295c4838507055e 0x158409884c509b2 0x60637881830482 0x13e42628b551711)) (q (w 0x22342d081310b72 0x22640c182410ac2 0x110406a81810de2 0x624372801f0482) (w 0x9dc38240d5835a 0xf8c20988f71d92 0x1a743b987591206 0x1ec43d4823102fa))) (q (q (w 0x3342dc87931902 0x2214457887b10ee 0x221c42e89790de2 0x6b4372801f10e6) (w 0xdb40a988cc819b 0x378457b87308263 0x277459888cb0262 0x1e423987d30e5a)) (q (w 0x54e0c184c10976 0x54a098c13111cd 0x223202ac18300aa 0x217c44c88970292) (w 0x22bc37286f100aa 0x62406a80cd035a 0x1143984055803e 0x4c443581190732))))) (q (q (q (q (w 0x159c48440458306 0x217c44b888d0232 0x15426284e3008a 0x35445780cd0306) (w 0x6b40c486e5003e 0x2aec036401f9176 0x94c07f40458882 0x90465c8bcb0ac2)) (q (w 0x7843788d0480ab 0x33646b801f803e 0x37a206ac8f11c15 0x90443b40ff803e) (w 0x3ec50641318ac2 0x159c12088ae81f7 0x54e33181498ac2 0x21ea0bec01f01f5))) (q (q (w 0x4c444289790cc6 0x26604c86628263 0x6063fa87ff081a 0x64408c8f5510cd) (w 0x23f40848935115e 0x1dc403c88ef0f5a 0xbe4209851f0ed6 0x60c0f08e770302)) (q (w 0x4243a741818262 0x219a0c4c93510d6 0x22bc0c8811d0cc6 0x60404b8e770312) (w 0x2164098818311b6 0x3fc0f080cd0ca6 0xe1404c411d82fa 0x22f445b8865081a)))) (q (q (q (w 0x3fc00f811d117e 0x2d34324409982fa 0x221437380ca823b 0xc7c08e40cb9cee) (w 0x476120886b0afe 0x22bc435831f1611 0x21fc0c180cb023a 0x22ec04c817d01fe)) (q (w 0x18a065c9050133 0x1dcc3e787df06f6 0xc743e487eb1bde 0x22a4026867b07b2) (w 0x3bc37385fd114a 0x194c3288859114e 0x22bc00f84ff0c6a 0x32c0668099003a))) (q (q (w 0x22a2026c01f06ca 0x194437388a5027e 0x7445786350306 0x32c026886b06ca) (w 0x13604c801f019a 0x2044058c0b10175 0x28a4404411d8fee 0x22bc02786e71bf2)) (q (w 0x13e435831f003a 0x13042b084390259 0x13c2728097033e 0x4740c1865310b2) (w 0x21ac08c88d7106e 0x7c0f084ff02fa 0x7fc10488af03f2 0x13404c801d040a))))))) (q (q (q (q (q (q (w 0x2c440c404f8196 0x13c45e8c111472 0x7e4102804d0196 0x224400f81e10132) (w 0x13e0a28858809b 0x42403684311341 0x198c1bd8cab194e 0x22bc46280651cda)) (q (w 0x236c506804511ba 0x235c43f8183030e 0x1b607f804d003e 0x1b443f8187010d) (w 0x1c09e406d9176 0xd449a80af0cce 0x26b43314007812e 0x28c3ea403590ce))) (q (q (w 0x1c05c8a0b0212 0x78412084410ac2 0x216443688c711c2 0x3cdc3cd40999dca) (w 0x231c7098099115e 0x1b407f804d003e 0x2312026c87f0306 0x9042b08e770cc6)) (q (w 0x2be20688c48133 0x2644578e77006a 0x1b407f804d11b6 0x216400384fa806b) (w 0x39dc03c86530a3e 0x60c0f0844109ee 0x4641cc8086800f 0x1c4578e7710d6)))) (q (q (q (w 0x21fc01a80cd11b6 0x224445d806d01fe 0x38fc683820a800f 0x5144d1805d00ce) (w 0x98c1708a5113d6 0x13608f89aa806b 0x2ea01ac0970069 0x28344a1881f012e)) (q (w 0x7c10280ff120a 0x7840038ded03f2 0x17042f540079122 0x38e42f5401f898e) (w 0x19e04184ab187e 0x5ec08a85711ca5 0x220c6058a2302fe 0xf6434b806d832a))) (q (q (w 0x1d1411888708107 0x46406340878ace 0x2c67a888588133 0x294205cc55516f1) (w 0x1ef2030c9eb00c2 0x1b3c00f8b0d0b7e 0x1f843d68bb517be 0x1f643e887d70ee6)) (q (w 0x32aa065c69707b2 0xdec1c7856710fa 0x188406586b50d66 0x228434b8ce112aa) (w 0x21fc46d86e511ba 0x2a0442c8de90cb6 0x1b9404188dc8197 0x21fc065886b070a))))) (q (q (q (q (w 0x34146f488db118a 0x15bc264408383c2 0x7e00f8b0d0efe 0x22041c0831121) (w 0x32e5f980430b3e 0x156435838500a9 0x33613183290011 0x7940f381170e51)) (q (w 0x26f207fcc45059a 0x1acc22b87750f72 0x159c3d887d904fe 0x9e407f8bb4822f) (w 0x1a5c3a281170ee6 0x216437288dd07b2 0xdec1c6838b019a 0x22bc2b38bf30086))) (q (q (w 0x112a08bcce10196 0x159c43f811700de 0x236c67080cb115e 0x3bc5064117918a) (w 0x6208bcce1022e 0x263c04987070e86 0x10440f6876b02fe 0x45c73b4019863e)) (q (w 0x24e003808311b6 0x21ac2b381190019 0x1544578093118a 0x236c003811710fe) (w 0x7846828ce10106 0x2d1c57a400d9122 0x293202ac0430a22 0x35ac28b8337009a)))) (q (q (q (w 0x10c3018a4b0012 0x94417f8d80809b 0x35ac1a681330012 0x2a0442c8a4b04c6) (w 0x3400385111696 0x24e0af88588107 0x16cc4f48edf1731 0x1eb452f81fd0c42)) (q (w 0x1dcc34a875f0f1e 0x2ec4356876b0ee2 0x1b941bd88dd07b2 0x159c54088591496) (w 0x22bc43f800d000e 0x37a446288db0106 0x79a041c1e11a0a 0x19e0338c3f022a))) (q (q (w 0x19c2ce808103c9 0xf641c28b0d003e 0x1dc43d6876b11de 0x1b9446e88a11c3e) (w 0x20c46d887f10d6 0x7846828de9118a 0x15342188174803f 0x1e9413c878f03ce)) (q (w 0x9e407f40678f62 0x2dec4e387b10d3a 0x2061ec856703fa 0x3a3c13f8efb1005) (w 0x19e42c856700ce 0x134c17587291411 0x43440f87551006 0x2ebc004800b00ce)))))) (q (q (q (q (q (w 0x2042d985c3106e 0x13442c88dd07b2 0x10c2b3887f0dca 0x1c0f08055115e) (w 0x3446d801f118a 0x1941bd8ca680cf 0x235c37b86630012 0x10c2b38a0d0c06)) (q (w 0x3400f8055115e 0x231403388db000e 0xdc0bc800880cb 0x78403282fd12fe) (w 0x1c00f8043001a 0x24262862a806f 0x15840b68bff1212 0x4f2032c1090482))) (q (q (w 0x241c54c890b075a 0x29c5698cc30b66 0x158457a80651632 0x10c0f082410a22) (w 0x159c02381fc80cf 0x2ebc00440478232 0x16744ef89f10146 0x20608c80431646)) (q (w 0x240518a571425 0x5b42d685170a16 0x159c1c280430102 0x16d442c40818b66) (w 0x19c45780470102 0x7c372886b070a 0x1c00688db006e 0x1d441b34047918a)))) (q (q (q (w 0x330c2d982530bd2 0x4240328b19014e 0x14442b0838515ea 0x196021824110d6) (w 0x235a033c03710d5 0x1944578067081a 0x3446d8037003e 0x34144628047000e)) (q (w 0x1bc4006c89103c2 0xde373800c803f 0x17142e38a951315 0x196012800c808f) (w 0x3882033c01f01f5 0x21fc41b88d701aa 0x27c421c84c100f2 0x342e489851562))) (q (q (w 0xdc00f800700ca 0x28dc27d83208103 0x25c0b888d700f2 0x283441b826300c2) (w 0x7844f881a710fe 0x7c00380650086 0x22041c081006e 0x20c5d78a0d0c06)) (q (w 0x19c03280430102 0x206448801f000e 0x3b9c50680351285 0x2040fc80690de2) (w 0x784032806700aa 0x237201ac00d000e 0x25c63b40559106 0x1a65a2892c80cf))))) (q (q (q (q (w 0x152040c03510d5 0x20408c887f1d42 0x338400f8927115e 0x1a200fc03700ca) (w 0x21fa023c241008e 0x1564f8859d1c12 0x153c3c2856b0869 0x4c27c8c3f19ce)) (q (w 0x1e3c0b68e1b0b5a 0x1dac2ce86d5131e 0x236c46e8e1f07b2 0x3a8402a85c910fe) (w 0x20402388af0232 0x1c3028037003e 0x224403284a3001a 0x1dac3e780628027))) (q (q (w 0x263c34b83d90fc2 0x21fc6fc88dd0ea6 0x46475088d711b6 0xd4435801d115e) (w 0x3400986e70de2 0x32c4004401f9122 0x2ebc0328043141a 0x7846f685c90de2)) (q (w 0x1c0068013003e 0x3646e8185000f 0x12b470283fd10b1 0x21ac1c2806c8027) (w 0xf6446d86970026 0x2314003887f001a 0x2514207401f8de2 0x1c00f8e68806b)))) (q (q (q (w 0x9841bb401f9122 0xdc1308032806f 0xdc1958378806f 0x6dc42c403784c2) (w 0x18e3018858808f 0x1db2032c16d067d 0x4c4358e1f132e 0x1c46d88bb118a)) (q (w 0x21fc00683d9003e 0x1a60038e690de2 0x9d4032c0650b39 0x387c1c288af0ace) (w 0x2314009886b06a6 0x1c0f088db0c02 0x1a443f800d07b2 0x1c73486f1003e))) (q (q (w 0x1bc4734400d9122 0x1c10688c50027 0x1fb2003c891001a 0x33da006c16d057a) (w 0x4462401f873e 0x3312034c6f50003 0x15dc2c5406d99c2 0xec46240818482)) (q (w 0x359c26a80848077 0x1c0438587191c72 0x21629e868e8107 0x2946ec80f71941) (w 0x330402e809792ca 0x1264496405d92ca 0x23d2052cd7d08ee 0x29e45985610482))))))))) (q (q (q (q (q (q (q (q (w 0x35646d856d103d 0x2162051c0a310b1 0x96442c40f784ca 0x3fe49b885881f7) (w 0x216208ac2c50541 0xb6c42c4117853a 0x27604e8858823b 0x216208fc2d710b1)) (q (w 0xc0c42c412d84b6 0x4ce16a88588263 0x216209fc29910b1 0x29b442c41458ed2) (w 0x5c6611885882bf 0x21620bccca310b1 0x30e442c417d993e 0x60e16282688303))) (q (q (w 0x21620c3cc7110b1 0x345442c41899a02 0x6566bc88588323 0x21620cfcc8910b1) (w 0x274442c41a79b1e 0x6be6c68858835b 0x21620d8cdf710b1 0x380c42c41b79bce)) (q (w 0x6fe6fd8858837b 0x21620e1c2c50f01 0x37cc42c41c99c82 0x73e7458858839b) (w 0x21620e8c2c50839 0x2c7442c41d398a2 0x766366885883ab 0x21620edc4cd10b1)))) (q (q (q (w 0x35dc42c41df854e 0x7ae1628a3a83c3 0x21620d9c2c50365 0x70442c41ed888e) (w 0x7be70b88588383 0x2162100c4f310b1 0x34c42c4207963e 0x82e567885881a7)) (q (w 0x2162106cab310b1 0x169442c420f92ca 0x84e7b588588423 0x216210bc9ef10b1) (w 0x183442c421998b2 0x87e7a48858843b 0x2162081c10310b1 0x2ee442c422b97a6))) (q (q (w 0x8d66e38858845f 0x216211bcd5d10b1 0xb142c3423b9a56 0x9266608858847f) (w 0x216212ac68b10b1 0x1f9442c425984ba 0x976458885884b7 0x2162130cd6110b1)) (q (w 0x9ac42c4263873a 0x9a64d4885884cb 0x2162135ca3110b1 0x348c42c426d9496) (w 0x2ae16280aa84e7 0x216213bc5dd10b1 0x391c42c427b8996 0xa2671e885884fb))))) (q (q (q (q (w 0x2162145c81510b1 0x26e442c41218242 0xa665418858852f 0x216214dc2bb10b1) (w 0x2e9c42c429d94fa 0x32606488588543 0x2162151cb9b10b1 0x328442c42a7893e)) (q (w 0xa7e14f88588557 0x2162156c4e110b1 0x2fc42c42b18912 0xad62b48858817f) (w 0x216215dc30510b1 0xa1442c42bd8d96 0x55e0ab8858850b 0x2162019c03310b1))) (q (q (w 0xcec42c42c19be2 0xb561dc8858859f 0x21620dcc1b910b1 0xb6442c401f803e) (w 0x186030885885af 0x5d201bc03710b1 0x33442c4175858a 0x25e04b8858819b)) (q (w 0x216202ec05d10b1 0x3bc42c4045808a 0x136026885881df 0x216209dc13b10b1) (w 0x19c42c42c5982a 0x7600e88ae80cf 0x17602e8043012d 0x88216cc7d90d6d)))) (q (q (q (w 0xa8400442219686 0x10c427f899885b7 0xb7608482531176 0x35a0dcc2230371) (w 0x1ab43b585290f1e 0x35e1c28be90462 0x4243af8b350359 0xf645d888830ed6)) (q (w 0x1b5c4bd87f085bf 0x103c4c988f685c3 0x21242b3810685c7 0x334c153410790a2) (w 0x17ac48e8048854f 0x286c5c540499b32 0x2122177c16906ae 0x35c2179c0690afa))) (q (q (w 0x197c36942f589fe 0x1a444842f78bd6 0xbee003884c85f3 0xc0637182ff80d2) (w 0x1a417dc6ed05f5 0xa9e0dc82a68607 0x22bc46d80af11ad 0x39a46f48ce1124e)) (q (w 0x2132182c2f90dce 0x20403c8a430d4e 0x33846f486310ce6 0xc1637183048103) (w 0xaac02182dd17cd 0x290c107809703ea 0x37a443f831f0602 0x7618281f9003a)))))) (q (q (q (q (q (w 0x1ec400c80ad181d 0x36406f80d10f2e 0xe041be88c50012 0x1bb418f83d905c6) (w 0xb8445d804311ae 0xa2404088af04ea 0x33841b0884d000e 0x23746f48e690c0a)) (q (w 0x224443f831f003a 0x197c48d401980d2 0x20dc2e184930092 0xf64462881f0372) (w 0x235c6f482df0706 0x224400e88dd0032 0x3a84376887f00d2 0x21fc448801905be))) (q (q (w 0x740348de911ba 0x1a417d803a8033 0x5b44e982aa8093 0x124521820f03ea) (w 0x21fc44883d9063e 0x640fc8de911ba 0x667728069003a 0x76220849104dd)) (q (w 0x163412040499486 0x42406782aa8103 0xe140a988c4815b 0x39a417c8de911b6) (w 0x902067c03b11ae 0x1b8c06740d18b0a 0x1624285854081b3 0x37e03386a10b9a)))) (q (q (q (w 0x22ea0a9c0d911b9 0x21341c1810b0732 0x9bc024881f014a 0x20a024cde901a2) (w 0x1eb44018a3500f6 0x5ec0bf80df11de 0x167402a876b0ee2 0x37a41ec80691762)) (q (w 0x124457811901b2 0x33c17c8e6902a6 0x4202ac01910fe 0x142c41b868f063a) (w 0x4dc63b80df0d42 0x23bc61f8b228023 0x246c3b5807b1c72 0x13ec4018bb512ae))) (q (q (w 0x1541c0863f0022 0xf6403485650ac6 0x12445781191bd2 0x33c17c8e6902a6) (w 0x2ec203dc01910fe 0x1c22032c3d900ca 0x200c4ab8a09007a 0x461ec801109f6)) (q (w 0x159403d837d00a9 0x4646f480690022 0x39a40a98049115e 0x6443f80cf05f2) (w 0x23bc2498dfe8023 0xd84034812b1da2 0xe0c032403d87b2 0xf40088d7f103e))))) (q (q (q (q (w 0x12445780d90232 0x33c17c8e6902a6 0x3662008c01910fe 0x170c249891b0cbe) (w 0x13ec4ca403d87b2 0x25c0878253044a 0x6e4153881f0636 0x2134521803d106e)) (q (w 0x1a402488af0022 0x33c43f801906c2 0x37a40a98e6905f2 0xec77288c511ae) (w 0x25a00cc6e70023 0x83a01ec22704ba 0x290c1168d2d015a 0x35411086b88093))) (q (q (w 0x1564578f35103e 0x263c3c789030092 0x387c27b876b0ede 0x37a446e88db1486) (w 0x1c7348ea1109a 0xbe4008887f00d2 0x6600886ed0032 0x62024c3030021)) (q (w 0x85441b40199dca 0x126c0ca40659006 0x37a401e809700ca 0x12400c81f90022) (w 0x6b2008cee505f2 0x4200cca430556 0xe1416f403d8dca 0x237400388db109a)))) (q (q (q (w 0x38140348891007a 0x42024c4ad10fe 0x1bc401d80490dd6 0xf446e40498022) (w 0x182431280d680f7 0x8c476485670b82 0x18042ca8353115e 0x4437888c50092)) (q (w 0x7e470f876f1206 0x3814003884d00ba 0xf6446d8361095a 0x2374034889110fe) (w 0x5e40044083807a 0x13144578be31ec6 0x1d1c36881fd0ac2 0x233c04188bb1da2))) (q (q (w 0x1bc446283850092 0x387c3b887ad0022 0x1c426805d03f2 0x23741b084ad1c0a) (w 0x21fc0348891007a 0x12600886eb11b6 0x94c46d84190c31 0x1dbc4c7890306c6)) (q (w 0x33840248bb10ed6 0xbe401e88dd1d42 0x11d201ec03b10fe 0x166c2cc804b094a) (w 0x2d8439c84f90f0e 0x15842b785710916 0x16e43a386d10da6 0xf64093819b1176))))))) (q (q (q (q (q (q (w 0x1a542d98a8c8097 0x22c35685e91176 0x1f843d6804b1c1e 0x1db43b8875f12ea) (w 0x236c1c28e1f0ed6 0x2f5a025c3d9118a 0x151c39c84a70e6a 0x2e6413f84f908ae)) (q (w 0x1a543af87ad14be 0x100c2df85c11176 0x1dac3b887730b66 0x387c118808b0d5a) (w 0x231446d8393070a 0xf6417f804b115e 0x181417c887f00f6 0xf601d8049007a))) (q (q (w 0x126401821b103d 0xf600886f10079 0x2eba025c0f717ed 0x1bac01e405d8ba2) (w 0xf643580118022 0x4467080ef10d5 0x17b443d407b9cd2 0x1dc43af87ad0776)) (q (w 0xc741ea84110ed6 0xcc08285f703ba 0x91c22a81ab1422 0xb9445984c50186) (w 0xa4c0298bdb041e 0x1847418139024a 0x13c754831b0556 0xf47628ee7057a)))) (q (q (q (w 0x39a403d82ff1486 0x20e371807b80d2 0x87a04bc3a10c4d 0x16240b540ad8532) (w 0xe8408080c10186 0x38fc6a482851256 0xc6c741813f17b6 0x32e400f804f1d52)) (q (w 0x255a00fcec519c2 0xf6427d881f021a 0x3341d088d711ba 0x4dc04e884d10fe) (w 0x32e4457801f00f2 0x3b14773808319c2 0x39a4034803d06e2 0x30c142401f80f6))) (q (q (w 0xc6c09f820f17b6 0x3b1475482ab1d06 0x39a400f8a43007a 0x17dc7a78a4c803f) (w 0x1a419b8517012e 0x20e1b880430012 0x340ee89f1077d 0x1a141b5814d029e)) (q (w 0x3a040f082f308aa 0xcac128814b1172 0x14c71f83a10bee 0xa4149813f043a) (w 0x3a0c18d80610212 0x21fc034804f1d52 0x1b8c7628083008a 0x1ec00f8e69007a))))) (q (q (q (q (w 0x1dac5d888dc801b 0xdec08481e711de 0x67c19b85f70cfa 0x3403c813705e6) (w 0x1b8c0418ee710fe 0x39a401e807b003e 0x41445c81dc801b 0x28440d58455048e)) (q (w 0x83c5ed80530186 0x2f04741831b00c2 0x290c0ab82bd0556 0xf476286e3001a) (w 0x1a403d8e69003e 0xaac107400d8076 0xc6c02182d6803f 0x1ee181800c80a7))) (q (q (w 0x83a041cd8b1da5 0xc6c1558bdb0bf2 0x3b1403d8a431782 0x36734800d007a) (w 0x46a00fca43003d 0xf400686f100c6 0x25e00686eb00f7 0x7641288a1f0159)) (q (w 0x1c13d40ad801a 0xf4762831b00d2 0x19c40a240c3812e 0x32e45c080c302a2) (w 0x3b140068ce1185e 0x336a061c03d012e 0x3b1400680c319c2 0x2122061c03d012e)))) (q (q (q (w 0x318c70887470de2 0x211c00483370cfa 0x38fa066c6e510a6 0x274056804f072a) (w 0x2ec43b887ad019a 0xdec773884110a6 0x114457806304da 0x1a400386e5009a)) (q (w 0x25c01e800d0186 0x104c777876a800f 0x49417284311166 0x14c18d8e5d0212) (w 0x290c5e080191d06 0x13402288af000e 0xdec7628ee700d2 0x3404b80c304da))) (q (q (w 0x1e00686eb007a 0x1ec762801f05fd 0x44003886b03f2 0x2b62003c00d0dd6) (w 0x4bc02480090936 0x360fc81f51832 0x25404d8be500c9 0x360fc88c5001a)) (q (w 0x1d1200cce05000d 0x3b94003401f87b2 0x20dc50b881e808b 0x4bc0378637071e) (w 0xbe443f800911ba 0x2d9c0a480450dca 0x10c01e82ff0032 0x7c46e404991b6)))))) (q (q (q (q (q (w 0x52443f86e51da2 0x6402482f9008a 0x2faa00fc8c511b6 0x3372024c517112a) (w 0x1240048bf90cda 0x6402280430dca 0x13600f803d05fe 0xb9c17482c70645)) (q (w 0xf645de808b0f62 0x22ec76888dd0bd2 0x524448801110fe 0x1143728069000e) (w 0x236c026801f0032 0x288449a4007918a 0x6609c8c8f1e42 0x7e6d989b10011))) (q (q (w 0x1e00386f10089 0x209c41a81251835 0x7e479c801f03f2 0x3ce400682f8803f) (w 0x7e4034801f0bca 0x44003886b05fe 0x1c3758044800f 0x3628a8330800f)) (q (w 0x17ca008c13915e9 0x640088ce11a82 0x660038de88023 0x4e44f284d704ed) (w 0x4e45d68ec502ee 0x13a00fc0070276 0x2d2c26b4045813e 0x13609c85111952)))) (q (q (q (w 0xde09a87a7006d 0x33b2027c0070959 0x62029c0690dda 0x442031c2ff0dd6) (w 0x5741da406580d2 0x2e42ac82d51a3e 0x95409c801f0362 0x3b146708b0b0c3e)) (q (w 0x18c0038069007a 0x2a0200fc019009e 0x1bac00f804f800e 0xdc00b401f8032) (w 0xf444f86551e8e 0x5e0038063003e 0x225c446877d1131 0x643788016806f))) (q (q (w 0x18459288c4802f 0x3b140228109013e 0x643728049115e 0x1340c68dc31166) (w 0x18c00f8017007a 0x91c162404d809e 0x11409a81250012 0x1b9402480690126)) (q (w 0x13c031801f0032 0x12601e8017009a 0x21fc0928e0f0115 0xdec45d88c511ba) (w 0x9b415e8ee7008a 0x6400b801f0dca 0x2a040248063007a 0xec00c86f1000e))))) (q (q (q (q (w 0x6437580190de2 0x272a00bc3b7000f 0x312c1e981811aca 0xcb40034019800e) (w 0xf61978006803f 0x1a022c3ef000d 0x24e4003404987da 0x13e0d28006809b)) (q (w 0x1a030c1a3000d 0x6840034063832e 0x1ee0ce800680df 0x1a045c3c9000d) (w 0x64c0034093878a 0x26e0c58006812f 0x1a056c199000d 0xf3400340b9831e))) (q (q (w 0x3361e880068187 0x1a067c3cf000d 0xf4c00340d187ea 0x35e73e800681ab) (w 0x1a06ccd33000d 0xce400340df822e 0x4061e1800681df 0x1a082c3f3000d)) (q (w 0xf1c003410d87e2 0x4464e28006821f 0x1a08bc73d000d 0x2b2c003412b9d12) (w 0x4d63ad8006825f 0x1a09dcabf000d 0x3174003413f95d6 0x5265348006828b)))) (q (q (q (w 0x1a0a5cbef000d 0x2ce4003414d98e6 0x5465fa8006829f 0x1a0a9c181000d) (w 0x6240034157976e 0x5e663f800682ef 0x1a0bdce93000d 0x344c003417f9466)) (q (w 0x6260d380068303 0x1a0c5c3cb000d 0x3434003418d9742 0x64e5e28006831f) (w 0x1a0cac1b7000d 0x6f400341979bfa 0x66e0df80068333 0x1a0cec1c3000d))) (q (q (w 0x734003419f9c86 0x68e66780068343 0x1a00bc01701b9 0x25cc00340dd9a62) (w 0x69e61e8006834b 0x1a0d8c1d1000d 0x243400341b79e76 0x6f60ed80068373)) (q (w 0x1a05ec0bd000d 0x39ec00341bf83be 0x7360f580068387 0x1a0d9c1b3000d) (w 0x82c00341d19586 0x76e56a800683b3 0x1a0eecb3d000d 0x29dc00341df9786)))))))) (q (q (q (q (q (q (w 0x146028800683d7 0x1a0facb17000d 0x85c003407580ea 0x22604480068417) (w 0x1a081c103000d 0x2e1c0034215973e 0x86e6ca8006842f 0x1a10ec485000d)) (q (w 0x2094003421f91ca 0x6ee0dd80068443 0x1a112cc4f000d 0x355400342279a9e) (w 0x9766ab800684ab 0x1a136c3e7000d 0x964003426f94f6 0x96e12d800684b3))) (q (q (w 0x1a13bc6c1000d 0x4a4003426384c6 0x9ee19380068253 0x1a134c269000d) (w 0x9ac003427f8f9a 0xa16625800684d7 0x1a139c273000d 0x3a4400340ab8156)) (q (w 0x48609080068527 0x1a14cc29b000d 0x324003429b8c52 0xa8e15180068193) (w 0x1a153c9b3000d 0x2764003407780ee 0x2fe05f80068557 0x1a162ca63000d)))) (q (q (q (w 0x1f7400342b5856a 0x1e4af8006858f 0x5ec16ace3304a1 0x1a4a16bc28502f7) (w 0x8bc149804d0a2e 0x36412e82511e7e 0x22c34342dd81be 0x4c411b42df96b6)) (q (w 0x9ec0518664846f 0xe7c12b808885c3 0xb9e030800884af 0x159c2d981f5115d) (w 0xe1434b8c0b1446 0x21ac44888db11ba 0x39a414986f30dca 0x236a174c0cf07aa))) (q (q (w 0x13142d985eb0466 0x110c28284c10b5a 0x8be7ae822e8467 0x237444885c3010d) (w 0x944024883711b6 0x8cc45786f3045e 0x32b423b842f0dca 0x48417480a314ea)) (q (w 0xba606783d51cd2 0x21444698c43114d 0x22bc42589ad0ace 0xbe6410886a85e7) (w 0xba646282e90959 0x1a5c2e183851b49 0x236c46e88371122 0x231473486f310d6))))) (q (q (q (q (w 0xbee0318e690dca 0x1ebc21742e985d2 0xbfe0518a5714ea 0x145c2858009095a) (w 0x2d6c06f8e690d26 0x1a42174c60105d2 0xbfc128850b0d52 0x2d217fcb5b045e)) (q (w 0x21ac46d88dd070a 0x22bc07981490b66 0x1b943798891118a 0x63c0a48ad30a66) (w 0x39a41498c9901e6 0xba4080808b01be 0x16b42e889f4816b 0x11dc21785050466))) (q (q (w 0xb2416c4149995a 0x23741c285670d2e 0x22bc426886b11b6 0x1b9437988910292) (w 0x22c05a80a314ea 0x23142568e6905d2 0x1e5c13c834e816b 0x22745c187fe8293)) (q (w 0xbcc43388491186 0x1e427c88af0292 0x8bc3e389cb05be 0xf40df8c97046e) (w 0x22c08080b5009a 0x39a406f860105d2 0x217c5918842816b 0x63e3b982790822)))) (q (q (q (w 0x2b4c06984b50575 0x325c12882d50b62 0x6414280d501e6 0x147a117c121042e) (w 0x1141284233870a 0x39a417d822e84f3 0xbfc004422f816a 0x3541058061095a)) (q (w 0x206a16cc6010242 0x3da4179846505de 0x9140a486750396 0x100421785e30de6) (w 0x142c2d986e5066a 0x50c0a785af09f2 0x9640ea805b115e 0x236c1ea80790012))) (q (q (w 0x29cc06980fb0502 0x9447438e8502ee 0xb6401e80ef192e 0x39a409080b5045e) (w 0x554372829680b7 0x1bac01d805a816b 0xb8439f405b9cd2 0x3ee170811a81a7)) (q (w 0x12b402d80d31cd1 0xb60168ed280b7 0x6fa069c0a30586 0x33b413980d1046e) (w 0x5ea068c6e912fe 0x52c14280090146 0x89c02382928237 0x28c01640479722)))))) (q (q (q (q (w 0x30c0a6804d046a 0x50e71780ce805b 0x944769819f14d5 0x50a0a4cf5d023e) (w 0x5240698293034a 0x8d44c78e668287 0x30c0a6876b063a 0x15840a18385017a)) (q (w 0x242c41b88af07aa 0xe140e38c811446 0x1bcc34b85b91122 0x48446d88bb11ba) (w 0x50e0c28e6904b2 0x207a0a4c86b00b6 0x159c2b988af008e 0x6f2023c8db0c02))) (q (q (w 0x104c1ea82e501a6 0x1ec441b877317d2 0xe1445d874715c2 0x5b404986dc81a7) (w 0xb408d80bd07aa 0x22441c280d3008e 0x22ec46e86f30b72 0x964734805b11b6)) (q (w 0x1bac4358149030a 0x33b2023c8c51cd2 0x48405a80470de6 0x12b407d84ad1cd2) (w 0x16e09b80dc808f 0x222023cd63008d 0x36408e8251072e 0x4140cc40bd84ae)))) (q (q (w 0x31c3d440d384a2 0x224446d856703fa 0x16b42d98e690de6 0x6b4084802910d6) (w 0x11c14d806f115e 0x11fa063c8c5095a 0x31c0fc820f14ce 0x11c14d806f0546)) (q (w 0x31c0a1886a818f 0x31e01d84ad118a 0x22cc65e833f1189 0x1340ac822b05ca) (w 0x42401488910d26 0x10c08d81ad05ba 0x1bc300829b115e 0x3762568047018e)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1835201),(3,139100167577754),(6,1121514516863148146),(7,132499272278131),(8,75264155635160451558662291),(9,1884385),(10,36574249231379782783402039),(11,4206091864025759563782),(12,66196289502207916655927342),(14,1121523315238363278),(15,12148170899),(18,1843406),(20,14161666199),(22,65894094967814003471826990),(25,833264898251276334),(26,37783211994006760236449824),(27,7140032177226853643078973828366365),(28,623989487689375270816709279792),(29,1835041),(30,12148170866),(32,127006882013353),(33,14698537099),(34,16980091061),(35,126458870874158),(36,12685058205),(37,1044962121035604014),(38,98415552807026),(39,14698111115),(40,12953428014),(41,136899802038305),(42,62480653153573281178875415184479289399),(44,1121523314097201198),(45,113811064496174),(46,986398280094212210),(48,14698111123),(49,14698127515),(50,16711401505),(51,8523382166934332252206),(52,193),(53,8539508527287539113596986302324758),(54,127003190681715),(55,14698143899),(58,12281856078),(59,8523359626942741372974),(61,10671579275),(63,7600878292668978028559),(64,8523364152535822884978),(65,69521278372141444151459974),(66,995412629731557490),(67,41874373565388964303945757211415248928),(68,136901547188390),(69,12013887643),(70,9150666051479267237934),(71,954876934013198478),(72,79724190687278),(73,12685041819),(75,10537361547),(76,1042382087327481035551121268767),(77,10671595675),(78,113809051181102),(79,87420973473838),(81,113809051148334),(82,8523382168583600185458),(83,9150593980686123450457),(85,65289927183379576785027119),(86,10671579283),(87,67704310519439662506237984),(88,1040455772025577518),(90,8892262988717971611694),(92,10537361555),(93,68009715026031669142495374),(94,1121496924005982254),(95,756691059396722734),(97,12617924778),(98,309521584070576447407985901600),(99,9150621011631749881902),(100,74961924031618763497300014),(101,8523413695980551921847),(102,12617859226),(103,12617924762),(104,76472822943623728349954081),(105,1139509673046728750),(106,11946770586),(107,12282388594),(108,11611234350),(109,995415378846400626),(110,74961887327307640493948960),(111,11476754478),(115,27808651527870649867673622),(119,12013690994),(123,127004801294382),(125,9150621011633428160558),(127,1044962120431624238),(128,12685041835),(129,8892154900677513232430),(131,5030631860631401515556407588683806),(134,12684992669),(135,12684976283),(136,87971601784979),(137,26297162157928485549760538),(138,94569476735023),(139,10671579270),(142,94019452526638),(143,97318255845422),(148,1017933376915955826),(149,113811265773614),(150,127004935774254),(151,123705729687699),(152,97318121644078),(153,97318256042030),(154,12617924747),(155,113809185431598),(157,100616455241842),(159,16443154602),(160,76171477175660780352585842),(162,123705729720462),(163,716158662683476102),(165,93468824330354),(168,136904365744242),(169,819739803905843246),(170,132503030603822),(171,100616455241875),(172,96767157788718),(173,304924905965439063927566533469037462159494),(175,103915459821614),(177,309521583812322030925807845408),(179,9298023790046486437952),(184,1022413881966911534),(186,8892262997505675091983),(187,103365905563694),(188,134153036259442),(190,8043712770122552786990),(191,12416622746),(192,12416622762),(193,69823804979453883109654575),(195,1040428282355720238),(196,846761402475528238),(197,824258249020907674),(198,101167352037490),(199,8782758782368213235033796889542682),(200,101716235460654),(201,136903292002418),(202,97868145844270),(203,139100369076378),(204,103365704048686),(205,101716369686574),(206,134150284525615),(207,12147990675),(208,986385086827159598),(209,120960977100914),(210,10537361542),(211,12684951709),(213,1080969475833340048),(214,932332544376094766),(215,1022416083003695150),(216,1035946124077326383),(217,693630217910894639),(218,1013423727491358865),(219,118209849516179),(220,87421443268753),(221,1139510772894089331),(222,846763050601955374),(223,846769099258085422),(224,1040428280677720110),(225,9298023803246062305434),(226,1085494518957351078),(227,309521584070553915114050027549),(228,1085494518957285422),(230,97866870767663),(231,932338592696590382),(232,100616723710066),(233,932356186828791854),(236,98966717947950),(237,9187293785461324038258),(238,106114818744474),(239,103366375194738),(240,1121523315976249390),(244,104576695600647841765367834),(245,12617703571),(246,1040455773166034990),(247,8523368657782637125678),(250,120960977658003),(253,864778000343957537),(254,12987052816778924843040),(256,1044962121572474926),(257,864778000075456545),(259,7932924208294592069678),(261,120408469757998),(262,1085462628623540270),(263,932333094467485742),(264,1085494515199189038),(265,1040445324785672238),(266,100615649935474),(267,819748601005752435),(268,1044962122310950958),(269,1135030261802688605),(270,716157013416067210),(271,100614911615090),(272,109413688991858),(274,1040440377856041074),(280,299610809352780439751368302624),(281,299601136580988802734108131342),(282,932338592495321134),(285,1040455770146414638),(286,105563317084191),(287,69823804979453883109933103),(288,127008090284239),(290,41210611604507597074156980532410581022),(292,69521278340602504743739438),(298,7896134315035445354610),(300,1035941725963640878),(301,87421308985390),(302,106115020046450),(304,8523220006007638736942),(305,100615985356846),(306,1085494518957006894),(308,1040432129304059950),(309,1040432131183296558),(310,106115020177522),(311,1049439330035351702),(313,1139497026381037614),(314,100066162040855),(315,136904835522726),(316,139100905898152),(317,117661637206151),(318,74962256293718159294316590),(319,136354609651826),(322,12148097178),(324,1040455772629164078),(325,1040424433326628910),(326,9150666051479267647654),(327,136355549880457),(329,94018043166766),(330,1032495794575179479080858001434),(332,846761401334513710),(333,14429708334),(334,72846303838283764163731502),(335,1085494517681938478),(336,1040424983082360878),(338,71334740879533037279838348),(339,113810192195723),(340,871582331471045670604538036256),(341,100617327558790),(342,1072106246840982281625681518614),(343,1116998272919207993),(344,1085494515131858990),(345,932332544376094855),(346,623989486729883347116083355694),(348,127008760848519),(349,8892375593004454715438),(350,8523220008206661992494),(351,138554371571901),(352,1040437628204556334),(353,932341891030114350),(354,120410953302163),(355,103364764524658),(356,130869429999517199419834399),(357,10588683330128273858582),(359,1085458779393286190),(361,1085473073916936225),(362,810742502336348206),(363,93468824289326),(365,8523161461411439263790),(369,215421214094086426220741001247),(371,120406926246022),(374,747675611052908593),(375,5030572429837740257951814373261448),(376,1974368),(378,284753715308082447078618554382),(379,940940819941210074808477777952),(380,11806780998366246961184),(382,1008911880251703329),(388,132504104607790),(391,9150580471538992431218),(402,131957033476273),(414,819754100241612915),(419,72846340961464289342849070),(426,9150449855604658192552),(428,9150666051477992169518),(440,136903090692231),(441,9298167930527289598045),(457,136354474958935),(461,1008911879848984609),(466,75264635128894884081279129),(472,1116998273120780440),(473,11806208971389616201745),(496,1842040971433844776),(522,1085484072322023622),(525,1044962120432017454),(550,114852565094406982325723196),(558,871585958248666644077842006032),(559,995414828620832910),(565,1040455773166624969),(566,455612715245090992391564951686),(567,4543799551110257259754182165364767),(575,66196584758190690435940467),(576,12655011423452152913952),(584,113813212414094),(598,1884366),(615,1080987069696835665),(643,118211795902578),(645,120410819158130),(647,117112149532786),(650,118211661160562),(651,120410684416114),(652,981904030141407347),(653,10588994101595125514272),(668,1135043461982658749),(676,968387730009702535),(718,19647258430245742634549270),(747,124255217016946),(763,1040432681274720302),(792,1121523315976560841),(800,138551351279677),(802,8892299034010014236811),(804,16926990841650492131721238),(820,73753072219680453824766066),(825,72544072590571531473723507),(831,13651113095329869389874),(833,134705409843314),(835,8080642291464701821042),(836,114855701297610190408613948),(838,134155586650226),(839,134154512908402),(848,136905641074802),(849,136905640812658),(874,299607786041985620508739362830),(897,1950145502217715726),(905,3514655),(930,309521584070576447957808676896),(931,12987070831177367224352),(958,106390084357094681826557981),(964,896308694488260742),(967,3383639),(970,3514711),(977,36574286205931623916429337),(979,87420772081710),(982,3514721),(1008,3416445),(1009,36573585072016539659739153),(1015,864778000343892001),(1022,69823509831548701609443443),(1043,1008911880117420065),(1050,1008911880117485601),(1055,9150449851754554531870),(1073,963870386419859479),(1095,1967609152768158539089066319929359),(1109,846816880043695580120248672326),(1110,309520072249192106574746091552),(1128,74962256293718160435380270),(1137,138548934844507),(1143,3383583),(1149,69823436008529866393845783),(1155,119311441690777),(1156,29319698112917294823981078),(1157,36574286124867380446691360),(1168,36574286084320138245832736),(1171,74962256293718162583183475),(1181,1013423728900579470),(1183,968374535870169230),(1185,86871082803233),(1189,134150553231474),(1195,19647258394216945615552526),(1198,981898531509198990),(1204,2892097),(1208,37783211921949166198456352),(1211,29319845736440270149992480),(1214,29319845686888028388589600),(1215,1008911880251736097),(1217,118211594018951),(1223,3383607),(1226,19647073926779507122053142),(1232,26599578080260235488083990),(1235,7896026205551691227270),(1238,9150593984536427307062),(1249,87421711753363),(1253,986403780940742794),(1262,3416411),(1265,1085494517078237230),(1270,9003029041347177382002),(1274,138548934615101),(1275,19647110820264355939139598),(1276,116560246309013),(1278,8265123215508995563547),(1282,118211795427475),(1287,1135030266030686301),(1288,1080987070167130256),(1289,1040445877024571527),(1295,132503030833198),(1306,10551929453568162258958),(1310,1135043461982617789),(1313,113810124955694),(1315,136352327213111),(1325,96718529974000387191210001),(1327,1945691385445941304),(1331,986401578830520467),(1337,96768432914478),(1344,1687599),(1351,8154429267762761384050),(1353,1040449725315760270),(1366,1116998273120706712),(1382,96767426256942),(1389,127007620407462),(1392,4612122915974116999197),(1398,26599578080272879938953242),(1402,1040449725517127830),(1404,1139526168338645106),(1405,1013413832088191132),(1406,114363102093451),(1407,29319845736440270149648410),(1409,37783211944481459865616416),(1413,1085494518957400233),(1421,1032495794575179479632694444058),(1425,10551929453568162258970),(1428,36574286156377732552253472),(1433,1974392),(1449,11843201539279130247199),(1454,103915929870504),(1461,13652184952592550117426),(1462,972895730301067417),(1472,127008761258150),(1476,29319845686869884500394006),(1480,118207768879242),(1489,534854176828936409132123234440),(1504,93469629595694),(1508,932332544577454225),(1509,1044962122311327951),(1516,121510599155912),(1519,14020088512500852293692),(1524,11806461178467179749408),(1528,990912328840200339),(1535,1040449725315375251),(1536,1080990919330308294),(1543,76170591286023999340290080),(1547,7637672709877576908938),(1548,824246703410585742),(1559,1044962122311065646),(1568,136355885252797),(1595,8523382166934332252302),(1596,85221950218374),(1597,10403111055),(1600,36574286124867380379582496),(1602,1139531116342476954),(1605,1445775333328044058),(1611,132503232192558),(1612,98416425255046),(1618,1966159),(1622,986402131404865678),(1628,1040455773166624934),(1633,1044962121573064870),(1635,8338910223695174844530),(1644,11843354666614263267366),(1646,1040445877024710791),(1647,8043712773423704948874),(1648,1859699),(1654,1008911880251637793),(1665,1121511768352768114),(1666,123158188507169),(1667,103916131229862),(1672,8523413693231168536710),(1675,87421443252359),(1683,136901614207129),(1708,968391028141899890),(1713,2040038),(1714,950359589014364275),(1720,26297162157928485549760526),(1722,9298167939323516395550),(1727,123159664853081),(1729,1040455771018895529),(1731,128104447197230),(1736,9298167934925336166493),(1737,34155069282443883503075345),(1739,74961665934843113161072789),(1741,69823546725038498564456586),(1746,37783211921949165929889821),(1750,986406525491798130),(1765,86871888109601),(1767,8043492070650799120522),(1771,927828394523099279),(1780,1966286),(1782,105563720744993),(1794,1884207),(1806,1135043461982658740),(1829,1040445877024596103),(1832,8523413693231168536719),(1856,1049437680767713326),(1857,96768164479022),(1858,792727003308638254),(1859,96768433111086),(1873,13024221019002028417038),(1876,1040432130646196270),(1886,240186664156269352916145717279),(1890,127005875298350),(1896,138553095626845),(1906,1966127),(1940,932332544376094859),(1947,9150666047630171045977),(1950,1581152),(1954,1040432681274703918),(1961,1878120897555611674),(1966,132503030800430),(1967,86867928424477)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2573637 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x83c0f98a67013d 0x11c03780dd03f2 0x18040458cc6813f 0x20c01581ad000a) (w 0x9240be829b1486 0x11c063809f04b2 0x3ec2564047895a 0x4e0098d63008e)) (q (w 0x11e2e2850b0b59 0x21aa041ca3d0d19 0x27e06783d517d2 0x20a063c28504a1) (w 0xa0474340838202 0x2c8c03f40dd850e 0x13c004407f83ca 0x444840fb80c2))) (q (q (w 0x22bc43588db015e 0xec6708013124e 0x77441b410591ae 0x41208dc8c51ebe) (w 0x197459441218dea 0x23741c28697006a 0x1b9c435889111b6 0xd646b80cf07aa)) (q (w 0xf540a1c1730b39 0x1e00380cf106e 0xd608281210069 0x82413e81371005) (w 0x67c128884d025a 0x1bd406c88911b96 0x41401a801319c2 0x119c6c3863a806b)))) (q (q (q (w 0x111405184c10c36 0xd4149810581ee 0xc3a01ac01319c2 0x19a2090c1a30a2e) (w 0x90466185151c3a 0x22bc75181fc8293 0x236c0908a0f0292 0x21340d78e8300f2)) (q (w 0x231412e81dd082e 0x52613f80cf0dd2 0x22ec4488385000d 0x41c43588db04ea) (w 0x1a3c0d18515115e 0x52437b86d90db6 0x46c37b4007819e 0x1e009800701a2))) (q (q (w 0x11e02385170281 0x90428a85750281 0x8e42b0816a81a3 0xa1c02a854d01f2) (w 0x3a0c019898f0862 0x1dac3cb87d912ba 0x1b5404f82c900f2 0x236c13a8891070a)) (q (w 0x2fc0cf812d109a 0x22bc37a83d510d6 0x15606786e701a2 0x22ec44883850285) (w 0x21ac42688db04ea 0x1bd41ea8055106e 0x33c37380d1115e 0x207c09b80ba80ab))))) (q (q (q (q (w 0x213444882051286 0x11c02a81f91bda 0xa4c00386e70dea 0x4c01a80cf06b2) (w 0x145c4e5400781b2 0x3540038de8806b 0x4c1448292800f 0xbd4435404799c2)) (q (w 0x10c464280559176 0x187c5c0810700f2 0x22bc03486e704fa 0x4b40798ce1124e) (w 0x1c023801f04a2 0x2daa04fc01301b2 0xab41f087c90f6a 0x23741c2869705c6))) (q (q (w 0x236c42682751122 0x9c4096809f10d6 0x11c457801f04a2 0xc740098605124e) (w 0x3384034800701b2 0x584101409f9bd2 0xa3414781370177 0x944096821904fa)) (q (w 0x11c072801f01d6 0x7e467080d90026 0x1a4003809f1bd2 0x27e1ac8de8808f) (w 0x4c06f8047009a 0x1441284047800e 0x4c160828500a3 0x3692079c04701a3)))) (q (q (q (w 0x1b5444840f98b7a 0xf5403c884d10d6 0x46e46d80cd05ae 0x223446380af10cd) (w 0x249c08d88ae8283 0x338407980470026 0x31e0dd80c68237 0x372a08dc11b1bd1)) (q (w 0xa141288891021a 0x46c0798047019a 0x39407580ba8287 0x64406e833d0262) (w 0x7e40a1824d030e 0x1c00980f30236 0x4ac6f440bb808e 0x4c74380f70012))) (q (q (w 0x11c06682b70296 0x8d46f440dd8176 0x374128814b025a 0x4c05d8007007a) (w 0x11e3798007808e 0x11ac1628bd903e9 0x1e943be40bb8482 0x23bc44c882f111a)) (q (w 0x91206eca350daa 0x236c25c80dd06e6 0x396741861f00f2 0x22340b385670e89) (w 0xe145a940f39132 0x236c08dc0f317d2 0x214c2b38ae08257 0x2124421883f10a2)))))) (q (q (q (q (q (w 0x20dc07282530256 0x33840e48251033e 0x1d12072c3d501b2 0x20ac4d688670b86) (w 0x712095c86f10e2 0x4aa099c0130266 0x724128819f01ca 0x22bc1ea80d919c2)) (q (w 0x2ec09986f101cb 0x33841448293008e 0x2572099c013000e 0x50e2208cb9023a) (w 0x21c1c289fd0b39 0x21e08c8a0f01e6 0x20ec27f81730225 0x25742188087117e))) (q (q (w 0x4ac0728245023e 0x724128819f141e 0x50c45783d501b2 0x33c09986f119c2) (w 0x65c1448293008e 0x338400981c904a2 0x2572043c0d9000e 0x21a072ce830c26)) (q (w 0x9441448293003e 0x36400380130392 0x7b423f408799c2 0x338406f80130526) (w 0x236c129811a81e7 0x21340958ce11a22 0x724128804907aa 0x1bc445780d919c2)))) (q (q (q (w 0x1b9407980050a26 0x37c00380131396 0x237208dc047010e 0x236c4358891038e) (w 0x4ce3788837141e 0x22ec46e88e317bd 0x22445f4876d0fc2 0x12443588db0287)) (q (w 0x11c06783d50236 0x338437281c904a2 0x46e06c8013000e 0x231445d844d11b9) (w 0x22445f4876d0fc2 0x50a0a4c8db10d6 0x536448814393ea 0x22ea0a7c6e5000d))) (q (q (w 0xe1415687c90cfe 0x2244426886b0232 0xc7402388dd0d2e 0x7b445788db01ee) (w 0x94400f80f30526 0x4c0038ce10392 0x21c0a7811b01b2 0x3ce378803a810f)) (q (w 0x354043c007010e 0x4ac06e82448237 0x43445785b30de2 0x94403c80bb0b5a) (w 0x85c46d83d51aca 0x64066828505ae 0x2ee6708211018e 0xa14128810d0265))))) (q (q (q (q (w 0x2ec10880c7019a 0x46c0098087008e 0x50c46d4047800e 0x11a043c89110d6) (w 0x1a3a023c00701e6 0x2ee28a82410a72 0x29c23784810a95 0x252c27c846d10c6)) (q (w 0xd6c50782430d1e 0x9441aa80bf06ba 0x31e45783d501b2 0x219443385b902c5) (w 0x1a3c27c8d7110e2 0x19d4216863d147a 0x1e421884b70576 0xac43178f5d13c6))) (q (q (w 0x1bc43798605018e 0xf5414f80d9016a 0x48437280bb115e 0x35d412240b591b6) (w 0x2ec4578121016a 0xa4c14c804d07aa 0x1b9437886f3053e 0x37c0038013008e)) (q (w 0x224415782e2816b 0x44c0b0816f002e 0x3fc218802b0042 0x37403c81710cde) (w 0x2c37286f10de6 0xd6c121886b106e 0x9441aa80bf0686 0xf5442680d90de2)))) (q (q (q (w 0xb3c45786f3019e 0x9c4f1400b81ee 0x2c46d40178562 0x142c1498083002e) (w 0x272c343803509f2 0x37c00380130dca 0x2e02380cf016a 0x19ac33680730549)) (q (w 0x3dc10082cf0c5a 0x1a3c28a85070526 0x364009804906ba 0x2dc1a3402181be) (w 0x281415f83b10cea 0x14543478a3d085a 0x3d7400b80a90526 0x8412882b10c5e))) (q (q (w 0x4c37286f301b6 0x11c06780d9000e 0x2312010c0df0906 0x224443588db0462) (w 0xafc33a4073941e 0x11242148adb0107 0x18bc7ae89e3002e 0x1cc0248251025a)) (q (w 0xf540058021115e 0x1b9437886f3019e 0x2d406c80070026 0x13400b81be8017) (w 0x8606f80130202 0x1bc4010803b0015 0x2fa2005c007008e 0x94c448886b19b2))))))) (q (q (q (q (q (q (w 0x236c0868e871bda 0xf541288c97063a 0x844066828501aa 0x4c00386f30016) (w 0x2640578f36800f 0x21ac591872f1122 0x249c373800b915e 0x1c0b6884d19c2)) (q (w 0x7a2010c0130dd2 0x1cb446e88bb13ba 0x213443580479646 0x8404cc83700e7) (w 0x41414980b900c2 0x4c49388af11b6 0x86003816d19c2 0x1ba4373800b020d))) (q (q (w 0x37a2005c8af11b6 0x3cf444840218042 0x20dc7af884d03fe 0x41414980b90153) (w 0x846f48ce10026 0x9941494021800e 0x84670800700c2 0x1b9401040af8026)) (q (w 0xa4c05c8640816b 0x1bc40f686f30292 0x8467080070026 0x8205bc0b5015e) (w 0xe4c03540bb8de6 0x21ac59181190e5e 0x35d4640884880d7 0x237434b806b107e)))) (q (q (q (w 0x2ec44886f111b6 0x2bc05a80b7115e 0x1ae010800702da 0x2e40aa81c10525) (w 0x1bcc378897f19da 0x1c009802100d6 0xf9414a872c8043 0x224446e88bb1646)) (q (w 0x3e4429406b90d6 0x1ac421883f108e 0x22bc34a8af900d2 0x2ffc0788179106e) (w 0xd6414981bd00c2 0x1c045810f02da 0x2fa2035c0130042 0x1e9401b81fd056a))) (q (q (w 0xde59188ef0ed6 0x26b443383e51605 0x2be438886510be 0x239c45f83e51635) (w 0x2c8c01b872d112e 0x20fc6d28852806f 0x1a5405780371086 0x5e441b8a0f115e)) (q (w 0xa4c0de806117fe 0x1bcc37886e5053e 0x22c087816d00d6 0xde0098021000e) (w 0x19bc0b8406b9bd2 0x2d61328dad0402 0x23141c9838515c1 0x21ac46d889111ba))))) (q (q (q (q (w 0xa4c05a88af016f 0x1c0318061106e 0x1ac37286f10de6 0x297a031c0130042) (w 0x1a0c1af837b0e06 0x15846cb80791306 0x18b433781ef02e2 0x5c10082510c42)) (q (w 0x3640b681bd04ca 0x1bc4003808b021e 0x2d6009802100d6 0x21ac46283851215) (w 0x158446d8a0f1122 0x3c40bc85590d2a 0x37c05a81a91b9e 0x1bc43798007021e))) (q (q (w 0x18c010806b0dca 0x23141c9851a816b 0x213403f88bb11ba 0x5b40de80f7059e) (w 0x1bc401b8007021e 0x4c010806b0dca 0xde05a88af00c6 0x22bc01b80b7106d)) (q (w 0x1bcc37886e5016a 0x6f4054403780d6 0x2312031c01306b2 0x1ae41b86f51ebe) (w 0x1c08780631bd1 0x33b2031c021006e 0x18c37986f1059e 0xdc05481bd01ee)))) (q (q (q (w 0x1c009810f0042 0xde10980088043 0x184027808d0011 0x18e67080070026) (w 0xde05c8097006d 0x5b467089270015 0xdc04c8013000e 0x5b40098927115e)) (q (w 0x18c6708021000e 0x19bc07f400b9bd2 0x18e13c8176806f 0x18402782650011) (w 0x3384009800b000e 0x2d6372800a80ff 0x3a1405c86f30299 0x8400388db10d6))) (q (q (w 0x2ee05a807f0016 0x1e446d823310d5 0x2407b8bc11122 0x213404380b9012e) (w 0x2d405d82e50612 0x5b4009800b00fe 0x1aa005c021000e 0x840098213034a)) (q (w 0x29ca035c0070016 0x7ec3f781b5026e 0x84c03581a512fe 0x2c01080070026) (w 0x2e4742406b9bd2 0x1bc4169897f02aa 0x1c005806b0de6 0x9b4028400b8042)))))) (q (q (q (q (q (w 0x1bda028c0130582 0x1a3402286151276 0xb5401e813f0186 0x11602d81371782) (w 0x3a14031824f01a5 0x2422031c013030e 0x504236856710c6 0x22bc4d3819513f2)) (q (w 0xb541d784c51422 0x15c0e78afd1526 0x236c109816d00be 0x1a3a035c243109a) (w 0x2401680f10db2 0x18c0d5806b009a 0x14402281a50dce 0x2c010821301f6))) (q (q (w 0xbe2031c0070026 0xf540f288ef0ed6 0x236c539817700f2 0x144003816d109a) (w 0x1922035c0210016 0xc744358275055e 0x22bc4d3819505de 0xb542fc85f50f12)) (q (w 0x2bf40e98a931782 0x5b402f8057039e 0x1fe37b884d0426 0x1fc01682b715f5) (w 0x18c37b806b0356 0x84c0d2804501f6 0x2c0108051000e 0x5a2016cde90026)))) (q (q (q (w 0x10430e83af064a 0x9c00d82030356 0x3dc5e080910046 0x2a405c81a51d0a) (w 0x4c003802d03f2 0x6e010800b00a2 0x1a5445780dd015d 0x1854347855f109a)) (q (w 0x3a4078883707aa 0x1e446d85d701de 0x29cc74281a502ee 0x1bc402881a11d0e) (w 0x2c009801b0dca 0x1042016c0070042 0x82c10d88911916 0xf5427c80f10012))) (q (q (w 0xf409f80c30d1e 0xb41728a1f04a2 0x1bc4108805102da 0x2c009801b0dca) (w 0xda005c0070042 0x3dc7428bc1004e 0x2a2016c013000a 0x6c016800b034a)) (q (w 0x3d12003c0070042 0x3b14468828d1b06 0x2e009800719c2 0x242158c411295) (w 0xcc112821f04aa 0x4ec0ef817f04a2 0x36403a84a3031a 0x37c76280d7040e))))) (q (q (q (q (w 0x2c65280748037 0x7ac004400b800e 0x944137802b1a0e 0x338458586190162) (w 0x2c76280d901be 0x17da010c013000e 0x3a1c0818a1f0336 0x1c0058ec50042)) (q (w 0xdc0ac40218026 0x6c13080090442 0x35c09d826b01be 0x1c762800b0042) (w 0x15442640078026 0x224460789568017 0x303c4be88c48037 0x10bc2868d911122))) (q (q (w 0x130424888d7098a 0x185c30f811d01ca 0x67c37686ef032e 0x94400f80cf07aa) (w 0x1c31880d903c2 0x2fc2010cce10026 0x11dc363842f08be 0x3a0c65686130966)) (q (w 0x23ec00d402d8026 0x21341b986bf02d6 0x12e430c803f0486 0xb403c811d026e) (w 0x1bb4377819711ae 0xd6c1ea817f033e 0xa4c00f80cf06ba 0x18c406c81e104a2)))) (q (q (q (w 0x2682016c013000e 0x1e942f4884d13fa 0x22ac07a878f0212 0xde45785610a32) (w 0x1b1c07280790015 0x22bc0168a0f006e 0x65c01084310882 0xd6c0cf817f0dda)) (q (w 0xa4c00f80cf06ba 0x1c67081e104a2 0x2e6f480d90026 0x2134010c173008d) (w 0xb643588bb106e 0x1dc43f087ad05ed 0x224446284110eda 0x19c2868d9111ba))) (q (q (w 0x33c1ea819711ae 0x33840f08251003e 0xde06c8013000e 0xdc43580211175) (w 0x67c0d5884d106e 0x7445786ef0dda 0x944149801f032e 0x47c17280d903c2)) (q (w 0x4c67080070016 0xa246f4400b9bd2 0x866708013003f 0x1c01080650015) (w 0x18400f82928017 0x86009800b19c2 0x22ba00fcce1003d 0x2ffc6f4403780e6)))))))) (q (q (q (q (q (q (q (w 0xa4c0d28837006e 0x5b43718021003e 0x7e00380130016 0xc407e82b902c1) (w 0xbf467681a51a4e 0x1bb400f81f912fe 0x784128800b0dde 0x1c00980d919c2)) (q (w 0x213413a801a8017 0x35942d685b300f2 0x35941ea8d9b115e 0xb5c37680eb11ae) (w 0x85c06a8153019a 0x1c37180d1050a 0x4f200fc00b0026 0x22010c7fd0ce6))) (q (q (w 0x332018c15f013a 0x4c670823b034e 0x110460040378016 0xfe67080130482) (w 0x1b8c01f802d115d 0x37a400f8037000e 0x82016c1a5003f 0x264457402197fe)) (q (w 0x338407d802d0042 0x5b400980070dc6 0x2f0200fcde9003e 0xb52010c0f700da) (w 0x14c016c05b026e 0x1bbc4bf4037800e 0xdc6f4403f8dda 0x4c0058021003e)))) (q (q (q (w 0xfe0d2803e806f 0xfc0058285006d 0x1c0058021003e 0x4c4741400b8026) (w 0x1a544b8401f826e 0x165c741868f05ca 0x28d42a7807909f2 0x1a22010c7130f2a)) (q (w 0x1e46b884f90b2e 0x1f9c20882e51d06 0x2c6a010c0210ee2 0x2c8c39688c51da2) (w 0x22ec13a88910042 0x1bb4426886b11ba 0x8645783d50dde 0x1b8c21c844100ba))) (q (q (w 0x1c02c8431025a 0x75a01bc0130016 0x1c41488e830166 0x1eb422e403f8262) (w 0x104445087711b26 0x2134267889105da 0x424070803f1bae 0x1aec3508559085e)) (q (w 0x145421e868f1a06 0x1bb437188d7151e 0x18cc09680590dde 0x120c0108013000e) (w 0xf542038037006a 0x1b8c1498299009a 0x4b406f800b0dde 0x36412880590862))))) (q (q (q (q (w 0x37a2010c013000e 0x94402c8021088a 0x86009800701b2 0x354026809d1bd1) (w 0xd6005802105ae 0x9c743805916b9 0x33416b803501ee 0x8600980070042)) (q (w 0x1e941548d7f15d9 0x59443181e311de 0x340c35d884d141e 0x38c0bc80610486) (w 0x6f445789a701e2 0x12c220801f0526 0x5b437786ed0dc6 0x22c319812d021e))) (q (q (w 0x1c02c84310016 0x3641288de90026 0x694203401f8042 0xb5402b804d0186) (w 0x84c00386ef0dc6 0x4340de40358026 0x2ffc63c801c806f 0x56c431801a803b)) (q (w 0x235c6818a0f109a 0x1e407880e300c2 0xf54049815f0062 0x92c37786ed0dc6) (w 0x744d3800b006e 0x11ba00dc013000e 0x2e8c4318b89056a 0x1e244f686bb0d7a)))) (q (q (q (w 0x74c2628a110c2a 0x17c57e821b109a 0x6640048235009e 0xdc121801d0036) (w 0x84c01680350496 0x1c37786ed0dc6 0x840b680130016 0x1bb401d8de9003e)) (q (w 0x27f40c7401b800e 0x16644bb87a11092 0x1b1c17285610072 0x185430784731d06) (w 0x1bbc09b895d011e 0x5fc14284f90d46 0x22bc28781bf07aa 0x64c28b8a0f001a))) (q (q (w 0x54412680bf0dda 0x1c371800b0036 0x39c45d401d8026 0x90c236884d10c6) (w 0x746f4401f941e 0x3428b80ed003e 0x1bbc37686e30012 0x37c0bf819309f2)) (q (w 0x20dc0df835b050a 0x1c00d824d017e 0x3040d5400d8016 0xb0c5098029005e) (w 0x37a407b84450146 0x4c377800d003b 0x2c003801b0326 0x2bfc208888c801b)))))) (q (q (q (q (q (w 0x3d4c2b0876d0072 0xb941ea86110d8e 0x4d410d81811782 0xa4c07d8057159a) (w 0x1bb437181db034a 0xf40a880130dde 0x3c40b684f90d46 0x1bbc006801d0326)) (q (w 0x2c003801b0326 0x1241d2400d8026 0x1a8c00680a905fa 0x1bb4377801b007a) (w 0x1c37580070016 0x338413b8c2e8017 0xe5c01980bd03a2 0x4c0038ec50112))) (q (q (w 0x9dc20d400d8016 0x31ec1348009004e 0xe5c019800d00ae 0x2c76280070112) (w 0x290c6f440078026 0x1a413986f7028a 0x1c00980d90192 0x5c401580408017)) (q (w 0x363d3808d03ee 0x1b644a581ad1bd1 0x13414c800b0386 0x324128800d0526) (w 0x1c00980d901be 0x57c066400b80d2 0x6e6f4800d9486 0x1c005829b00ee)))) (q (q (q (w 0x764004401f8026 0xa8400f80218296 0x2e00380130016 0x37a400fc0290359) (w 0x6fc1ae868f004f 0x93412780c9007a 0x2e00380130016 0x1ec00980d905b5)) (q (w 0x22014c007015a 0x2c03d80ad013e 0x6a005c0070026 0xa6c03b80d90052) (w 0x231200dc013000e 0x237444888bb115a 0xb9402e83d50d2a 0x32640c4868f048e))) (q (q (w 0x10e410e8e830012 0x83c0d6804b003e 0x1c14580df1486 0x7da00fc013025a) (w 0x37a2015c7a70056 0x101c4e1839b003e 0x18cc01582930532 0x1b8c12880590516)) (q (w 0x6c00586ef0dda 0x7e06c80070026 0x2c00f80270325 0x8200fc0070036) (w 0x4c00f82a1050a 0x37a200fc01b000e 0x4c0148e810096 0x7c05682930f4e))))) (q (q (q (q (w 0x740c94021800e 0x2b437782930042 0x2c003801f0036 0x1ec05682db0026) (w 0x2e0038013003e 0x88c41b401b8de6 0x207c0978111016e 0x237445d86970f46)) (q (w 0x6ec457801910d6 0x1dc06c88db001a 0xa74004801b0536 0x92c10680290dd6) (w 0xa6c0098077049e 0xb1a006c00b000e 0xa4c2148adb0106 0x278c00b8a430892))) (q (q (w 0x4b4158862f1eba 0x1b9414d80d904a2 0x2c0038013001a 0x24056814a802f) (w 0x1c0ec80170542 0x2da00bc00d0026 0x12400cc8370de2 0xa6c457824d037e)) (q (w 0x1b9437586f3002e 0x360058007001a 0x1bcc006809b0031 0x22bc00586e50dd6) (w 0x3942005c0070536 0x3647548a4319c2 0x3b14003829b00ee 0x22006c0130016)))) (q (q (q (w 0xaf409d826304b6 0x1c0058ec5001a 0x235c32980078026 0x3670280068017) (w 0x27da009c6e50015 0x1a00bc1e70596 0x139c72540199502 0x8fa00dc8070012)) (q (w 0x7665c8bcb0506 0x7e4488a47002d 0x2244010ca471d79 0x7c16882cd118a) (w 0x1bac00e88af0232 0x2c378800719c2 0x2c379800d0032 0x2a00ec86b109a))) (q (q (w 0xaac0e640278dd6 0xb9c014c0070086 0x1d1c178402b8086 0x158435987d70f5a) (w 0x90434b88bb0c42 0x236c46e80cb1796 0x743728ce11c0a 0x2c00380270032)) (q (w 0x22ec06282f0805b 0x22bc37288dd0056 0x2c016827b11b6 0x7400c84a3004e) (w 0x7600586f10076 0x85c19e824f0229 0x440d8402b839a 0x1c09c8f290012))))))) (q (q (q (q (q (w 0x136466f401186e2 0x3812016ca13088a 0x640038ce10306 0x540078c80805f) (w 0x1bac52388db0ace 0xbc45788c510d6 0x4540c5400f8016 0x57455683b5048e)) (q (w 0x55c0db81b104be 0x7c404a80090156 0x4409c893f1e52 0x3145994011800e) (w 0x22bc45d86e511ba 0x3c00888c50052 0x1c32c800b003a 0x9ec015400f8032))) (q (q (w 0x3c00180050a92 0xe00c8007003a 0x3812002c1170039 0x1bc00280a1005a) (w 0x1c00c800300f6 0xe01d800b003a 0x25441381470735 0xa9c0f881f30046)) (q (w 0x4001400583f2 0x1c3788ee48007 0x22001c003001f 0x196403a4011854e) (w 0x76166888e802b 0x5c16682d11329 0x5d408580168047 0x1d4220881f10d6)))) (q (q (q (w 0x5e00380030946 0x218c40f802310d5 0xabc0038ee5002e 0x642518075004e) (w 0x5e42680031122 0x21a440e810b0045 0x224415780070cae 0x128c03a8027002e)) (q (w 0x8f442680030032 0x10c7684017909a 0x33740ce80090bd2 0x1dc426286950f5a) (w 0xbac1d987e31242 0x20dc04d8bc91006 0x237405388c515c2 0x207c46d86e50de2))) (q (q (w 0x9c1578ee51122 0x1d4003860510d6 0x5c00180190946 0x26c41a4023801a) (w 0x5c011800f000a 0x600080058032 0x600086f50009 0x1616882cd0041)) (q (w 0x6412080a5120d 0x68a00bc0010006 0x31dc0778517010a 0x10c00188070036) (w 0xe1400e80068037 0x64448801b118a 0x46400f807900fa 0x9c0038017115e))))) (q (q (q (q (w 0x25da00bc86b0016 0x13e446288bb1da2 0x19142398b9115ea 0x11042b08579082a) (w 0x2c00080190482 0x7a009c013002e 0x23140038119000a 0x9c00988af1122)) (q (w 0x21340038e0510d6 0x34140038003002a 0x48c1594005801e 0x4e4b48a5a801f) (w 0x3e021800f0365 0x6200ac2a7182d 0xc0938d590102 0x6e400840178002))) (q (q (w 0x4600082291a2e 0xc003806f001d 0x4c0fe400f8002 0x231446d8ed11006) (w 0x22bc00c8011001e 0x21ac3758891002e 0x14003800b0dca 0x94003c00d0076)) (q (w 0x1c097822d002a 0x4a2003c0050002 0x30640ae8b6d0c02 0x2410f822104ce) (w 0xdd403d806f015a 0x35c092813b042a 0x40018005000e 0xd2)))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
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
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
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
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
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
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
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
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h53 h55 h59 h61 h95 h117 h128
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4007 u53 53) u117 117)
  have u81 := (R (R Z4008 u53 53) u117 117)
  have u33 := (R (R Z4093 u53 53) u117 117)
  have u97 := (R (R Z4094 u53 53) u117 117)
  have u50 := (R (R Z4143 u53 53) u117 117)
  have u114 := (R (R Z4144 u53 53) u117 117)
  have good : Claims4 f s2573637 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3912,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z781,Z1549,(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117)⟩,⟨⟨Z315,Z4061,Z315,Z315⟩,(R u82 Z999 82),(R (R Z1903 u97 97) u117 117),(R (R Z2938 u59 59) u61 61)⟩,⟨Z501,Z1213,(R Z2088 u33 33),Z3321⟩,⟨Z633,Z1399,Z2257,Z3642⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3936,(R u65 Z118 65),(R u65 Z118 65)⟩,Z797,(R Z1653 u95 95),Z2647⟩,⟨⟨Z344,(R (R Z4109 u53 53) u117 117),Z344,Z344⟩,(R (R Z1072 u81 81) u117 117),Z1955,Z2994⟩,⟨Z542,Z1251,(R Z2116 u97 97),Z3424⟩,⟨Z660,Z1430,Z2307,Z3741⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3965,(R Z191 u66 66),(R Z191 u66 66)⟩,Z821,Z1789,Z2768⟩,⟨⟨Z398,Z4132,Z398,Z398⟩,(R u82 Z1121 82),(R (R Z2009 u111 111) u119 119),(R u128 Z3115 128)⟩,⟨Z562,(R Z1287 u81 81),Z2166,Z3500⟩,⟨Z704,(R (R Z1473 u31 31) u61 61),Z2343,Z3833⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4038,(R u65 Z239 65),(R u65 Z239 65)⟩,Z960,(R u98 Z1828 98),(R u55 Z2863 55)⟩,⟨⟨(R u65 Z434 65),Z4163,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R Z1180 u95 95) u119 119),Z2044,(R Z3228 u125 125)⟩,⟨Z612,Z1341,Z2223,Z3591⟩,⟨Z724,Z1513,Z2380,Z3874⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3917,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z785,Z1606,(R u55 Z2600 55)⟩,⟨⟨Z329,Z4067,Z329,Z329⟩,(R u82 Z1009 82),(R u34 Z1916 34),Z2958⟩,⟨Z512,Z1217,Z2094,Z3326⟩,⟨Z646,Z1404,Z2265,Z3670⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3940,(R u65 Z128 65),(R u65 Z128 65)⟩,Z808,(R u98 Z1735 98),(R Z2670 u50 50)⟩,⟨⟨Z348,Z4113,Z348,Z348⟩,(R u18 Z1081 18),Z1965,Z3001⟩,⟨Z546,Z1264,(R u34 Z2134 34),Z3456⟩,⟨Z666,Z1439,(R (R Z2323 u111 111) u125 125),Z3760⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3972,(R u1 Z211 1),(R u1 Z211 1)⟩,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z1794 u97 97),(R (R Z2800 u114 114) u117 117)⟩,⟨⟨Z402,Z4138,Z402,Z402⟩,Z1135,Z2016,Z3177⟩,⟨Z590,(R u18 Z1299 18),(R Z2192 u47 47),Z3536⟩,⟨Z711,Z1490,Z2359,Z3841⟩⟩,⟨⟨⟨Z277,Z4044,Z277,Z277⟩,(R Z964 u81 81),(R u98 Z1838 98),Z2872⟩,⟨(R u65 Z443 65),Z1187,Z2052,(R u128 (R u127 Z3294 127) 128)⟩,⟨Z616,(R (R Z1367 u31 31) u59 59),Z2230,Z3613⟩,⟨Z751,Z1528,(R (R Z2458 u47 47) u64 64),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3924,(R u1 Z99 1),(R u1 Z99 1)⟩,Z789,(R (R Z1630 u31 31) u64 64),Z2624⟩,⟨⟨Z333,(R (R Z4074 u53 53) u117 117),Z333,Z333⟩,Z1021,(R u98 Z1932 98),(R Z2962 u123 123)⟩,⟨Z524,Z1225,Z2102,Z3335⟩,⟨Z651,Z1420,Z2270,Z3718⟩⟩,⟨⟨⟨Z172,Z3949,Z172,Z172⟩,Z812,Z1746,Z2681⟩,⟨⟨Z377,Z4120,Z377,Z377⟩,(R u82 Z1103 82),(R u55 Z1977 55),Z3071⟩,⟨Z551,Z1271,(R u98 Z2148 98),Z3465⟩,⟨Z670,Z1443,(R (R Z2328 u111 111) u125 125),Z3764⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3979,(R u65 Z225 65),(R u65 Z225 65)⟩,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1799,(R u63 (R u55 Z2814 55) 63)⟩,⟨⟨Z406,Z4154,Z406,Z406⟩,(R u55 Z1148 55),Z2026,(R (R Z3200 u61 61) u64 64)⟩,⟨Z600,(R u82 Z1322 82),Z2200,Z3572⟩,⟨Z716,(R (R Z1497 u95 95) u125 125),Z2364,Z3859⟩⟩,⟨⟨⟨Z288,Z4049,Z288,Z288⟩,Z970,Z1850,Z2904⟩,⟨(R u65 Z450 65),Z1196,Z2057,(R u128 (R u127 Z3298 127) 128)⟩,⟨Z621,(R Z1388 u95 95),Z2240,Z3618⟩,⟨(R (R Z773 u95 95) u111 111),Z1534,(R u128 Z2475 128),Z3897⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3930,(R u1 Z104 1),(R u1 Z104 1)⟩,Z793,(R u128 Z1648 128),(R (R Z2642 u119 119) u123 123)⟩,⟨⟨Z340,Z4078,Z340,Z340⟩,Z1052,(R u98 Z1942 98),Z2968⟩,⟨Z531,Z1233,(R Z2111 u97 97),Z3385⟩,⟨Z656,Z1425,(R (R Z2297 u47 47) u61 61),Z3733⟩⟩,⟨⟨⟨Z176,Z3957,Z176,Z176⟩,Z816,Z1778,(R Z2697 u114 114)⟩,⟨⟨Z391,Z4127,Z391,Z391⟩,(R u82 Z1114 82),Z1997,(R (R Z3096 u59 59) u64 64)⟩,⟨Z557,Z1280,(R u98 Z2157 98),Z3493⟩,⟨Z695,Z1464,Z2332,Z3799⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4029 u53 53) u117 117),(R u65 Z232 65),(R u65 Z232 65)⟩,Z949,(R u34 Z1812 34),(R u63 (R u55 Z2826 55) 63)⟩,⟨⟨(R u1 Z417 1),(R (R Z4159 u53 53) u117 117),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1161,Z2040,(R u128 Z3216 128)⟩,⟨Z606,(R u82 Z1329 82),(R (R Z2219 u111 111) u123 123),Z3579⟩,⟨Z720,Z1504,Z2375,Z3864⟩⟩,⟨⟨⟨Z300,Z4055,Z300,Z300⟩,(R u18 Z985 18),Z1882,Z2922⟩,⟨Z486,Z1202,Z2064,Z3317⟩,⟨Z628,(R (R Z1393 u95 95) u123 123),Z2253,Z3633⟩,⟨Z777,Z1540,(R u128 Z2481 128),Z3903⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R (R Z3913 u53 53) u117 117),(R u65 Z24 65),(R u65 Z24 65)⟩,Z782,Z1550,(R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117)⟩,⟨⟨Z318,Z4062,Z318,Z318⟩,(R u82 Z1000 82),(R (R Z1904 u97 97) u117 117),Z2946⟩,⟨Z504,Z1214,(R Z2089 u33 33),Z3323⟩,⟨Z634,Z1400,Z2258,Z3644⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3937,(R u65 Z125 65),(R u65 Z125 65)⟩,Z804,(R u34 Z1719 34),Z2652⟩,⟨⟨Z345,Z4110,Z345,Z345⟩,(R (R Z1074 u81 81) u117 117),Z1958,Z2995⟩,⟨Z543,(R Z1259 u17 17),Z2117,Z3432⟩,⟨Z663,Z1432,Z2309,Z3756⟩⟩,⟨⟨⟨Z194,Z3966,Z194,Z194⟩,Z827,Z1790,Z2773⟩,⟨⟨Z399,Z4135,Z399,Z399⟩,Z1126,(R (R Z2010 u111 111) u119 119),(R u128 Z3116 128)⟩,⟨Z564,Z1288,Z2170,Z3505⟩,⟨Z705,Z1478,Z2345,Z3835⟩⟩,⟨⟨⟨Z244,Z4039,Z244,Z244⟩,Z961,(R u98 Z1829 98),(R u55 Z2865 55)⟩,⟨⟨(R u65 Z437 65),Z4164,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R Z1181 u95 95) u119 119),Z2045,(R u128 (R u127 Z3291 127) 128)⟩,⟨Z613,(R (R Z1363 u31 31) u59 59),Z2224,Z3593⟩,⟨(R (R Z747 u31 31) u47 47),Z1515,Z2381,Z3875⟩⟩⟩,⟨⟨⟨⟨Z88,Z3918,Z88,Z88⟩,Z786,Z1617,(R u55 Z2601 55)⟩,⟨⟨Z330,Z4069,Z330,Z330⟩,(R u82 Z1010 82),(R u34 Z1917 34),(R (R Z2959 u123 123) u125 125)⟩,⟨Z518,Z1218,Z2096,Z3327⟩,⟨Z647,Z1407,Z2267,Z3697⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3944,(R u65 Z129 65),(R u65 Z129 65)⟩,Z809,(R u98 Z1736 98),Z2678⟩,⟨⟨Z349,Z4114,Z349,Z349⟩,(R u18 Z1083 18),(R u55 Z1968 55),(R Z3012 u114 114)⟩,⟨Z547,Z1265,(R u34 Z2135 34),Z3460⟩,⟨Z667,Z1440,(R Z2324 u111 111),Z3761⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3975,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z906 82),(R Z1795 u97 97),(R (R Z2801 u114 114) u117 117)⟩,⟨⟨Z403,Z4139,Z403,Z403⟩,(R u55 Z1136 55),Z2019,Z3196⟩,⟨Z594,(R u18 Z1303 18),(R (R Z2193 u47 47) u59 59),Z3553⟩,⟨Z713,(R Z1494 u95 95),Z2361,Z3848⟩⟩,⟨⟨⟨Z281,(R (R Z4045 u53 53) u117 117),Z281,Z281⟩,(R Z966 u81 81),(R u98 Z1839 98),(R u128 Z2896 128)⟩,⟨(R u65 Z446 65),Z1190,Z2053,(R u128 (R u127 Z3295 127) 128)⟩,⟨Z617,Z1370,Z2231,Z3614⟩,⟨Z761,Z1529,(R (R Z2459 u47 47) u64 64),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3925,(R u1 Z100 1),(R u1 Z100 1)⟩,Z790,(R (R Z1631 u31 31) u64 64),Z2630⟩,⟨⟨Z334,Z4075,Z334,Z334⟩,Z1023,(R u98 Z1936 98),(R (R Z2964 u123 123) u125 125)⟩,⟨Z525,Z1228,Z2103,Z3337⟩,⟨Z652,Z1421,Z2275,Z3719⟩⟩,⟨⟨⟨Z173,Z3951,Z173,Z173⟩,Z813,Z1763,Z2682⟩,⟨⟨Z384,Z4122,Z384,Z384⟩,(R u82 Z1107 82),Z1985,(R (R Z3092 u59 59) u64 64)⟩,⟨Z554,Z1273,(R u98 Z2151 98),Z3467⟩,⟨Z671,Z1445,Z2329,Z3769⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3980,(R u65 Z226 65),(R u65 Z226 65)⟩,Z917,(R u34 Z1800 34),(R u63 (R u55 Z2815 55) 63)⟩,⟨⟨(R u1 Z408 1),Z4156,(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1150 u31 31),Z2029,(R (R Z3201 u61 61) u64 64)⟩,⟨Z601,(R u82 Z1323 82),Z2205,Z3574⟩,⟨Z717,(R (R Z1499 u95 95) u125 125),Z2368,Z3860⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4050,(R Z294 u66 66),(R Z294 u66 66)⟩,(R u18 Z972 18),Z1852,(R u128 Z2905 128)⟩,⟨(R u65 Z452 65),Z1197,Z2059,(R u128 (R u127 Z3299 127) 128)⟩,⟨Z622,(R (R Z1389 u95 95) u123 123),Z2242,Z3619⟩,⟨(R (R Z774 u95 95) u111 111),Z1535,(R u128 Z2477 128),Z3900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3931,(R u65 Z115 65),(R u65 Z115 65)⟩,Z794,(R u128 Z1650 128),(R Z2643 u119 119)⟩,⟨⟨Z341,Z4104,Z341,Z341⟩,Z1057,(R u98 Z1943 98),Z2971⟩,⟨Z533,Z1234,(R Z2112 u97 97),Z3395⟩,⟨Z657,Z1426,(R (R Z2299 u47 47) u61 61),Z3735⟩⟩,⟨⟨⟨Z184,Z3959,Z184,Z184⟩,Z817,Z1779,(R Z2699 u114 114)⟩,⟨⟨Z392,(R (R Z4128 u53 53) u117 117),Z392,Z392⟩,(R u82 Z1115 82),(R (R Z2005 u111 111) u119 119),(R u128 Z3109 128)⟩,⟨Z558,(R Z1282 u81 81),(R u98 Z2158 98),Z3495⟩,⟨Z701,(R (R Z1469 u31 31) u61 61),Z2333,Z3813⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4030,(R u65 Z233 65),(R u65 Z233 65)⟩,Z950,(R u34 Z1815 34),Z2859⟩,⟨⟨(R u1 Z421 1),(R (R Z4160 u53 53) u117 117),(R u1 Z421 1),(R u1 Z421 1)⟩,Z1167,Z2041,(R u128 Z3219 128)⟩,⟨Z607,(R u82 Z1331 82),(R Z2220 u123 123),Z3582⟩,⟨Z721,Z1507,Z2376,Z3866⟩⟩,⟨⟨⟨Z305,Z4056,Z305,Z305⟩,(R u18 Z986 18),Z1887,(R (R Z2933 u59 59) u61 61)⟩,⟨Z488,Z1210,Z2065,Z3318⟩,⟨Z630,Z1394,Z2254,Z3637⟩,⟨Z778,Z1542,(R Z2483 u111 111),Z3906⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3914,(R u65 Z25 65),(R u65 Z25 65)⟩,Z783,Z1551,Z2594⟩,⟨⟨Z323,Z4063,Z323,Z323⟩,(R u82 Z1007 82),Z1905,Z2947⟩,⟨(R Z509 u66 66),Z1215,Z2091,Z3324⟩,⟨Z638,Z1401,Z2259,Z3651⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3938,(R u65 Z126 65),(R u65 Z126 65)⟩,Z805,(R u34 Z1720 34),Z2655⟩,⟨⟨Z346,Z4111,Z346,Z346⟩,Z1076,(R u55 Z1961 55),Z2997⟩,⟨Z544,(R Z1260 u17 17),(R u34 Z2122 34),Z3437⟩,⟨Z664,Z1436,Z2311,Z3758⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3969,(R u1 Z195 1),(R u1 Z195 1)⟩,Z828,Z1791,(R (R Z2776 u50 50) u53 53)⟩,⟨⟨Z400,(R (R Z4136 u53 53) u117 117),Z400,Z400⟩,Z1129,Z2011,Z3117⟩,⟨Z565,(R u18 Z1290 18),Z2174,Z3517⟩,⟨Z706,Z1479,Z2356,Z3837⟩⟩,⟨⟨⟨Z247,Z4040,Z247,Z247⟩,Z962,(R u98 Z1836 98),(R u55 Z2866 55)⟩,⟨⟨(R u65 Z440 65),Z4166,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1182,Z2046,(R u128 (R u127 Z3292 127) 128)⟩,⟨Z614,(R (R Z1364 u31 31) u59 59),Z2228,Z3595⟩,⟨(R (R Z748 u31 31) u47 47),Z1516,Z2435,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3919,(R u1 Z89 1),(R u1 Z89 1)⟩,Z787,(R (R Z1628 u31 31) u64 64),(R u55 Z2606 55)⟩,⟨⟨Z331,Z4070,Z331,Z331⟩,(R u82 Z1011 82),(R u34 Z1918 34),(R (R Z2960 u123 123) u125 125)⟩,⟨Z519,Z1222,Z2097,Z3328⟩,⟨Z648,Z1412,Z2268,Z3703⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3945,(R u65 Z130 65),(R u65 Z130 65)⟩,Z810,(R u98 Z1739 98),Z2679⟩,⟨⟨Z352,Z4115,Z352,Z352⟩,(R u18 Z1089 18),(R u55 Z1970 55),(R Z3015 u114 114)⟩,⟨Z548,Z1267,(R u34 Z2137 34),Z3462⟩,⟨Z668,Z1441,(R (R Z2325 u111 111) u125 125),Z3762⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z3976 u53 53) u117 117),(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z907 82),(R Z1796 u97 97),(R (R Z2804 u114 114) u117 117)⟩,⟨⟨Z404,Z4140,Z404,Z404⟩,(R u55 Z1139 55),Z2020,(R (R Z3198 u61 61) u64 64)⟩,⟨Z595,(R u82 Z1316 82),(R (R Z2195 u47 47) u59 59),Z3559⟩,⟨Z714,(R (R Z1495 u95 95) u125 125),Z2362,Z3854⟩⟩,⟨⟨⟨Z282,Z4046,Z282,Z282⟩,(R Z967 u81 81),(R u98 Z1840 98),(R u128 Z2902 128)⟩,⟨(R u65 Z447 65),Z1191,Z2055,(R u128 (R u127 Z3296 127) 128)⟩,⟨Z618,Z1375,Z2233,Z3615⟩,⟨(R Z771 u95 95),Z1532,(R (R Z2460 u47 47) u64 64),Z3895⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3928,(R u1 Z101 1),(R u1 Z101 1)⟩,Z791,(R u128 Z1645 128),Z2636⟩,⟨⟨Z335,Z4076,Z335,Z335⟩,(R (R Z1046 u17 17) u53 53),(R u98 Z1937 98),Z2965⟩,⟨Z529,Z1230,Z2106,Z3339⟩,⟨Z653,Z1423,Z2276,Z3722⟩⟩,⟨⟨⟨Z174,Z3952,Z174,Z174⟩,Z814,(R Z1769 u33 33),(R Z2695 u114 114)⟩,⟨⟨Z385,Z4123,Z385,Z385⟩,(R u82 Z1108 82),Z1988,(R (R Z3093 u59 59) u64 64)⟩,⟨Z555,Z1274,(R u98 Z2152 98),Z3488⟩,⟨Z675,Z1446,Z2330,Z3774⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4019,(R u65 Z227 65),(R u65 Z227 65)⟩,(R Z940 u17 17),(R u34 Z1810 34),(R u63 (R u55 Z2823 55) 63)⟩,⟨⟨(R u1 Z411 1),Z4157,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1156,Z2031,(R u128 Z3214 128)⟩,⟨Z604,(R u82 Z1325 82),Z2211,Z3575⟩,⟨Z718,Z1500,Z2370,Z3861⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4053,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u18 Z981 18),(R (R Z1875 u33 33) u53 53),(R Z2908 u119 119)⟩,⟨Z455,Z1199,Z2060,(R u128 (R u127 Z3300 127) 128)⟩,⟨Z625,(R (R Z1390 u95 95) u123 123),Z2250,Z3620⟩,⟨(R (R Z775 u95 95) u111 111),Z1536,(R u128 Z2478 128),Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3934,(R u65 Z116 65),(R u65 Z116 65)⟩,Z795,(R u128 Z1651 128),(R (R Z2645 u119 119) u123 123)⟩,⟨⟨Z342,Z4105,Z342,Z342⟩,Z1063,(R u98 Z1948 98),Z2978⟩,⟨Z539,Z1235,(R Z2114 u97 97),Z3412⟩,⟨Z658,Z1428,(R (R Z2300 u47 47) u61 61),Z3737⟩⟩,⟨⟨⟨Z185,Z3960,Z185,Z185⟩,Z818,Z1780,Z2753⟩,⟨⟨Z395,Z4129,Z395,Z395⟩,(R u82 Z1119 82),(R Z2006 u111 111),(R u128 Z3110 128)⟩,⟨Z559,(R Z1285 u81 81),(R u98 Z2160 98),Z3496⟩,⟨Z702,(R (R Z1470 u31 31) u61 61),Z2339,Z3816⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4034,(R u65 Z237 65),(R u65 Z237 65)⟩,Z951,(R u98 Z1826 98),(R u55 Z2860 55)⟩,⟨⟨(R u1 Z423 1),(R (R Z4161 u53 53) u117 117),(R u1 Z423 1),(R u1 Z423 1)⟩,(R (R Z1177 u95 95) u119 119),Z2042,Z3222⟩,⟨Z610,(R u82 Z1332 82),(R (R Z2221 u111 111) u123 123),Z3585⟩,⟨Z722,Z1509,Z2378,Z3868⟩⟩,⟨⟨⟨Z308,Z4059,Z308,Z308⟩,(R u82 Z997 82),Z1893,(R (R Z2934 u59 59) u61 61)⟩,⟨Z497,Z1211,Z2067,Z3319⟩,⟨Z631,Z1395,Z2255,Z3639⟩,⟨Z779,Z1545,Z2488,Z3908⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3916,(R u65 Z28 65),(R u65 Z28 65)⟩,Z784,Z1552,(R u55 Z2595 55)⟩,⟨⟨Z328,Z4064,Z328,Z328⟩,(R u82 Z1008 82),(R u34 Z1910 34),Z2948⟩,⟨(R Z510 u66 66),Z1216,Z2093,Z3325⟩,⟨Z645,Z1403,Z2262,Z3661⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3939,(R u65 Z127 65),(R u65 Z127 65)⟩,Z807,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2664⟩,⟨⟨Z347,Z4112,Z347,Z347⟩,(R u18 Z1077 18),(R u55 Z1964 55),Z2998⟩,⟨Z545,Z1262,(R u34 Z2125 34),Z3439⟩,⟨Z665,Z1437,Z2320,Z3759⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3971,(R u1 Z205 1),(R u1 Z205 1)⟩,Z829,Z1792,Z2795⟩,⟨⟨Z401,Z4137,Z401,Z401⟩,(R u55 Z1133 55),Z2013,(R Z3121 u123 123)⟩,⟨Z588,(R u18 Z1297 18),(R (R Z2191 u47 47) u59 59),Z3525⟩,⟨Z709,Z1481,Z2357,Z3840⟩⟩,⟨⟨⟨Z275,Z4041,Z275,Z275⟩,Z963,(R u98 Z1837 98),(R u55 Z2869 55)⟩,⟨⟨(R u65 Z441 65),Z4167,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1184,Z2047,(R u128 (R u127 Z3293 127) 128)⟩,⟨Z615,(R (R Z1366 u31 31) u59 59),Z2229,Z3596⟩,⟨(R (R Z749 u31 31) u47 47),Z1527,(R (R Z2456 u47 47) u64 64),Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3923,(R u1 Z91 1),(R u1 Z91 1)⟩,Z788,(R (R Z1629 u31 31) u64 64),Z2623⟩,⟨⟨Z332,Z4073,Z332,Z332⟩,(R u82 Z1012 82),(R u34 Z1922 34),(R (R Z2961 u123 123) u125 125)⟩,⟨Z522,Z1224,Z2100,Z3333⟩,⟨Z650,Z1413,Z2269,Z3716⟩⟩,⟨⟨⟨Z139,Z3946,Z139,Z139⟩,Z811,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2680⟩,⟨⟨Z353,(R (R Z4119 u53 53) u117 117),Z353,Z353⟩,(R u18 Z1094 18),(R u55 Z1974 55),(R Z3017 u114 114)⟩,⟨Z550,Z1268,(R u98 Z2145 98),Z3463⟩,⟨Z669,Z1442,(R (R Z2326 u111 111) u125 125),Z3763⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3977,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z910 82),(R Z1798 u97 97),(R u63 (R u55 Z2811 55) 63)⟩,⟨⟨Z405,(R (R Z4153 u53 53) u117 117),Z405,Z405⟩,(R u55 Z1145 55),Z2021,(R (R Z3199 u61 61) u64 64)⟩,⟨Z598,(R u82 Z1319 82),(R (R Z2196 u47 47) u59 59),Z3560⟩,⟨Z715,(R (R Z1496 u95 95) u125 125),Z2363,Z3858⟩⟩,⟨⟨⟨Z287,Z4048,Z287,Z287⟩,(R Z969 u81 81),(R u98 Z1841 98),(R u128 Z2903 128)⟩,⟨(R u65 Z449 65),Z1192,Z2056,(R u128 (R u127 Z3297 127) 128)⟩,⟨Z620,Z1381,Z2235,Z3616⟩,⟨(R Z772 u111 111),Z1533,(R u128 Z2473 128),Z3896⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3929,(R u1 Z103 1),(R u1 Z103 1)⟩,Z792,(R u128 Z1647 128),(R (R Z2641 u119 119) u123 123)⟩,⟨⟨Z336,Z4077,Z336,Z336⟩,Z1051,(R u98 Z1938 98),Z2966⟩,⟨Z530,Z1232,Z2109,Z3341⟩,⟨Z654,Z1424,Z2283,Z3724⟩⟩,⟨⟨⟨Z175,(R (R Z3956 u53 53) u117 117),Z175,Z175⟩,Z815,Z1777,(R Z2696 u114 114)⟩,⟨⟨Z386,Z4124,Z386,Z386⟩,(R u82 Z1113 82),Z1991,(R (R Z3094 u59 59) u64 64)⟩,⟨Z556,Z1277,(R u98 Z2154 98),Z3489⟩,⟨Z694,Z1447,Z2331,Z3794⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4028,(R u65 Z231 65),(R u65 Z231 65)⟩,Z948,(R u34 Z1811 34),(R u63 (R u55 Z2824 55) 63)⟩,⟨⟨(R u1 Z414 1),(R (R Z4158 u53 53) u117 117),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1158,Z2039,(R u128 Z3215 128)⟩,⟨Z605,(R u82 Z1328 82),(R (R Z2217 u111 111) u123 123),Z3578⟩,⟨Z719,Z1503,Z2374,Z3863⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4054,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u18 Z983 18),Z1880,Z2912⟩,⟨(R Z484 u2 2),Z1200,Z2063,(R u128 Z3316 128)⟩,⟨Z627,(R (R Z1392 u95 95) u123 123),Z2252,Z3632⟩,⟨(R (R Z776 u95 95) u111 111),Z1538,(R u128 Z2480 128),Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),(R (R Z3935 u53 53) u117 117),(R u65 Z117 65),(R u65 Z117 65)⟩,Z796,(R u128 Z1652 128),(R (R Z2646 u119 119) u123 123)⟩,⟨⟨Z343,Z4108,Z343,Z343⟩,(R (R Z1071 u81 81) u117 117),(R u98 Z1949 98),(R Z2990 u50 50)⟩,⟨Z541,Z1248,(R Z2115 u97 97),Z3417⟩,⟨Z659,Z1429,(R (R Z2302 u47 47) u61 61),Z3739⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3964,(R Z190 u66 66),(R Z190 u66 66)⟩,Z820,Z1781,Z2767⟩,⟨⟨Z396,Z4131,Z396,Z396⟩,(R u82 Z1120 82),(R (R Z2008 u111 111) u119 119),(R u128 Z3114 128)⟩,⟨Z560,(R Z1286 u81 81),(R u98 Z2161 98),Z3498⟩,⟨Z703,(R (R Z1471 u31 31) u61 61),Z2341,Z3823⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4035,(R u65 Z238 65),(R u65 Z238 65)⟩,Z952,(R u98 Z1827 98),(R u55 Z2862 55)⟩,⟨⟨(R u1 Z424 1),Z4162,(R u1 Z424 1),(R u1 Z424 1)⟩,(R (R Z1179 u95 95) u119 119),Z2043,Z3223⟩,⟨Z611,Z1337,(R (R Z2222 u111 111) u123 123),Z3589⟩,⟨Z723,Z1510,Z2379,Z3873⟩⟩,⟨⟨⟨Z309,(R (R Z4060 u53 53) u117 117),Z309,Z309⟩,(R u82 Z998 82),(R (R Z1901 u97 97) u117 117),(R (R Z2935 u59 59) u61 61)⟩,⟨Z498,Z1212,Z2076,Z3320⟩,⟨Z632,Z1398,Z2256,Z3641⟩,⟨Z780,Z1548,(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3909⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
