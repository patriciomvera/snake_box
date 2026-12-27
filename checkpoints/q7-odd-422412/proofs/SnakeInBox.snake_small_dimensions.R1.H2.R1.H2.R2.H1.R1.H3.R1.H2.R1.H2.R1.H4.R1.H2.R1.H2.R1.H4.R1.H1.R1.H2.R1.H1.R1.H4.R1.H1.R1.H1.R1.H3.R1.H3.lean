import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s2421741 : Store4 := (node (node (node (node (node (lf 155655) (lf 35738221944865) (lf 3359083) (lf 155655)) (node (lf 100615582834835) (lf 14564368533) (lf 12482723870) (lf 100615582834835)) (node (lf 1876141) (lf 58830516477995) (lf 133053792796736) (lf 1876141)) (node (lf 4094074931) (lf 3490077) (lf 4094074931) (lf 4094074931))) (node (node (lf 13355835527) (lf 1630279) (lf 3219847) (lf 13355835527)) (node (lf 50029859659795) (lf 53332287348761) (lf 1335392) (lf 50029859659795)) (node (lf 11342766217) (lf 13724904574675183108148) (lf 16241279054) (lf 11342766217)) (node (lf 100617327796375) (lf 3522863) (lf 100617327796375) (lf 100617327796375))) (node (node (lf 25840603766799) (lf 5436448781) (lf 14630469648) (lf 25840603766799)) (node (lf 1288046537603203086) (lf 53332555817037) (lf 102266795671606) (lf 1288046537603203086)) (node (lf 11879686315) (lf 134155989614776) (lf 138553095848026) (lf 11879686315)) (node (lf 12953526453) (lf 3195205) (lf 12953526453) (lf 12953526453))) (node (node (lf 82814444134824463330082835) (lf 63228026200147) (lf 128653061865496) (lf 82814444134824463330082835)) (node (lf 10805805208) (lf 860261) (lf 119859250413626) (lf 10805805208)) (node (lf 62126769446957) (lf 1139544861982818492) (lf 917606) (lf 62126769446957)) (node (lf 68723839311917) (lf 3391835) (lf 68723839311917) (lf 68723839311917)))) (node (node (node (lf 1204359) (lf 106115490054320) (lf 3285391) (lf 1204359)) (node (lf 963853893275631750) (lf 1761367) (lf 14362001438) (lf 963853893275631750)) (node (lf 88858040197222780681601030) (lf 110016824868412175078228012) (lf 786499) (lf 88858040197222780681601030)) (node (lf 7852236853) (lf 3473695) (lf 7852236853) (lf 7852236853))) (node (node (lf 1138699) (lf 98531217821732469624815622) (lf 3506557) (lf 1138699)) (node (lf 102814874558603) (lf 14564384981) (lf 16241680498) (lf 102814874558603)) (node (lf 15637881001) (lf 16980549813) (lf 14362132566) (lf 15637881001)) (node (lf 100617260679318) (lf 3391803) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 43432789794823) (lf 1504246261309030414) (lf 16241278992) (lf 43432789794823)) (node (lf 53328528793629) (lf 68725987057749) (lf 12214599734) (lf 53328528793629)) (node (lf 1360113478899417102) (lf 2072795) (lf 917600) (lf 1360113478899417102)) (node (lf 1414163272303001642) (lf 3342661) (lf 1414163272303001642) (lf 1414163272303001642))) (node (node (lf 12013756563) (lf 133605092925651) (lf 10469228572) (lf 12013756563)) (node (lf 811043) (lf 2007269) (lf 128655343566906) (lf 811043)) (node (lf 106114751783081) (lf 3326211) (lf 133056611369066) (lf 106114751783081)) (node (lf 106115557187757) (lf 3318163) (lf 106115557187757) (lf 106115557187757)))) (node (node (node (lf 1335443) (lf 581699) (lf 3482023) (lf 1335443)) (node (lf 119307817394327) (lf 5839151175) (lf 835614) (lf 119307817394327)) (node (lf 783718705347707014) (lf 1657386792527724592) (lf 14362001486) (lf 783718705347707014)) (node (lf 16443154611) (lf 3195173) (lf 16443154611) (lf 16443154611))) (node (node (lf 9597722763) (lf 7047159881) (lf 10469212176) (lf 9597722763)) (node (lf 85837127663781805736230924) (lf 14564270233) (lf 117659421818926) (lf 85837127663781805736230924)) (node (lf 96218878664843) (lf 942135) (lf 138552827412566) (lf 96218878664843)) (node (lf 106115288719541) (lf 3350935) (lf 106115288719541) (lf 106115288719541))) (node (node (lf 44533509398541) (lf 62128917192783) (lf 10939990040) (lf 44533509398541)) (node (lf 53328528793617) (lf 139103053717661) (lf 128655075131446) (lf 53328528793617)) (node (lf 792729753094504590) (lf 1990843) (lf 1876070) (lf 792729753094504590)) (node (lf 12685107379) (lf 3457359) (lf 12685107379) (lf 12685107379))) (node (node (lf 29139004497941) (lf 1089990970819895442) (lf 10469769244) (lf 29139004497941)) (node (lf 368675) (lf 6912794663) (lf 12885540928) (lf 368675)) (node (lf 92487031301390908245950482) (lf 3547567) (lf 138554706460786) (lf 92487031301390908245950482)) (node (lf 106115557138589) (lf 3490145) (lf 106115557138589) (lf 106115557138589)))) (node (node (node (lf 2617434119) (lf 11953940565911115726914) (lf 3342709) (lf 2617434119)) (node (lf 50029859676187) (lf 118761685926038) (lf 16912449566) (lf 50029859676187)) (node (lf 3825606697) (lf 16443662515) (lf 1876046) (lf 3825606697)) (node (lf 1499191) (lf 3309863) (lf 1499191) (lf 1499191))) (node (node (lf 95118293049483) (lf 50033081294923) (lf 12482723856) (lf 95118293049483)) (node (lf 18144022454287) (lf 1558296054712582170) (lf 128654538260526) (lf 18144022454287)) (node (lf 1417261) (lf 16443449529) (lf 14630568026) (lf 1417261)) (node (lf 12953526455) (lf 3506497) (lf 12953526455) (lf 12953526455))) (node (node (lf 3422740499) (lf 62128917192777) (lf 119856968712216) (lf 3422740499)) (node (lf 53328528744465) (lf 1585320401323032608) (lf 105565599039546) (lf 53328528744465)) (node (lf 96218677297294) (lf 1711436585663037532) (lf 16242221170) (lf 96218677297294)) (node (lf 35738222026781) (lf 3178841) (lf 35738222026781) (lf 35738222026781))) (node (node (lf 17044108140563) (lf 7852433429) (lf 138548935098396) (lf 17044108140563)) (node (lf 1417385) (lf 13282128667113555558440) (lf 15369502784) (lf 1417385)) (node (lf 102816619585683) (lf 3522833) (lf 102816619585683) (lf 102816619585683)) (node (lf 139101174472861) (lf 3359079) (lf 139101174472861) (lf 139101174472861))))) (node (node (node (node (lf 286727) (lf 1441187618913452064) (lf 3391851) (lf 286727)) (node (lf 118209782161559) (lf 16443482325) (lf 12885426206) (lf 118209782161559)) (node (lf 1876149) (lf 1630362445917470794) (lf 138551351017536) (lf 1876149)) (node (lf 7852171315) (lf 3359007) (lf 7852171315) (lf 7852171315))) (node (node (lf 11208417415) (lf 56630151028807) (lf 3375485) (lf 11208417415)) (node (lf 32437673615371) (lf 53332287332377) (lf 835619) (lf 32437673615371)) (node (lf 15637749927) (lf 16980549875) (lf 16912449614) (lf 15637749927)) (node (lf 101167352135846) (lf 3162419) (lf 101167352135846) (lf 101167352135846))) (node (node (lf 43432789811215) (lf 7315628109) (lf 786448) (lf 43432789811215)) (node (lf 1318945) (lf 68725987057755) (lf 12214452278) (lf 1318945)) (node (lf 12684992683) (lf 15571026104) (lf 1876064) (lf 12684992683)) (node (lf 12953526441) (lf 3227973) (lf 12953526441) (lf 12953526441))) (node (node (lf 12013707411) (lf 63228026183699) (lf 10201464856) (lf 12013707411)) (node (lf 12886220952) (lf 893029) (lf 12483035194) (lf 12886220952)) (node (lf 62126769446953) (lf 3162371) (lf 16241279078) (lf 62126769446953)) (node (lf 68723839311901) (lf 3473755) (lf 68723839311901) (lf 68723839311901)))) (node (node (node (lf 1335431) (lf 106115490054304) (lf 3375473) (lf 1335431)) (node (lf 1253401) (lf 5973401683) (lf 14630469662) (lf 1253401)) (node (lf 88859811120682653817520134) (lf 139104127393965) (lf 835651) (lf 88859811120682653817520134)) (node (lf 12416622771) (lf 3490079) (lf 12416622771) (lf 12416622771))) (node (node (lf 1006739467) (lf 13423403142) (lf 3539325) (lf 1006739467)) (node (lf 120407060603019) (lf 14564384969) (lf 16912449571) (lf 120407060603019)) (node (lf 1400875) (lf 9298262528114529304756) (lf 128657222615126) (lf 1400875)) (node (lf 1515577) (lf 3506491) (lf 1515577) (lf 1515577))) (node (node (lf 43433863667727) (lf 1504245711217672206) (lf 16912449552) (lf 43433863667727)) (node (lf 18144022437905) (lf 53332555767837) (lf 12214640694) (lf 18144022437905)) (node (lf 1360113478899384334) (lf 2072763) (lf 16241279072) (lf 1360113478899384334)) (node (lf 1414163272303001626) (lf 3162439) (lf 1414163272303001626) (lf 1414163272303001626))) (node (node (lf 14161436819) (lf 133605361377491) (lf 10469621788) (lf 14161436819)) (node (lf 1368227) (lf 7047274595) (lf 12483166266) (lf 1368227)) (node (lf 97318457409704) (lf 3350935) (lf 138554169589866) (lf 97318457409704)) (node (lf 106115557187741) (lf 3375457) (lf 106115557187741) (lf 106115557187741)))) (node (node (node (lf 89070240874630) (lf 614467) (lf 3506545) (lf 89070240874630)) (node (lf 119307817394325) (lf 5839151127) (lf 15704342558) (lf 119307817394325)) (node (lf 3288670247) (lf 1657386792259289136) (lf 14630469710) (lf 3288670247)) (node (lf 12685090997) (lf 3309861) (lf 12685090997) (lf 12685090997))) (node (node (lf 10403045515) (lf 14564270279) (lf 245776) (lf 10403045515)) (node (lf 6936696433977169445004) (lf 51133398212635) (lf 119858445107246) (lf 6936696433977169445004)) (node (lf 102816082649227) (lf 843863) (lf 14630518874) (lf 102816082649227)) (node (lf 12416639157) (lf 3375425) (lf 12416639157) (lf 12416639157))) (node (node (lf 82209907429036952849072136) (lf 53331750412305) (lf 102264782405656) (lf 82209907429036952849072136)) (node (lf 53330676293663) (lf 139103053652125) (lf 12214730806) (lf 53330676293663)) (node (lf 96768768688294) (lf 1925339) (lf 15705350250) (lf 96768768688294)) (node (lf 846779546229620890) (lf 3490127) (lf 846779546229620890) (lf 846779546229620890))) (node (node (lf 954862087250813074) (lf 5973385299) (lf 10469818396) (lf 954862087250813074)) (node (lf 434211) (lf 13208337187768711561254) (lf 117660629778496) (lf 434211)) (node (lf 102816619602099) (lf 3383707) (lf 102816619602099) (lf 102816619602099)) (node (lf 139101174472885) (lf 3514795) (lf 139101174472885) (lf 139101174472885)))) (node (node (node (lf 4764917767) (lf 1745097) (lf 3252619) (lf 4764917767)) (node (lf 50029725442067) (lf 118761685827734) (lf 12886237248) (lf 50029725442067)) (node (lf 7046897705) (lf 134706483585203) (lf 835662) (lf 7046897705)) (node (lf 101717107957927) (lf 3359023) (lf 101717107957927) (lf 101717107957927))) (node (node (lf 112710479093899) (lf 58829979639883) (lf 12885426192) (lf 112710479093899)) (node (lf 1288047087694594070) (lf 1558295504352788506) (lf 11677859886) (lf 1288047087694594070)) (node (lf 4094009387) (lf 16376463576) (lf 128657491050586) (lf 4094009387)) (node (lf 12416639145) (lf 3522881) (lf 12416639145) (lf 12416639145))) (node (node (lf 3422773267) (lf 62128917192721) (lf 10201333784) (lf 3422773267)) (node (lf 53330676293657) (lf 1585320401054597152) (lf 12482797626) (lf 53330676293657)) (node (lf 1450033) (lf 1711436585663037500) (lf 16912449637) (lf 1450033)) (node (lf 68723839311931) (lf 3211609) (lf 68723839311931) (lf 68723839311931))) (node (node (lf 17044108140551) (lf 14564368595) (lf 1335326) (lf 17044108140551)) (node (lf 1482921) (lf 15638012073) (lf 12885737536) (lf 1482921)) (node (lf 133603213631667) (lf 3424531) (lf 133603213631667) (lf 133603213631667)) (node (lf 139100905906333) (lf 3178857) (lf 139100905906333) (lf 139100905906333))))) (node (node (node (node (lf 9518817198302440800262) (lf 1441187618913386528) (lf 3506539) (lf 9518817198302440800262)) (node (lf 118209782145171) (lf 14832803989) (lf 548894) (lf 118209782145171)) (node (lf 1026919682631073954) (lf 1630362445917470762) (lf 639043) (lf 1026919682631073954)) (node (lf 4094107701) (lf 3408159) (lf 4094107701) (lf 4094107701))) (node (node (lf 13355901063) (lf 56630687948871) (lf 3391869) (lf 13355901063)) (node (lf 50029859659787) (lf 53332287234073) (lf 1335398) (lf 50029859659787)) (node (lf 12416589993) (lf 16443662517) (lf 119861129461846) (lf 12416589993)) (node (lf 101167352135830) (lf 3326259) (lf 101167352135830) (lf 101167352135830))) (node (node (lf 43433863553039) (lf 1504246261309063238) (lf 835600) (lf 43433863553039)) (node (lf 18144022470681) (lf 53332555816989) (lf 117659958689846) (lf 18144022470681)) (node (lf 12685025453) (lf 2072819) (lf 835680) (lf 12685025453)) (node (lf 12953526425) (lf 3260741) (lf 12953526425) (lf 12953526425))) (node (node (lf 12013723795) (lf 102158438002440724053245970) (lf 133051108442136) (lf 12013723795)) (node (lf 319523) (lf 958565) (lf 15369453626) (lf 319523)) (node (lf 62126769446929) (lf 3187075) (lf 16912449638) (lf 62126769446929)) (node (lf 95509714816837451367415836) (lf 3490139) (lf 95509714816837451367415836) (lf 95509714816837451367415836)))) (node (node (node (lf 1204363) (lf 106115489988768) (lf 3408241) (lf 1204363)) (node (lf 48929945346057) (lf 5973401671) (lf 786462) (lf 48929945346057)) (node (lf 100617059377319) (lf 1657386792527921232) (lf 917571) (lf 100617059377319)) (node (lf 12685058227) (lf 3522847) (lf 12685058227) (lf 12685058227))) (node (node (lf 2885902347) (lf 1646665) (lf 3383707) (lf 2885902347)) (node (lf 85837127663781805736280084) (lf 14564384921) (lf 16912769148) (lf 85837127663781805736280084)) (node (lf 58827831894059) (lf 942183) (lf 14362214486) (lf 58827831894059)) (node (lf 35737953542169) (lf 3522875) (lf 35737953542169) (lf 35737953542169))) (node (node (lf 9597698182) (lf 53331750412365) (lf 85772107743256) (lf 9597698182)) (node (lf 53328528793625) (lf 68725987057741) (lf 15369420854) (lf 53328528793625)) (node (lf 1360112928808026126) (lf 1990891) (lf 16912449632) (lf 1360112928808026126)) (node (lf 1414163272302936090) (lf 3359055) (lf 1414163272302936090) (lf 1414163272302936090))) (node (node (lf 15944596496403) (lf 120410953375891) (lf 117658213859356) (lf 15944596496403)) (node (lf 1400995) (lf 7047274567) (lf 133053390143546) (lf 1400995)) (node (lf 1466419) (lf 3482023) (lf 16241279088) (lf 1466419)) (node (lf 139101174472891) (lf 3408225) (lf 139101174472891) (lf 139101174472891)))) (node (node (node (lf 1105927) (lf 680003) (lf 3539313) (lf 1105927)) (node (lf 7969822186296669536392) (lf 119311441748119) (lf 917534) (lf 7969822186296669536392)) (node (lf 3825541159) (lf 1990771) (lf 786510) (lf 3825541159)) (node (lf 16443187381) (lf 3326245) (lf 16443187381) (lf 16443187381))) (node (node (lf 11476787339) (lf 15638012103) (lf 1335312) (lf 11476787339)) (node (lf 8117414157133615939724) (lf 1558296054712647754) (lf 11677728814) (lf 8117414157133615939724)) (node (lf 129205167055019) (lf 843831) (lf 14630559834) (lf 129205167055019)) (node (lf 106115288719529) (lf 3408193) (lf 106115288719529) (lf 106115288719529))) (node (node (lf 1543675923) (lf 62127843434513) (lf 105563317338136) (lf 1543675923)) (node (lf 53328528777233) (lf 1585320401323098192) (lf 133053121708086) (lf 53328528777233)) (node (lf 96768768688270) (lf 1925307) (lf 1876080) (lf 96768768688270)) (node (lf 1548349) (lf 3539279) (lf 1548349) (lf 1548349))) (node (node (lf 954862087519248530) (lf 7852433491) (lf 10469900316) (lf 954862087519248530)) (node (lf 368681) (lf 1908841) (lf 119859653066816) (lf 368681)) (node (lf 100617462112403) (lf 3326221) (lf 100617462112403) (lf 100617462112403)) (node (lf 106115557073053) (lf 3539297) (lf 106115557073053) (lf 106115557073053)))) (node (node (node (lf 10134610055) (lf 1876181) (lf 3449251) (lf 10134610055)) (node (lf 50031738724379) (lf 118211594469526) (lf 1335374) (lf 50031738724379)) (node (lf 11879653543) (lf 16309182643) (lf 15704342606) (lf 11879653543)) (node (lf 101717107957911) (lf 3457327) (lf 101717107957911) (lf 101717107957911))) (node (node (lf 112711552966797) (lf 50033081278475) (lf 638992) (lf 112711552966797)) (node (lf 1288047087694594062) (lf 1810525) (lf 133052584837166) (lf 1288047087694594062)) (node (lf 4094042157) (lf 16376463544) (lf 14630649946) (lf 4094042157)) (node (lf 12416639129) (lf 3547567) (lf 12416639129) (lf 12416639129))) (node (node (lf 5570256915) (lf 1728595) (lf 15369175064) (lf 5570256915)) (node (lf 53330676293649) (lf 106994141352965631956762658) (lf 12482887738) (lf 53330676293649)) (node (lf 62126769446959) (lf 1711436585662906428) (lf 16913309820) (lf 62126769446959)) (node (lf 68723570860061) (lf 3277145) (lf 68723570860061) (lf 68723570860061))) (node (node (lf 47830836387863) (lf 16443416787) (lf 11677319198) (lf 47830836387863)) (node (lf 1876137) (lf 128108407095464) (lf 128655746220096) (lf 1876137)) (node (lf 8929061900174174208146) (lf 3162391) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 9298010295745849426076) (lf 3211625) (lf 9298010295745849426076) (lf 9298010295745849426076))))) (node (node (node (node (lf 1138823) (lf 1441187618644951072) (lf 3244397) (lf 1138823)) (node (lf 118209782145159) (lf 16443416725) (lf 639006) (lf 118209782145159)) (node (lf 1368103) (lf 68727060930667) (lf 14630469699) (lf 1368103)) (node (lf 7852204085) (lf 3440927) (lf 7852204085) (lf 7852204085))) (node (node (lf 13356032135) (lf 56630151012359) (lf 3416479) (lf 13356032135)) (node (lf 50031738740763) (lf 12691760790363645214744) (lf 16241279011) (lf 50031738740763)) (node (lf 15637815465) (lf 16980549845) (lf 14362083414) (lf 15637815465)) (node (lf 101167352037526) (lf 3359035) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 43432789794827) (lf 1504246261309063182) (lf 917520) (lf 43432789794827)) (node (lf 18144022470673) (lf 68725718605853) (lf 119858981978166) (lf 18144022470673)) (node (lf 1433647) (lf 2072811) (lf 15704342624) (lf 1433647)) (node (lf 1531963) (lf 3293509) (lf 1531963) (lf 1531963))) (node (node (lf 14161207443) (lf 120410953392339) (lf 138548666662936) (lf 14161207443)) (node (lf 417827) (lf 1908965) (lf 12483084346) (lf 417827)) (node (lf 106114751783085) (lf 3293443) (lf 15704391786) (lf 106114751783085)) (node (lf 106115557187765) (lf 3539291) (lf 106115557187765) (lf 106115557187765)))) (node (node (node (lf 1335435) (lf 106115221553312) (lf 3457393) (lf 1335435)) (node (lf 48932092846103) (lf 5973401623) (lf 1875998) (lf 48932092846103)) (node (lf 100617059360903) (lf 1657386792527921200) (lf 16241279043) (lf 100617059360903)) (node (lf 12148170901) (lf 3178789) (lf 12148170901) (lf 12148170901))) (node (node (lf 5033385995) (lf 5973352521) (lf 10200743952) (lf 5033385995)) (node (lf 85837127663781805736280076) (lf 14564368537) (lf 11677581358) (lf 85837127663781805736280076)) (node (lf 102816082665643) (lf 942167) (lf 133055269191766) (lf 102816082665643)) (node (lf 35737953443865) (lf 3326269) (lf 35737953443865) (lf 35737953443865))) (node (node (lf 44531361898509) (lf 53331750412361) (lf 10200793112) (lf 44531361898509)) (node (lf 35736342749201) (lf 68725987057693) (lf 12214648886) (lf 35736342749201)) (node (lf 97318524477583) (lf 1990875) (lf 835685) (lf 97318524477583)) (node (lf 1414162721943142426) (lf 3408207) (lf 1414162721943142426) (lf 1414162721943142426))) (node (node (lf 29138736029715) (lf 981902380739747986) (lf 119857237147676) (lf 29138736029715)) (node (lf 1466531) (lf 7047274535) (lf 138550948364346) (lf 1466531)) (node (lf 63225878437907) (lf 3514795) (lf 16912449648) (lf 63225878437907)) (node (lf 103916399665309) (lf 3473761) (lf 103916399665309) (lf 103916399665309)))) (node (node (node (lf 1543626759) (lf 811075) (lf 3309941) (lf 1543626759)) (node (lf 32437673631771) (lf 118761685926086) (lf 16241279006) (lf 32437673631771)) (node (lf 7046766631) (lf 7718330451) (lf 827470) (lf 7046766631)) (node (lf 16443220149) (lf 3211559) (lf 16443220149) (lf 16443220149))) (node (node (lf 9887797121270329483274) (lf 15638143177) (lf 12214255632) (lf 9887797121270329483274)) (node (lf 8117414155484147122316) (lf 1558296054712647706) (lf 11677777966) (lf 8117414155484147122316)) (node (lf 8633913990596238000266) (lf 712759) (lf 15369715802) (lf 8633913990596238000266)) (node (lf 106115288719513) (lf 3473729) (lf 106115288719513) (lf 106115288719513))) (node (node (lf 1812127763) (lf 62128917192781) (lf 10201186328) (lf 1812127763)) (node (lf 53330676293661) (lf 1585320401323098144) (lf 138550679928886) (lf 53330676293661)) (node (lf 96768768655502) (lf 1794235) (lf 16241279077) (lf 96768768655502)) (node (lf 35738222026797) (lf 3293523) (lf 35738222026797) (lf 35738222026797))) (node (node (lf 1237015) (lf 7852466261) (lf 133051376877596) (lf 1237015)) (node (lf 10773348927599370633250) (lf 62129454243913) (lf 12885688384) (lf 10773348927599370633250)) (node (lf 133602945179827) (lf 3457297) (lf 133602945179827) (lf 133602945179827)) (node (lf 139101174472877) (lf 3309923) (lf 139101174472877) (lf 139101174472877)))) (node (node (node (lf 11208351879) (lf 125358554317000) (lf 3187075) (lf 11208351879)) (node (lf 32437673615379) (lf 1777753) (lf 14630469667) (lf 32437673615379)) (node (lf 12416524455) (lf 2007157) (lf 917582) (lf 12416524455)) (node (lf 101717107859607) (lf 3506479) (lf 101717107859607) (lf 101717107859607))) (node (node (lf 1171471) (lf 7315529805) (lf 14362001424) (lf 1171471)) (node (lf 1288047087694561294) (lf 53332555817045) (lf 138550143057966) (lf 1288047087694561294)) (node (lf 7315365933) (lf 16376332472) (lf 133055537627226) (lf 7315365933)) (node (lf 106115288703129) (lf 3178821) (lf 106115288703129) (lf 106115288703129))) (node (node (lf 5570453523) (lf 50033618231379) (lf 10201382936) (lf 5570453523)) (node (lf 106113677893785) (lf 827491) (lf 117660227125306) (lf 106113677893785)) (node (lf 62125695688721) (lf 1711436585126035516) (lf 15704342630) (lf 62125695688721)) (node (lf 68723839311925) (lf 3359067) (lf 68723839311925) (lf 68723839311925))) (node (node (lf 84023517546404981246148614) (lf 16443449557) (lf 12214255646) (lf 84023517546404981246148614)) (node (lf 1482925) (lf 59930564976683) (lf 12885819456) (lf 1482925)) (node (lf 3825639475) (lf 3391773) (lf 3825639475) (lf 3825639475)) (node (lf 1581121) (lf 3342697) (lf 1581121) (lf 1581121))))))
set_option maxRecDepth 65536 in
private def p2421741 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15ce221815f0969 0xfe22bac2510489 0x10b41c143f9885a 0x2ec2bcc3b30aef) (w 0x15f62bc82048af7 0xee21ddc3710775 0x15fe1c5820706de 0xe6a2c0c0a709c5)) (q (w 0x34c16d439b885a 0x16162bb83ea8b07 0x10b41d34587817e 0x16260d581a4874f) (w 0xe322c5c42d0815 0x106c203438d86e2 0xc2610c83090786 0x102a09ac13502b1))) (q (q (w 0x57410343c38736 0xe742088388880f 0x96c06c82da8837 0x163e05380bc8b1b) (w 0x110a2c8c12d0291 0xe8a2c9c0d3019e 0x3dc0b8838f083e 0x165601381108747)) (q (w 0x2fa2cbc2ad0685 0xfb22bcc2050af2 0x108a2ccc425084e 0xfcc1f8437386e6) (w 0xf422cec3b90b37 0xfcc1e943d18822 0x161416c439f873e 0x109421383b487a7)))) (q (q (q (w 0xf7e21683de8b3f 0x109c1d445a187d6 0x4a2d1c3850753 0x1284009449b8936) (w 0x8641b583c88943 0xdb41ce45a5872a 0xe0e2c58382873b 0x5521d0c3710741)) (q (w 0x59c10645a78262 0x10962138424841b 0x4121b7c36f0715 0xefc10c438b8246) (w 0x157425681048b53 0x3dc1b58394895b 0xe56191833e86d7 0xd0c17483250715))) (q (q (w 0xfaa1c5c0eb067e 0xf322aec14b0736 0x10b41e6437386e6 0x9242d6c3eb0b57) (w 0x16c621383e08b5f 0x9242d9c3d10711 0x11dc0ec84ec8b6b 0x15fe2bf80be83b3)) (q (w 0x1d224ec49d0025 0x106c05f4075831e 0x7ec05b418f8296 0x3ac088441b85a6) (w 0x64418c817c8223 0xccc196852e8b6f 0xb9c174833c8a5f 0x16ee1b6840e8b73))))) (q (q (q (q (w 0x11c42a682c70a65 0x100621684008b7b 0xd8a216c59f0405 0x141c785bf883e) (w 0xd8c002438f81ee 0x1094206436386ca 0x5060a0813686cb 0xf321b8c3710759)) (q (w 0xdb41db43ad8b16 0x5140aa436d881e 0x109c20143cd8286 0xf0e1e181488807) (w 0xc42206c30706bd 0xc7c19d440f860e 0xd0c0ca832a8b17 0xbd42c541958676))) (q (q (w 0x170617a83428b17 0xcec19f812905f9 0x170e09383428253 0x47e0d2811f0221) (w 0x114400945c58352 0x142df83be88a3 0x5ec0d443bf8432 0x16962d280f68b7f)) (q (w 0x104a2e3c25b05b5 0x1f405d441387e6 0x172e21383848b93 0x8f611c823d077d) (w 0xc0a2e6c1e30405 0x29c05d45cf860e 0x174e06f820a8ba3 0x17441f0c5cb07c1)))) (q (q (q (w 0xb6a2e5c0a70572 0x2ea2eac0bd0b0a 0x31c22645d7812e 0xb0c15c45d9885e) (w 0xadc2d082d68bb7 0xfc620983f08bbb 0x104e17b82590619 0x16b616d85ad0489)) (q (w 0x4422efc2510619 0xf2410c45e1823a 0x167e2cf835e8793 0x2ea2f1c22b052d) (w 0xeec2e645858b0a 0x9414c45e587ea 0x179416b45e7852e 0xc341f882d48bcb))) (q (q (w 0x178e2f385e28bd3 0x8ac0138025034d 0x6940118110804b 0x168416c45e78346) (w 0x17b60da81a28bd7 0xd96186836506b1 0x73a2f7c3eb05b1 0x48c17e41cf814e)) (q (w 0x17ce05382b88be3 0xb6a1e3c3c70431 0xfcc1f245af8b5e 0x17d602180bc87cb) (w 0x16d602185b50179 0x1d22fbc1b9067d 0x3bc0be407580c6 0xcae174832a82fb)))))) (q (q (q (q (q (w 0xbf209bc0ed026d 0x3bc2db42fd85ce 0x50607681408b6f 0x8a22cac0eb0b29) (w 0xb8417c42298422 0xc86172832085f3 0x4220b8c0e702e1 0x854132410981ca)) (q (w 0x396072810a84cb 0x106a074c0e905b9 0x39c1d1403d807a 0x8f6109823c8217) (w 0x1216ec3670009 0xdec030400586d2 0xd9e1c880f680c3 0x86207bc39301ed))) (q (q (w 0xf1410c43698782 0xdee213837e8433 0xdda030c41d00c1 0xfcc1c043778822) (w 0xde61de837886ff 0xdf21c0c41f0795 0x10841b3437d883e 0xda6210836886cf)) (q (w 0xf5a10cc4090431 0xfa416e439187d2 0xe4e1f483c685bb 0xe921bac3b106e9) (w 0xec41d743a38762 0x161d88004874b 0x4a075c0eb0025 0x3bc00940ed81da)))) (q (q (q (w 0xebe23d801281df 0x4a1d8c4a50025 0x10d400943bd8952 0x2e00581048027) (w 0x412007c00f0209 0x85c07440118022 0x16c41e740e985be 0x3c00580ee820b)) (q (w 0x2403385c4842f 0xf161b683108783 0xdaa1e3c5b30179 0x16ec18841e183c2) (w 0x9be033826e8797 0x91a1e2c3c50409 0x5b42c443c7878e 0x8f6131823c879f))) (q (q (w 0x9121ebc1050569 0xc1c11d835906e6 0xfa61f082b686e7 0xeb618683ad0489) (w 0x5aa1f9c0770535 0x1026107820b028a 0xa62208c3070619 0xdb4189441b84ba)) (q (w 0xb1c15b441d840e 0x1ac1e0441f8132 0x10860db85d28783 0xb4616882d3043d) (w 0xa5a169c0db0405 0x109e15a822104ba 0xa6c14b806704e1 0x9941c883f680cf))))) (q (q (q (q (w 0xad4181805d01d2 0x108c1ef84010bb6 0xdac1ff405d86b2 0x9962ce82d681d3) (w 0x2ea03ac0750129 0x5ec0d1409587a6 0xe461f480ba8607 0x8220cac2350329)) (q (w 0x16641af43e98372 0xfde16781dd05b2 0x6a40d3818b02f9 0xaac154821e8317) (w 0xffe19684b68553 0xabe15882af043d 0x12f2158c1c5041d 0xcac19f43ff87fe))) (q (q (w 0x11ee0e28342886b 0x1296029808d017d 0x812254c1db0405 0x6cc19e458983b6) (w 0x8842ba459d8652 0x162c18645c5852e 0x10941f785bb06b2 0x10042e7458b87da)) (q (w 0x8f6130823c8bb7 0xd72130c34d07fd 0xc1c2f4442d885a 0x176c1f545e984a2) (w 0x9442f482d505d6 0x12e411d84b70976 0x12d425f82c3053e 0xd141ff44b784c2)))) (q (q (q (w 0x15d414882b48bb7 0xb541f585ab07be 0x176c25b429184a2 0xae405c847c896f) (w 0x102c2d583df048e 0xc1c2c5830d05b2 0x2e6161823b04a2 0x11f617a84b90976)) (q (w 0x1741ef82730569 0xd6417682d50846 0xc1c05c83730b16 0xa24161823b04a2) (w 0xc5419d831f0976 0x12fc23e84b907fe 0xa2c1eb857480bb 0x12c425d8291051a))) (q (q (w 0x8ec25f82c300ba 0xffc25b83450972 0xffa02ec261096a 0x17602e84b3069e) (w 0x178a05cc59b0809 0x1042130c297046a 0x7a4104427384a2 0xa360bd85e683d3)) (q (w 0x4a2148c12705f9 0xc42094c21b064e 0x58c1b542d587e2 0x5fc085432782c2) (w 0xdce0dc820a8677 0xf5e1c984170641 0xd7c1ac818904ee 0x9de1f883128313))))))) (q (q (q (q (q (q (w 0x12ba1acc25b0b8e 0x9fc195405d80ba 0x171a208c33d07ff 0x5aa16ac25b05aa) (w 0xc4a20bc0fb01fe 0xb3c2f2447d85ea 0x12ce0958154895f 0x103a25ac59f0b11)) (q (w 0x5040ac436d86da 0x9ec137414182ae 0x12de04c80bc84df 0xf0e207812d0785) (w 0x8aa25cc06501dd 0xa7414c82338466 0xe3a136c26d0977 0xdb42c4413b8276))) (q (q (w 0x3ac0ac438f82ca 0x8411944bf81da 0x2b2010c29d0532 0x10ca036c09b00da) (w 0x10f204dc0450096 0x26e04d84870082 0x8ce26183350a35 0x15122c5c2550625)) (q (w 0x10ea2cfc4c9066a 0x10ee27b848301a2 0x133626683350aa1 0x176e19983350989) (w 0x176c2948337099d 0x11fc19a84908bb7 0x159419a84d68bc7 0x17a612882468bcb)))) (q (q (q (w 0xef22fcc3330a4d 0x17ee2ac800f0016 0x17f60b481670015 0x17fe0b481670bf5) (w 0x18060b48167042d 0x54a301c143026d 0x3c00580ed01d6 0x4424d40ed8022)) (q (w 0x126e27c800b001e 0x1816129825b0a3d 0x11e616182c508f1 0x91a122c23b0489) (w 0x43c0d446078476 0x11bc16785408c13 0x83a23cc5bd08f2 0x8c0ab45bd8386))) (q (q (w 0x8dc2f84023803a 0xd0a305c33d067e 0xcac13f821b0be2 0x94416c427f8c16) (w 0x55c01a81368c1b 0x4de0f68208806b 0xc120abc23b0571 0xb0c2454305825a)) (q (w 0x18460dc81e88c1f 0xb4616881fb06c1 0x5f2309c1b90685 0x64418d861580d6) (w 0x186611d856a8c2f 0x69230dc1910345 0x7dc104461d8c2e 0x1940be41f782ce))))) (q (q (q (q (w 0x68a30fc1a70346 0xd0a310c61f03a2 0x1232311c297046a 0x3762c9843301ba) (w 0x164e26982510985 0x17c2137c29504dd 0x37421d429585ce 0x85e008821681bb)) (q (w 0x188a21dc0870c11 0x87409445f18556 0x87617283d68253 0xb42172c5b90c15) (w 0x7401042d18202 0xf5e087818a8043 0x1692301c60302a1 0x6c410445a5827e))) (q (q (w 0x182e12e84ba8c13 0x188e0be80090221 0x1032312c22b0535 0x69a1f6c3ed084a) (w 0x3a417c462785ca 0x110c12a851481d3 0x3c00884be8c53 0x12fe0b381690bfa)) (q (w 0xc0a315c0830349 0x85a316c28d023a 0x44075462f82e6 0x59c0f44631801e) (w 0x18ce13e832a83d3 0x822261c0430985 0x183231ac1c302d2 0x1ec00243ed87da)))) (q (q (q (w 0x18e62dd83128c6f 0x74a06ac0d50865 0x10ca0e9c1ef02e6 0x8dc17e40d981b2) (w 0xa4231dc33f03df 0x740d34291846e 0x5cc195401d803e 0x2a40e9401f82f6)) (q (w 0xcae0af843283a7 0x122231ec0850349 0x1044309463f8666 0x190e19684908c83) (w 0x114206ac0d508d1 0x2c22e800f0022 0xbb42c5445188ba 0x29c1c485b50b76))) (q (q (w 0x95602182550b1e 0x44007800b0939 0xc8c19e445d8a32 0x145411d8532893b) (w 0x16d611d85ca8a33 0x158a022c0450a41 0x33422145cb866a 0x442fd46458196)) (q (w 0x191e0ae82048bf7 0xccc26480870a4d 0x45c17c4649866a 0x6e40d1411785de) (w 0xc841d184188c97 0x157a0b8c18302e2 0x92412382250476 0x77e0ef81e08307)))))) (q (q (q (q (q (w 0x78616682c90791 0x964186823105b5 0x131419a8528861b 0xe8e29785288643) (w 0x782184c2430611 0x28c1b14419800a 0xd7c17f82b8898b 0x73401f84b285ff)) (q (w 0x6fc2e944b3817a 0xdc425941bf83e2 0x168c06044b3871a 0xc940e0833e8183) (w 0x5c11783be8b47 0x904015827900aa 0x2ec16b82d906ba 0x108c05780ad017a))) (q (q (w 0xe9c1bf836f0b36 0x25c16781cb0756 0xb0c04a401783ba 0x27c262402b814e) (w 0x109417f81cc80ab 0xed41d383df012b 0xd3429540ad8766 0x2b605382c3015a)) (q (w 0xf9c057c23b0be5 0x29c1a684b30a56 0x2b42c4815b09be 0x137c29881db0586) (w 0x2b6288852701a6 0x2b4117c34f0a49 0x906306852c815b 0x9e61b483db054d)))) (q (q (q (w 0x5c2056c0ad0911 0xadc1ae827500be 0xea42d884250396 0xb0c053858f070a) (w 0x12c4288804b045e 0x66424480d3015a 0x137c29881db0a4e 0xcea02fc3150642)) (q (w 0x16e0e681c900b6 0x17e279805f0745 0x2b6172819104fd 0x7261ca82910939) (w 0x8be29483450a5d 0x9d62ce83290c75 0x68a02fc22f00bd 0x163a0c6c18d0326))) (q (q (w 0x43430f41938096 0xa462c382da845f 0x161217fc251088d 0xa4e2ee82d70526) (w 0xa4c145828f0721 0xa3e05681a68517 0xccc149c32f0ac5 0x181417f843c8677)) (q (w 0xa0e141801e85ff 0x144a1bfc295034d 0x15642fd439184a6 0xefe1e583888747) (w 0x177a1e5c0eb0345 0x18321edc60d07e2 0x110213bc25104ee 0x12621f3c44b0586))))) (q (q (q (q (w 0x26429e43f18c1e 0x29c145409988ea 0x108e19985648517 0xf2a21ec0a70981) (w 0xcb426743cb81de 0x12c600f833e893b 0x152c259c32d0a89 0xae411e82b6898b)) (q (w 0x1474183851e847b 0x11f6205847c8573 0xa4e29782930a51 0x13ce2b582c30a75) (w 0x13ea294c3250679 0x4b40e7452f865a 0x1276198849c839f 0x158e24e85cb09a9))) (q (q (w 0x12de16283d3096d 0x161606480d10861 0x159a195c32b0929 0x18aa2c3c4eb025a) (w 0x35203ac08300ea 0xcb42af40d58b0a 0x11c22c4c5690b0b 0x24423d40c7818e)) (q (w 0x824093811d034e 0x33422a44718416 0x36c227445581a6 0x334217447b81a6) (w 0x324226459d81a2 0x25c2ea45cb819a 0x115c229804b04a2 0x1482226c44d08c6)))) (q (q (q (w 0x12922eac51b065a 0x113a1bcc38d06f2 0x12962ce80d981b2 0x47409383030c81) (w 0x14e22cec1b501f6 0x14c22eec5250666 0x63430f44238846 0x2d414280728bf7)) (q (w 0x16e410b40b38166 0x26c17f8290850b 0xa8403e80cd0523 0xa7401384ba80fb) (w 0x57c1e14027834e 0x9021e1c04104b6 0xb0c0c9857707d6 0x149429884df0a22))) (q (q (w 0xcf415582fc8483 0xa42302c1b90bee 0x1dc309860f853e 0x185c2f8802705fa) (w 0x51c0dc85e70c0a 0x33403e834f0482 0x17b4307838a8c77 0xe2e03b81b501f2)) (q (w 0x9be30b826f0bed 0x17c4115860f052d 0x1dc043838b04de 0x185c19e426f836a) (w 0x6940d380270246 0x18ec0da826f0717 0xd3c03e80cd0482 0x7c4304407d86a2)))))))) (q (q (q (q (q (q (q (w 0x3fc204816b01c2 0x6e40a385e682d7 0x6e40a3816a8483 0x22c120806502fa) (w 0x16e4056416b80fa 0x694120c1a7015b 0x94c224426f8372 0x5ac13745ed8a42)) (q (w 0x3f413f416b80fa 0x6d403e80fb0c3e 0x1dc148416b82d6 0x16e414785e684df) (w 0x8dc21a428f8372 0x5cc32082fd0436 0x1582148c1b90bce 0x17c62b68435865a))) (q (q (w 0xa420f5c1eb01c1 0x183e0b5807d028e 0x167413f86210411 0x183c0da80fd01f6) (w 0xd1403ec07d02d6 0xc8e19182e482d7 0x179c302819102f9 0x9bc1c580270782)) (q (w 0x9be14981b9028e 0x4442f3800902f9 0xcfc194861f0246 0xa7c0dc81118c26) (w 0x1f4066814704de 0x1f603e834b02d6 0x26c18982ed0491 0x124424a84870656)))) (q (q (q (w 0x1f4243849504a2 0xfac1f785ab0b76 0x125412882db02d7 0x22c06c807d090e) (w 0x5ac306426f80fa 0x5ae03e8487092a 0x984196826b092d 0x184c0b583f10922)) (q (w 0x9bc14f82a10912 0x1f404580d900fa 0x5ae196849681b3 0x36403e8491068a) (w 0x44075864a80fb 0x3c10b800b01b3 0x1572135c1bf03ea 0x9be02085c702be))) (q (q (w 0x9ae2dc826b0ba5 0xa8620b819707d1 0xcae29883c309bd 0x118c23083c3085d) (w 0x14b21c5c45308ce 0xcae295843f0656 0x34413782ef06b1 0xbc4124435982be)) (q (w 0x102c1d085ab0296 0x57c2c583c1882a 0xa7c30982f508ae 0x104231825b06b2) (w 0xd6603e842f08be 0x37c13581270561 0x16e413f861e824f 0x102404885f68563))))) (q (q (q (q (w 0xac407d82a1051e 0xa3e0a38359069a 0x1d21acc083004d 0xa640d382690242) (w 0x188c30f40758106 0xa3c1c541218bce 0xf0c222426980fa 0x158427385650abe)) (q (w 0xcae199832a8717 0x4741c581a70106 0xa3c13580df041e 0x5c23940df84d2) (w 0x1594251850b0a9e 0x185c19f401789ce 0x9ae2f382ad06b2 0x5c134828f0656))) (q (q (w 0x3540a385e702da 0x244309401781be 0x3e40fe8470851f 0x37c134801701f6) (w 0x49c2cb863e802f 0x5c248807d089e 0xab403a826a81bf 0x51c06f84910c7e)) (q (w 0x5ac00b807d089e 0x5e0dc80170922 0x11f43094075868a 0x9bc0a5829f0736) (w 0x96c020861f020e 0x56c217841700ea 0x51c10582090186 0x7e42108463089e)))) (q (q (q (w 0x37e0dc807d002e 0x5c1ca829f0899 0x37c03e844f0b96 0x1194196845e81bf) (w 0x37e0dc807d01be 0x49e2eb85d108dd 0x6dc14982ad0221 0x51c00b80df00ea)) (q (w 0xd441968464802f 0x1d600b807d08be 0x694091828f041d 0x5ec181828d0c5a) (w 0x5c03a81b7028e 0x69c041829280fb 0x16e414880fb04fe 0x1f400b81b7028e))) (q (q (w 0x5e00b834b00ea 0x11b203ac40d0a79 0x112203ec4730666 0xb840744045808a) (w 0x3a6171830881bf 0xde2088c5b904fd 0x35c25741238196 0x32606484b681af)) (q (w 0x9e0d28615004d 0x10c20a3c3070a8d 0x176422740cb8196 0x5ac06280ca82d7) (w 0x2c00780d8818b 0x79c2ce80cb850a 0x3660a281b90b72 0x3ba0b5c2250a71)))))) (q (q (q (q (q (w 0x31c24640ef82f2 0x832063c0d50886 0x8841f940d583ea 0x7e607d822e836f) (w 0x7d60fa81670411 0x7f60ee80970395 0x392106c29f0835 0xd9c08583970002)) (q (w 0xb8c182400181ce 0x604089800105be 0x73c0e6814d027a 0x100c1ce812d0b22) (w 0x29c1c283890752 0x3960da81f88003 0x54a073c1f30c11 0x16840ab4035806a))) (q (q (w 0x27604e82c50c1a 0x602580010325 0x120a089c1790c79 0x16fa096c45508f6) (w 0x62a08fc17b023e 0x912035c1a900d6 0xa1c05b4105820a 0x86c13d8624827b)) (q (w 0x11020c0c4bb04e2 0x34c27c418b8722 0xf3c0e541b5891e 0x73e1dc83ab0406) (w 0x7ce25f85a7001d 0x55a112c08504d9 0x1d429d4105820a 0xf7c213824480eb)))) (q (q (q (w 0x12320abc23b0b56 0x8be252845b0c8a 0x9a626883350abd 0x17ba082c0a70209) (w 0x164085415782ae 0x1dc1f281ce80b3 0x13d40ed80748217 0x14f4057849480eb)) (q (w 0x94c1e985f4815f 0x9ae19a84c684a7 0x16f2136c1bd0c55 0x17ca137c1c30b86) (w 0x152213dc0d30bd6 0x15cc12a4147828e 0x9ac29c42558886 0x2be057856684d7))) (q (q (w 0x159a13fc23b0b9d 0x804207428784a2 0x10042cd840b0c1a 0xa1a100c251080a) (w 0x92e12582490476 0xa1e27383350981 0xa12092c1250391 0x774273428582ee)) (q (w 0x60c295428d88e6 0x18742fb41838476 0x10c05f428f8372 0xb7e0cc85628523) (w 0x15c2170c38d0521 0x6dc12442e38696 0xc0e0b28448836f 0xf22182c2c30a7d))))) (q (q (q (q (w 0xcfa184c2a3054a 0x5c2195c1b30c36 0xe7c124417184be 0x173417181d884bf) (w 0x1402171c4770406 0xb7c26a801702ba 0x90c18843598a96 0x95c1f5840b05b2)) (q (w 0x6402b807e8487 0xd9e05f814b017a 0xe6c1b380410891 0xdf410c82430aee) (w 0x22c15383d907ba 0x34c19d850f0aae 0xb7c26a80170a02 0xc3a045c54b092e))) (q (q (w 0x6bc07b813f0b82 0x191c1c981ab035a 0xecc2058243080e 0x1404253850f0aae) (w 0x152c16f84d5002e 0x45c12b863881ef 0x81c1fd85a9076e 0x1ec047802d06c6)) (q (w 0x52c05e814900f2 0x15dc1cd8045017e 0x155c045846501ee 0x34c14f84a70a1e) (w 0xb7c26a80170a02 0xe8a022c54b092e 0xdac2b883290272 0x6b40d781df067e)))) (q (q (q (w 0x155c10382050356 0xb0416c408b894e 0x1142b640f7849a 0x112412d8052808b) (w 0x11941db808d06ee 0x6ac0de82070afe 0x152c06982df09aa 0x90c2d2831080a7)) (q (w 0x15dc0d681af0b76 0x2fc2bf85790712 0x170420e408d81a6 0x143c2ab808d011e) (w 0x152c069829f094e 0x14e24b856d00a6 0x14c046c25b0891 0x1482029c56d0a96))) (q (q (w 0x15c03f801b0492 0x15dc2d580bf017a 0xdf410c82570486 0x14c15383d907ba) (w 0xb7c287855701a6 0x15b419d84970a96 0x6440fb83a28037 0x9b40d38053815a)) (q (w 0x152c00b805d0106 0x1fe16f84d50372 0x1740d380530349 0x13540dc854b002e) (w 0x234189405385be 0x1dc05f83890b76 0x1fc23280cd00a6 0x184c17a85f70a96))))))) (q (q (q (q (q (q (w 0xa4c16f84d50a02 0x148417083f480ff 0x152c06684490b1a 0xa7c14982ad08ca) (w 0xcf40298077092e 0x6e414982ab05fa 0x23616f84d50a02 0x7dc09b81f90745)) (q (w 0xb7c26a801700ba 0x18cc13041178a96 0x17404285ff022e 0x17dc0dc854b002e) (w 0x45e16f84d50c26 0x1740d3810d00a5 0x13540dc854b002e 0x13542fb811705be))) (q (q (w 0x10c290405385be 0xfa40ad844900fe 0x125c02980fb032e 0xb7c26a85010bee) (w 0x2440f540538526 0x16f40fc8635034e 0x14c046810d02d2 0x140400b805d0372)) (q (w 0x15b42a582df09aa 0x1fe04283bc80a7 0x14c0b280430035 0xa44224408d892e) (w 0x9442c183f5071a 0x1dc24b85210ada 0x14c0ff8083025a 0x152c16f84d50526)))) (q (q (q (w 0x2360468448822f 0x148408b82a50546 0xa4c2a5808308ca 0x45e2b682df09aa) (w 0x4b60be819105c9 0x3414983570301 0x43c0d2800d025a 0xb7c26a8117034e)) (q (w 0x6940ba8026825b 0x43c09680eb0226 0x13541498117034e 0x21c03f402785be) (w 0xaa414c407f8526 0x6740cd806b0ab2 0xa4c16f84d5004e 0x72c04b849680d7))) (q (q (w 0x76416983b3074e 0x18c035803d08ee 0x152c0b6817d00d2 0x6cc1d181ab00a6) (w 0x9c0de84650376 0xf627682df09aa 0xb7c26a807f0351 0xeec181808a80c7)) (q (w 0x16b416083d50612 0x94411d8157048a 0x155c14d82210a42 0x6f423280db0a1e) (w 0x15a42b680530a96 0xa4c1a4853f068e 0x135401381bb033e 0xaf4132406985be))))) (q (q (q (q (w 0xce4168836105c6 0x6ac034829f0556 0x36c0dd81b30746 0x152c01381bd08ca) (w 0xb7c26a829300a6 0xc2c154806880d7 0x6cc1d1829300d6 0xb7c26a80270376)) (q (w 0xf601e80630ab2 0x8942b6809d0a7d 0x152c16f84d50a42 0x36c1a385690526) (w 0x6cc1d181fb08ee 0x13540de84650376 0x14c2a5802705be 0xf4276810f01d6))) (q (q (w 0x50c0a982df09aa 0x6cc1d1803d028a 0xb7c26a80270376 0x2cc23b403d8696) (w 0xc42f680e30192 0x14c0ff854b007e 0x135401381bd0366 0x1a624b800d05be)) (q (w 0xa7c14c812904e1 0xee412d859b05b6 0x67c103856d0892 0x5540ac829302b6) (w 0x6f423280db0356 0x152c16f84d5004e 0x1a2035c34900a6 0xd2429f806b0066)))) (q (q (q (w 0xe8c01e8131001a 0x135401381bb0366 0xa94046403d85be 0x94430682db0596) (w 0x152c23280db0a42 0x166c2b6847700a6 0x7540fd82d30772 0x6cc1d181ab007a)) (q (w 0x9c0de84650376 0x14c2a582df09aa 0x144027801a807b 0xdd403880b1006e) (w 0xb6411f8309043a 0xdec212859b06be 0xa8c21683b50772 0x35c16785cd054a))) (q (q (w 0x36c287855703c6 0x152a00dc0530a96 0x51405b40378bda 0x67c133815100e6) (w 0x4c4006829b052e 0x65201cc0ab0072 0x14fc01c822b0436 0xb6414f82bd0586)) (q (w 0x152c06d855905b6 0x6c23b800700a6 0xf42b880290526 0x6ac0de84650272) (w 0x9c0dd81b30746 0x6e01b82df09aa 0xde103815b02a9 0x6ac00d83f50776)))))) (q (q (q (q (q (w 0x152c0de846501b6 0x6cc1d1813100a6 0xb7c26a80270376 0x11dc0ea80b28037) (w 0x119406d85cd0406 0x106201cc0530a96 0xb6403c807b054a 0x15dc2cd829105b6)) (q (w 0x125c01c83b30772 0x112407185210bda 0xa400d80330062 0x129c2878557001a) (w 0x36c0d981ab03fe 0x135401381bd08ca 0x15c4029854b05be 0x1e4002401b807a))) (q (q (w 0xbc15281e10053 0xb6c16c80bd017e 0x14842f68497048e 0x129c2878557002a) (w 0xfc029854b01b6 0x166c1d985ab0aee 0x5942b640158772 0x119400a804c805f)) (q (w 0xb7c26a8027037a 0x5600d803d0ae2 0x54103802f0891 0x6f423280db0356) (w 0x152c16f84d5004e 0x17b41b6401580a6 0x15a40ad82070ada 0x6ac097813502aa)))) (q (q (q (w 0x36c0dd81b30746 0x152c01381bd08ca 0x5401e857100a6 0xbe16f84d5021e) (w 0x9c0d9817d00c5 0xb7c26a83bd021e 0x6e00d83bd005e 0x148411283050c19)) (q (w 0x242a582df09aa 0x6f423280db0526 0x15c4029854b004e 0xb7c26a801b007a) (w 0x15b401b83b90b36 0x6f423280db0356 0x152c16f84d5004e 0x14fa00ac01500a6))) (q (q (w 0xa4c24b80a7044a 0x12a41d983a7039a 0x4ac09784ed03b6 0x15c400d8009002a) (w 0x6cc1d181ab007a 0x6f423280db0376 0x152c16f84d5004e 0x34c24b401580a6)) (q (w 0xa9415180448037 0x9e00a84bd0a96 0xb400c81150275 0x2f40a5814900ae) (w 0x6141c683a1017e 0xb608d80de8033 0xeec10380190409 0xd0c11a837e8033))))) (q (q (q (q (w 0xbe15681bd0536 0x12c00c83f505b5 0x143c2ab8497004e 0x12f41ac8053094e) (w 0x15b42a5852104a2 0x45c149802f08ca 0x6c16f84d5002a 0x16ba00ac54b00a6)) (q (w 0x16ec139401984a2 0xa7c17a82d707de 0x9fa00dc33f067a 0xf8415d40278172) (w 0x91c2d985f4805f 0xce0c182468063 0x124a01bc2c305ad 0x123424a848b013a))) (q (q (w 0xe623484870902 0xb6201ec1c10a51 0x94416d404584b6 0x13e11d82ba809b) (w 0xc2028c0d108fd 0x16c404a40318086 0x7742c783850752 0xd341a8856709d6)) (q (w 0xbfc11d803080a7 0x15e22385670a3e 0x80a031c3510be1 0x10441a140698af6) (w 0x14f405384ea80d7 0x1fe22a84f680e3 0x6e41b980d9041d 0x7f404b80c08117)))) (q (q (q (w 0x2561968014811b 0xac419e80fb03dd 0x96c1df80bc812f 0x15f42fa40418082) (w 0x8dc258409d82ca 0x5ec03582fd0436 0x5ec14940ab82e6 0x1262058c0ef010e)) (q (w 0x124c243849504e6 0xaa415780888167 0xa0c09e801e8113 0x30c10580dc803f) (w 0x6c2b240b9833a 0x131404a85890be2 0xaf4141801b8baa 0x5ec1a5819d0172))) (q (q (w 0x24c14080728183 0x7c05b80b5067e 0xa4a00fc17302f2 0xcfc13e8073852e) (w 0x7c01d8089043e 0x3042dc81790152 0x2c400382fb0456 0x5cc0bd834b00d6)) (q (w 0xffc039401f833a 0xd5c23c801b0c66 0x1c17d822b003e 0x67403580b90162) (w 0x2ac0bd834b02e6 0x7441aa834b033a 0x7e0da85428037 0x5ec10b81bb0481))))))))) (q (q (q (q (q (q (q (w 0x187a01dc01b02e6 0xa2a035c11d024a 0x5c41ae40738586 0xb1c03681fd083e) (w 0xa240e3807d051a 0xdec199832f066e 0xe1421285b10752 0x22a036c0a70b92)) (q (w 0x18ba03ec37303da 0x69c0d281e9021a 0x12ec19985108113 0x189c08786170a36) (w 0x22e0dc81a7034a 0x54401f808d090d 0x23603b816d0342 0xe341a78127090d))) (q (q (w 0xb9418f835b0856 0xd3415c808d0c96 0x11ac06181d50286 0x83c10482b10a46) (w 0x3fc0b381f703ea 0x137404580770372 0x11741928094811b 0x6e408682e50a36)) (q (w 0x7bc19e408d811a 0x1804049c32b0322 0x1940dc85b902d2 0xd3c28940a98c96) (w 0x121c28a82ff0056 0xd1406184dd0a46 0x2a410782090bf6 0x22c03b81b9011a)))) (q (q (q (w 0x3b408680348117 0x15bc1638052806b 0x125429e809908ea 0x63c2464053869e) (w 0x1452046c5490ae6 0x22c04cc05d002e 0x7dc13a845c8117 0x8dc14a40a98372)) (q (w 0x5dc2d1803d0c96 0x6c40c6820a807b 0x7b431a80a88163 0x1752054c0990116) (w 0x4340878631007a 0x2640f4803b0346 0x22c05481b90b72 0x6e00d81a68077))) (q (q (w 0x68a045c1b90c96 0x5742c3401b8036 0x2a606882528133 0x9d2020c15f0081) (w 0x5ac29240b58366 0x1aa019c0330492 0x32a035c0fb0372 0x39205bc1b90b72)) (q (w 0x6e40fb80b7068a 0x6e41a2861e8173 0x79c05b40c18116 0x482065c61107d2) (w 0x1ac05a80b703ee 0x1312035c1b90392 0x17406080170646 0x4dc05c81b901ce))))) (q (q (q (q (w 0xd2c03581b901ce 0x2d614e85f880d7 0x179c2ca831b0342 0x151407f80f90222) (w 0xb94035805d002e 0xa1405640b98372 0x30603581b90bce 0xd44061825509c5)) (q (w 0x474088820f091a 0xec05c80c101f6 0x5c2a285490372 0x44205cc06b00ba) (w 0x6e403580fb069e 0x2ac30b80b48183 0x3042f385950342 0x6e417280b90a66))) (q (q (w 0x1ac02e80170a8a 0x69c32484b88157 0x6e42a280ab0c96 0xcaa055c05d002e) (w 0x8c25f85b7012e 0x2ac03585b9069a 0x192c0d380650116 0x24a011c1b9003a)) (q (w 0x1ac0dc82b101ca 0x24e045864b0156 0x8c2fe860307d1 0x22c0dc85b9003a) (w 0xf2c0558093007a 0x6e432581a700ca 0xfac2d58032803b 0x14ca011c60d04a2)))) (q (q (q (w 0x138c22d852700da 0x20404280230a9a 0x6941e580530072 0x7d418c834f08f2) (w 0x65c06180350222 0x53c1f4820f0196 0xec03585b9007e 0x74172810f021a)) (q (w 0xfda011c0ab0372 0xf341f44035860e 0x43401e80b702ce 0x8e01180ab003a) (w 0x3ac01cc63d0525 0x6e40358023015a 0x8e055801d021e 0xd3403580ad0071))) (q (q (w 0xe60dc801d0046 0x43c01c80950761 0x2ac00e8023069a 0x14640538030803b) (w 0xd342a3834f0a66 0x1514314848d012a 0xec2a4844309c6 0xb5409184148047)) (q (w 0x117c104815b081e 0xc1c23981bf03e2 0xac404a8565006a 0x8c17f81b9069e) (w 0xc601d804300d6 0x157c01ac34f0129 0xaa018c3530062 0x6042b2853900ee)))))) (q (q (q (q (q (w 0x34003806b012a 0x8c17f8293003a 0xe342c785dc8073 0x12ea019c03307aa) (w 0x13403b829f051e 0x16ac1c683eb0522 0x189a01ec03b07aa 0x6e40d284bb0c2e)) (q (w 0x150201fc01d000e 0xd0c11d82f504e6 0x134022829f09e6 0xe242bb85bb07d6) (w 0x17a401f8077017e 0xe41a68033007a 0x7400381b90062 0x10c035802305fe))) (q (q (w 0xd3402b40318076 0x8c01c853d00e2 0xc42b080350062 0xce01a84448063) (w 0xa2c03b803f087d 0xcc22083e70056 0x8c17f80310896 0xbb4122403180d6)) (q (w 0x16ec1a680b30926 0xfac1f780950b56 0xec1f8848b05b2 0xd4248403380d6) (w 0xbfc01884910066 0x8ec27040318046 0xd341a785e909d2 0xccc26f8095007a)))) (q (q (q (w 0x13ac011801d000e 0xec21c804309ce 0x47a011c0310902 0x26c088808d00ee) (w 0x1ac02e82a1002e 0xb94083801d000e 0xc60dc80230036 0x1534314814706c9)) (q (w 0x2441a182f504ee 0x56c1ab80e108f2 0x43405b80cb03a6 0x18c04481e906aa) (w 0x1ac2dc80310266 0xc7c03e803b003a 0x6e4011801b05ca 0x4740cb81f28037))) (q (q (w 0x16e417285e1029e 0xab42934023800e 0x5c2a28333045e 0x180405b805d04de) (w 0x514011864b0162 0x6c0618373041e 0x7400681b90b72 0x5e053804e801b)) (q (w 0x148a00dc6190a81 0x342f1401d8586 0x7600e85128047 0xc611781bf018d) (w 0x13aa019c1db0969 0x34190403584a2 0x944278403980be 0x93c0f0403b89fe))))) (q (q (q (q (w 0x27201ec2d705b6 0x10f4263403f819e 0x11605382ba8087 0x52004c00907ad) (w 0x14e198804f869e 0x124405380a90889 0x146c13585450586 0xcd402983450aca)) (q (w 0x14e0cc8331002a 0x16a2014c0290611 0x5202bc2bf0582 0x130c21b405f868a) (w 0x1ae1a8801480cb 0x30c03f80d50189 0x29c0ed81ca80db 0x1f61a6801480e3))) (q (q (w 0x19a00ac31d0029 0xc541494067862a 0x20618a85d480ff 0xd02004c3150011) (w 0x1442644085853e 0xc406e4051886e 0x128406880128063 0x2604380088027)) (q (w 0x17c043c32d0aa1 0x22e043807c8113 0x12a416b81ab0109 0x10ac21483bb0b36) (w 0x14dc161801f081a 0x150c17382e9009e 0x22425681db0aaa 0x40408180fd0936)))) (q (q (q (w 0x21c045855309ca 0x7c043806a803f 0x7c00684cc803f 0x1744053802e803f) (w 0x4e00983ae805f 0xbe2a0802f09dd 0x135a042c053050d 0x132426384c10056)) (q (w 0x1272043c47f00a2 0x7c0084089801a 0x3e00f800e8023 0x167a005c01f0015) (w 0x84c022401f801a 0x6640424045842a 0xf442ba8508810b 0x84c108804507c6))) (q (q (w 0x1ac26d804f0a0e 0x116242850d0a0a 0x116022832d0a15 0x22e02380a50179) (w 0x1e602280790c6d 0x814101811900b5 0xb7202dc3bb06e2 0x114002408d808a)) (q (w 0x24602285a8800b 0xda2049c0450791 0x1141b14095808a 0x26e0228188812f) (w 0x15204ec0450439 0x1140744055808a 0x2a60228308814b 0xf2055c04504f1))))))) (q (q (q (q (q (q (w 0x11402b403d808a 0xa6022802880af 0x13a020c0d10081 0xcb42b24045893a) (w 0x1c0108140815b 0x179421d810f002a 0x97c0a5400780fa 0xf0418982ef05da)) (q (w 0x8618383da802b 0x1340c282310059 0xecc1f58205040e 0xe9407981e4805b) (w 0xb0c16080a90052 0xe0404840b180f6 0x92412382290472 0x2c416c83eb0b56))) (q (q (w 0x23c103820302c2 0x22c2c780bf00f6 0xa9415183bb071a 0x177a058c2510192) (w 0x58c0b082f9014a 0xc4409f802c8167 0xecc05982050626 0x2f411485770006)) (q (w 0xb0c159838107fa 0x3dc16c8091012a 0x105412482470c0e 0xa8c05883d507ea) (w 0xc42001c251054a 0xf5420a8245014a 0x23c2e881e4814b 0xe341028207035a)))) (q (q (q (w 0x2ea047c0a50776 0xbe405083130706 0x3c407a8079000a 0xe941fe8229011e) (w 0x15c05480950702 0xa8c16182c50582 0x1240238251054a 0x168411e40058006)) (q (w 0x1841c3408f85b2 0x1e405d406180de 0x62c124406f8116 0xcc402840798496) (w 0x4a028c0dd001a 0x9a2005c00b001e 0x1dc0e7400f801a 0x22e0eb82048027))) (q (q (w 0x2a04ac5810a65 0x2640a5400b8022 0xb41894011829a 0xb3416c402d84a2) (w 0x2a401e4099849a 0xf604c81ad06d6 0xecc045840b0059 0x22e1b781ce805b)) (q (w 0xfac15b820d006d 0xb0c1c285770b62 0x15240ed803e8133 0x145404a84430a9a) (w 0x5bc030403f89c6 0x25c037832704c6 0xb0402b80930052 0x11c024808f000a))))) (q (q (q (q (w 0xe15280030546 0x1d2002c03509b9 0x139a01ac2d90b32 0x8b41154057865a) (w 0x186014829b0156 0xb2037c3470159 0xcb421a84a302ba 0x4a016c1930aee)) (q (w 0x944306802b0b36 0x76c16184350027 0x20402b80a700de 0x5c03b860a8057) (w 0x5e2bb83df0ba2 0x8b4115812900cd 0x13414f80030156 0xafc160801707d6))) (q (q (w 0x128c128823b04f6 0xcb421a85850a9e 0x9ea001c0a70512 0x944033c23b0586) (w 0x10d42c280030aca 0x240408057065a 0x17401680808007 0x1fc01580570006)) (q (w 0xc19685388007 0xe340db80be8007 0x261f585ab07ea 0x108a00ac15d0029) (w 0xc03e402b80e6 0xb641758026805b 0x17c27782c30042 0x1374275800509d2)))) (q (q (q (w 0xf442e2400589ce 0x1744017838904ba 0x9c03b8060804f 0x5c1f5804d053e) (w 0x1c255855b0512 0xafc16080470092 0x15bc128827b078e 0x1e053856b0036)) (q (w 0x159c057810b0b69 0x76c1618013014e 0x14053805f000e 0xbc4000855e800f) (w 0xe741e880110496 0x1740c9804b0712 0x60028199000e 0x1744038817f00b1))) (q (q (w 0xeec1c683710952 0xcc215816302c2 0x740ed82b9081a 0x147428f85170a46) (w 0x140cc800100be 0xe402f802a8003 0xc01680050002 0x1602580148003)) (q (w 0xc3425481870139 0x10942dd83b306b6 0x241c283890aee 0xbca003c1db017e) (w 0x102c02d83f90602 0x104c08483ad082a 0x2441cc82f70446 0x58c0028055011a)))))) (q (q (q (q (q (w 0x27c05183c502c2 0x1ec18680aa800b 0x16ac00380090816 0x89c03c8019053e) (w 0x1162003c2890092 0x22c1f58083007a 0x127c05d80690aee 0x92004c1db0a6a)) (q (w 0x116405581bd045a 0x13414f80290536 0x73c05e859b008e 0x1400480770116) (w 0xf140b18161000e 0xd418382cd0592 0xa2402f854103b6 0x144c29e84e10332))) (q (q (w 0x14e424f85350316 0x42ee807d0a76 0x17c01f40018006 0x60008545065a) (w 0x1603e8003893a 0x8cc2f2859300cd 0xa1c02f805304d2 0x4002800304d6)) (q (w 0x1112000c0010b3e 0x9441a48565071e 0xcb41a98585086a 0xe040800100ae) (w 0x12cc001804f0001 0x2a000c001009e 0x83c0b481670062 0x3402240038186)))) (q (q (q (w 0xc1c0208436800b 0x132402e800f09ae 0x3426980050086 0x1e042808900be) (w 0x176c04c80650b1d 0x131c00f84d70086 0xda004c00d000a 0x95c21283eb0136)) (q (w 0x21c1c2857704b2 0xc1c00480770176 0x7c00784d70586 0x10c26384d30996) (w 0x34267832d000a 0x34267832d00be 0x1b42284005810a 0x7fc0e281c30382))) (q (q (w 0x1400f80cd0006 0x22403e4003800e 0x8c00682870006 0x14ba002c0dd0007) (w 0x432140078006 0x1f4003c0070006 0x8417681048013 0x140c02784f50586)) (q (w 0x13f401d84fb00be 0x136427f84f109ee 0x1c00480030002 0x12641c784328003) (w 0x1234249825100be 0x12042418487092a 0x1c00480030002 0xe1a58001800a))))) (q (q (w 0x2002c3570001 0x1ac000400786aa 0x603180008013 0xad2005c49d0011) (w 0xfac13f83df062e 0xb0c1f6860d0402 0x14e42b284fb0476 0xc19680810b0a)) (w 0x1c002800d0002 0x2402884b30016 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2421741 : (runProg 5 (evenMask 217) (s2421741,get4 s2421741 0) p2421741).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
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
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h31 h55 h59 h72 h79 h95 h97 h103 h112 h115 h120 h124 h125
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u123 := (R u59 Z3018 59)
  have u60 := (R u124 Z3071 124)
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2421741 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1620,Z3801,(R u1 Z9 1)⟩,⟨Z541,(R u98 Z2158 98),(R Z3965 u79 79),Z541⟩,⟨(R u82 Z912 82),Z2719,Z4076,(R u82 Z912 82)⟩,⟨(R u18 Z1293 18),Z3456,(R u18 Z1293 18),(R u18 Z1293 18)⟩⟩,⟨⟨(R u65 Z127 65),Z1746,Z3868,(R u65 Z127 65)⟩,⟨Z631,Z2230,(R Z4000 u112 112),Z631⟩,⟨(R u82 Z999 82),(R Z2989 u60 60),(R Z4111 u103 103),(R u82 Z999 82)⟩,⟨Z1381,Z3543,Z1381,Z1381⟩⟩,⟨⟨Z308,(R u34 Z1918 34),(R Z3908 u72 72),Z308⟩,⟨(R (R Z750 u31 31) u47 47),Z2331,Z4034,(R (R Z750 u31 31) u47 47)⟩,⟨(R u82 Z1103 82),(R u124 (R Z3121 u123 123) 124),Z4132,(R u82 Z1103 82)⟩,⟨(R u124 Z1433 124),Z3633,(R u124 Z1433 124),(R u124 Z1433 124)⟩⟩,⟨⟨Z429,Z2070,Z3935,Z429⟩,⟨(R (R (R Z825 u72 72) u79 79) u112 112),(R u34 (R u18 Z2557 18) 34),Z4055,(R (R (R Z825 u72 72) u79 79) u112 112)⟩,⟨Z1197,(R Z3229 u128 128),(R (R Z4154 u115 115) u120 120),Z1197⟩,⟨Z1515,Z3735,Z1515,Z1515⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z1654 u95 95) u128 128),Z3823,(R u65 Z25 65)⟩,⟨(R Z560 u79 79),Z2170,(R Z3970 u79 79),(R Z560 u79 79)⟩,⟨Z938,Z2778,(R Z4085 u112 112),Z938⟩,⟨(R u18 Z1306 18),Z3464,(R u18 Z1306 18),(R u18 Z1306 18)⟩⟩,⟨⟨Z194,Z1770,Z3878,Z194⟩,⟨Z652,(R u124 Z2252 124),Z4012,Z652⟩,⟨(R u82 Z1011 82),(R u124 Z3004 124),(R Z4118 u115 115),(R u82 Z1011 82)⟩,⟨(R (R Z1393 u95 95) u123 123),Z3591,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨Z318,(R (R Z1983 u47 47) u55 55),(R Z3915 u72 72),Z318⟩,⟨Z781,Z2341,(R Z4041 u112 112),Z781⟩,⟨(R (R Z1153 u31 31) u55 55),(R u127 (R u125 Z3153 125) 127),(R (R Z4137 u112 112) u120 120),(R (R Z1153 u31 31) u55 55)⟩,⟨(R (R Z1469 u31 31) u61 61),Z3641,(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩⟩,⟨⟨(R u65 Z449 65),Z2093,(R Z3940 u79 79),(R u65 Z449 65)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 (R u82 Z2587 82) 98),Z4060,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1213,Z3327,Z4159,Z1213⟩,⟨Z1528,Z3756,Z1528,Z1528⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u34 (R u1 Z1663 1) 34),Z3830,(R u65 Z31 65)⟩,⟨Z598,(R u59 Z2184 59),(R (R Z3975 u79 79) u115 115),Z598⟩,⟨(R Z966 u115 115),(R (R Z2883 u55 55) u64 64),(R Z4103 u103 103),(R Z966 u115 115)⟩,⟨(R u82 Z1323 82),Z3489,(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨(R u65 Z221 65),(R u34 Z1813 34),(R Z3896 u72 72),(R u65 Z221 65)⟩,⟨Z697,(R u124 Z2269 124),Z4023,Z697⟩,⟨Z1052,(R u63 (R u59 Z3031 59) 63),Z4123,Z1052⟩,⟨Z1421,Z3613,Z1421,Z1421⟩⟩,⟨⟨Z369,Z2019,Z3921,Z369⟩,⟨Z786,Z2374,Z4045,Z786⟩,⟨(R Z1176 u95 95),(R u127 (R u125 Z3163 125) 127),(R Z4142 u115 115),(R Z1176 u95 95)⟩,⟨(R u125 Z1480 125),Z3684,(R u125 Z1480 125),(R u125 Z1480 125)⟩⟩,⟨⟨Z471,(R Z2115 u97 97),(R Z3952 u112 112),Z471⟩,⟨(R u18 Z886 18),(R u59 Z2614 59),(R Z4067 u103 103),(R u18 Z886 18)⟩,⟨Z1259,Z3339,Z4166,Z1259⟩,⟨Z1538,Z3762,Z1538,Z1538⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u34 (R Z1729 u2 2) 34),Z3849,(R u1 Z102 1)⟩,⟨Z622,(R (R Z2219 u111 111) u123 123),(R Z3980 u79 79),Z622⟩,⟨(R u18 Z981 18),(R u125 Z2945 125),(R Z4107 u103 103),(R u18 Z981 18)⟩,⟨Z1341,Z3505,Z1341,Z1341⟩⟩,⟨⟨Z281,Z1854,(R Z3902 u72 72),Z281⟩,⟨Z726,(R (R Z2300 u47 47) u61 61),Z4029,Z726⟩,⟨Z1076,(R u124 Z3113 124),(R Z4127 u115 115),Z1076⟩,⟨(R u124 Z1427 124),Z3618,(R u124 Z1427 124),(R u124 Z1427 124)⟩⟩,⟨⟨(R u1 Z420 1),Z2028,Z3930,(R u1 Z420 1)⟩,⟨Z795,(R (R Z2459 u47 47) u64 64),Z4050,Z795⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z3198 u61 61) u64 64),Z4148,(R (R Z1181 u95 95) u119 119)⟩,⟨Z1503,Z3725,Z1503,Z1503⟩⟩,⟨⟨Z513,(R u34 Z2137 34),Z3960,Z513⟩,⟨(R u82 Z906 82),(R Z2671 u60 60),Z4072,(R u82 Z906 82)⟩,⟨Z1273,Z3399,Z1273,Z1273⟩,⟨Z1542,Z3784,Z1542,Z1542⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z1629 u31 31) u64 64),Z3803,(R u1 Z10 1)⟩,⟨Z548,(R u98 Z2160 98),(R Z3966 u79 79),Z548⟩,⟨(R u82 Z914 82),(R (R Z2721 u55 55) u61 61),Z4078,(R u82 Z914 82)⟩,⟨(R u18 Z1297 18),Z3460,(R u18 Z1297 18),(R u18 Z1297 18)⟩⟩,⟨⟨(R u65 Z128 65),Z1752,Z3873,(R u65 Z128 65)⟩,⟨Z632,Z2236,(R Z4005 u115 115),Z632⟩,⟨(R u82 Z1000 82),(R u124 Z2992 124),(R Z4113 u103 103),(R u82 Z1000 82)⟩,⟨(R (R Z1389 u95 95) u123 123),Z3553,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨Z309,(R u34 Z1922 34),(R (R Z3909 u72 72) u112 112),Z309⟩,⟨Z777,Z2332,(R Z4038 u103 103),Z777⟩,⟨(R u82 Z1107 82),(R (R u124 (R Z3122 u123 123) 124) u128 128),(R Z4134 u112 112),(R u82 Z1107 82)⟩,⟨(R u124 Z1438 124),Z3635,(R u124 Z1438 124),(R u124 Z1438 124)⟩⟩,⟨⟨(R u65 Z440 65),Z2083,(R Z3936 u120 120),(R u65 Z440 65)⟩,⟨(R (R (R Z828 u72 72) u79 79) u112 112),(R u34 (R u18 Z2560 18) 34),(R Z4056 u112 112),(R (R (R Z828 u72 72) u79 79) u112 112)⟩,⟨Z1200,Z3317,(R Z4155 u115 115),Z1200⟩,⟨Z1516,Z3738,Z1516,Z1516⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z1655 u95 95) u128 128),Z3826,(R u65 Z26 65)⟩,⟨Z565,(R u59 Z2173 59),(R Z3971 u79 79),Z565⟩,⟨Z941,Z2799,(R Z4091 u115 115),Z941⟩,⟨(R u82 Z1316 82),Z3465,(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩,⟨⟨(R u1 Z195 1),(R (R (R Z1795 u97 97) u103 103) u115 115),Z3879,(R u1 Z195 1)⟩,⟨Z653,(R u124 Z2257 124),Z4015,Z653⟩,⟨Z1023,Z3016,Z4119,Z1023⟩,⟨Z1394,Z3595,Z1394,Z1394⟩⟩,⟨⟨Z320,(R (R Z1984 u47 47) u55 55),(R Z3917 u72 72),Z320⟩,⟨Z782,Z2342,Z4042,Z782⟩,⟨(R (R Z1154 u31 31) u55 55),(R u127 (R u125 Z3154 125) 127),(R Z4138 u112 112),(R (R Z1154 u31 31) u55 55)⟩,⟨(R (R Z1470 u31 31) u61 61),Z3642,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩⟩,⟨⟨(R u65 Z452 65),Z2102,(R Z3949 u103 103),(R u65 Z452 65)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u59 Z2596 59),(R Z4061 u120 120),(R u82 (R u65 Z859 65) 82)⟩,⟨(R (R Z1231 u72 72) u120 120),Z3328,Z4161,(R (R Z1231 u72 72) u120 120)⟩,⟨Z1529,Z3758,Z1529,Z1529⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u34 (R u1 Z1666 1) 34),Z3831,(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨Z604,(R u59 Z2186 59),(R Z3976 u79 79),Z604⟩,⟨(R u18 Z971 18),(R (R Z2884 u55 55) u64 64),(R Z4104 u103 103),(R u18 Z971 18)⟩,⟨(R u82 Z1325 82),Z3495,(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩,⟨⟨(R u65 Z231 65),(R u98 Z1827 98),(R (R Z3897 u72 72) u79 79),(R u65 Z231 65)⟩,⟨Z718,Z2285,Z4024,Z718⟩,⟨Z1063,(R u63 (R u59 Z3035 59) 63),(R Z4124 u112 112),Z1063⟩,⟨(R u124 Z1424 124),Z3614,(R u124 Z1424 124),(R u124 Z1424 124)⟩⟩,⟨⟨Z378,Z2020,Z3924,Z378⟩,⟨Z787,Z2375,(R Z4046 u120 120),Z787⟩,⟨(R (R Z1177 u95 95) u119 119),(R u127 (R u125 Z3164 125) 127),Z4144,(R (R Z1177 u95 95) u119 119)⟩,⟨(R Z1494 u95 95),Z3686,(R Z1494 u95 95),(R Z1494 u95 95)⟩⟩,⟨⟨(R Z509 u66 66),(R u34 Z2119 34),(R Z3955 u115 115),(R Z509 u66 66)⟩,⟨(R u18 Z887 18),(R Z2617 u55 55),Z4068,(R u18 Z887 18)⟩,⟨Z1262,Z3341,Z1262,Z1262⟩,⟨Z1539,Z3763,Z1539,Z1539⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u98 Z1736 98),Z3854,(R u1 Z103 1)⟩,⟨Z625,(R (R Z2221 u111 111) u123 123),Z3988,Z625⟩,⟨(R u18 Z985 18),Z2948,(R (R Z4108 u103 103) u115 115),(R u18 Z985 18)⟩,⟨Z1369,Z3536,Z1369,Z1369⟩⟩,⟨⟨Z282,Z1866,(R Z3903 u72 72),Z282⟩,⟨(R (R Z747 u31 31) u47 47),(R (R Z2302 u47 47) u61 61),(R Z4030 u120 120),(R (R Z747 u31 31) u47 47)⟩,⟨(R u18 Z1081 18),(R (R u124 (R Z3118 u123 123) 124) u128 128),Z4128,(R u18 Z1081 18)⟩,⟨(R u124 Z1429 124),Z3619,(R u124 Z1429 124),(R u124 Z1429 124)⟩⟩,⟨⟨(R u1 Z423 1),Z2031,(R Z3931 u112 112),(R u1 Z423 1)⟩,⟨Z796,(R (R Z2460 u47 47) u64 64),Z4051,Z796⟩,⟨Z1182,(R (R Z3199 u61 61) u64 64),Z4151,Z1182⟩,⟨Z1504,Z3726,Z1504,Z1504⟩⟩,⟨⟨Z517,(R u98 Z2145 98),(R Z3962 u79 79),Z517⟩,⟨(R u82 Z907 82),(R u124 Z2693 124),(R Z4073 u115 115),(R u82 Z907 82)⟩,⟨Z1274,Z3405,Z1274,Z1274⟩,⟨Z1546,Z3793,Z1546,Z1546⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z1630 u31 31) u64 64),Z3808,(R (R u1 Z18 1) u2 2)⟩,⟨Z554,(R u98 Z2161 98),(R Z3967 u79 79),Z554⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z2722 u55 55) u61 61),(R Z4079 u103 103),(R u82 (R Z916 u66 66) 82)⟩,⟨(R u18 Z1299 18),Z3462,(R u18 Z1299 18),(R u18 Z1299 18)⟩⟩,⟨⟨(R u65 Z129 65),Z1763,Z3874,(R u65 Z129 65)⟩,⟨Z633,Z2241,(R Z4006 u115 115),Z633⟩,⟨(R u82 Z1007 82),(R u124 Z2995 124),Z4114,(R u82 Z1007 82)⟩,⟨(R (R Z1390 u95 95) u123 123),Z3561,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨Z310,(R (R Z1979 u47 47) u55 55),(R (R Z3912 u72 72) u115 115),Z310⟩,⟨Z778,Z2333,Z4039,Z778⟩,⟨(R u82 Z1113 82),(R u127 (R u125 Z3151 125) 127),(R (R Z4135 u112 112) u115 115),(R u82 Z1113 82)⟩,⟨(R u124 Z1439 124),Z3637,(R u124 Z1439 124),(R u124 Z1439 124)⟩⟩,⟨⟨(R u65 Z446 65),Z2088,Z3937,(R u65 Z446 65)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 (R u18 Z2561 18) 34),Z4058,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1202,Z3318,(R Z4157 u115 115),Z1202⟩,⟨Z1525,Z3739,Z1525,Z1525⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1656 u95 95) u128 128),Z3827,(R u65 Z28 65)⟩,⟨Z574,(R u59 Z2178 59),(R (R Z3972 u79 79) u112 112),Z574⟩,⟨Z948,(R (R Z2880 u55 55) u64 64),(R Z4095 u120 120),Z948⟩,⟨(R u82 Z1319 82),Z3467,(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩,⟨⟨(R u1 Z211 1),Z1799,Z3881,(R u1 Z211 1)⟩,⟨Z694,(R u124 Z2259 124),Z4016,Z694⟩,⟨Z1038,(R u63 (R u59 Z3029 59) 63),(R Z4120 u120 120),Z1038⟩,⟨Z1406,Z3596,Z1406,Z1406⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z2013,Z3918,(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨Z784,Z2343,Z4043,Z784⟩,⟨(R (R Z1155 u31 31) u55 55),(R u127 (R u125 Z3161 125) 127),(R Z4140 u112 112),(R (R Z1155 u31 31) u55 55)⟩,⟨(R (R Z1471 u31 31) u61 61),Z3680,(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩⟩,⟨⟨Z460,Z2103,Z3950,Z460⟩,⟨(R u82 (R u65 Z862 65) 82),(R u59 Z2602 59),Z4062,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1235,Z3335,(R Z4162 u120 120),Z1235⟩,⟨Z1530,Z3759,Z1530,Z1530⟩⟩⟩,⟨⟨⟨Z88,(R u34 (R u1 Z1668 1) 34),Z3832,Z88⟩,⟨Z615,Z2200,(R (R Z3977 u79 79) u120 120),Z615⟩,⟨(R u18 Z972 18),Z2912,(R (R Z4105 u103 103) u112 112),(R u18 Z972 18)⟩,⟨(R u82 Z1329 82),Z3496,(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩,⟨⟨(R u65 Z232 65),(R u98 Z1828 98),(R Z3899 u72 72),(R u65 Z232 65)⟩,⟨Z721,(R (R Z2297 u47 47) u61 61),(R Z4025 u112 112),Z721⟩,⟨Z1064,(R u63 (R u59 Z3036 59) 63),Z4125,Z1064⟩,⟨Z1425,Z3615,Z1425,Z1425⟩⟩,⟨⟨(R u1 Z408 1),Z2021,Z3925,(R u1 Z408 1)⟩,⟨Z792,(R (R Z2456 u47 47) u64 64),Z4047,Z792⟩,⟨(R (R Z1179 u95 95) u119 119),(R u127 (R u125 Z3165 125) 127),(R Z4146 u120 120),(R (R Z1179 u95 95) u119 119)⟩,⟨Z1500,Z3688,Z1500,Z1500⟩⟩,⟨⟨(R Z510 u66 66),(R u34 Z2125 34),(R Z3957 u120 120),(R Z510 u66 66)⟩,⟨(R u18 Z890 18),Z2647,Z4069,(R u18 Z890 18)⟩,⟨Z1264,Z3380,Z1264,Z1264⟩,⟨Z1540,Z3764,Z1540,Z1540⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u98 Z1742 98),Z3861,(R u65 Z125 65)⟩,⟨Z628,(R (R Z2222 u111 111) u123 123),(R Z3994 u103 103),Z628⟩,⟨(R u82 Z997 82),(R u125 Z2957 125),(R Z4109 u103 103),(R u82 Z997 82)⟩,⟨Z1370,Z3540,Z1370,Z1370⟩⟩,⟨⟨Z293,Z1867,(R (R Z3906 u72 72) u103 103),Z293⟩,⟨(R (R Z748 u31 31) u47 47),Z2329,Z4031,(R (R Z748 u31 31) u47 47)⟩,⟨(R u18 Z1087 18),(R (R u124 (R Z3119 u123 123) 124) u128 128),(R Z4129 u120 120),(R u18 Z1087 18)⟩,⟨(R u124 Z1430 124),Z3620,(R u124 Z1430 124),(R u124 Z1430 124)⟩⟩,⟨⟨(R u1 Z424 1),Z2064,Z3933,(R u1 Z424 1)⟩,⟨Z797,Z2512,(R Z4053 u103 103),Z797⟩,⟨Z1191,(R (R Z3200 u61 61) u64 64),Z4152,Z1191⟩,⟨Z1510,Z3729,Z1510,Z1510⟩⟩,⟨⟨Z519,(R u98 Z2151 98),(R Z3963 u79 79),Z519⟩,⟨(R u82 Z909 82),(R (R Z2696 u115 115) u120 120),Z4074,(R u82 Z909 82)⟩,⟨Z1286,Z3422,Z1286,Z1286⟩,⟨Z1551,Z3794,Z1551,Z1551⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1631 u31 31) u64 64),Z3813,(R u65 Z24 65)⟩,⟨Z558,(R u98 Z2163 98),(R (R Z3969 u79 79) u103 103),Z558⟩,⟨Z917,Z2755,Z4083,Z917⟩,⟨(R u18 Z1303 18),Z3463,(R u18 Z1303 18),(R u18 Z1303 18)⟩⟩,⟨⟨(R u65 Z130 65),Z1765,Z3875,(R u65 Z130 65)⟩,⟨Z634,(R Z2247 u60 60),Z4011,Z634⟩,⟨(R u82 Z1009 82),(R u124 Z3003 124),(R Z4115 u112 112),(R u82 Z1009 82)⟩,⟨(R (R Z1392 u95 95) u123 123),Z3589,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨Z315,(R (R Z1982 u47 47) u55 55),(R (R Z3914 u72 72) u120 120),Z315⟩,⟨Z779,Z2339,Z4040,Z779⟩,⟨Z1129,(R u127 (R u125 Z3152 125) 127),(R Z4136 u112 112),Z1129⟩,⟨Z1447,Z3639,Z1447,Z1447⟩⟩,⟨⟨(R u65 Z447 65),Z2091,Z3939,(R u65 Z447 65)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 (R u82 Z2583 82) 98),(R Z4059 u115 115),(R u18 (R u1 Z838 1) 18)⟩,⟨Z1210,Z3325,(R Z4158 u120 120),Z1210⟩,⟨Z1527,Z3741,Z1527,Z1527⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z1657 u95 95) u128 128),Z3829,(R u65 Z29 65)⟩,⟨Z575,(R u59 Z2180 59),(R Z3974 u79 79),Z575⟩,⟨Z960,(R (R Z2881 u55 55) u64 64),Z4097,Z960⟩,⟨(R u82 Z1322 82),Z3488,(R u82 Z1322 82),(R u82 Z1322 82)⟩⟩,⟨⟨(R u1 Z212 1),(R u34 Z1810 34),(R Z3895 u72 72),(R u1 Z212 1)⟩,⟨Z695,(R u124 Z2265 124),(R Z4022 u103 103),Z695⟩,⟨Z1051,(R u63 (R u59 Z3030 59) 63),Z4121,Z1051⟩,⟨Z1411,Z3604,Z1411,Z1411⟩⟩,⟨⟨Z357,Z2016,(R Z3919 u79 79),Z357⟩,⟨Z785,Z2345,(R Z4044 u115 115),Z785⟩,⟨Z1161,(R u127 (R u125 Z3162 125) 127),(R Z4141 u115 115),Z1161⟩,⟨(R (R Z1473 u31 31) u61 61),Z3682,(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩⟩,⟨⟨Z462,(R Z2112 u97 97),Z3951,Z462⟩,⟨(R u82 (R u65 Z864 65) 82),(R u59 Z2603 59),Z4064,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1254,Z3337,(R Z4164 u120 120),Z1254⟩,⟨Z1532,Z3761,Z1532,Z1532⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u34 (R u1 Z1669 1) 34),Z3848,(R u1 Z99 1)⟩,⟨Z621,(R (R Z2217 u111 111) u123 123),(R Z3978 u79 79),Z621⟩,⟨(R u18 Z974 18),(R u59 Z2926 59),(R Z4106 u103 103),(R u18 Z974 18)⟩,⟨(R u82 Z1332 82),Z3500,(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩,⟨⟨(R Z270 u2 2),(R u98 Z1839 98),(R Z3901 u72 72),(R Z270 u2 2)⟩,⟨Z722,(R (R Z2299 u47 47) u61 61),(R Z4028 u115 115),Z722⟩,⟨Z1074,(R u63 (R u59 Z3037 59) 63),Z4126,Z1074⟩,⟨Z1426,Z3617,Z1426,Z1426⟩⟩,⟨⟨(R u1 Z417 1),Z2025,(R Z3928 u103 103),(R u1 Z417 1)⟩,⟨Z793,(R (R Z2458 u47 47) u64 64),Z4049,Z793⟩,⟨(R (R Z1180 u95 95) u119 119),(R u127 (R u125 Z3166 125) 127),Z4147,(R (R Z1180 u95 95) u119 119)⟩,⟨Z1502,Z3704,Z1502,Z1502⟩⟩,⟨⟨Z512,(R u34 Z2131 34),Z3958,Z512⟩,⟨(R u18 (R Z900 u2 2) 18),Z2653,(R Z4070 u112 112),(R u18 (R Z900 u2 2) 18)⟩,⟨Z1265,Z3395,Z1265,Z1265⟩,⟨Z1541,Z3773,Z1541,Z1541⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3866,(R u65 Z126 65)⟩,⟨Z630,Z2223,Z3997,Z630⟩,⟨(R u82 Z998 82),Z2965,(R (R Z4110 u103 103) u120 120),(R u82 Z998 82)⟩,⟨Z1375,Z3542,Z1375,Z1375⟩⟩,⟨⟨Z300,(R u34 Z1917 34),(R Z3907 u72 72),Z300⟩,⟨(R (R Z749 u31 31) u47 47),Z2330,Z4033,(R (R Z749 u31 31) u47 47)⟩,⟨(R u18 Z1094 18),(R (R u124 (R Z3120 u123 123) 124) u128 128),Z4130,(R u18 Z1094 18)⟩,⟨Z1432,Z3632,Z1432,Z1432⟩⟩,⟨⟨(R u1 Z426 1),Z2065,(R Z3934 u115 115),(R u1 Z426 1)⟩,⟨Z815,(R u34 (R u18 Z2551 18) 34),Z4054,Z815⟩,⟨Z1192,(R (R Z3201 u61 61) u64 64),(R Z4153 u115 115),Z1192⟩,⟨Z1513,Z3733,Z1513,Z1513⟩⟩,⟨⟨Z536,(R u98 Z2157 98),(R Z3964 u79 79),Z536⟩,⟨(R u82 Z910 82),Z2710,(R Z4075 u120 120),(R u82 Z910 82)⟩,⟨(R u18 Z1290 18),Z3452,(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨Z1606,Z3800,Z1606,Z1606⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2421741 ok2421741)
