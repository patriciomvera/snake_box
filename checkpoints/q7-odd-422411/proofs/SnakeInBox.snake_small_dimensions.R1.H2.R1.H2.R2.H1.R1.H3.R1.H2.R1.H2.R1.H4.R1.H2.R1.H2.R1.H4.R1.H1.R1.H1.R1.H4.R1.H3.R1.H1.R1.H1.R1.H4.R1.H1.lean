import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s2546581 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 1548469) (lf 958569) (lf 141838208024582)) (node (lf 7674638247921714299016) (lf 13893181639) (lf 3375457) (lf 7674638247921714299016)) (node (lf 6936696433977169445004) (lf 14698586323) (lf 123158187999296) (lf 6936696433977169445004)) (node (lf 1433767) (lf 1585320401323098144) (lf 1433767) (lf 1433767))) (node (node (lf 110511187370119) (lf 105565197238424) (lf 1139548160517701820) (lf 110511187370119)) (node (lf 17044108140563) (lf 8560262142083443769480) (lf 83572547584016) (lf 17044108140563)) (node (lf 1318945) (lf 14497136790) (lf 2064508) (lf 1318945)) (node (lf 102816082649227) (lf 15235342503) (lf 102816082649227) (lf 102816082649227))) (node (node (lf 112709673787531) (lf 106115557187765) (lf 3490079) (lf 112709673787531)) (node (lf 32437673631771) (lf 1504246261309063182) (lf 113259898847256) (lf 32437673631771)) (node (lf 53330676293661) (lf 1126020867820241098) (lf 53330676293661) (lf 53330676293661)) (node (lf 1360113478899384334) (lf 131957301805228) (lf 1360113478899384334) (lf 1360113478899384334))) (node (node (lf 113809185431687) (lf 9298023808193998979228) (lf 3522875) (lf 113809185431687)) (node (lf 120407194820755) (lf 132506252353743) (lf 105563719991326) (lf 120407194820755)) (node (lf 123705863938201) (lf 121510733389981) (lf 123705863938201) (lf 123705863938201)) (node (lf 132504104607919) (lf 16443531475) (lf 132504104607919) (lf 132504104607919)))) (node (node (node (lf 9799024774) (lf 16443220149) (lf 16980599003) (lf 9799024774)) (node (lf 10403094675) (lf 1695943) (lf 3539297) (lf 10403094675)) (node (lf 8117414157133615890572) (lf 14564368595) (lf 123159127523406) (lf 8117414157133615890572)) (node (lf 1384615) (lf 123709890896033) (lf 1384615) (lf 1384615))) (node (node (lf 9597722763) (lf 1414163272302936090) (lf 3293443) (lf 9597722763)) (node (lf 10268893319) (lf 113263389532298) (lf 102264245534736) (lf 10268893319)) (node (lf 53328528793629) (lf 15101272277) (lf 53328528793629) (lf 53328528793629)) (node (lf 11879686315) (lf 127558517047462) (lf 11879686315) (lf 11879686315))) (node (node (lf 112710479126669) (lf 103916399665309) (lf 3162407) (lf 112710479126669)) (node (lf 50029859659795) (lf 1071971074416656526) (lf 131951596797976) (lf 50029859659795)) (node (lf 53330676293649) (lf 1810525) (lf 53330676293649) (lf 53330676293649)) (node (lf 1071952929991475342) (lf 16175194287) (lf 1071952929991475342) (lf 1071952929991475342))) (node (node (lf 113810124955787) (lf 1441187618913386528) (lf 3506497) (lf 113810124955787)) (node (lf 6862900449933387776138) (lf 123709085556881) (lf 1294366) (lf 6862900449933387776138)) (node (lf 123708011454617) (lf 139103322218701) (lf 123708011454617) (lf 123708011454617)) (node (lf 132504104607889) (lf 16846053555) (lf 132504104607889) (lf 132504104607889)))) (node (node (node (lf 9597689991) (lf 11946737814) (lf 16846119099) (lf 9597689991)) (node (lf 12013756563) (lf 14027399367) (lf 3457393) (lf 12013756563)) (node (lf 1288047087694561294) (lf 16443449557) (lf 123159932829786) (lf 1288047087694561294)) (node (lf 11879653513) (lf 123709823778976) (lf 11879653513) (lf 11879653513))) (node (node (lf 11476787339) (lf 1126003273486385306) (lf 3547567) (lf 11476787339)) (node (lf 1237139) (lf 14832738507) (lf 123154966773776) (lf 1237139)) (node (lf 35736342749201) (lf 14564270233) (lf 35736342749201) (lf 35736342749201)) (node (lf 15906250925) (lf 16175145161) (lf 15906250925) (lf 15906250925))) (node (node (lf 43432789811215) (lf 139100906021021) (lf 3457327) (lf 43432789811215)) (node (lf 87421711769739) (lf 62128917192783) (lf 105563585773596) (lf 87421711769739)) (node (lf 123705863954589) (lf 68725987057693) (lf 123705863954589) (lf 123705863954589)) (node (lf 62125695688721) (lf 1974385) (lf 62125695688721) (lf 62125695688721))) (node (node (lf 113811198697607) (lf 12953460897) (lf 3359055) (lf 113811198697607)) (node (lf 8043618171440365453450) (lf 132506252353681) (lf 131953073193006) (lf 8043618171440365453450)) (node (lf 8265006124671490523280) (lf 139103053652125) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 1466419) (lf 137455329755314) (lf 1466419) (lf 1466419)))) (node (node (node (lf 13355835527) (lf 1581209) (lf 139104664395965) (lf 13355835527)) (node (lf 117108525703317) (lf 15638077641) (lf 3375485) (lf 117108525703317)) (node (lf 87971601793174) (lf 14564352151) (lf 1835104) (lf 87971601793174)) (node (lf 1400875) (lf 15638225063) (lf 1400875) (lf 1400875))) (node (node (lf 13624500363) (lf 35738222026781) (lf 3522845) (lf 13624500363)) (node (lf 1237127) (lf 15906513101) (lf 85772107743256) (lf 1237127)) (node (lf 35736342732825) (lf 1558296054712647706) (lf 35736342732825) (lf 35736342732825)) (node (lf 1433647) (lf 68727060930637) (lf 1433647) (lf 1433647))) (node (node (lf 81605370723237347941498886) (lf 139101174472877) (lf 3309875) (lf 81605370723237347941498886)) (node (lf 102814874558603) (lf 123709085573325) (lf 1277980) (lf 102814874558603)) (node (lf 106113677910161) (lf 123709890977949) (lf 106113677910161) (lf 106113677910161)) (node (lf 106114751783085) (lf 1085498367919587536) (lf 106114751783085) (lf 106114751783085))) (node (node (lf 97317584773263) (lf 1745097) (lf 3391835) (lf 97317584773263)) (node (lf 121506572230805) (lf 1728595) (lf 123157785346106) (lf 121506572230805)) (node (lf 12081004712) (lf 9298167940976811278492) (lf 12081004712) (lf 12081004712)) (node (lf 1532083) (lf 8389566549) (lf 1532083) (lf 1532083))))) (node (node (node (node (lf 1138823) (lf 1482901) (lf 958553) (lf 1138823)) (node (lf 7674638256168252850316) (lf 13893181639) (lf 3408225) (lf 7674638256168252850316)) (node (lf 8117288054694580748428) (lf 1794259) (lf 1572928) (lf 8117288054694580748428)) (node (lf 1368199) (lf 1585320401323032608) (lf 1368199) (lf 1368199))) (node (node (lf 900812294652502150) (lf 1531963) (lf 2056431) (lf 900812294652502150)) (node (lf 17044108140551) (lf 1663051) (lf 85771570872336) (lf 17044108140551)) (node (lf 18144022470681) (lf 14094483606) (lf 18144022470681) (lf 18144022470681)) (node (lf 95669055742090) (lf 16040648871) (lf 95669055742090) (lf 95669055742090))) (node (node (lf 95118293049483) (lf 106115557187757) (lf 3522847) (lf 95118293049483)) (node (lf 50029859676187) (lf 1504246261309030414) (lf 119856968712216) (lf 50029859676187)) (node (lf 35736342700049) (lf 1126020867820241050) (lf 35736342700049) (lf 35736342700049)) (node (lf 1071953480082866342) (lf 138554371571884) (lf 1071953480082866342) (lf 1071953480082866342))) (node (node (lf 96217938927759) (lf 1581121) (lf 3375425) (lf 96217938927759)) (node (lf 102815008776331) (lf 123709085573265) (lf 113260301500446) (lf 102815008776331)) (node (lf 106113677893777) (lf 139103053766813) (lf 106113677893777) (lf 106113677893777)) (node (lf 106114751766673) (lf 16443400371) (lf 106114751766673) (lf 106114751766673)))) (node (node (node (lf 1543626759) (lf 1466535) (lf 16980598971) (lf 1543626759)) (node (lf 10403111059) (lf 13893165191) (lf 3178861) (lf 10403111059)) (node (lf 1302559) (lf 14832804051) (lf 1687630) (lf 1302559)) (node (lf 11342766217) (lf 123709622460577) (lf 11342766217) (lf 11342766217))) (node (node (lf 10403029131) (lf 138001394393259) (lf 3350935) (lf 10403029131)) (node (lf 1253527) (lf 119860459298954) (lf 105562780467216) (lf 1253527)) (node (lf 18144022437905) (lf 14564368537) (lf 18144022437905) (lf 18144022437905)) (node (lf 12684992683) (lf 130857454583974) (lf 12684992683) (lf 12684992683))) (node (node (lf 112711552966797) (lf 139100906021045) (lf 3309863) (lf 112711552966797)) (node (lf 50029859659787) (lf 1071971074416623758) (lf 138548666662936) (lf 50029859659787)) (node (lf 88521357631641) (lf 68725987057755) (lf 88521357631641) (lf 88521357631641)) (node (lf 1450033) (lf 1958095) (lf 1450033) (lf 1450033))) (node (node (lf 113811198697611) (lf 175926222913568) (lf 3522881) (lf 113811198697611)) (node (lf 8043492070650799079562) (lf 132506252353737) (lf 131951999451166) (lf 8043492070650799079562)) (node (lf 123708011454609) (lf 123709890863261) (lf 123708011454609) (lf 123708011454609)) (node (lf 7084346957107568115856) (lf 15235440819) (lf 7084346957107568115856) (lf 7084346957107568115856)))) (node (node (node (lf 11208302727) (lf 1581237) (lf 2072701) (lf 11208302727)) (node (lf 14161240211) (lf 14564270279) (lf 3482023) (lf 14161240211)) (node (lf 1288046537603203086) (lf 14564368533) (lf 1785946) (lf 1288046537603203086)) (node (lf 15637815465) (lf 123709555343520) (lf 15637815465) (lf 15637815465))) (node (node (lf 13624270987) (lf 1126002723126591642) (lf 3244301) (lf 13624270987)) (node (lf 10671546503) (lf 15906480331) (lf 1179664) (lf 10671546503)) (node (lf 53328528793617) (lf 123709622493337) (lf 53328528793617) (lf 53328528793617)) (node (lf 12684992653) (lf 16175145129) (lf 12684992653) (lf 12684992653))) (node (node (lf 43433863553039) (lf 106115557138589) (lf 3506479) (lf 43433863553039)) (node (lf 120407194837147) (lf 53331750412305) (lf 113260167282716) (lf 120407194837147)) (node (lf 88521357598865) (lf 123709890978005) (lf 88521357598865) (lf 88521357598865)) (node (lf 62126769446957) (lf 1657386792527724592) (lf 62126769446957) (lf 62126769446957))) (node (node (lf 6420178585566483398790) (lf 106115489988768) (lf 3457359) (lf 6420178585566483398790)) (node (lf 85837127663781805736280084) (lf 8855446076609906966728) (lf 105565599039546) (lf 85837127663781805736280084)) (node (lf 160532187676712) (lf 9298167940976811344076) (lf 160532187676712) (lf 160532187676712)) (node (lf 168228769128466) (lf 134155586912434) (lf 168228769128466) (lf 168228769128466)))) (node (node (node (lf 11208417415) (lf 1384601) (lf 1139548161054703836) (lf 11208417415)) (node (lf 954862087250813074) (lf 14027399305) (lf 3391869) (lf 954862087250813074)) (node (lf 87971601793166) (lf 14161600663) (lf 131956428636256) (lf 87971601793166)) (node (lf 32438747504683) (lf 15637995687) (lf 32438747504683) (lf 32438747504683))) (node (node (lf 7453250302387237781643) (lf 68723839311931) (lf 3359007) (lf 7453250302387237781643)) (node (lf 1253401) (lf 14027432077) (lf 86871619387416) (lf 1253401)) (node (lf 53328528777241) (lf 1558296054712582170) (lf 53328528777241) (lf 53328528777241)) (node (lf 26941189349391) (lf 68727060930605) (lf 26941189349391) (lf 26941189349391))) (node (node (lf 87420906365067) (lf 139101174472861) (lf 3359035) (lf 87420906365067)) (node (lf 120407060603019) (lf 132505178595533) (lf 131951865233436) (lf 120407060603019)) (node (lf 123705863954577) (lf 139103053766869) (lf 123705863954577) (lf 123705863954577)) (node (lf 132503030849709) (lf 1085498367919587504) (lf 132503030849709) (lf 132503030849709))) (node (node (lf 114909770817679) (lf 1745101) (lf 3490139) (lf 114909770817679)) (node (lf 121508719730843) (lf 185823102918674) (lf 1523770) (lf 121508719730843)) (node (lf 1368103) (lf 9298154428528259072156) (lf 1368103) (lf 1368103)) (node (lf 1466515) (lf 8389566517) (lf 1466515) (lf 1466515))))) (node (node (node (node (lf 1204359) (lf 2007221) (lf 860249) (lf 1204359)) (node (lf 7674638256168252833928) (lf 1646791) (lf 3490145) (lf 7674638256168252833928)) (node (lf 8117414157133615939724) (lf 1728659) (lf 131954281152576) (lf 8117414157133615939724)) (node (lf 1384489) (lf 1585320401054597152) (lf 1384489) (lf 1384489))) (node (node (lf 1138699) (lf 33539064422427) (lf 2048238) (lf 1138699)) (node (lf 87421443301511) (lf 50033081294923) (lf 86871082516496) (lf 87421443301511)) (node (lf 18144022470673) (lf 1777753) (lf 18144022470673) (lf 18144022470673)) (node (lf 102266125508746) (lf 130857454813382) (lf 102266125508746) (lf 102266125508746))) (node (node (lf 112710479093899) (lf 106115557187741) (lf 3178789) (lf 112710479093899)) (node (lf 50029725442067) (lf 1504245711217672206) (lf 123155503644696) (lf 50029725442067)) (node (lf 53328528744465) (lf 1126020867820175514) (lf 53328528744465) (lf 53328528744465)) (node (lf 1071953480082866318) (lf 1974511) (lf 1071953480082866318) (lf 1071953480082866318))) (node (node (lf 113810124972175) (lf 175926223011888) (lf 3408193) (lf 113810124972175)) (node (lf 120407194820747) (lf 132505178595473) (lf 119857371365406) (lf 120407194820747)) (node (lf 123705863938193) (lf 139103322218709) (lf 123705863938193) (lf 123705863938193)) (node (lf 132504104607917) (lf 16846184659) (lf 132504104607917) (lf 132504104607917)))) (node (node (node (lf 2617368583) (lf 1466519) (lf 2056411) (lf 2617368583)) (node (lf 12013723795) (lf 1630343) (lf 3260781) (lf 12013723795)) (node (lf 1288047087694594070) (lf 16443416787) (lf 131955220676686) (lf 1288047087694594070)) (node (lf 15637749927) (lf 123709823844560) (lf 15637749927) (lf 15637749927))) (node (node (lf 11476770955) (lf 1126003273486450858) (lf 3482023) (lf 11476770955)) (node (lf 10671546515) (lf 7315496973) (lf 113259361976336) (lf 10671546515)) (node (lf 35736342749209) (lf 15101272265) (lf 35736342749209) (lf 35736342749209)) (node (lf 15906218155) (lf 130857051930790) (lf 15906218155) (lf 15906218155))) (node (node (lf 1171471) (lf 103916399599773) (lf 3359023) (lf 1171471)) (node (lf 50031738740763) (lf 1071970524325265550) (lf 86871887822876) (lf 50031738740763)) (node (lf 88521357631633) (lf 53332555816989) (lf 88521357631633) (lf 88521357631633)) (node (lf 35737416622097) (lf 1958063) (lf 35737416622097) (lf 35737416622097))) (node (node (lf 96217938911367) (lf 12953559217) (lf 3547567) (lf 96217938911367)) (node (lf 8043618172539944263826) (lf 123709085524113) (lf 105564793733166) (lf 8043618172539944263826)) (node (lf 8264866511433774596240) (lf 139103322218653) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 8855301943827497320616) (lf 137455329886418) (lf 8855301943827497320616) (lf 8855301943827497320616)))) (node (node (node (lf 10134610055) (lf 1482905) (lf 1711436585662906428) (lf 10134610055)) (node (lf 14161436819) (lf 15638012103) (lf 3252619) (lf 14161436819)) (node (lf 88521357615255) (lf 16443482325) (lf 131956025983066) (lf 88521357615255)) (node (lf 1384585) (lf 1013430876934635680) (lf 1384585) (lf 1384585))) (node (node (lf 11476885643) (lf 1548349) (lf 3162383) (lf 11476885643)) (node (lf 10671546503) (lf 13758980237) (lf 131951059927056) (lf 10671546503)) (node (lf 53330676293663) (lf 123709622395033) (lf 53330676293663) (lf 53330676293663)) (node (lf 15906218125) (lf 131957033337000) (lf 15906218125) (lf 15906218125))) (node (node (lf 25840603750407) (lf 139101174472885) (lf 3522863) (lf 25840603750407)) (node (lf 102814874558611) (lf 62127843434513) (lf 119857237147676) (lf 102814874558611)) (node (lf 106113677910169) (lf 123709890977997) (lf 106113677910169) (lf 106113677910169)) (node (lf 62126769446953) (lf 1657386792259289136) (lf 62126769446953) (lf 62126769446953))) (node (node (lf 7600770206283894702214) (lf 178126521466952) (lf 3293523) (lf 7600770206283894702214)) (node (lf 85837127663781805736280076) (lf 8265082710607389065360) (lf 113262180548666) (lf 85837127663781805736280076)) (node (lf 1417385) (lf 8265136760400524181660) (lf 1417385) (lf 1417385)) (node (lf 12550840499) (lf 137454121795762) (lf 12550840499) (lf 12550840499)))) (node (node (node (lf 13356032135) (lf 12953493657) (lf 1139548161054703804) (lf 13356032135)) (node (lf 954862087519248530) (lf 15638143177) (lf 3416479) (lf 954862087519248530)) (node (lf 87971601760398) (lf 14497235142) (lf 138553498501216) (lf 87971601760398)) (node (lf 96218878664843) (lf 16040878279) (lf 96218878664843) (lf 96218878664843))) (node (node (lf 9887797121270329483274) (lf 68723570860061) (lf 3408159) (lf 9887797121270329483274)) (node (lf 7969714099905612644488) (lf 15906611405) (lf 102264782405656) (lf 7969714099905612644488)) (node (lf 35736342732817) (lf 1558295504352788506) (lf 35736342732817) (lf 35736342732817)) (node (lf 1360113478899417126) (lf 1639371844329504812) (lf 1360113478899417126) (lf 1360113478899417126))) (node (node (lf 113809185431691) (lf 7084401006900703232156) (lf 3391803) (lf 113809185431691)) (node (lf 120409073885339) (lf 123709085573321) (lf 138548935098396) (lf 120409073885339)) (node (lf 123708011454623) (lf 121510733455517) (lf 123708011454623) (lf 123708011454623)) (node (lf 106114751783081) (lf 1085498367919390896) (lf 106114751783081) (lf 106114751783081))) (node (node (lf 6493974569610265067656) (lf 14228750536) (lf 3539291) (lf 6493974569610265067656)) (node (lf 121508719763613) (lf 1745107) (lf 113262583201856) (lf 121508719763613)) (node (lf 161630893957126) (lf 1843297) (lf 161630893957126) (lf 161630893957126)) (node (lf 7852171285) (lf 16980549845) (lf 7852171285) (lf 7852171285))))) (node (node (node (node (lf 1204363) (lf 12685058197) (lf 2072827) (lf 1204363)) (node (lf 10134659219) (lf 13490512007) (lf 3514795) (lf 10134659219)) (node (lf 8117414155484147122316) (lf 14698569875) (lf 119860592590926) (lf 8117414155484147122316)) (node (lf 11879653543) (lf 123709890961569) (lf 11879653543) (lf 11879653543))) (node (node (lf 2885787659) (lf 1414163272303001626) (lf 3227907) (lf 2885787659)) (node (lf 10671562903) (lf 120410282221707) (lf 95667175669776) (lf 10671562903)) (node (lf 35736342749213) (lf 6510288921) (lf 35736342749213) (lf 35736342749213)) (node (lf 7315234829) (lf 130857454813350) (lf 7315234829) (lf 7315234829))) (node (node (lf 95118293082253) (lf 139101174472891) (lf 3326245) (lf 95118293082253)) (node (lf 50031738724379) (lf 1071971074416656582) (lf 1245208) (lf 50031738724379)) (node (lf 53330676293657) (lf 1126020317460381850) (lf 53330676293657) (lf 53330676293657)) (node (lf 1071953480082833550) (lf 16175194319) (lf 1071953480082833550) (lf 1071953480082833550))) (node (node (lf 96217938911371) (lf 175926223011872) (lf 3473729) (lf 96217938911371)) (node (lf 120409073868939) (lf 132506252353741) (lf 123155906297886) (lf 120409073868939)) (node (lf 123708011454621) (lf 123709890928797) (lf 123708011454621) (lf 123708011454621)) (node (lf 132504104607913) (lf 16846184627) (lf 132504104607913) (lf 132504104607913)))) (node (node (node (lf 4765048839) (lf 1368215) (lf 2056379) (lf 4765048839)) (node (lf 14161207443) (lf 1646665) (lf 3285391) (lf 14161207443)) (node (lf 1288047087694594062) (lf 14832836821) (lf 138552290541646) (lf 1288047087694594062)) (node (lf 1450153) (lf 123709823844512) (lf 1450153) (lf 1450153))) (node (node (lf 10403045515) (lf 1126003273486450842) (lf 3514795) (lf 10403045515)) (node (lf 10671546515) (lf 14027432139) (lf 119856431841296) (lf 10671546515)) (node (lf 53328528793625) (lf 15101272217) (lf 53328528793625) (lf 53328528793625)) (node (lf 11879686285) (lf 7584161833) (lf 11879686285) (lf 11879686285))) (node (node (lf 25840603766799) (lf 139100906021037) (lf 3408175) (lf 25840603766799)) (node (lf 87421711769747) (lf 1712209) (lf 102265050841116) (lf 87421711769747)) (node (lf 106113677910173) (lf 68725718605853) (lf 106113677910173) (lf 106113677910173)) (node (lf 62126769446959) (lf 16040714415) (lf 62126769446959) (lf 62126769446959))) (node (node (lf 113810124955783) (lf 12953559201) (lf 3342661) (lf 113810124955783)) (node (lf 8043618172539944263818) (lf 132505178546321) (lf 1425454) (lf 8043618172539944263818)) (node (lf 8265006124671624773784) (lf 139103053717661) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 8855234388183685070992) (lf 137455329886386) (lf 8855234388183685070992) (lf 8855234388183685070992)))) (node (node (node (lf 11208351879) (lf 1581225) (lf 1711436585126035516) (lf 11208351879)) (node (lf 15944596496403) (lf 14564335817) (lf 3187075) (lf 15944596496403)) (node (lf 88521357615247) (lf 14832803989) (lf 138553095848026) (lf 88521357615247)) (node (lf 1908905) (lf 16040927459) (lf 1908905) (lf 1908905))) (node (node (lf 13624369291) (lf 35738222026805) (lf 3391773) (lf 13624369291)) (node (lf 1302679) (lf 14832771277) (lf 138548129792016) (lf 1302679)) (node (lf 18143888220177) (lf 1008925627771322520) (lf 18143888220177) (lf 18143888220177)) (node (lf 8707709976289488486540) (lf 1941613) (lf 8707709976289488486540) (lf 8707709976289488486540))) (node (node (lf 43433863667727) (lf 106115557073053) (lf 3277107) (lf 43433863667727)) (node (lf 120407060603027) (lf 62128917192721) (lf 123155772080156) (lf 120407060603027)) (node (lf 123705863954585) (lf 139103322218715) (lf 123705863954585) (lf 123705863954585)) (node (lf 62126769446929) (lf 132507057660081) (lf 62126769446929) (lf 62126769446929))) (node (node (lf 7600842263877932630150) (lf 1679561) (lf 3359067) (lf 7600842263877932630150)) (node (lf 121506840682651) (lf 8855378520966094717072) (lf 119859250413626) (lf 121506840682651)) (node (lf 1482925) (lf 9298167940976811344028) (lf 1482925) (lf 1482925)) (node (lf 12550824083) (lf 2007157) (lf 12550824083) (lf 12550824083)))) (node (node (node (lf 84122371432583) (lf 12953395353) (lf 1139548161054572732) (lf 84122371432583)) (node (lf 1237015) (lf 14564270217) (lf 3383707) (lf 1237015)) (node (lf 87421510402190) (lf 14497235094) (lf 1966192) (lf 87421510402190)) (node (lf 102815948431499) (lf 16040878247) (lf 102815948431499) (lf 102815948431499))) (node (node (lf 95117487743115) (lf 68723839311901) (lf 3473695) (lf 95117487743115)) (node (lf 1269787) (lf 14832738445) (lf 105563317338136) (lf 1269787)) (node (lf 53328528777233) (lf 121510733439131) (lf 53328528777233) (lf 53328528777233)) (node (lf 1360113478899417102) (lf 1639378441399271468) (lf 1360113478899417102) (lf 1360113478899417102))) (node (node (lf 87420906365063) (lf 9298010295745849426076) (lf 3506491) (lf 87420906365063)) (node (lf 102815008776339) (lf 132505178595529) (lf 102265185058846) (lf 102815008776339)) (node (lf 88521223381137) (lf 139103053766861) (lf 88521223381137) (lf 88521223381137)) (node (lf 106114751783057) (lf 1085498367650955440) (lf 106114751783057) (lf 106114751783057))) (node (node (lf 7674566190327676371080) (lf 1630279) (lf 3318163) (lf 7674566190327676371080)) (node (lf 121506572181645) (lf 14295916691) (lf 119859653066816) (lf 121506572181645)) (node (lf 11745419399) (lf 1585320401323098192) (lf 11745419399) (lf 11745419399)) (node (lf 1482931) (lf 138554908508340) (lf 1482931) (lf 1482931))))))
set_option maxRecDepth 65536 in
private def p2546581 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13b60e881d709d9 0x13b425381cf0955 0x13b614b827c894f 0x118c21dc49f0875) (w 0x118a292c10d0a47 0xc9c2644527893e 0x10c4235451b8a36 0x9ac217846888d7)) (q (w 0xa5c19b45298882 0x14b6198827c8a57 0x1202297c49f0899 0x14ce08885318876) (w 0x113222dc49f08b5 0xa641da444d8a4e 0x6360c683b48a6b 0x13b229bc0330011))) (q (q (w 0x14ee1658539855e 0x110a29ec0370011 0x73c13544438862 0x14541a684da8a7f) (w 0x1144249843e8a83 0x151605483208a87 0xb322a3c0cd021d 0x4c4258453b8a76)) (q (w 0x2dc08f4549826a 0x153611d82648a97 0xf6a2a7c20507fd 0x154621183df0572) (w 0xc82009c0130045 0xc822a9c291052e 0x10722aac4250746 0x118a2abc1ab035a)))) (q (q (q (w 0xc2429c455988b6 0xd0c1c783910a73 0x148c0884345868a 0x29c08e455b84d2) (w 0x87e10f81788abb 0x121623484870909 0x124c239455f8706 0x124e175839288e7)) (q (w 0xe0a12ac25502f1 0x127423245618a62 0x36c00445638936 0x127c23b40db81ae) (w 0x117a2b3c4810acb 0x127422e4569885e 0x15a62b4847a88bb 0x9a22b5c5650931))) (q (q (w 0x344004455f8abe 0x10ac237456d819e 0xb1a13ac44704ea 0xd9413e442b8512) (w 0x6c4139444786d2 0x14b2237c2590842 0xc0c18e432b8656 0x114621684508a5b)) (q (w 0x3b22b7c4670382 0x9f2076c0ef000e 0x39400440ef85b2 0x7c411340e181c2) (w 0x1156218845485b3 0x9f22b8c1810421 0x127424d435f86be 0x15ce034811a8937))))) (q (q (q (q (w 0x114a0ecc1d902f1 0x10be22081c1085e 0x110607180df0011 0x8ca0ecc1dd03b1) (w 0x14bc24041dd8062 0x15d6242826888a7 0x222bbc067023d 0x15bc1344579806a)) (q (w 0x11c624f84708af7 0x127423c449f8902 0x15fe14482ca8afb 0xb0c2c0c473087d) (w 0x16160f282728b07 0xcc039458784b2 0xea039c2cb058e 0xee158835501da))) (q (q (w 0x3b60c083cd0755 0x13722c4c1810391 0x4422c5c23b0472 0x3e404e45298a52) (w 0x44207cc089062e 0xc7a2c6c1c10a86 0x7d4116458f85fe 0xa741ef45918482)) (q (w 0x10b42484593852e 0x14741a785108b2b 0xabc155451d89ae 0xb4018807c8b2f) (w 0xf6c15c83c2805b 0x52c08c459987be 0x1bc004459b814e 0x158e2b1826680df)))) (q (q (q (w 0x97a2cec1970541 0x2bc004425f8402 0x89a2d0c0b50b3f 0x68a2acc2670ab2) (w 0x168e11782330356 0x11360df844d04d1 0x7240e381a90349 0xb7e16f827c8b4b)) (q (w 0x119a218c43108c1 0xd7a216c491085a 0x82420d435b86b6 0xf5c1e0435f8842) (w 0x1b6036800887af 0x12d220dc29f0109 0x73c230c4f1039a 0x129c23044678372))) (q (q (w 0x1034181834688c3 0xf2c14482cc8923 0x10ae1e5842a89e3 0x9f22d3c35504f9) (w 0x14e419045a9861e 0xc4414f827c8a73 0xca4196827c8b57 0x16be0f882108b5b)) (q (w 0x3ba110c1750441 0x80413940ef85ba 0x106410483fe8b63 0x1066185838e8413) (w 0xbac13e45b3863e 0x16d602d811a85d7 0xe3a2dbc1f90421 0x8ca2dcc393056e)))))) (q (q (q (q (q (w 0x5ca2ddc42303f2 0xa5c1c7427584ea 0x56c08d45bd8722 0x15d41c045bf80b6) (w 0xddc13d83788b83 0xde6195854486ef 0xc7a2a2c31507d9 0x2022e1c3230526)) (q (w 0x7122e2c2b7057e 0x14c41c041df83be 0x2fc1a4810d0b8f 0xac41a145c98682) (w 0x7e41fa45cb868e 0x84c0ec45cd881e 0x173e24e843c83b3 0x174614c82910755))) (q (q (w 0xd0c1a080370551 0x174e11f82668553 0xe341c7816505ed 0xf0a2eac27b04f2) (w 0x33408645d7857a 0x11e62e784788bb3 0xcee066833b0bb2 0xcd619a833304f9)) (q (w 0x175a173c2e705d5 0xbae1ef83d90362 0x4322e7c5310709 0x103c21245db8182) (w 0x128409284b88bbb 0x20c0088022824b 0xa2419145df810a 0xb2c00b80728bc3)))) (q (q (q (w 0xce42b383808bc7 0x17960fc83ee8acf 0xe022f3c5cf0219 0x14c408745e9864e) (w 0xe940c683ac8bd7 0xc8c0558336831b 0x17c00445ed863a 0xb0424f83828bdf)) (q (w 0x11ee243847a893f 0xc7223bc52708ed 0x14408744878512 0x1442c1810e8a4f) (w 0x4e0c580128b07 0x8220c5c26308c1 0xd9c2ea4209862a 0xee1b5803a84c7))) (q (q (w 0x2214c4290001 0x11140b94001884e 0x109e24e843682e7 0x10d221bc46d0871) (w 0x125c2244435892e 0x624a80008873 0x11d2222c48f0919 0x11fc214444988fe)) (q (w 0xae615c83d68853 0x2201dc2bf0075 0x99a1ebc095051a 0x112422c44618472) (w 0x68a17dc1f305f6 0x24c2d14449806a 0xc2c2a24459800e 0xfbc18683f488db))))) (q (q (q (q (w 0x11d62c0810e861b 0xf1421242c5858a 0xb1c01982aa88ff 0x6c41e142ab8596) (w 0x9ca1e1c3d907be 0x81c04d43d984ae 0x4640818105010e 0xba40b28390810f)) (q (w 0x7940bc410386d6 0x123617c83f0840f 0xb54160c4750581 0x1082028c12b00a2) (w 0x2e40044475848e 0xc8c24ac0b1091f 0x12761828322892f 0xf722a2c28d0645))) (q (q (w 0x16060e58417076e 0x5e22eac52304cd 0x85c0bc45f183ce 0x17d602f811c8be7) (w 0x5e20abc1570ab9 0xee413a425384a6 0xbe418f42758776 0x30c1a783388773)) (q (w 0x414044809a8777 0x157600c83228113 0xc7a2fbc1410b81 0xdc413e45f9814e) (w 0xec41d245fb86de 0x9ca2fec285078a 0xa641ed45ff83d2 0xbf41f6460187ba)))) (q (q (q (w 0xc821fec40707fa 0xec41e146038156 0x221e1c3c504ee 0x2e42a24605811e) (w 0x181e142831c8a8b 0x182613384850701 0xe9a305c1830421 0x1772306c3ad052a)) (q (w 0x8e42fb45bb8b76 0x183e14683208bef 0x5e22b0c5610219 0xb9c1c846118312) (w 0x25604a84588c27 0xfe413a81d504c9 0x9d620b841507f6 0x11663098329071d))) (q (q (w 0x9f2308c2010c21 0x99a30ac36106ba 0x183a30bc48908d6 0xa1c1904619816a) (w 0x187605c860e8c37 0x13b618782b709d9 0xd0a30fc23b04cd 0x8ec13440d781ae)) (q (w 0x188e11d85c08c43 0xf0a2b1c5630829 0xacc1a043c3852e 0x6bc0844625857a) (w 0x18a60fc822e8c4f 0x18ae030805d0011 0x1782046c08d045d 0x96412a462d8162))))))) (q (q (q (q (q (q (w 0xc14058831e84ab 0xb6e16d82de8c5f 0xaaa16fc305063d 0xbf416d46318512) (w 0xa0614082aa8c67 0x35e206830701ad 0xc1e049808b0bc1 0x109231ac0ad0231)) (q (w 0x7942f846378816 0x18e60d481a28be3 0x181231dc0c70671 0xa2c19046058036) (w 0x188e1a586228517 0x182231ec23d082d 0x32c214463f864e 0xd9c13e40c98192))) (q (q (w 0x10a61c680cb86d6 0x17da320c40f08fd 0xc241f645f7869a 0xc3c2d343098622) (w 0x190e1a483808b4f 0x5e2322c25704a5 0x78c1ec464783c6 0x47400c832087b3)) (q (w 0x192e061810e8c93 0xd6e204835b0685 0x181618e86050641 0xb2a326c0b50011) (w 0x6b40bc45978b2e 0x14e629c82ca8c9f 0x130a328c30307e9 0x4f41344653828e)))) (q (q (q (w 0xa741d546558472 0x196614483ac8caf 0x109232dc28504f9 0xaf41ba465d880e) (w 0x178232fc41f083a 0x14e614484f10a72 0xa5614e82950641 0x600084330079)) (q (w 0xf600b80190759 0xc7a219c2850641 0xa02330c2ff061e 0x1882140c2770aa6) (w 0xc041ad4663839a 0xd9c077435b84fa 0x195a332c38f0726 0x5e2141c3cb0506))) (q (q (w 0x25c0794657836e 0xb542c14097818a 0x14c02b84a4818b 0x138c02784ac8ccf) (w 0xb541ea46678cce 0x19ae0e785288cd3 0x140427081330955 0x138c06084d28cdb)) (q (w 0x102c23a466f89ea 0x70c0d581a488eb 0x19e033806c834b 0xc361f7830d0a9d) (w 0x1b2338c3c90385 0x19c41e481c7033a 0x804116406d83b6 0x63c0c481c2833b))))) (q (q (q (q (w 0x19ce0a985f483b7 0xf02010c0210179 0x10740d182bd0792 0x155e2118557083e) (w 0x6b41e083c90345 0x108c13d83150842 0x24410845578aae 0x6760ff819c8ceb)) (q (w 0x19de16982d70a19 0x13761a5834d09b9 0x12e233cc30301e1 0xc9c261467b864e) (w 0x19fe06786348cfb 0xdac1c882bb0211 0x1a0606f86348577 0x17ba341c17f0421))) (q (q (w 0x6400445ef80b6 0x1a1e03b811e8d0b 0x85c344c21302f1 0x13541a885168d17) (w 0xc4118435189ba 0xdea118c0e30236 0x5e226ec38f0b72 0x1a3e0c7868d8352)) (q (w 0x107c20e82bd0781 0x12361fb848c8783 0x1a4613b827906f5 0x16f21a8c3510a39) (w 0x102c1e0451d8d22 0xba4176827c8783 0x5400d81c68b7b 0x1a4e13d82f48037)))) (q (q (q (w 0x2234ac035045d 0xb441c1406180c2 0x3a601b80e88d2f 0xed234cc3c507b9) (w 0x109234dc197053a 0x74302469d8796 0x19d431a401d8006 0x9ec17b4605815a)) (q (w 0xf342c4467584f2 0x71c01881c28b13 0x9dc19a84928d3f 0xb8417886668927) (w 0x1106220854a8d43 0x139a351c3cd0849 0x15262a484a50292 0xe4a1a2c3590689))) (q (q (w 0x5042af46a58b5a 0xcb42d3455f8472 0xae60d882b88b4f 0x19422a4c5490cd9) (w 0x2943394651881a 0x19661e58658814b 0x18c2336c0b90d05 0xf2c29c46318796)) (q (w 0x18fe0a3863e8a73 0x12da2aec0150ab9 0x1a2a339c50f05a6 0x7ec108468384ae) (w 0xed2354c0ad0d4f 0x46a1d3c3a70c1a 0x103421246ab81a2 0x1abe34f80088d5b)))))) (q (q (q (q (q (w 0xeee1dd856b0829 0x8ba06ac0d50011 0x9040bb85910892 0x8b6207822c8483) (w 0x16b2224c1f90619 0x78c345456b86d6 0x7e4116459184e6 0xc8c14985a8845b)) (q (w 0xac0db45a9863e 0x1ac60e884a48057 0x123619c848d0829 0x6760ce81db02f1) (w 0x6b40edc3cd0345 0xd401c84908d67 0x1ad606084d48923 0x10bc35bc10f0a8e))) (q (q (w 0x89c06084d8885f 0x1ae635b843d08ba 0x128235ac0cd0d69 0x4ee26c813f0276) (w 0x4fe06380cd0999 0x1aee095812f0961 0x150e0df85430a8d 0x150a229c453037d)) (q (w 0x16a41a14543809e 0x14b235ec3030b96 0x153a14bc291052e 0x73c13446bf8622) (w 0x1b0e093866a8d83 0xc601880290cad 0x119e23384a70a09 0x8b20f6c18f03d9)))) (q (q (q (w 0xeea0cfc243033e 0xfc211fc23f069e 0x78c13943bb83f2 0x8860bb8220894f) (w 0x195e066804f021d 0x6f40df800d02f9 0x6f606885b4801b 0x100e2b184030c11)) (q (w 0xe4c1c783670b79 0x123219ac103066a 0x1092246c49b0afa 0xd2c2b045b58792) (w 0x6bc08046c5819a 0x1b261a6863a8d8f 0x9f2365c3130211 0xc3c1ee8593057a))) (q (q (w 0xec417783de8b27 0xf7e02b854685df 0xab401381a70001 0x8a420b80a10146) (w 0x10c424d85db01ea 0x12242418443086e 0x129a000c0c1047a 0xe12013c17904aa)) (q (w 0x6ac13040a18a66 0x10f2051c22f0466 0x13c2c641a7891a 0x19dc2594255839a) (w 0xd2c169850684c3 0x19aa218c381070a 0x1624277443780ae 0x163602b8110894f))))) (q (q (q (q (w 0x12ba33bc2d10a15 0x145225bc4b70696 0x14fa061c4db0186 0x1b3634b8485890a) (w 0x12ca367c3490705 0x195c25941cd839a 0x9a40dd82288caf 0x220ddc46908be)) (q (w 0x1407546d18306 0x37c36846d38006 0x1b5e168851e8dab 0x1b66290834b0a25) (w 0x43a36dc12909a1 0x9ca36ec1290182 0x195c2744207840e 0x15c36e465789f6))) (q (q (w 0x13ec28584e909b2 0x15c09486b68dbb 0x13dc28384e509aa 0x13de2e786dc8253) (w 0x173e28f81d10965 0x70408786b109d5 0x4a2358c4550886 0x15c26f464b8c96)) (q (w 0x74425646dd89ea 0x192c26744ad8a1a 0x144a325c6b7099f 0x122422186578cae) (w 0x4d409784be8dbf 0x4d40a384ba8dc3 0x12f41ef84ba8dc7 0x1302261c4c10986)))) (q (q (q (w 0xb4427b46e5864e 0xc9c26144f78a3e 0xb4c19384a08987 0xb4e1c083830dca) (w 0x133a265c3270995 0x12f2267c4df0dba 0xd2c33944bd864e 0x143a26fc3850702)) (q (w 0x110c1ef84d30002 0xd2c26540018912 0x146a265c4df05a6 0xe041c186e505a2) (w 0x51425d44df86fa 0x4bc250451b8266 0x81a28dc51b094a 0x14c25742078c8a))) (q (q (w 0x7440e046738a0e 0x19ce28a84af0ce6 0x40408283170135 0xd2c2e385d88203) (w 0x95c0b18272820b 0x1b9e1e586ac8dbb 0x41627a81050a0d 0x28633382610141)) (q (w 0x137a27ac40d08fd 0x2fc1a4810d0a62 0xe8c19145318682 0x14c629883468747) (w 0x44408680570cdd 0x153c188852c8cdf 0x103418683f1073a 0xc2419b46e98606)))))))) (q (q (q (q (q (q (q (w 0xc8c18f8285073a 0xc0c3748309841a 0x1bae206837d0d5a 0x153c13d83150551) (w 0x1bae05d86ea8ddb 0x12041c284cb0cf9 0x199c130810f0876 0x41c08480bf02c6)) (q (w 0xcee151833a8ddf 0x12dc28b867d0861 0x192a218c2d30996 0x204244804d0886) (w 0xa7e192829f0702 0xd4421d84810bd1 0x3342b344b786fa 0x12dc26184cf0252))) (q (q (w 0x4bc05d837d06a2 0x1340f185c48997 0x110c26181110142 0x137c13b84890046) (w 0x10c377834906e6 0x84404f80b90012 0xc342f9839f04ae 0x84c04d83c506fa)) (q (w 0x95c13886c68987 0x12b616184ac8a2f 0xea40cc827f037e 0x9dc15e83b5036e) (w 0x95c1be86ef06e6 0x122422a82610cce 0x6de218848108e2 0xf5c14ac2950751)))) (q (q (q (w 0x12e025804304fa 0x6dc08780bf0a2d 0x137c24484430cce 0x6de12b86ef0692) (w 0x6dc0f181630bbd 0x1bbc1b982b704ee 0x8340bc82570096 0x26c26183eb0416)) (q (w 0x2ec1be83c50426 0x132c17e8305084a 0x12e375812f05f2 0xe741ff83110639) (w 0x84c184830d07e2 0x12c21280bb06fa 0x199c29984308097 0x143c3728104836f))) (q (q (w 0x98425681c0820b 0x10c37743098cce 0x13c00043d784ae 0x632584cf0252) (w 0x4a6107831b0759 0x9f4190839b0aa1 0xeb62fe81e5066e 0xc240f181630109)) (q (w 0x4c22a847104fe 0x9dc2448481031a 0xd241b982b709be 0x2402183ad07ae) (w 0x4a4108817b0306 0xf9426581790136 0xdf417c830505fa 0x108c09786eb0176))))) (q (q (q (q (w 0x12da009c2130096 0x78c02b81110dba 0x2ec0db810502f2 0xc441f94105825e) (w 0xa141d083370253 0x4c1088323063e 0x41404f80bb06fa 0x10c2009c6eb0426)) (q (w 0x58c05f86670bd6 0x95c0218273020e 0x12dc0008380836f 0x5e40f281b706a2) (w 0x241928313061e 0x18342a2831f066e 0xf9c1f4820b074e 0x41404f801303f6))) (q (q (w 0x1bac05d837d0426 0x85c0258423025e 0x12bc19d84a88003 0x444026804f059a) (w 0x4bc1be8351096e 0x10ac15983dc8027 0x12e17281e90c62 0x41634e83e90bc1)) (q (w 0x10c2f380bf020d 0xc4c18782cf04ae 0x12c19b80730026 0x121c192869b0506) (w 0xeac1f2800902f2 0xf2c34e82890cb2 0x4bc05d837d0372 0x2c405c820f0426)))) (q (q (q (w 0x4e3758001013e 0x41a0dbc2b706e5 0xf62021c2570086 0x178c108410782c6) (w 0x414144804b0c66 0x40dc83c70bc2 0x632025c6eb0026 0xa24140810587ca)) (q (w 0x6361e5869d0bc2 0x437580130096 0x12bc06684a88003 0x4e088810d009e) (w 0x123a000c2170001 0x90c0cf822f0116 0x7e4207824102f2 0x16dc1cf84488097))) (q (q (w 0x1774025804f881e 0x60dc8001042e 0x12e2e582a70b91 0xc82088c1f50481) (w 0xf1432e41e58512 0x3dc19f86d283eb 0xa060fa80008483 0xd6c2d582970101)) (q (w 0x78c01f80370066 0x14c4025831d07e2 0xc0c1ce849502f2 0x101c34e865d0ca2) (w 0x19dc2a04033813e 0x10ec2408381070a 0x2840bc81070cde 0x8340508033013e)))))) (q (q (q (q (q (w 0x84c203869d013e 0xff419b4033842e 0xc7c1918293073a 0x122405f86b0807f) (w 0x5b433383850086 0x134a021c37d04c2 0xa7c27b8507069a 0x9c40da8043020e)) (q (w 0x10e12c846f0842 0xdd41c081070dbd 0x9dc0bc80430692 0x242aa83370a56) (w 0x1a74108817b0306 0x26c1818217080e 0xfc182821305fa 0xa52021c37d0cba))) (q (q (w 0x107415e827d050a 0xf8c0bc8259083e 0xbf4021820b07d6 0x84c10b8033007e) (w 0xa0409780bb06fa 0xce000865d080e 0xc7c1918293066d 0xce19380328087)) (q (w 0x60c00480950085 0x110c086809f0b6e 0x11d41a483810912 0xdf40dc86b30aae) (w 0x8bc01a80bf0cba 0x91c116840b03f2 0x18bc30e80088097 0x4bc05d804b064a)))) (q (q (q (w 0x102c0fc822f006a 0x22025c247045a 0x20623a82730482 0x13a4000804b0065) (w 0x79c1d985988003 0xacc155403382ea 0xa241e3842b0d32 0x6b404980808097)) (q (w 0x8b42e6822f0352 0x91c20581f9033e 0x2560d881ee8103 0x1352050c219098d) (w 0x5e205dc5db0bb2 0x2820b6c009033e 0x51426340018002 0x5d620084148143))) (q (q (w 0x1a7420680b70319 0x3442b941a98002 0x78e05985f48363 0x17bc0f3c0b70239) (w 0x90633f80088417 0x40212cc001029e 0x34408d80290d06 0x53c33f82190426)) (q (w 0xf141f3803c8237 0x189c139403d88fe 0x9dc1b9817904ae 0x157417e83370136) (w 0x864109837d0642 0x464069867f042e 0x53c059811d0032 0x34e000811b04b2))))) (q (q (q (q (w 0x4a208dc0b70001 0x4a619180430742 0x7ec182862f0422 0x46c10c837d0012) (w 0x136431e852084b3 0xeb2140c4830936 0xf6c17a839904f6 0xa041db83dd0c02)) (q (w 0x14e2141c351078a 0x9ec021406980d2 0xf7430083e905ea 0xa0414183b70422) (w 0xd441e282710432 0x13ec141c47f081a 0xd4410c813b0702 0x34c1be847f081a))) (q (q (w 0x1a4109821702f2 0xa56000811b04b2 0xa5421882830979 0x11fc206817900d2) (w 0x85c109800106fa 0x46c10c80d30276 0x39435e428384b2 0xe7c18640e5881a)) (q (w 0xd401542958422 0xedc0bc80310a96 0x3941a884310502 0x41be84fb0352) (w 0x34c09d82170426 0x46c138826f0432 0x1512015c28304b2 0x60c108847f07d2)))) (q (q (q (w 0xc6000802b0166 0x1a6c072c3eb0751 0xc430e828d0a8a 0xac05981830422) (w 0xc1c004402b8002 0x1512018c02f00ee 0xbc01880050cf2 0x6e405b8119023a)) (q (w 0xae01580d30002 0x1f4041829b0045 0x18bc094860480ef 0x2dc10581fb060a) (w 0xac0ac821906fa 0x95c2c2402b8002 0x464018811c80fb 0x103c1dd4031816e))) (q (q (w 0x34e0dc84668167 0xbba08dc40f0bc9 0x5340de4129878a 0x6761e6819c8353) (w 0x1af20afc15f0669 0x9e434941bd881a 0x966161850a84af 0x90c0cf86d5045d)) (q (w 0x103c0fc85b70d16 0xae000802b016e 0x8b413982310c71 0x1b520cfc407048e) (w 0x16dc116822f006a 0x2dc123840b03f2 0x19cc36484d88463 0x197c1f1821102f6))))))) (q (q (q (q (q (q (w 0x120422a856504de 0x98427d83850912 0x1a7417c830305fa 0x53c09080b7007e) (w 0x4118815502b2 0xac32e840706fa 0x12040c682d28487 0x19f4364834d0aca)) (q (w 0x12f418f82f90606 0x8c412183250cf6 0x53c09080b70056 0x556000815502b2) (w 0x5520acc0c709b1 0x9ca0aac02b03ea 0xf8c12d841d012a 0x5c181821101e2))) (q (q (w 0xbc2f780090aba 0x85c05b8119023a 0xc1401f4017880e 0x2dc32e819f002e) (w 0x161c345403f8432 0x40158155007e 0x1464000c1b906fa 0x146201fc15d0057)) (q (w 0xe7c108409582ba 0xd5c075808b0102 0xd40d181ad08ea 0x91c0fc822d045e) (w 0x7ec0744081880e 0x3ae1fa83430682 0x5561b386cb071d 0x12ea0cfc12b0945)))) (q (q (q (w 0x41c1294125824a 0x494091819e835b 0xe3c1998612833f 0xe4c20d85de8463) (w 0x8b434682728487 0xe9a123c213048e 0x6b2129c181079a 0x6920d6c591042e)) (q (w 0x6041e682730d3e 0x1a9c03641a583b2 0xf4108406d8b42 0xf140c081c70036) (w 0xa5c1c9401b83c2 0xaea01ec32d0a3a 0x2262d6836b0112 0x44405c80b102d9))) (q (q (w 0x103c1e6804f042e 0x10341a0404f8bba 0xd3c24641118606 0x30435c81f10a26) (w 0x136435b843d047a 0x8f4060822682db 0xb74082848684df 0x63405c80730716)) (q (w 0x41620684230512 0x8341f6839d0645 0xc0c140c6e90dda 0x109434e866702da) (w 0x19a41a781748507 0x142c289823d03a2 0x126c2ca84d90966 0x199c35b843d087e))))) (q (q (q (q (w 0x13ec141840d020a 0x48428c816b09d2 0x13c2778001012a 0x84204ac5210a3e) (w 0x94c34f83e7092a 0x6041e6821704e2 0x16ca04ac0950d46 0x41617485bd0b5a)) (q (w 0x15720bac123098d 0xa0e01780050cf2 0xc8c1d086bf07e5 0xc14302862f03f6) (w 0x47401782830012 0x632141c0b70232 0xa2437383ab041e 0x304062418d8796))) (q (q (w 0xeac26c84b304fe 0x13ec0b684230a16 0x31628f84e90cce 0x31427d817b085d) (w 0x199c274819f0b9e 0x103414040c58a42 0x9620b6c6ad0606 0x44a12cc43f08e6)) (q (w 0x9fc27d82590d6a 0x16f42d682fd063a 0x27c05c8077009a 0x90c16782e9020a) (w 0x191c139825f0366 0x85c10c821309d2 0x31427780010a32 0xf41da818d02da)))) (q (q (q (w 0x86410b82830a32 0x25402784ef0002 0x8ac0d5825e807b 0xf340ec82730386) (w 0x25401e81810d46 0xae01584ee807b 0xf403bc1670a31 0x84204ac4ef0002)) (q (w 0x60c146869b01ca 0x24062c55d0c1e 0x19fc08c80d1023a 0x9dc31840e5816e) (w 0x1b9c0c683b50a6a 0x636219827c820b 0x83404d82bb0b5a 0x153c1f6830d060a))) (q (q (w 0x76619c85128367 0xd2421e822b8afa 0xbe405f81090226 0x2c41f881010136) (w 0x4060aa809f041a 0x40419183eb0529 0x5542a781b3073a 0x84c13681ef035e)) (q (w 0x5b407286670432 0x4062128217020a 0x16b4082c60704f9 0xe9c04d83e50576) (w 0x26e211820f0162 0x22419085b90cb5 0x6bc08081550136 0x1464322827303de)))))) (q (q (q (q (q (w 0x85c27482190426 0x6b427780e50002 0x125201ec03d012a 0x8440d282710d3e) (w 0x85c12983e7009e 0xf40c086a3079a 0x2260728282807b 0x1a2201fc03f09dd)) (q (w 0x15fc333409580fa 0x26e1e2804d0d42 0x177c1ee81b504bd 0x17fc0f4812905e2) (w 0x111422b40e5878a 0xab40fe81f3077a 0x25c20b84150336 0xd3c11480f501e6))) (q (q (w 0x1364263823d04de 0x126c35a85130a42 0x1adc21e842708ba 0x26c27480f389f6) (w 0xf44015816902d6 0x1dc01f812109de 0xa0a000c4ef0002 0xf140198213040e)) (q (w 0x13a40cf80f2807f 0xac10c80e50136 0x4277803307a2 0xfc04a83c50d5a) (w 0x13c01986ad0002 0x18b2000c03d078a 0x2403a8033860a 0x9cc03d801b00da)))) (q (q (q (w 0x5e432781ab0d32 0x71c34f82170426 0x7841e481810ce2 0x3aa000c03d0002) (w 0x6e203830306ae 0x49426681370949 0x85c123403d833e 0x40408636807f)) (q (w 0x13e015816702ba 0xd041ce8037092d 0xc0c1ab801b0686 0x10e4245401b880e) (w 0x3c1df83af02fa 0xa9433483d30382 0x165422885830336 0xb542a1800f80a2))) (q (q (w 0x12cc066843f03a2 0x147c28584e9098e 0x13ec00d85130cae 0x1974203869d0cce) (w 0x5a40b5804f09de 0x104c090815d02ce 0x181201bc02b0002 0x2dc00b83050746)) (q (w 0x9e10b8026802f 0xb542a1800f087d 0x144c32b85cf0d6a 0x142c27484c70966) (w 0x86400d803d0a3e 0x5c33384fb0826 0xdc01f84ef0cba 0x4203802b0d3a))))) (q (q (q (q (w 0x9cc15c8420801f 0x5e1b6825b0722 0x101c00b8027001d 0x401580370426) (w 0x5e1e6865c801f 0x40fa8001001e 0xfc418880428003 0xc1431781fb0162)) (q (w 0x1b8437184e0801f 0x9e0a284aa8037 0xd02015c14d0c69 0x113201bc3430a7a) (w 0x8cc1178199046a 0x38c06c84cc807f 0x13e24283848087 0x10141ea842d0a7d))) (q (q (w 0x9c25f4051839e 0x1b636d84e0804f 0x5ca03ac325063d 0x8dc0058059086a) (w 0x1a5c0eb81d503a6 0x9ac13385d90a8e 0x159423584430902 0x2e066833908fa)) (q (w 0x133202cc3cf0599 0x1b60368141026a 0x138a03bc1350a05 0xd0a03dc4fd026a) (w 0x8e431f408186c6 0xfcc20386be812b 0x8ec201409b87ea 0x22075c34b01cb)))) (q (q (q (w 0xb6c16340f385fe 0x24404983f481eb 0x5240a384a08203 0x20620480808213) (w 0x472092c46904cd 0xf3c2d2412982a2 0x12ca038c17f00e2 0xeaa09bc4e90262)) (q (w 0xfd20a2c3cb0d36 0x62a0aac1fb060a 0x15ba0b4c1cb038a 0x12720b5c53f039e) (w 0x7720b6c009092a 0x5ce22081f901c6 0xc841f4839b0421 0xbf4243417d863e))) (q (q (w 0xc6105803082ff 0x62e21582b10c61 0xaa20cdc13d0941 0x67e206827b0602) (w 0x69609c81430945 0x12e20d6c0af05bd 0x50c264419b8336 0x196c29641af896a)) (q (w 0x6d6065838e8367 0x16fa0e2c0b50c91 0x108c0b441d181c6 0x108c0be82ea82d3) (w 0xce433941d3880e 0x9ac231852f0aca 0x162410884ef02f6 0xbe41a481d302d2))))))))) (q (q (q (q (q (q (q (q (w 0xd4281831f07d2 0x45418f830501e2 0x5440ad815d022e 0x2fc20783930242) (w 0x3c40578660822b 0x154c13e411789ba 0x45c1b380cf0c9a 0x66a08bc2b70712)) (q (w 0xbc0f34169834a 0xe242078407022e 0xc143424115822a 0x168418f8321023e) (w 0x18ec2684117822a 0x118c13584f309fe 0x704227852f0afa 0x844175817b01a6))) (q (q (w 0xfa402684ef02fa 0xc7c08f857705f2 0x103c2118349016e 0xe2409084070b7e) (w 0x45e08b811502ba 0x45c08fc0b70231 0x54408f4117822a 0x1ada08ac115022e)) (q (w 0x45e2c584e90baa 0x5600c80150641 0x1174114823d09b1 0x6635a80bb087a) (w 0x10ec231858b04cd 0x66401d837a82bb 0x117c23d81d88077 0xbe4185803b0452)))) (q (q (q (w 0xfa400e82108077 0x18bc247831f0012 0x27c01d831e803b 0x45c026815d0176) (w 0x103c20383490b16 0x140a01dc4e90d6a 0x7401d81178002 0x103c27d81150242)) (q (w 0x13a412c8012803b 0xbc4167840f0d42 0x4c409384a28027 0x15c0ef84ee8077) (w 0x140c28582c3009a 0x10fc0ae819908e6 0x148427480bb0032 0x5d60ba84e882bb))) (q (q (w 0x7840cdc6210a05 0x6040e184630396 0x64277843b0332 0x108c27480130176) (w 0xf4290840f09f6 0x1362009c40705e2 0x4c17b815d02ea 0x9fc04f84fb0156)) (q (w 0xb3c185831d063e 0x741c985b909ba 0x103c20384230d22 0x33419c4013822a) (w 0x762ec84790033 0xe2417583b10195 0x2ee1b382e70726 0x140c28f823b04e9))))) (q (q (q (q (w 0x10f421d849b08c6 0x149c259415d8bb2 0xbe400c847d0886 0x3340ae809f063e) (w 0x10a4147850b0a26 0xe240b3816509d2 0x4c05d83490242 0x4562118407022a)) (q (w 0xa4418e83e50749 0x16f421182f70532 0xdac1b381150726 0x108c20380130176) (w 0x103c27d84070a42 0x131c11d863e8027 0x5f205dc5190a06 0xd2405d4115816e))) (q (q (w 0x4c1bb814f0296 0x95c0db415d880e 0x46400a856c82cf 0x15320bac0a7023a) (w 0x108c23184990b02 0x5d405d41b78476 0x101c0ae83770692 0x45417541758026)) (q (w 0xc7a08ac4070846 0x95c18581a90b3e 0x71408a82b706e6 0x101c009837702ba) (w 0x5f208ac4070a42 0x10ec0db415d8156 0x140c25980cd0a4e 0xd24285851309d2)))) (q (q (q (w 0x6de08a812102fb 0x13a425980cd0a4d 0x146416984890886 0x40db41c18a26) (w 0x6de203801302ce 0x5f62a4816702f9 0x5f20aec15d0175 0x5f62038013022a)) (q (w 0x142c2f8821d0381 0x131435d84e68383 0x8742f841c38a36 0x175c1ee81c10386) (w 0xd240db817d00fa 0x4c0b3811506ee 0x101c29084070846 0x1ee03d850880fb))) (q (q (w 0x13fa03bc0770a31 0x1dc2744115826a 0xbac1a4815c82cf 0x57600984070846) (w 0xc2c18f80ab0175 0xd240ae82b706e6 0x5e205dc013080e 0x58c2d88599032e)) (q (w 0x101c21181e9020e 0x57405d852082bb 0x101c009837700fa 0x140c0a484b280fb) (w 0xee411540bb8a32 0x1a5c2b08483013e 0x144c28f80cd05a2 0x57628c850b09d2)))))) (q (q (q (q (q (w 0x57208ac11509c9 0x1f41a4817502ce 0x57620385210026 0x71400480d1023d) (w 0x620a7c1ad029e 0x120418f856505f2 0xb443628383013e 0x146427485130a3e)) (q (w 0xddc1a4814f0a16 0x41c10f414f880e 0x29c0504107843a 0x3440d481190966) (w 0x6b40e285190012 0x41c25940a18242 0x13a40978133098e 0xddc0a780a10a32))) (q (q (w 0x1f40ae8521080e 0x103c27d84070026 0x89c04b82fa8027 0x119422d84270456) (w 0x31c1fd83f908c6 0x8ec26c85630c3e 0x144c28184c70196 0xd24197832d0a42)) (q (w 0x1f628c8013080e 0x140c263813909b1 0x4c197832d0196 0x138203ec07d0a32) (w 0x25e26884bf0246 0x286274812709b1 0x4b425c4097812e 0x1f6000807c820f)))) (q (q (q (w 0xe04244846b0335 0x12ca091c3250692 0x140c0048149014a 0x29c08c80d1019e) (w 0x194c27f40a58242 0x140c0a384c6825f 0xddc09180a5814a 0x164c0e5852106fa)) (q (w 0xdf41b982b70846 0x101c03e8013061e 0x18c0a680828247 0x75c0e584ef0966) (w 0x140c28f8623039e 0x148405283250a26 0xafc15b83770246 0x4c187837d06e6))) (q (q (w 0x140a031c40700fa 0xe04244846b0c3e 0x1484052c37d02ce 0xc94203834900c6) (w 0x13ec000807d0026 0x18e23f8013881e 0x12cc31d84770cc5 0x7c40d3407d89b2)) (q (w 0x15c09386b907be 0x8ec09f84e909b2 0x4ce16c848c8247 0x52613b827906e5) (w 0x12c20a6c0130849 0x42608484c50286 0x11ec22181bb0a8d 0x53e066801908fa))))) (q (q (q (q (w 0x118c232845b0265 0x60430e86ae8267 0x642b4822882bb 0x1f42774163819a) (w 0x54417c85030d46 0xd2405b8089063e 0x22203ec2230026 0x18c111807d0242)) (q (w 0x1f40ad808880fb 0x1f627480630446 0x48c0bac6a309dd 0x15c25341238692) (w 0xc8404f8113009a 0x66421e80cb050a 0x41417c81630456 0x8ec091836706d6))) (q (q (w 0x33408580130692 0x144c03e850b0a06 0x484075851880fb 0x100a075c2230112) (w 0x3ac28c84e9026a 0x144c28183490476 0x13a203ec06300fa 0x403e40198032)) (q (w 0x147c0e7826480fb 0x140c0ac823b0266 0x1f603e852081d7 0x1a8c277847f01d5) (w 0x15ac28980130692 0x49c08340eb80fa 0x3ae00080ea820f 0x226111814b0111)))) (q (q (q (w 0x18c04480a50a31 0xcdc1bb83250692 0x1f40758149061e 0x2261ef84e880fb) (w 0x2dc2a580f70239 0x1484000807c814b 0xa1405b832080fb 0x138a075c07d088e)) (q (w 0x1b0207bc507003a 0x1384275846b0472 0xce400e847d099a 0x10dc28a401d827e) (w 0x13bc00e84ff09ca 0xc8404f80f70d46 0x76082828505f2 0x48401e82ed0725))) (q (q (w 0xa14301401d803a 0x3ac031801d007b 0x111c1b283690692 0x7603e801306da) (w 0x492075c28706f1 0x137c28084d70472 0xce42b2847b0902 0x5c402d854b017e)) (q (w 0x1a8c018800905f2 0x18640d680b7063e 0x13e028804e81ef 0x1464130855f09b6) (w 0xc40a980d30a06 0x186407b86a309de 0x73c0ba4051835a 0x144428a82d10abe))))))) (q (q (q (q (q (q (w 0x142c02884ff09aa 0x6b4351803080a3 0xd2402881210c32 0x146031801d0026) (w 0x2dc19082850bf5 0x1462028c07d00a2 0x110c044406d80da 0xbe40a7800a8113)) (q (w 0x2ac004831f004a 0x18fc260861d0c5e 0x138c03d850d0472 0x2e28484fd09a6) (w 0x9626c8095098d 0x120434b846109b5 0xce423e856508d6 0x94055831f05f2))) (q (q (w 0x2c09f85190a06 0x185c34b400b80da 0x135428885150472 0x1b4005850709fe) (w 0x14400e834900c6 0x9604484888017 0x120426f80ab0319 0xbe428c80190aca)) (q (w 0x1f41b8836f020a 0x180c26240198692 0x139c2fd812d050a 0xf42fd407b8a02) (w 0x1f400c807b0036 0x18c0058051003a 0x13bc1e6815c8017 0x18bc13581cb039e)))) (q (q (q (w 0x45434b848908d6 0x141c27f85110a2a 0x7402880630016 0x2e430d400b8692) (w 0x42401385008033 0x2e000800a803b 0x1462013c32d088d 0x9c28c403d86da)) (q (w 0x17da028c07d0016 0x140c26c851f039e 0xc9402886a309de 0x146005801300c6) (w 0x13540a082390c11 0x9c02884ff0a22 0x2c192807d0692 0xf603e803d00a3))) (q (q (w 0x3b41c0848509dd 0x13f428684c1028e 0x1704112845280f7 0x984084856706fe) (w 0x1342f782f901a6 0xd2405b80a50b52 0x1b8c01283808113 0x13bc28183490112)) (q (w 0xa4c007807b01da 0x4c1a48337053a 0x2c195830f064a 0x1441b8836d00c6) (w 0x13ba007c03d00fa 0xa4c09786cd01da 0x14542fd832b053a 0x3c28384ff0a22))))) (q (q (q (q (w 0x18c028836d06e2 0x4005807d0692 0x174c24684648017 0x3e26d84eb0186) (w 0x2fc2748057007d 0x9a4232848d0a16 0x1484281800f039e 0x8d434a822c801f)) (q (w 0x7e40048173001e 0x1374090862f0c3a 0x2c27d86a309de 0x961bb80130692) (w 0x1a0401880b70c15 0xd411081a2807b 0x3c11a822d045e 0x1a8c27781f9007a))) (q (q (w 0x4c1a4800b09f6 0xddc0318025070e 0x240e884a0801f 0x69201fc139027a) (w 0x12e400480430b7e 0x5a201fc10b007e 0xfc05a811d00be 0x4e4266403f8d02)) (q (w 0x140c083803f0976 0xddc0128387001e 0x3e005806309f6 0x17740fc80ab0529) (w 0x4c00584fb001e 0x960508502801f 0xca418e839d0299 0x4c007830b08da)))) (q (q (q (w 0x13ea007c51306ee 0x4007403f8016 0x10e0b98008801f 0x2411081a10339) (w 0x19b410880b10156 0x16da028c1f90302 0x35203dc1830172 0x1f61168629006a)) (q (w 0x412044c32f0725 0x2561b3836b0ad6 0x14bc23182650a05 0xb40698667037e) (w 0x5e40cc81ed032a 0x93407e84ef0466 0x1f406c82350492 0xc8403d80b702da))) (q (q (w 0x32c04a828507d6 0x1f204ac6a30ad6 0x28603d811b0412 0x14427d4095812a) (w 0x199c226850280a3 0xb427780d30a92 0xf40f681950332 0x3f40b685bb02f2)) (q (w 0x8d407d8249049a 0x1ec2ee807d073a 0x13ec04a805103f2 0x4c005800f00c6) (w 0x2c00984fb0142 0x15d4281402d801e 0x91403e403d8706 0xb4009800b09f6)))))) (q (q (q (q (q (w 0x1ec27d400f801e 0x2ca005c00f0016 0x147a007c30b062a 0x140a016c4d90d86) (w 0xf2028c4d90282 0x1464069813b04c2 0x642bc403d810a 0x111c0138629045a)) (q (w 0x660aa811b0412 0x199c281802d09d1 0x5e40ca82a10b7a 0x2ac11083c10496) (w 0xc841f084ef013e 0x4141cb862f0086 0x111c013807b050a 0xda400c83cd078a))) (q (q (w 0x1774007800b0026 0xd41164019807e 0x5bc01e40278c52 0x5e40c781950436) (w 0x9c11a824b049e 0x1ec021800909de 0xadc00583490d46 0x19040078375057e)) (q (w 0x66009803f0032 0x1c0aa839d02d9 0x4c2ee8019000a 0x3ac1104019807e) (w 0x9c336827d0346 0xdc4128807d045a 0xfc0fc800f0032 0x2e000800b0026)))) (q (q (q (w 0x60410881f10ab1 0x151c291861e801f 0x6602e82ca8027 0x2f2016c0b90515) (w 0x8ca01ac38f01f2 0x12fa01ec1f70116 0x10e255803f8256 0x1842031c59700b1)) (q (w 0x16dc2dd86290356 0x11e419e407b881e 0x21615782a880fb 0x1f6066807d0a8d) (w 0x934133812709a5 0x19d40434095846a 0x124c06582308143 0x27618b809c814b))) (q (q (w 0xd0a052c1610149 0x99a058c34101d2 0x1b8428040b38a4a 0x22e045808c8187) (w 0x30a046c26305e5 0x6c26284e7025a 0x30e1e3850a8037 0xb2a06ac15b0415)) (q (w 0x1772074c2cd055e 0x6ac04540c38186 0x22c00440eb807a 0x124406485068117) (w 0x32604f84e3021a 0xee274803b0a05 0x76a045c40f0115 0x1c207803d01d6))))) (q (q (q (q (w 0x1ec1cf8100807b 0x7e4207803d0422 0x8441cf85dc807b 0x7e430540eb83f2) (w 0x134c11f84e281db 0x93c28384fd0a1e 0x36407180e70796 0x3b40048179004e)) (q (w 0x1ec2ee803d0002 0x173417c82110312 0x3ac1f7820507ee 0x25206cc1f9081e) (w 0x49c086843b08c6 0x2fc27e84d309c6 0x93c0fc824d0146 0xf2c207800102ee))) (q (q (w 0x38c3264095813e 0x93c12680a3012a 0x7e4207800102ee 0x2dc06c4095807a) (w 0x324225800c8147 0x15405f85bb0332 0x10ec297855b021a 0x9942608463025a)) (q (w 0x240e781850436 0x143427e817909c6 0x8041e683cb09de 0x8d404f803d0002) (w 0x30c2ee80d9012a 0x3606c80b90146 0x3401380b90115 0x3d2006c40f01b2)))) (q (q (q (w 0x640394027878e 0xf629f84ee8033 0x5ca015c0cf0055 0xf3c03140558006) (w 0x66001801880c7 0xb22039c2790119 0x22e17180650796 0x1ca02ac40f00a9)) (q (w 0xa240a2407384f6 0x13ec2c58502811b 0x8ec36c8402812b 0x2e606e83448147) (w 0xb8c2de82f100e5 0x1ce08186a50b5a 0x140a061c2030179 0x29401f40c9825a))) (q (q (w 0x294250403f8956 0xfe01f812d0262 0x29630f85230bb1 0x9f2001c00300e1) (w 0x62c005407181d2 0xb6c276817e81b3 0x1c206cc00b01b2 0x1c624382fd0512)) (q (w 0x902039c16500e5 0x127a06ec1e30352 0xd1c1a182a30692 0x1204367834081cf) (w 0x43c160843b0546 0x15c2073c0e7017e 0xe403140e983fe 0x4b4250405980b2)))))))) (q (q (q (q (q (q (q (w 0x4c425d4063894a 0x212031c0630286 0xfc2042c1110606 0x5a428140918122) (w 0x3b6068811881d7 0x3d6047862b09e1 0x125207bc04d0cd5 0x18c07b40f980d6)) (q (w 0x2ac000809f0a06 0x6bc29440f789de 0x2ac04f80f70a0a 0x427780d3009a) (w 0x13a407a80f9004e 0x10a013c4f105fa 0x1744038404380c6 0x5ec12a84b280e3))) (q (q (w 0x4021811700e2 0xc6405583cb0596 0x722021c09f09d2 0xf2c0048039041e) (w 0x13bc0478319005a 0x23c29b80270086 0x9e0138319005a 0x23c18c802d0011)) (q (w 0xe61c9801a805b 0x1c416540438242 0x17410783190796 0x2dc18d802d004e) (w 0x14ea013c48703ca 0xf2c14480270652 0x25c0398062805b 0x4ac270405d8036)))) (q (q (q (w 0x18e03184bf0956 0x1c002802b0d0d 0x17e2003c0ad019e 0x604354402b865e) (w 0x23e20786a280e3 0xea055c4110171 0xd0a01fc549007e 0x1f2056c40d0606)) (q (w 0x7c061407d85f2 0x15ac04340b98152 0x2a401040878652 0xc1404840218662) (w 0x19e03384ee8123 0x2ea01ac32f0069 0x4402f80350002 0x85409080b50232))) (q (q (w 0x4605a8121023a 0x131c28181430965 0x44000812103c6 0xd603980628023) (w 0x9f40bc82870b39 0x1fa023c049008e 0x56090801f002a 0x48400a83930a91)) (q (w 0x48401c80110002 0x10a00ac0110002 0x8201cc0110002 0x861ca80cb01fe) (w 0x2e405e8099008d 0x2a40108549003e 0x409080150072 0xe4c03640158022))))) (q (q (q (q (w 0x440008121002a 0x860008166802b 0x560088015065e 0x5400d8035012d) (w 0x6d200ac0110002 0x18c2a4803b065e 0xa6c00880010242 0x1cc04b4039802a)) (q (w 0x401c801f0036 0x324274401b8022 0x7e26380110002 0xe60e3868f0391) (w 0x3bc1c783590015 0x2a405e80150132 0x6c090801f065e 0x5404e838e802b))) (q (q (w 0x2a419780c3017a 0x6c0028121003e 0xe3a002c0110042 0x841ac8121065e) (w 0x460108001006a 0x4400ac0010049 0x384090811e8023 0x26a008c011000a)) (q (w 0x14200dc6050742 0x37200fc5190002 0x8a01ac01f0242 0x8e03f80830322) (w 0x1400481210cfd 0x29c09080ed0087 0x7c01a8001003a 0x1994005838e803b)))) (q (q (q (w 0x1a9201ac5ad003f 0x11404340478242 0xe54004832f01a2 0x14090836b0cfe) (w 0x419780ea808b 0x14600080ea8093 0x12609080490725 0x1160248045008d)) (q (w 0x2c2cd84590141 0x3440d886ab0052 0xa602281210086 0xbc07880930055) (w 0x14405381570232 0x7400881210052 0x16f407985f88053 0xcbc1c9832f000a))) (q (q (w 0x4e4281402b8242 0x2c1c8402f89b2 0xad401140438242 0x14090832d0b5a) (w 0x10c032808b0726 0x163a015c02b0242 0x142de8009015e 0x4401582e90b5a)) (q (w 0xba015c029003a 0xac0d484c70002 0x10642fc402f8052 0xba42de85ad005e) (w 0xbe014801d0242 0xcb42d680410045 0x16c00280890726 0xa4015802f0242)))))) (q (q (q (q (q (w 0x1cc012401d803a 0x7a011c01d0002 0xec19780110242 0x400e802300c6) (w 0x46000801d02ce 0x16e400a80ab0069 0x4090805d065e 0x5608b80210022)) (q (w 0x48400880e3023d 0x1a040028009002a 0x1600880150242 0x460c381930755) (w 0xe200ac3cd0d59 0x140a00ec18101d2 0x148427d85190146 0x42c0b381f5003f))) (q (q (w 0x8e20385b48043 0x8ec052809f001d 0x33408b85210053 0x4c29040238046) (w 0x13bc02b850303ea 0x32a009c4fb0046 0xe441c9836d0786 0x48401f802505e2)) (q (w 0x144c010810b0026 0x8606680288027 0x1622009c0130a15 0xc004806b00b2) (w 0x13403e85ec8007 0xb2c13b827b0546 0x2614486310856 0x178404f85e70a31)))) (q (q (q (w 0x2416782db05fa 0x9c19280cd078a 0x1e411081ea8047 0xcbc22c804b0022) (w 0x9c1e282e1005a 0xc01180d90512 0x13ec00982890066 0xcc00140118a26)) (q (w 0x1400840038512 0x72009c51f0023 0x5c290401d879a 0x118c01e84fb0042) (w 0x72009c0130876 0x1764277804d013e 0x13ec00983df0a8e 0x12a2009c5130a16))) (q (q (w 0xb5c165801900c2 0xc277804f059e 0xf2c27c82890066 0xb3c0278518802f) (w 0x5c001800909de 0xf2c008810b0a3e 0x5ec04640098026 0xc02684ef02d6)) (q (w 0x2428f8027005a 0x140c28980130022 0x4dc0af84c68007 0x1dc096810b004a) (w 0x2ca001c5030006 0x7d404a84d90182 0x190c088400989f6 0xb1421d82a30902))))) (q (q (q (q (w 0x3c2778057021e 0x1d427d81f5012a 0xc8c13f81bd017e 0xc1818009013e) (w 0x10342da40098a16 0x4606b8036801f 0x171c2c64013881a 0x170c0d9809f064a)) (q (w 0xd2430a835d06c2 0x5e18185450026 0x2041a480e50a1d 0x13bc00b80db015a) (w 0x151427d8009001e 0x2628c80030606 0x142c02b86d701cd 0x10341b18010801f))) (q (q (w 0xc0c00740118606 0xc00a84ef081a 0x42c0b385190012 0x2437380028013) (w 0x88412e40098a06 0x441af8421065e 0xaa42a28625071a 0xd5c2068303010a)) (q (w 0x6ca007c0030012 0x461a983550b4e 0x4c058854f0121 0x1514008819f015a) (w 0x24007840d0606 0xc373810b0006 0x260dc80308007 0x13ba007c1b90b45)))) (q (q (q (w 0x6e40034011811e 0x4e03884ee800f 0x116200ac01d09dd 0xc274400b8016) (w 0x1bc29c40038002 0xc05b803300d2 0x5200cc50b002f 0xc05b801300ce)) (q (w 0x6f42a280e08027 0xb4402740158606 0x7600981170032 0x147a00ac0b70029) (w 0xc8a00ec519003a 0x7ec31783050036 0x6e0ad80b701aa 0x89a010c01d0006))) (q (q (w 0x15ec22d817b0b5e 0x1954063805308c6 0x136425985130472 0x960e780190047) (w 0x54409480c50011 0x5405b8025000e 0x13ec010801d002e 0x147c0018013022e)) (q (w 0x7c27a8007800a 0x1c1e280010cba 0x5c0a8800a8013 0x1c1e280030d5a) (w 0x734011400b8012 0x6c05b84fb0032 0x2c08b80090d5a 0x4c0018007078a))))))) (q (q (w 0x1e06f8003800a 0xa004c40f0005 0x16dc001400b83f2 0x5632080028027) (w 0xa007c00f0005 0x44001400d801a 0x5e03d80028023 0x5a001c0550005)) (q (w 0x1634087809f017e 0x4402b800d0022 0x14fc008400d801a 0x13a4006843b08c6) (w 0x1400a851f0a06 0x4c00386d0800b 0x4400180b7001e 0x400580050012))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2546581 : (runProg 5 (evenMask 217) (s2546581,get4 s2546581 0) p2546581).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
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
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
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
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  intro h53 h59 h92 h95 h111 h117 h124 h128
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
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
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4007 u53 53) u117 117)
  have u81 := (R (R Z4008 u53 53) u117 117)
  have u33 := (R (R Z4093 u53 53) u117 117)
  have u97 := (R (R Z4094 u53 53) u117 117)
  have u50 := (R (R Z4143 u53 53) u117 117)
  have u114 := (R (R Z4144 u53 53) u117 117)
  have u60 := (R (R (R Z4160 u53 53) u117 117) u124 124)
  have u57 := (R u63 (R u60 (R u59 Z3019 59) 60) 63)
  have u51 := (R u63 (R u60 (R u59 Z3023 59) 60) 63)
  have u43 := (R u63 (R u60 (R u59 Z3024 59) 60) 63)
  have u27 := (R u63 (R u60 (R u59 Z3025 59) 60) 63)
  have u91 := (R (R (R Z4045 u27 27) u53 53) u117 117)
  have u107 := (R (R (R Z4119 u43 43) u53 53) u117 117)
  have u115 := (R (R (R Z4153 u51 51) u53 53) u117 117)
  have u121 := (R (R (R Z4159 u53 53) u57 57) u117 117)
  have good : Claims4 f s2546581 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u92 (R u82 Z1325 82) 92),(R u60 (R u59 Z3073 59) 60),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z402,(R u107 Z1777 107),Z3758,Z402⟩,⟨Z718,(R u121 Z2096 121),Z4070,Z718⟩,⟨(R u115 (R u91 Z961 91) 115),(R (R Z2458 u47 47) u64 64),(R u115 (R u91 Z961 91) 115),(R u115 (R u91 Z961 91) 115)⟩⟩,⟨⟨Z176,(R (R u92 Z1446 92) u124 124),(R Z3227 u128 128),Z176⟩,⟨Z513,Z1850,Z3895,Z513⟩,⟨Z777,(R (R (R u107 Z2221 107) u111 111) u123 123),(R (R Z4161 u53 53) u117 117),Z777⟩,⟨Z1063,(R u115 Z2636 115),Z1063,Z1063⟩⟩,⟨⟨Z277,Z1527,Z3465,Z277⟩,⟨Z621,(R (R Z1982 u47 47) u55 55),Z3928,Z621⟩,⟨Z793,(R Z2323 u111 111),Z793,Z793⟩,⟨(R (R Z1154 u31 31) u55 55),(R (R Z2802 u114 114) u117 117),(R (R Z1154 u31 31) u55 55),(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨Z333,Z1552,Z3596,Z333⟩,⟨Z657,Z2045,Z3966,Z657⟩,⟨Z816,Z2364,Z816,Z816⟩,⟨Z1217,(R u121 Z2946 121),Z1217,Z1217⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u82 Z1332 82),(R u127 Z3153 127),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u65 Z437 65),(R u115 (R u107 Z1789 107) 115),Z3764,(R u65 Z437 65)⟩,⟨Z723,(R u98 Z2145 98),Z4105,Z723⟩,⟨(R u92 (R u82 Z998 82) 92),Z2476,(R u92 (R u82 Z998 82) 92),(R u92 (R u82 Z998 82) 92)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z1471 u31 31) u61 61),Z3325,(R u65 Z221 65)⟩,⟨(R u107 Z547 107),(R (R Z1901 u97 97) u117 117),Z3902,(R u107 Z547 107)⟩,⟨Z781,(R u107 Z2250 107),Z781,Z781⟩,⟨(R u82 Z1103 82),(R (R u115 Z2644 115) u123 123),(R u82 Z1103 82),(R u82 Z1103 82)⟩⟩,⟨⟨Z288,Z1532,Z3498,Z288⟩,⟨Z631,(R Z2008 u111 111),Z3936,Z631⟩,⟨Z797,Z2329,Z797,Z797⟩,⟨(R Z1181 u95 95),(R u127 Z2841 127),(R Z1181 u95 95),(R Z1181 u95 95)⟩⟩,⟨⟨Z341,(R (R Z1630 u31 31) u64 64),Z3618,Z341⟩,⟨Z665,Z2052,(R (R Z3976 u53 53) u117 117),Z665⟩,⟨Z822,Z2369,Z822,Z822⟩,⟨Z1228,(R u121 Z2957 121),Z1228,Z1228⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R u91 Z1393 91) u95 95) u123 123),(R u127 Z3166 127),(R u65 Z115 65)⟩,⟨(R u65 Z449 65),(R u98 Z1826 98),Z3829,(R u65 Z449 65)⟩,⟨(R (R Z749 u31 31) u47 47),(R u98 Z2157 98),Z4124,(R (R Z749 u31 31) u47 47)⟩,⟨(R u82 Z1008 82),(R (R Z2485 u111 111) u128 128),(R u82 Z1008 82),(R u82 Z1008 82)⟩⟩,⟨⟨(R u65 Z232 65),(R Z1497 u95 95),Z3339,(R u65 Z232 65)⟩,⟨(R u107 (R u91 Z554 91) 107),(R u98 Z1936 98),Z3909,(R u107 (R u91 Z554 91) 107)⟩,⟨Z785,(R u107 Z2258 107),Z785,Z785⟩,⟨(R u82 Z1115 82),(R u115 Z2679 115),(R u82 Z1115 82),(R u82 Z1115 82)⟩⟩,⟨⟨Z309,Z1536,Z3540,Z309⟩,⟨Z646,Z2019,Z3946,Z646⟩,⟨Z807,Z2345,Z807,Z807⟩,⟨Z1192,Z2859,Z1192,Z1192⟩⟩,⟨⟨Z345,(R u92 Z1649 92),Z3680,Z345⟩,⟨Z669,Z2057,Z4030,Z669⟩,⟨Z829,Z2375,Z829,Z829⟩,⟨Z1235,(R (R u121 Z2961 121) u123 123),Z1235,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u92 (R u91 Z1426 91) 92),Z3222,(R u65 Z127 65)⟩,⟨Z498,(R u98 Z1837 98),Z3873,Z498⟩,⟨(R (R Z773 u95 95) u111 111),(R u107 Z2200 107),(R (R Z4136 u53 53) u117 117),(R (R Z773 u95 95) u111 111)⟩,⟨Z1023,(R u115 Z2624 115),Z1023,Z1023⟩⟩,⟨⟨(R u65 Z239 65),Z1503,Z3458,(R u65 Z239 65)⟩,⟨(R u107 (R u91 Z558 91) 107),(R u98 Z1943 98),Z3918,(R u107 (R u91 Z558 91) 107)⟩,⟨Z789,(R (R Z2299 u47 47) u61 61),Z789,Z789⟩,⟨Z1129,Z2767,Z1129,Z1129⟩⟩,⟨⟨Z323,Z1541,Z3560,Z323⟩,⟨Z652,Z2039,(R (R Z3956 u53 53) u117 117),Z652⟩,⟨Z811,Z2359,Z811,Z811⟩,⟨Z1210,(R Z2906 u128 128),Z1210,Z1210⟩⟩,⟨⟨Z387,(R u98 Z1736 98),Z3735,Z387⟩,⟨Z704,Z2064,Z4056,Z704⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2379,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R u60 Z2977 60),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u92 (R u82 Z1328 82) 92),(R u60 (R u59 Z3074 59) 60),(R u65 Z24 65)⟩,⟨Z403,(R u115 Z1778 115),Z3759,Z403⟩,⟨Z719,(R u121 (R u107 Z2102 107) 121),(R (R Z4074 u53 53) u117 117),Z719⟩,⟨(R u115 (R u91 Z963 91) 115),(R (R Z2459 u47 47) u64 64),(R u115 (R u91 Z963 91) 115),(R u115 (R u91 Z963 91) 115)⟩⟩,⟨⟨(R Z191 u66 66),Z1447,(R u127 Z3254 127),(R Z191 u66 66)⟩,⟨Z517,Z1852,Z3896,Z517⟩,⟨Z778,(R (R (R u107 Z2222 107) u111 111) u123 123),Z778,Z778⟩,⟨(R (R Z1072 u81 81) u117 117),(R u115 Z2639 115),(R (R Z1072 u81 81) u117 117),(R (R Z1072 u81 81) u117 117)⟩⟩,⟨⟨Z281,Z1528,Z3467,Z281⟩,⟨Z622,(R (R Z1983 u47 47) u55 55),Z3930,Z622⟩,⟨Z794,(R Z2325 u111 111),Z794,Z794⟩,⟨(R Z1177 u95 95),(R (R Z2804 u114 114) u117 117),(R Z1177 u95 95),(R Z1177 u95 95)⟩⟩,⟨⟨Z334,Z1606,Z3614,Z334⟩,⟨Z658,Z2046,Z3969,Z658⟩,⟨Z817,Z2365,Z817,Z817⟩,⟨Z1222,(R u121 Z2948 121),Z1222,Z1222⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u92 (R u91 Z1369 91) 92),(R u127 Z3154 127),(R u1 Z99 1)⟩,⟨(R u65 Z443 65),(R u107 Z1790 107),Z3810,(R u65 Z443 65)⟩,⟨Z724,(R u98 Z2148 98),(R (R Z4109 u53 53) u117 117),Z724⟩,⟨(R u82 Z999 82),Z2479,(R u82 Z999 82),(R u82 Z999 82)⟩⟩,⟨⟨(R u65 Z225 65),Z1482,Z3328,(R u65 Z225 65)⟩,⟨(R u107 (R u91 Z548 91) 107),(R (R Z1903 u97 97) u117 117),Z3903,(R u107 (R u91 Z548 91) 107)⟩,⟨Z782,(R u107 Z2253 107),Z782,Z782⟩,⟨(R u82 Z1107 82),(R (R u115 Z2645 115) u123 123),(R u82 Z1107 82),(R u82 Z1107 82)⟩⟩,⟨⟨Z293,Z1533,Z3505,Z293⟩,⟨Z633,(R Z2009 u111 111),Z3939,Z633⟩,⟨Z804,Z2332,Z804,Z804⟩,⟨Z1182,(R u127 (R u115 Z2849 115) 127),Z1182,Z1182⟩⟩,⟨⟨Z342,(R (R (R Z1631 u28 28) u31 31) u64 64),Z3619,Z342⟩,⟨Z666,Z2054,Z3977,Z666⟩,⟨Z823,Z2370,Z823,Z823⟩,⟨Z1229,(R u121 Z2958 121),Z1229,Z1229⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u92 (R u91 Z1421 91) 92),Z3177,(R u65 Z117 65)⟩,⟨(R u65 Z450 65),(R u98 Z1827 98),Z3830,(R u65 Z450 65)⟩,⟨(R (R Z750 u31 31) u47 47),(R u98 Z2158 98),(R (R Z4128 u53 53) u117 117),(R (R Z750 u31 31) u47 47)⟩,⟨(R u82 Z1009 82),(R (R Z2486 u111 111) u128 128),(R u82 Z1009 82),(R u82 Z1009 82)⟩⟩,⟨⟨(R u65 Z233 65),(R Z1499 u95 95),Z3375,(R u65 Z233 65)⟩,⟨(R u91 Z555 91),(R u98 Z1937 98),(R (R Z3913 u53 53) u117 117),(R u91 Z555 91)⟩,⟨Z786,Z2262,Z786,Z786⟩,⟨(R u82 Z1119 82),(R u115 Z2680 115),(R u82 Z1119 82),(R u82 Z1119 82)⟩⟩,⟨⟨Z310,Z1538,Z3542,Z310⟩,⟨Z648,Z2020,Z3949,Z648⟩,⟨Z808,Z2356,Z808,Z808⟩,⟨Z1197,(R (R Z2883 u55 55) u64 64),Z1197,Z1197⟩⟩,⟨⟨Z347,(R (R Z1656 u95 95) u128 128),Z3684,Z347⟩,⟨Z694,Z2058,Z4050,Z694⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2376,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R (R (R Z1259 u17 17) u27 27) u57 57),(R (R u121 Z2962 121) u123 123),(R (R (R Z1259 u17 17) u27 27) u57 57),(R (R (R Z1259 u17 17) u27 27) u57 57)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u92 (R u91 Z1428 91) 92),(R Z3224 u128 128),(R u65 Z128 65)⟩,⟨(R Z509 u66 66),(R u98 Z1838 98),Z3874,(R Z509 u66 66)⟩,⟨(R (R Z774 u95 95) u111 111),(R u107 Z2211 107),Z4137,(R (R Z774 u95 95) u111 111)⟩,⟨Z1025,(R u115 Z2630 115),Z1025,Z1025⟩⟩,⟨⟨Z244,Z1504,Z3460,Z244⟩,⟨Z565,(R u98 Z1944 98),Z3919,Z565⟩,⟨Z790,(R (R Z2300 u47 47) u61 61),Z790,Z790⟩,⟨Z1132,Z2768,Z1132,Z1132⟩⟩,⟨⟨Z328,Z1542,Z3589,Z328⟩,⟨Z653,Z2040,Z3957,Z653⟩,⟨Z812,Z2361,Z812,Z812⟩,⟨Z1212,(R Z2907 u128 128),Z1212,Z1212⟩⟩,⟨⟨Z388,(R u98 Z1739 98),Z3739,Z388⟩,⟨Z707,(R (R (R Z2088 u33 33) u43 43) u57 57),(R (R Z4060 u53 53) u117 117),Z707⟩,⟨Z917,Z2380,Z917,Z917⟩,⟨(R u121 (R u91 Z1277 91) 121),(R u60 Z2978 60),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u92 (R u82 Z1329 82) 92),(R u60 (R u59 Z3079 59) 60),(R u65 Z25 65)⟩,⟨Z405,(R u115 (R u107 Z1780 107) 115),Z3762,Z405⟩,⟨Z721,(R u121 (R u107 Z2106 107) 121),Z4075,Z721⟩,⟨Z970,(R (R Z2460 u47 47) u64 64),Z970,Z970⟩⟩,⟨⟨Z194,Z1455,(R (R u127 (R (R (R Z3263 u95 95) u111 111) u123 123) 127) u128 128),Z194⟩,⟨Z543,Z1854,Z3897,Z543⟩,⟨Z779,Z2223,Z779,Z779⟩,⟨(R (R Z1074 u81 81) u117 117),(R (R u115 Z2641 115) u123 123),(R (R Z1074 u81 81) u117 117),(R (R Z1074 u81 81) u117 117)⟩⟩,⟨⟨Z282,Z1529,Z3488,Z282⟩,⟨Z625,(R (R Z1984 u47 47) u55 55),Z3931,Z625⟩,⟨Z795,(R Z2326 u111 111),Z795,Z795⟩,⟨(R Z1179 u95 95),(R u127 (R u115 Z2837 115) 127),(R Z1179 u95 95),(R Z1179 u95 95)⟩⟩,⟨⟨Z335,(R (R (R Z1628 u28 28) u31 31) u64 64),Z3615,Z335⟩,⟨Z659,Z2047,Z3971,Z659⟩,⟨Z818,Z2367,Z818,Z818⟩,⟨Z1223,(R u121 Z2955 121),Z1223,Z1223⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u92 (R u91 Z1370 91) 92),(R u127 (R u121 Z3162 121) 127),(R u1 Z100 1)⟩,⟨(R u65 Z446 65),(R u115 (R u107 Z1792 107) 115),Z3814,(R u65 Z446 65)⟩,⟨(R (R Z747 u31 31) u47 47),(R u98 Z2151 98),Z4110,(R (R Z747 u31 31) u47 47)⟩,⟨(R u82 Z1000 82),(R (R Z2482 u111 111) u128 128),(R u82 Z1000 82),(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z226 65),(R Z1495 u95 95),Z3335,(R u65 Z226 65)⟩,⟨(R u91 Z550 91),(R u34 Z1924 34),Z3906,(R u91 Z550 91)⟩,⟨Z783,(R u107 Z2254 107),Z783,Z783⟩,⟨(R u82 Z1109 82),(R (R u115 Z2646 115) u123 123),(R u82 Z1109 82),(R u82 Z1109 82)⟩⟩,⟨⟨Z300,Z1534,Z3536,Z300⟩,⟨Z634,(R Z2010 u111 111),Z3940,Z634⟩,⟨Z805,Z2333,Z805,Z805⟩,⟨Z1190,(R u127 (R u115 Z2850 115) 127),Z1190,Z1190⟩⟩,⟨⟨Z343,(R u92 Z1643 92),Z3620,Z343⟩,⟨Z667,Z2055,Z4019,Z667⟩,⟨Z825,Z2371,Z825,Z825⟩,⟨Z1230,(R (R u121 Z2959 121) u123 123),Z1230,Z1230⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u92 (R u91 Z1423 91) 92),(R (R Z3200 u61 61) u64 64),(R u65 Z125 65)⟩,⟨(R u65 Z452 65),(R u98 Z1828 98),Z3854,(R u65 Z452 65)⟩,⟨Z751,(R u98 Z2160 98),Z4129,Z751⟩,⟨(R u92 (R u82 Z1010 82) 92),(R Z2487 u128 128),(R u92 (R u82 Z1010 82) 92),(R u92 (R u82 Z1010 82) 92)⟩⟩,⟨⟨(R u65 Z237 65),Z1500,Z3382,(R u65 Z237 65)⟩,⟨(R u107 Z556 107),(R u98 Z1938 98),Z3914,(R u107 Z556 107)⟩,⟨Z787,Z2267,Z787,Z787⟩,⟨(R u82 Z1121 82),(R (R Z2699 u114 114) u124 124),(R u82 Z1121 82),(R u82 Z1121 82)⟩⟩,⟨⟨Z317,Z1539,Z3543,Z317⟩,⟨Z650,Z2021,Z3951,Z650⟩,⟨Z809,Z2357,Z809,Z809⟩,⟨Z1200,(R (R Z2884 u55 55) u64 64),Z1200,Z1200⟩⟩,⟨⟨Z348,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3704,Z348⟩,⟨Z695,Z2059,Z4053,Z695⟩,⟨(R u82 Z906 82),Z2377,(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R u91 Z1262 91),(R (R u121 Z2964 121) u123 123),(R u91 Z1262 91),(R u91 Z1262 91)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u92 Z1432 92),(R Z3225 u128 128),(R u65 Z130 65)⟩,⟨(R Z510 u66 66),(R u98 Z1839 98),Z3875,(R Z510 u66 66)⟩,⟨(R (R Z775 u95 95) u111 111),(R (R (R u107 Z2217 107) u111 111) u123 123),Z4140,(R (R Z775 u95 95) u111 111)⟩,⟨Z1052,(R u115 Z2632 115),Z1052,Z1052⟩⟩,⟨⟨(R Z270 u2 2),Z1510,Z3462,(R Z270 u2 2)⟩,⟨Z613,(R u98 Z1948 98),Z3924,Z613⟩,⟨Z791,(R (R Z2302 u47 47) u61 61),Z791,Z791⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R Z2776 u50 50) u53 53),(R (R Z1151 u31 31) u55 55),(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨Z330,Z1547,Z3591,Z330⟩,⟨Z654,Z2042,Z3960,Z654⟩,⟨Z813,Z2362,Z813,Z813⟩,⟨Z1213,(R Z2909 u128 128),Z1213,Z1213⟩⟩,⟨⟨Z400,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3741,Z400⟩,⟨Z713,(R u121 (R u107 Z2093 107) 121),Z4067,Z713⟩,⟨(R (R (R Z941 u17 17) u27 27) u51 51),Z2435,(R (R (R Z941 u17 17) u27 27) u51 51),(R (R (R Z941 u17 17) u27 27) u51 51)⟩,⟨(R u18 Z1308 18),(R u121 Z2997 121),(R u18 Z1308 18),(R u18 Z1308 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u82 Z1331 82),(R u127 (R u121 Z3151 121) 127),(R u65 Z28 65)⟩,⟨(R u65 Z434 65),(R u107 Z1781 107),Z3763,(R u65 Z434 65)⟩,⟨Z722,(R u121 Z2109 121),Z4104,Z722⟩,⟨(R u82 Z997 82),Z2474,(R u82 Z997 82),(R u82 Z997 82)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z1470 u31 31) u61 61),Z3321,(R u1 Z200 1)⟩,⟨(R u107 Z545 107),Z1887,Z3900,(R u107 Z545 107)⟩,⟨Z780,(R u60 Z2242 60),Z780,Z780⟩,⟨(R u18 Z1095 18),(R (R u115 Z2642 115) u123 123),(R u18 Z1095 18),(R u18 Z1095 18)⟩⟩,⟨⟨Z287,Z1530,Z3496,Z287⟩,⟨Z628,(R Z2005 u111 111),(R (R Z3935 u53 53) u117 117),Z628⟩,⟨Z796,(R Z2328 u111 111),Z796,Z796⟩,⟨(R Z1180 u95 95),(R u127 Z2840 127),(R Z1180 u95 95),(R Z1180 u95 95)⟩⟩,⟨⟨Z340,(R (R (R Z1629 u28 28) u31 31) u64 64),Z3617,Z340⟩,⟨Z664,Z2051,Z3972,Z664⟩,⟨Z819,Z2368,Z819,Z819⟩,⟨Z1226,(R u121 Z2956 121),Z1226,Z1226⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u92 (R u91 Z1375 91) 92),(R u127 (R u121 Z3163 121) 127),(R u1 Z104 1)⟩,⟨(R u65 Z447 65),Z1799,Z3823,(R u65 Z447 65)⟩,⟨(R (R Z748 u31 31) u47 47),(R u98 Z2154 98),Z4113,(R (R Z748 u31 31) u47 47)⟩,⟨(R u92 (R u82 Z1007 82) 92),(R (R Z2484 u111 111) u128 128),(R u92 (R u82 Z1007 82) 92),(R u92 (R u82 Z1007 82) 92)⟩⟩,⟨⟨(R u65 Z231 65),(R Z1496 u95 95),Z3337,(R u65 Z231 65)⟩,⟨(R u107 Z551 107),(R u98 Z1932 98),Z3908,(R u107 Z551 107)⟩,⟨Z784,(R u107 Z2256 107),Z784,Z784⟩,⟨(R u82 Z1114 82),(R u60 Z2665 60),(R u82 Z1114 82),(R u82 Z1114 82)⟩⟩,⟨⟨Z308,Z1535,Z3538,Z308⟩,⟨Z645,Z2011,Z3945,Z645⟩,⟨Z806,Z2339,Z806,Z806⟩,⟨Z1191,(R u127 Z2852 127),Z1191,Z1191⟩⟩,⟨⟨Z344,(R u92 Z1644 92),Z3641,Z344⟩,⟨Z668,Z2056,(R (R Z4029 u53 53) u117 117),Z668⟩,⟨Z826,Z2374,Z826,Z826⟩,⟨Z1231,(R (R u121 Z2960 121) u123 123),Z1231,Z1231⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u92 (R u91 Z1425 91) 92),(R (R Z3201 u61 61) u64 64),(R u65 Z126 65)⟩,⟨Z460,(R u98 Z1836 98),Z3866,Z460⟩,⟨Z752,(R u98 Z2161 98),Z4132,Z752⟩,⟨(R u92 (R u82 Z1011 82) 92),(R u115 Z2621 115),(R u92 (R u82 Z1011 82) 92),(R u92 (R u82 Z1011 82) 92)⟩⟩,⟨⟨(R u65 Z238 65),Z1501,Z3452,(R u65 Z238 65)⟩,⟨(R u107 (R u91 Z557 91) 107),(R u98 Z1942 98),Z3917,(R u107 (R u91 Z557 91) 107)⟩,⟨Z788,(R Z2275 u124 124),Z788,Z788⟩,⟨Z1126,Z2753,Z1126,Z1126⟩⟩,⟨⟨Z320,Z1540,Z3559,Z320⟩,⟨Z651,Z2031,Z3952,Z651⟩,⟨Z810,Z2358,Z810,Z810⟩,⟨Z1202,Z2901,Z1202,Z1202⟩⟩,⟨⟨Z349,(R u98 Z1735 98),Z3733,Z349⟩,⟨Z701,Z2060,Z4055,Z701⟩,⟨(R u82 Z910 82),Z2378,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R u91 Z1273 91),Z2965,(R u91 Z1273 91),(R u91 Z1273 91)⟩⟩⟩,⟨⟨⟨Z172,(R u92 Z1437 92),(R Z3226 u128 128),Z172⟩,⟨Z512,(R u98 Z1840 98),Z3881,Z512⟩,⟨(R (R Z776 u95 95) u111 111),(R (R (R u107 Z2219 107) u111 111) u123 123),(R (R Z4158 u53 53) u117 117),(R (R Z776 u95 95) u111 111)⟩,⟨Z1057,(R u115 Z2633 115),Z1057,Z1057⟩⟩,⟨⟨Z276,Z1516,Z3464,Z276⟩,⟨Z618,(R u98 Z1949 98),Z3925,Z618⟩,⟨Z792,Z2309,Z792,Z792⟩,⟨(R (R Z1153 u31 31) u55 55),(R (R Z2778 u50 50) u53 53),(R (R Z1153 u31 31) u55 55),(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨Z331,Z1551,Z3595,Z331⟩,⟨Z656,Z2043,Z3965,Z656⟩,⟨Z814,Z2363,Z814,Z814⟩,⟨Z1216,(R Z2910 u128 128),Z1216,Z1216⟩⟩,⟨⟨Z401,Z1746,Z3756,Z401⟩,⟨Z715,(R u107 Z2094 107),Z4069,Z715⟩,⟨(R u91 Z960 91),(R (R Z2456 u47 47) u64 64),(R u91 Z960 91),(R u91 Z960 91)⟩,⟨(R u92 (R u82 Z1316 82) 92),(R (R Z3017 u114 114) u124 124),(R u92 (R u82 Z1316 82) 92),(R u92 (R u82 Z1316 82) 92)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2546581 ok2546581)
